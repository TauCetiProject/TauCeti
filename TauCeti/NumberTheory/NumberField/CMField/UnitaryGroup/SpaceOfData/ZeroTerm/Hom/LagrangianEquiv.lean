/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.LagrangianEquiv
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Stages
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Zero terms along moved Lagrangians

Let `V` be a framed hermitian space of signs `s` on `n` over a CM field `E`, with Gram matrix `J`,
and `T` a framed hermitian space of signs `s′` on `n′`. Let `θ` be a form on `𝒮(Hom(V, T))`
invariant under the rational vectors of `Hom(V, T)`.

For a rational isometry `γ` of `V` and a Lagrangian `L` of `J`, the zero term along `γ L` at
`ω_{a,b}(γ, 1) f` is the zero term along `L` at `f`. For a splitting `D` of `J` over the Gram
matrix of a space `V₀`, the zero term along the Lagrangian through the frame `k` of `D` that
corresponds to a Lagrangian `L₀` of `V₀` (`TauCeti.IsotropicSplitting.lagrangianEquiv`) is the zero
term along `L₀` taken after the zero term `𝒮(Hom(V, T)) → 𝒮(Hom(V₀, T))` of `D`.

## Main results

* `TauCeti.IsotropicSplitting.zeroTerm_lagrangianEquiv`: zero terms along Lagrangians through `k`.
* `TauCeti.IsotropicSplitting.homSource_smul_kVec`: moving a splitting of `V` by `γ` moves the
  adelic frame `k` of the induced splitting of `Hom(V, T)` by `x ↦ x γ⁻¹`.
* `Matrix.CompleteSplitting.mixedValue_zero_smul_pairWeilRep`: values at `0` under rational
  isometries.
* `Matrix.IsLagrangian.zeroTerm_smul_pairWeilRep`: zero terms under rational isometries.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean`, declarations
`New.SiegelWeil.zeroTerm_isometrySplitting` and
`New.SiegelWeil.zeroTerm_lagrangian_isometrySplitting_comp`, as found in
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (`src/Lib/SiegelWeil/Formula/`). There the
theta functionals and measures are the canonical ones and the core is the standard space; here `θ`
is a parameter and the core is any framed hermitian space.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' r : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype r]
  [DecidableEq r] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram r)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × r → InfiniteAdeleRing E) × (n' × r → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × r)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} {θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ}
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

namespace TauCeti.IsotropicSplitting

include h₄ h₇ hθ hθ₀ in
/-- **Zero terms along the Lagrangians through `k`.** The zero term along the Lagrangian of `V`
that corresponds to a Lagrangian `L₀` of the core is the zero term along `L₀` taken after the zero
term `𝒮(Hom(V, T)) → 𝒮(Hom(V₀, T))` of the splitting induced by `D`. -/
theorem zeroTerm_lagrangianEquiv (L₀ : {L₀ : Submodule E (n₀ → E) // V₀.gram.IsLagrangian L₀})
    (f : W.spaceOfData (pairSigns s' s)) :
    (D.lagrangianEquiv L₀).property.1.zeroTerm T W θ f =
      L₀.property.zeroTerm T W θ₀ ((D.homSource T).zeroTerm W μ θ θ₀ f) := by
  set P₀ := L₀.property.chosenSplitting V₀.isHermitian_gram V₀.isUnit_gram
  let μ'' : Measure (((n' × (r ⊕ Fin (Module.finrank E L₀.val)) → InfiniteAdeleRing E) ×
      (n' × (r ⊕ Fin (Module.finrank E L₀.val)) → 𝔸ᶠ[E])) ⧸ (FramedHermitianSpace.standard E
        (n' × (r ⊕ Fin (Module.finrank E L₀.val)))).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ'' := ⟨Measure.addHaarMeasure_self⟩
  let μ' : Measure (((n' × Fin (Module.finrank E L₀.val) → InfiniteAdeleRing E) ×
      (n' × Fin (Module.finrank E L₀.val) → 𝔸ᶠ[E])) ⧸ (FramedHermitianSpace.standard E
        (n' × Fin (Module.finrank E L₀.val))).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ' := ⟨Measure.addHaarMeasure_self⟩
  let ν₁ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
      ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
    Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₁ := ⟨Measure.addHaarMeasure_self⟩
  have hP : CompleteSplitting.lagrangian (D.comp P₀) = (D.lagrangianEquiv L₀).val := by
    rw [lagrangian_comp, coe_lagrangianEquiv_apply, IsLagrangian.lagrangian_chosenSplitting]
  rw [(D.lagrangianEquiv L₀).property.1.zeroTerm_eq_mixedValue_zero T W hθ (D.comp P₀) hP μ'',
    IsLagrangian.zeroTerm_def, CompleteSplitting.mixedValue_def,
    CompleteSplitting.mixedValue_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, homSlice_zero, homSlice_zero]
  have hcomp : (D.comp P₀).copy rfl gram_standard = D.comp (P₀.copy rfl gram_standard) :=
    IsotropicSplitting.ext (by simp) (by simp) (by simp)
  rw [hcomp, zeroTerm_homSource_comp D T W μ μ' h₄ h₇ hθ hθ₀ _ μ''
    (isThetaFunctional_evalCLM_zero ν₁)]
  -- Both sides are the value at `0` in the model of the chosen splitting of `L₀`.
  rfl

/-! ### Rational isometries -/

section Rational

variable {p : Type*} [Fintype p] [DecidableEq p] (P : IsotropicSplitting V.gram V₀.gram p)
  (γ : unitaryGroupOf V.gram)

/-- The adelic frame `k` of the splitting moved by a rational isometry `γ` is the frame `k` moved
by the rational point of `γ`. -/
theorem smul_kVec (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
    (γ • P).kVec b = V.rationalEmbedding γ • P.kVec b := by
  rw [kVec_apply, kVec_apply, adelicUnitaryGroup.smul_eq_mulVec,
    FramedHermitianSpace.coe_rationalEmbedding]
  simp only [infiniteSplitting_k, finiteSplitting_k, smul_k, mulVec_mulVec, Units.val_mul,
    Matrix.map_mul, ← coe_units_inv, ← Matrix.mul_assoc, Units.mul_inv_cancel_right]
  -- The adelic rational point of `γ` is the pair of its archimedean and finite images.
  rfl

/-- The splitting of `Hom(V, T)` induced by the splitting moved by a rational isometry `γ` of `V`
has its adelic frame `k` moved by `x ↦ x γ⁻¹`. -/
theorem homSource_smul_kVec (b : (n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) :
    ((γ • P).homSource T).kVec b =
      adelicUnitaryGroup.onHom E s s' (V.rationalEmbedding γ, 1) • (P.homSource T).kVec b := by
  have hS := V.gram.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).1 V.isUnit_gram)
  -- The rational isometry `x ↦ x γ⁻¹` of `Hom(V, T)`, that is `1 ⊗ (γ⁻¹)ᵀ`.
  let k : unitaryGroupOf (V.hom T).gram :=
    ⟨GeneralLinearGroup.kroneckerHom ((1 : GL n' E), GeneralLinearGroup.inverseTranspose γ.val), by
      have h := (unitaryGroupOf.dualPairHom (T := T.gram) hS (γ, 1)).property
      rwa [unitaryGroupOf.coe_dualPairHom, ← gram_hom] at h⟩
  have hk : (γ • P).homSource T = k • P.homSource T := by
    refine IsotropicSplitting.ext ?_ ?_ ?_ <;>
      simp [k, GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose,
        transpose_mul, ← mul_kronecker_mul]
  rw [hk, smul_kVec, FramedHermitianSpace.rationalEmbedding_hom V T (γ := γ) (γ' := 1) rfl, map_one]

end Rational

end TauCeti.IsotropicSplitting

namespace Matrix.CompleteSplitting

variable {p : Type*} [Fintype p] [DecidableEq p] (P : CompleteSplitting V.gram p)
  (γ : unitaryGroupOf V.gram)
  (a b : TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters E)
  (μ' : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  [IsFiniteMeasure μ']

include hθ in
/-- **Values at `0` under rational isometries.** The value at `0` in the model of the complete
splitting moved by a rational isometry `γ` of `V`, at `ω_{a,b}(γ, 1) f`, is the value at `0` in the
model of `P` at `f`. -/
theorem mixedValue_zero_smul_pairWeilRep (f : W.spaceOfData (pairSigns s' s)) :
    (γ • P).mixedValue T W μ' θ 0 (W.pairWeilRep s s' a b h₄ h₇ (V.rationalEmbedding γ, 1) f) =
      P.mixedValue T W μ' θ 0 f := by
  have hcopy : (γ • P).copy rfl gram_standard = γ • P.copy rfl gram_standard :=
    IsotropicSplitting.ext (by simp) (by simp) (by simp)
  rw [mixedValue_zero_apply T W _ μ' hθ, mixedValue_zero_apply T W _ μ' hθ, hcopy]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only
  rw [WeilData.apply_dataHeisenbergRep_pairWeilRep_of_mem_rationalPoints W hθ
      (V.rationalEmbedding_mem_rationalPoints γ) (one_mem _),
    IsotropicSplitting.homSource_smul_kVec, inv_smul_smul]

end Matrix.CompleteSplitting

namespace Matrix.IsLagrangian

variable {L : Submodule E (n → E)} (hL : V.gram.IsLagrangian L) (γ : unitaryGroupOf V.gram)
  (a b : TauCeti.GlobalNumberFields.HeckeCharacter.normOneAutomorphicCharacters E)

include hθ in
/-- **Zero terms under rational isometries.** The zero term along the Lagrangian `γ L`, at
`ω_{a,b}(γ, 1) f`, is the zero term along `L` at `f`, for a rational isometry `γ` of `V`. -/
theorem zeroTerm_smul_pairWeilRep (f : W.spaceOfData (pairSigns s' s)) :
    (hL.smul γ).zeroTerm T W θ (W.pairWeilRep s s' a b h₄ h₇ (V.rationalEmbedding γ, 1) f) =
      hL.zeroTerm T W θ f := by
  set P := hL.chosenSplitting V.isHermitian_gram V.isUnit_gram
  rw [(hL.smul γ).zeroTerm_eq_mixedValue_zero T W hθ (γ • P)
      (by rw [CompleteSplitting.lagrangian_smul, lagrangian_chosenSplitting])
      (Measure.addHaarMeasure ⊤),
    P.mixedValue_zero_smul_pairWeilRep T W h₄ h₇ hθ γ a b, zeroTerm_def]

end Matrix.IsLagrangian
