/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.SplitWeil
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Unipotent
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Phase
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Vacuum
import TauCeti.MeasureTheory.Measure.Haar.Basic

/-!
# Zero terms along Lagrangians under the split Weil representation

Let `E` be a CM field with Weil data, containing a primitive fourth and a primitive seventh root of
unity, let `V` and `T` be framed hermitian spaces and `θ` a bounded form on the data of `Hom(V, T)`
invariant under the rational vectors. The zero term along a Lagrangian `L` of `V`
(`Matrix.IsLagrangian.zeroTerm`) is the value at `0` in the Schrödinger model of `L`. This file
shows that it is invariant under the group of `T`, and that on the translates `ω(g) (Ψ·f)` of the
data named by functions `Ψ ≥ 0` it has a phase that does not depend on `Ψ`. For `θ ≠ 0` it does not
vanish on translates of the vacuum. Here `ω` is the split Weil representation.

## Main results

* `Matrix.CompleteSplitting.mixedValue_splitWeilRep_one_left`: in the model of a complete splitting,
  `ω(1, h)` acts by `f[X] ↦ f[h⁻¹ X]`.
* `Matrix.CompleteSplitting.mixedValue_splitWeilRep_adelicUnipotent`: in the model of a complete
  splitting, the unipotent element `n(0, z)` acts on `f[X]` by the phase `ψ(½ tr(z X* ε′ X))`, with
  `ε′ = diag(s′)` at the infinite places and `ε′ = 1` at the finite places.
* `Matrix.IsLagrangian.exists_zeroTerm_splitWeilRep_schrodingerOp_eq`: for fixed `g` and `f`, the
  zero terms of `ω(g) (Ψ·f)` for `Ψ ≥ 0` are nonnegative multiples of one number.
* `Matrix.IsLagrangian.zeroTerm_splitWeilRep_one_left`: the zero term is invariant under `ω(1, h)`.
* `Matrix.IsLagrangian.zeroTerm_splitWeilRep_dataVacuum_ne_zero`: for `θ ≠ 0` the zero term of
  `ω(g, h) vac` is not zero, where `vac` is the vacuum.

## Attribution

Adapted from `New.SiegelWeil.mixedValue_splitWeil`, `New.SiegelWeil.norm_zeroTerm_vacElem_pos` and
`New.SiegelWeil.exists_zeroTerm_omega_schrodingerOp_eq_smul`, with its use along Lagrangians, in
`src/Lib/SiegelWeil/Formula/LagrangianZeroTerms.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC).
`Matrix.CompleteSplitting.mixedValue_splitWeilRep_adelicUnipotent` is a step of
`New.SiegelWeil.siegel_weil_one_vector` in `src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
the same repository at that commit.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField.FiniteAdeleRing NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped ComplexOrder NumberField NumberField.AdeleRing

namespace Matrix.CompleteSplitting

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s} (P : CompleteSplitting V.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include hθ in
/-- For fixed `g` and `f`, the values at `0` in the model of `P` of `ω(g) (Ψ·f)`, for the
Schwartz–Bruhat functions `Ψ ≥ 0` above `S`, are nonnegative multiples of one number. Here `S` is
disjoint from its conjugate and `ω` is the split Weil representation. -/
theorem exists_mixedValue_zero_splitWeilRep_schrodingerOp_eq
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (g : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    ∃ v : ℂ, ∀ (Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ) (hΨ : IsSchwartzBruhatAbove S Ψ), 0 ≤ Ψ →
      ∃ r : ℝ, 0 ≤ r ∧ P.mixedValue T W μ θ 0 (W.splitWeilRep s s' h₄ h₇ g
        (W.schrodingerOp (pairSigns s' s) hc
          ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f)) = r * v := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  have h_law := ((P.copy rfl gram_standard).homSource T).isMixedLaw_slice W μ hθ
    (isThetaFunctional_evalCLM_zero ν₀)
  obtain ⟨v, hv⟩ := h_law.exists_apply_zero_dataWeilRep_schrodingerOp_eq_smul W h₄ h₇ hc
    (adelicUnitaryGroup.onHom E s s' g) f
  refine ⟨((normOneAutomorphicRestriction W.υ).val (adelicUnitaryGroup.det E s' g.2) ^
    (Fintype.card n / 2) : ℂˣ) * evalCLM 0 v, fun Ψ hΨ h_nonneg ↦ ?_⟩
  obtain ⟨r, hr, h⟩ := hv Ψ hΨ h_nonneg
  refine ⟨r, hr, ?_⟩
  rw [mixedValue_def, ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_zero,
    ← IsotropicSplitting.slice_zero, splitWeilRep_apply, map_smul, h, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

include hθ in
/-- **The group of `T` acts in the model of a complete splitting by substitution**:
`(ω(1, h) f)[X] = f[h⁻¹ X]`, where `ω` is the split Weil representation and `f[X]` is the value
`Matrix.CompleteSplitting.mixedValue` at `X`. -/
theorem mixedValue_splitWeilRep_one_left (h : adelicUnitaryGroup E s')
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ X (W.splitWeilRep s s' h₄ h₇ (1, h) f) =
      P.mixedValue T W μ θ
        ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) * X.1,
          (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
            X.2) f := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  have h_card : Fintype.card n / 2 = Fintype.card p := by
    rw [P.card_eq]
    simp
  rw [mixedValue_def, mixedValue_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, splitWeilRep_def,
    (P.copy rfl gram_standard).homSlice_pairWeilRep_one_left T W μ hθ h₄ h₇
      (isThetaFunctional_evalCLM_zero ν₀), h_card, div_self']
  simp [pairWeilRep_of_isEmpty]

include hθ in
/-- **The unipotent radical acts in the model of a complete splitting by a phase**:
`(ω(n(0, z), 1) f)[X] = ψ(½ tr(z X* ε′ X)) f[X]`, where `ω` is the split Weil representation,
`ε′ = diag(s′)` at the infinite places and `ε′ = 1` at the finite places, and `f[X]` is the value
`Matrix.CompleteSplitting.mixedValue` at `X`. -/
theorem mixedValue_splitWeilRep_adelicUnipotent
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ X (W.splitWeilRep s s' h₄ h₇
        ((P.copy rfl gram_standard).adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          0 z, 1) f) =
      ((infiniteAdeleAddChar E (⅟2 * (z.1 * (X.1ᴴ *
          diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1)).trace) : ℂ) *
        (finiteAdeleAddChar E (⅟2 * (z.2 * (X.2ᴴ * X.2)).trace) : ℂ)) *
        P.mixedValue T W μ θ X f := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  rw [mixedValue_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    splitWeilRep_def, (P.copy rfl gram_standard).homSlice_pairWeilRep_adelicUnipotent T W μ hθ
      (isThetaFunctional_evalCLM_zero ν₀) h₄ h₇ _ 1 0 z X f, map_smul, smul_eq_mul]
  congr 2
  rw [Subsingleton.elim (adelicUncurry E n' Empty _) 0]
  exact HeisenbergDatum.Representation.zero_apply _ _

include hθ in
/-- The value at `0` in the model of a complete splitting is invariant under `ω(1, h)`, for the
split Weil representation `ω`. -/
theorem mixedValue_zero_splitWeilRep_one_left (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ 0 (W.splitWeilRep s s' h₄ h₇ (1, h) f) = P.mixedValue T W μ θ 0 f := by
  simp [P.mixedValue_splitWeilRep_one_left T W μ hθ h₄ h₇ h 0 f, Prod.mk_zero_zero]

include hθ in
/-- The value at `0` in the model of a complete splitting of a translate of the vacuum is not zero,
for a nonzero `θ` and a right-invariant probability measure. -/
theorem mixedValue_zero_splitWeilRep_dataVacuum_ne_zero [IsProbabilityMeasure μ] (h_ne : θ ≠ 0)
    (g : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    P.mixedValue T W μ θ 0
      (W.splitWeilRep s s' h₄ h₇ g (W.dataVacuum (pairSigns s' s))) ≠ 0 := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  have h := ((P.copy rfl gram_standard).homSource T).zeroTerm_dataWeilRep_dataVacuum_ne_zero W μ
    hθ h₄ h₇ (isThetaFunctional_evalCLM_zero ν₀) h_ne (adelicUnitaryGroup.onHom E s s' g)
  rw [mixedValue_def, ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_zero,
    splitWeilRep_apply, map_smul, map_smul]
  refine smul_ne_zero (Units.ne_zero _) fun h_eval ↦ h ?_
  -- the core is zero, so a datum of it is determined by its value at `0`
  ext y
  simpa [Subsingleton.elim y 0] using h_eval

end Matrix.CompleteSplitting

namespace Matrix.IsLagrangian

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s} {L : Submodule E (n → E)}
  (hL : V.gram.IsLagrangian L) (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

include hθ in
/-- **Zero terms of nonnegative functions have the same phase.** For fixed `g` and `f`, the zero
terms along `L` of `ω(g) (Ψ·f)`, for the Schwartz–Bruhat functions `Ψ ≥ 0` above `S`, are
nonnegative multiples of one number. Here `S` is disjoint from its conjugate and `ω` is the split
Weil representation. -/
theorem exists_zeroTerm_splitWeilRep_schrodingerOp_eq
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (g : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    ∃ v : ℂ, ∀ (Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ) (hΨ : IsSchwartzBruhatAbove S Ψ), 0 ≤ Ψ →
      ∃ r : ℝ, 0 ≤ r ∧ hL.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ g
        (W.schrodingerOp (pairSigns s' s) hc
          ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f)) = r * v := by
  rw [zeroTerm_def]
  exact CompleteSplitting.exists_mixedValue_zero_splitWeilRep_schrodingerOp_eq _ T W _ hθ h₄ h₇ hc
    g f

include hθ in
/-- **The zero term along a Lagrangian is invariant under the group of `T`**, acting by `ω(1, h)`
for the split Weil representation `ω`. -/
theorem zeroTerm_splitWeilRep_one_left (h : adelicUnitaryGroup E s')
    (f : W.spaceOfData (pairSigns s' s)) :
    hL.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ (1, h) f) = hL.zeroTerm T W θ f := by
  rw [zeroTerm_def, CompleteSplitting.mixedValue_zero_splitWeilRep_one_left _ T W _ hθ h₄ h₇]

include hθ in
/-- **The zero term along a Lagrangian of a translate of the vacuum is not zero**, for a nonzero
form `θ` and the split Weil representation. -/
theorem zeroTerm_splitWeilRep_dataVacuum_ne_zero (h_ne : θ ≠ 0)
    (g : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    hL.zeroTerm T W θ (W.splitWeilRep s s' h₄ h₇ g (W.dataVacuum (pairSigns s' s))) ≠ 0 := by
  rw [zeroTerm_def]
  exact CompleteSplitting.mixedValue_zero_splitWeilRep_dataVacuum_ne_zero _ T W _ hθ h₄ h₇ h_ne g

end Matrix.IsLagrangian
