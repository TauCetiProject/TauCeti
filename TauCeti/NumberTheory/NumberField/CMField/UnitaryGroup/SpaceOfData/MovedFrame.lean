/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import TauCeti.Analysis.Complex.RingHomIsometric
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MovedSpace

/-!
# Moving the frame of a theta functional

When the adelic frame of a hermitian space is multiplied on the right by `g`, its rational
vectors move by `g⁻¹`. Precomposing a theta functional with the Weil operator for `g` gives a
normalized theta functional for the new frame for any right-invariant probability measure. More
generally, if `g ∈ G(s)` carries `Λ_U` into `Λ_V`, precomposition with `ω(g)` turns theta
functionals of `V` into theta functionals of `U`.

Combined with the transport along a change of coordinates `D_φ`
(`TauCeti.WeilData.CoordChange.isThetaFunctional_comp_map`), this compares theta functionals of two
spaces: if `g ∈ G(s)` carries `φ⁻¹(Λ_{V₁})` into `Λ_V`, then a theta functional of `V₁` is, up to a
scalar of modulus one, the twist of a theta functional of `V` precomposed with `ω_V(g) D_φ`.

## Main results

* `TauCeti.WeilData.isThetaFunctional_comp_dataWeilRep_of_mapsTo`: `θ ∘ ω(g)` is a theta functional
  of `U` when `g` carries `Λ_U` into `Λ_V`.
* `TauCeti.WeilData.isThetaFunctional_comp_dataWeilRep`: `θ ∘ ω(g)` is a theta functional of the
  moved space `V · g`.
* `TauCeti.WeilData.CoordChange.exists_norm_eq_one_apply_dataWeilRep_map`: comparison of theta
  functionals under a change of coordinates `D_φ` and a Weil operator `ω_V(g)`.

## Attribution

Compare `New.Space.IsThetaFunctional.comp` in `src/Lib/Weil/Construction/AdelicRepresentation.lean`
and `New.Space.theta_move` in `src/Lib/Weil/Construction/CanonicalTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
from https://github.com/lsernau/grh-lean at `72fead1`). The proof here was derived independently
by applying `ReproducingModel.IsThetaFunctional.transport` to the frame coordinates.

`CoordChange.exists_norm_eq_one_apply_dataWeilRep_map` is adapted from
`New.CoordChange.exists_theta_omega_map` in `src/Lib/Weil/Construction/CanonicalTheta.lean` of the
same repository and commit. Here it is stated for arbitrary theta functionals.
-/

public section

open NumberField
open MeasureTheory MulOpposite
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Transport of theta functionals along `g ∈ G(s)`**: if `g` carries `Λ_U` into `Λ_V` and `θ` is
a theta functional of `V`, then `θ ∘ ω(g)` is a theta functional of `U`, for every right-invariant
probability measure on `𝔸^n / Λ_U`. -/
theorem isThetaFunctional_comp_dataWeilRep_of_mapsTo {U V : FramedHermitianSpace E s}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional V.rationalVectors ν θ) {g : adelicUnitaryGroup E s}
    (hg : Set.MapsTo (g • ·)
      (U.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range)
    (ν' : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ U.rationalVectors.range))
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant] :
    IsThetaFunctional U.rationalVectors ν' (θ ∘L W.dataWeilRep s h₄ h₇ g) := by
  refine hθ.transport (σ := RingHom.id ℂ) (T := W.dataWeilRep s h₄ h₇ g)
    (a := DistribSMul.toAddMonoidHom _ g) (W.isSelfDualLattice_rationalVectors V) ν'
    ?_ ?_ (fun γ ↦ hg ⟨γ, rfl⟩) ?_ ?_ (fun _ ↦ rfl)
  · -- The additive homomorphism for the action coerces to the function x ↦ g • x.
    rw [funext (DistribSMul.toAddMonoidHom_apply _ g)]
    exact (continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨g⁻¹ • x, congrArg QuotientAddGroup.mk (smul_inv_smul g x)⟩
  · rw [← W.dataHeisenbergRep_eq s]
    exact W.dataWeilRep_dataHeisenbergRep h₄ h₇ g
  · rw [innerSL_dataWeilRep, innerSL_vacuum, vacuum_apply_zero]

/-- Moving a frame by `g` transports a theta functional by precomposition with `ω(g)`. -/
theorem isThetaFunctional_comp_dataWeilRep (V : FramedHermitianSpace E s)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional V.rationalVectors ν θ) (g : adelicUnitaryGroup E s)
    (ν' : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (op g • V).rationalVectors.range)) [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant] :
    IsThetaFunctional (op g • V).rationalVectors ν' (θ ∘L W.dataWeilRep s h₄ h₇ g) := by
  refine W.isThetaFunctional_comp_dataWeilRep_of_mapsTo h₄ h₇ hθ ?_ ν'
  -- A rational vector has the same label in both frames.
  rintro _ ⟨γ, rfl⟩
  exact ⟨γ, by simp⟩

namespace CoordChange

variable [DecidableEq (InfinitePlace E)] {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
  {s₁ : n₁ → ℤˣ} {σ : ℂ →+* ℂ} [RingHomIsometric σ]

/-- **Change of coordinates for theta functionals**: for a change of coordinates `D` with isometric
twist `σ` and `g ∈ G(s)` carrying `φ⁻¹(Λ_{V₁})` into `Λ_V`, any theta functionals `θ`, `θ₁`
of `V`, `V₁` satisfy `θ₁(f) = c · σ(θ(ω_V(g) D_φ f))` for some `c ∈ ℂ` with `‖c‖ = 1`. -/
theorem exists_norm_eq_one_apply_dataWeilRep_map {W : WeilData Φ}
    (D : W.CoordChange s s₁ σ) (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    {V : FramedHermitianSpace E s} {V₁ : FramedHermitianSpace E s₁}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsThetaFunctional V.rationalVectors ν θ)
    {ν₁ : Measure (((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ⧸ V₁.rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData s₁ →L[ℂ] ℂ} (hθ₁ : IsThetaFunctional V₁.rationalVectors ν₁ θ₁)
    {g : adelicUnitaryGroup E s}
    (hg : ∀ x, D.equiv x ∈ V₁.rationalVectors.range → g • x ∈ V.rationalVectors.range) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ f : W.spaceOfData s₁,
      θ₁ f = c * σ (θ (W.dataWeilRep s h₄ h₇ g (D.map f))) := by
  -- An isometric `σ` is an involution, so the `σ`-twist of a `σ`-semilinear map is linear.
  have : RingHomInvPair σ σ :=
    ⟨RingHom.ext (Complex.map_map_of_isometric σ), RingHom.ext (Complex.map_map_of_isometric σ)⟩
  let σCLM : ℂ →SL[σ] ℂ := { toLinearMap := σ.toSemilinearMap, cont := σ.isometry.continuous }
  let θ' : W.spaceOfData s₁ →L[ℂ] ℂ :=
    σCLM.comp ((θ.comp (W.dataWeilRep s h₄ h₇ g)).comp D.map)
  -- By the definitions of `σCLM` and of composition.
  have hθ'_apply (f : W.spaceOfData s₁) : θ' f = σ (θ (W.dataWeilRep s h₄ h₇ g (D.map f))) := rfl
  let ν' : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (op g • V).rationalVectors.range) := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν' := ⟨Measure.addHaarMeasure_self⟩
  -- `φ⁻¹` carries `Λ_{V₁}` into the rational vectors `g⁻¹ • Λ_V` of the moved space `V · g`.
  have hD (γ₁ : n₁ → E) :
      D.equiv.symm (V₁.rationalVectors γ₁) ∈ (op g • V).rationalVectors.range := by
    obtain ⟨γ, hγ⟩ := hg (D.equiv.symm (V₁.rationalVectors γ₁))
      ⟨γ₁, (D.equiv.apply_symm_apply _).symm⟩
    exact ⟨γ, by rw [FramedHermitianSpace.rationalVectors_smul, hγ, unop_op, inv_smul_smul]⟩
  have hθ' : IsThetaFunctional V₁.rationalVectors ν₁ θ' :=
    D.isThetaFunctional_comp_map hD (W.isThetaFunctional_comp_dataWeilRep h₄ h₇ V hθ g ν') ν₁
      hθ'_apply
  obtain ⟨c, hc, hEq⟩ :=
    (hθ'.isThetaFunctional_iff_exists_smul (W.isSelfDualLattice_rationalVectors V₁)).1 hθ₁
  exact ⟨c, hc, fun f ↦ by rw [hEq, _root_.smul_apply, smul_eq_mul, hθ'_apply]⟩

end CoordChange

end TauCeti.WeilData
