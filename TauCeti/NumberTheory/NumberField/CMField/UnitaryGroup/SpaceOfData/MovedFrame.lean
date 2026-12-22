/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.MovedSpace

/-!
# Moving the frame of a theta functional

When the adelic frame of a hermitian space is multiplied on the right by `g`, its rational
vectors move by `g⁻¹`. Precomposing a theta functional with the Weil operator for `g` gives a
normalized theta functional for the new frame for any right-invariant probability measure.

The same argument compares theta functionals of two spaces along a change of coordinates `D_φ`: if
`g ∈ G(s)` carries `φ⁻¹(Λ_{V₁})` into `Λ_V`, then a theta functional of `V₁` is, up to a scalar of
modulus one, the twist of a theta functional of `V` precomposed with `ω_V(g) D_φ`.

## Main results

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

/-- Moving a frame by `g` transports a theta functional by precomposition with `ω(g)`. -/
theorem isThetaFunctional_comp_dataWeilRep (V : FramedHermitianSpace E s)
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant] {θ : W.spaceOfData s →L[ℂ] ℂ}
    (hθ : IsThetaFunctional V.rationalVectors ν θ) (g : adelicUnitaryGroup E s)
    (ν' : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸
      (op g • V).rationalVectors.range)) [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant] :
    IsThetaFunctional (op g • V).rationalVectors ν' (θ ∘L W.dataWeilRep s h₄ h₇ g) := by
  refine hθ.transport (σ := RingHom.id ℂ) (T := W.dataWeilRep s h₄ h₇ g)
    (a := DistribSMul.toAddMonoidHom _ g) (W.isSelfDualLattice_rationalVectors V) ν'
    ?_ ?_ ?_ ?_ ?_ (fun _ ↦ rfl)
  · -- The additive homomorphism for the action coerces to the function x ↦ g • x.
    rw [funext (DistribSMul.toAddMonoidHom_apply _ g)]
    exact (continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨g⁻¹ • x, congrArg QuotientAddGroup.mk (smul_inv_smul g x)⟩
  · -- A rational vector has the same label in both frames.
    intro γ
    refine ⟨γ, ?_⟩
    simp only [DistribSMul.toAddMonoidHom_apply,
      FramedHermitianSpace.rationalVectors_eq_frameCoords_symm,
      FramedHermitianSpace.frameCoords_smul_symm_apply, unop_op, smul_inv_smul]
  · rw [← W.dataHeisenbergRep_eq s]
    exact W.dataWeilRep_dataHeisenbergRep h₄ h₇ g
  · rw [innerSL_dataWeilRep, innerSL_vacuum, vacuum_apply_zero]

namespace CoordChange

variable [DecidableEq (InfinitePlace E)] {n₁ : Type*} [Fintype n₁] [DecidableEq n₁]
  {s₁ : n₁ → ℤˣ} {σ : ℂ →+* ℂ} [RingHomIsometric σ] [RingHomInvPair σ σ]

/-- **Change of coordinates for theta functionals**: for a change of coordinates `D` with isometric
involutive twist `σ` and `g ∈ G(s)` carrying `φ⁻¹(Λ_{V₁})` into `Λ_V`, any theta functionals `θ`,
`θ₁` of `V`, `V₁` satisfy `θ₁(f) = c · σ(θ(ω_V(g) D_φ f))` for some `c ∈ ℂ` with `‖c‖ = 1`. -/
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
  let σCLM : ℂ →SL[σ] ℂ :=
    { toLinearMap := σ.toSemilinearMap
      cont := (Isometry.of_dist_eq fun x y ↦ by
        simp [dist_eq_norm, ← map_sub, RingHomIsometric.norm_map]).continuous }
  let θ' : W.spaceOfData s₁ →L[ℂ] ℂ :=
    σCLM.comp ((θ.comp (W.dataWeilRep s h₄ h₇ g)).comp D.map)
  let a : (n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E]) →+
      (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
    (DistribSMul.toAddMonoidHom _ g).comp D.equiv.symm.toAddMonoidHom
  have hθ' : IsThetaFunctional V₁.rationalVectors ν₁ θ' := by
    refine hθ.transport (σ := σ) (T := fun f ↦ W.dataWeilRep s h₄ h₇ g (D.map f))
      (a := a) (W.isSelfDualLattice_rationalVectors V) ν₁ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ rfl)
    · have hg_cont : Continuous fun x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) ↦ g • x :=
        (continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)
      exact hg_cont.comp D.equiv.symm.continuous
    · intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      refine ⟨D.equiv (g⁻¹ • x), ?_⟩
      simp [a, smul_inv_smul]
    · intro γ
      have hmem : D.equiv (D.equiv.symm (V₁.rationalVectors γ)) ∈ V₁.rationalVectors.range := by
        rw [D.equiv.apply_symm_apply]
        exact ⟨γ, rfl⟩
      exact hg _ hmem
    · intro x f
      rw [← W.dataHeisenbergRep_eq s₁, ← W.dataHeisenbergRep_eq s]
      have hmap : D.map (W.dataHeisenbergRep s₁ x f) =
          W.dataHeisenbergRep s (D.equiv.symm x) (D.map f) := by
        have h := D.map_dataHeisenbergRep (D.equiv.symm x) f
        simpa only [ContinuousAddEquiv.apply_symm_apply] using h
      rw [hmap, W.dataWeilRep_dataHeisenbergRep h₄ h₇ g]
      simp [a]
    · rw [W.innerSL_dataWeilRep h₄ h₇ g, ← W.dataVacuum_eq s₁, D.map_dataVacuum, W.dataVacuum_eq s,
        innerSL_vacuum, vacuum_apply_zero]
  obtain ⟨c, hc, hEq⟩ :=
    (hθ'.isThetaFunctional_iff_exists_smul (W.isSelfDualLattice_rationalVectors V₁)).1 hθ₁
  refine ⟨c, hc, fun f ↦ ?_⟩
  simp [hEq, θ', σCLM]

end CoordChange

end TauCeti.WeilData
