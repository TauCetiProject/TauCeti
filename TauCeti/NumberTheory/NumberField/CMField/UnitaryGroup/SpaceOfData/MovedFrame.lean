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

## Attribution

This is the moved-space case of the ShortGRH Weil representations roadmap, §5.6(d).
Compare `New.Space.IsThetaFunctional.comp` in `src/Lib/Weil/Construction/AdelicRepresentation.lean`
and `New.Space.theta_move` in `src/Lib/Weil/Construction/CanonicalTheta.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
from https://github.com/lsernau/grh-lean at `72fead1`). The proof here was derived independently
by applying the transport theorem of §3.6(d) to the frame coordinates.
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
    change Continuous fun x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) ↦ g • x
    exact (continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)
  · intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨g⁻¹ • x, congrArg QuotientAddGroup.mk (smul_inv_smul g x)⟩
  · -- A rational vector has the same label in both frames.
    intro γ
    refine ⟨γ, ?_⟩
    -- Evaluate the additive homomorphism as scalar multiplication on the moved vector.
    change V.rationalVectors γ = g • (op g • V).rationalVectors γ
    simp only [FramedHermitianSpace.rationalVectors_eq_frameCoords_symm,
      FramedHermitianSpace.frameCoords_smul_symm_apply, unop_op, smul_inv_smul]
  · rw [← W.dataHeisenbergRep_eq s]
    exact W.dataWeilRep_dataHeisenbergRep h₄ h₇ g
  · rw [innerSL_dataWeilRep, innerSL_vacuum, vacuum_apply_zero]

end TauCeti.WeilData
