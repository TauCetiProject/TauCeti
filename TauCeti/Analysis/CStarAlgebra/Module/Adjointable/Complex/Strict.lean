/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Complex.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Multiplier
public import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.Strict
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Extension
import TauCeti.Topology.Constructions.Basic

/-!
# The strict topology on adjointable operators of a complex Hilbert space

Let `H` be a complex Hilbert space, viewed as a Hilbert C⋆-module over `ℂ`. The strict topology of
`L_ℂ(H)` is that of the multiplier algebra of the module-compact operators `K_ℂ(H)`. This file
shows that the identifications `L_ℂ(H) ≃⋆ₐ[ℂ] B(H)` and `K_ℂ(H) ≃⋆ₐ[ℂ] K(H)` carry it to the
strict topology of `B(H)` as the multiplier algebra of `K(H)`, and that on norm-bounded sets it is
the strong-star operator topology.

## Main declarations

* `TauCeti.AdjointableMap.multiplierStarAlgEquiv_congr_multiplierStrictStarAlgEquiv`: transporting
  the multiplier of `K_ℂ(H)` given by `T` along `K_ℂ(H) ≃⋆ₐ[ℂ] K(H)` gives the multiplier of
  `K(H)` whose operator is `T`.
* `TauCeti.AdjointableMap.tendsto_multiplierStrictStarAlgEquiv_iff_tendsto_ofCLM`: along a
  norm-bounded filter, strict convergence in `L_ℂ(H)` is strong-star convergence in `B(H)`.
* `TauCeti.AdjointableMap.induced_multiplierStrictStarAlgEquiv_eq_induced_ofCLM_of_isBounded`: on
  a norm-bounded set, the strict topology of `L_ℂ(H)` is the strong-star topology.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras*,
  II.7.3.12.
-/

public section

open Filter Topology
open scoped MultiplierAlgebra

namespace TauCeti

namespace AdjointableMap

open ComplexOrder
open scoped WithCStarModule
open ContinuousLinearMapStrongStar (ofCLM)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The strict topologies of `L_ℂ(H)` and `B(H)` correspond.** Transporting the strict multiplier
of `K_ℂ(H)` given by `T` along `K_ℂ(H) ≃⋆ₐ[ℂ] K(H)` gives a strict multiplier of `K(H)` whose
operator is `T`. Since `DoubleCentralizerStrict.congr` is a homeomorphism, this identifies the two
strict topologies. -/
theorem multiplierStarAlgEquiv_congr_multiplierStrictStarAlgEquiv (T : AdjointableMap ℂ H H) :
    TauCeti.compactOperatorIdeal.multiplierStarAlgEquiv H
        (DoubleCentralizerStrict.congr
          ((compactOperatorIdeal ℂ H).toNonUnitalStarSubalgebraEquiv.symm.trans
            compactOperatorStarAlgEquivComplex)
          (multiplierStrictStarAlgEquiv ℂ H T)).toDoubleCentralizer =
      starAlgEquivContinuousLinearMapComplex T := by
  let e := (compactOperatorIdeal ℂ H).toNonUnitalStarSubalgebraEquiv.symm.trans
    (compactOperatorStarAlgEquivComplex (H := H))
  let φ := ((multiplierStarAlgEquiv ℂ H).symm.trans
    starAlgEquivContinuousLinearMapComplex).trans
      (TauCeti.compactOperatorIdeal.multiplierStarAlgEquiv H).symm
  have he := DoubleCentralizer.eq_congr_of_apply_coe e φ fun k ↦ by
    simp only [φ, StarAlgEquiv.trans_apply, multiplierStarAlgEquiv_symm_coe]
    rw [← TauCeti.compactOperatorIdeal.multiplierStarAlgEquiv_symm_coe]
    simp only [e, StarAlgEquiv.trans_apply, coe_compactOperatorStarAlgEquivComplex_apply,
      TwoSidedIdeal.coe_toNonUnitalStarSubalgebraEquiv_symm_apply]
  rw [DoubleCentralizerStrict.toDoubleCentralizer_congr,
    toDoubleCentralizer_multiplierStrictStarAlgEquiv, ← he]
  simp only [φ, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply,
    StarAlgEquiv.apply_symm_apply]

/-- Along a norm-bounded filter, strict convergence in `L_ℂ(H)` is strong-star convergence of the
corresponding operators on `H`. -/
theorem tendsto_multiplierStrictStarAlgEquiv_iff_tendsto_ofCLM {ι : Type*} {l : Filter ι}
    {f : ι → AdjointableMap ℂ H H} {T : AdjointableMap ℂ H H} {C : ℝ}
    (hC : ∀ᶠ i in l, ‖f i‖ ≤ C) :
    Tendsto (fun i ↦ multiplierStrictStarAlgEquiv ℂ H (f i)) l
        (𝓝 (multiplierStrictStarAlgEquiv ℂ H T)) ↔
      Tendsto (fun i ↦ ofCLM (starAlgEquivContinuousLinearMapComplex (f i))) l
        (𝓝 (ofCLM (starAlgEquivContinuousLinearMapComplex T))) := by
  rw [tendsto_multiplierStrictStarAlgEquiv_iff_of_eventually_norm_le hC,
    ContinuousLinearMapStrongStar.tendsto_iff_forall_tendsto]
  simp only [starAlgEquivContinuousLinearMapComplex_apply, adjoint_toContinuousLinearMap,
    toContinuousLinearMap_apply]

/-- **The strict topology on bounded sets of `L_ℂ(H)` is the strong-star topology** on the
corresponding bounded operators on `H`. -/
theorem induced_multiplierStrictStarAlgEquiv_eq_induced_ofCLM_of_isBounded
    {s : Set (AdjointableMap ℂ H H)} (hs : Bornology.IsBounded s) :
    TopologicalSpace.induced (fun T : s ↦ multiplierStrictStarAlgEquiv ℂ H T) inferInstance =
      TopologicalSpace.induced
        (fun T : s ↦ ofCLM (starAlgEquivContinuousLinearMapComplex (T : AdjointableMap ℂ H H)))
        inferInstance := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  exact induced_eq_induced_of_tendsto_iff _ _
    (tendsto_multiplierStrictStarAlgEquiv_iff_tendsto_ofCLM
      (Eventually.of_forall fun T : s ↦ hC _ T.property))

end AdjointableMap

end TauCeti
