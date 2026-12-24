/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.DualCurveAction
public import TauCeti.LowDimTopology.Heegaard.HomologyAction.Exterior
public import TauCeti.LowDimTopology.Heegaard.Twisted.ConnectedSum.Iterate
import TauCeti.LowDimTopology.Heegaard.Twisted.LensSpace

/-!
# The exterior action on `HF̂(#ᵏ (S¹ × S²))`

For a weakly admissible Heegaard diagram whose twisted hat differential squares to zero, the
exterior algebra of the curve classes acts on the hat homology
(`TauCeti.HeegaardRegionSystem.WeaklyAdmissible.hatHomologyExteriorAction`). For the diagram of
`#ᵏ (S¹ × S²)` obtained from the genus-one diagram of `S³`, the curves dual to the `k` new
`α`-circles are known to act by exterior multiplication on `HF̂(#ᵏ (S¹ × S²)) ≅ Λ^* 𝔽₂ᵏ`
(`TauCeti.LowDimTopology.Heegaard.ConnectedSum.DualCurveAction`). This file checks that this diagram
satisfies the hypotheses of the general theorem and compares the two actions.

The dual curves have classes `𝔽₂ᵏ → CurveClass`
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualClass`), and the general action
restricts along this map to the action of `Λ^* 𝔽₂ᵏ` by the dual curves
(`hatHomologyExteriorAction_map_iterateSumCircleTimesSphereDualClass`). Since the latter is
exterior multiplication, which is faithful, the dual classes are linearly independent
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualClass_injective`). In particular the
general action is far from zero on this diagram.

## Main definitions

* `TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualClass`: the curve classes of the sums
  of dual curves.

## Main results

In the namespace `TauCeti.HeegaardRegionSystem`:

* `twistedHatDifferential_iterateSumCircleTimesSphere_lensSpace_comp_self_eq_zero`: the twisted hat
  differential of the diagram of `#ᵏ (S¹ × S²)` squares to zero, for all reference domains.
* `hatHomologyExteriorAction_map_iterateSumCircleTimesSphereDualClass`: the general exterior action
  restricts to that of the dual curves.
* `iterateSumCircleTimesSphereDualClass_injective`: the dual classes are linearly independent.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.2.5 (the action of `H₁`).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §9 (`HF(#ᵏ (S¹ × S²))` as a module
  over `Λ^* H₁`).
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable {k : ℕ}

/-- For every choice of reference domains, the twisted hat differential of the diagram of
`#ᵏ (S¹ × S²)` obtained from the genus-one diagram of `S³` squares to zero. -/
theorem twistedHatDifferential_iterateSumCircleTimesSphere_lensSpace_comp_self_eq_zero
    (r : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).ReferenceDomains) :
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).twistedHatDifferential r
        (iterateSumCircleTimesSphereEuler 1 0 k) ∘ₗ
      ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).twistedHatDifferential r
        (iterateSumCircleTimesSphereEuler 1 0 k) = 0 := by
  obtain ⟨r₀⟩ := ReferenceDomains.instNonempty (H := lensSpace 1 1 0)
  exact (twistedHatDifferential_comp_self_eq_zero_iff _ r).mp
    (twistedHatDifferential_iterateSumCircleTimesSphere_comp_self_eq_zero _ r₀
      mem_range_basepoint_lensSpace isNice_lensSpace weaklyAdmissible_lensSpace
      (twistedHatDifferential_lensSpace_comp_self_eq_zero r₀) k)

variable (k) in
/-- The **dual classes** of `#ᵏ (S¹ × S²)`: `v` goes to the class of the curve `γ_v`, the sum of
`v i` copies of a curve dual to the `i`-th new `α`-circle
(`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereDualWeight`). -/
noncomputable def iterateSumCircleTimesSphereDualClass : (Fin k → ZMod 2) →ₗ[ZMod 2]
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).CurveClass :=
  (Submodule.mkQ _) ∘ₗ AddMonoidHom.toZModLinearMap 2
    (AddMonoidHom.mk' (iterateSumCircleTimesSphereDualWeight k)
      (iterateSumCircleTimesSphereDualWeight_add k))

@[simp]
theorem iterateSumCircleTimesSphereDualClass_apply (v : Fin k → ZMod 2) :
    iterateSumCircleTimesSphereDualClass k v =
      Submodule.Quotient.mk (iterateSumCircleTimesSphereDualWeight k v) :=
  (rfl)

variable (hW : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).WeaklyAdmissible)
  {r : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).ReferenceDomains}
  (hd : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).twistedHatDifferential r
        (iterateSumCircleTimesSphereEuler 1 0 k) ∘ₗ
      ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).twistedHatDifferential r
        (iterateSumCircleTimesSphereEuler 1 0 k) = 0)

/-- **The general exterior action restricts to that of the dual curves.** Along the dual classes
`𝔽₂ᵏ → CurveClass`, the action of the exterior algebra of the curve classes on `HF̂(#ᵏ (S¹ × S²))`
is the action of `Λ^* 𝔽₂ᵏ` through the dual curves. -/
theorem hatHomologyExteriorAction_map_iterateSumCircleTimesSphereDualClass
    (a : ExteriorAlgebra (ZMod 2) (Fin k → ZMod 2)) :
    hW.hatHomologyExteriorAction hd
        (ExteriorAlgebra.map (iterateSumCircleTimesSphereDualClass k) a) =
      hatHomologyIterateSumCircleTimesSphereLensSpaceExteriorAction k
        (hatDifferential_comp_self_eq_zero_of_twisted hd) a := by
  refine DFunLike.congr_fun
    (f := (hW.hatHomologyExteriorAction hd).comp (ExteriorAlgebra.map _)) ?_ a
  exact ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by simp)

variable (k) in
/-- **The dual classes are linearly independent**: a nonzero sum of dual curves has nonzero curve
class. -/
theorem iterateSumCircleTimesSphereDualClass_injective :
    Function.Injective (iterateSumCircleTimesSphereDualClass k) := by
  obtain ⟨r⟩ := ReferenceDomains.instNonempty
    (H := (lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k)
  have hd := twistedHatDifferential_iterateSumCircleTimesSphere_lensSpace_comp_self_eq_zero r
  have hW := (weaklyAdmissible_iterateSumCircleTimesSphere_iff (lensSpace 1 1 0) 0 k).mpr
    weaklyAdmissible_lensSpace
  rw [injective_iff_map_eq_zero]
  intro v hv
  -- The class acts on `HF̂ ≃ Λ^* 𝔽₂ᵏ` by multiplication by `v`, so it determines `v`.
  have h := hatHomologyExteriorAction_map_iterateSumCircleTimesSphereDualClass hW hd
    (ExteriorAlgebra.ι (ZMod 2) v)
  rw [ExteriorAlgebra.map_apply_ι, hv, map_zero, map_zero] at h
  have h' := hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_exteriorAction
    (hd := hatDifferential_comp_self_eq_zero_of_twisted hd) (ExteriorAlgebra.ι (ZMod 2) v)
    ((hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k _).symm 1)
  rw [← h, LinearMap.zero_apply, map_zero, LinearEquiv.apply_symm_apply, mul_one, eq_comm,
    ExteriorAlgebra.ι_eq_zero_iff] at h'
  exact h'

end HeegaardRegionSystem

end TauCeti
