/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Smooth

/-!
# The centralizer of a crossed cocycle as a closed subgroup scheme

The fixed-point subgroup scheme of a twisted action represents the stabilizer of the cocycle.
For a finite group of invertible order acting on a smooth affine group scheme, its smoothness
follows directly from `smoothCommHopfAlgProperty_fixedPoints hH (cocycleTwist ρ c) hΘ`.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*,
  Propositions 1.1 and 1.2.
-/

public section

open CategoryTheory WithConv
open _root_.CommHopfAlgCat (innerAut innerAut_asIso)

namespace TauCeti.CommHopfAlgCat

universe u w w'

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Θ : Type w} [Monoid Θ]

/-- **The centralizer of a crossed cocycle is representable.** The `A`-points of the fixed-point
subgroup scheme of the twisted action are the elements of `G(A)` that stabilize the cocycle `c` for
the gauge action. -/
theorem range_mapDomain_mkFixedPoints_cocycleTwist (ρ : Θ →* Aut H)
    (c : CrossedCocycle (pointsAction ρ R)) (A : Type w') [CommRing A] [Algebra R A] :
    (BialgHom.mapDomain (A := A)
      (mkFixedPoints fun θ ↦ (cocycleTwist ρ c θ).asIso.hom).hom).range =
      MulAction.stabilizer (WithConv (H →ₐ[R] A)) (mapCocycle c A) := by
  have hfix (g : WithConv (H →ₐ[R] A)) (θ : Θ) :
      (pointsAction (cocycleTwist ρ c) A θ).symm g =
        BialgHom.mapDomain (cocycleTwist ρ c θ).asIso.hom.hom g := by
    ext h
    rw [pointsAction_symm_apply_apply, BialgHom.mapDomain_apply_apply]
  ext g
  rw [← SetLike.mem_coe, MonoidHom.coe_range, range_mapDomain_mkFixedPoints, Set.mem_ofPred_eq,
    MulAction.mem_stabilizer_iff, CrossedCocycle.ext_iff]
  simp only [← hfix]
  refine forall_congr' fun θ ↦ ?_
  rw [MulEquiv.symm_apply_eq, eq_comm, pointsAction_cocycleTwist, CrossedCocycle.twistAction_apply,
    CrossedCocycle.smul_apply, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]

end TauCeti.CommHopfAlgCat
