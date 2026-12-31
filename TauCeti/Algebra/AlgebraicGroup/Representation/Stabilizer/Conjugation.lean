/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer

/-!
# Conjugating the stabilizer of a subspace

Let `M` be a representation of an affine group `G` over a field `k`, let `W` be a subspace of `M`
and let `g` be a rational point of `G`. The scheme-theoretic stabilizer of the translate `g W` is
the conjugate by `g` of the stabilizer of `W`. This is an equality of defining Hopf ideals, so it
also compares the equations of the two stabilizers on nonreduced coefficient algebras.

## Main declarations

* `Submodule.stabilizerHopfIdeal_map_basePointsRepresentation`: the stabilizer of `g W` is the
  conjugate by `g` of the stabilizer of `W`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 4 (stabilizers of subspaces).
-/

public section

open TauCeti TauCeti.Comodule WithConv

namespace Submodule

variable {k H M : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]
  [Comodule k H M]

/-- **The stabilizer of a translate.** Translating a subspace `W` by a rational point `g`
conjugates its scheme-theoretic stabilizer by `g`. The corresponding statement for the stabilizer
of a vector is `TauCeti.Comodule.stabilizerHopfIdeal_basePointsRepresentation`. -/
theorem stabilizerHopfIdeal_map_basePointsRepresentation (W : Submodule k M)
    (g : WithConv (H →ₐ[k] k)) :
    (W.map (basePointsRepresentation (H := H) M g)).stabilizerHopfIdeal H =
      (W.stabilizerHopfIdeal H).conjugate g := by
  refine HopfIdeal.eq_conjugate_of_forall_mem_iff g fun A x ↦ ?_
  have hmem (W : Submodule k M) (y : WithConv (H →ₐ[k] A)) :
      y ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
          (W.stabilizerHopfIdeal H) A ↔
        (W.baseChange A).map (endOfPoint M y.ofConv) = W.baseChange A := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, AlgHom.toRingHom_eq_coe,
      stabilizerHopfIdeal_le_ker_iff]
  -- With `c` the point `g` valued in `A`, the scalar extension of `g W` is `c W_A`.
  let c := AlgHom.mapValue (H := H) (Algebra.ofId k A) g
  have hc : (W.map (basePointsRepresentation (H := H) M g)).baseChange A =
      (W.baseChange A).map (endOfPoint M c.ofConv) := by
    rw [endOfPoint_mapValue_algebraOfId, baseChange_map]
  have hinj : Function.Injective (Submodule.map (endOfPoint M c.ofConv)) := by
    refine Function.LeftInverse.injective (g := Submodule.map (endOfPoint M c⁻¹.ofConv)) fun V ↦ ?_
    rw [← Submodule.map_comp, ← endOfPoint_convMul, inv_mul_cancel, endOfPoint_convOne,
      Submodule.map_id]
  -- The point `c x c⁻¹` carries `c W_A` to `c (x W_A)`.
  have hconj : ((W.baseChange A).map (endOfPoint M c.ofConv)).map
      (endOfPoint M (c * x * c⁻¹).ofConv) =
        ((W.baseChange A).map (endOfPoint M x.ofConv)).map (endOfPoint M c.ofConv) := by
    simp only [← Submodule.map_comp, ← endOfPoint_convMul, inv_mul_cancel_right]
  rw [hmem, hmem, hc]
  exact (Eq.congr_left hconj).trans hinj.eq_iff

end Submodule
