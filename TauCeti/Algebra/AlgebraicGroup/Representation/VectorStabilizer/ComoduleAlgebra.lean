/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.Algebra.PointsAction

/-!
# Stabilizers of elements of a comodule algebra

Let an affine group `G = Spec H` over a field `k` act on a `k`-algebra `B` by algebra
automorphisms: `B` is a right `H`-comodule whose coaction is unital and multiplicative
(`TauCeti.IsRightComoduleAlgebra`). A point fixing `x` and `y` fixes `x * y`, and every point fixes
the constants. This file records these facts for the scheme-theoretic stabilizers
`TauCeti.Comodule.stabilizerHopfIdeal`.

## Main declarations

* `TauCeti.IsRightComoduleAlgebra.stabilizerHopfIdeal_mul_le`: the stabilizer of `x * y` contains
  the intersection of the stabilizers of `x` and `y`.
* `TauCeti.IsRightComoduleAlgebra.stabilizerHopfIdeal_algebraMap`: the stabilizer of a constant is
  the whole group.
-/

public section

open scoped TensorProduct

namespace TauCeti.IsRightComoduleAlgebra

variable {k H B : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [Ring B] [Algebra k B]
  [ρ : Comodule k H B]

/-- **A point fixing `x` and `y` fixes `x * y`**: the stabilizer of a product in a comodule
algebra contains the intersection of the stabilizers of the factors. -/
theorem stabilizerHopfIdeal_mul_le (h : IsRightComoduleAlgebra ρ) (x y : B) :
    Comodule.stabilizerHopfIdeal k H (x * y) ≤
      Comodule.stabilizerHopfIdeal k H x ⊔ Comodule.stabilizerHopfIdeal k H y := by
  -- Test on the universal point of the closed subgroup cut out by the supremum.
  set J := Comodule.stabilizerHopfIdeal k H x ⊔ Comodule.stabilizerHopfIdeal k H y
  let g : WithConv (H →ₐ[k] H ⧸ J.toIdeal) := WithConv.toConv (Ideal.Quotient.mkₐ k J.toIdeal)
  have hker : RingHom.ker (g.ofConv : H →+* H ⧸ J.toIdeal) = J.toIdeal :=
    Ideal.Quotient.mkₐ_ker k _
  have hfix {z : B} (hz : Comodule.stabilizerHopfIdeal k H z ≤ J) :
      Comodule.endOfPoint B g.ofConv (1 ⊗ₜ[k] z) = 1 ⊗ₜ[k] z :=
    (Comodule.stabilizerHopfIdeal_le_ker_iff z g).mp
      ((HopfIdeal.toIdeal_le_toIdeal.mpr hz).trans hker.ge)
  rw [← HopfIdeal.toIdeal_le_toIdeal, ← hker, Comodule.stabilizerHopfIdeal_le_ker_iff]
  have hxy : (1 : H ⧸ J.toIdeal) ⊗ₜ[k] (x * y) = 1 ⊗ₜ[k] x * 1 ⊗ₜ[k] y := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [hxy, h.endOfPoint_mul, hfix le_sup_left, hfix le_sup_right]

/-- **Every point fixes the constants** of a comodule algebra: the stabilizer of a scalar is the
whole group. -/
theorem stabilizerHopfIdeal_algebraMap (h : IsRightComoduleAlgebra ρ) (c : k) :
    Comodule.stabilizerHopfIdeal k H (algebraMap k B c) = ⊥ := by
  have hinj : Function.Injective (AlgHom.id k H) := AlgHom.coe_id k H ▸ Function.injective_id
  rw [← HopfIdeal.toIdeal_le_ker_iff_of_injective hinj]
  refine (Comodule.stabilizerHopfIdeal_le_ker_iff _ (WithConv.toConv (AlgHom.id k H))).mpr ?_
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← algebraMap_smul H c, map_smul,
    ← Algebra.TensorProduct.one_def, h.endOfPoint_one]

end TauCeti.IsRightComoduleAlgebra
