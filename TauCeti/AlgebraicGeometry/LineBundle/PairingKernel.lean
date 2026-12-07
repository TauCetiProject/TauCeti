/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.GroupPairing

/-!
# The kernel of the pairing of a line bundle class on a group scheme

Let `G` be a group object of `Over S`, for instance a group scheme over `S`, and `c` a class of
line bundles on `G`, with pairing `⟨x, y⟩_c` (`LineBundleClass.pairing`). An `S`-point `z` of `G`
gives the constant point `G ⟶ S ⟶ G`, still written `z`, and `G` has its identity point `id`.
The `S`-points `z` with `⟨z, id⟩_c = 1` on `G` form a subgroup, the *kernel of the pairing* of `c`.
Such a point pairs trivially with every point of `G`, by naturality of the pairing.

For an abelian scheme over a local ring and the class of a line bundle `L`, the kernel of the
pairing is the group of points of the base in the kernel `K(L)` of the homomorphism to the dual
abelian scheme attached to `L`: the points `z` whose translation fixes the class of `L`.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.pairingKernel c`: the subgroup of the `S`-points `z`
  of `G` with `⟨z, id⟩_c = 1`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.pairing_toUnit_comp_eq_one`: if `⟨z, id⟩_c = 1`,
  then `z` pairs trivially with every point of `G`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.pairing_toUnit_comp_mul_id`: if `⟨z, id⟩_c = 1`,
  then `⟨z w, id⟩_c = ⟨w, id⟩_c`.

## References

* D. Mumford, *Abelian Varieties*, §6 and §13, for the group `K(L)` of a line bundle on an abelian
  variety.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {G : Over S}

section Monoid

variable [MonObj G] {c : LineBundleClass G.left} {z : 𝟙_ (Over S) ⟶ G}

/-- If `⟨z, id⟩_c = 1` on `G` for an `S`-point `z`, the constant point `z` pairs trivially with
every point of `G`. -/
lemma pairing_toUnit_comp_eq_one (hz : pairing c (toUnit G ≫ z) (𝟙 G) = 1) {T : Over S}
    (y : T ⟶ G) : pairing c (toUnit T ≫ z) y = 1 := by
  simpa using congrArg (pullback y.left) hz

/-- If `⟨z, id⟩_c = 1` on `G` for an `S`-point `z`, then `⟨z w, id⟩_c = ⟨w, id⟩_c` for every
`S`-point `w`. -/
lemma pairing_toUnit_comp_mul_id (hz : pairing c (toUnit G ≫ z) (𝟙 G) = 1)
    (w : 𝟙_ (Over S) ⟶ G) :
    pairing c (toUnit G ≫ (z * w)) (𝟙 G) = pairing c (toUnit G ≫ w) (𝟙 G) := by
  -- The cocycle identity `⟨x y, t⟩ · ⟨x, y⟩ = ⟨x, y t⟩ · ⟨y, t⟩` for `x = z`, `y = w`, `t = id`:
  -- both sides are `(x y t)^*c · (x^*c)⁻¹ · (y^*c)⁻¹ · (t^*c)⁻¹ · (1^*c)²`.
  have h : pairing c (toUnit G ≫ z * toUnit G ≫ w) (𝟙 G) *
      pairing c (toUnit G ≫ z) (toUnit G ≫ w) =
        pairing c (toUnit G ≫ z) (toUnit G ≫ w * 𝟙 G) * pairing c (toUnit G ≫ w) (𝟙 G) := by
    apply Additive.ofMul.injective
    simp only [pairing_def, _root_.mul_assoc, ofMul_mul, ofMul_inv]
    abel
  simpa [pairing_toUnit_comp_eq_one hz, ← MonObj.comp_mul] using h

end Monoid

section Group

variable [GrpObj G]

/-- The **kernel of the pairing** of a line bundle class `c` on a group object `G` of `Over S`:
the subgroup of the `S`-points `z` of `G` with `⟨z, id⟩_c = 1` on `G`, where `z` stands for the
constant point `G ⟶ S ⟶ G` and `id` for the identity point of `G`. Its members pair trivially
with every point (`LineBundleClass.pairing_toUnit_comp_eq_one`). -/
def pairingKernel (c : LineBundleClass G.left) : Subgroup (𝟙_ (Over S) ⟶ G) where
  carrier := {z | pairing c (toUnit G ≫ z) (𝟙 G) = 1}
  one_mem' := by simp [MonObj.comp_one]
  mul_mem' {z w} hz hw := (pairing_toUnit_comp_mul_id hz w).trans hw
  inv_mem' {z} hz := by
    have h := pairing_toUnit_comp_mul_id hz z⁻¹
    rw [mul_inv_cancel, MonObj.comp_one, pairing_one_left] at h
    exact h.symm

/-- A point `z` is in the kernel of the pairing of `c` exactly when `⟨z, id⟩_c = 1`. -/
@[simp]
lemma mem_pairingKernel_iff {c : LineBundleClass G.left} {z : 𝟙_ (Over S) ⟶ G} :
    z ∈ pairingKernel c ↔ pairing c (toUnit G ≫ z) (𝟙 G) = 1 :=
  Iff.rfl

/-- Every point is in the kernel of the pairing of the trivial class. -/
@[simp]
lemma pairingKernel_one : pairingKernel (1 : LineBundleClass G.left) = ⊤ := by
  ext
  simp

/-- A class and its inverse have the same kernel of the pairing. -/
@[simp]
lemma pairingKernel_inv (c : LineBundleClass G.left) : pairingKernel c⁻¹ = pairingKernel c := by
  ext
  simp

/-- A point in the kernels of the pairings of `c` and of `d` is in the kernel of the pairing of
`c * d`. -/
lemma inf_le_pairingKernel_mul (c d : LineBundleClass G.left) :
    pairingKernel c ⊓ pairingKernel d ≤ pairingKernel (c * d) := by
  intro z hz
  simp_all [Subgroup.mem_inf, pairing_mul]

end Group

end TauCeti.AlgebraicGeometry.LineBundleClass
