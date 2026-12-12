/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
public import TauCeti.LinearAlgebra.IntegralLattice.Norm
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import Mathlib.LinearAlgebra.RootSystem.OfBilinear
public import TauCeti.LinearAlgebra.Reflection

/-!
# Reflections in roots of integral lattices

A lattice vector of norm two defines a lattice isometry by
`sₓ(y) = y - B(x, y) • x`. Integrality of the pairing ensures that this reflection preserves
the integral carrier, and its involutivity makes carrier preservation an equality.
These isometries generate the Weyl group `TauCeti.IntegralLattice.weylGroup` of the lattice, a
normal subgroup of its isometry group; comparing the two groups is how root systems enter the study
of lattice automorphisms.

A lattice vector of norm `-2` similarly defines the isometry `sₓ(y) = y + B(x, y) • x`
(`TauCeti.IntegralLattice.negRootReflection`), the root reflection of the negated lattice. In
lattices such as `U ⊕ E₈(-1)` and the K3 lattice, whose roots are conventionally the vectors of
norm `-2`, these are the reflections that occur.

The construction works for indefinite and degenerate lattices as well as positive definite
ones. We give its ambient and integral action, involutivity, fixed-vector criterion, and
transport under lattice isometries. In particular, conjugation carries a root reflection
to the reflection in the image root. As elements of the orthogonal group of the rational norm form,
the reflections in vectors of norm `2` and `-2` are the orthogonal reflections
`QuadraticMap.reflectionOrthogonal` in those vectors
(`TauCeti.IntegralLattice.Isometry.toOrthogonalGroup_rootReflection` and
`TauCeti.IntegralLattice.Isometry.toOrthogonalGroup_negRootReflection`).

The underlying linear equivalence is Mathlib's `Module.reflection`; preservation of the
bilinear form uses `LinearMap.IsReflective.isOrthogonal_reflection`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 4, §8.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]
variable {L : IntegralLattice V} {M : IntegralLattice W}

/-- Reflection in an integral vector of norm two, as an automorphism of the lattice. -/
noncomputable def rootReflection (x : L) (hx : L.integralNorm x = 2) : Isometry L L := by
  have hxx : L.integralForm x x = 2 := by simpa only [integralNorm_apply] using hx
  have hreflective : LinearMap.IsReflective L.integralForm x :=
    LinearMap.IsReflective.of_dvd_two L.integralForm (hxx ▸ dvd_rfl)
  have hcoroot : LinearMap.IsReflective.coroot L.integralForm hreflective =
      L.integralForm x := by
    ext y
    have h := LinearMap.IsReflective.apply_self_mul_coroot_apply
      L.integralForm hreflective (y := y)
    rw [hxx] at h
    linarith
  refine Isometry.ofCarrierEquiv (Module.reflection hxx) ?_
  intro y z
  simpa only [Module.reflection_apply, hcoroot, LinearEquiv.toFun_eq_coe] using
    LinearMap.IsReflective.isOrthogonal_reflection L.integralForm hreflective
      (LinearMap.BilinForm.isSymm_iff.mp L.isSymm_integralForm) y z

/-- The carrier equivalence is the integral module reflection in the root. -/
theorem rootReflection_carrierEquiv (x : L) (hx : L.integralNorm x = 2) :
    (rootReflection x hx).carrierEquiv =
      Module.reflection (x := x) (f := L.integralForm x)
        (by simpa only [integralNorm_apply] using hx) := by
  -- Unfold the comparison constructor to use the carrier-extension round trip.
  simp only [rootReflection, Isometry.carrierEquiv_ofCarrierEquiv]

/-- On the rational ambient space, reflection in a root has no denominator. -/
-- Like `Module.reflection_apply`, this stays explicit so that `simp` retains the reflection
-- until a specialized rule such as `rootReflection_apply_self` can apply.
theorem rootReflection_apply (x : L) (hx : L.integralNorm x = 2) (y : V) :
    rootReflection x hx y = y - L.form x y • (x : V) := by
  have hxx : L.form x x = 2 := by
    rw [← L.norm_apply, ← L.integralNorm_cast, hx]
    norm_num
  have hlinear := LinearEquiv.eq_extendOfIsFullLattice
    (rootReflection x hx).carrierEquiv (Module.reflection hxx) (by
      intro z
      simp only [rootReflection_carrierEquiv, Module.reflection_apply, Submodule.coe_sub,
        SetLike.val_smul, ← L.integralForm_cast, Int.cast_smul_eq_zsmul])
  rw [← Isometry.ofCarrierEquiv_carrierEquiv (rootReflection x hx),
    Isometry.ofCarrierEquiv_apply, ← hlinear, Module.reflection_apply]

/-- On the integral carrier, the reflection uses the integral pairing as its coefficient. -/
@[simp]
theorem rootReflection_carrierEquiv_apply (x : L) (hx : L.integralNorm x = 2) (y : L) :
    (rootReflection x hx).carrierEquiv y = y - L.integralForm x y • x := by
  rw [rootReflection_carrierEquiv, Module.reflection_apply]

/-- Every root reflection has determinant minus one. -/
@[simp]
theorem det_rootReflection (x : L) (hx : L.integralNorm x = 2) :
    Isometry.det L (rootReflection x hx) = -1 := by
  rw [Isometry.det_apply, rootReflection_carrierEquiv, Module.det_reflection]

/-- Reflection sends its defining root to its negative. -/
@[simp]
theorem rootReflection_apply_self (x : L) (hx : L.integralNorm x = 2) :
    rootReflection x hx x = -(x : V) := by
  have hxx : L.integralForm x x = 2 := by simpa only [integralNorm_apply] using hx
  simpa only [← Isometry.coe_carrierEquiv_apply, rootReflection_carrierEquiv,
    Submodule.coe_neg] using congrArg Subtype.val (Module.reflection_apply_self hxx)

/-- Reflection in a root is an involution in the lattice isometry group. -/
@[simp]
theorem rootReflection_mul_self (x : L) (hx : L.integralNorm x = 2) :
    rootReflection x hx * rootReflection x hx = 1 := by
  have hxx : L.integralForm x x = 2 := by simpa only [integralNorm_apply] using hx
  apply Isometry.carrierEquiv_injective
  ext y
  simp only [Isometry.mul_def, Isometry.carrierEquiv_trans, LinearEquiv.trans_apply,
    rootReflection_carrierEquiv, Isometry.one_def, Isometry.carrierEquiv_refl,
    LinearEquiv.refl_apply]
  exact congrArg Subtype.val (Module.involutive_reflection hxx y)

/-- The inverse of a root reflection is itself. -/
@[simp]
theorem rootReflection_inv (x : L) (hx : L.integralNorm x = 2) :
    (rootReflection x hx)⁻¹ = rootReflection x hx :=
  inv_eq_of_mul_eq_one_right (rootReflection_mul_self x hx)

/-- Opposite roots define the same reflection. -/
@[simp]
theorem rootReflection_neg (x : L) (hx : L.integralNorm x = 2) :
    rootReflection (-x) (by simpa using hx) = rootReflection x hx := by
  ext y
  simp [rootReflection_apply]

/-- A root reflection fixes exactly the vectors orthogonal to its root. -/
@[simp]
theorem rootReflection_apply_eq_self_iff (x : L) (hx : L.integralNorm x = 2) (y : V) :
    rootReflection x hx y = y ↔ L.form x y = 0 := by
  have hx0 : (x : V) ≠ 0 := by
    intro h
    have := L.integralNorm_cast x
    simp [hx, h, L.norm_apply] at this
  simp [rootReflection_apply, sub_eq_self, smul_eq_zero, hx0]

/-- Reflection in an integral vector of norm `-2`, `sₓ(y) = y + B(x, y) • x`, as an automorphism
of the lattice: the root reflection of the lattice rescaled by `-1`. In lattices such as
`U ⊕ E₈(-1)` and the K3 lattice, the vectors of norm `-2` are the roots. -/
noncomputable def negRootReflection (x : L) (hx : L.integralNorm x = -2) : Isometry L L :=
  (rootReflection (L := (-1 : ℤ) • L) x (by rw [integralNorm_smul_apply, hx]; norm_num)).ofSmul
    (by norm_num)

/-- On the rational ambient space, the reflection in a vector of norm `-2` is
`y ↦ y + B(x, y) • x`. -/
theorem negRootReflection_apply (x : L) (hx : L.integralNorm x = -2) (y : V) :
    negRootReflection x hx y = y + L.form x y • (x : V) := by
  rw [negRootReflection, Isometry.ofSmul_apply, rootReflection_apply, smul_form]
  simp [sub_eq_add_neg]

/-- On the integral carrier, the reflection in a vector of norm `-2` is `y ↦ y + B(x, y) • x`. -/
@[simp]
theorem negRootReflection_carrierEquiv_apply (x : L) (hx : L.integralNorm x = -2) (y : L) :
    (negRootReflection x hx).carrierEquiv y = y + L.integralForm x y • x := by
  ext
  simp only [Isometry.coe_carrierEquiv_apply, negRootReflection_apply, Submodule.coe_add,
    SetLike.val_smul, ← L.integralForm_cast, Int.cast_smul_eq_zsmul]

/-- The carrier equivalence is the integral module reflection in `x` with coefficient form
`-B(x, ·)`. -/
theorem negRootReflection_carrierEquiv (x : L) (hx : L.integralNorm x = -2) :
    (negRootReflection x hx).carrierEquiv =
      Module.reflection (x := x) (f := -L.integralForm x)
        (by rw [LinearMap.neg_apply, ← integralNorm_apply, hx, neg_neg]) := by
  ext y
  rw [negRootReflection_carrierEquiv_apply, Module.reflection_apply, LinearMap.neg_apply,
    neg_smul, sub_neg_eq_add]

/-- Every reflection in a vector of norm `-2` has determinant minus one. -/
@[simp]
theorem det_negRootReflection (x : L) (hx : L.integralNorm x = -2) :
    Isometry.det L (negRootReflection x hx) = -1 := by
  rw [Isometry.det_apply, negRootReflection_carrierEquiv, Module.det_reflection]

/-- Reflection in a vector of norm `-2` sends it to its negative. -/
@[simp]
theorem negRootReflection_apply_self (x : L) (hx : L.integralNorm x = -2) :
    negRootReflection x hx x = -(x : V) := by
  rw [negRootReflection, Isometry.ofSmul_apply, rootReflection_apply_self]

/-- Reflection in a vector of norm `-2` is an involution in the lattice isometry group. -/
@[simp]
theorem negRootReflection_mul_self (x : L) (hx : L.integralNorm x = -2) :
    negRootReflection x hx * negRootReflection x hx = 1 := by
  ext y
  simp [negRootReflection, ← Isometry.mul_apply (rootReflection _ _)]

/-- The inverse of the reflection in a vector of norm `-2` is itself. -/
@[simp]
theorem negRootReflection_inv (x : L) (hx : L.integralNorm x = -2) :
    (negRootReflection x hx)⁻¹ = negRootReflection x hx :=
  inv_eq_of_mul_eq_one_right (negRootReflection_mul_self x hx)

/-- Opposite vectors of norm `-2` define the same reflection. -/
@[simp]
theorem negRootReflection_neg (x : L) (hx : L.integralNorm x = -2) :
    negRootReflection (-x) (by simpa using hx) = negRootReflection x hx := by
  ext y
  simp [negRootReflection_apply]

/-- A reflection in a vector of norm `-2` fixes exactly the vectors orthogonal to it. -/
@[simp]
theorem negRootReflection_apply_eq_self_iff (x : L) (hx : L.integralNorm x = -2) (y : V) :
    negRootReflection x hx y = y ↔ L.form x y = 0 := by
  rw [negRootReflection, Isometry.ofSmul_apply, rootReflection_apply_eq_self_iff, smul_form]
  simp

/-! ### Root reflections as orthogonal reflections -/

/-- The orthogonal reflection of the rational norm form in a vector `x` of nonzero norm is
`y ↦ y - (2 B(x, y) / B(x, x)) • x`. -/
theorem reflection_norm_apply (x : V) [Invertible (L.norm x)] (y : V) :
    QuadraticMap.reflection L.norm x y = y - (2 * L.form x y / L.form x x) • x := by
  rw [QuadraticMap.reflection_apply_eq_sub_div, norm_def,
    LinearMap.BilinMap.polar_toQuadraticMap, LinearMap.BilinMap.toQuadraticMap_apply,
    L.isSymm.eq y x, two_mul]

/-- A root reflection is the orthogonal reflection of the rational norm form in the root. -/
theorem Isometry.toOrthogonalGroup_rootReflection (x : L) (hx : L.integralNorm x = 2)
    [Invertible (L.norm x)] :
    Isometry.toOrthogonalGroup L (rootReflection x hx) =
      QuadraticMap.reflectionOrthogonal L.norm (x : V) := by
  have hxx : L.form x x = 2 := by
    rw [← L.norm_apply, ← L.integralNorm_cast, hx, Int.cast_ofNat]
  ext y
  simp [reflection_norm_apply, rootReflection_apply, hxx]

/-- The reflection in a vector of norm `-2` is the orthogonal reflection of the rational norm form
in that vector. -/
theorem Isometry.toOrthogonalGroup_negRootReflection (x : L) (hx : L.integralNorm x = -2)
    [Invertible (L.norm x)] :
    Isometry.toOrthogonalGroup L (negRootReflection x hx) =
      QuadraticMap.reflectionOrthogonal L.norm (x : V) := by
  have hxx : L.form x x = -2 := by
    rw [← L.norm_apply, ← L.integralNorm_cast, hx, Int.cast_neg, Int.cast_ofNat]
  ext y
  simp [reflection_norm_apply, negRootReflection_apply, hxx, div_neg]

/-- Lattice isometries intertwine the reflections in a root and in its image. -/
theorem Isometry.map_rootReflection (e : Isometry L M) (x : L)
    (hx : L.integralNorm x = 2) (y : V) :
    e (rootReflection x hx y) =
      rootReflection (e.carrierEquiv x) (by simpa using hx) (e y) := by
  simp only [rootReflection_apply, map_sub, map_smul,
    Isometry.coe_carrierEquiv_apply, Isometry.map_app]

/-- Conjugation by a lattice automorphism carries root reflections to root reflections. -/
theorem Isometry.mul_rootReflection_mul_inv (e : Isometry L L) (x : L)
    (hx : L.integralNorm x = 2) :
    e * rootReflection x hx * e⁻¹ =
      rootReflection (e.carrierEquiv x) (by simpa using hx) := by
  ext y
  simp only [Isometry.mul_apply, Isometry.inv_apply, e.map_rootReflection x hx,
    Isometry.apply_symm_apply]

/-- Lattice isometries intertwine the reflections in a vector of norm `-2` and in its image. -/
theorem Isometry.map_negRootReflection (e : Isometry L M) (x : L)
    (hx : L.integralNorm x = -2) (y : V) :
    e (negRootReflection x hx y) =
      negRootReflection (e.carrierEquiv x) (by simpa using hx) (e y) := by
  simp only [negRootReflection_apply, map_add, map_smul,
    Isometry.coe_carrierEquiv_apply, Isometry.map_app]

/-- Conjugation by a lattice automorphism carries reflections in vectors of norm `-2` to
reflections in vectors of norm `-2`. -/
theorem Isometry.mul_negRootReflection_mul_inv (e : Isometry L L) (x : L)
    (hx : L.integralNorm x = -2) :
    e * negRootReflection x hx * e⁻¹ =
      negRootReflection (e.carrierEquiv x) (by simpa using hx) := by
  ext y
  simp only [Isometry.mul_apply, Isometry.inv_apply, e.map_negRootReflection x hx,
    Isometry.apply_symm_apply]

/-- **The Weyl group of an integral lattice**: the subgroup of its isometry group generated by
the reflections in its roots, the lattice vectors of norm two. -/
def weylGroup (L : IntegralLattice V) : Subgroup (Isometry L L) :=
  Subgroup.closure {g | ∃ (x : L) (hx : L.integralNorm x = 2), rootReflection x hx = g}

/-- The Weyl group is generated by the root reflections. -/
theorem weylGroup_def (L : IntegralLattice V) :
    L.weylGroup =
      Subgroup.closure {g | ∃ (x : L) (hx : L.integralNorm x = 2), rootReflection x hx = g} :=
  (rfl)

/-- Every root reflection lies in the Weyl group. -/
theorem rootReflection_mem_weylGroup (x : L) (hx : L.integralNorm x = 2) :
    rootReflection x hx ∈ L.weylGroup :=
  Subgroup.subset_closure ⟨x, hx, rfl⟩

/-- The Weyl group is the smallest subgroup containing every root reflection. -/
theorem weylGroup_le_iff {H : Subgroup (Isometry L L)} :
    L.weylGroup ≤ H ↔ ∀ (x : L) (hx : L.integralNorm x = 2), rootReflection x hx ∈ H := by
  rw [weylGroup_def, Subgroup.closure_le]
  exact ⟨fun h x hx ↦ h ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

/-- The Weyl group is normal in the isometry group, since conjugating a root reflection by an
isometry gives the reflection in the image root. -/
instance weylGroup_normal : L.weylGroup.Normal where
  conj_mem n hn g := by
    have h : L.weylGroup ≤ L.weylGroup.comap (MulAut.conj g).toMonoidHom :=
      weylGroup_le_iff.mpr fun x hx ↦ by
        rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          Isometry.mul_rootReflection_mul_inv]
        exact rootReflection_mem_weylGroup _ _
    exact h hn

end TauCeti.IntegralLattice
