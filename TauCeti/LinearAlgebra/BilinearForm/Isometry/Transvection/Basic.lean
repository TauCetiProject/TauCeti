/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.InvariantForm
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.Transvection

/-!
# Symplectic transvections of an alternating form

Let `ω` be an alternating bilinear form on a module `M` over a commutative ring `R`. For a vector
`v` and a scalar `r`, the **symplectic transvection**

```text
T_v^r : x ↦ x + r ω(v, x) v
```

is Mathlib's transvection `LinearMap.transvection (r • ω v) v`; since `ω(v, v) = 0` it is invertible
and it preserves `ω`. This file packages `T_v^r` as an element of the isometry group
`LinearMap.isometryGroup ω`, the symplectic group `Sp(M, ω)` when `ω` is nondegenerate, and proves
its basic laws:

* `T_v^r T_v^s = T_v^{r+s}`, `T_v^0 = 1`, `T_0^r = 1` and `(T_v^r)⁻¹ = T_v^{-r}`, so that
  `r ↦ T_v^r` is a one-parameter subgroup;
* `T_{cv}^r = T_v^{c²r}`, so in particular `T_{−v}^r = T_v^r`;
* `T_{x+y}^r T_{x-y}^r = T_x^{2r} T_y^{2r}` for orthogonal `x` and `y`
  (`LinearMap.BilinForm.IsAlt.symplecticTransvection_parallelogram`);
* `g T_v^r g⁻¹ = T_{gv}^r` for every isometry `g` of `ω`;
* `T_v^r` is a transvection in the sense of `LinearEquiv.transvections`, hence unipotent:
  `(T_v^r - 1)² = 0`.

Over a field, for `r ≠ 0`, the fixed space of `T_v^r` is the orthogonal `v^⊥ = ker ω(v, ·)` of
`v`. When `ω v ≠ 0`, this fixed space is a hyperplane and the image of `T_v^r - 1` is the line
through `v`; the image assertion also holds for `v = 0`. In particular these conclusions apply
to a left-separating form and a nonzero vector. Conversely, when `ω` is left-separating, every
isometry of `ω` whose fixed space is a hyperplane is a symplectic transvection
(`LinearMap.BilinForm.IsAlt.exists_eq_symplecticTransvection`).

For the standard form `ω(x, y) = xᵀ J y` on `Fin (m + m) → R`, both this `T_v^r` and the matrix
`TauCeti.GLSymplecticFin.symplecticTransvection v r` of the standard symplectic group are the map
`LinearMap.transvection (r • ω v) v` (`LinearMap.BilinForm.IsAlt.coe_symplecticTransvection` and
`TauCeti.GLSymplecticFin.toLin'_symplecticTransvection`), so the coordinate laws proved there are
the laws below written in a symplectic basis.

Let `h`, `h'` and `z` be pairwise orthogonal and let `c` be a scalar. The maps
`S : x ↦ x + ω(x, z) h + (ω(x, h') + c ω(x, z)) z` and
`S' : y ↦ y + ω(y, z) h' + (ω(y, h) + c ω(y, z)) z` satisfy `ω(S x, S' y) = ω(x, y)`
(`LinearMap.BilinForm.IsAlt.apply_add_add_smul`). For `h = h'` they agree, and the map is an
isometry, known as a Siegel transformation or Eichler transvection.

## Main declarations

* `LinearMap.BilinForm.IsAlt.symplecticTransvection`: the transvection `T_v^r` as an isometry of
  `ω`, with its action `LinearMap.BilinForm.IsAlt.symplecticTransvection_apply`.
* `LinearMap.BilinForm.IsAlt.symplecticTransvectionHom`: the one-parameter subgroup `r ↦ T_v^r`.
* `LinearMap.BilinForm.IsAlt.mul_symplecticTransvection_mul_inv`: the conjugation law.
* `LinearMap.BilinForm.IsAlt.symplecticTransvection_sub_one_sq_eq_zero`: unipotence.
* `LinearMap.BilinForm.IsAlt.fixedSubmodule_symplecticTransvection`,
  `LinearMap.BilinForm.IsAlt.range_sub_one_symplecticTransvection`: the fixed hyperplane and the
  displacement line.
* `LinearMap.BilinForm.IsAlt.exists_eq_symplecticTransvection`: the isometries with a
  fixed hyperplane are the symplectic transvections.
* `LinearMap.BilinForm.IsAlt.apply_add_add_smul`: the identity `ω(S x, S' y) = ω(x, y)`.

## References

* E. Artin, *Geometric Algebra* (1957), Chapter III, §4.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.7, (2.4).
-/

public section

open Module

namespace LinearMap.BilinForm.IsAlt

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ω : LinearMap.BilinForm R M}
  (hω : ω.IsAlt)

include hω in
/-- The linear form `r ω(v, ·)` vanishes on `v`, so the transvection it defines is invertible. -/
private theorem smul_apply_self (v : M) (r : R) : (r • ω v) v = 0 := by
  rw [LinearMap.smul_apply, hω.self_eq_zero, smul_zero]

/-- **The symplectic transvection** `T_v^r : x ↦ x + r ω(v, x) v` of an alternating form `ω`, as
an element of the isometry group of `ω`. As a linear map it is Mathlib's
`LinearMap.transvection (r • ω v) v` (`LinearMap.BilinForm.IsAlt.coe_symplecticTransvection`). -/
def symplecticTransvection (v : M) (r : R) : ω.isometryGroup :=
  ⟨LinearEquiv.transvection (hω.smul_apply_self v r),
    LinearMap.mem_isometryGroup_iff.mpr
      (TauCeti.BilinForm.isIsometry_iff.mp (hω.isIsometry_transvection v r))⟩

/-- The symplectic transvection `T_v^r` sends `x` to `x + r ω(v, x) v`. -/
@[simp]
theorem symplecticTransvection_apply (v : M) (r : R) (x : M) :
    (hω.symplecticTransvection v r : M ≃ₗ[R] M) x = x + (r * ω v x) • v :=
  (rfl)

/-- As a linear map, the symplectic transvection `T_v^r` is Mathlib's transvection
`x ↦ x + f x • v` for the linear form `f = r ω(v, ·)`. -/
theorem coe_symplecticTransvection (v : M) (r : R) :
    ((hω.symplecticTransvection v r : M ≃ₗ[R] M) : M →ₗ[R] M) =
      LinearMap.transvection (r • ω v) v :=
  (rfl)

/-- The transvection with parameter zero is the identity. -/
@[simp]
theorem symplecticTransvection_zero_right (v : M) : hω.symplecticTransvection v 0 = 1 :=
  Subtype.ext <| LinearEquiv.ext fun x => by simp

/-- Every transvection along the radical is trivial. -/
theorem symplecticTransvection_eq_one_of_mem_ker {v : M} (hz : v ∈ LinearMap.ker ω) (r : R) :
    hω.symplecticTransvection v r = 1 := by
  refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
  simp [LinearMap.mem_ker.mp hz]

/-- The transvection along the zero vector is the identity. -/
@[simp]
theorem symplecticTransvection_zero_left (r : R) : hω.symplecticTransvection 0 r = 1 :=
  hω.symplecticTransvection_eq_one_of_mem_ker (Submodule.zero_mem _) r

/-- Adding parameters multiplies transvections along the same vector:
`T_v^{r+s} = T_v^r T_v^s`. -/
@[simp]
theorem symplecticTransvection_add (v : M) (r s : R) :
    hω.symplecticTransvection v (r + s) =
      hω.symplecticTransvection v r * hω.symplecticTransvection v s :=
  Subtype.ext <| LinearEquiv.ext fun x => by
    simp only [Subgroup.coe_mul, mul_apply_eq_comp, symplecticTransvection_apply, map_add,
      map_smul, hω.self_eq_zero, mul_zero]
    module

/-- Inverting a transvection negates its parameter: `(T_v^r)⁻¹ = T_v^{-r}`. -/
@[simp]
theorem symplecticTransvection_inv (v : M) (r : R) :
    (hω.symplecticTransvection v r)⁻¹ = hω.symplecticTransvection v (-r) := by
  rw [inv_eq_iff_mul_eq_one, ← symplecticTransvection_add, add_neg_cancel,
    symplecticTransvection_zero_right]

/-- **Rescaling the vector of a transvection** multiplies the parameter by the square of the
scalar: `T_{cv}^r = T_v^{c²r}`. -/
theorem symplecticTransvection_smul (c : R) (v : M) (r : R) :
    hω.symplecticTransvection (c • v) r = hω.symplecticTransvection v (c ^ 2 * r) :=
  Subtype.ext <| LinearEquiv.ext fun x => by
    simp only [symplecticTransvection_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
    ring_nf

/-- Reversing the direction of a symplectic transvection leaves it unchanged. -/
@[simp]
theorem symplecticTransvection_neg (v : M) (r : R) :
    hω.symplecticTransvection (-v) r = hω.symplecticTransvection v r := by
  rw [← neg_one_smul R v, symplecticTransvection_smul, neg_one_sq, one_mul]

/-- A set containing all symplectic transvections along `v` contains those along
every scalar multiple of `v`. -/
theorem symplecticTransvection_smul_mem {S : Type*} [Membership ω.isometryGroup S]
    {H : S} {v : M} (hv : ∀ t, hω.symplecticTransvection v t ∈ H) (c r : R) :
    hω.symplecticTransvection (c • v) r ∈ H := by
  rw [symplecticTransvection_smul]
  exact hv _

/-- A parallelogram identity for symplectic transvections in orthogonal directions. -/
theorem symplecticTransvection_parallelogram {x y : M} (hxy : ω x y = 0)
    (r : R) :
    hω.symplecticTransvection (x + y) r * hω.symplecticTransvection (x - y) r =
      hω.symplecticTransvection x (2 * r) * hω.symplecticTransvection y (2 * r) := by
  refine Subtype.ext (LinearEquiv.ext fun z ↦ ?_)
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, symplecticTransvection_apply,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, map_smul,
    hω.self_eq_zero, hxy, hω.isRefl.eq_zero hxy, mul_zero, add_zero]
  module

/-- The symplectic transvections along a vector `v` form a one-parameter subgroup `r ↦ T_v^r` of
the isometry group. -/
def symplecticTransvectionHom (v : M) : Multiplicative R →* ω.isometryGroup where
  toFun r := hω.symplecticTransvection v r.toAdd
  map_one' := hω.symplecticTransvection_zero_right v
  map_mul' r s := hω.symplecticTransvection_add v r.toAdd s.toAdd

/-- The one-parameter subgroup of transvections along `v` sends `r` to `T_v^r`. -/
@[simp]
theorem symplecticTransvectionHom_apply (v : M) (r : Multiplicative R) :
    hω.symplecticTransvectionHom v r = hω.symplecticTransvection v r.toAdd :=
  (rfl)

/-- An integral power multiplies the parameter by the exponent. -/
@[simp]
theorem symplecticTransvection_zpow (v : M) (r : R) (n : ℤ) :
    hω.symplecticTransvection v r ^ n = hω.symplecticTransvection v ((n : R) * r) := by
  have h := map_zpow (hω.symplecticTransvectionHom v) (Multiplicative.ofAdd r) n
  simpa only [symplecticTransvectionHom_apply, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] using h.symm

/-- **Conjugating a symplectic transvection** by an isometry `g` of `ω` moves its vector by `g`:
`g T_v^r g⁻¹ = T_{gv}^r`. -/
theorem mul_symplecticTransvection_mul_inv (g : ω.isometryGroup) (v : M) (r : R) :
    g * hω.symplecticTransvection v r * g⁻¹ =
      hω.symplecticTransvection ((g : M ≃ₗ[R] M) v) r := by
  refine Subtype.ext <| LinearEquiv.ext fun x => ?_
  -- Write `x = g y`; then `ω(g v, x) = ω(v, y)` because `g` preserves `ω`.
  obtain ⟨y, rfl⟩ := (g : M ≃ₗ[R] M).surjective x
  have hy : (((g⁻¹ : ω.isometryGroup) : M ≃ₗ[R] M)) ((g : M ≃ₗ[R] M) y) = y := by
    rw [← mul_apply_eq_comp, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one,
      one_apply_eq_self]
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, hy, symplecticTransvection_apply, map_add,
    map_smul, LinearMap.isometryGroup_map_app]

/-- Transvections in orthogonal directions commute. -/
theorem commute_symplecticTransvection {v w : M} (h : ω v w = 0) (a c : R) :
    Commute (hω.symplecticTransvection v a) (hω.symplecticTransvection w c) := by
  rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, hω.mul_symplecticTransvection_mul_inv]
  simp [h]

/-- The one-parameter subgroups of transvections in orthogonal directions commute. -/
theorem commute_symplecticTransvectionHom {v w : M} (h : ω v w = 0)
    (a b : Multiplicative R) :
    Commute (hω.symplecticTransvectionHom v a) (hω.symplecticTransvectionHom w b) := by
  simp only [hω.symplecticTransvectionHom_apply]
  exact hω.commute_symplecticTransvection h _ _

/-- The symplectic transvection `T_v^r` is a transvection in the sense of
`LinearEquiv.transvections`. -/
theorem symplecticTransvection_mem_transvections (v : M) (r : R) :
    (hω.symplecticTransvection v r : M ≃ₗ[R] M) ∈ LinearEquiv.transvections R M :=
  ⟨_, _, hω.smul_apply_self v r, rfl⟩

/-- **Symplectic transvections are unipotent**: `(T_v^r - 1)² = 0`. -/
theorem symplecticTransvection_sub_one_sq_eq_zero (v : M) (r : R) :
    (((hω.symplecticTransvection v r : M ≃ₗ[R] M) : Module.End R M) - 1) ^ 2 = 0 :=
  LinearEquiv.sub_one_sq_eq_zero_of_mem_transvections
    (hω.symplecticTransvection_mem_transvections v r)

include hω in
/-- **Siegel transformations in pairs.** Let `h`, `h'` and `z` be pairwise orthogonal for the
alternating form `ω`, and let `c` be a scalar. Then
`x ↦ x + ω(x, z) h + (ω(x, h') + c ω(x, z)) z` in the first argument and the same map with `h` and
`h'` exchanged in the second argument preserve `ω`. -/
theorem apply_add_add_smul {h h' z : M} (hz : ω h z = 0) (hz' : ω h' z = 0) (hh : ω h h' = 0)
    (c : R) (x y : M) :
    ω (x + ω x z • h + (ω x h' + c * ω x z) • z) (y + ω y z • h' + (ω y h + c * ω y z) • z) =
      ω x y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hz, hh,
    hω.self_eq_zero z, ← hω.neg_eq y h, ← hω.neg_eq y z, ← hω.neg_eq h' z, hz']
  ring

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ω : LinearMap.BilinForm K V}
  (hω : ω.IsAlt)

/-- A single symplectic transvection sends `x` to `y` when their pairing is nonzero. -/
theorem symplecticTransvection_sub_apply {x y : V} (h : ω y x ≠ 0) :
    (hω.symplecticTransvection (y - x) (ω y x)⁻¹ : V ≃ₗ[K] V) x = y := by
  rw [symplecticTransvection_apply]
  simp [hω.self_eq_zero, h]

/-- **The fixed space of a symplectic transvection.** For `r ≠ 0`, the vectors fixed by `T_v^r`
are those orthogonal to `v`, the kernel of `ω(v, ·)`. -/
theorem fixedSubmodule_symplecticTransvection (v : V) {r : K} (hr : r ≠ 0) :
    LinearMap.fixedSubmodule ((hω.symplecticTransvection v r : V ≃ₗ[K] V) : V →ₗ[K] V) =
      LinearMap.ker (ω v) := by
  obtain rfl | hv := eq_or_ne v 0
  · ext x
    simp [LinearMap.mem_fixedSubmodule_iff]
  rw [coe_symplecticTransvection, LinearMap.transvection.fixedSubmodule_eq_ker hv,
    LinearMap.ker_smul _ _ hr]

/-- **The fixed space of a symplectic transvection is a hyperplane.** If `ω v ≠ 0` and `r ≠ 0`,
the fixed space of `T_v^r` has codimension one. -/
theorem finrank_quotient_fixedSubmodule_symplecticTransvection
    {v : V} (hωv : ω v ≠ 0) {r : K} (hr : r ≠ 0) :
    finrank K (V ⧸ LinearMap.fixedSubmodule
      ((hω.symplecticTransvection v r : V ≃ₗ[K] V) : V →ₗ[K] V)) = 1 := by
  rw [hω.fixedSubmodule_symplecticTransvection v hr, (ω v).quotKerEquivRange.finrank_eq,
    Module.Dual.range_eq_top_of_ne_zero hωv, finrank_top, finrank_self]

/-- **The displacement of a symplectic transvection.** If `r ≠ 0` and either `v = 0` or
`ω v ≠ 0`, the image of `T_v^r - 1` is the span of `v`. -/
theorem range_sub_one_symplecticTransvection (v : V) (hωv : v ≠ 0 → ω v ≠ 0) {r : K}
    (hr : r ≠ 0) :
    LinearMap.range (((hω.symplecticTransvection v r : V ≃ₗ[K] V) : Module.End K V) - 1) =
      K ∙ v := by
  obtain rfl | hv := eq_or_ne v 0
  · simp [Module.End.one_eq_id]
  rw [coe_symplecticTransvection,
    LinearMap.transvection.range_sub_one (smul_ne_zero hr (hωv hv))]

/-- **Isometries with a fixed hyperplane are symplectic transvections.** Let `ω` be a
left-separating alternating form. An isometry `g` of `ω` whose fixed space
has codimension one is `T_v^r` for some `v ≠ 0` and `r ≠ 0`. -/
theorem exists_eq_symplecticTransvection (hsep : ω.SeparatingLeft) {g : ω.isometryGroup}
    (hfix : finrank K (V ⧸ LinearMap.fixedSubmodule ((g : V ≃ₗ[K] V) : V →ₗ[K] V)) = 1) :
    ∃ v ≠ 0, ∃ r ≠ 0, g = hω.symplecticTransvection v r := by
  have hdil : (g : V ≃ₗ[K] V) ∈ LinearEquiv.dilatransvections K V :=
    LinearEquiv.mem_dilatransvections_iff_rank_quotient.mpr
      (rank_eq_one_iff_finrank_eq_one.mpr hfix).le
  obtain ⟨f, u, hgfu⟩ := hdil
  -- `g` moves some vector, so it is not the identity and `u ≠ 0`.
  have hne : LinearMap.fixedSubmodule ((g : V ≃ₗ[K] V) : V →ₗ[K] V) ≠ ⊤ := by
    intro h
    rw [h, finrank_zero_of_subsingleton] at hfix
    exact zero_ne_one hfix
  have hu : u ≠ 0 := by
    rintro rfl
    refine hne (LinearMap.fixedSubmodule_eq_top_iff.mpr ?_)
    rw [hgfu, LinearMap.transvection.of_right_eq_zero]
  have hωu : ω u ≠ 0 := fun h => hu (hsep u fun y => by rw [h, LinearMap.zero_apply])
  -- Preservation at `(u, x)` forces `f u = 0`, so no unipotence hypothesis is needed.
  have hfu : f u = 0 := by
    by_contra hfu
    apply hωu
    refine LinearMap.ext fun x => ?_
    have h := LinearMap.isometryGroup_map_app ω g u x
    simp only [← LinearEquiv.coe_toLinearMap, hgfu] at h
    simp only [LinearMap.transvection.apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, hω.self_eq_zero, smul_eq_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp (add_eq_left.mp h)).resolve_left hfu
  have hgfu' : (g : V ≃ₗ[K] V) = LinearEquiv.transvection hfu :=
    LinearEquiv.toLinearMap_injective hgfu
  obtain ⟨r, rfl⟩ := LinearMap.BilinForm.exists_eq_smul_of_isIsometry_transvection hωu
    (hgfu ▸ TauCeti.BilinForm.isIsometry_iff.mpr (LinearMap.mem_isometryGroup_iff.mp g.property))
  have hr : r ≠ 0 := by
    rintro rfl
    refine hne (LinearMap.fixedSubmodule_eq_top_iff.mpr ?_)
    rw [hgfu, zero_smul,
      LinearMap.transvection.of_left_eq_zero]
  exact ⟨u, hu, r, hr, Subtype.ext hgfu'⟩

/-- If two directions pair nontrivially, a submonoid containing both transvection
families contains the family along their sum. -/
theorem symplecticTransvection_add_mem_of_pairing_ne_zero
    {S : Type*} [SetLike S ω.isometryGroup] [SubmonoidClass S ω.isometryGroup]
    {H : S} {x y : V}
    (hx : ∀ t, hω.symplecticTransvection x t ∈ H)
    (hy : ∀ t, hω.symplecticTransvection y t ∈ H)
    (hxy : ω x y ≠ 0) (t : K) : hω.symplecticTransvection (x + y) t ∈ H := by
  have hi : (hω.symplecticTransvection x (ω x y)⁻¹)⁻¹ ∈ H := by
    rw [symplecticTransvection_inv]
    exact hx _
  have h := mul_mem (mul_mem (hx (ω x y)⁻¹) (hy t)) hi
  rw [mul_symplecticTransvection_mul_inv, symplecticTransvection_apply, inv_mul_cancel₀ hxy,
    one_smul, add_comm] at h
  exact h

end Field

end LinearMap.BilinForm.IsAlt
