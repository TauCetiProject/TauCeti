/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.QuadraticForm.Isometry
public import TauCeti.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.SpecialLinearGroup
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The orthogonal group of a quadratic form

Mathlib knows the orthogonal group only in matrix form: `Matrix.orthogonalGroup n R` is the group of
matrices `A` with `Aᵀ * A = 1` (`Matrix.mem_orthogonalGroup_iff'`). Such matrices preserve the
*standard* form `x ↦ ∑ i, x i ^ 2` on `n → R`, and, as soon as `2` is not a zero divisor in `R`,
they are exactly its isometries: evaluating `Q (A x) = Q x` at the basis vectors and their pairwise
sums says that `Aᵀ * A` has unit diagonal and that twice each off-diagonal entry vanishes. In
characteristic two the two notions part company, since there the standard form no longer sees the
off-diagonal entries at all. For an abstract quadratic map `Q : QuadraticMap R M N` the
corresponding group is missing, even though Mathlib does have the individual isometries as
`QuadraticMap.IsometryEquiv Q Q`: what it lacks is the observation that they form a subgroup of the
linear automorphism group `M ≃ₗ[R] M`, and hence a group to act with.

This file supplies that subgroup, together with its determinant-one subgroup and the reflections in
vectors of invertible norm, which fix the kernel of `polar Q v` (the hyperplane `v ^ ⊥` when `2` is
invertible). The orthogonal group is the target of the
twisted-conjugation homomorphism out of the Pin group, so it is the object the Pin/Spin double
covers are stated against, and the reflections are the generators into which the Cartan-Dieudonné
theorem `TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq` factors an orthogonal
automorphism. The structural declarations and reflections
defined using an invertible norm hold over an arbitrary commutative ring. The coefficient-spelling
lemmas assume a field, and the second spelling also requires `2 ≠ 0`. The equal-norm dichotomy
and Witt transitivity assume a field in which `2` is nonzero. The
characteristic restriction is not incidental: in characteristic two `polar Q v v = 2 • Q v`
vanishes, so `v` lies in the kernel of `polar Q v`, `reflection Q v` fixes `v`, and it is not a
reflection in a complement of `v`. Over a field it is a transvection when `polar Q v ≠ 0` and the
identity when `polar Q v = 0`; over a general ring it can be the identity in other cases too.

## Main definitions

* `TauCeti.QuadraticMap.orthogonalGroup Q`: the `Q`-preserving linear automorphisms of `M`, as a
  subgroup of `M ≃ₗ[R] M`.
* `TauCeti.QuadraticMap.specialOrthogonalGroup Q`: its determinant-one subgroup.
* `QuadraticMap.orthogonalDet Q`: the determinant `O(Q) →* Rˣ`.
* `QuadraticMap.specialOrthogonalWithin Q`: its kernel, the determinant-one subgroup
  regarded as a subgroup of `orthogonalGroup Q` rather than of `M ≃ₗ[R] M`, with
  `QuadraticMap.specialOrthogonalToOrthogonal Q : SO(Q) →* O(Q)` and
  `QuadraticMap.specialOrthogonalWithinEquiv Q` relating the two spellings.
* `QuadraticMap.specialOrthogonalToGeneralLinear Q`: the faithful coordinate inclusion of
  a special orthogonal group into matrix `GL`.
* `QuadraticMap.orthogonalToGeneralLinear Q`: the corresponding faithful coordinate
  inclusion of the full orthogonal group into matrix `GL`.
* `TauCeti.QuadraticMap.reflection Q v`: the reflection in a vector `v` with `Q v` invertible, built
  from Mathlib's `Module.reflection`; it is the reflection in the hyperplane `v ^ ⊥` when `2` is
  invertible.
* `TauCeti.QuadraticMap.reflectionOrthogonal Q v`: the same reflection bundled as an element of
  `orthogonalGroup Q`, so that statements about products of reflections and about the ranges of the
  Pin and Spin actions can name it. `TauCeti.QuadraticMap.reflectionOrthogonal_mul_self` and
  `TauCeti.QuadraticMap.reflectionOrthogonal_inv` are its group-level involution facts.
* `TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero Q v hv`: over a field, the same reflection
  for a vector with `hv : Q v ≠ 0`, for statements quantifying over vectors of nonzero norm, with
  its formula, its fixed vectors, its involution facts
  `TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero_mul_self` and
  `TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero_inv`, and its compatibility with restriction
  to a submodule.
* `QuadraticMap.negOrthogonal Q`: the isometry `x ↦ -x`, as an element of
  `orthogonalGroup Q`.

## Main results

* `TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup`: an orthogonal automorphism preserves
  polarization and the orthogonality relation
  (`isOrtho_iff_of_mem_orthogonalGroup`). As soon as `2` acts injectively on the target the
  converse holds, `TauCeti.QuadraticMap.mem_orthogonalGroup_iff_polar`, which is the usual
  identification of the isometries of a quadratic form with the isometries of its polar bilinear
  form. At the level of groups this is
  `TauCeti.QuadraticMap.orthogonalGroup_eq_isometryGroup_polarBilin`: `O(Q)` is the isometry group
  `LinearMap.isometryGroup` of `Q.polarBilin`, so the bilinear-form API applies to it. Its
  determinant-one counterpart is
  `TauCeti.QuadraticMap.specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin`.
* `TauCeti.QuadraticMap.orthogonalGroup.coe_mul_apply` and
  `TauCeti.QuadraticMap.orthogonalGroup.inv_apply_eq_of_apply_eq`: the group operations of
  `orthogonalGroup Q` act on vectors by composition and inversion.
* `TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv`: the underlying set of the orthogonal
  group is Mathlib's type of self-isometries `Q.IsometryEquiv Q`. This is the compatibility with the
  Mathlib vocabulary; the point of `orthogonalGroup` is the group structure, which
  `QuadraticMap.IsometryEquiv` does not carry.
* `QuadraticMap.IsometryEquiv.orthogonalGroupCongr`: isometric quadratic maps have isomorphic
  orthogonal groups. Over an algebraically closed field this is what makes `O(Q)` of a
  nondegenerate form depend only on the rank of `Q`. The transport respects identity, composition,
  and inverses (`QuadraticMap.IsometryEquiv.orthogonalGroupCongr_refl`,
  `QuadraticMap.IsometryEquiv.orthogonalGroupCongr_trans`,
  `QuadraticMap.IsometryEquiv.orthogonalGroupCongr_symm`) and preserves the determinant
  (`QuadraticMap.IsometryEquiv.orthogonalDet_orthogonalGroupCongr`).
* `QuadraticMap.IsometryEquiv.specialOrthogonalGroupCongr`: isometric quadratic maps have isomorphic
  special orthogonal groups as well, functorially and compatibly with the inclusion into the full
  orthogonal group.
* `TauCeti.QuadraticMap.reflection_mem_orthogonalGroup`: the reflection in a vector of invertible
  norm is orthogonal; `TauCeti.QuadraticMap.reflection_mul_self` says it is an involution, and
  `TauCeti.QuadraticMap.reflection_apply_of_isOrtho` that it fixes every vector orthogonal to `v`,
  `TauCeti.QuadraticMap.reflection_smul_eq` that rescaling by a scalar keeping the norm invertible
  does not change it, and `TauCeti.QuadraticMap.det_reflection` computes its determinant on a
  finite free module. In characteristic two it is the transvection
  `y ↦ y + (polar Q v y / Q v) • v` (`TauCeti.QuadraticMap.reflection_apply_of_charTwo`,
  `TauCeti.QuadraticMap.reflectionOrthogonal_apply_of_charTwo`).
  These are the factors in the Cartan-Dieudonné theorem
  `TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq` (a field of characteristic not
  two, a nondegenerate form, finite dimension; none of that is assumed here), and the image of the
  Pin group's generating vectors under twisted conjugation.
* `TauCeti.QuadraticMap.reflection_map` and
  `TauCeti.QuadraticMap.orthogonalGroupCongr_reflectionOrthogonal`: an isometric equivalence `e`
  carries the reflection in `v` to the reflection in `e v`; inside `O(Q)` this is the conjugation
  law `g τ_v g⁻¹ = τ_{g v}`, `TauCeti.QuadraticMap.mul_reflectionOrthogonal_mul_inv`.
* `QuadraticForm.polar_div_eq_two_mul_polar_div_polar`: over a field with `2 ≠ 0`, the
  reflection coefficient `polar Q v x / Q v` equals `2 * polar Q v x / polar Q v v`, so the two
  spellings of the reflection in the literature
  (`TauCeti.QuadraticMap.reflection_apply_eq_sub_div` and
  `TauCeti.QuadraticMap.reflection_apply_eq_sub_two_mul_div`) are the same map.
* `QuadraticForm.mixedReflectionFormula_apply_self`: the incorrect mixed convention with
  coefficient `2 * polar Q v v / Q v` sends `v` to `-3 • v`.
* `QuadraticMap.exists_isometryEquiv_apply_eq_of_map_eq`: **Witt transitivity**, the orthogonal
  group acts transitively on the vectors of a fixed nonzero value, by reflecting in `x - y` or in
  `x + y`.
* `QuadraticMap.reflectionTransport`: a specified transport between equal nonzero norm vectors,
  with its one-reflection and two-reflection characteristic equations. No nondegeneracy or
  finite-dimensionality is needed.
* `TauCeti.QuadraticMap.specialOrthogonalGroup_normal`: `SO(Q)` is normal in `O(Q)`, being the
  kernel of the determinant restricted there.
* `TauCeti.QuadraticMap.orthogonalDet_sq`: if the polar form is left-separating on a finite free
  module over a domain, every orthogonal automorphism has determinant squaring to one.
* `TauCeti.QuadraticMap.orthogonalDet_eq_one_or_eq_neg_one`: under the same hypotheses, every
  orthogonal determinant is `1` or `-1`.
* `TauCeti.QuadraticMap.finiteIndex_specialOrthogonalWithin`: under the same hypotheses, `SO(Q)`
  has finite index in `O(Q)`.
* `TauCeti.QuadraticMap.range_orthogonalDet` and
  `TauCeti.QuadraticMap.index_specialOrthogonalWithin`: for a nondegenerate form on a nonzero
  finite-dimensional space over a field of characteristic not two, the determinant takes exactly the
  values `±1`, so `SO(Q)` has index two in `O(Q)`; on the zero space the two coincide,
  `QuadraticMap.specialOrthogonalWithin_eq_top`.
* `TauCeti.QuadraticMap.range_orthogonalGroup_toLinearMap`: on a finite free module over a domain,
  if the polar form separates points, the underlying maps of `O(Q)` are exactly the endomorphisms
  preserving `Q`; `exists_orthogonalGroup_toLinearMap_eq` gives the lift.

## Implementation notes

`orthogonalGroup` is defined for a `QuadraticMap R M N` valued in an arbitrary module `N`, since
preserving `Q` makes sense at that generality. The file is therefore laid out by hypothesis
strength: the group itself, its identification with `IsometryEquiv`, and its transport along an
isometric equivalence need only a `CommSemiring` and additive monoids; the polarization needs
subtraction in `M` and `N`, since `QuadraticMap.polar` is stated for `[AddCommGroup M]
[AddCommGroup N]`, but still no more than a `CommSemiring`; the determinant needs `M` to be an
additive group over a `CommRing`, and the
reflections need to divide by `Q v` and so are stated for a `QuadraticForm R M`, that is, for
`N = R`. The `ReflectionField` section divides by `Q v` over a field; its second coefficient
spelling also assumes `2 ≠ 0`. The closing Cartan--Dieudonne dichotomy assumes a field, a nonzero
common quadratic value, and `2 ≠ 0`.
The determinant's square needs a separating polar form on a finite free module over a domain, and
its range and index a nondegenerate form on a nonzero finite-dimensional space over a field in
which `2 ≠ 0`.
The endomorphism characterization needs a separating polar form on a finite free module over a
domain.

## References

* J.-P. Serre, *A Course in Arithmetic* (1973), Chapter IV.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §2.
* E. Artin, *Geometric Algebra* (1957), Chapter III.
* O. T. O'Meara, *Introduction to Quadratic Forms* (1963), §43.
  The endomorphism characterization below is the algebraic observation in this section.
-/

public section

open QuadraticMap
open scoped Matrix

universe u v w

namespace TauCeti

namespace QuadraticMap

section CommSemiring

variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The orthogonal group of a quadratic map: the linear automorphisms of `M` that preserve `Q`.

Mathlib's `Matrix.orthogonalGroup n R` is a coordinate version of this for the standard form on
`n → R`: its matrices preserve `x ↦ ∑ i, x i ^ 2`, and are all of its isometries as soon as `2` is
not a zero divisor in `R`. `QuadraticMap.IsometryEquiv Q Q` is the same underlying set as
`orthogonalGroup Q` (see `orthogonalGroupEquivIsometryEquiv`) but carries no group structure. -/
def orthogonalGroup (Q : QuadraticMap R M N) : Subgroup (M ≃ₗ[R] M) where
  carrier := {f | ∀ m, Q (f m) = Q m}
  one_mem' _ := rfl
  mul_mem' hf hg m := (hf _).trans (hg m)
  inv_mem' {f} hf m := by
    have h := hf (f.symm m)
    rwa [f.apply_symm_apply, eq_comm] at h

variable {Q : QuadraticMap R M N}

@[simp]
theorem mem_orthogonalGroup_iff {f : M ≃ₗ[R] M} :
    f ∈ orthogonalGroup Q ↔ ∀ m, Q (f m) = Q m := Iff.rfl

/-- The defining property of an orthogonal automorphism, in the form in which it rewrites.

This is deliberately not a `simp` lemma: its left-hand side `Q (f m)` matches every application
of every quadratic map to every linear equivalence, and discharging the side goal
`f ∈ orthogonalGroup Q` unfolds through `mem_orthogonalGroup_iff` to `∀ m, Q (f m) = Q m`, which
this lemma applies to again. Name it explicitly in the `simp` calls that want it. -/
theorem map_app_of_mem_orthogonalGroup {f : M ≃ₗ[R] M} (hf : f ∈ orthogonalGroup Q) (m : M) :
    Q (f m) = Q m := hf m

/-- An orthogonal automorphism preserves orthogonality of vectors. -/
@[simp]
theorem isOrtho_iff_of_mem_orthogonalGroup {f : M ≃ₗ[R] M} (hf : f ∈ orthogonalGroup Q) (x y : M) :
    Q.IsOrtho (f x) (f y) ↔ Q.IsOrtho x y := by
  simp only [isOrtho_def, ← map_add, map_app_of_mem_orthogonalGroup hf]

/-- The product in `orthogonalGroup Q` acts on vectors by composition. -/
theorem orthogonalGroup.coe_mul_apply (g h : orthogonalGroup Q) (x : M) :
    ((g * h : orthogonalGroup Q) : M ≃ₗ[R] M) x = (g : M ≃ₗ[R] M) ((h : M ≃ₗ[R] M) x) := by
  rw [Subgroup.coe_mul, mul_apply_eq_comp]

/-- An orthogonal automorphism sending `x` to `y` has inverse sending `y` back to `x`. -/
theorem orthogonalGroup.inv_apply_eq_of_apply_eq {g : orthogonalGroup Q} {x y : M}
    (h : (g : M ≃ₗ[R] M) x = y) : ((g⁻¹ : orthogonalGroup Q) : M ≃ₗ[R] M) y = x := by
  rw [← h, ← orthogonalGroup.coe_mul_apply, inv_mul_cancel, Subgroup.coe_one, one_apply_eq_self]

/-- The orthogonal group of `Q`, as a set, is Mathlib's type of self-isometries of `Q`. The content
of `orthogonalGroup` is the group structure, which `QuadraticMap.IsometryEquiv` does not carry. -/
def orthogonalGroupEquivIsometryEquiv (Q : QuadraticMap R M N) :
    orthogonalGroup Q ≃ Q.IsometryEquiv Q where
  toFun f := { (f : M ≃ₗ[R] M) with map_app' := mem_orthogonalGroup_iff.mp f.property }
  invFun e := ⟨(e : M ≃ₗ[R] M), mem_orthogonalGroup_iff.mpr e.map_app⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_orthogonalGroupEquivIsometryEquiv (Q : QuadraticMap R M N) (f : orthogonalGroup Q) :
    ⇑(orthogonalGroupEquivIsometryEquiv Q f) = ⇑(f : M ≃ₗ[R] M) := by
  simp only [orthogonalGroupEquivIsometryEquiv]
  rfl

@[simp]
theorem coe_orthogonalGroupEquivIsometryEquiv_symm (Q : QuadraticMap R M N)
    (e : Q.IsometryEquiv Q) :
    (((orthogonalGroupEquivIsometryEquiv Q).symm e : M ≃ₗ[R] M) : M → M) = ⇑e := by
  simp [orthogonalGroupEquivIsometryEquiv]

end CommSemiring

end QuadraticMap

/-- Negating a quadratic map does not change its orthogonal group. -/
@[simp]
theorem orthogonalGroup_neg {R : Type u} {M : Type v} {N : Type w} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {Q : QuadraticMap R M N} :
    QuadraticMap.orthogonalGroup (-Q) = QuadraticMap.orthogonalGroup Q := by
  ext g
  simp

end TauCeti

namespace QuadraticMap.IsometryEquiv

section Congr

variable {R : Type u} {M₁ : Type*} {M₂ : Type*} {M₃ : Type*} {N : Type w}
  [CommSemiring R]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
  {Q₃ : QuadraticMap R M₃ N}

open TauCeti.QuadraticMap (orthogonalGroup mem_orthogonalGroup_iff)

/-- Conjugation by an isometric equivalence carries `O(Q₁)` onto `O(Q₂)`. -/
private theorem map_orthogonalGroup (e : Q₁.IsometryEquiv Q₂) :
    (orthogonalGroup Q₁).map (LinearEquiv.autCongr e.toLinearEquiv : _ →* _)
      = orthogonalGroup Q₂ := by
  have key : ∀ x : M₁, Q₂ (e.toLinearEquiv x) = Q₁ x := e.map_app
  have key' : ∀ x : M₂, Q₁ (e.toLinearEquiv.symm x) = Q₂ x := fun x => by
    rw [← key (e.toLinearEquiv.symm x), e.toLinearEquiv.apply_symm_apply]
  ext g
  simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, mem_orthogonalGroup_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩ m
    rw [LinearEquiv.autCongr_apply_apply, key, hf, key']
  · refine fun hg => ⟨(LinearEquiv.autCongr e.toLinearEquiv).symm g, fun m => ?_,
      (LinearEquiv.autCongr e.toLinearEquiv).apply_symm_apply g⟩
    rw [LinearEquiv.autCongr_symm_apply_apply, key', hg, key]

/-- Isometric quadratic maps have isomorphic orthogonal groups: conjugation by an isometric
equivalence `e : Q₁.IsometryEquiv Q₂` carries `O(Q₁)` onto `O(Q₂)`.

Over an algebraically closed field every nondegenerate quadratic form of a given rank is isometric
to every other, so this is what makes `O(Q)` depend on the rank alone. -/
def orthogonalGroupCongr (e : Q₁.IsometryEquiv Q₂) :
    orthogonalGroup Q₁ ≃* orthogonalGroup Q₂ :=
  TauCeti.Subgroup.congrOfMapEq (LinearEquiv.autCongr e.toLinearEquiv) (map_orthogonalGroup e)

@[simp]
theorem coe_orthogonalGroupCongr_apply (e : Q₁.IsometryEquiv Q₂) (f : orthogonalGroup Q₁) (m : M₂) :
    (e.orthogonalGroupCongr f : M₂ ≃ₗ[R] M₂) m
      = e ((f : M₁ ≃ₗ[R] M₁) (e.symm m)) := by
  simp [orthogonalGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply,
    LinearEquiv.autCongr_apply_apply]

@[simp]
theorem coe_orthogonalGroupCongr_symm_apply (e : Q₁.IsometryEquiv Q₂) (g : orthogonalGroup Q₂)
    (m : M₁) : ((e.orthogonalGroupCongr).symm g : M₁ ≃ₗ[R] M₁) m
      = e.symm ((g : M₂ ≃ₗ[R] M₂) (e m)) := by
  simp only [orthogonalGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_symm_apply,
    LinearEquiv.autCongr_symm_apply_apply, coe_toLinearEquiv, coe_symm_toLinearEquiv]

/-- Transporting the orthogonal group along the identity isometry is the identity equivalence. -/
@[simp]
theorem orthogonalGroupCongr_refl :
    (QuadraticMap.IsometryEquiv.refl Q₁).orthogonalGroupCongr =
      MulEquiv.refl (orthogonalGroup Q₁) := by
  ext g m
  simp
  rfl

/-- Orthogonal-group transport respects composition of isometries. -/
@[simp]
theorem orthogonalGroupCongr_trans
    (e₁₂ : Q₁.IsometryEquiv Q₂) (e₂₃ : Q₂.IsometryEquiv Q₃) :
    (e₁₂.trans e₂₃).orthogonalGroupCongr =
      e₁₂.orthogonalGroupCongr.trans e₂₃.orthogonalGroupCongr := by
  ext g m
  simp
  rfl

/-- Inverting orthogonal-group transport is transport along the inverse isometry. -/
theorem orthogonalGroupCongr_symm
    (e : Q₁.IsometryEquiv Q₂) :
    e.orthogonalGroupCongr.symm = e.symm.orthogonalGroupCongr := by
  ext g m
  simp

end Congr

end QuadraticMap.IsometryEquiv

namespace TauCeti

namespace QuadraticMap

section Polar

variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {Q : QuadraticMap R M N}

/-- An orthogonal automorphism preserves the polarization of `Q`, because the polarization is
built from `Q` and the additive structure alone. -/
@[simp]
theorem polar_apply_of_mem_orthogonalGroup {f : M ≃ₗ[R] M} (hf : f ∈ orthogonalGroup Q) (x y : M) :
    polar Q (f x) (f y) = polar Q x y := by
  simp only [QuadraticMap.polar, ← map_add, map_app_of_mem_orthogonalGroup hf]

/-- As soon as `2` acts injectively on the target, preserving the polarization is the same as
preserving the quadratic map: an automorphism is orthogonal exactly when it is an isometry of the
polar bilinear form.

Only injectivity is needed, not invertibility of `2`, so this covers integral forms as well: over
`ℤ`, or more generally whenever `N` is `2`-torsion-free, `2` is not a unit but the polarization
still determines `Q`. When `2` is invertible in `R` the hypothesis is
`(isUnit_of_invertible (2 : R)).isSMulRegular N`. Some such hypothesis is needed: in characteristic
two the polarization forgets `Q` entirely on the diagonal. -/
theorem mem_orthogonalGroup_iff_polar (h2 : IsSMulRegular N (2 : R)) {f : M ≃ₗ[R] M} :
    f ∈ orthogonalGroup Q ↔ ∀ x y, polar Q (f x) (f y) = polar Q x y := by
  refine ⟨polar_apply_of_mem_orthogonalGroup, fun h m => ?_⟩
  -- Mathlib's `polar_self` is stated over a `CommRing`; the diagonal identity itself needs only
  -- `QuadraticMap.map_add_self`, which holds over a `CommSemiring`.
  have key : ∀ x : M, (2 : R) • Q x = polar Q x x := fun x => by
    rw [two_smul]
    simp only [QuadraticMap.polar, QuadraticMap.map_add_self]
    abel
  exact h2 ((key (f m)).trans ((h m m).trans (key m).symm))

end Polar

section PolarBilin

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The orthogonal group of a quadratic form is the isometry group of its polar bilinear form, as
soon as `2` is a regular scalar: `orthogonalGroup Q` and `LinearMap.isometryGroup
Q.polarBilin` are then two names for the same subgroup of `M ≃ₗ[R] M`, and the bilinear-form API —
the Gram-matrix criterion, `det ^ 2 = 1`, base change — applies to `O(Q)` through it. Some such
hypothesis is needed: in characteristic two the polarization forgets `Q` on the diagonal. -/
theorem orthogonalGroup_eq_isometryGroup_polarBilin (h2 : IsSMulRegular R (2 : R))
    (Q : QuadraticForm R M) :
    orthogonalGroup Q = LinearMap.isometryGroup Q.polarBilin := by
  ext f
  simp only [mem_orthogonalGroup_iff_polar h2, LinearMap.mem_isometryGroup_iff,
    QuadraticMap.polarBilin_apply_apply]

end PolarBilin

section Det

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The special orthogonal group: the orthogonal automorphisms of determinant one.

The determinant is Mathlib's `LinearEquiv.det`, which is `1` by convention on a module that is not
finite free; on such a module this subgroup is therefore all of `orthogonalGroup Q`. -/
noncomputable def specialOrthogonalGroup (Q : QuadraticMap R M N) :
    Subgroup (M ≃ₗ[R] M) :=
  orthogonalGroup Q ⊓ (LinearEquiv.det (R := R) (M := M)).ker

variable {Q : QuadraticMap R M N}

@[simp]
theorem mem_specialOrthogonalGroup_iff {f : M ≃ₗ[R] M} :
    f ∈ specialOrthogonalGroup Q ↔ f ∈ orthogonalGroup Q ∧ LinearEquiv.det f = 1 := Iff.rfl

/-- The determinant of an element of `SO(Q)` is one. -/
@[simp]
theorem det_coe_specialOrthogonalGroup (g : specialOrthogonalGroup Q) :
    LinearEquiv.det (g : M ≃ₗ[R] M) = 1 :=
  (mem_specialOrthogonalGroup_iff.mp g.property).2

theorem specialOrthogonalGroup_le_orthogonalGroup (Q : QuadraticMap R M N) :
    specialOrthogonalGroup Q ≤ orthogonalGroup Q := inf_le_left

/-- `SO(Q)` is normal in `O(Q)`: inside the orthogonal group it is the kernel of the determinant. -/
instance specialOrthogonalGroup_normal (Q : QuadraticMap R M N) :
    ((specialOrthogonalGroup Q).subgroupOf (orthogonalGroup Q)).Normal := by
  rw [specialOrthogonalGroup, Subgroup.inf_subgroupOf_left]
  infer_instance

section PolarBilin

variable (Q : QuadraticForm R M)

/-- When multiplication by two is injective, the special orthogonal group of a quadratic form is
the determinant-one isometry group of its polar bilinear form. This is the determinant-one
counterpart of `orthogonalGroup_eq_isometryGroup_polarBilin`. -/
theorem specialOrthogonalGroup_eq_specialIsometryGroup_polarBilin
    (h2 : IsSMulRegular R (2 : R)) :
    specialOrthogonalGroup Q = LinearMap.BilinForm.specialIsometryGroup Q.polarBilin := by
  ext g
  rw [mem_specialOrthogonalGroup_iff, LinearMap.BilinForm.mem_specialIsometryGroup_iff,
    orthogonalGroup_eq_isometryGroup_polarBilin h2]

/-- The canonical group isomorphism between `SO(Q)` and the determinant-one isometry group of the
polar bilinear form. -/
noncomputable def specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin
    (h2 : IsSMulRegular R (2 : R)) :
    specialOrthogonalGroup Q ≃* LinearMap.BilinForm.specialIsometryGroup Q.polarBilin :=
  MulEquiv.subgroupCongr (specialOrthogonalGroup_eq_specialIsometryGroup_polarBilin Q h2)

@[simp]
theorem coe_specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin_apply
    (h2 : IsSMulRegular R (2 : R)) (g : specialOrthogonalGroup Q) :
    (specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin Q h2 g : M ≃ₗ[R] M) = g := by
  simp [specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin]

@[simp]
theorem coe_specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin_symm_apply
    (h2 : IsSMulRegular R (2 : R)) (g : LinearMap.BilinForm.specialIsometryGroup Q.polarBilin) :
    ((specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin Q h2).symm g : M ≃ₗ[R] M) = g := by
  simp [specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin]

end PolarBilin

end Det

end QuadraticMap

end TauCeti

namespace QuadraticMap

@[simp]
theorem toLinearEquiv_orthogonalGroupEquivIsometryEquiv {R : Type*} {M : Type*} {N : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (Q : QuadraticMap R M N) (f : TauCeti.QuadraticMap.orthogonalGroup Q) :
    (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv Q f).toLinearEquiv = (f : M ≃ₗ[R] M) :=
  LinearEquiv.ext <| congrFun (TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv Q f)

section Neg

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommMonoid N] [Module R N] (Q : QuadraticMap R M N)

/-- Negation `x ↦ -x` preserves every quadratic map. -/
theorem neg_mem_orthogonalGroup : LinearEquiv.neg R ∈ TauCeti.QuadraticMap.orthogonalGroup Q :=
  fun m ↦ by simpa using Q.map_smul (-1) m

/-- The isometry `x ↦ -x`, as an element of the orthogonal group. On a faithful module, it differs
from `1` when `2 ≠ 0` (`QuadraticMap.negOrthogonal_ne_one`). On a free module of rank one over a
domain, it and `1` are the only isometries of a nonzero quadratic map valued in a torsion-free
module (`TauCeti.QuadraticMap.eq_one_or_eq_negOrthogonal_of_finrank_eq_one`). On any free module of
rank one it is the reflection in every vector of invertible norm
(`QuadraticMap.reflectionOrthogonal_eq_negOrthogonal_of_finrank_eq_one`). -/
def negOrthogonal : TauCeti.QuadraticMap.orthogonalGroup Q :=
  ⟨LinearEquiv.neg R, neg_mem_orthogonalGroup Q⟩

@[simp]
theorem coe_negOrthogonal : (negOrthogonal Q : M ≃ₗ[R] M) = LinearEquiv.neg R := by
  simp only [negOrthogonal]

/-- Negation is an involution of the orthogonal group. -/
@[simp]
theorem negOrthogonal_mul_self : negOrthogonal Q * negOrthogonal Q = 1 :=
  Subtype.ext <| LinearEquiv.ext fun m ↦ by simp

@[simp]
theorem negOrthogonal_inv : (negOrthogonal Q)⁻¹ = negOrthogonal Q :=
  inv_eq_of_mul_eq_one_left (negOrthogonal_mul_self Q)

/-- When `2 ≠ 0`, negation is a nontrivial isometry on a faithful module. -/
@[simp]
theorem negOrthogonal_ne_one [FaithfulSMul R M] [NeZero (2 : R)] : Q.negOrthogonal ≠ 1 := by
  intro h
  have hneg : (-1 : R) = 1 := eq_of_smul_eq_smul (α := M) fun m ↦ by
    simpa using congrArg
      (fun g : TauCeti.QuadraticMap.orthogonalGroup Q ↦ (g : M ≃ₗ[R] M) m) h
  exact NeZero.ne (2 : R) (by simpa only [one_add_one_eq_two] using neg_eq_iff_add_eq_zero.mp hneg)

end Neg

section Det

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]

variable {Q : QuadraticMap R M N}

/-- The determinant of an orthogonal automorphism, as a homomorphism `O(Q) →* Rˣ`. -/
noncomputable def orthogonalDet (Q : QuadraticMap R M N) :
    TauCeti.QuadraticMap.orthogonalGroup Q →* Rˣ :=
  LinearEquiv.det.comp (TauCeti.QuadraticMap.orthogonalGroup Q).subtype

@[simp]
theorem orthogonalDet_apply (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    orthogonalDet Q g = LinearEquiv.det (g : M ≃ₗ[R] M) := (rfl)

/-- The determinant-one subgroup of `O(Q)`, as a subgroup **of `orthogonalGroup Q`**: the kernel
of `orthogonalDet Q`. By contrast `specialOrthogonalGroup Q` is a subgroup of `M ≃ₗ[R] M`; the
two are identified by `specialOrthogonalWithin_eq_subgroupOf` and
`specialOrthogonalWithinEquiv`. -/
noncomputable def specialOrthogonalWithin (Q : QuadraticMap R M N) :
    Subgroup (TauCeti.QuadraticMap.orthogonalGroup Q) :=
  (orthogonalDet Q).ker

@[simp]
theorem mem_specialOrthogonalWithin_iff {g : TauCeti.QuadraticMap.orthogonalGroup Q} :
    g ∈ specialOrthogonalWithin Q ↔ LinearEquiv.det (g : M ≃ₗ[R] M) = 1 := Iff.rfl

/-- `specialOrthogonalWithin Q` is the special orthogonal group pulled back to `O(Q)`. -/
theorem specialOrthogonalWithin_eq_subgroupOf :
    specialOrthogonalWithin Q =
      (TauCeti.QuadraticMap.specialOrthogonalGroup Q).subgroupOf
        (TauCeti.QuadraticMap.orthogonalGroup Q) := by
  ext g
  simp [Subgroup.mem_subgroupOf, g.property]

/-- The inclusion `SO(Q) →* O(Q)`. -/
noncomputable def specialOrthogonalToOrthogonal (Q : QuadraticMap R M N) :
    TauCeti.QuadraticMap.specialOrthogonalGroup Q →* TauCeti.QuadraticMap.orthogonalGroup Q :=
  Subgroup.inclusion (TauCeti.QuadraticMap.specialOrthogonalGroup_le_orthogonalGroup Q)

@[simp]
theorem coe_specialOrthogonalToOrthogonal (g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
    ((specialOrthogonalToOrthogonal Q g : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) =
      g := (rfl)

/-- The orthogonal determinant of an element of `SO(Q)` is one. -/
theorem orthogonalDet_specialOrthogonalToOrthogonal
    (g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
    orthogonalDet Q (specialOrthogonalToOrthogonal Q g) = 1 := by
  rw [orthogonalDet_apply, coe_specialOrthogonalToOrthogonal,
    TauCeti.QuadraticMap.det_coe_specialOrthogonalGroup]

theorem specialOrthogonalToOrthogonal_injective :
    Function.Injective (specialOrthogonalToOrthogonal Q) :=
  Subgroup.inclusion_injective _

/-- The image of `SO(Q)` in `O(Q)` is exactly the determinant kernel. -/
@[simp]
theorem range_specialOrthogonalToOrthogonal :
    (specialOrthogonalToOrthogonal Q).range = specialOrthogonalWithin Q := by
  rw [specialOrthogonalWithin_eq_subgroupOf, specialOrthogonalToOrthogonal,
    Subgroup.inclusion_range]

/-- The determinant kernel inside `O(Q)` is canonically isomorphic to `SO(Q)`. -/
noncomputable def specialOrthogonalWithinEquiv (Q : QuadraticMap R M N) :
    specialOrthogonalWithin Q ≃* TauCeti.QuadraticMap.specialOrthogonalGroup Q :=
  (MulEquiv.subgroupCongr specialOrthogonalWithin_eq_subgroupOf).trans
    (Subgroup.subgroupOfEquivOfLe
      (TauCeti.QuadraticMap.specialOrthogonalGroup_le_orthogonalGroup Q))

@[simp]
theorem coe_specialOrthogonalWithinEquiv_apply (g : specialOrthogonalWithin Q) :
    ((specialOrthogonalWithinEquiv Q g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        M ≃ₗ[R] M) =
      ((g : TauCeti.QuadraticMap.orthogonalGroup Q) : M ≃ₗ[R] M) := by
  simp [specialOrthogonalWithinEquiv, Subgroup.subgroupOfEquivOfLe]

@[simp]
theorem coe_specialOrthogonalWithinEquiv_symm_apply
    (g : TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
    (((specialOrthogonalWithinEquiv Q).symm g : specialOrthogonalWithin Q) :
        TauCeti.QuadraticMap.orthogonalGroup Q) =
      specialOrthogonalToOrthogonal Q g := by
  ext1
  simp [specialOrthogonalWithinEquiv, Subgroup.subgroupOfEquivOfLe]

/-- On a zero module the determinant kernel is all of `O(Q)`, both groups being trivial; this is
the case excluded from `index_specialOrthogonalWithin`. -/
theorem specialOrthogonalWithin_eq_top [Subsingleton M] : specialOrthogonalWithin Q = ⊤ :=
  Subsingleton.elim _ _

end Det

end QuadraticMap

namespace QuadraticMap.IsometryEquiv

section SpecialCongr

variable {R : Type u} {M₁ : Type*} {M₂ : Type*} {M₃ : Type*} {N : Type w} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommMonoid N] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
  {Q₃ : QuadraticMap R M₃ N}

open TauCeti.QuadraticMap (orthogonalGroup specialOrthogonalGroup
  mem_specialOrthogonalGroup_iff)

/-- Conjugation by an isometric equivalence carries `SO(Q₁)` onto `SO(Q₂)`. -/
private theorem map_specialOrthogonalGroup (e : Q₁.IsometryEquiv Q₂) :
    (specialOrthogonalGroup Q₁).map (LinearEquiv.autCongr e.toLinearEquiv : _ →* _) =
      specialOrthogonalGroup Q₂ := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, mem_specialOrthogonalGroup_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    constructor
    · rw [← map_orthogonalGroup e]
      exact Subgroup.mem_map_of_mem _ hf.1
    · -- Restate `autCongr` through Mathlib's special-linear congruence.
      rw [LinearEquiv.autCongr_apply]
      exact (SpecialLinearGroup.congr_linearEquiv e.toLinearEquiv ⟨f, hf.2⟩).prop
  · intro hg
    refine ⟨(LinearEquiv.autCongr e.toLinearEquiv).symm g, ?_,
      (LinearEquiv.autCongr e.toLinearEquiv).apply_symm_apply g⟩
    constructor
    · rw [← Subgroup.mem_map_equiv, MulEquiv.toMonoidHom_eq_coe, map_orthogonalGroup e]
      exact hg.1
    · -- Restate inverse `autCongr` through Mathlib's special-linear congruence.
      rw [LinearEquiv.autCongr_symm_apply]
      exact (SpecialLinearGroup.congr_linearEquiv e.toLinearEquiv.symm ⟨g, hg.2⟩).prop

/-- Isometric quadratic maps have isomorphic special orthogonal groups: conjugation by an
isometric equivalence `e : Q₁.IsometryEquiv Q₂` carries `SO(Q₁)` onto `SO(Q₂)`. -/
noncomputable def specialOrthogonalGroupCongr
    (e : Q₁.IsometryEquiv Q₂) :
    specialOrthogonalGroup Q₁ ≃* specialOrthogonalGroup Q₂ :=
  TauCeti.Subgroup.congrOfMapEq (LinearEquiv.autCongr e.toLinearEquiv)
    (map_specialOrthogonalGroup e)

/-- Evaluating special-orthogonal transport is conjugation by the isometry `e`. -/
@[simp]
theorem coe_specialOrthogonalGroupCongr_apply
    (e : Q₁.IsometryEquiv Q₂) (f : specialOrthogonalGroup Q₁) (m : M₂) :
    (e.specialOrthogonalGroupCongr f : M₂ ≃ₗ[R] M₂) m =
      e ((f : M₁ ≃ₗ[R] M₁) (e.symm m)) := by
  simp only [specialOrthogonalGroupCongr,
    TauCeti.Subgroup.coe_congrOfMapEq_apply,
    LinearEquiv.autCongr_apply_apply]
  rfl

/-- Evaluating inverse special-orthogonal transport is conjugation by the inverse isometry
`e.symm`. -/
@[simp]
theorem coe_specialOrthogonalGroupCongr_symm_apply
    (e : Q₁.IsometryEquiv Q₂) (g : specialOrthogonalGroup Q₂) (m : M₁) :
    (e.specialOrthogonalGroupCongr.symm g : M₁ ≃ₗ[R] M₁) m =
      e.symm ((g : M₂ ≃ₗ[R] M₂) (e m)) := by
  simp only [specialOrthogonalGroupCongr,
    TauCeti.Subgroup.coe_congrOfMapEq_symm_apply,
    LinearEquiv.autCongr_symm_apply_apply]
  rfl

/-- Transporting an orthogonal automorphism along an isometry preserves its determinant.

This has high simplifier priority so it fires before the general `orthogonalDet_apply` projection
lemma hides the transport. -/
@[simp high]
theorem orthogonalDet_orthogonalGroupCongr
    (e : Q₁.IsometryEquiv Q₂) (g : orthogonalGroup Q₁) :
    orthogonalDet Q₂ (e.orthogonalGroupCongr g) =
      orthogonalDet Q₁ g := by
  rw [orthogonalDet_apply, orthogonalDet_apply]
  calc
    LinearEquiv.det ((e.orthogonalGroupCongr g : orthogonalGroup Q₂) : M₂ ≃ₗ[R] M₂) =
        LinearEquiv.det ((e.toLinearEquiv.symm.trans (g : M₁ ≃ₗ[R] M₁)).trans
          e.toLinearEquiv) := by
      apply congrArg LinearEquiv.det
      ext m
      rw [coe_orthogonalGroupCongr_apply]
      rfl
    _ = LinearEquiv.det (g : M₁ ≃ₗ[R] M₁) := LinearEquiv.det_conj _ _

/-- Transport of special orthogonal groups commutes with their inclusions into the full
orthogonal groups. -/
@[simp]
theorem specialOrthogonalToOrthogonal_specialOrthogonalGroupCongr
    (e : Q₁.IsometryEquiv Q₂) (g : specialOrthogonalGroup Q₁) :
    specialOrthogonalToOrthogonal Q₂
        (e.specialOrthogonalGroupCongr g) =
      e.orthogonalGroupCongr (specialOrthogonalToOrthogonal Q₁ g) := by
  apply Subtype.ext
  ext m
  simp

/-- Transporting the special orthogonal group along the identity isometry is the identity
equivalence. -/
@[simp]
theorem specialOrthogonalGroupCongr_refl :
    (QuadraticMap.IsometryEquiv.refl Q₁).specialOrthogonalGroupCongr =
      MulEquiv.refl (specialOrthogonalGroup Q₁) := by
  ext g m
  simp
  rfl

/-- Special-orthogonal-group transport respects composition of isometries. -/
@[simp]
theorem specialOrthogonalGroupCongr_trans
    (e₁₂ : Q₁.IsometryEquiv Q₂) (e₂₃ : Q₂.IsometryEquiv Q₃) :
    (e₁₂.trans e₂₃).specialOrthogonalGroupCongr =
      e₁₂.specialOrthogonalGroupCongr.trans e₂₃.specialOrthogonalGroupCongr := by
  ext g m
  simp
  rfl

/-- Inverting special-orthogonal-group transport is transport along the inverse isometry. -/
theorem specialOrthogonalGroupCongr_symm
    (e : Q₁.IsometryEquiv Q₂) :
    e.specialOrthogonalGroupCongr.symm = e.symm.specialOrthogonalGroupCongr := by
  ext g m
  simp

end SpecialCongr

end QuadraticMap.IsometryEquiv

namespace QuadraticMap

open TauCeti.QuadraticMap (orthogonalGroup specialOrthogonalGroup)
open TauCeti (matrixGeneralLinearEquiv matrixGeneralLinearEquiv_apply)

section Coordinate

variable {R : Type u} [CommSemiring R] {n : Type v} [Fintype n] [DecidableEq n]
  {N : Type w} [AddCommMonoid N] [Module R N]

/-- The coordinate inclusion of an orthogonal group into `GL(n, R)`. -/
def orthogonalToGeneralLinear
    (Q : QuadraticMap R (n → R) N) :
    orthogonalGroup Q →* Matrix.GeneralLinearGroup n R :=
  (matrixGeneralLinearEquiv (n := n) (R := R)).symm.toMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R)).symm.toMonoidHom.comp
      (orthogonalGroup Q).subtype)

/-- An orthogonal transformation acts through its usual coordinate matrix. -/
@[simp]
theorem orthogonalToGeneralLinear_apply
    (Q : QuadraticMap R (n → R) N) (g : orthogonalGroup Q) (i j : n) :
    orthogonalToGeneralLinear Q g i j =
      (g : (n → R) ≃ₗ[R] (n → R)) (Pi.single j 1) i := by
  calc
    _ = (Matrix.mulVec (orthogonalToGeneralLinear Q g : Matrix n n R)
        (Pi.single j 1)) i := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    _ = ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R)
        (matrixGeneralLinearEquiv (orthogonalToGeneralLinear Q g)))
          (Pi.single j 1)) i := by
      rw [matrixGeneralLinearEquiv_apply]
    _ = _ := by simp [orthogonalToGeneralLinear]

/-- The underlying matrix of the coordinate inclusion is the matrix of the linear equivalence. -/
@[simp]
theorem coe_orthogonalToGeneralLinear
    (Q : QuadraticMap R (n → R) N) (g : orthogonalGroup Q) :
    ((orthogonalToGeneralLinear Q g : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
      LinearMap.toMatrix' (g : (n → R) ≃ₗ[R] (n → R)).toLinearMap := by
  ext i j
  simp only [orthogonalToGeneralLinear_apply, LinearMap.toMatrix'_apply,
    LinearEquiv.coe_toLinearMap]

/-- The coordinate inclusion of an orthogonal group is injective. -/
theorem orthogonalToGeneralLinear_injective
    (Q : QuadraticMap R (n → R) N) :
    Function.Injective (orthogonalToGeneralLinear Q) :=
  (matrixGeneralLinearEquiv (n := n) (R := R)).symm.injective.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (n → R)).symm.injective.comp
      Subtype.coe_injective)

end Coordinate

section SpecialCoordinate

variable {R : Type u} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]
  {N : Type w} [AddCommMonoid N] [Module R N]

/-- The coordinate inclusion of a special orthogonal group into `GL(n, R)`. -/
noncomputable def specialOrthogonalToGeneralLinear
    (Q : QuadraticMap R (n → R) N) :
    specialOrthogonalGroup Q →* Matrix.GeneralLinearGroup n R :=
  (orthogonalToGeneralLinear Q).comp (specialOrthogonalToOrthogonal Q)

/-- A special orthogonal transformation acts through its usual coordinate matrix. -/
@[simp]
theorem specialOrthogonalToGeneralLinear_apply
    (Q : QuadraticMap R (n → R) N)
    (g : specialOrthogonalGroup Q) (i j : n) :
    specialOrthogonalToGeneralLinear Q g i j =
      (g : (n → R) ≃ₗ[R] (n → R)) (Pi.single j 1) i := by
  rw [specialOrthogonalToGeneralLinear, MonoidHom.comp_apply]
  rw [orthogonalToGeneralLinear_apply, coe_specialOrthogonalToOrthogonal]

/-- The underlying matrix of the special coordinate inclusion is the matrix of the linear
equivalence. -/
@[simp]
theorem coe_specialOrthogonalToGeneralLinear
    (Q : QuadraticMap R (n → R) N) (g : specialOrthogonalGroup Q) :
    ((specialOrthogonalToGeneralLinear Q g : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
      LinearMap.toMatrix' (g : (n → R) ≃ₗ[R] (n → R)).toLinearMap := by
  ext i j
  simp only [specialOrthogonalToGeneralLinear_apply, LinearMap.toMatrix'_apply,
    LinearEquiv.coe_toLinearMap]

/-- A special orthogonal transformation acts on coordinate vectors through its general-linear
matrix. -/
theorem specialOrthogonalToGeneralLinear_mulVec
    (Q : QuadraticMap R (n → R) N)
    (g : specialOrthogonalGroup Q) (v : n → R) :
    (((specialOrthogonalToGeneralLinear Q g : Matrix.GeneralLinearGroup n R) :
      Matrix n n R) *ᵥ v) = ((g : (n → R) ≃ₗ[R] (n → R)) v) := by
  rw [coe_specialOrthogonalToGeneralLinear, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap]

/-- The coordinate inclusion of a special orthogonal group is injective. -/
theorem specialOrthogonalToGeneralLinear_injective
    (Q : QuadraticMap R (n → R) N) :
    Function.Injective (specialOrthogonalToGeneralLinear Q) :=
  (orthogonalToGeneralLinear_injective Q).comp specialOrthogonalToOrthogonal_injective

end SpecialCoordinate

end QuadraticMap

namespace TauCeti

namespace QuadraticMap

section Reflection

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) (v : M) [Invertible (Q v)]

/-- The linear functional `y ↦ polar Q v y / Q v`, whose kernel the reflection in `v` fixes. It is
normalized so that it takes the value `2` at `v`, which is Mathlib's convention for
`Module.reflection`. -/
private def reflectionDual : Module.Dual R M := ⅟(Q v) • Q.polarBilin v

private theorem reflectionDual_apply (y : M) :
    reflectionDual Q v y = ⅟(Q v) * polar Q v y := by
  simp [reflectionDual]

private theorem reflectionDual_apply_self : reflectionDual Q v v = 2 := by
  rw [reflectionDual_apply, polar_self, two_nsmul, ← two_mul, ← mul_assoc, mul_right_comm,
    invOf_mul_self, one_mul]

/-- The reflection in a vector `v` of invertible norm: `y ↦ y - (polar Q v y / Q v) • v`. This is
Mathlib's `Module.reflection` for the functional `y ↦ polar Q v y / Q v`. When `2` is invertible it
is the reflection in the hyperplane `v ^ ⊥`. In characteristic two `v` lies in the kernel of
`polar Q v` and the map fixes `v`; over a field it is then a transvection, or the identity when
`polar Q v = 0`. -/
noncomputable def reflection : M ≃ₗ[R] M :=
  Module.reflection (reflectionDual_apply_self Q v)

theorem reflection_apply (y : M) :
    reflection Q v y = y - (⅟(Q v) * polar Q v y) • v := by
  rw [reflection, Module.reflection_apply, reflectionDual_apply]

/-- In characteristic two the reflection in `v` is the transvection
`y ↦ y + (polar Q v y / Q v) • v`. -/
theorem reflection_apply_of_charTwo [CharP R 2] (y : M) :
    reflection Q v y = y + (⅟(Q v) * polar Q v y) • v := by
  rw [reflection_apply, sub_eq_add_neg, ← neg_smul, CharTwo.neg_eq]

/-- Rescaling a vector of invertible norm by a scalar that keeps the norm invertible does not
change its quadratic reflection. -/
@[simp]
theorem reflection_smul_eq (a : R) [Invertible (Q (a • v))] :
    reflection Q (a • v) = reflection Q v := by
  have hcoeff : ⅟(Q (a • v)) * a * a = ⅟(Q v) := by
    rw [← mul_right_inj_of_invertible (c := Q v)]
    calc
      Q v * (⅟(Q (a • v)) * a * a) = ⅟(Q (a • v)) * (a * a * Q v) := by ring
      _ = ⅟(Q (a • v)) * Q (a • v) := by
        congr 1
        exact (QuadraticMap.map_smul Q a v).symm
      _ = 1 := invOf_mul_self _
      _ = Q v * ⅟(Q v) := (mul_invOf_self _).symm
  ext m
  rw [reflection_apply, reflection_apply, polar_smul_left]
  simp only [smul_eq_mul, smul_smul]
  congr 2
  calc
    ⅟(Q (a • v)) * (a * polar Q v m) * a =
        (⅟(Q (a • v)) * a * a) * polar Q v m := by ring
    _ = ⅟(Q v) * polar Q v m := by rw [hcoeff]

@[simp]
theorem reflection_apply_self : reflection Q v v = -v :=
  Module.reflection_apply_self _

/-- The reflection in `v` fixes the kernel of `polar Q v`. -/
theorem reflection_apply_of_polar_eq_zero {y : M} (hy : polar Q v y = 0) :
    reflection Q v y = y := by
  rw [reflection_apply, hy, mul_zero, zero_smul, sub_zero]

/-- The reflection in `v` fixes every vector orthogonal to `v`. When `2` is invertible, together
with `reflection_apply_self` this says it is the reflection in the hyperplane `v ^ ⊥`. -/
theorem reflection_apply_of_isOrtho {y : M} (hy : Q.IsOrtho v y) : reflection Q v y = y :=
  reflection_apply_of_polar_eq_zero Q v hy.polar_eq_zero

/-- A reflection is an involution, so it has order dividing two in the orthogonal group. -/
theorem reflection_mul_self : reflection Q v * reflection Q v = 1 :=
  LinearEquiv.ext fun y => Module.involutive_reflection _ y

/-- A reflection is its own inverse. -/
@[simp]
theorem reflection_inv : (reflection Q v)⁻¹ = reflection Q v :=
  Module.reflection_inv _

/-- A reflection is its own inverse, as a linear equivalence. -/
@[simp]
theorem reflection_symm : (reflection Q v).symm = reflection Q v :=
  Module.reflection_symm _

/-- The determinant of a reflection is `-1` on a finite free module. -/
@[simp]
theorem det_reflection [Module.Free R M] [Module.Finite R M] :
    LinearEquiv.det (reflection Q v) = (-1 : Rˣ) := by
  exact Module.det_reflection (reflectionDual_apply_self Q v)

/-- **Reflections are orthogonal.** These are the generators a Cartan-Dieudonné theorem writes an
orthogonal automorphism as a product of, over a field of characteristic not two, for a nondegenerate
form, in finite dimension; none of that is assumed here. In characteristic two `polar Q v v` is
`2 • Q v = 0`, so `v` lies in the kernel of `polar Q v` and `reflection Q v` fixes `v` (over a
field it is a transvection or the identity), which is why that theorem excludes characteristic
two. They are also the image of the
generating vectors of the Pin group under twisted conjugation. -/
theorem reflection_mem_orthogonalGroup : reflection Q v ∈ orthogonalGroup Q := by
  intro y
  rw [reflection_apply]
  set c : R := ⅟(Q v) * polar Q v y with hc
  have hcv : c * Q v = polar Q v y := by
    rw [hc, mul_comm (⅟(Q v)) (polar Q v y), mul_assoc, invOf_mul_self, mul_one]
  have hexp : Q (y - c • v) = Q y + c * (c * Q v) - c * polar Q v y := by
    rw [sub_eq_add_neg, QuadraticMap.map_add ⇑Q, QuadraticMap.map_neg, QuadraticMap.map_smul,
      polar_neg_right, polar_smul_right, QuadraticMap.polar_comm ⇑Q y v, smul_eq_mul, smul_eq_mul]
    ring
  rw [hexp, hcv, add_sub_cancel_right]

/-- The reflection in a vector of invertible norm, as an element of the orthogonal group.

`reflection_mem_orthogonalGroup` gives the membership; this bundles it, so that statements about
reflections inside `orthogonalGroup Q` — products of reflections, membership in the range of the
Pin and Spin actions, generation results — can name the group element instead of repeating the
anonymous constructor. -/
noncomputable def reflectionOrthogonal : orthogonalGroup Q :=
  ⟨reflection Q v, reflection_mem_orthogonalGroup Q v⟩

@[simp]
theorem coe_reflectionOrthogonal :
    (reflectionOrthogonal Q v : M ≃ₗ[R] M) = reflection Q v := by
  simp only [reflectionOrthogonal]

/-- In characteristic two the bundled reflection in `v` is the transvection
`y ↦ y + (polar Q v y / Q v) • v`. -/
theorem reflectionOrthogonal_apply_of_charTwo [CharP R 2] (y : M) :
    (reflectionOrthogonal Q v : M ≃ₗ[R] M) y = y + (⅟(Q v) * polar Q v y) • v := by
  rw [coe_reflectionOrthogonal, reflection_apply_of_charTwo]

/-- Rescaling the defining vector by a scalar that keeps its norm invertible does not change the
bundled orthogonal reflection. -/
@[simp]
theorem reflectionOrthogonal_smul_eq (a : R) [Invertible (Q (a • v))] :
    reflectionOrthogonal Q (a • v) = reflectionOrthogonal Q v := by
  apply Subtype.ext
  simp only [coe_reflectionOrthogonal]
  exact reflection_smul_eq Q v a

/-- The bundled reflection is an involution, so it has order dividing two in the orthogonal
group. -/
@[simp]
theorem reflectionOrthogonal_mul_self :
    reflectionOrthogonal Q v * reflectionOrthogonal Q v = 1 :=
  Subtype.ext <| by
    simp only [Subgroup.coe_mul, coe_reflectionOrthogonal, Subgroup.coe_one, reflection_mul_self]

/-- The bundled reflection is its own inverse in the orthogonal group. -/
@[simp]
theorem reflectionOrthogonal_inv :
    (reflectionOrthogonal Q v)⁻¹ = reflectionOrthogonal Q v :=
  inv_eq_of_mul_eq_one_left (reflectionOrthogonal_mul_self Q v)

end Reflection

end QuadraticMap

end TauCeti

namespace QuadraticMap

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M) (v : M) [Invertible (Q v)]

open TauCeti.QuadraticMap (reflectionOrthogonal coe_reflectionOrthogonal det_reflection)

/-- The orthogonal determinant of a reflection is minus one. -/
theorem orthogonalDet_reflectionOrthogonal [Module.Free R M]
    [Module.Finite R M] :
    orthogonalDet Q (reflectionOrthogonal Q v) = (-1 : Rˣ) := by
  rw [orthogonalDet_apply, coe_reflectionOrthogonal, det_reflection]

end QuadraticMap

namespace TauCeti

namespace QuadraticMap

section ReflectionMap

variable {R : Type u} {M : Type v} {M₁ : Type*} {M₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}

/-- An isometric equivalence `e` carries the reflection in `v` to the reflection in `e v`:
`τ_{e v} = e ∘ τ_v ∘ e⁻¹`. This is the quadratic-form analogue of Mathlib's
`Submodule.reflection_map_apply` in `Mathlib.Analysis.InnerProductSpace.Projection.Reflection`. -/
theorem reflection_map_apply (e : Q₁.IsometryEquiv Q₂) (v : M₁) [Invertible (Q₁ v)]
    [Invertible (Q₂ (e v))] (x : M₂) :
    reflection Q₂ (e v) x = e (reflection Q₁ v (e.symm x)) := by
  have hinv : ⅟(Q₂ (e v)) = ⅟(Q₁ v) := Invertible.congr _ _ (e.map_app v)
  have hpolar : polar Q₂ (e v) x = polar Q₁ v (e.symm x) := by
    rw [← e.apply_symm_apply x]
    simpa using e.toIsometry.polar_apply v (e.symm x)
  rw [reflection_apply, reflection_apply, map_sub, map_smul, e.apply_symm_apply, hinv, hpolar]

/-- An isometric equivalence `e` carries the reflection in `v` to the reflection in `e v`, as linear
equivalences: `τ_{e v} = e ∘ τ_v ∘ e⁻¹`. -/
theorem reflection_map (e : Q₁.IsometryEquiv Q₂) (v : M₁) [Invertible (Q₁ v)]
    [Invertible (Q₂ (e v))] :
    reflection Q₂ (e v) = e.toLinearEquiv.symm.trans ((reflection Q₁ v).trans e.toLinearEquiv) :=
  LinearEquiv.ext (reflection_map_apply e v)

/-- Transporting orthogonal groups along an isometric equivalence `e` carries the reflection in `v`
to the reflection in `e v`. -/
theorem orthogonalGroupCongr_reflectionOrthogonal (e : Q₁.IsometryEquiv Q₂) (v : M₁)
    [Invertible (Q₁ v)] [Invertible (Q₂ (e v))] :
    e.orthogonalGroupCongr (reflectionOrthogonal Q₁ v) = reflectionOrthogonal Q₂ (e v) :=
  Subtype.ext <| LinearEquiv.ext fun x => by
    simp [reflection_map_apply]

/-- **The conjugation law for reflections**: `g τ_v g⁻¹ = τ_{g v}` for `g ∈ O(Q)`. So every
conjugate of `τ_v` in `O(Q)` is the reflection in a vector of the `O(Q)`-orbit of `v`, in particular
in a vector with the same value of `Q`. -/
theorem mul_reflectionOrthogonal_mul_inv (Q : QuadraticForm R M) (g : orthogonalGroup Q) (v : M)
    [Invertible (Q v)] [Invertible (Q ((g : M ≃ₗ[R] M) v))] :
    g * reflectionOrthogonal Q v * g⁻¹ = reflectionOrthogonal Q ((g : M ≃ₗ[R] M) v) := by
  refine Subtype.ext <| LinearEquiv.ext fun x => ?_
  let e := orthogonalGroupEquivIsometryEquiv Q g
  have hv : e v = (g : M ≃ₗ[R] M) v := congrFun (coe_orthogonalGroupEquivIsometryEquiv Q g) v
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_reflectionOrthogonal,
    mul_apply_eq_comp, LinearEquiv.coe_inv]
  -- Generalize over the `Invertible` instance so that `g v` can be rewritten to `e v` under it.
  revert ‹Invertible (Q ((g : M ≃ₗ[R] M) v))›
  rw [← hv]
  intro _
  rw [reflection_map_apply e v x, ← QuadraticMap.IsometryEquiv.coe_toLinearEquiv e.symm,
    ← QuadraticMap.IsometryEquiv.coe_symm_toLinearEquiv,
    _root_.QuadraticMap.toLinearEquiv_orthogonalGroupEquivIsometryEquiv,
    coe_orthogonalGroupEquivIsometryEquiv]

end ReflectionMap

section ReflectionField

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

/-- Over a field, the reflection in `v` is `x ↦ x - (polar Q v x / Q v) • v`. -/
theorem reflection_apply_eq_sub_div (v : V) [Invertible (Q v)] (x : V) :
    reflection Q v x = x - (polar Q v x / Q v) • v := by
  rw [reflection_apply, invOf_eq_inv, div_eq_inv_mul]

/-- Over a field, the reflection in a vector `v` of nonzero norm, as an element of
`orthogonalGroup Q`: this is `reflectionOrthogonal Q v` with the `Invertible (Q v)` instance built
from `hv`, for statements that quantify over the vectors of nonzero norm. -/
noncomputable def reflectionOrthogonalOfNeZero (v : V) (hv : Q v ≠ 0) : orthogonalGroup Q :=
  letI := invertibleOfNonzero hv
  reflectionOrthogonal Q v

/-- `reflectionOrthogonalOfNeZero` agrees with `reflectionOrthogonal` for any `Invertible (Q v)`
instance. -/
theorem reflectionOrthogonalOfNeZero_eq (v : V) (hv : Q v ≠ 0) [Invertible (Q v)] :
    reflectionOrthogonalOfNeZero Q v hv = reflectionOrthogonal Q v := by
  rw [reflectionOrthogonalOfNeZero, Subsingleton.elim (invertibleOfNonzero hv) ‹_›]

/-- The reflection in a vector `v` of nonzero norm is `x ↦ x - ((Q v)⁻¹ * polar Q v x) • v`. -/
theorem reflectionOrthogonalOfNeZero_apply (v : V) (hv : Q v ≠ 0) (x : V) :
    (reflectionOrthogonalOfNeZero Q v hv : V ≃ₗ[K] V) x = x - ((Q v)⁻¹ * polar Q v x) • v := by
  let _ := invertibleOfNonzero hv
  rw [reflectionOrthogonalOfNeZero_eq, coe_reflectionOrthogonal, reflection_apply, invOf_eq_inv]

/-- The reflection in `v` fixes every vector in the kernel of `polar Q v`. -/
theorem reflectionOrthogonalOfNeZero_apply_of_polar_eq_zero (v : V) (hv : Q v ≠ 0) {x : V}
    (hx : polar Q v x = 0) : (reflectionOrthogonalOfNeZero Q v hv : V ≃ₗ[K] V) x = x := by
  rw [reflectionOrthogonalOfNeZero_apply, hx, mul_zero, zero_smul, sub_zero]

/-- The reflection in a vector of nonzero norm is an involution. -/
@[simp]
theorem reflectionOrthogonalOfNeZero_mul_self (v : V) (hv : Q v ≠ 0) :
    reflectionOrthogonalOfNeZero Q v hv * reflectionOrthogonalOfNeZero Q v hv = 1 := by
  let _ := invertibleOfNonzero hv
  rw [reflectionOrthogonalOfNeZero_eq, reflectionOrthogonal_mul_self]

/-- The reflection in a vector of nonzero norm is its own inverse in the orthogonal group. -/
@[simp]
theorem reflectionOrthogonalOfNeZero_inv (v : V) (hv : Q v ≠ 0) :
    (reflectionOrthogonalOfNeZero Q v hv)⁻¹ = reflectionOrthogonalOfNeZero Q v hv :=
  inv_eq_of_mul_eq_one_left (reflectionOrthogonalOfNeZero_mul_self Q v hv)

/-- On a submodule `U`, the reflection in a vector `v ∈ U` of the ambient form restricts to the
reflection in `v` of the restricted form `Q.restrict U`. -/
theorem reflectionOrthogonalOfNeZero_restrict_apply (U : Submodule K V) (v : U)
    (hv : Q.restrict U v ≠ 0) (y : U) :
    (reflectionOrthogonalOfNeZero Q v (by rwa [QuadraticMap.restrict_apply] at hv) :
      V ≃ₗ[K] V) y = ((reflectionOrthogonalOfNeZero (Q.restrict U) v hv : U ≃ₗ[K] U) y : V) := by
  simp [reflectionOrthogonalOfNeZero_apply, QuadraticMap.restrict_apply, QuadraticMap.polar]

end ReflectionField

end QuadraticMap

end TauCeti

namespace QuadraticForm

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

/-- **The two spellings of the reflection coefficient agree.** Dividing the un-halved polar form by
`Q v` is the same as dividing twice it by `polar Q v v = 2 • Q v`, the form in which sources whose
bilinear form `b` satisfies `b v v = Q v` write the reflection. No anisotropy is needed, since both
sides vanish when `Q v = 0`. -/
theorem polar_div_eq_two_mul_polar_div_polar [NeZero (2 : K)] (v x : V) :
    polar Q v x / Q v = 2 * polar Q v x / polar Q v v := by
  rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero]

/-- **The mixed reflection formula gives the wrong value.** If the factor `2` from the
half-polar convention is combined with Mathlib's un-halved polar form while the denominator is
left as `Q v`, the resulting expression sends `v` to `-3 • v`. -/
theorem mixedReflectionFormula_apply_self (v : V) (hv : Q v ≠ 0) :
    v - (2 * polar Q v v / Q v) • v = (-3 : K) • v := by
  rw [polar_self, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  module

/-- When `2 ≠ 0`, the mixed reflection formula does not negate an anisotropic vector, so it
cannot be either of the two valid formulas for the reflection in that vector. -/
theorem mixedReflectionFormula_apply_self_ne [NeZero (2 : K)] (v : V) (hv : Q v ≠ 0) :
    v - (2 * polar Q v v / Q v) • v ≠ -v := by
  rw [mixedReflectionFormula_apply_self Q v hv]
  have hv₀ : v ≠ 0 := fun h ↦ hv (by simp [h])
  have hcoeff : (-3 : K) ≠ -1 := by
    intro h
    apply NeZero.ne (2 : K)
    calc
      (2 : K) = (-1) - (-3) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  simpa only [neg_smul, one_smul] using
    (smul_left_injective K hv₀).ne hcoeff

end QuadraticForm

namespace TauCeti

namespace QuadraticMap

section ReflectionField

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

/-- The reflection in `v` is `x ↦ x - (2 * polar Q v x / polar Q v v) • v`. -/
theorem reflection_apply_eq_sub_two_mul_div [NeZero (2 : K)] (v : V) [Invertible (Q v)]
    (x : V) : reflection Q v x = x - (2 * polar Q v x / polar Q v v) • v := by
  rw [reflection_apply_eq_sub_div, Q.polar_div_eq_two_mul_polar_div_polar]

end ReflectionField

section CartanDieudonneStep

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M)

/-- If `x` and `y` have the same quadratic value, reflecting `x` in `x - y` carries it to `y`
whenever `x - y` has invertible norm. -/
theorem reflection_sub_apply_eq_of_map_eq (x y : M) (hxy : Q x = Q y)
    [Invertible (Q (x - y))] :
    reflection Q (x - y) x = y := by
  rw [reflection_apply]
  have hpolar : polar Q (x - y) x = Q (x - y) := by
    calc
      _ = (2 : R) * Q x - polar Q y x := by
        rw [polar_sub_left, polar_self]
        ring
      _ = Q (x - y) := by
        conv_rhs =>
          rw [sub_eq_add_neg, QuadraticMap.map_add ⇑Q, QuadraticMap.map_neg, polar_neg_right]
        rw [hxy, QuadraticMap.polar_comm ⇑Q y x]
        ring
  rw [hpolar, invOf_mul_self, one_smul, sub_sub_cancel]

/-- If `x` and `y` have the same quadratic value, reflecting `x` in `x + y` carries it to `-y`
whenever `x + y` has invertible norm. -/
theorem reflection_add_apply_eq_neg_of_map_eq (x y : M) (hxy : Q x = Q y)
    [Invertible (Q (x + y))] :
    reflection Q (x + y) x = -y := by
  have key : ∀ (z : M) (_ : Invertible (Q z)), z = x - -y → reflection Q z x = -y := by
    rintro z _ rfl
    exact reflection_sub_apply_eq_of_map_eq Q x (-y) (hxy.trans (Q.map_neg y).symm)
  exact key _ _ (sub_neg_eq_add x y).symm

section Field

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [NeZero (2 : K)]

/-- If `x` and `y` have the same nonzero quadratic value, at least one of `x - y` and `x + y`
has nonzero, hence invertible, norm. -/
theorem isUnit_sub_or_add_of_map_eq (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    IsUnit (Q (x - y)) ∨ IsUnit (Q (x + y)) := by
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  by_cases hsub : Q (x - y) = 0
  · right
    intro hadd
    have hsum : Q (x - y) + Q (x + y) = 4 * Q y := by
      rw [sub_eq_add_neg, QuadraticMap.map_add ⇑Q, QuadraticMap.map_neg, polar_neg_right,
        QuadraticMap.map_add ⇑Q, hxy]
      ring
    have hzero : (4 : K) * Q y = 0 := by simpa [hsub, hadd] using hsum.symm
    have h4 : (4 : K) ≠ 0 := by
      simpa only [show (4 : K) = 2 * 2 by norm_num] using
        mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K))
    exact hy ((mul_eq_zero.mp hzero).resolve_left h4)
  · exact Or.inl hsub

end Field

end CartanDieudonneStep

end QuadraticMap

end TauCeti

namespace QuadraticMap

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [NeZero (2 : K)]

open TauCeti.QuadraticMap (isUnit_sub_or_add_of_map_eq orthogonalGroupEquivIsometryEquiv
  reflectionOrthogonal reflection_add_apply_eq_neg_of_map_eq reflection_sub_apply_eq_of_map_eq
  reflection)

/-- A specified orthogonal transport between vectors of the same nonzero quadratic value.
It is the reflection in `x - y` when that vector is anisotropic; otherwise it is the reflection
in `x + y` followed by the reflection in `y`. In particular it uses at most two reflections,
even when the form is degenerate or the space is infinite-dimensional.

This is the explicit transitivity construction of Artin, *Geometric Algebra*, Chapter III. -/
noncomputable def reflectionTransport (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    TauCeti.QuadraticMap.orthogonalGroup Q := by
  classical
  by_cases hsub : Q (x - y) ≠ 0
  · letI := (isUnit_iff_ne_zero.mpr hsub).invertible
    exact reflectionOrthogonal Q (x - y)
  · have hadd : IsUnit (Q (x + y)) :=
      (isUnit_sub_or_add_of_map_eq Q x y hxy hy).resolve_left
        (by simpa only [isUnit_iff_ne_zero] using hsub)
    letI := hadd.invertible
    letI := (isUnit_iff_ne_zero.mpr hy).invertible
    exact reflectionOrthogonal Q y * reflectionOrthogonal Q (x + y)

/-- The anisotropic-difference branch of the specified transport is one reflection. -/
@[simp]
theorem reflectionTransport_eq_reflection (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0)
    [Invertible (Q (x - y))] :
    Q.reflectionTransport x y hxy hy = reflectionOrthogonal Q (x - y) := by
  simp only [reflectionTransport,
    dite_eq_left (isUnit_of_invertible (Q (x - y))).ne_zero]
  congr 1
  exact Subsingleton.elim _ _

/-- The isotropic-difference branch of the specified transport is two reflections. -/
@[simp]
theorem reflectionTransport_eq_reflection_mul_reflection (x y : V) (hxy : Q x = Q y)
    (hy : Q y ≠ 0) (hsub : Q (x - y) = 0)
    [Invertible (Q y)] [Invertible (Q (x + y))] :
    Q.reflectionTransport x y hxy hy =
      reflectionOrthogonal Q y * reflectionOrthogonal Q (x + y) := by
  simp only [reflectionTransport, dite_eq_right (not_ne_iff.mpr hsub)]
  congr 2 <;> exact Subsingleton.elim _ _

-- Branch normalization can erase the transport head before its application equation matches.
/-- The specified product of at most two reflections sends `x` to `y`. -/
@[simp↓]
theorem reflectionTransport_apply (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    (Q.reflectionTransport x y hxy hy : V ≃ₗ[K] V) x = y := by
  by_cases hsub : Q (x - y) ≠ 0
  · let := (isUnit_iff_ne_zero.mpr hsub).invertible
    simpa using reflection_sub_apply_eq_of_map_eq Q x y hxy
  · have hadd := (isUnit_sub_or_add_of_map_eq Q x y hxy hy).resolve_left
      (by simpa only [isUnit_iff_ne_zero] using hsub)
    let := hadd.invertible
    let := (isUnit_iff_ne_zero.mpr hy).invertible
    have hneg := reflection_add_apply_eq_neg_of_map_eq Q x y hxy
    simp [reflectionTransport_eq_reflection_mul_reflection Q x y hxy hy
      (not_ne_iff.mp hsub), hneg, map_neg]

-- Match self-transport before normalizing its two-reflection branch.
/-- Transporting a vector to itself gives the identity, although the specified factorization
in this branch consists of two equal reflections. -/
@[simp↓]
theorem reflectionTransport_self (x : V) (hx : Q x ≠ 0) :
    Q.reflectionTransport x x rfl hx = 1 := by
  let := (isUnit_iff_ne_zero.mpr hx).invertible
  let : Invertible (Q (x + x)) := by
    apply (isUnit_iff_ne_zero.mpr ?_).invertible
    simpa only [← two_smul K x, Q.map_smul, smul_eq_mul] using
      mul_ne_zero (mul_ne_zero two_ne_zero two_ne_zero) hx
  have hrefl : reflectionOrthogonal Q (x + x) = reflectionOrthogonal Q x := by
    have key (y : V) (hy : y = (2 : K) • x) [Invertible (Q y)] :
        reflectionOrthogonal Q y = reflectionOrthogonal Q x := by
      subst hy
      exact TauCeti.QuadraticMap.reflectionOrthogonal_smul_eq Q x (2 : K)
    exact key (x + x) (two_smul K x).symm
  rw [reflectionTransport_eq_reflection_mul_reflection Q x x rfl hx (by simp), hrefl]
  exact TauCeti.QuadraticMap.reflectionOrthogonal_mul_self Q x

/-- **Witt transitivity** (Lam I.4.5): over a field of characteristic different from two, any two
vectors with the same nonzero value are related by an isometry of the quadratic form. -/
theorem exists_isometryEquiv_apply_eq_of_map_eq {x y : V} (hxy : Q x = Q y)
    (hy : Q y ≠ 0) : ∃ f : Q.IsometryEquiv Q, f x = y := by
  exact ⟨orthogonalGroupEquivIsometryEquiv Q (Q.reflectionTransport x y hxy hy), by simp⟩

end QuadraticMap

namespace TauCeti

namespace QuadraticMap

section DetSquare

variable {R : Type u} {M : Type v} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- **The determinant of an isometry squares to one.** If the polar form of `Q` is
left-separating on a finite free module over an integral domain, every orthogonal automorphism has
determinant `±1`. -/
theorem orthogonalDet_sq {Q : QuadraticForm R M} (hQ : Q.polarBilin.SeparatingLeft)
    (g : orthogonalGroup Q) : orthogonalDet Q g ^ 2 = 1 := by
  have hg : BilinForm.IsIsometry Q.polarBilin (g : M ≃ₗ[R] M) :=
    BilinForm.isIsometry_iff.mpr fun x y => polar_apply_of_mem_orthogonalGroup g.property x y
  have h := hg.det_sq_eq_one (Module.Free.chooseBasis R M)
    (mem_nonZeroDivisors_of_ne_zero ((LinearMap.separatingLeft_iff_det_ne_zero _).mp hQ))
  ext
  simpa [LinearEquiv.coe_det] using h

/-- **The determinant of an isometry is `1` or `-1`** when the polar form is left-separating,
since it squares to one (`TauCeti.QuadraticMap.orthogonalDet_sq`). -/
theorem orthogonalDet_eq_one_or_eq_neg_one {Q : QuadraticForm R M}
    (hQ : Q.polarBilin.SeparatingLeft) (g : orthogonalGroup Q) :
    orthogonalDet Q g = 1 ∨ orthogonalDet Q g = -1 := by
  simpa only [Units.ext_iff, Units.val_one, Units.val_neg] using
    sq_eq_one_iff.mp (congrArg (fun u : Rˣ ↦ (u : R)) (orthogonalDet_sq hQ g))

/-- If the polar form is left-separating on a finite free module over an integral domain, then
`SO(Q)` has finite index in `O(Q)`: every orthogonal determinant is a square root of unity, and
there are only finitely many of those. -/
theorem finiteIndex_specialOrthogonalWithin {Q : QuadraticForm R M}
    (hQ : Q.polarBilin.SeparatingLeft) : (specialOrthogonalWithin Q).FiniteIndex := by
  have h : (orthogonalDet Q).range ≤ rootsOfUnity 2 R := by
    rintro - ⟨g, rfl⟩
    exact (mem_rootsOfUnity 2 _).mpr (orthogonalDet_sq hQ g)
  have : Finite (orthogonalDet Q).range :=
    Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  exact Subgroup.finiteIndex_ker (orthogonalDet Q)

end DetSquare

section DetField

variable {K : Type u} {V : Type v} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

/-- **The determinant lands exactly in `μ₂`.** For a nondegenerate form over a field of
characteristic not two on a nonzero finite-dimensional space, the determinants of the orthogonal
automorphisms are exactly the square roots of unity `±1`. -/
theorem range_orthogonalDet [Nontrivial V] (hQ : Q.Nondegenerate) :
    (orthogonalDet Q).range = rootsOfUnity 2 K := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  refine le_antisymm ?_ fun ζ hζ => ?_
  · rintro - ⟨g, rfl⟩
    exact (mem_rootsOfUnity 2 _).mpr <|
      orthogonalDet_sq ((nondegenerate_polar_iff.mpr hQ).1) g
  · have hζ' : (ζ : K) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 2 ζ).mp hζ, Units.val_one]
    rcases sq_eq_one_iff.mp hζ' with h | h
    · exact ⟨1, by simpa [Units.ext_iff] using h.symm⟩
    · obtain ⟨v, hv⟩ : ∃ v, Q v ≠ 0 := not_forall.mp fun h => hQ.ne_zero (QuadraticMap.ext h)
      let _ := invertibleOfNonzero hv
      exact ⟨reflectionOrthogonal Q v, by simpa [Units.ext_iff] using h.symm⟩

/-- **`SO(Q)` has index two in `O(Q)`** for a nondegenerate form over a field of characteristic
not two, on a nonzero finite-dimensional space. On the zero space the two groups coincide
(`specialOrthogonalWithin_eq_top`). -/
theorem index_specialOrthogonalWithin [Nontrivial V] (hQ : Q.Nondegenerate) :
    (specialOrthogonalWithin Q).index = 2 := by
  rw [specialOrthogonalWithin, Subgroup.index_ker, range_orthogonalDet hQ,
    card_rootsOfUnity_two_eq_two_iff.2 (NeZero.ne 2)]

end DetField

section Endomorphism

variable {R : Type u} {M : Type v} [CommRing R] [IsDomain R] [AddCommGroup M]
  [Module R M] [Module.Free R M] [Module.Finite R M]

/-- A form-preserving endomorphism of a finite free module over a domain lifts to an orthogonal
automorphism when the polar form is left-separating. -/
theorem exists_orthogonalGroup_toLinearMap_eq {Q : QuadraticForm R M}
    (hQ : Q.polarBilin.SeparatingLeft) {f : Module.End R M}
    (hf : ∀ x, Q (f x) = Q x) :
    ∃ g : orthogonalGroup Q, (g : M ≃ₗ[R] M).toLinearMap = f := by
  have hI : BilinForm.IsIsometry Q.polarBilin f :=
    QuadraticForm.isIsometry_polarBilin_of_forall_map_app hf
  refine ⟨⟨hI.toIsometryGroup hQ, ?_⟩, ?_⟩
  · exact mem_orthogonalGroup_iff.mpr fun x => by
      simpa only [BilinForm.IsIsometry.toIsometryGroup_apply] using hf x
  · exact BilinForm.IsIsometry.coe_toIsometryGroup hQ hI

/-- An endomorphism of a finite free module over a domain preserves a quadratic form with
left-separating polar form exactly when it underlies an orthogonal automorphism. -/
theorem range_orthogonalGroup_toLinearMap (Q : QuadraticForm R M)
    (hQ : Q.polarBilin.SeparatingLeft) :
    Set.range (fun g : orthogonalGroup Q => (g : M ≃ₗ[R] M).toLinearMap) =
      {f : Module.End R M | ∀ x : M, Q (f x) = Q x} := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩ x
    exact mem_orthogonalGroup_iff.mp g.property x
  · intro hf
    exact exists_orthogonalGroup_toLinearMap_eq hQ hf

end Endomorphism

end QuadraticMap

end TauCeti
