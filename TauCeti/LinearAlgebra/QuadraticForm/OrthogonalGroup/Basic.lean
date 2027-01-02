/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import Mathlib.LinearAlgebra.SpecialLinearGroup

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

This file supplies that subgroup, together with its determinant-one subgroup, functorial transport
along isometric equivalences, identification with the isometry group of the polar bilinear form,
coordinate inclusions into matrix `GL`, determinant-square results, and the endomorphism
characterization. The orthogonal group is the target of the twisted-conjugation homomorphism out of
the Pin group, so it is the object the Pin/Spin double covers are stated against. Reflections in
vectors of invertible norm, Witt transitivity, and the determinant-range and index-two theorems over
fields of characteristic not two live in
`TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection`.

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
  `LinearMap.isometryGroup` of `Q.polarBilin`, so the bilinear-form API applies to it. The inclusion
  `TauCeti.QuadraticMap.orthogonalGroup_le_isometryGroup_polarBilin` holds without a hypothesis on
  `2`. The determinant-one counterpart is
  `TauCeti.QuadraticMap.specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin`.
* `TauCeti.QuadraticMap.orthogonalGroup.coe_mul_apply` and
  `TauCeti.QuadraticMap.orthogonalGroup.inv_apply_eq_of_apply_eq`: the group operations of
  `orthogonalGroup Q` act on vectors by composition and inversion.
* `TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv`: the underlying set of the orthogonal
  group is Mathlib's type of self-isometries `Q.IsometryEquiv Q`. This is the compatibility with the
  Mathlib vocabulary; the point of `orthogonalGroup` is the group structure, which
  `QuadraticMap.IsometryEquiv` does not carry. It sends products to composites and the identity to
  the identity isometry (`QuadraticMap.orthogonalGroupEquivIsometryEquiv_mul`,
  `QuadraticMap.orthogonalGroupEquivIsometryEquiv_one`).
* `QuadraticMap.IsometryEquiv.orthogonalGroupCongr`: isometric quadratic maps have isomorphic
  orthogonal groups. Over an algebraically closed field this is what makes `O(Q)` of a
  nondegenerate form depend only on the rank of `Q`. The transport respects identity, composition,
  and inverses (`QuadraticMap.IsometryEquiv.orthogonalGroupCongr_refl`,
  `QuadraticMap.IsometryEquiv.orthogonalGroupCongr_trans`,
  `QuadraticMap.IsometryEquiv.orthogonalGroupCongr_symm`) and preserves the determinant
  (`QuadraticMap.IsometryEquiv.orthogonalDet_orthogonalGroupCongr`). On automorphisms of the
  modules, conjugation by an isometry preserves and reflects orthogonality
  (`QuadraticMap.IsometryEquiv.autCongr_mem_orthogonalGroup_iff`).
* `QuadraticMap.IsometryEquiv.specialOrthogonalGroupCongr`: isometric quadratic maps have isomorphic
  special orthogonal groups as well, functorially and compatibly with the inclusion into the full
  orthogonal group.
* `TauCeti.QuadraticMap.specialOrthogonalGroup_normal`: `SO(Q)` is normal in `O(Q)`, being the
  kernel of the determinant restricted there.
* `TauCeti.QuadraticMap.orthogonalDet_sq`: if the polar form is left-separating on a finite free
  module over a domain, every orthogonal automorphism has determinant squaring to one.
* `TauCeti.QuadraticMap.orthogonalDet_eq_one_or_eq_neg_one`: under the same hypotheses, every
  orthogonal determinant is `1` or `-1`.
* `TauCeti.QuadraticMap.finiteIndex_specialOrthogonalWithin`: under the same hypotheses, `SO(Q)`
  has finite index in `O(Q)`.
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
additive group over a `CommRing`. The determinant's square and the endomorphism characterization
need a separating polar form on a finite free module over a domain.

## References

* J.-P. Serre, *A Course in Arithmetic* (1973), Chapter IV.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §2.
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

/-- **Conjugation by an isometry preserves and reflects orthogonality**: `e g e⁻¹` is orthogonal
for `Q₂` exactly when `g` is orthogonal for `Q₁`. It is a `simp↓` lemma, so that it applies before
`TauCeti.QuadraticMap.mem_orthogonalGroup_iff` unfolds the membership on the left. -/
@[simp↓]
theorem autCongr_mem_orthogonalGroup_iff (e : Q₁.IsometryEquiv Q₂) {g : M₁ ≃ₗ[R] M₁} :
    LinearEquiv.autCongr e.toLinearEquiv g ∈ orthogonalGroup Q₂ ↔ g ∈ orthogonalGroup Q₁ := by
  have h : Function.Injective
      (LinearEquiv.autCongr e.toLinearEquiv : (M₁ ≃ₗ[R] M₁) →* (M₂ ≃ₗ[R] M₂)) :=
    (LinearEquiv.autCongr e.toLinearEquiv).injective
  rw [← map_orthogonalGroup e]
  exact Subgroup.mem_map_iff_mem h

/-- Isometric quadratic maps have isomorphic orthogonal groups: conjugation by an isometric
equivalence `e : Q₁.IsometryEquiv Q₂` carries `O(Q₁)` onto `O(Q₂)`.

Over an algebraically closed field every nondegenerate quadratic form of a given rank is isometric
to every other, so this is what makes `O(Q)` depend on the rank alone. -/
def orthogonalGroupCongr (e : Q₁.IsometryEquiv Q₂) :
    orthogonalGroup Q₁ ≃* orthogonalGroup Q₂ :=
  TauCeti.Subgroup.congrOfMapEq (LinearEquiv.autCongr e.toLinearEquiv) (map_orthogonalGroup e)

/-- Transport along an isometry is conjugation by its underlying linear equivalence. -/
theorem coe_orthogonalGroupCongr (e : Q₁.IsometryEquiv Q₂) (f : orthogonalGroup Q₁) :
    (e.orthogonalGroupCongr f : M₂ ≃ₗ[R] M₂) =
      LinearEquiv.autCongr e.toLinearEquiv (f : M₁ ≃ₗ[R] M₁) := by
  rw [orthogonalGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply]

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

/-- An orthogonal map preserves the polar form: `O(Q)` lies in its isometry group. Equality needs a
hypothesis on `2` (`orthogonalGroup_eq_isometryGroup_polarBilin`). -/
theorem orthogonalGroup_le_isometryGroup_polarBilin (Q : QuadraticForm R M) :
    orthogonalGroup Q ≤ LinearMap.isometryGroup Q.polarBilin :=
  fun _ hf ↦ LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ by
    simpa using polar_apply_of_mem_orthogonalGroup hf x y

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
finite free; on such a module this subgroup is therefore all of `orthogonalGroup Q`.

This is the usual special orthogonal group when `2` is invertible. Over a field of characteristic
two every orthogonal automorphism of a nondegenerate form has determinant one, so this subgroup is
the whole orthogonal group. In even dimension the group usually called special orthogonal is then
the kernel of the Dickson invariant, a proper subgroup in positive dimension; in odd dimension the
determinant definition is the usual one. -/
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

/-- An element of `SO(Q)` lies in the stabilizer of `x` exactly when it fixes `x`. -/
theorem mem_stabilizer_specialOrthogonalGroup_iff {g : specialOrthogonalGroup Q} {x : M} :
    g ∈ MulAction.stabilizer (specialOrthogonalGroup Q) x ↔ (g : M ≃ₗ[R] M) x = x := by
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, LinearEquiv.smul_def]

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

section IsometryEquiv

variable {R : Type*} {M : Type*} {N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (Q : QuadraticMap R M N)

open TauCeti.QuadraticMap (orthogonalGroup orthogonalGroupEquivIsometryEquiv
  coe_orthogonalGroupEquivIsometryEquiv)

/-- The self-isometry of a product of orthogonal automorphisms is the composite of their
self-isometries. -/
@[simp]
theorem orthogonalGroupEquivIsometryEquiv_mul (f g : orthogonalGroup Q) :
    orthogonalGroupEquivIsometryEquiv Q (f * g) =
      (orthogonalGroupEquivIsometryEquiv Q g).trans (orthogonalGroupEquivIsometryEquiv Q f) :=
  DFunLike.ext _ _ fun m ↦ by simp [coe_orthogonalGroupEquivIsometryEquiv]

/-- The self-isometry of the identity is the identity isometry. -/
@[simp]
theorem orthogonalGroupEquivIsometryEquiv_one :
    orthogonalGroupEquivIsometryEquiv Q 1 = IsometryEquiv.refl Q :=
  DFunLike.ext _ _ fun m ↦ by simp [coe_orthogonalGroupEquivIsometryEquiv]

end IsometryEquiv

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

/-- `specialOrthogonalWithin Q` is the kernel of the determinant homomorphism `orthogonalDet Q`. -/
theorem specialOrthogonalWithin_eq_ker :
    specialOrthogonalWithin Q = (orthogonalDet Q).ker := (rfl)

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

/-- An orthogonal transformation acts through its coordinate matrix. This is not a simp lemma:
`coe_orthogonalToGeneralLinear` already rewrites its left-hand side. -/
theorem orthogonalToGeneralLinear_mulVec {Q : QuadraticMap R (n → R) N} (g : orthogonalGroup Q)
    (v : n → R) :
    ((orthogonalToGeneralLinear Q g : Matrix.GeneralLinearGroup n R) : Matrix n n R) *ᵥ v =
      (g : (n → R) ≃ₗ[R] (n → R)) v := by
  rw [coe_orthogonalToGeneralLinear, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap]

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
