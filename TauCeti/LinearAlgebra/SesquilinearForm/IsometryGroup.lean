/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.Algebra.Module.Equiv.AutCongr
public import TauCeti.Algebra.Ring.Involution
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Dimension.FinrankOne

/-!
# Isometry and similitude groups of a sesquilinear form

For a sesquilinear form `B : M →ₛₗ[I₁] M →ₛₗ[I₂] N`, this file defines

* the *isometry group* `B.isometryGroup`, the linear automorphisms `e` of `M` with
  `B (e x) (e y) = B x y`;
* the *similitude group* `B.similitudeGroup S`, the pairs `(e, λ)` of a linear automorphism `e`
  of `M` and a unit `λ` of a monoid `S` acting on `N`, with `B (e x) (e y) = λ • B x y`.
* the additive group `B.skewAdjointAddSubgroup` of the endomorphisms `X` of `M` with
  `B (X x) y = -B x (X y)`.

For a nondegenerate hermitian form `h` on a module `V` over a quadratic étale algebra `E/F`, with
`S = F`, these are the groups of rational points of the unitary group `U(V)` and of the unitary
similitude group `GU(V)`. For a symmetric or alternating bilinear form they are the orthogonal
and symplectic groups and their similitude groups.

The similitude group records the multiplier `λ` as data, rather than as a property of `e`: the
two projections are the homomorphisms `LinearMap.similitudeToLinearEquiv` and
`LinearMap.similitudeMultiplier`, and an element is determined by both together
(`LinearMap.similitudeGroup_ext`). The action alone determines the multiplier once `B` is
nonzero and `S` is a cancellative ring acting on `N` without torsion
(`LinearMap.similitudeToLinearEquiv_injective`), but not for the zero form, for instance on the
zero module: then every unit is a multiplier
(`LinearMap.similitudeMultiplier_surjective_of_eq_zero`). This is why the rank-zero unitary
similitude group `GU(0)` is `Sˣ` rather than trivial.

## Main definitions

* `LinearMap.isometryGroup`: the isometry group of a sesquilinear form.
* `LinearMap.similitudeGroup`: the similitude group, with multipliers in `Sˣ`.
* `LinearMap.similitudeToLinearEquiv`, `LinearMap.similitudeMultiplier`: the action and the
  multiplier of a similitude, as group homomorphisms.
* `LinearMap.isometryToSimilitude`: an isometry is a similitude of multiplier `1`.
* `LinearEquiv.isometryGroupCongrOfSMul`: conjugation when the forms agree up to a unit.
  `LinearMap.map_isometryGroup_autCongr_of_smul` gives the corresponding subgroup equality.
  `LinearEquiv.isometryGroupCongrOfSMul_one` recovers ordinary isometry transport, and
  `LinearEquiv.isometryGroupCongrOfSMul_refl_eq_subgroupCongr` identifies pure rescaling.
* `LinearMap.isometryGroupCongr`: conjugation by a linear equivalence carrying `B` to `B'`, an
  isomorphism of isometry groups (`LinearMap.map_isometryGroup_autCongr`). It respects identities,
  inverses and composites (`LinearMap.isometryGroupCongr_refl`, `LinearMap.isometryGroupCongr_symm`,
  `LinearMap.isometryGroupCongr_trans`), and conjugation by an isometry of `B` is an inner
  automorphism (`LinearMap.isometryGroupCongr_coe_eq_conj`).
* `LinearMap.normOneSubgroupToIsometryGroup`: for a form `B : M →ₛₗ[σ] M →ₗ[R] N`, scalar
  multiplication by the units `c` with `σ c * c = 1` (`TauCeti.normOneSubgroup σ`), as a
  homomorphism into the isometry group.
* `LinearMap.normOneSubgroupEquivIsometryGroup`: for a left-separating form on a line, the
  isomorphism from the norm-one units onto the isometry group. Over a commutative ring, every
  isometry of a right-separating form on a free line is such a scalar
  (`LinearMap.exists_normOneSubgroupToIsometryGroup_eq_of_finrank_eq_one`).
* `LinearMap.skewAdjointAddSubgroup`: the endomorphisms `X` with `B (X x) y = -B x (X y)`, the
  infinitesimal counterpart of the isometry group.

## Main results

* `LinearMap.range_isometryToSimilitude`: the isometries are exactly the similitudes of
  multiplier `1`.
* `LinearMap.similitudeGroup_map_app_eq_algebraMap_mul`: for a form with values in an
  `S`-algebra, a similitude with multiplier in `S` scales the form by the image of the multiplier.
* `LinearMap.isometryGroup_neg`, `LinearMap.similitudeGroup_neg`: the forms `B` and `-B` have the
  same isometries and the same similitudes.
* `LinearMap.isometryGroup_smul_def`: an isometry acts by its underlying linear equivalence.
* `LinearMap.isometryGroup_apply_eq_of_mem_fixingSubgroup`: the stabilizer fixes each point.
* `LinearMap.isometryGroup_eq_of_forall_eq_smul`: pointwise unit scaling preserves isometries.
* `LinearMap.isometryGroup_smul`: the forms `B` and `c • B` have the same isometries for a unit `c`.
* `LinearMap.isometryGroup_flip`: the forms `B` and `B.flip` have the same isometries.
* `LinearMap.smulOfUnit_mem_isometryGroup`: multiplication by a unit `c` with `σ c * c = 1` is an
  isometry of every form `B : M →ₛₗ[σ] M →ₗ[R] N`.
* `LinearMap.SeparatingLeft.apply_self_ne_zero_of_finrank_eq_one`: on a line, a left-separating
  form does not vanish on a nonzero vector.
* `LinearMap.similitudeToLinearEquiv_injective`: for a nonzero form, with multipliers in a
  cancellative ring acting on `N` without torsion, a similitude is determined by its action.
* `LinearMap.similitudeMultiplier_surjective_of_eq_zero`: for the zero form every unit is a
  multiplier.
* `LinearMap.neg_mem_isometryGroup`: negation is an isometry of every form.
* `LinearMap.mem_skewAdjointAddSubgroup_iff_basis`: skew-adjointness can be checked on a basis.

For a bilinear form `B : LinearMap.BilinForm R M`, the module
`TauCeti.LinearAlgebra.BilinearForm.Isometry` develops an API for `B.isometryGroup` specific to
bilinear forms.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.1.
-/

public section

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

section AddCommMonoid

variable [AddCommMonoid N] [Module R N] {I₁ I₂ : R →+* R} (B : M →ₛₗ[I₁] M →ₛₗ[I₂] N)

/-! ### The isometry group -/

/-- The isometry group of a sesquilinear form `B`: the linear automorphisms `e` of `M` with
`B (e x) (e y) = B x y`. For a hermitian form on a module `V` over a quadratic étale algebra this
is the unitary group `U(V)`. -/
def isometryGroup : Subgroup (M ≃ₗ[R] M) where
  carrier := {e | ∀ x y, B (e x) (e y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {e f} he hf x y := (he (f x) (f y)).trans (hf x y)
  inv_mem' {e} he x y := by
    simpa using (he (e.symm x) (e.symm y)).symm

variable {B} in
/-- A self-equivalence lies in the isometry group exactly when it preserves `B` on every pair of
vectors. -/
@[simp]
theorem mem_isometryGroup_iff {e : M ≃ₗ[R] M} :
    e ∈ B.isometryGroup ↔ ∀ x y, B (e x) (e y) = B x y := Iff.rfl

/-- The isometry group acts on vectors by the underlying linear equivalence. -/
@[simp]
theorem isometryGroup_smul_def (e : B.isometryGroup) (x : M) :
    e • x = (e : M ≃ₗ[R] M) x := by
  rw [MulAction.subgroup_smul_def, LinearEquiv.smul_def]

/-- An isometry in the pointwise stabilizer of a set fixes each vector in that set. -/
theorem isometryGroup_apply_eq_of_mem_fixingSubgroup {s : Set M} {g : B.isometryGroup} {x : M}
    (hg : g ∈ fixingSubgroup B.isometryGroup s) (hx : x ∈ s) :
    (g : M ≃ₗ[R] M) x = x := by
  simpa only [isometryGroup_smul_def] using (mem_fixingSubgroup_iff _).mp hg x hx

/-- An element of the isometry group preserves the form. -/
theorem isometryGroup_map_app (e : B.isometryGroup) (x y : M) :
    B ((e : M ≃ₗ[R] M) x) ((e : M ≃ₗ[R] M) y) = B x y :=
  e.property x y

/-- An isometry satisfies the similitude equation with multiplier one. -/
theorem isometryGroup_map_app_eq_one_smul (S : Type*) [Monoid S] [MulAction S N]
    (g : B.isometryGroup) (x y : M) :
    B (g.val x) (g.val y) = ((1 : Sˣ) : S) • B x y := by
  simpa using B.isometryGroup_map_app g x y

/-- Exchanging the two arguments of a form does not change its isometry group. -/
@[simp]
theorem isometryGroup_flip : B.flip.isometryGroup = B.isometryGroup := by
  ext e
  simp only [mem_isometryGroup_iff, flip_apply]
  exact forall_comm

/-- Forms related pointwise by a unit scalar have the same isometries. -/
theorem isometryGroup_eq_of_forall_eq_smul {S : Type*} [Monoid S] [MulAction S N]
    {C : M →ₛₗ[I₁] M →ₛₗ[I₂] N} {c : S}
    (hc : IsUnit c) (h : ∀ x y, C x y = c • B x y) :
    B.isometryGroup = C.isometryGroup := by
  ext e
  simp only [mem_isometryGroup_iff, h, hc.smul_left_cancel]

section SMul

variable {S : Type*} [Monoid S] [DistribMulAction S N] [SMulCommClass R S N]

/-- An isometry of `B` is an isometry of every scalar multiple `c • B`. -/
theorem isometryGroup_le_isometryGroup_smul (c : S) : B.isometryGroup ≤ (c • B).isometryGroup :=
  fun e he x y ↦ by simp only [LinearMap.smul_apply, he x y]

/-- Multiplying a form by a unit does not change its isometry group. -/
@[simp]
theorem isometryGroup_smul {c : S} (hc : IsUnit c) : (c • B).isometryGroup = B.isometryGroup :=
  (B.isometryGroup_eq_of_forall_eq_smul (C := c • B) hc fun _ _ ↦ rfl).symm

end SMul

/-! ### Scalar multiplication by norm-one units -/

section NormOne

variable {σ : R →+* R} (B : M →ₛₗ[σ] M →ₗ[R] N)

/-- Multiplication by a unit `c` with `σ c * c = 1` is an isometry of a `σ`-sesquilinear form. -/
theorem smulOfUnit_mem_isometryGroup {c : Rˣ} (hc : c ∈ TauCeti.normOneSubgroup σ) :
    LinearEquiv.smulOfUnit c ∈ B.isometryGroup :=
  mem_isometryGroup_iff.2 fun x y ↦ by
    simp [smul_smul, mul_comm _ (σ _), TauCeti.mem_normOneSubgroup.1 hc]

/-- Scalar multiplication by the units `c` with `σ c * c = 1`, as a homomorphism into the
isometry group of a `σ`-sesquilinear form. -/
def normOneSubgroupToIsometryGroup : TauCeti.normOneSubgroup σ →* B.isometryGroup where
  toFun c := ⟨LinearEquiv.smulOfUnit c, B.smulOfUnit_mem_isometryGroup c.property⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [smul_smul, mul_comm]

/-- `normOneSubgroupToIsometryGroup` multiplies by the unit. -/
@[simp]
theorem coe_normOneSubgroupToIsometryGroup_apply (c : TauCeti.normOneSubgroup σ) (x : M) :
    ((B.normOneSubgroupToIsometryGroup c : M ≃ₗ[R] M) : M → M) x = ((c : Rˣ) : R) • x := by
  simp [normOneSubgroupToIsometryGroup]

end NormOne

/-! ### The similitude group -/

/-- The inverse of a similitude scales the forms by the inverse unit. -/
theorem _root_.LinearEquiv.form_symm_apply_eq_inv_smul
    {S M' : Type*} [Monoid S] [MulAction S N] [AddCommMonoid M'] [Module R M']
    {B : M →ₛₗ[I₁] M →ₛₗ[I₂] N} {B' : M' →ₛₗ[I₁] M' →ₛₗ[I₂] N}
    (e : M ≃ₗ[R] M') (c : Sˣ) (h : ∀ x y, B' (e x) (e y) = (c : S) • B x y)
    (x y : M') : B (e.symm x) (e.symm y) = ((c⁻¹ : Sˣ) : S) • B' x y := by
  rw [← Units.smul_def, eq_inv_smul_iff, Units.smul_def, ← h,
    e.apply_symm_apply, e.apply_symm_apply]

variable (S : Type*) [Monoid S] [DistribMulAction S N]

/-- The similitude group of a sesquilinear form `B` with multipliers in `Sˣ`: the pairs `(e, λ)`
of a linear automorphism `e` of `M` and a unit `λ` of `S` with `B (e x) (e y) = λ • B x y`. The
multiplier is recorded as part of the element. For a hermitian form on a module `V` over a
quadratic étale algebra `E/F`, with `S = F`, this is the unitary similitude group `GU(V)`. -/
def similitudeGroup : Subgroup ((M ≃ₗ[R] M) × Sˣ) where
  carrier := {p | ∀ x y, B (p.1 x) (p.1 y) = p.2 • B x y}
  one_mem' _ _ := (one_smul _ _).symm
  mul_mem' {p q} hp hq x y := by
    rw [Prod.snd_mul, mul_smul, ← hq]
    exact hp (q.1 x) (q.1 y)
  -- Inverting the pair gives (p.1.symm, p.2⁻¹), and the unit acts via its coercion to S.
  inv_mem' {p} hp := p.1.form_symm_apply_eq_inv_smul (B := B) (B' := B) p.2 hp

variable {B S} in
@[simp]
theorem mem_similitudeGroup_iff {p : (M ≃ₗ[R] M) × Sˣ} :
    p ∈ B.similitudeGroup S ↔ ∀ x y, B (p.1 x) (p.1 y) = p.2 • B x y := Iff.rfl

/-- The linear automorphism underlying a similitude, as a group homomorphism. -/
def similitudeToLinearEquiv : B.similitudeGroup S →* M ≃ₗ[R] M :=
  (MonoidHom.fst _ _).comp (B.similitudeGroup S).subtype

/-- The multiplier of a similitude, as a group homomorphism. -/
def similitudeMultiplier : B.similitudeGroup S →* Sˣ :=
  (MonoidHom.snd _ _).comp (B.similitudeGroup S).subtype

@[simp]
theorem similitudeToLinearEquiv_apply (g : B.similitudeGroup S) :
    B.similitudeToLinearEquiv S g = (g : (M ≃ₗ[R] M) × Sˣ).1 := (rfl)

@[simp]
theorem similitudeMultiplier_apply (g : B.similitudeGroup S) :
    B.similitudeMultiplier S g = (g : (M ≃ₗ[R] M) × Sˣ).2 := (rfl)

/-- A similitude scales the form by its multiplier. -/
theorem similitudeGroup_map_app (g : B.similitudeGroup S) (x y : M) :
    B ((g : (M ≃ₗ[R] M) × Sˣ).1 x) ((g : (M ≃ₗ[R] M) × Sˣ).1 y) =
      (g : (M ≃ₗ[R] M) × Sˣ).2 • B x y :=
  g.property x y

/-- A similitude is determined by its action together with its multiplier. -/
theorem similitudeGroup_ext {g h : B.similitudeGroup S}
    (hact : B.similitudeToLinearEquiv S g = B.similitudeToLinearEquiv S h)
    (hmul : B.similitudeMultiplier S g = B.similitudeMultiplier S h) : g = h :=
  Subtype.ext (Prod.ext hact hmul)

/-- An isometry is a similitude of multiplier `1`. -/
def isometryToSimilitude : B.isometryGroup →* B.similitudeGroup S where
  toFun e := ⟨((e : M ≃ₗ[R] M), 1), B.isometryGroup_map_app_eq_one_smul S e⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (mul_one 1).symm)

@[simp]
theorem coe_isometryToSimilitude (e : B.isometryGroup) :
    (B.isometryToSimilitude S e : (M ≃ₗ[R] M) × Sˣ) = ((e : M ≃ₗ[R] M), 1) := (rfl)

/-- The inclusion `e ↦ (e, 1)` of the isometry group into the similitude group is injective. -/
theorem isometryToSimilitude_injective : Function.Injective (B.isometryToSimilitude S) :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg (B.similitudeToLinearEquiv S) h)

/-- The isometries are exactly the similitudes of multiplier `1`. -/
theorem range_isometryToSimilitude :
    (B.isometryToSimilitude S).range = (B.similitudeMultiplier S).ker := by
  ext g
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker, similitudeMultiplier_apply]
  refine ⟨?_, fun hg ↦ ⟨⟨(g : (M ≃ₗ[R] M) × Sˣ).1, fun x y ↦ ?_⟩, Subtype.ext ?_⟩⟩
  · rintro ⟨e, rfl⟩
    rfl
  · simpa [hg] using B.similitudeGroup_map_app S g x y
  · simp [← hg]

/-- Every pair of an automorphism and a unit is a similitude of the zero form. -/
@[simp]
theorem similitudeGroup_zero : (0 : M →ₛₗ[I₁] M →ₛₗ[I₂] N).similitudeGroup S = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ ↦ by simp

/-- For the zero form every unit is a multiplier. This applies to the zero module, where the
similitude group therefore does not reduce to the trivial group. -/
theorem similitudeMultiplier_surjective_of_eq_zero (hB : B = 0) :
    Function.Surjective (B.similitudeMultiplier S) := by
  subst hB
  exact fun c ↦ ⟨⟨(1, c), by simp⟩, rfl⟩

/-! ### Transport along a linear equivalence -/

section Congr

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] {B} {B' : M' →ₛₗ[I₁] M' →ₛₗ[I₂] N}

/-- Conjugation by a similitude carries the source isometry group onto the target group. -/
theorem map_isometryGroup_autCongr_of_smul {S : Type*} [Monoid S] [MulAction S N]
    (e : M ≃ₗ[R] M') (c : Sˣ) (h : ∀ x y, B' (e x) (e y) = (c : S) • B x y) :
    B.isometryGroup.map (LinearEquiv.autCongr e : _ →* _) = B'.isometryGroup := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, mem_isometryGroup_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩ x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [LinearEquiv.autCongr_apply_apply, LinearEquiv.symm_apply_apply, h, ha]
  · refine fun hg ↦ ⟨(LinearEquiv.autCongr e).symm g, fun x y ↦ ?_, MulEquiv.apply_symm_apply _ g⟩
    apply c.isUnit.smul_left_cancel.mp
    rw [← h, ← h]
    simpa only [LinearEquiv.autCongr_symm_apply_apply, LinearEquiv.apply_symm_apply] using
      hg (e x) (e y)

/-- If `e : M ≃ₗ[R] M'` carries `B` to `B'`, conjugation by `e` carries the isometry group of `B`
onto that of `B'`. -/
theorem map_isometryGroup_autCongr (e : M ≃ₗ[R] M') (h : ∀ x y, B' (e x) (e y) = B x y) :
    B.isometryGroup.map (LinearEquiv.autCongr e : _ →* _) = B'.isometryGroup := by
  exact map_isometryGroup_autCongr_of_smul e (1 : Rˣ) (by simpa using h)

/-- If `e : M ≃ₗ[R] M'` carries `B` to `B'`, conjugation by `e` is an isomorphism from the
isometry group of `B` onto that of `B'`. -/
def isometryGroupCongr (e : M ≃ₗ[R] M') (h : ∀ x y, B' (e x) (e y) = B x y) :
    B.isometryGroup ≃* B'.isometryGroup :=
  TauCeti.Subgroup.congrOfMapEq (LinearEquiv.autCongr e) (map_isometryGroup_autCongr e h)

/-- Conjugation by `e` sends `g` to `x ↦ e (g (e⁻¹ x))`. -/
@[simp]
theorem coe_isometryGroupCongr_apply (e : M ≃ₗ[R] M') (h : ∀ x y, B' (e x) (e y) = B x y)
    (g : B.isometryGroup) (x : M') :
    (isometryGroupCongr e h g : M' ≃ₗ[R] M') x = e ((g : M ≃ₗ[R] M) (e.symm x)) := by
  simp [isometryGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_apply]

/-- The inverse conjugation sends `g` to `x ↦ e⁻¹ (g (e x))`. -/
@[simp]
theorem coe_isometryGroupCongr_symm_apply (e : M ≃ₗ[R] M') (h : ∀ x y, B' (e x) (e y) = B x y)
    (g : B'.isometryGroup) (x : M) :
    ((isometryGroupCongr e h).symm g : M ≃ₗ[R] M) x = e.symm ((g : M' ≃ₗ[R] M') (e x)) := by
  simp [isometryGroupCongr, TauCeti.Subgroup.coe_congrOfMapEq_symm_apply]

section Similitude

variable {S : Type*} [Monoid S] [MulAction S N]
  (e : M ≃ₗ[R] M') (c : Sˣ) (h : ∀ x y, B' (e x) (e y) = (c : S) • B x y)

/-- Conjugation by a linear equivalence carrying one form to a unit multiple of the other. -/
def _root_.LinearEquiv.isometryGroupCongrOfSMul (h : ∀ x y, B' (e x) (e y) = (c : S) • B x y) :
    B.isometryGroup ≃* B'.isometryGroup :=
  TauCeti.Subgroup.congrOfMapEq (LinearEquiv.autCongr e)
    (map_isometryGroup_autCongr_of_smul e c h)

/-- The multiplier does not enter the action of the conjugate. -/
@[simp]
theorem _root_.LinearEquiv.coe_isometryGroupCongrOfSMul_apply
    (g : B.isometryGroup) (x : M') :
    (e.isometryGroupCongrOfSMul c h g : M' ≃ₗ[R] M') x = e ((g : M ≃ₗ[R] M) (e.symm x)) := by
  simp [LinearEquiv.isometryGroupCongrOfSMul, TauCeti.Subgroup.coe_congrOfMapEq_apply]

/-- Inverse transport acts by conjugation by the inverse equivalence. -/
@[simp]
theorem _root_.LinearEquiv.coe_isometryGroupCongrOfSMul_symm_apply
    (g : B'.isometryGroup) (x : M) :
    ((e.isometryGroupCongrOfSMul c h).symm g : M ≃ₗ[R] M) x =
      e.symm ((g : M' ≃ₗ[R] M') (e x)) := by
  simp [LinearEquiv.isometryGroupCongrOfSMul, TauCeti.Subgroup.coe_congrOfMapEq_symm_apply]

/-- A similitude with multiplier one induces the usual isometry group equivalence. -/
@[simp]
theorem _root_.LinearEquiv.isometryGroupCongrOfSMul_one
    (h : ∀ x y, B' (e x) (e y) = ((1 : Sˣ) : S) • B x y) :
    e.isometryGroupCongrOfSMul (1 : Sˣ) h =
      isometryGroupCongr e (by simpa using h) :=
  MulEquiv.ext fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)

/-- For the identity map, transport just reindexes along equality of the isometry groups. -/
theorem _root_.LinearEquiv.isometryGroupCongrOfSMul_refl_eq_subgroupCongr
    {C : M →ₛₗ[I₁] M →ₛₗ[I₂] N}
    (h : ∀ x y, C (LinearEquiv.refl R M x) (LinearEquiv.refl R M y) = (c : S) • B x y) :
    (LinearEquiv.refl R M).isometryGroupCongrOfSMul (B := B) (B' := C) c h =
      MulEquiv.subgroupCongr (B.isometryGroup_eq_of_forall_eq_smul c.isUnit h) :=
  MulEquiv.ext fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)

variable (B) (S) in
/-- Transport by the identity with multiplier one fixes the isometry group. -/
theorem _root_.LinearEquiv.isometryGroupCongrOfSMul_refl :
    (LinearEquiv.refl R M).isometryGroupCongrOfSMul (B := B) (B' := B) (1 : Sˣ)
      (by simp) = MulEquiv.refl _ :=
  MulEquiv.ext fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)

/-- Inverting a similitude inverts its multiplier and its transport. -/
theorem _root_.LinearEquiv.isometryGroupCongrOfSMul_symm :
    (e.isometryGroupCongrOfSMul c h).symm =
      e.symm.isometryGroupCongrOfSMul c⁻¹ (B := B') (B' := B)
        (e.form_symm_apply_eq_inv_smul c h) :=
  MulEquiv.ext fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)

/-- Successive similitudes transport by their composite, with the later multiplier on the left. -/
theorem _root_.LinearEquiv.isometryGroupCongrOfSMul_trans
    {M'' : Type*} [AddCommMonoid M''] [Module R M'']
    {B'' : M'' →ₛₗ[I₁] M'' →ₛₗ[I₂] N} (e' : M' ≃ₗ[R] M'') (d : Sˣ)
    (h' : ∀ x y, B'' (e' x) (e' y) = (d : S) • B' x y) :
    (e.isometryGroupCongrOfSMul c h).trans (e'.isometryGroupCongrOfSMul d h') =
      (e.trans e').isometryGroupCongrOfSMul (d * c) (fun x y ↦ by simp [h', h, mul_smul]) :=
  MulEquiv.ext fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)

end Similitude

variable (B) in
/-- Conjugation by the identity is the identity of the isometry group. -/
@[simp]
theorem isometryGroupCongr_refl :
    isometryGroupCongr (B := B) (LinearEquiv.refl R M) (fun _ _ ↦ by simp) = MulEquiv.refl _ :=
  MulEquiv.ext fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)

/-- Conjugation by `e⁻¹` is the inverse of conjugation by `e`. -/
theorem isometryGroupCongr_symm (e : M ≃ₗ[R] M') (h : ∀ x y, B' (e x) (e y) = B x y) :
    isometryGroupCongr e.symm (fun x y ↦ by rw [← h, e.apply_symm_apply, e.apply_symm_apply]) =
      (isometryGroupCongr e h).symm :=
  MulEquiv.ext fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)

/-- Conjugation by a composite is the composite of the conjugations. -/
theorem isometryGroupCongr_trans {M'' : Type*} [AddCommMonoid M''] [Module R M'']
    {B'' : M'' →ₛₗ[I₁] M'' →ₛₗ[I₂] N} (e : M ≃ₗ[R] M') (e' : M' ≃ₗ[R] M'')
    (h : ∀ x y, B' (e x) (e y) = B x y) (h' : ∀ x y, B'' (e' x) (e' y) = B' x y) :
    isometryGroupCongr (e.trans e') (fun x y ↦ by simp [h, h']) =
      (isometryGroupCongr e h).trans (isometryGroupCongr e' h') :=
  MulEquiv.ext fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)

/-- Conjugation by an element `g` of the isometry group is the inner automorphism
`h ↦ g h g⁻¹`. -/
@[simp]
theorem isometryGroupCongr_coe_eq_conj (g : B.isometryGroup) :
    isometryGroupCongr (g : M ≃ₗ[R] M) (mem_isometryGroup_iff.1 g.prop) = MulAut.conj g :=
  MulEquiv.ext fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)

end Congr

end AddCommMonoid

section Algebra

variable {S : Type*} [CommSemiring S] [Algebra S R] {I₁ I₂ : R →+* R} (B : M →ₛₗ[I₁] M →ₛₗ[I₂] R)

/-- For a form with values in an `S`-algebra `R`, a similitude with multiplier in `S` scales the
form by the image of its multiplier in `R`. -/
theorem similitudeGroup_map_app_eq_algebraMap_mul (g : B.similitudeGroup S) (x y : M) :
    B ((g : (M ≃ₗ[R] M) × Sˣ).1 x) ((g : (M ≃ₗ[R] M) × Sˣ).1 y) =
      algebraMap S R (g : (M ≃ₗ[R] M) × Sˣ).2 * B x y := by
  rw [B.similitudeGroup_map_app S g x y, Units.smul_def, Algebra.smul_def]

end Algebra

section AddCommGroup

variable [AddCommGroup N] [Module R N] {I₁ I₂ : R →+* R} (B : M →ₛₗ[I₁] M →ₛₗ[I₂] N)

/-- The forms `B` and `-B` have the same isometries. -/
@[simp]
theorem isometryGroup_neg : (-B).isometryGroup = B.isometryGroup := by
  ext e
  simp

/-- The forms `B` and `-B` have the same similitudes. -/
@[simp]
theorem similitudeGroup_neg {S : Type*} [Monoid S] [DistribMulAction S N] :
    (-B).similitudeGroup S = B.similitudeGroup S := by
  ext p
  simp [smul_neg]

/-- For a nonzero form, with multipliers in a ring acting on `N` without torsion (for instance a
field `F` acting on an `F`-vector space), a similitude is determined by its action: the multiplier
can be read off from any pair of vectors on which `B` does not vanish. -/
theorem similitudeToLinearEquiv_injective (S : Type*) [Ring S] [IsCancelMulZero S] [Module S N]
    [Module.IsTorsionFree S N]
    (hB : B ≠ 0) : Function.Injective (B.similitudeToLinearEquiv S) := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, B x y ≠ 0 := by
    by_contra! h
    exact hB (ext₂ h)
  refine fun g h hgh ↦ B.similitudeGroup_ext S hgh (Units.ext (smul_left_injective S hxy ?_))
  simp only [similitudeToLinearEquiv_apply] at hgh
  calc ((B.similitudeMultiplier S g : Sˣ) : S) • B x y
      = B ((g : (M ≃ₗ[R] M) × Sˣ).1 x) ((g : (M ≃ₗ[R] M) × Sˣ).1 y) :=
        (B.similitudeGroup_map_app S g x y).symm
    _ = B ((h : (M ≃ₗ[R] M) × Sˣ).1 x) ((h : (M ≃ₗ[R] M) × Sˣ).1 y) := by rw [hgh]
    _ = ((B.similitudeMultiplier S h : Sˣ) : S) • B x y := B.similitudeGroup_map_app S h x y

end AddCommGroup

end LinearMap

/-! ### Skew-adjoint endomorphisms -/

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {I₁ I₂ : R →+* R} (B : M →ₛₗ[I₁] M →ₛₗ[I₂] N)

/-- The endomorphisms `X` of `M` that are skew-adjoint for a sesquilinear form `B`:
`B (X x) y = -B x (X y)`. For a bilinear form this is the carrier of Mathlib's
`LinearMap.skewAdjointSubmodule`; for a form semilinear in its arguments, such as a hermitian
form, it is in general only an additive subgroup. -/
def skewAdjointAddSubgroup : AddSubgroup (M →ₗ[R] M) where
  carrier := {X | ∀ x y, B (X x) y = -B x (X y)}
  zero_mem' _ _ := by simp
  add_mem' {X Y} hX hY x y := by simp [hX x y, hY x y, add_comm]
  neg_mem' {X} hX x y := by simp [hX x y]

variable {B} in
@[simp]
theorem mem_skewAdjointAddSubgroup_iff {X : M →ₗ[R] M} :
    X ∈ B.skewAdjointAddSubgroup ↔ ∀ x y, B (X x) y = -B x (X y) := Iff.rfl

/-! ### Negation -/

/-- Negation `x ↦ -x` is an isometry of every sesquilinear form. -/
theorem neg_mem_isometryGroup : LinearEquiv.neg R ∈ B.isometryGroup :=
  mem_isometryGroup_iff.mpr fun x y ↦ by simp

variable {B} in
/-- An endomorphism is skew-adjoint exactly when it is so on a basis. -/
theorem mem_skewAdjointAddSubgroup_iff_basis {ι : Type*} (b : Module.Basis ι R M)
    {X : M →ₗ[R] M} :
    X ∈ B.skewAdjointAddSubgroup ↔ ∀ i j, B (X (b i)) (b j) = -B (b i) (X (b j)) := by
  refine ⟨fun h i j ↦ h _ _, fun h x y ↦ ?_⟩
  have : B.comp X = -B.compl₂ X := Module.Basis.ext b fun i ↦ Module.Basis.ext b fun j ↦ by
    simpa using h i j
  simpa using LinearMap.congr_fun₂ this x y

end LinearMap

/-! ### The isometry group of a line -/

namespace LinearMap

open Module

/-- **The isometries of a free line are scalars.** On a free module of rank one over a commutative
ring, every isometry of a right-separating `σ`-sesquilinear form is multiplication by a unit `z`
with `σ z * z = 1`. -/
theorem exists_normOneSubgroupToIsometryGroup_eq_of_finrank_eq_one {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [AddCommGroup N] [Module R N] {σ : R →+* R}
    {B : M →ₛₗ[σ] M →ₗ[R] N} (hB : B.SeparatingRight) (hM : finrank R M = 1)
    (g : B.isometryGroup) : ∃ z, B.normOneSubgroupToIsometryGroup z = g := by
  cases subsingleton_or_nontrivial R
  · -- Over the zero ring `M` is zero, so the isometry group is trivial.
    have : Subsingleton M := Module.subsingleton R M
    exact ⟨1, Subtype.ext <| LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨a, ha, -⟩ := existsUnique_eq_smul_id_of_finrank_eq_one hM (g : M ≃ₗ[R] M).toLinearMap
  have hg (w : M) : (g : M ≃ₗ[R] M) w = a • w := by simpa using LinearMap.congr_fun ha w
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hM
  have he (w : M) : e.symm w • e 1 = w := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.apply_symm_apply]
  have hnorm : σ a * a = 1 := by
    have h := mem_isometryGroup_iff.1 g.property (e 1) (e 1)
    simp only [hg, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply] at h
    have h0 : (σ a * a - 1) • e 1 = 0 := hB _ fun x ↦ by
      rw [← he x, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply,
        smul_comm (σ a * a - 1), sub_smul, mul_smul, smul_comm (σ a) a, h, one_smul, sub_self,
        smul_zero]
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.map_eq_zero_iff] at h0
    exact sub_eq_zero.1 h0
  exact ⟨⟨⟨a, σ a, by rw [mul_comm, hnorm], hnorm⟩, TauCeti.mem_normOneSubgroup.2 hnorm⟩,
    Subtype.ext <| LinearEquiv.ext fun w ↦ by rw [coe_normOneSubgroupToIsometryGroup_apply, hg]⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {σ : K →+* K}

/-- On a line, a left-separating sesquilinear form does not vanish on a nonzero vector. -/
theorem SeparatingLeft.apply_self_ne_zero_of_finrank_eq_one {B : V →ₛₗ[σ] V →ₗ[K] K}
    (hB : B.SeparatingLeft) (hV : finrank K V = 1) {v : V} (hv : v ≠ 0) : B v v ≠ 0 :=
  TauCeti.apply_ne_zero_of_finrank_eq_one hV (f := B v)
    (fun h ↦ hv (hB v fun w ↦ by simp [h])) hv

variable (B : V →ₛₗ[σ] V →ₗ[K] K)

/-- **The isometry group of a line.** For a left-separating `σ`-sesquilinear form on a space of
dimension one, scalar multiplication identifies the norm-one units `{c | σ c * c = 1}` with the
isometry group. For a signed hermitian line this is its unitary group. -/
noncomputable def normOneSubgroupEquivIsometryGroup (hB : B.SeparatingLeft)
    (hV : finrank K V = 1) : TauCeti.normOneSubgroup σ ≃* B.isometryGroup :=
  MulEquiv.ofBijective B.normOneSubgroupToIsometryGroup <| by
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨fun a b hab ↦ ?_, exists_normOneSubgroupToIsometryGroup_eq_of_finrank_eq_one
      (fun w hw ↦ by_contra fun h ↦ hB.apply_self_ne_zero_of_finrank_eq_one hV h (hw w)) hV⟩
    have := congrArg (fun e : B.isometryGroup ↦ (e : V ≃ₗ[K] V) v) hab
    simp only [coe_normOneSubgroupToIsometryGroup_apply] at this
    exact Subtype.ext (Units.ext (smul_left_injective K hv this))

/-- `normOneSubgroupEquivIsometryGroup` is scalar multiplication by the norm-one unit. -/
@[simp]
theorem normOneSubgroupEquivIsometryGroup_apply (hB : B.SeparatingLeft) (hV : finrank K V = 1)
    (c : TauCeti.normOneSubgroup σ) :
    B.normOneSubgroupEquivIsometryGroup hB hV c = B.normOneSubgroupToIsometryGroup c := by
  rw [normOneSubgroupEquivIsometryGroup, MulEquiv.ofBijective_apply]

/-- The inverse of `normOneSubgroupEquivIsometryGroup` sends an isometry of a line to the scalar
by which it acts. -/
theorem normOneSubgroupEquivIsometryGroup_symm_apply_smul (hB : B.SeparatingLeft)
    (hV : finrank K V = 1) (e : B.isometryGroup) (x : V) :
    (((B.normOneSubgroupEquivIsometryGroup hB hV).symm e : Kˣ) : K) • x =
      (e : V ≃ₗ[K] V) x := by
  conv_rhs => rw [← (B.normOneSubgroupEquivIsometryGroup hB hV).apply_symm_apply e]
  rw [normOneSubgroupEquivIsometryGroup_apply, coe_normOneSubgroupToIsometryGroup_apply]

end LinearMap
