/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.SpecialOrthogonal
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.FreeModule.Dickson
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso
import TauCeti.LinearAlgebra.Dimension.Nontrivial

/-!
# The special orthogonal group scheme of a form on a finite free module

Let `q` be a nondegenerate quadratic form (`QuadraticForm.IsDiscrNondegenerate`) on a finite free
module `V` over a commutative ring `R`, with orthogonal group scheme `O(q) ⊆ GL(V)`
(`TauCeti.QuadraticOrthogonal.FreeModule.groupScheme`). The *special orthogonal group scheme*
`SO(q)` is the closed subgroup scheme of `O(q)` given by

* the kernel of the Dickson invariant `D_q : O(q) → ℤ/2ℤ`, if the rank of `V` is even and positive;
* the kernel of the determinant, if the rank of `V` is odd;
* `O(q)`, which is trivial, if the rank of `V` is `0`.

Nothing is assumed of `2`. The determinant is `1` on `SO(q)` in every rank, and `SO(q)` is the
kernel of the determinant on points with values in an algebra in which `2` is not a zero divisor. In
characteristic two and even rank the determinant is trivial on `O(q)`, and `SO(q)` is smaller than
its kernel.

The definition uses no basis of `V`. In every basis, `SO(q)` is the matrix group scheme
`TauCeti.QuadraticOrthogonal.dicksonKernelGroupScheme` (even rank) or
`TauCeti.QuadraticOrthogonal.detKernelGroupScheme` (odd rank) of the form with the coefficients of
`q`, and an isometry of quadratic modules induces an isomorphism of their special orthogonal group
schemes.

## Main definitions

* `TauCeti.QuadraticOrthogonal.FreeModule.specialHopfIdeal`: the Hopf ideal of `SO(q)` in the
  coordinate Hopf algebra of `O(q)`.
* `TauCeti.QuadraticOrthogonal.FreeModule.specialGroupScheme` and
  `TauCeti.QuadraticOrthogonal.FreeModule.specialInclusion`: the group scheme `SO(q)` and its closed
  immersion into `O(q)`.
* `TauCeti.QuadraticOrthogonal.FreeModule.specialPointsMulEquiv`: the points of `SO(q)` over `A`, as
  a subgroup of the orthogonal group of `q_A`.
* `TauCeti.QuadraticOrthogonal.FreeModule.specialIsoOfBasisOfEven` and
  `TauCeti.QuadraticOrthogonal.FreeModule.specialIsoOfBasisOfOdd`: the comparison with the matrix
  group scheme of a basis.
* `TauCeti.QuadraticOrthogonal.FreeModule.specialCongr`: transport along an isometry.

## Main results

* `TauCeti.QuadraticOrthogonal.FreeModule.mem_specialPointsSubgroup_iff_splitEvenDickson_eq_zero`:
  in even rank, over an algebra with an isometry `e` from `q` to the split form, a point `g` of
  `O(q)` lies in `SO(q)` exactly when the Dickson invariant of `e g e⁻¹` is `0`.
* `TauCeti.QuadraticOrthogonal.FreeModule.specialPointsSubgroup_eq_subgroupOf_of_odd` and
  `TauCeti.QuadraticOrthogonal.FreeModule.specialPointsSubgroup_eq_subgroupOf_of_isLeftRegular`: in
  odd rank, or where `2` is not a zero divisor, the points of `SO(q)` are the special orthogonal
  group `TauCeti.QuadraticMap.specialOrthogonalGroup` of `q_A`.
* `matrixLinearEquiv_dicksonKernelPointsMulEquiv_comp_specialIsoOfBasisOfEven_hom` and
  `matrixLinearEquiv_detKernelPointsMulEquiv_comp_specialIsoOfBasisOfOdd_hom`, in the namespace
  `TauCeti.QuadraticOrthogonal.FreeModule`: a point of `SO(q)` acts by the matrix of the point that
  it induces in the matrix group of a basis.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.1 to C.3, and Definition C.2.10 (p. 317) for
  the special orthogonal group scheme of a nondegenerate quadratic space.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.QuadraticOrthogonal.FreeModule

universe u u' v v' v'' w

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V]
  {V' : Type v'} [AddCommGroup V'] [Module R V'] [Module.Free R V'] [Module.Finite R V']

/-! ### The kernel of the determinant -/

section DetKernel

/-- **The Hopf ideal of `ker(det) ⊆ O(q)`** in the coordinate Hopf algebra of `O(q)`, for a
quadratic form `q` on a finite free module `V`: the image of the Hopf ideal of `SLₙ` through a basis
of `V`. It cuts out the orthogonal automorphisms of determinant one
(`mem_quotientPointsSubgroup_detKernelHopfIdeal_iff`), so it does not depend on the basis. -/
noncomputable def detKernelHopfIdeal (q : QuadraticForm R V) :
    HopfIdeal R (coordinateHopfAlgebra q) :=
  let e := GeneralLinear.FreeModule.isoOfBasis (Module.Free.chooseFinBasis R V)
  ((SpecialLinear.definingHopfIdeal R _).comapOfSurjective e.symm.hom.hom
    (ConcreteCategory.bijective_of_isIso e.symm.hom).2).map
      (CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q)).hom

/-- **The Hopf ideal of `ker(det) ⊆ O(q)` cuts out the automorphisms of determinant one**, on points
with values in any `R`-algebra. -/
@[simp]
theorem mem_quotientPointsSubgroup_detKernelHopfIdeal_iff (q : QuadraticForm R V) {A : Type w}
    [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (detKernelHopfIdeal q) (CommAlgCat.of R A) ↔
      LinearEquiv.det (pointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) = 1 := by
  let b := Module.Free.chooseFinBasis R V
  rw [detKernelHopfIdeal,
    CommHopfAlgCat.Hom.mem_quotientPointsSubgroup_map_iff_of_eq_mkQuotient _ rfl]
  refine (HopfIdeal.mem_quotientPointsSubgroup_comapOfSurjective_symm_iff
    (GeneralLinear.FreeModule.isoOfBasis b) _ _ _).trans ?_
  rw [SpecialLinear.mem_definingPointsSubgroup_iff_det_eq_one, coe_pointsMulEquiv,
    ← GeneralLinear.FreeModule.pointsMulEquivOfBasis_comp_isoOfBasis_hom b,
    GeneralLinear.pointsMulEquivOfBasis_apply, ← Units.val_eq_one, LinearEquiv.coe_det,
    ← LinearMap.det_toMatrix (b.baseChange A), Module.Basis.toMatrix_matrixLinearEquiv]

/-- **Lying in `ker(det)` is invariant under isometries of the scalar extensions**: let `q` and `q₁`
be forms over `R` and `K`, and let `e` be an isometry from `q_A` to `(q₁)_A` over an algebra `A`
over both. If `e` conjugates the point `p` of `O(q)` to the point `p₁` of `O(q₁)`, then `p` lies in
the kernel of the determinant exactly when `p₁` does. -/
theorem mem_quotientPointsSubgroup_detKernelHopfIdeal_iff_of_orthogonalGroupCongr_eq
    {q : QuadraticForm R V} {K : Type u'} [CommRing K] {W : Type v'} [AddCommGroup W] [Module K W]
    [Module.Free K W] [Module.Finite K W] {q₁ : QuadraticForm K W} {A : Type w} [CommRing A]
    [Algebra R A] [Algebra K A] (e : (q.scalarExtension A).IsometryEquiv (q₁.scalarExtension A))
    {p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)}
    {p₁ : HopfAlgebra.points (R := K) (H := coordinateHopfAlgebra q₁) (CommAlgCat.of K A)}
    (h : e.orthogonalGroupCongr (pointsMulEquiv q A p) = pointsMulEquiv q₁ A p₁) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (detKernelHopfIdeal q) (CommAlgCat.of R A) ↔
      p₁ ∈ CommHopfAlgCat.quotientPointsSubgroup _ (detKernelHopfIdeal q₁)
        (CommAlgCat.of K A) := by
  rw [mem_quotientPointsSubgroup_detKernelHopfIdeal_iff,
    mem_quotientPointsSubgroup_detKernelHopfIdeal_iff, ← h, ← QuadraticMap.orthogonalDet_apply,
    ← QuadraticMap.orthogonalDet_apply,
    QuadraticMap.IsometryEquiv.orthogonalDet_orthogonalGroupCongr]

end DetKernel

variable {q : QuadraticForm R V} (hq : q.IsDiscrNondegenerate)
  {q' : QuadraticForm R V'} (hq' : q'.IsDiscrNondegenerate)

/-! ### The Hopf ideal of `SO(q)` -/

/-- **The Hopf ideal of `SO(q)`** in the coordinate Hopf algebra of `O(q)`, for a nondegenerate form
`q` on a finite free module `V`: that of the kernel of the Dickson invariant if the rank of `V` is
even and positive, and that of the kernel of the determinant otherwise. In rank `0` it is zero
(`specialHopfIdeal_eq_bot_of_finrank_eq_zero`), so that `SO(q) = O(q)`. -/
noncomputable def specialHopfIdeal : HopfIdeal R (coordinateHopfAlgebra q) :=
  if h : Module.finrank R V ≠ 0 ∧ Even (Module.finrank R V) then
    have : NeZero (Module.finrank R V / 2) := ⟨by grind⟩
    CommHopfAlgCat.kernelHopfIdeal (dicksonMap hq (Nat.two_mul_div_two_of_even h.2).symm)
  else detKernelHopfIdeal q

/-- **`SO(q)` is the kernel of the Dickson invariant** in positive even rank. -/
theorem specialHopfIdeal_eq_kernelHopfIdeal_dicksonMap {n : ℕ} [NeZero n]
    (hV : Module.finrank R V = 2 * n) :
    specialHopfIdeal hq = CommHopfAlgCat.kernelHopfIdeal (dicksonMap hq hV) := by
  have h : Module.finrank R V ≠ 0 ∧ Even (Module.finrank R V) :=
    ⟨by have := NeZero.ne n; omega, hV ▸ even_two_mul n⟩
  have key (m : ℕ) [NeZero m] (hm : Module.finrank R V = 2 * m) :
      CommHopfAlgCat.kernelHopfIdeal (dicksonMap hq hm) =
        CommHopfAlgCat.kernelHopfIdeal (dicksonMap hq hV) := by
    obtain rfl : m = n := by omega
    rfl
  have : NeZero (Module.finrank R V / 2) := ⟨by grind⟩
  rw [specialHopfIdeal, dite_eq_left h]
  exact key _ _

/-- `SO(q)` is the kernel of the determinant unless the rank is even and positive. This covers odd
rank (`specialHopfIdeal_eq_detKernelHopfIdeal_of_odd`) and rank `0`, where it is all of `O(q)`
(`specialHopfIdeal_eq_bot_of_finrank_eq_zero`). -/
theorem specialHopfIdeal_eq_detKernelHopfIdeal
    (h : ¬(Module.finrank R V ≠ 0 ∧ Even (Module.finrank R V))) :
    specialHopfIdeal hq = detKernelHopfIdeal q :=
  dite_eq_right h

/-- **`SO(q)` is the kernel of the determinant** in odd rank. -/
theorem specialHopfIdeal_eq_detKernelHopfIdeal_of_odd (hV : Odd (Module.finrank R V)) :
    specialHopfIdeal hq = detKernelHopfIdeal q :=
  specialHopfIdeal_eq_detKernelHopfIdeal hq fun h ↦ Nat.not_even_iff_odd.mpr hV h.2

variable (R V) in
omit [Module.Free R V] [Module.Finite R V] in
/-- **The two cases in the definition of `SO(q)`**: either the rank of `V` is `2n` with `n ≠ 0`, and
`specialHopfIdeal_eq_kernelHopfIdeal_dicksonMap` applies, or the rank is not even and positive, and
`specialHopfIdeal_eq_detKernelHopfIdeal` applies. -/
theorem exists_finrank_eq_two_mul_or_not :
    (∃ n, NeZero n ∧ Module.finrank R V = 2 * n) ∨
      ¬(Module.finrank R V ≠ 0 ∧ Even (Module.finrank R V)) :=
  or_iff_not_imp_right.mpr fun h ↦
    ⟨Module.finrank R V / 2, ⟨by grind⟩, (Nat.two_mul_div_two_of_even (not_not.mp h).2).symm⟩

/-! ### The points of `SO(q)` among those of `O(q)` -/

section Membership

variable {A : Type w} [CommRing A] [Algebra R A]
  (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A))

/-- **The points of `SO(q)` in positive even rank**: a point of `O(q)` lies in `SO(q)` exactly when
its Dickson invariant is `0`. -/
theorem mem_quotientPointsSubgroup_specialHopfIdeal_iff_delta_eq_zero {n : ℕ} [NeZero n]
    (hV : Module.finrank R V = 2 * n) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (specialHopfIdeal hq) (CommAlgCat.of R A) ↔
      p.ofConv ((dicksonMap hq hV).hom
        (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) = 0 := by
  rw [specialHopfIdeal_eq_kernelHopfIdeal_dicksonMap hq hV,
    ← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff, ← mapDomain_dicksonMap_eq_one_iff,
    BialgHom.mapDomain_apply]

/-- **The points of `SO(q)` in odd rank**: a point of `O(q)` lies in `SO(q)` exactly when its
determinant is `1`. -/
theorem mem_quotientPointsSubgroup_specialHopfIdeal_iff_det_eq_one_of_odd
    (hV : Odd (Module.finrank R V)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (specialHopfIdeal hq) (CommAlgCat.of R A) ↔
      LinearEquiv.det (pointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) = 1 := by
  rw [specialHopfIdeal_eq_detKernelHopfIdeal_of_odd hq hV,
    mem_quotientPointsSubgroup_detKernelHopfIdeal_iff]

variable {p} in
/-- **`SO(q)` has determinant one**, in every rank. -/
theorem det_eq_one_of_mem_quotientPointsSubgroup_specialHopfIdeal
    (hp : p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (specialHopfIdeal hq) (CommAlgCat.of R A)) :
    LinearEquiv.det (pointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) = 1 := by
  obtain ⟨n, _, hV⟩ | h := exists_finrank_eq_two_mul_or_not R V
  · rw [mem_quotientPointsSubgroup_specialHopfIdeal_iff_delta_eq_zero hq p hV] at hp
    rw [← Units.val_eq_one, LinearEquiv.coe_det, det_eq_one_sub_two_mul_dicksonMap_delta hq hV, hp,
      mul_zero, sub_zero]
  · rwa [specialHopfIdeal_eq_detKernelHopfIdeal hq h,
      mem_quotientPointsSubgroup_detKernelHopfIdeal_iff] at hp

/-- **Where `2` is not a zero divisor, `SO(q)` is the kernel of the determinant on `O(q)`**, in
every rank. -/
theorem mem_quotientPointsSubgroup_specialHopfIdeal_iff_det_eq_one_of_isLeftRegular
    (h2 : IsLeftRegular (2 : A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (specialHopfIdeal hq) (CommAlgCat.of R A) ↔
      LinearEquiv.det (pointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) = 1 := by
  refine ⟨det_eq_one_of_mem_quotientPointsSubgroup_specialHopfIdeal hq, fun hp ↦ ?_⟩
  obtain ⟨n, _, hV⟩ | h := exists_finrank_eq_two_mul_or_not R V
  · rw [mem_quotientPointsSubgroup_specialHopfIdeal_iff_delta_eq_zero hq p hV]
    rw [← Units.val_eq_one, LinearEquiv.coe_det, det_eq_one_sub_two_mul_dicksonMap_delta hq hV,
      sub_eq_self] at hp
    exact h2 (hp.trans (mul_zero 2).symm)
  · rwa [specialHopfIdeal_eq_detKernelHopfIdeal hq h,
      mem_quotientPointsSubgroup_detKernelHopfIdeal_iff]

end Membership

/-- **In rank `0`, `SO(q) = O(q)`**: the Hopf ideal of `SO(q)` is zero. -/
theorem specialHopfIdeal_eq_bot_of_finrank_eq_zero (hV : Module.finrank R V = 0) :
    specialHopfIdeal hq = ⊥ := by
  have : Subsingleton V := by
    have := Module.nontrivial_of_finrank_ne_one (R := R) (M := V) (by omega)
    exact (Module.finrank_eq_zero_iff_of_free R V).mp hV
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ Subgroup.ext fun p ↦ ?_
  have : Subsingleton (A ⊗[R] V) := inferInstance
  refine iff_of_true ?_ ?_
  · rw [specialHopfIdeal_eq_detKernelHopfIdeal hq fun h ↦ h.1 hV]
    refine (mem_quotientPointsSubgroup_detKernelHopfIdeal_iff q p).mpr ?_
    rw [Subsingleton.elim (pointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) 1, map_one]
  · rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    exact fun x hx ↦ by rw [HopfIdeal.mem_bot.mp hx, map_zero]

/-! ### The group scheme `SO(q)` -/

/-- The coordinate Hopf algebra of `SO(q)`. -/
noncomputable abbrev specialCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (coordinateHopfAlgebra q) (specialHopfIdeal hq)

/-- **The special orthogonal group scheme `SO(q)`** of a nondegenerate quadratic form `q` on a
finite free module, a closed subgroup scheme of `O(q)`. -/
noncomputable abbrev specialGroupScheme :
    Grp (Over (AlgebraicGeometry.Spec (CommRingCat.of R))) :=
  CommHopfAlgCat.quotientSpec (coordinateHopfAlgebra q) (specialHopfIdeal hq)

/-- The inclusion of `SO(q)` into `O(q)`. Its composite with
`TauCeti.QuadraticOrthogonal.FreeModule.inclusion` is the inclusion of `SO(q)` into `GL(V)`. -/
noncomputable def specialInclusion : specialGroupScheme hq ⟶ groupScheme q :=
  CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra q) (specialHopfIdeal hq)

/-- The inclusion of `SO(q)` is the quotient-spectrum inclusion at its Hopf ideal. -/
theorem specialInclusion_def :
    specialInclusion hq =
      CommHopfAlgCat.quotientSpecι (coordinateHopfAlgebra q) (specialHopfIdeal hq) :=
  (rfl)

/-- **`SO(q)` is a closed subgroup scheme of `O(q)`.** -/
instance isClosedImmersion_specialInclusion :
    AlgebraicGeometry.IsClosedImmersion (specialInclusion hq).hom.hom.left := by
  rw [specialInclusion_def]
  infer_instance

/-- **`SO(q)` is a closed subgroup scheme of `GL(V)`.** -/
theorem isClosedImmersion_specialInclusion_comp_inclusion :
    AlgebraicGeometry.IsClosedImmersion (specialInclusion hq ≫ inclusion q).hom.hom.left :=
  -- The scheme morphism of a composite of group homomorphisms is by definition the composite.
  inferInstanceAs (AlgebraicGeometry.IsClosedImmersion
    ((specialInclusion hq).hom.hom.left ≫ (inclusion q).hom.hom.left))

/-! ### Points -/

section Points

variable (A : Type w) [CommRing A] [Algebra R A]

/-- **The points of `SO(q)` over `A`**, as a subgroup of the orthogonal group of `q_A`. -/
noncomputable def specialPointsSubgroup :
    Subgroup (QuadraticMap.orthogonalGroup (q.scalarExtension A)) :=
  (CommHopfAlgCat.quotientPointsSubgroup _ (specialHopfIdeal hq) (CommAlgCat.of R A)).comap
    ((pointsMulEquiv q A).symm : QuadraticMap.orthogonalGroup (q.scalarExtension A) →* _)

variable {A} in
/-- The automorphism of a point `p` of `O(q)` lies in `specialPointsSubgroup` exactly when `p` kills
the Hopf ideal of `SO(q)`. -/
@[simp]
theorem pointsMulEquiv_mem_specialPointsSubgroup_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    pointsMulEquiv q A p ∈ specialPointsSubgroup hq A ↔
      p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (specialHopfIdeal hq) (CommAlgCat.of R A) := by
  rw [specialPointsSubgroup, Subgroup.mem_comap, MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply]

variable {A} in
/-- **The points of `SO(q)` over an algebra which splits `q`**, in positive even rank: if `e` is an
isometry from `q_A` to the split form, an orthogonal automorphism `g` lies in `SO(q)` exactly when
the Dickson invariant of `e g e⁻¹` is `0`. -/
theorem mem_specialPointsSubgroup_iff_splitEvenDickson_eq_zero {n : ℕ} [NeZero n]
    (hV : Module.finrank R V = 2 * n)
    (e : (q.scalarExtension A).IsometryEquiv (splitEvenForm A n))
    (g : QuadraticMap.orthogonalGroup (q.scalarExtension A)) :
    g ∈ specialPointsSubgroup hq A ↔ splitEvenDickson (e.orthogonalGroupCongr g) = 0 := by
  obtain ⟨p, rfl⟩ := (pointsMulEquiv q A).surjective g
  rw [pointsMulEquiv_mem_specialPointsSubgroup_iff,
    mem_quotientPointsSubgroup_specialHopfIdeal_iff_delta_eq_zero hq p hV,
    dicksonMap_delta_eq_splitEvenDickson hq hV e]

/-- If the points of `SO(q)` among those of `O(q)` are the ones of determinant one, they form the
special orthogonal group of `q_A`. -/
private theorem specialPointsSubgroup_eq_subgroupOf_of_forall_mem_iff
    (h : ∀ p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A),
      p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (specialHopfIdeal hq) (CommAlgCat.of R A) ↔
        LinearEquiv.det (pointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) = 1) :
    specialPointsSubgroup hq A =
      (QuadraticMap.specialOrthogonalGroup (q.scalarExtension A)).subgroupOf
        (QuadraticMap.orthogonalGroup (q.scalarExtension A)) := by
  ext g
  obtain ⟨p, rfl⟩ := (pointsMulEquiv q A).surjective g
  rw [pointsMulEquiv_mem_specialPointsSubgroup_iff, h p, Subgroup.mem_subgroupOf,
    QuadraticMap.mem_specialOrthogonalGroup_iff]
  exact (and_iff_right (pointsMulEquiv q A p).property).symm

/-- **In odd rank the points of `SO(q)` are the special orthogonal group of `q_A`.** -/
theorem specialPointsSubgroup_eq_subgroupOf_of_odd (hV : Odd (Module.finrank R V)) :
    specialPointsSubgroup hq A =
      (QuadraticMap.specialOrthogonalGroup (q.scalarExtension A)).subgroupOf
        (QuadraticMap.orthogonalGroup (q.scalarExtension A)) :=
  specialPointsSubgroup_eq_subgroupOf_of_forall_mem_iff hq A fun p ↦
    mem_quotientPointsSubgroup_specialHopfIdeal_iff_det_eq_one_of_odd hq p hV

/-- **Where `2` is not a zero divisor the points of `SO(q)` are the special orthogonal group of
`q_A`**, in every rank. -/
theorem specialPointsSubgroup_eq_subgroupOf_of_isLeftRegular (h2 : IsLeftRegular (2 : A)) :
    specialPointsSubgroup hq A =
      (QuadraticMap.specialOrthogonalGroup (q.scalarExtension A)).subgroupOf
        (QuadraticMap.orthogonalGroup (q.scalarExtension A)) :=
  specialPointsSubgroup_eq_subgroupOf_of_forall_mem_iff hq A fun p ↦
    mem_quotientPointsSubgroup_specialHopfIdeal_iff_det_eq_one_of_isLeftRegular hq p h2

/-- **The points of `SO(q)`** with values in an `R`-algebra `A` form the subgroup
`specialPointsSubgroup hq A` of the orthogonal group of `q_A`. -/
noncomputable def specialPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := specialCoordinateHopfAlgebra hq) (CommAlgCat.of R A) ≃*
      specialPointsSubgroup hq A :=
  CommHopfAlgCat.quotientPointsMulEquivOfMemIff _ (specialHopfIdeal hq) (pointsMulEquiv q A) _
    fun p ↦ (pointsMulEquiv_mem_specialPointsSubgroup_iff hq p).symm

/-- Under the identifications of points, the inclusion of `SO(q)` into `O(q)` is the inclusion of
`specialPointsSubgroup hq A` into the orthogonal group of `q_A`. -/
@[simp]
theorem coe_specialPointsMulEquiv
    (p : HopfAlgebra.points (R := R) (H := specialCoordinateHopfAlgebra hq) (CommAlgCat.of R A)) :
    (specialPointsMulEquiv hq A p : QuadraticMap.orthogonalGroup (q.scalarExtension A)) =
      pointsMulEquiv q A
        (CommHopfAlgCat.quotientPointsHom _ (specialHopfIdeal hq) (CommAlgCat.of R A) p) :=
  CommHopfAlgCat.coe_quotientPointsMulEquivOfMemIff _ _ _ _ _ p

variable {A} in
/-- **The points of `SO(q)` are natural in the value algebra**: the map `A ⊗[R] V → B ⊗[R] V`
induced by `φ : A →ₐ[R] B` intertwines a point over `A` with its image over `B`. -/
theorem specialPointsMulEquiv_mapValue_rTensor {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := specialCoordinateHopfAlgebra hq) (CommAlgCat.of R A))
    (x : A ⊗[R] V) :
    ((specialPointsMulEquiv hq B
        (AlgHom.mapValue (H := specialCoordinateHopfAlgebra hq) φ p) :
          QuadraticMap.orthogonalGroup (q.scalarExtension B)) : (B ⊗[R] V) ≃ₗ[B] (B ⊗[R] V))
        (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V (((specialPointsMulEquiv hq A p :
        QuadraticMap.orthogonalGroup (q.scalarExtension A)) : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) x) := by
  rw [coe_specialPointsMulEquiv, coe_specialPointsMulEquiv,
    ← CommHopfAlgCat.mapValue_quotientPointsHom, pointsMulEquiv_mapValue_rTensor]

end Points

/-! ### Comparison with the matrix group of a basis -/

section Even

variable {n : ℕ} [NeZero n] (b : Module.Basis (Fin (2 * n)) R V)

/-- Through every basis of `V` with `2n ≥ 2` elements, the Hopf ideal of `SO(q)` is that of the
kernel of the Dickson invariant in the matrix group scheme. -/
theorem comapOfSurjective_specialHopfIdeal_isoOfBasis_of_even :
    (specialHopfIdeal hq).comapOfSurjective (isoOfBasis q b).hom.hom
        (ConcreteCategory.bijective_of_isIso (isoOfBasis q b).hom).2 =
      dicksonKernelHopfIdeal (hq.basisRepr b).isFlatLocallySplit := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton (QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) (q.basisRepr b)) :=
      Module.subsingleton R _
    exact Subsingleton.elim _ _
  have hV : Module.finrank R V = 2 * n := by simpa using Module.finrank_eq_card_basis b
  refine (HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup _ _ _).mpr
    fun A p ↦ ?_
  rw [mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff,
    mem_quotientPointsSubgroup_specialHopfIdeal_iff_delta_eq_zero hq p hV,
    ← dicksonMap_comp_isoOfBasis_hom hq hV b, _root_.CommHopfAlgCat.comp_apply]
  -- Restricting `p` along `isoOfBasis` is by definition precomposition.
  exact Iff.rfl

/-- **`SO(q)` in a basis, in even rank.** For every basis `b` of `V` with `2n ≥ 2` elements, the
coordinate Hopf algebra of the kernel of the Dickson invariant of `q.basisRepr b` is isomorphic to
that of `SO(q)`, compatibly with the comparison of the orthogonal groups. -/
noncomputable def specialIsoOfBasisOfEven :
    dicksonKernelCoordinateHopfAlgebra (hq.basisRepr b).isFlatLocallySplit ≅
      specialCoordinateHopfAlgebra hq :=
  CommHopfAlgCat.quotientIsoOfComapEq (isoOfBasis q b) (specialHopfIdeal hq)
    (comapOfSurjective_specialHopfIdeal_isoOfBasis_of_even hq b)

/-- The comparison of `SO(q)` with the matrix group of a basis is compatible with the coordinate
morphisms of the inclusions into the orthogonal groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_specialIsoOfBasisOfEven_hom :
    CommHopfAlgCat.mkQuotient _ (dicksonKernelHopfIdeal (hq.basisRepr b).isFlatLocallySplit) ≫
        (specialIsoOfBasisOfEven hq b).hom =
      (isoOfBasis q b).hom ≫ CommHopfAlgCat.mkQuotient _ (specialHopfIdeal hq) :=
  CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom _ _ _

/-- **The comparison with the matrix group preserves the action on `A ⊗[R] V`**, in positive even
rank: a point of `SO(q)` acts by the matrix of the point that it induces, in the basis
`b.baseChange A`. -/
@[simp]
theorem matrixLinearEquiv_dicksonKernelPointsMulEquiv_comp_specialIsoOfBasisOfEven_hom
    (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := specialCoordinateHopfAlgebra hq) (CommAlgCat.of R A)) :
    (b.baseChange A).matrixLinearEquiv
      (dicksonKernelPointsMulEquiv (hq.basisRepr b).isFlatLocallySplit A
        (toConv (p.ofConv.comp ((specialIsoOfBasisOfEven hq b).hom.hom :
          dicksonKernelCoordinateHopfAlgebra (hq.basisRepr b).isFlatLocallySplit →ₐ[R]
            specialCoordinateHopfAlgebra hq))) :
        QuadraticOrthogonal.pointsSubgroup R (2 * n) (q.basisRepr b) A) =
      ((specialPointsMulEquiv hq A p : QuadraticMap.orthogonalGroup (q.scalarExtension A)) :
        (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) := by
  rw [coe_dicksonKernelPointsMulEquiv, coe_specialPointsMulEquiv, specialIsoOfBasisOfEven,
    CommHopfAlgCat.quotientPointsHom_comp_quotientIsoOfComapEq_hom,
    matrixLinearEquiv_pointsMulEquiv_comp_isoOfBasis_hom]

/-- **`SO(q)` is the matrix group scheme of every basis**, in positive even rank. -/
noncomputable def specialGroupSchemeIsoOfBasisOfEven :
    specialGroupScheme hq ≅ dicksonKernelGroupScheme (hq.basisRepr b).isFlatLocallySplit :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (specialIsoOfBasisOfEven hq b).op

/-- The comparison of group schemes is the spectrum of the comparison of coordinate algebras. -/
theorem specialGroupSchemeIsoOfBasisOfEven_def :
    specialGroupSchemeIsoOfBasisOfEven hq b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (specialIsoOfBasisOfEven hq b).op :=
  (rfl)

/-- **The comparison with the matrix group scheme is compatible with the inclusions** of the special
orthogonal group schemes into the orthogonal group schemes, in positive even rank. -/
@[reassoc]
theorem specialGroupSchemeIsoOfBasisOfEven_hom_comp_dicksonKernelInclusion :
    (specialGroupSchemeIsoOfBasisOfEven hq b).hom ≫
        dicksonKernelInclusion (hq.basisRepr b).isFlatLocallySplit =
      specialInclusion hq ≫ (groupSchemeIsoOfBasis q b).hom := by
  rw [specialGroupSchemeIsoOfBasisOfEven_def, groupSchemeIsoOfBasis_def, specialInclusion_def,
    dicksonKernelInclusion_def, CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.quotientSpecι_def,
    CommHopfAlgCat.quotientSpecι_def]
  simp only [Functor.mapIso_hom, Iso.op_hom, ← Functor.map_comp, ← op_comp,
    mkQuotient_comp_specialIsoOfBasisOfEven_hom]

end Even

section Odd

variable {n : ℕ} (hn : Odd n) (b : Module.Basis (Fin n) R V)

include hn in
/-- Through every basis of `V` with an odd number of elements, the Hopf ideal of `SO(q)` is that of
the kernel of the determinant in the matrix group scheme. -/
theorem comapOfSurjective_specialHopfIdeal_isoOfBasis_of_odd :
    (specialHopfIdeal hq).comapOfSurjective (isoOfBasis q b).hom.hom
        (ConcreteCategory.bijective_of_isIso (isoOfBasis q b).hom).2 =
      (QuadraticOrthogonal.detKernelHopfIdeal R n (q.basisRepr b)).map
        (CommHopfAlgCat.mkQuotient _
          (QuadraticOrthogonal.definingHopfIdeal R n (q.basisRepr b))).hom := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton (QuadraticOrthogonal.coordinateHopfAlgebra R n (q.basisRepr b)) :=
      Module.subsingleton R _
    exact Subsingleton.elim _ _
  have hV : Odd (Module.finrank R V) := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact hn
  refine (HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup _ _ _).mpr
    fun A p ↦ ?_
  rw [mem_quotientPointsSubgroup_specialHopfIdeal_iff_det_eq_one_of_odd hq p hV,
    CommHopfAlgCat.Hom.mem_quotientPointsSubgroup_map_iff_of_eq_mkQuotient _ rfl,
    ← GeneralLinear.pointsMulEquiv_mem_hopfIdealPointsSubgroup_iff,
    hopfIdealPointsSubgroup_detKernelHopfIdeal, mem_detKernelPointsSubgroup_iff,
    pointsMulEquiv_coe, and_iff_right (Subtype.property _),
    ← matrixLinearEquiv_pointsMulEquiv_comp_isoOfBasis_hom q b A p,
    ← Units.val_eq_one, LinearEquiv.coe_det,
    ← LinearMap.det_toMatrix (b.baseChange A), Module.Basis.toMatrix_matrixLinearEquiv]

/-- **`SO(q)` in a basis, in odd rank.** For every basis `b` of `V` with an odd number `n` of
elements, the coordinate Hopf algebra of the closed subgroup scheme `ker(det) ⊆ O(q.basisRepr b)` of
`GLₙ` is isomorphic to that of `SO(q)`, compatibly with the comparison of the general linear
groups. -/
noncomputable def specialIsoOfBasisOfOdd :
    detKernelCoordinateHopfAlgebra R n (q.basisRepr b) ≅ specialCoordinateHopfAlgebra hq :=
  CommHopfAlgCat.Hom.quotientIsoQuotientQuotient (CommHopfAlgCat.mkQuotient _ _) rfl
      (definingHopfIdeal_le_detKernelHopfIdeal R n (q.basisRepr b)) ≪≫
    CommHopfAlgCat.quotientIsoOfComapEq (isoOfBasis q b) (specialHopfIdeal hq)
      (comapOfSurjective_specialHopfIdeal_isoOfBasis_of_odd hq hn b)

/-- The comparison of `SO(q)` with the matrix group of a basis is compatible with the coordinate
morphisms of the inclusions into the general linear groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_specialIsoOfBasisOfOdd_hom :
    CommHopfAlgCat.mkQuotient _ (QuadraticOrthogonal.detKernelHopfIdeal R n (q.basisRepr b)) ≫
        (specialIsoOfBasisOfOdd hq hn b).hom =
      (GeneralLinear.FreeModule.isoOfBasis b).hom ≫
        CommHopfAlgCat.mkQuotient _ (definingHopfIdeal q) ≫
          CommHopfAlgCat.mkQuotient _ (specialHopfIdeal hq) := by
  rw [specialIsoOfBasisOfOdd, Iso.trans_hom,
    CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoQuotientQuotient_hom_assoc,
    CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom, mkQuotient_comp_isoOfBasis_hom_assoc]

/-- **The comparison with the matrix group preserves the action on `A ⊗[R] V`**, in odd rank: a
point of `SO(q)` acts by the matrix of the point that it induces, in the basis `b.baseChange A`. -/
@[simp]
theorem matrixLinearEquiv_detKernelPointsMulEquiv_comp_specialIsoOfBasisOfOdd_hom
    (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := specialCoordinateHopfAlgebra hq) (CommAlgCat.of R A)) :
    (b.baseChange A).matrixLinearEquiv
      (detKernelPointsMulEquiv R n (q.basisRepr b) A
        (toConv (p.ofConv.comp ((specialIsoOfBasisOfOdd hq hn b).hom.hom :
          detKernelCoordinateHopfAlgebra R n (q.basisRepr b) →ₐ[R]
            specialCoordinateHopfAlgebra hq)))) =
      ((specialPointsMulEquiv hq A p : QuadraticMap.orthogonalGroup (q.scalarExtension A)) :
        (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) := by
  have h : CommHopfAlgCat.quotientPointsHom _
        (QuadraticOrthogonal.detKernelHopfIdeal R n (q.basisRepr b)) (CommAlgCat.of R A)
        (toConv (p.ofConv.comp ((specialIsoOfBasisOfOdd hq hn b).hom.hom :
          detKernelCoordinateHopfAlgebra R n (q.basisRepr b) →ₐ[R]
            specialCoordinateHopfAlgebra hq))) =
      toConv ((CommHopfAlgCat.quotientPointsHom _ (definingHopfIdeal q) (CommAlgCat.of R A)
        (CommHopfAlgCat.quotientPointsHom _ (specialHopfIdeal hq)
          (CommAlgCat.of R A) p)).ofConv.comp ((GeneralLinear.FreeModule.isoOfBasis b).hom.hom :
            GeneralLinear.coordinateHopfAlgebra R n →ₐ[R]
              GeneralLinear.FreeModule.coordinateHopfAlgebra R V)) := by
    rw [CommHopfAlgCat.quotientPointsHom_apply, CommHopfAlgCat.quotientPointsHom_apply,
      CommHopfAlgCat.quotientPointsHom_apply]
    refine WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)
    -- Both sides evaluate `p` on the image of `x`, along the two sides of the square.
    exact congrArg (fun φ : GeneralLinear.coordinateHopfAlgebra R n ⟶
      specialCoordinateHopfAlgebra hq ↦ p.ofConv (φ.hom x))
      (mkQuotient_comp_specialIsoOfBasisOfOdd_hom hq hn b)
  rw [← detKernelPointsMulEquiv_coe, h, ← GeneralLinear.pointsMulEquivOfBasis_apply,
    GeneralLinear.FreeModule.pointsMulEquivOfBasis_comp_isoOfBasis_hom, coe_specialPointsMulEquiv,
    coe_pointsMulEquiv]

/-- **`SO(q)` is the matrix group scheme of every basis**, in odd rank. -/
noncomputable def specialGroupSchemeIsoOfBasisOfOdd :
    specialGroupScheme hq ≅ detKernelGroupScheme R n (q.basisRepr b) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (specialIsoOfBasisOfOdd hq hn b).op

/-- The comparison of group schemes is the spectrum of the comparison of coordinate algebras. -/
theorem specialGroupSchemeIsoOfBasisOfOdd_def :
    specialGroupSchemeIsoOfBasisOfOdd hq hn b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (specialIsoOfBasisOfOdd hq hn b).op :=
  (rfl)

/-- **The comparison with the matrix group scheme is compatible with the inclusions** of the special
orthogonal group schemes into the general linear group schemes, in odd rank. -/
@[reassoc]
theorem specialGroupSchemeIsoOfBasisOfOdd_hom_comp_detKernelInclusion :
    (specialGroupSchemeIsoOfBasisOfOdd hq hn b).hom ≫ detKernelInclusion R n (q.basisRepr b) =
      specialInclusion hq ≫ inclusion q ≫
        (GeneralLinear.FreeModule.groupSchemeIsoOfBasis b).hom := by
  rw [specialGroupSchemeIsoOfBasisOfOdd_def, GeneralLinear.FreeModule.groupSchemeIsoOfBasis_def,
    specialInclusion_def, inclusion_def, detKernelInclusion_def,
    GeneralLinear.hopfIdealInclusion_def, CommHopfAlgCat.quotientSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, CommHopfAlgCat.quotientSpecι_def]
  simp only [Functor.mapIso_hom, Iso.op_hom, Iso.trans_hom, eqToIso.hom, ← Functor.map_comp_assoc,
    ← op_comp, mkQuotient_comp_specialIsoOfBasisOfOdd_hom, Category.assoc]

end Odd

/-! ### Transport along isometries -/

section Congr

variable {hq hq'} {V'' : Type v''} [AddCommGroup V''] [Module R V''] [Module.Free R V'']
  [Module.Finite R V''] {q'' : QuadraticForm R V''} {hq'' : q''.IsDiscrNondegenerate}

/-- Transport along an isometry carries the Hopf ideal of `SO(q')` to that of `SO(q)`. -/
theorem comapOfSurjective_specialHopfIdeal_congr (e : q.IsometryEquiv q') :
    (specialHopfIdeal hq').comapOfSurjective (congr e).hom.hom
        (ConcreteCategory.bijective_of_isIso (congr e).hom).2 = specialHopfIdeal hq := by
  have hr : Module.finrank R V = Module.finrank R V' := e.toLinearEquiv.finrank_eq
  refine (HopfIdeal.comapOfSurjective_eq_iff_forall_mem_quotientPointsSubgroup _ _ _).mpr
    fun A p ↦ ?_
  obtain ⟨n, _, hn⟩ | h := exists_finrank_eq_two_mul_or_not R V
  · rw [mem_quotientPointsSubgroup_specialHopfIdeal_iff_delta_eq_zero hq _ hn,
      mem_quotientPointsSubgroup_specialHopfIdeal_iff_delta_eq_zero hq' p (hr.symm.trans hn),
      ← dicksonMap_comp_congr_hom hq hn hq' (hr.symm.trans hn) e, _root_.CommHopfAlgCat.comp_apply]
    -- Restricting `p` along `congr e` is by definition precomposition.
    exact Iff.rfl
  · rw [specialHopfIdeal_eq_detKernelHopfIdeal hq h,
      specialHopfIdeal_eq_detKernelHopfIdeal hq' (hr ▸ h)]
    exact mem_quotientPointsSubgroup_detKernelHopfIdeal_iff_of_orthogonalGroupCongr_eq
      (e.scalarExtension A) (orthogonalGroupCongr_pointsMulEquiv_comp_congr_hom e A p)

variable (hq hq') in
/-- **Isometric nondegenerate quadratic modules have isomorphic special orthogonal groups**, on
coordinate Hopf algebras. -/
noncomputable def specialCongr (e : q.IsometryEquiv q') :
    specialCoordinateHopfAlgebra hq ≅ specialCoordinateHopfAlgebra hq' :=
  CommHopfAlgCat.quotientIsoOfComapEq (congr e) (specialHopfIdeal hq')
    (comapOfSurjective_specialHopfIdeal_congr e)

/-- Transport of special orthogonal groups along an isometry is compatible with the coordinate
morphisms of the inclusions into the orthogonal groups. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_specialCongr_hom (e : q.IsometryEquiv q') :
    CommHopfAlgCat.mkQuotient _ (specialHopfIdeal hq) ≫ (specialCongr hq hq' e).hom =
      (congr e).hom ≫ CommHopfAlgCat.mkQuotient _ (specialHopfIdeal hq') :=
  CommHopfAlgCat.mkQuotient_comp_quotientIsoOfComapEq_hom _ _ _

/-- **Transport along an isometry is conjugation on points**: a point of `SO(q')` is the conjugate
by the isometry of the point of `SO(q)` that it induces. -/
@[simp]
theorem orthogonalGroupCongr_specialPointsMulEquiv_comp_specialCongr_hom (e : q.IsometryEquiv q')
    (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := specialCoordinateHopfAlgebra hq') (CommAlgCat.of R A)) :
    (e.scalarExtension A).orthogonalGroupCongr (specialPointsMulEquiv hq A
        (toConv (p.ofConv.comp ((specialCongr hq hq' e).hom.hom :
          specialCoordinateHopfAlgebra hq →ₐ[R] specialCoordinateHopfAlgebra hq')))) =
      specialPointsMulEquiv hq' A p := by
  rw [coe_specialPointsMulEquiv, coe_specialPointsMulEquiv, specialCongr,
    CommHopfAlgCat.quotientPointsHom_comp_quotientIsoOfComapEq_hom,
    orthogonalGroupCongr_pointsMulEquiv_comp_congr_hom]

variable (hq) in
/-- Transport along the identity is the identity. -/
@[simp]
theorem specialCongr_refl :
    specialCongr hq hq (.refl q) = Iso.refl (specialCoordinateHopfAlgebra hq) :=
  Iso.ext <| CommHopfAlgCat.mkQuotient_hom_ext <| by
    rw [mkQuotient_comp_specialCongr_hom, congr_refl, Iso.refl_hom, Iso.refl_hom,
      Category.id_comp, Category.comp_id]

variable (hq hq' hq'') in
/-- Transport respects composition of isometries. -/
theorem specialCongr_trans (e : q.IsometryEquiv q') (e' : q'.IsometryEquiv q'') :
    specialCongr hq hq'' (e.trans e') = specialCongr hq hq' e ≪≫ specialCongr hq' hq'' e' :=
  Iso.ext <| CommHopfAlgCat.mkQuotient_hom_ext <| by
    rw [mkQuotient_comp_specialCongr_hom, congr_trans, Iso.trans_hom, Iso.trans_hom,
      mkQuotient_comp_specialCongr_hom_assoc, mkQuotient_comp_specialCongr_hom, Category.assoc]

variable (hq hq') in
/-- The inverse of transport along `e` is transport along `e.symm`. -/
@[simp]
theorem specialCongr_symm (e : q.IsometryEquiv q') :
    (specialCongr hq hq' e).symm = specialCongr hq' hq e.symm := by
  have he : e.trans e.symm = .refl q :=
    DFunLike.ext _ _ fun x ↦ by
      rw [QuadraticMap.IsometryEquiv.trans_apply, QuadraticMap.IsometryEquiv.symm_apply_apply,
        QuadraticMap.IsometryEquiv.refl_apply]
  exact Iso.ext ((Iso.hom_comp_eq_id (specialCongr hq hq' e)).1 (by
    rw [← Iso.trans_hom, ← specialCongr_trans, he, specialCongr_refl, Iso.refl_hom])).symm

variable (hq hq') in
/-- **Isometric nondegenerate quadratic modules have isomorphic special orthogonal group
schemes.** -/
noncomputable def specialGroupSchemeCongr (e : q.IsometryEquiv q') :
    specialGroupScheme hq ≅ specialGroupScheme hq' :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (specialCongr hq hq' e).symm.op

/-- The isomorphism of special orthogonal group schemes is the spectrum of the one of coordinate
algebras. -/
theorem specialGroupSchemeCongr_def (e : q.IsometryEquiv q') :
    specialGroupSchemeCongr hq hq' e =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (specialCongr hq hq' e).symm.op :=
  (rfl)

variable (hq) in
/-- Transport of group schemes along the identity is the identity. -/
@[simp]
theorem specialGroupSchemeCongr_refl :
    specialGroupSchemeCongr hq hq (.refl q) = Iso.refl (specialGroupScheme hq) := by
  rw [specialGroupSchemeCongr_def, specialCongr_refl, Iso.refl_symm, Iso.op_refl,
    Functor.mapIso_refl]

variable (hq hq' hq'') in
/-- Transport of group schemes respects composition of isometries. -/
theorem specialGroupSchemeCongr_trans (e : q.IsometryEquiv q') (e' : q'.IsometryEquiv q'') :
    specialGroupSchemeCongr hq hq'' (e.trans e') =
      specialGroupSchemeCongr hq hq' e ≪≫ specialGroupSchemeCongr hq' hq'' e' := by
  rw [specialGroupSchemeCongr_def, specialGroupSchemeCongr_def, specialGroupSchemeCongr_def,
    specialCongr_trans hq hq' hq'', Iso.trans_symm, Iso.op_trans, Functor.mapIso_trans]

variable (hq hq') in
/-- The inverse of transport of group schemes along `e` is transport along `e.symm`. -/
@[simp]
theorem specialGroupSchemeCongr_symm (e : q.IsometryEquiv q') :
    (specialGroupSchemeCongr hq hq' e).symm = specialGroupSchemeCongr hq' hq e.symm := by
  rw [specialGroupSchemeCongr_def, specialGroupSchemeCongr_def, ← specialCongr_symm,
    ← Functor.mapIso_symm, ← Iso.op_symm]

/-- **Transport along an isometry is compatible with the inclusions** of the special orthogonal
group schemes into the orthogonal group schemes. -/
@[reassoc]
theorem specialGroupSchemeCongr_hom_comp_specialInclusion (e : q.IsometryEquiv q') :
    (specialGroupSchemeCongr hq hq' e).hom ≫ specialInclusion hq' =
      specialInclusion hq ≫ (groupSchemeCongr e).hom := by
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq, specialGroupSchemeCongr_def,
    groupSchemeCongr_def, specialInclusion_def, specialInclusion_def,
    CommHopfAlgCat.quotientSpecι_def, CommHopfAlgCat.quotientSpecι_def]
  simp only [Functor.mapIso_inv, Iso.op_inv, Iso.symm_inv, ← Functor.map_comp, ← op_comp,
    mkQuotient_comp_specialCongr_hom]

end Congr

end TauCeti.QuadraticOrthogonal.FreeModule
