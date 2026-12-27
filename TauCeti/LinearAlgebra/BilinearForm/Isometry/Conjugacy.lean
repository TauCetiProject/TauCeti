/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.GroupAction.ConjAct.NormalSubgroup
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.SpecialIsometry
import TauCeti.GroupTheory.GroupAction.ConjugacyClassHom
import TauCeti.LinearAlgebra.BilinearForm.Classification
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Intertwiner
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# Conjugacy classes of homomorphisms into isometry groups

Let `V` be a finite-dimensional vector space over an algebraically closed field of characteristic
different from two, with a nondegenerate form `B` that is symmetric or alternating, and let `L` be a
monoid. This file compares conjugacy classes of homomorphisms from `L` to the orthogonal or
symplectic group `B.isometryGroup`, to the special orthogonal group `B.specialIsometryWithin`, and
to the general linear group `V ≃ₗ[K] V`.

Two homomorphisms to `B.isometryGroup` that are conjugate in the general linear group are conjugate
by an isometry. The classes in the general linear group that come from `B.isometryGroup` are those
of the homomorphisms that preserve a nondegenerate form with the symmetry of `B`. For a homomorphism
to come from `B.specialIsometryWithin` its values must also have determinant one.

A class under the orthogonal group of homomorphisms to the special orthogonal group is a single
class under the special orthogonal group in odd dimension, and one or two classes in general. For a
plane, the special orthogonal group is commutative and a reflection inverts it. So the class of `φ`
under the orthogonal group consists of `φ` and `φ⁻¹`, which are not conjugate under the special
orthogonal group unless `φ ^ 2 = 1`.

## Main results

* `LinearMap.BilinForm.IsAlt.postcomp_subtype_isometryGroup_injective` and
  `LinearMap.BilinForm.IsSymm.postcomp_subtype_isometryGroup_injective`: homomorphisms to a
  symplectic or orthogonal group that are conjugate in the general linear group are conjugate.
* `LinearMap.BilinForm.mem_range_postcomp_subtype_isometryGroup_iff_exists_congr`,
  `LinearMap.BilinForm.IsAlt.mem_range_postcomp_subtype_isometryGroup_iff` and
  `LinearMap.BilinForm.IsSymm.mem_range_postcomp_subtype_isometryGroup_iff`: the classes in the
  general linear group that come from the isometry group are those that preserve a form of the same
  kind.
* `LinearMap.BilinForm.IsSymm.postcomp_specialIsometryWithin_injective_of_odd_finrank`: injectivity
  for the odd special orthogonal group.
* `LinearMap.BilinForm.IsSymm.ncard_preimage_postcomp_specialIsometryWithin_eq_one_or_two` and
  `LinearMap.BilinForm.IsSymm.ncard_preimage_postcomp_specialIsometryWithin_eq_one_iff`: the
  nonempty fibres for the special orthogonal group have one or two elements. If `V ≠ 0`, the fibre
  of the class of `φ` has one element precisely when an isometry of determinant `-1` centralizes
  the image of `φ`.
* `LinearMap.BilinForm.IsSymm.postcomp_subtype_eq_iff_of_finrank_eq_two` and
  `LinearMap.BilinForm.IsSymm.ncard_preimage_postcomp_subtype_eq_one_iff_of_finrank_eq_two`:
  the case of a plane.
-/

public section

open Module MonoidHom

namespace LinearMap.BilinForm

variable {K V L : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Monoid L] {B : LinearMap.BilinForm K V}

/-! ### The isometry group in the general linear group -/

/-- A homomorphism to the general linear group is conjugate to one with values in the isometry group
of `B` if and only if it preserves a form that is isometric to `B`. -/
theorem mem_range_postcomp_subtype_isometryGroup_iff_exists_congr {R M : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M}
    {φ : L →* (M ≃ₗ[R] M)} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp B.isometryGroup.subtype) ↔
      ∃ k : M ≃ₗ[R] M, ∀ g, φ g ∈ (LinearMap.BilinForm.congr k B).isometryGroup := by
  constructor
  · rintro ⟨c, hc⟩
    revert hc
    refine c.induction_on fun ψ hc ↦ ?_
    rw [ConjugacyClass.postcomp_conjugacyClass, eq_comm, conjugacyClass_eq_iff] at hc
    obtain ⟨k, rfl⟩ := hc
    refine ⟨k, fun g ↦ LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ ?_⟩
    simpa using LinearMap.mem_isometryGroup_iff.mp (ψ g).property (k.symm x) (k.symm y)
  · rintro ⟨k, hφ⟩
    have hmem (g : L) : k⁻¹ * φ g * k ∈ B.isometryGroup :=
      LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ by
        simpa using LinearMap.mem_isometryGroup_iff.mp (hφ g) (k x) (k y)
    refine ⟨(((MulAut.conj k⁻¹).toMonoidHom.comp φ).codRestrict _
      fun g ↦ by simpa using hmem g).conjugacyClass, ?_⟩
    rw [ConjugacyClass.postcomp_conjugacyClass, conjugacyClass_eq_iff]
    exact ⟨k⁻¹, by ext; simp⟩

section Sign

variable {ε : K}

omit [IsAlgClosed K] in
/-- Two nondegenerate forms on `V` that are symmetric or alternating with the same sign `ε` are
equivalent, if `2 ≠ 0` and every scalar is a square. -/
private theorem equivalent_of_apply_eq_mul {C : LinearMap.BilinForm K V} (h2 : (2 : K) ≠ 0)
    (hsq : ∀ a : K, IsSquare a) (hB : B.Nondegenerate) (hC : C.Nondegenerate)
    (hBε : ∀ x y, B y x = ε * B x y) (hCε : ∀ x y, C y x = ε * C x y) : B.Equivalent C := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ⟨.refl K V, fun x y ↦ by simp [Subsingleton.elim x 0]⟩
  obtain ⟨x, y, hy⟩ : ∃ x y, B x y ≠ 0 := by
    by_contra! h
    exact hB.ne_zero (LinearMap.ext₂ h)
  have hε : ε * ε = 1 := mul_right_cancel₀ hy (by rw [mul_assoc, ← hBε, ← hBε, one_mul])
  rcases mul_self_eq_one_iff.mp hε with rfl | rfl
  · have hzero {D : LinearMap.BilinForm K V} (hD : ∀ x y, D y x = 1 * D x y) (h : D.IsAlt) :
        D = 0 := by
      ext x y
      have := h.neg_eq x y
      rw [hD x y] at this
      simpa [h2] using (by linear_combination -this : (2 : K) * D x y = 0)
    exact IsSymm.equivalent_of_finrank_eq hsq (isSymm_def.mpr fun x y ↦ by simp [hBε x y]) hB
      (hzero hBε) (isSymm_def.mpr fun x y ↦ by simp [hCε x y]) hC (hzero hCε) rfl
  · have halt {D : LinearMap.BilinForm K V} (hD : ∀ x y, D y x = -1 * D x y) : D.IsAlt :=
      LinearMap.IsAlt.of_neg_eq_flip (fun a b h ↦ by simpa [nsmul_eq_mul, h2] using h)
        fun x y ↦ by rw [hD x y, neg_one_mul]
    exact (halt hBε).equivalent_of_finrank_eq (halt hCε) hB hC rfl

/-- **The standard embedding of an isometry group is injective on conjugacy classes of
homomorphisms.** Let `B` be nondegenerate with `B y x = ε * B x y`, so symmetric for `ε = 1` and
alternating for `ε = -1`. If two homomorphisms to the isometry group of `B` are conjugate in the
general linear group, then they are conjugate in the isometry group. -/
theorem postcomp_subtype_isometryGroup_injective (h2 : (2 : K) ≠ 0) (hB : B.Nondegenerate)
    (hBε : ∀ x y, B y x = ε * B x y) :
    Function.Injective (ConjugacyClass.postcomp B.isometryGroup.subtype :
      ConjugacyClass L B.isometryGroup → ConjugacyClass L (V ≃ₗ[K] V)) := by
  refine fun c d ↦ c.induction_on fun φ ↦ d.induction_on fun ψ h ↦ ?_
  rw [ConjugacyClass.postcomp_conjugacyClass, ConjugacyClass.postcomp_conjugacyClass,
    conjugacyClass_eq_iff] at h
  obtain ⟨k, hk⟩ := h
  have hφ (g : L) : Function.Semiconj k (ψ g : V ≃ₗ[K] V) (φ g : V ≃ₗ[K] V) := fun x ↦ by
    have := LinearEquiv.congr_fun (DFunLike.congr_fun hk g) (k x)
    simpa using this.symm
  have hadj (a : B.isometryGroup) :
      LinearMap.IsAdjointPair B B (a : V ≃ₗ[K] V) (a : V ≃ₗ[K] V).symm :=
    (LinearEquiv.isAdjointPair_symm_iff (f := (a : V ≃ₗ[K] V).toEquiv)).mpr
      (LinearMap.mem_isometryGroup_iff.mp a.property)
  obtain ⟨e, he⟩ := exists_isometryEquiv_of_intertwine h2 hB hB hBε hBε
    (X := fun g ↦ (ψ g : V ≃ₗ[K] V)) (X' := fun g ↦ (ψ g : V ≃ₗ[K] V).symm)
    (Y := fun g ↦ (φ g : V ≃ₗ[K] V)) (Y' := fun g ↦ (φ g : V ≃ₗ[K] V).symm)
    (fun g ↦ hadj (ψ g)) (fun g ↦ hadj (φ g)) k (fun g ↦ hφ g) fun g ↦
      (hφ g).inverses_right (ψ g : V ≃ₗ[K] V).apply_symm_apply (φ g : V ≃ₗ[K] V).symm_apply_apply
  have hcoe : ((isometryGroupEquivIsometryEquiv B).symm e : V ≃ₗ[K] V) = e.toLinearEquiv :=
    LinearEquiv.ext fun x ↦ by simp
  refine conjugacyClass_eq_iff.mpr ⟨(isometryGroupEquivIsometryEquiv B).symm e,
    MonoidHom.ext fun g ↦ Subtype.ext (LinearEquiv.ext fun x ↦ ?_)⟩
  simpa [hcoe] using (he g (e.toLinearEquiv.symm x)).symm

omit [IsAlgClosed K] in
/-- A homomorphism to the general linear group is conjugate to one with values in the isometry group
of `B`, where `B y x = ε * B x y`, if and only if it preserves some nondegenerate form `C` with
`C y x = ε * C x y`. This holds over every field of characteristic different from two in which every
element is a square. -/
theorem mem_range_postcomp_subtype_isometryGroup_iff (h2 : (2 : K) ≠ 0)
    (hsq : ∀ a : K, IsSquare a) (hB : B.Nondegenerate) (hBε : ∀ x y, B y x = ε * B x y)
    {φ : L →* (V ≃ₗ[K] V)} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp B.isometryGroup.subtype) ↔
      ∃ C : LinearMap.BilinForm K V, C.Nondegenerate ∧ (∀ x y, C y x = ε * C x y) ∧
        ∀ g, φ g ∈ C.isometryGroup := by
  rw [mem_range_postcomp_subtype_isometryGroup_iff_exists_congr]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, hB.congr k, fun x y ↦ by simpa using hBε (k.symm x) (k.symm y), hk⟩
  · rintro ⟨C, hC, hCε, hφ⟩
    obtain ⟨e⟩ := equivalent_of_apply_eq_mul h2 hsq hB hC hBε hCε
    exact ⟨e.toLinearEquiv, by
      rwa [show LinearMap.BilinForm.congr e.toLinearEquiv B = C by ext; simp]⟩

end Sign

/-- **The standard embedding of a symplectic group is injective on conjugacy classes of
homomorphisms.** -/
theorem IsAlt.postcomp_subtype_isometryGroup_injective (h2 : (2 : K) ≠ 0) (hB : B.IsAlt)
    (hnd : B.Nondegenerate) :
    Function.Injective (ConjugacyClass.postcomp B.isometryGroup.subtype :
      ConjugacyClass L B.isometryGroup → ConjugacyClass L (V ≃ₗ[K] V)) :=
  LinearMap.BilinForm.postcomp_subtype_isometryGroup_injective (ε := -1) h2 hnd
    fun x y ↦ by simp [← hB.neg_eq x y]

/-- **The standard embedding of an orthogonal group is injective on conjugacy classes of
homomorphisms.** -/
theorem IsSymm.postcomp_subtype_isometryGroup_injective (h2 : (2 : K) ≠ 0) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    Function.Injective (ConjugacyClass.postcomp B.isometryGroup.subtype :
      ConjugacyClass L B.isometryGroup → ConjugacyClass L (V ≃ₗ[K] V)) :=
  LinearMap.BilinForm.postcomp_subtype_isometryGroup_injective (ε := 1) h2 hnd
    fun x y ↦ by simp [hB.eq x y]

omit [IsAlgClosed K] in
/-- A homomorphism to the general linear group is conjugate to one with values in a given
symplectic group if and only if it preserves a nondegenerate alternating form. This holds over
every field. -/
theorem IsAlt.mem_range_postcomp_subtype_isometryGroup_iff (hB : B.IsAlt)
    (hnd : B.Nondegenerate) {φ : L →* (V ≃ₗ[K] V)} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp B.isometryGroup.subtype) ↔
      ∃ C : LinearMap.BilinForm K V, C.Nondegenerate ∧ C.IsAlt ∧ ∀ g, φ g ∈ C.isometryGroup := by
  rw [mem_range_postcomp_subtype_isometryGroup_iff_exists_congr]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, hnd.congr k, fun x ↦ by simpa using hB (k.symm x), hk⟩
  · rintro ⟨C, hC, hCa, hφ⟩
    obtain ⟨e⟩ := hB.equivalent_of_finrank_eq hCa hnd hC rfl
    exact ⟨e.toLinearEquiv, by
      rwa [show LinearMap.BilinForm.congr e.toLinearEquiv B = C by ext; simp]⟩

omit [IsAlgClosed K] in
/-- A homomorphism to the general linear group is conjugate to one with values in a given
orthogonal group if and only if it preserves a nondegenerate symmetric form. This holds over every
field of characteristic different from two in which every element is a square. -/
theorem IsSymm.mem_range_postcomp_subtype_isometryGroup_iff (h2 : (2 : K) ≠ 0)
    (hsq : ∀ a : K, IsSquare a) (hB : B.IsSymm) (hnd : B.Nondegenerate) {φ : L →* (V ≃ₗ[K] V)} :
    φ.conjugacyClass ∈ Set.range (ConjugacyClass.postcomp B.isometryGroup.subtype) ↔
      ∃ C : LinearMap.BilinForm K V, C.Nondegenerate ∧ C.IsSymm ∧ ∀ g, φ g ∈ C.isometryGroup := by
  rw [LinearMap.BilinForm.mem_range_postcomp_subtype_isometryGroup_iff (ε := 1) h2 hsq hnd
    fun x y ↦ by simp [hB.eq x y]]
  simp [isSymm_def, eq_comm]

/-! ### The special orthogonal group in the general linear group -/

section Special

omit [FiniteDimensional K V] in
/-- **The standard embedding of an odd special orthogonal group is injective on conjugacy classes of
homomorphisms.** -/
theorem IsSymm.postcomp_specialIsometryWithin_injective_of_odd_finrank (h2 : (2 : K) ≠ 0)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hodd : Odd (finrank K V)) :
    Function.Injective (ConjugacyClass.postcomp
      (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) :
        ConjugacyClass L B.specialIsometryWithin → ConjugacyClass L (V ≃ₗ[K] V)) := by
  have : FiniteDimensional K V := .of_finrank_pos hodd.pos
  intro c d h
  rw [ConjugacyClass.postcomp_comp, ConjugacyClass.postcomp_comp] at h
  exact ConjugacyClass.postcomp_subtype_injective
    (hnd.1.specialIsometryWithin_sup_center_of_odd_finrank hodd)
    (hB.postcomp_subtype_isometryGroup_injective h2 hnd h)

/-- Two homomorphisms to a special orthogonal group are conjugate in the general linear group if and
only if they are conjugate in the orthogonal group. This is stated as an equality of fibres. -/
theorem IsSymm.preimage_postcomp_specialIsometryWithin (h2 : (2 : K) ≠ 0) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (c : ConjugacyClass L B.specialIsometryWithin) :
    ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) ⁻¹'
        {ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) c} =
      ConjugacyClass.postcomp B.specialIsometryWithin.subtype ⁻¹'
        {ConjugacyClass.postcomp B.specialIsometryWithin.subtype c} := by
  ext d
  simp only [ConjugacyClass.postcomp_comp, Set.mem_preimage, Set.mem_singleton_iff]
  exact (hB.postcomp_subtype_isometryGroup_injective h2 hnd).eq_iff

/-- **A class under the orthogonal group consists of one or two classes under the special orthogonal
group.** By `LinearMap.BilinForm.IsSymm.preimage_postcomp_specialIsometryWithin` the same holds for
the classes with a given image in the general linear group, which is the form stated here. -/
theorem IsSymm.ncard_preimage_postcomp_specialIsometryWithin_eq_one_or_two
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (c : ConjugacyClass L B.specialIsometryWithin) :
    (ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) ⁻¹'
        {ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype)
          c}).ncard = 1 ∨
      (ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) ⁻¹'
        {ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype)
          c}).ncard = 2 := by
  rw [hB.preimage_postcomp_specialIsometryWithin h2 hnd]
  rcases subsingleton_or_nontrivial V with _ | _
  · -- On the zero space every group is trivial.
    exact .inl (Set.ncard_eq_one.mpr
      ⟨c, Set.eq_singleton_iff_unique_mem.mpr ⟨rfl, fun d _ ↦ Subsingleton.elim d c⟩⟩)
  exact ConjugacyClass.ncard_preimage_postcomp_subtype_eq_one_or_two
    (hB.index_specialIsometryWithin h2 hnd) c

/-- A homomorphism `φ` to a special orthogonal group is determined up to conjugacy by its class in
the general linear group if and only if an isometry of determinant `-1` commutes with the image of
`φ`. -/
theorem IsSymm.ncard_preimage_postcomp_specialIsometryWithin_eq_one_iff [Nontrivial V]
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {φ : L →* B.specialIsometryWithin} :
    (ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype) ⁻¹'
        {ConjugacyClass.postcomp (B.isometryGroup.subtype.comp B.specialIsometryWithin.subtype)
          φ.conjugacyClass}).ncard = 1 ↔
      ∃ r : B.isometryGroup, (∀ g, Commute r (φ g)) ∧ B.isometryDet r = -1 := by
  rw [hB.preimage_postcomp_specialIsometryWithin h2 hnd,
    ConjugacyClass.ncard_preimage_postcomp_subtype_eq_one_iff
      (hB.index_specialIsometryWithin h2 hnd), not_le_iff_exists_mem_notMem]
  simp only [Subgroup.mem_centralizer_iff, Set.forall_mem_range,
    notMem_specialIsometryWithin_iff h2 hnd.1, MonoidHom.comp_apply, Subgroup.subtype_apply,
    commute_iff_eq, eq_comm]

omit [IsAlgClosed K] [FiniteDimensional K V] in
/-- **The special orthogonal group of a plane.** Two homomorphisms `φ` and `ψ` to it become
conjugate in the orthogonal group if and only if `ψ = φ` or `ψ = φ⁻¹`. -/
theorem IsSymm.postcomp_subtype_eq_iff_of_finrank_eq_two (h2 : (2 : K) ≠ 0) (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hV : finrank K V = 2) {φ ψ : L →* B.specialIsometryWithin} :
    ConjugacyClass.postcomp B.specialIsometryWithin.subtype ψ.conjugacyClass =
        ConjugacyClass.postcomp B.specialIsometryWithin.subtype φ.conjugacyClass ↔
      ψ = φ ∨ ∀ g, ψ g = (φ g)⁻¹ := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨r, hr⟩ := hB.exists_isometryDet_eq_neg_one
  have := hB.isMulCommutative_specialIsometryWithin_of_finrank_eq_two h2 hnd hV
  have h := Set.ext_iff.mp (ConjugacyClass.preimage_postcomp_subtype_of_index_eq_two
    (hB.index_specialIsometryWithin h2 hnd) ((notMem_specialIsometryWithin_iff h2 hnd.1).mpr hr)
    φ.conjugacyClass) ψ.conjugacyClass
  simpa only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
    ConjugacyClass.postcomp_conjugacyClass, conjugacyClass_inj,
    MonoidHom.ext_iff (f := ψ) (g := MonoidHom.comp _ _), MonoidHom.comp_apply,
    MonoidHom.coe_ofClass, conjNormal_eq_inv_of_finrank_eq_two h2 hnd hV hr] using h

omit [IsAlgClosed K] [FiniteDimensional K V] in
/-- For the special orthogonal group of a plane, the class of `φ` under the orthogonal group is
a single class under the special orthogonal group, so that `φ` and `φ⁻¹` are conjugate, if and only
if `φ ^ 2 = 1`. -/
theorem IsSymm.ncard_preimage_postcomp_subtype_eq_one_iff_of_finrank_eq_two
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate) (hV : finrank K V = 2)
    {φ : L →* B.specialIsometryWithin} :
    (ConjugacyClass.postcomp B.specialIsometryWithin.subtype ⁻¹'
        {ConjugacyClass.postcomp B.specialIsometryWithin.subtype φ.conjugacyClass}).ncard = 1 ↔
      ∀ g, φ g ^ 2 = 1 := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨r, hr⟩ := hB.exists_isometryDet_eq_neg_one
  have := hB.isMulCommutative_specialIsometryWithin_of_finrank_eq_two h2 hnd hV
  have hN := hB.index_specialIsometryWithin h2 hnd
  rw [ConjugacyClass.ncard_preimage_postcomp_subtype_eq_one_iff hN,
    ← ConjugacyClass.postcomp_conjNormal_eq_self_iff_of_index_eq_two hN
      ((notMem_specialIsometryWithin_iff h2 hnd.1).mpr hr),
    ConjugacyClass.postcomp_conjugacyClass, conjugacyClass_inj, MonoidHom.ext_iff]
  refine forall_congr' fun g ↦ ?_
  rw [sq, ← inv_eq_iff_mul_eq_one, ← conjNormal_eq_inv_of_finrank_eq_two h2 hnd hV hr (φ g)]
  simp

end Special

end LinearMap.BilinForm
