/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.RingTheory.Ideal.PrincipalUnitGroup

/-!
# The projective Iwahori quotient and its characters

For an ideal `I` of a commutative ring `R`, take the images in `PGL_m(R)` of the upper
triangular and upper unitriangular congruence subgroups. For the maximal ideal of the
integers of a nonarchimedean local field these are the Iwahori and pro-residue-characteristic
Iwahori subgroups. Only the first membership condition is unchanged by scalar multiplication.

`TauCeti.ProjUpperTriangularCongruenceSubgroup.quotientEquiv` identifies their quotient with
`((R ⧸ I)ˣ)ᵐ` modulo constant tuples when `I` lies in the Jacobson radical. The diagonal map
of `TauCeti.UpperTriangularCongruenceSubgroup` descends as in the normalized determinant
construction for `TauCeti.ProjLineCongruenceSubgroup`. Here we must also lift a common
residue unit to remove it from all diagonal entries at once.

When units lift, a tuple of characters gives a character of the projective level exactly when
its product is trivial. This supplies the character for rank-one coefficients in
F. Calegari and D. Geraghty,
*Modularity lifting beyond the Taylor–Wiles method*, Invent. Math. 211 (2018), §9.1.
-/

public section

namespace TauCeti

open Matrix

variable {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R] {I : Ideal R}

/-- The projective upper-triangular congruence subgroup modulo `I`. -/
def projUpperTriangularCongruenceSubgroup (m : Type*) [Fintype m] [LinearOrder m] (I : Ideal R) :
    Subgroup (ProjGenLinGroup m R) :=
  (upperTriangularCongruenceSubgroup m I).map ProjGenLinGroup.mk

/-- The projective upper-unitriangular congruence subgroup modulo `I`. -/
def projUpperUnitriangularCongruenceSubgroup (m : Type*) [Fintype m] [LinearOrder m]
    (I : Ideal R) : Subgroup (ProjGenLinGroup m R) :=
  (upperUnitriangularCongruenceSubgroup m I).map ProjGenLinGroup.mk

/-- The projective triangular level is the image of the triangular level. -/
theorem projUpperTriangularCongruenceSubgroup_def :
    projUpperTriangularCongruenceSubgroup m I =
      (upperTriangularCongruenceSubgroup m I).map ProjGenLinGroup.mk := (rfl)

/-- The projective unitriangular level is the image of the unitriangular level. -/
theorem projUpperUnitriangularCongruenceSubgroup_def :
    projUpperUnitriangularCongruenceSubgroup m I =
      (upperUnitriangularCongruenceSubgroup m I).map ProjGenLinGroup.mk := (rfl)

/-- Upper triangularity modulo `I` can be tested on any representative. -/
@[simp]
theorem mk_mem_projUpperTriangularCongruenceSubgroup_iff {g : GL m R} :
    ProjGenLinGroup.mk g ∈ projUpperTriangularCongruenceSubgroup m I ↔
      g ∈ upperTriangularCongruenceSubgroup m I := by
  rw [← Subgroup.mem_comap, projUpperTriangularCongruenceSubgroup_def,
    Subgroup.comap_map_eq_self]
  rw [ProjGenLinGroup.ker_mk, GeneralLinearGroup.center_eq_range_scalar]
  intro g hg
  obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hg
  exact scalar_mem_upperTriangularCongruenceSubgroup u

/-- A projective triangular class belongs to the unitriangular level iff the diagonal of
its representative reduces to a constant tuple coming from a single unit of `R`. -/
theorem mk_mem_projUpperUnitriangularCongruenceSubgroup_iff {g : GL m R}
    (hg : g ∈ upperTriangularCongruenceSubgroup m I) :
    ProjGenLinGroup.mk g ∈ projUpperUnitriangularCongruenceSubgroup m I ↔
      ∃ u : Rˣ, ∀ i, (g : Matrix m m R) i i - (u : R) ∈ I := by
  rw [projUpperUnitriangularCongruenceSubgroup_def, Subgroup.mem_map]
  simp_rw [← inv_diagGL_mul_mem_upperUnitriangularCongruenceSubgroup_iff hg
    (d := fun _ ↦ _), diagGL_const]
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp he
    refine ⟨u, ?_⟩
    rwa [← ((scalar_mem_center u).comm a).eq, inv_mul_cancel_left]
  · rintro ⟨u, hu⟩
    exact ⟨_, hu, by simp⟩

/-- The projective unitriangular level is contained in the triangular level. -/
theorem projUpperUnitriangularCongruenceSubgroup_le_projUpperTriangularCongruenceSubgroup :
    projUpperUnitriangularCongruenceSubgroup m I ≤ projUpperTriangularCongruenceSubgroup m I :=
  Subgroup.map_mono upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup

/-- The projective unitriangular level is normal in the triangular level. -/
instance normal_projUpperUnitriangularCongruenceSubgroup_subgroupOf :
    ((projUpperUnitriangularCongruenceSubgroup m I).subgroupOf
      (projUpperTriangularCongruenceSubgroup m I)).Normal := by
  apply Subgroup.normal_subgroupOf_of_le_normalizer
  exact (Subgroup.map_mono (Subgroup.le_normalizer_of_normal_subgroupOf
    upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup)).trans
      (Subgroup.le_normalizer_map _)

namespace ProjUpperTriangularCongruenceSubgroup

/-- The diagonal modulo `I`, taken up to a common unit to remove the scalar ambiguity. -/
noncomputable def diag (I : Ideal R) :
    projUpperTriangularCongruenceSubgroup m I →*
      (m → (R ⧸ I)ˣ) ⧸ (Pi.constMonoidHom m (R ⧸ I)ˣ).range :=
  (ProjGenLinGroup.mk.subgroupMap (upperTriangularCongruenceSubgroup m I)).liftOfSurjective
    (MonoidHom.subgroupMap_surjective _ _)
    ⟨(QuotientGroup.mk' _).comp (UpperTriangularCongruenceSubgroup.diag I), by
      rw [Subgroup.ker_subgroupMap, ProjGenLinGroup.ker_mk,
        GeneralLinearGroup.center_eq_range_scalar]
      rintro ⟨g, hg⟩ h
      obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp (Subgroup.mem_subgroupOf.mp h)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, MonoidHom.mem_range]
      exact ⟨Units.map (Ideal.Quotient.mk I).toMonoidHom u,
        (UpperTriangularCongruenceSubgroup.diag_scalar u).symm⟩⟩

/-- On representatives, the projective diagonal is the class of the ordinary diagonal. -/
@[simp]
theorem diag_mk {g : GL m R}
    (hg : ProjGenLinGroup.mk g ∈ projUpperTriangularCongruenceSubgroup m I) :
    diag I ⟨ProjGenLinGroup.mk g, hg⟩ = QuotientGroup.mk
      (UpperTriangularCongruenceSubgroup.diag I
        ⟨g, mk_mem_projUpperTriangularCongruenceSubgroup_iff.mp hg⟩) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _
    (⟨g, mk_mem_projUpperTriangularCongruenceSubgroup_iff.mp hg⟩ :
      upperTriangularCongruenceSubgroup m I)

/-- For `I` in the Jacobson radical every residue diagonal class occurs. -/
theorem diag_surjective (hI : I ≤ Ring.jacobson R) :
    Function.Surjective (diag (m := m) I) := by
  intro x
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := UpperTriangularCongruenceSubgroup.diag_surjective hI d
  exact ⟨_, diag_mk (mk_mem_projUpperTriangularCongruenceSubgroup_iff.mpr g.property)⟩

/-- The projective diagonal is trivial on the unitriangular level, even when units
need not lift modulo `I`. -/
theorem diag_eq_one_of_mem {x : projUpperTriangularCongruenceSubgroup m I}
    (hx : (x : ProjGenLinGroup m R) ∈ projUpperUnitriangularCongruenceSubgroup m I) :
    diag I x = 1 := by
  obtain ⟨x, hx'⟩ := x
  rw [projUpperUnitriangularCongruenceSubgroup_def, Subgroup.mem_map] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  have hg' := upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup hg
  have hd : UpperTriangularCongruenceSubgroup.diag I ⟨g, hg'⟩ = 1 := by
    rw [← MonoidHom.mem_ker, UpperTriangularCongruenceSubgroup.ker_diag, Subgroup.mem_subgroupOf]
    exact hg
  rw [diag_mk, hd, QuotientGroup.mk_one]

/-- When units lift, the kernel consists precisely of the classes admitting an
upper-unitriangular representative modulo `I`. -/
theorem ker_diag (hI : Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom)) :
    (diag (m := m) I).ker = (projUpperUnitriangularCongruenceSubgroup m I).subgroupOf
      (projUpperTriangularCongruenceSubgroup m I) := by
  ext ⟨x, hx⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  refine ⟨?_, diag_eq_one_of_mem⟩
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective x
  have hg := mk_mem_projUpperTriangularCongruenceSubgroup_iff.mp hx
  rw [diag_mk, QuotientGroup.eq_one_iff, MonoidHom.mem_range,
    mk_mem_projUpperUnitriangularCongruenceSubgroup_iff hg]
  rintro ⟨v, hv⟩
  obtain ⟨u, rfl⟩ := hI v
  refine ⟨u, fun i ↦ ?_⟩
  rw [← Ideal.Quotient.eq]
  simpa using congrArg Units.val (congrFun hv i).symm

/-- The projective Iwahori quotient is the residue torus modulo scalars. -/
noncomputable def quotientEquiv (hI : I ≤ Ring.jacobson R) :
    projUpperTriangularCongruenceSubgroup m I ⧸
        (projUpperUnitriangularCongruenceSubgroup m I).subgroupOf
          (projUpperTriangularCongruenceSubgroup m I) ≃*
      (m → (R ⧸ I)ˣ) ⧸ (Pi.constMonoidHom m (R ⧸ I)ˣ).range :=
  (QuotientGroup.quotientMulEquivOfEq
    (ker_diag (Ideal.unitsMap_quotientMk_surjective hI)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (diag_surjective hI))

/-- The quotient isomorphism sends a class to its projective diagonal. -/
@[simp]
theorem quotientEquiv_mk (hI : I ≤ Ring.jacobson R)
    (x : projUpperTriangularCongruenceSubgroup m I) :
    quotientEquiv hI (x : projUpperTriangularCongruenceSubgroup m I ⧸
      (projUpperUnitriangularCongruenceSubgroup m I).subgroupOf
        (projUpperTriangularCongruenceSubgroup m I)) = diag I x := by
  rw [quotientEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]

/-- Homomorphisms from the projective triangular level are determined by their values on
classes of triangular representatives. -/
@[ext]
theorem hom_ext {M : Type*} [MulOne M] {φ ψ : projUpperTriangularCongruenceSubgroup m I →* M}
    (h : ∀ g : upperTriangularCongruenceSubgroup m I,
      φ ⟨ProjGenLinGroup.mk (g : GL m R),
        mk_mem_projUpperTriangularCongruenceSubgroup_iff.mpr g.property⟩ =
      ψ ⟨ProjGenLinGroup.mk (g : GL m R),
        mk_mem_projUpperTriangularCongruenceSubgroup_iff.mpr g.property⟩) : φ = ψ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk.subgroupMap_surjective
    (upperTriangularCongruenceSubgroup m I) x
  exact h g

variable {A : Type*} [CommMonoid A]

/-- The projective Iwahori character of a tuple of residue characters with trivial product.
The target may in particular be the group of principal units of the coefficient ring. -/
noncomputable def diagChar (χ : m → (R ⧸ I)ˣ →* A) (hχ : ∏ i, χ i = 1) :
    projUpperTriangularCongruenceSubgroup m I →* A :=
  (QuotientGroup.lift (Pi.constMonoidHom m (R ⧸ I)ˣ).range
    ((Pi.monoidHomMulEquiv (fun _ : m ↦ (R ⧸ I)ˣ) A).symm χ) (by
      intro d hd
      obtain ⟨u, rfl⟩ := MonoidHom.mem_range.mp hd
      rw [MonoidHom.mem_ker, Pi.monoidHomMulEquiv_symm_apply]
      simpa using DFunLike.congr_fun hχ u)).comp (diag I)

/-- Evaluation on a representative multiplies the character values of its diagonal entries. -/
@[simp]
theorem diagChar_mk (χ : m → (R ⧸ I)ˣ →* A) (hχ : ∏ i, χ i = 1)
    {g : GL m R} (hg : ProjGenLinGroup.mk g ∈ projUpperTriangularCongruenceSubgroup m I) :
    diagChar χ hχ ⟨ProjGenLinGroup.mk g, hg⟩ = ∏ i, χ i
      (UpperTriangularCongruenceSubgroup.diag I
        ⟨g, mk_mem_projUpperTriangularCongruenceSubgroup_iff.mp hg⟩ i) := by
  rw [diagChar, MonoidHom.comp_apply, diag_mk, QuotientGroup.lift_mk',
    Pi.monoidHomMulEquiv_symm_apply]

/-- When units lift, a tuple of characters descends to the projective level exactly when
its product is trivial. -/
theorem exists_diagChar_iff (hI : Function.Surjective (Units.map (Ideal.Quotient.mk I).toMonoidHom))
    (χ : m → (R ⧸ I)ˣ →* A) :
    (∃ ψ : projUpperTriangularCongruenceSubgroup m I →* A,
      ∀ g : upperTriangularCongruenceSubgroup m I,
        ψ ⟨ProjGenLinGroup.mk (g : GL m R),
          mk_mem_projUpperTriangularCongruenceSubgroup_iff.mpr g.property⟩ =
            ∏ i, χ i (UpperTriangularCongruenceSubgroup.diag I g i)) ↔ ∏ i, χ i = 1 := by
  constructor
  · rintro ⟨ψ, hψ⟩
    ext v
    obtain ⟨u, rfl⟩ := hI v
    let g : upperTriangularCongruenceSubgroup m I :=
      ⟨GeneralLinearGroup.scalar m u, scalar_mem_upperTriangularCongruenceSubgroup u⟩
    have he : (⟨ProjGenLinGroup.mk (g : GL m R),
        mk_mem_projUpperTriangularCongruenceSubgroup_iff.mpr g.property⟩ :
          projUpperTriangularCongruenceSubgroup m I) = 1 :=
      Subtype.ext (ProjGenLinGroup.mk_scalar u)
    have h := hψ g
    rw [he, map_one] at h
    simpa [g] using h.symm
  · intro hχ
    exact ⟨diagChar χ hχ, fun g ↦ diagChar_mk χ hχ _⟩

/-- The descended character is trivial on the projective unitriangular level, even without
any hypothesis on lifting units. -/
theorem diagChar_eq_one_of_mem (χ : m → (R ⧸ I)ˣ →* A) (hχ : ∏ i, χ i = 1)
    {x : projUpperTriangularCongruenceSubgroup m I}
    (hx : (x : ProjGenLinGroup m R) ∈ projUpperUnitriangularCongruenceSubgroup m I) :
    diagChar χ hχ x = 1 := by
  rw [diagChar, MonoidHom.comp_apply, diag_eq_one_of_mem hx, map_one]

/-- Trivial residue characters give the trivial projective character. -/
@[simp]
theorem diagChar_one : diagChar (1 : m → (R ⧸ I)ˣ →* A) (by simp) = 1 := by
  apply hom_ext
  intro g
  simp

/-- Inverting the residue characters gives the inverse character for dual coefficients. -/
@[simp]
theorem diagChar_inv {B : Type*} [CommGroup B] (χ : m → (R ⧸ I)ˣ →* B)
    (hχ : ∏ i, χ⁻¹ i = 1) :
    diagChar χ⁻¹ hχ = (diagChar χ (by simpa [Finset.prod_inv_distrib] using hχ))⁻¹ := by
  apply hom_ext
  intro g
  simp [Finset.prod_inv_distrib]

/-- Coefficient change acts on each character separately. In particular, reduction killing
all the character values gives the trivial character. -/
theorem comp_diagChar {B : Type*} [CommMonoid B] (χ : m → (R ⧸ I)ˣ →* A)
    (hχ : ∏ i, χ i = 1) (f : A →* B) :
    f.comp (diagChar χ hχ) = diagChar (fun i ↦ f.comp (χ i)) (by
      ext u
      simpa [map_prod] using congrArg f (DFunLike.congr_fun hχ u)) := by
  apply hom_ext
  intro g
  simp [map_prod]

end ProjUpperTriangularCongruenceSubgroup

end TauCeti
