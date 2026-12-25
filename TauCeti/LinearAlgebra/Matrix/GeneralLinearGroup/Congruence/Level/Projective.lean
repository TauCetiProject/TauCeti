/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Component
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.ProjectiveImage
public import Mathlib.Algebra.Group.Subgroup.Even
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.GroupTheory.Index.SupDisjoint
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# The determinant quotient of a component group

Let `Γ = Γ₀(𝔫, 𝔞)` over a domain `A` with fraction field `K`. To compare its projective
image with that of `Γ ∩ SL₂(K)`, we need the determinant in **`Aˣ`**, not just in `Kˣ`.
Every unit occurs, via `diag(u, 1)`. A scalar matrix in `Γ` has both its scalar and its
inverse in `A`, so the determinants lost on passing to the projective image are exactly
the squares in `Aˣ`.

* `TauCeti.Gamma0Component.quotientEquivUnitSquareClasses` identifies the quotient by
  scalar units and determinant-one elements with `Aˣ / (Aˣ)²`.
* `TauCeti.Gamma0Component.relIndex_map_mk_inf_range_toGL` computes the index of the
  two projective images. This gives the factor relating the two arithmetic quotients
  even for nonprincipal components.
* `TauCeti.Gamma0Component.inf_range_toGL_one` identifies the determinant-one subgroup of
  the principal component `Γ₀(𝔫, 1)` with the image of the integral `SL₂` level `Γ₀(𝔫)`.

Compare the determinant class on the full projective group in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant` and
J. E. Cremona, *Hyperbolic tessellations, modular symbols, and elliptic curves over complex
quadratic fields*, §2.2, p. 283, for the Bianchi group comparison.
-/

public section

open Matrix
open scoped nonZeroDivisors

namespace TauCeti.Gamma0Component

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsDomain A] [IsFractionRing A K]
  (𝔫 : Ideal A) (𝔞 : FractionalIdeal A⁰ K)

/-- The determinant of a component matrix as a unit of the ground ring. -/
noncomputable def unitDet : Gamma0Component 𝔫 𝔞 →* Aˣ :=
  (GeneralLinearGroup.det.comp (Gamma0Component 𝔫 𝔞).subtype).codLift
    (Units.map (algebraMap A K))
    (Units.map_injective (IsFractionRing.injective A K)) fun γ ↦ by
      obtain ⟨-, -, -, -, u, hu⟩ := mem_iff.mp γ.property
      exact ⟨u, Units.ext hu⟩

/-- Extending the unit determinant to `K` recovers the ordinary determinant. -/
@[simp]
theorem map_unitDet (γ : Gamma0Component 𝔫 𝔞) :
    Units.map (algebraMap A K) (unitDet 𝔫 𝔞 γ) = GeneralLinearGroup.det γ.val := by
  rw [unitDet, MonoidHom.comp_codLift_apply, MonoidHom.comp_apply, Subgroup.subtype_apply]

/-- The determinant-one subgroup is the intersection with `SL₂(K)`, inside the component. -/
theorem ker_unitDet :
    (unitDet 𝔫 𝔞).ker = SpecialLinearGroup.toGL.range.subgroupOf (Gamma0Component 𝔫 𝔞) := by
  rw [SpecialLinearGroup.range_toGL_eq_ker_det]
  ext γ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker,
    ← (Units.map_injective (f := (algebraMap A K : A →* K))
      (IsFractionRing.injective A K)).eq_iff, map_unitDet, map_one]

/-- The diagonal unit representatives `diag(u, 1)` belong to every component. -/
theorem diagGL_mem (u : Aˣ) :
    GeneralLinearGroup.diagonal ![Units.map (algebraMap A K) u, 1] ∈
      Gamma0Component 𝔫 𝔞 := by
  refine mem_iff.mpr ⟨?_, ?_, ?_, ?_, u, ?_⟩ <;> simp

/-- The determinant on the diagonal representatives recovers their parameter. -/
@[simp]
theorem unitDet_diagGL (u : Aˣ) : unitDet 𝔫 𝔞 ⟨_, diagGL_mem 𝔫 𝔞 u⟩ = u := by
  apply Units.map_injective (f := (algebraMap A K : A →* K)) (IsFractionRing.injective A K)
  simp

/-- Every ground-ring unit is the determinant of a component matrix. -/
theorem unitDet_surjective : Function.Surjective (unitDet 𝔫 𝔞) :=
  fun u ↦ ⟨_, unitDet_diagGL 𝔫 𝔞 u⟩

/-- A scalar matrix belongs to the component precisely for scalars in `Aˣ`. -/
@[simp high]
theorem scalar_mem_iff {x : Kˣ} :
    GeneralLinearGroup.scalar (Fin 2) x ∈ Gamma0Component 𝔫 𝔞 ↔
      x ∈ (Units.map (algebraMap A K : A →* K)).range := by
  constructor
  · intro hx
    have integral {y : Kˣ} (hy : GeneralLinearGroup.scalar (Fin 2) y ∈ Gamma0Component 𝔫 𝔞) :
        (y : K) ∈ Set.range (algebraMap A K) := by
      apply (FractionalIdeal.mem_one_iff A⁰).mp
      simpa using (mem_iff.mp hy).1
    exact exists_units_map_eq_of_mem_range (IsFractionRing.injective A K) (integral hx)
      (integral (by rw [map_inv]; exact (Gamma0Component 𝔫 𝔞).inv_mem hx))
  · rintro ⟨u, rfl⟩
    refine mem_iff.mpr ⟨?_, ?_, ?_, ?_, u ^ 2, ?_⟩ <;> simp [sq]

/-- Scalar units account for exactly the square determinants. -/
theorem map_unitDet_ker_mk :
    (ProjGenLinGroup.mk.comp (Gamma0Component 𝔫 𝔞).subtype).ker.map (unitDet 𝔫 𝔞) =
      Subgroup.square Aˣ := by
  have hdet (γ : Gamma0Component 𝔫 𝔞) (u : Aˣ)
      (h : GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap A K) u) = γ.val) :
      unitDet 𝔫 𝔞 γ = u ^ 2 := by
    apply Units.map_injective (f := (algebraMap A K : A →* K)) (IsFractionRing.injective A K)
    rw [map_unitDet, ← h, GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow]
  ext u
  rw [Subgroup.mem_map, Subgroup.mem_square, isSquare_iff_exists_sq]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mk_apply_eq_one_iff] at hγ
    obtain ⟨x, hx⟩ := hγ
    rw [Subgroup.subtype_apply] at hx
    obtain ⟨v, rfl⟩ := (scalar_mem_iff 𝔫 𝔞).mp (hx.symm ▸ γ.property)
    exact ⟨v, hdet γ v hx⟩
  · rintro ⟨v, rfl⟩
    refine ⟨⟨_, (scalar_mem_iff 𝔫 𝔞).mpr ⟨v, rfl⟩⟩, ?_, hdet _ v rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.subtype_apply]
    exact ProjGenLinGroup.mk_scalar _

/-- The matrices with square unit determinant are exactly the products of scalar units and
matrices of determinant one. -/
theorem comap_square_unitDet :
    (Subgroup.square Aˣ).comap (unitDet 𝔫 𝔞) =
      (ProjGenLinGroup.mk.comp (Gamma0Component 𝔫 𝔞).subtype).ker ⊔ (unitDet 𝔫 𝔞).ker := by
  rw [← map_unitDet_ker_mk 𝔫 𝔞, Subgroup.comap_map_eq]

/-- Determinant identifies the component modulo scalars and its special linear subgroup
with the unit square classes. -/
noncomputable def quotientEquivUnitSquareClasses :
    Gamma0Component 𝔫 𝔞 ⧸ ((ProjGenLinGroup.mk.comp (Gamma0Component 𝔫 𝔞).subtype).ker ⊔
      (unitDet 𝔫 𝔞).ker) ≃* Aˣ ⧸ Subgroup.square Aˣ :=
  MulEquiv.ofBijective (QuotientGroup.map _ _ (unitDet 𝔫 𝔞) (comap_square_unitDet 𝔫 𝔞).ge)
    ⟨(QuotientGroup.map_injective_iff _ _ _ _).mpr (comap_square_unitDet 𝔫 𝔞).le,
      QuotientGroup.map_surjective_of_surjective _ _ _
        ((QuotientGroup.mk'_surjective _).comp (unitDet_surjective 𝔫 𝔞)) _⟩

/-- The class of a matrix maps to the class of its unit determinant. -/
@[simp]
theorem quotientEquivUnitSquareClasses_mk (γ : Gamma0Component 𝔫 𝔞) :
    quotientEquivUnitSquareClasses 𝔫 𝔞 (QuotientGroup.mk γ) = QuotientGroup.mk (unitDet 𝔫 𝔞 γ) :=
  QuotientGroup.map_mk _ _ (unitDet 𝔫 𝔞) (comap_square_unitDet 𝔫 𝔞).ge γ

/-- A unit square class pulls back to the class of `diag(u, 1)`. -/
@[simp]
theorem quotientEquivUnitSquareClasses_symm_mk (u : Aˣ) :
    (quotientEquivUnitSquareClasses 𝔫 𝔞).symm (QuotientGroup.mk u) =
      QuotientGroup.mk (⟨_, diagGL_mem 𝔫 𝔞 u⟩ : Gamma0Component 𝔫 𝔞) := by
  rw [MulEquiv.symm_apply_eq, quotientEquivUnitSquareClasses_mk, unitDet_diagGL]

/-- A generator of the unit group gives a diagonal generator of the projective quotient. -/
theorem zpowers_mk_diagGL_eq_top {u : Aˣ} (hu : Subgroup.zpowers u = ⊤) :
    Subgroup.zpowers (QuotientGroup.mk (⟨_, diagGL_mem 𝔫 𝔞 u⟩ : Gamma0Component 𝔫 𝔞) :
      Gamma0Component 𝔫 𝔞 ⧸ ((ProjGenLinGroup.mk.comp (Gamma0Component 𝔫 𝔞).subtype).ker ⊔
        (unitDet 𝔫 𝔞).ker)) = ⊤ := by
  let e := (quotientEquivUnitSquareClasses 𝔫 𝔞).symm
  have h := Subgroup.map_top_of_surjective
    (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.square Aˣ)))
    (e.surjective.comp (QuotientGroup.mk'_surjective _))
  rw [← hu, MonoidHom.map_zpowers] at h
  simpa only [e, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply,
    quotientEquivUnitSquareClasses_symm_mk] using h

/-- The index of the projective determinant-one image in the projective component group
is the number of square classes of `Aˣ`. -/
theorem relIndex_map_mk_inf_range_toGL :
    ((Gamma0Component 𝔫 𝔞 ⊓ SpecialLinearGroup.toGL.range).map ProjGenLinGroup.mk).relIndex
      ((Gamma0Component 𝔫 𝔞).map ProjGenLinGroup.mk) = (Subgroup.square Aˣ).index := by
  have himage := MonoidHom.range_comp ProjGenLinGroup.mk (Gamma0Component 𝔫 𝔞).subtype
  rw [Subgroup.range_subtype] at himage
  -- First restrict the projection to the component, then pull the index back along it.
  rw [inf_comm, ← Subgroup.subgroupOf_map_subtype, ← ker_unitDet, Subgroup.map_map, ← himage]
  rw [← Subgroup.index_sup_ker, sup_comm, ← comap_square_unitDet,
    Subgroup.index_comap_of_surjective _ (unitDet_surjective 𝔫 𝔞)]

/-- In the principal component, the determinant-one subgroup is the image of the integral
special linear congruence level `Γ₀(𝔫)`. -/
theorem inf_range_toGL_one :
    Gamma0Component 𝔫 (1 : FractionalIdeal A⁰ K) ⊓ SpecialLinearGroup.toGL.range =
      ((GL2K0 𝔫).comap SpecialLinearGroup.toGL).map
        ((GeneralLinearGroup.map (algebraMap A K)).comp SpecialLinearGroup.toGL) := by
  let f := GeneralLinearGroup.map (n := Fin 2) (algebraMap A K)
  have hdet : GeneralLinearGroup.det.ker.comap f = GeneralLinearGroup.det.ker := by
    ext g
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mem_ker, GeneralLinearGroup.map_det]
    exact (Units.map_injective (f := (algebraMap A K).toMonoidHom)
      (IsFractionRing.injective A K)).eq_iff' (map_one _)
  rw [← map_GL2K0, SpecialLinearGroup.range_toGL_eq_ker_det, ← Subgroup.map_inf_comap, hdet,
    ← SpecialLinearGroup.range_toGL_eq_ker_det, inf_comm, ← Subgroup.map_comap_eq,
    Subgroup.map_map]

end TauCeti.Gamma0Component
