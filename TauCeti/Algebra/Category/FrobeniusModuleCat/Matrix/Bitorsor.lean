/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
import TauCeti.Data.Matrix.Basic
import TauCeti.GroupTheory.FixedSubgroup.TwistedTransporter
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Horizontal isomorphisms of matrix difference systems

When a horizontal isomorphism exists, the set of all such isomorphisms is a bitorsor
under the automorphism groups of the two systems. The equivalences `horizontalIsosEquivIso`
and `horizontalAutEquivAut` identify horizontal isomorphisms and automorphisms with their
categorical counterparts in `MatrixDifferenceSystem σ`.
-/

public noncomputable section

open CategoryTheory Matrix Matrix.GeneralLinearGroup

universe u

namespace TauCeti.MatrixDifferenceSystem

/-! ### Automorphism bitorsor on horizontal isomorphisms -/

section Bitorsor

variable {R : Type u} [Semiring R]

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev mapMatrixUnits (σ : R →+* R) : GL ι R →* GL ι R :=
  Units.map (RingHom.mapMatrix σ).toMonoidHom

/-- The set of horizontal isomorphisms from `A` to `B`: matrices `G ∈ GL ι R` satisfying
`G.map σ * A = B * G`. -/
def horizontalIsos (σ : R →+* R) (A B : GL ι R) : Set (GL ι R) :=
  twistedTransporter (G := GL ι R) (ι := Unit) (fun _ ↦ mapMatrixUnits (ι := ι) σ)
    (fun _ ↦ B⁻¹) (fun _ ↦ A⁻¹)

/-- Membership in `horizontalIsos σ A B` is the horizontal equation `σ(G) A = B G`. -/
@[simp]
theorem mem_horizontalIsos {σ : R →+* R} {A B G : GL ι R} :
    G ∈ horizontalIsos σ A B ↔ G.val.map σ * A.val = B.val * G.val := by
  rw [horizontalIsos, mem_twistedTransporter]
  suffices B⁻¹ * mapMatrixUnits (ι := ι) σ G = G * A⁻¹ ↔
      G.val.map σ * A.val = B.val * G.val by
    exact ⟨fun h ↦ this.mp (h ()), fun h _ ↦ this.mpr h⟩
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, Units.ext_iff]
  simp only [Units.val_mul, Units.coe_map, RingHom.coe_toMonoidHom, RingHom.mapMatrix_apply]

/-- Horizontal isomorphisms compose by matrix multiplication. -/
theorem mul_mem_horizontalIsos {σ : R →+* R} {A B C G H : GL ι R}
    (hG : G ∈ horizontalIsos σ A B) (hH : H ∈ horizontalIsos σ B C) :
    H * G ∈ horizontalIsos σ A C :=
  mul_mem_twistedTransporter hH hG

/-- The subgroup of invertible horizontal automorphisms of a matrix difference system `A`:
matrices `U ∈ GL ι R` satisfying `U.map σ * A = A * U`. -/
def horizontalAut (σ : R →+* R) (A : GL ι R) : Subgroup (GL ι R) :=
  twistedCentralizer (G := GL ι R) (ι := Unit) (fun _ ↦ mapMatrixUnits (ι := ι) σ)
    (fun _ ↦ A⁻¹)

/-- Horizontal automorphisms are the horizontal isomorphisms from a system to itself. -/
@[simp]
theorem coe_horizontalAut (σ : R →+* R) (A : GL ι R) :
    (horizontalAut σ A : Set (GL ι R)) = horizontalIsos σ A A :=
  coe_twistedCentralizer

/-- Membership in `horizontalAut σ A` is the horizontal commutation equation `σ(U) A = A U`. -/
@[simp]
theorem mem_horizontalAut {σ : R →+* R} {A U : GL ι R} :
    U ∈ horizontalAut σ A ↔ U.val.map σ * A.val = A.val * U.val := by
  rw [← SetLike.mem_coe, coe_horizontalAut, mem_horizontalIsos]

/-- The inverse of a horizontal isomorphism from `A` to `B` goes from `B` to `A`. -/
theorem inv_mem_horizontalIsos {σ : R →+* R} {A B G : GL ι R}
    (hG : G ∈ horizontalIsos σ A B) : G⁻¹ ∈ horizontalIsos σ B A :=
  inv_mem_twistedTransporter hG

/-- The ratio `G₁⁻¹ * G₂` of two horizontal isomorphisms from `A` to `B` is a horizontal
automorphism of `A`. -/
theorem inv_mul_mem_horizontalAut {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    G₁⁻¹ * G₂ ∈ horizontalAut σ A := by
  apply (mul_left_mem_twistedTransporter_iff h₁ _).mp
  rwa [mul_inv_cancel_left]

/-- The ratio `G₂ * G₁⁻¹` of two horizontal isomorphisms from `A` to `B` is a horizontal
automorphism of `B`. -/
theorem mul_inv_mem_horizontalAut {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    G₂ * G₁⁻¹ ∈ horizontalAut σ B := by
  apply (mul_right_mem_twistedTransporter_iff h₁ _).mp
  rwa [inv_mul_cancel_right]

/-- Given a basepoint `G₀ : A → B`, right multiplication identifies `horizontalAut σ A` with
`horizontalIsos σ A B`. -/
def rightTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B) :
    horizontalAut σ A ≃ horizontalIsos σ A B :=
  ((Equiv.mulLeft G₀).image (horizontalAut σ A : Set (GL ι R))).trans
    (Set.equivOfEq (twistedTransporter_eq_image_mul_left hG₀).symm)

/-- The forward map of `rightTorsorEquiv` multiplies on the left by the basepoint `G₀`. -/
@[simp]
theorem coe_rightTorsorEquiv_apply {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B)
    (U : horizontalAut σ A) : ((rightTorsorEquiv hG₀ U : horizontalIsos σ A B) : GL ι R) =
      G₀ * U.val := by
  rw [rightTorsorEquiv, Equiv.trans_apply]
  calc
    _ = _ := congrArg Subtype.val (Set.equivOfEq_apply _ _)
    _ = Equiv.mulLeft G₀ U.val := Equiv.image_apply_coe _ _ U
    _ = _ := congrFun (Equiv.coe_mulLeft G₀) U.val

/-- The inverse map of `rightTorsorEquiv` multiplies on the left by `G₀⁻¹`. -/
@[simp]
theorem coe_rightTorsorEquiv_symm_apply {σ : R →+* R} {A B G₀ : GL ι R}
    (hG₀ : G₀ ∈ horizontalIsos σ A B) (G : horizontalIsos σ A B) :
    ((rightTorsorEquiv hG₀).symm G : GL ι R) = G₀⁻¹ * G.val := by
  rw [rightTorsorEquiv, Equiv.symm_trans_apply, Equiv.image_symm_apply_coe]
  refine (congrArg (Equiv.mulLeft G₀).symm
    (congrArg Subtype.val (Set.equivOfEq_symm_apply _ G))).trans ?_
  exact congrFun (Equiv.mulLeft_symm_apply G₀) G.val

/-- Given a basepoint `G₀ : A → B`, left multiplication identifies `horizontalAut σ B` with
`horizontalIsos σ A B`. -/
def leftTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B) :
    horizontalAut σ B ≃ horizontalIsos σ A B :=
  ((Equiv.mulRight G₀).image (horizontalAut σ B : Set (GL ι R))).trans
    (Set.equivOfEq (twistedTransporter_eq_image_mul_right hG₀).symm)

/-- The forward map of `leftTorsorEquiv` multiplies on the right by the basepoint `G₀`. -/
@[simp]
theorem coe_leftTorsorEquiv_apply {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B)
    (V : horizontalAut σ B) : ((leftTorsorEquiv hG₀ V : horizontalIsos σ A B) : GL ι R) =
      V.val * G₀ := by
  rw [leftTorsorEquiv, Equiv.trans_apply]
  calc
    _ = _ := congrArg Subtype.val (Set.equivOfEq_apply _ _)
    _ = Equiv.mulRight G₀ V.val := Equiv.image_apply_coe _ _ V
    _ = _ := congrFun (Equiv.coe_mulRight G₀) V.val

/-- The inverse map of `leftTorsorEquiv` multiplies on the right by `G₀⁻¹`. -/
@[simp]
theorem coe_leftTorsorEquiv_symm_apply {σ : R →+* R} {A B G₀ : GL ι R}
    (hG₀ : G₀ ∈ horizontalIsos σ A B) (G : horizontalIsos σ A B) :
    ((leftTorsorEquiv hG₀).symm G : GL ι R) = G.val * G₀⁻¹ := by
  rw [leftTorsorEquiv, Equiv.symm_trans_apply, Equiv.image_symm_apply_coe]
  refine (congrArg (Equiv.mulRight G₀).symm
    (congrArg Subtype.val (Set.equivOfEq_symm_apply _ G))).trans ?_
  exact congrFun (Equiv.mulRight_symm_apply G₀) G.val

/-- **Right torsor property.** Any two horizontal isomorphisms `G₁, G₂ : A → B` differ on the
right by a unique horizontal automorphism of `A`. -/
theorem existsUnique_right_mul_eq_of_mem_horizontalIsos {σ : R →+* R}
    {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    ∃! U : horizontalAut σ A, G₁ * (U : GL ι R) = G₂ := by
  have h := (rightTorsorEquiv h₁).bijective.existsUnique ⟨G₂, h₂⟩
  simpa only [Subtype.ext_iff, coe_rightTorsorEquiv_apply] using h

/-- **Left torsor property.** Any two horizontal isomorphisms `G₁, G₂ : A → B` differ on the
left by a unique horizontal automorphism of `B`. -/
theorem existsUnique_left_mul_eq_of_mem_horizontalIsos {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    ∃! V : horizontalAut σ B, (V : GL ι R) * G₁ = G₂ := by
  have h := (leftTorsorEquiv h₁).bijective.existsUnique ⟨G₂, h₂⟩
  simpa only [Subtype.ext_iff, coe_leftTorsorEquiv_apply] using h

/-- Conjugation by a horizontal isomorphism `G₀ : A → B` identifies `horizontalAut σ A` with
`horizontalAut σ B`. -/
theorem conj_mem_horizontalAut_iff {σ : R →+* R} {A B G₀ U : GL ι R}
    (hG₀ : G₀ ∈ horizontalIsos σ A B) :
    G₀ * U * G₀⁻¹ ∈ horizontalAut σ B ↔ U ∈ horizontalAut σ A := by
  rw [horizontalAut, ← mul_right_mem_twistedTransporter_iff hG₀, inv_mul_cancel_right]
  exact mul_left_mem_twistedTransporter_iff hG₀ U

end Matrix

/-- Horizontal isomorphisms between `⟨n, A⟩` and `⟨n, B⟩` correspond bijectively to categorical
isomorphisms in `MatrixDifferenceSystem σ`. -/
def horizontalIsosEquivIso {σ : R →+* R} {n : ℕ}
    (A B : GL (Fin n) R) :
    horizontalIsos σ A B ≃ ((⟨n, A⟩ : MatrixDifferenceSystem σ) ≅ ⟨n, B⟩) where
  toFun G :=
    { hom := homMk G.val.val (mem_horizontalIsos.mp G.property)
      inv := homMk G.val⁻¹.val (Matrix.map_inv_mul_eq_mul_inv σ (mem_horizontalIsos.mp G.property))
      hom_inv_id := hom_ext (by
        rw [comp_val, id_val, homMk_val, homMk_val]; exact Units.inv_mul G.val)
      inv_hom_id := hom_ext (by
        rw [comp_val, id_val, homMk_val, homMk_val]; exact Units.mul_inv G.val) }
  invFun e := ⟨⟨e.hom.val, e.inv.val,
      by simpa only [comp_val, id_val] using congrArg Subtype.val e.inv_hom_id,
      by simpa only [comp_val, id_val] using congrArg Subtype.val e.hom_inv_id⟩,
    mem_horizontalIsos.mpr e.hom.property⟩
  left_inv G := Subtype.ext (Units.ext (by simp [homMk_val]))
  right_inv e := Iso.ext (hom_ext (by simp [homMk_val]))

/-- The forward morphism matrix of `horizontalIsosEquivIso A B G` is `G`. -/
@[simp]
theorem horizontalIsosEquivIso_hom_val {σ : R →+* R} {n : ℕ} {A B : GL (Fin n) R}
    (G : horizontalIsos σ A B) : (horizontalIsosEquivIso A B G).hom.val = G.val.val := by
  simp [horizontalIsosEquivIso]

/-- The inverse morphism matrix of `horizontalIsosEquivIso A B G` is `G⁻¹`. -/
@[simp]
theorem horizontalIsosEquivIso_inv_val {σ : R →+* R} {n : ℕ} {A B : GL (Fin n) R}
    (G : horizontalIsos σ A B) : (horizontalIsosEquivIso A B G).inv.val = (G.val⁻¹).val := by
  simp [horizontalIsosEquivIso]

/-- The inverse of `horizontalIsosEquivIso A B` extracts the forward morphism matrix. -/
@[simp]
theorem coe_horizontalIsosEquivIso_symm_apply {σ : R →+* R} {n : ℕ} {A B : GL (Fin n) R}
    (e : (⟨n, A⟩ : MatrixDifferenceSystem σ) ≅ ⟨n, B⟩) :
    ((horizontalIsosEquivIso A B).symm e : GL (Fin n) R).val = e.hom.val := by
  simp [horizontalIsosEquivIso]

private def horizontalAutEquivHorizontalIsos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : R →+* R) (A : GL ι R) :
    horizontalAut σ A ≃ horizontalIsos σ A A :=
  Set.equivOfEq (coe_horizontalAut σ A)

@[simp]
private theorem coe_horizontalAutEquivHorizontalIsos_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (σ : R →+* R) (A : GL ι R) (U : horizontalAut σ A) :
    (horizontalAutEquivHorizontalIsos σ A U).val = U.val := by
  rw [horizontalAutEquivHorizontalIsos, Set.equivOfEq_apply]

private def horizontalAutToAut {σ : R →+* R} (A : MatrixDifferenceSystem σ) :
    horizontalAut σ A.matrix ≃ Aut A :=
  (horizontalAutEquivHorizontalIsos σ A.matrix).trans
    ((horizontalIsosEquivIso (σ := σ) A.matrix A.matrix).trans Aut.isoEquiv.symm)

@[simp]
private theorem horizontalAutToAut_hom_val {σ : R →+* R} (A : MatrixDifferenceSystem σ)
    (U : horizontalAut σ A.matrix) : (horizontalAutToAut A U).asIso.hom.val = U.val.val := by
  simp [horizontalAutToAut]

/-- For a matrix difference system `A`, `horizontalAut σ A.matrix` is multiplicatively
equivalent to the categorical automorphism group `CategoryTheory.Aut A`. -/
def horizontalAutEquivAut {σ : R →+* R} (A : MatrixDifferenceSystem σ) :
    horizontalAut σ A.matrix ≃* Aut A where
  toEquiv := horizontalAutToAut A
  map_mul' U V := Aut.ext (Iso.ext (hom_ext (by
    simp only [Aut.mul_asIso, Iso.trans_hom, comp_val, Equiv.toFun_as_coe,
      horizontalAutToAut_hom_val, Subgroup.coe_mul, Units.val_mul])))

/-- The forward morphism matrix of `horizontalAutEquivAut A U` is `U`. -/
@[simp]
theorem horizontalAutEquivAut_hom_val {σ : R →+* R} (A : MatrixDifferenceSystem σ)
    (U : horizontalAut σ A.matrix) :
    (horizontalAutEquivAut A U).asIso.hom.val = U.val.val := by
  simp [horizontalAutEquivAut]

/-- The inverse morphism matrix of `horizontalAutEquivAut A U` is `U⁻¹`. -/
@[simp]
theorem horizontalAutEquivAut_inv_val {σ : R →+* R} (A : MatrixDifferenceSystem σ)
    (U : horizontalAut σ A.matrix) :
    (horizontalAutEquivAut A U).asIso.inv.val = (U.val⁻¹).val := by
  simpa only [map_inv, Aut.inv_asIso, Iso.symm_hom, Subgroup.coe_inv] using
    horizontalAutEquivAut_hom_val A U⁻¹

/-- The inverse of `horizontalAutEquivAut A` extracts the forward morphism matrix. -/
@[simp]
theorem coe_horizontalAutEquivAut_symm_apply {σ : R →+* R} (A : MatrixDifferenceSystem σ)
    (e : Aut A) :
    ((horizontalAutEquivAut A).symm e : GL (Fin A.size) R).val = e.asIso.hom.val := by
  rw [← horizontalAutEquivAut_hom_val A ((horizontalAutEquivAut A).symm e),
    MulEquiv.apply_symm_apply]

end Bitorsor

end TauCeti.MatrixDifferenceSystem
