/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
import TauCeti.Data.Matrix.Basic
import TauCeti.GroupTheory.FixedSubgroup.InnerTwist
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

/-- The set of horizontal isomorphisms from `A` to `B`: matrices `G ∈ GL ι R` satisfying
`G.map σ * A = B * G`. -/
def horizontalIsos (σ : R →+* R) (A B : GL ι R) : Set (GL ι R) :=
  {G | G.val.map σ * A.val = B.val * G.val}

/-- Membership in `horizontalIsos σ A B` is the horizontal equation `σ(G) A = B G`. -/
@[simp]
theorem mem_horizontalIsos {σ : R →+* R} {A B G : GL ι R} :
    G ∈ horizontalIsos σ A B ↔ G.val.map σ * A.val = B.val * G.val :=
  (Iff.rfl)

/-- Horizontal isomorphisms compose by matrix multiplication. -/
theorem mul_mem_horizontalIsos {σ : R →+* R} {A B C G H : GL ι R}
    (hG : G ∈ horizontalIsos σ A B) (hH : H ∈ horizontalIsos σ B C) :
    H * G ∈ horizontalIsos σ A C :=
  Matrix.map_mul_mul_eq_mul_mul_of_map_mul_eq σ (mem_horizontalIsos.mp hG)
    (mem_horizontalIsos.mp hH)

/-- The subgroup of invertible horizontal automorphisms of a matrix difference system `A`:
matrices `U ∈ GL ι R` satisfying `U.map σ * A = A * U`. -/
def horizontalAut (σ : R →+* R) (A : GL ι R) : Subgroup (GL ι R) :=
  fixedSubgroup ((MulAut.conj A⁻¹).toMonoidHom.comp
    (Units.map (RingHom.mapMatrix (m := ι) σ : Matrix ι ι R →* Matrix ι ι R)))

/-- Membership in `horizontalAut σ A` is the horizontal commutation equation `σ(U) A = A U`. -/
@[simp]
theorem mem_horizontalAut {σ : R →+* R} {A U : GL ι R} :
    U ∈ horizontalAut σ A ↔ U.val.map σ * A.val = A.val * U.val := by
  rw [horizontalAut, MonoidHom.mem_fixedSubgroup_conj_comp_iff, inv_inv, mul_assoc,
    inv_mul_eq_iff_eq_mul,
    Units.ext_iff]
  rfl

/-- Horizontal automorphisms are the horizontal isomorphisms from a system to itself. -/
@[simp]
theorem coe_horizontalAut (σ : R →+* R) (A : GL ι R) :
    (horizontalAut σ A : Set (GL ι R)) = horizontalIsos σ A A := by
  ext U
  rw [SetLike.mem_coe, mem_horizontalAut, mem_horizontalIsos]

/-- The inverse of a horizontal isomorphism from `A` to `B` goes from `B` to `A`. -/
theorem inv_mem_horizontalIsos {σ : R →+* R} {A B G : GL ι R}
    (hG : G ∈ horizontalIsos σ A B) : G⁻¹ ∈ horizontalIsos σ B A :=
  Matrix.map_inv_mul_eq_mul_inv σ hG

/-- The ratio `G₁⁻¹ * G₂` of two horizontal isomorphisms from `A` to `B` is a horizontal
automorphism of `A`. -/
theorem inv_mul_mem_horizontalAut {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    G₁⁻¹ * G₂ ∈ horizontalAut σ A := by
  change G₁⁻¹ * G₂ ∈ (horizontalAut σ A : Set _)
  rw [coe_horizontalAut]
  exact mul_mem_horizontalIsos h₂ (inv_mem_horizontalIsos h₁)

/-- The ratio `G₂ * G₁⁻¹` of two horizontal isomorphisms from `A` to `B` is a horizontal
automorphism of `B`. -/
theorem mul_inv_mem_horizontalAut {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    G₂ * G₁⁻¹ ∈ horizontalAut σ B := by
  change G₂ * G₁⁻¹ ∈ (horizontalAut σ B : Set _)
  rw [coe_horizontalAut]
  exact mul_mem_horizontalIsos (inv_mem_horizontalIsos h₁) h₂

/-- **Right torsor property.** Any two horizontal isomorphisms `G₁, G₂ : A → B` differ on the
right by a unique horizontal automorphism of `A`. -/
theorem existsUnique_mul_eq_of_mem_horizontalIsos {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    ∃! U : horizontalAut σ A, G₁ * (U : GL ι R) = G₂ := by
  refine ⟨⟨G₁⁻¹ * G₂, inv_mul_mem_horizontalAut h₁ h₂⟩, by simp, fun U hU ↦ ?_⟩
  exact Subtype.ext (eq_inv_mul_of_mul_eq hU)

/-- **Left torsor property.** Any two horizontal isomorphisms `G₁, G₂ : A → B` differ on the
left by a unique horizontal automorphism of `B`. -/
theorem existsUnique_left_mul_eq_of_mem_horizontalIsos {σ : R →+* R} {A B G₁ G₂ : GL ι R}
    (h₁ : G₁ ∈ horizontalIsos σ A B) (h₂ : G₂ ∈ horizontalIsos σ A B) :
    ∃! V : horizontalAut σ B, (V : GL ι R) * G₁ = G₂ := by
  refine ⟨⟨G₂ * G₁⁻¹, mul_inv_mem_horizontalAut h₁ h₂⟩, by simp, fun V hV ↦ ?_⟩
  exact Subtype.ext (eq_mul_inv_of_mul_eq hV)

/-- Given a basepoint `G₀ : A → B`, right multiplication identifies `horizontalAut σ A` with
`horizontalIsos σ A B`. -/
def rightTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B) :
    horizontalAut σ A ≃ horizontalIsos σ A B where
  toFun U := ⟨G₀ * U.val, mul_mem_horizontalIsos (coe_horizontalAut σ A ▸ U.property) hG₀⟩
  invFun G := ⟨G₀⁻¹ * G.val, inv_mul_mem_horizontalAut hG₀ G.property⟩
  left_inv U := Subtype.ext (inv_mul_cancel_left G₀ U.val)
  right_inv G := Subtype.ext (mul_inv_cancel_left G₀ G.val)

/-- The forward map of `rightTorsorEquiv` multiplies on the left by the basepoint `G₀`. -/
@[simp]
theorem coe_rightTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B)
    (U : horizontalAut σ A) : ((rightTorsorEquiv hG₀ U : horizontalIsos σ A B) : GL ι R) =
      G₀ * U.val := (rfl)

/-- The inverse map of `rightTorsorEquiv` multiplies on the left by `G₀⁻¹`. -/
@[simp]
theorem coe_rightTorsorEquiv_symm {σ : R →+* R} {A B G₀ : GL ι R}
    (hG₀ : G₀ ∈ horizontalIsos σ A B) (G : horizontalIsos σ A B) :
    ((rightTorsorEquiv hG₀).symm G : GL ι R) = G₀⁻¹ * G.val := (rfl)

/-- Given a basepoint `G₀ : A → B`, left multiplication identifies `horizontalAut σ B` with
`horizontalIsos σ A B`. -/
def leftTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B) :
    horizontalAut σ B ≃ horizontalIsos σ A B where
  toFun V := ⟨V.val * G₀, mul_mem_horizontalIsos hG₀ (coe_horizontalAut σ B ▸ V.property)⟩
  invFun G := ⟨G.val * G₀⁻¹, mul_inv_mem_horizontalAut hG₀ G.property⟩
  left_inv V := Subtype.ext (mul_inv_cancel_right V.val G₀)
  right_inv G := Subtype.ext (inv_mul_cancel_right G.val G₀)

/-- The forward map of `leftTorsorEquiv` multiplies on the right by the basepoint `G₀`. -/
@[simp]
theorem coe_leftTorsorEquiv {σ : R →+* R} {A B G₀ : GL ι R} (hG₀ : G₀ ∈ horizontalIsos σ A B)
    (V : horizontalAut σ B) : ((leftTorsorEquiv hG₀ V : horizontalIsos σ A B) : GL ι R) =
      V.val * G₀ := (rfl)

/-- The inverse map of `leftTorsorEquiv` multiplies on the right by `G₀⁻¹`. -/
@[simp]
theorem coe_leftTorsorEquiv_symm {σ : R →+* R} {A B G₀ : GL ι R}
    (hG₀ : G₀ ∈ horizontalIsos σ A B) (G : horizontalIsos σ A B) :
    ((leftTorsorEquiv hG₀).symm G : GL ι R) = G.val * G₀⁻¹ := (rfl)

/-- Conjugation by a horizontal isomorphism `G₀ : A → B` identifies `horizontalAut σ A` with
`horizontalAut σ B`. -/
theorem conj_mem_horizontalAut_iff {σ : R →+* R} {A B G₀ U : GL ι R}
    (hG₀ : G₀ ∈ horizontalIsos σ A B) :
    G₀ * U * G₀⁻¹ ∈ horizontalAut σ B ↔ U ∈ horizontalAut σ A := by
  constructor
  · intro h
    have hB : G₀ * U * G₀⁻¹ ∈ horizontalIsos σ B B := by
      rw [← coe_horizontalAut]
      exact h
    have h' := mul_mem_horizontalIsos hG₀ hB
    rw [mul_assoc, inv_mul_cancel, mul_one] at h'
    simpa only [inv_mul_cancel_left] using inv_mul_mem_horizontalAut hG₀ h'
  · intro hU
    have hA : U ∈ horizontalIsos σ A A := by
      rw [← coe_horizontalAut]
      exact hU
    exact mul_inv_mem_horizontalAut hG₀ (mul_mem_horizontalIsos hA hG₀)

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
theorem coe_horizontalIsosEquivIso_symm {σ : R →+* R} {n : ℕ} {A B : GL (Fin n) R}
    (e : (⟨n, A⟩ : MatrixDifferenceSystem σ) ≅ ⟨n, B⟩) :
    ((horizontalIsosEquivIso A B).symm e : GL (Fin n) R).val = e.hom.val := by
  simp [horizontalIsosEquivIso]

private def horizontalAutEquivHorizontalIsos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : R →+* R) (A : GL ι R) :
    horizontalAut σ A ≃ horizontalIsos σ A A :=
  Equiv.subtypeEquivRight (Set.ext_iff.mp (coe_horizontalAut σ A))

/-- For a matrix difference system `A`, `horizontalAut σ A.matrix` is multiplicatively
equivalent to the categorical automorphism group `CategoryTheory.Aut A`. -/
def horizontalAutEquivAut {σ : R →+* R} (A : MatrixDifferenceSystem σ) :
    horizontalAut σ A.matrix ≃* Aut A where
  toEquiv := (horizontalAutEquivHorizontalIsos σ A.matrix).trans
    ((horizontalIsosEquivIso (σ := σ) A.matrix A.matrix).trans Aut.isoEquiv.symm)
  map_mul' U V := Aut.ext (Iso.ext (hom_ext (by
    simp only [Aut.mul_asIso, Iso.trans_hom, comp_val]
    let e := (horizontalAutEquivHorizontalIsos σ A.matrix).trans
      ((horizontalIsosEquivIso (σ := σ) A.matrix A.matrix).trans Aut.isoEquiv.symm)
    change (e (U * V)).asIso.hom.val = (e U).asIso.hom.val * (e V).asIso.hom.val
    simp only [e, Equiv.trans_apply, Aut.isoEquiv_symm_apply_asIso,
      horizontalIsosEquivIso_hom_val, horizontalAutEquivHorizontalIsos,
      Equiv.subtypeEquivRight_apply, Subgroup.coe_mul, Units.val_mul])))

/-- The forward morphism matrix of `horizontalAutEquivAut A U` is `U`. -/
@[simp]
theorem horizontalAutEquivAut_hom_val {σ : R →+* R} (A : MatrixDifferenceSystem σ)
    (U : horizontalAut σ A.matrix) :
    (horizontalAutEquivAut A U).asIso.hom.val = U.val.val := by
  exact horizontalIsosEquivIso_hom_val (horizontalAutEquivHorizontalIsos σ A.matrix U)

/-- The inverse morphism matrix of `horizontalAutEquivAut A U` is `U⁻¹`. -/
@[simp]
theorem horizontalAutEquivAut_inv_val {σ : R →+* R} (A : MatrixDifferenceSystem σ)
    (U : horizontalAut σ A.matrix) :
    (horizontalAutEquivAut A U).asIso.inv.val = (U.val⁻¹).val := by
  exact horizontalIsosEquivIso_inv_val (horizontalAutEquivHorizontalIsos σ A.matrix U)

/-- The inverse of `horizontalAutEquivAut A` extracts the forward morphism matrix. -/
@[simp]
theorem coe_horizontalAutEquivAut_symm {σ : R →+* R} (A : MatrixDifferenceSystem σ) (e : Aut A) :
    ((horizontalAutEquivAut A).symm e : GL (Fin A.size) R).val = e.asIso.hom.val := by
  exact coe_horizontalIsosEquivIso_symm (σ := σ) (A := A.matrix) (B := A.matrix) e.asIso

end Bitorsor

end TauCeti.MatrixDifferenceSystem
