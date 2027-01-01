/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.Congruence.SplitForm.Even
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.Root.Subgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Basic
public import TauCeti.Examples.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.ShortRootSubgroup

/-!
# Examples of `ker(det) ⊆ O(q_l)` for the split form `q_l`

Checks on the determinant-one subgroup `ker(det) ⊆ O(q)`
(`TauCeti.QuadraticOrthogonal.detKernelPointsSubgroup`) of the orthogonal group of a quadratic form,
and on its comparison with `SO_l^J` for the standard split form `q_l`
(`TauCeti.QuadraticForm.splitForm`).

* For `l = 1`, `ker(det)` is trivial for every form, over every ring; in particular `SO(x²)` over
  `𝔽₂` is trivial, while `O(x²) = μ₂` there.
* For `l = 2`, `q₂ = x₀x₁`: over a ring in which `2` is invertible, the points of
  `ker(det) ⊆ O(q₂) = SO_2^J` are the diagonal matrices `diag(t, t⁻¹)`, the points of `𝔾_m`.
  Over every ring these matrices are the upper triangular points: the Borel subgroup of
  `SO(q₂) = 𝔾_m` is the whole group. In characteristic two `ker(det)` also contains the swap of the
  coordinates, which is not upper triangular.
* For `l = 3`, `q₃ = x₀x₂ + x₁²`: the root map `x_{ε₁}(a) = I + 2a E₀₁ - a E₁₂ - a² E₀₂` has
  determinant one and preserves `q₃` over every ring
  (`TauCeti.AntidiagonalSpecialOrthogonal.splitFormRootMatrix`), and over a ring in which `2` is
  invertible its conjugate `δ⁻¹ x_{ε₁}(a) δ` by `δ = diag(2, 1, 1)` is the matrix with rows
  `(1, a, -a²/2)`, `(0, 1, -a)`, `(0, 0, 1)`, a point of `SO_3^J`; its entry `-a²/2` is why the
  comparison needs `2` inverted.
-/

public section

open Matrix
open TauCeti.QuadraticForm (splitForm splitForm_apply)

namespace TauCeti.AntidiagonalSpecialOrthogonal

/-! ### `l = 1` -/

/-- **`ker(det)` is trivial in rank one**: a `1 × 1` matrix of determinant one is the identity, for
every quadratic form `q`, over every ring. -/
example {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : _root_.QuadraticForm R (Fin 1 → R)) :
    QuadraticOrthogonal.detKernelPointsSubgroup R 1 q A = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr <| Units.ext ?_
  have hdet := ((QuadraticOrthogonal.mem_detKernelPointsSubgroup_iff g).mp hg).2
  rw [det_unique] at hdet
  ext i j
  fin_cases i; fin_cases j
  simpa using hdet

/-! ### `l = 2`: `SO(q₂) = 𝔾_m` -/

/-- **The points of `ker(det) ⊆ O(q₂)` are `diag(t, t⁻¹)`**, over a ring in which `2` is
invertible: through `SO_2^J`, `g J₂ gᵀ = J₂` and `det g = 1` force the off-diagonal entries to
vanish. -/
example {A : Type*} [CommRing A] [Invertible (2 : A)] (g : GL (Fin 2) A) :
    g ∈ QuadraticOrthogonal.detKernelPointsSubgroup ℤ 2 (splitForm ℤ 2) A ↔
      (g : Matrix (Fin 2) (Fin 2) A) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 ∧
        (g : Matrix (Fin 2) (Fin 2) A) 0 0 * (g : Matrix (Fin 2) (Fin 2) A) 1 1 = 1 := by
  rw [mem_detKernelPointsSubgroup_splitForm_iff_of_even (R := ℤ) even_two, mem_pointsSubgroup_iff]
  set M := (g : Matrix (Fin 2) (Fin 2) A)
  have hJ : M * formMatrix A 2 * Mᵀ =
      !![2 * (M 0 0 * M 0 1), M 0 0 * M 1 1 + M 0 1 * M 1 0;
        M 0 0 * M 1 1 + M 0 1 * M 1 0, 2 * (M 1 0 * M 1 1)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, formMatrix_apply] <;> ring
  have hF : formMatrix A 2 = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [formMatrix_apply]
  rw [hJ, hF, det_fin_two, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one]
  have h2 : IsUnit (2 : A) := isUnit_of_invertible 2
  constructor
  · rintro ⟨hdet, ⟨h00, h01⟩, -, h11⟩
    have hab : M 0 0 * M 0 1 = 0 := (h2.mul_right_eq_zero).mp h00
    have hcd : M 1 0 * M 1 1 = 0 := (h2.mul_right_eq_zero).mp h11
    -- `ad + bc = 1` and `ad - bc = 1` give `2bc = 0`, so `ad = 1`.
    have had : M 0 0 * M 1 1 = 1 := by
      have : (2 : A) * (M 0 1 * M 1 0) = 0 := by linear_combination h01 - hdet
      have hbc := (h2.mul_right_eq_zero).mp this
      linear_combination hdet + hbc
    refine ⟨?_, ?_, had⟩
    · linear_combination M 1 1 * hab - M 0 1 * had
    · linear_combination M 0 0 * hcd - M 1 0 * had
  · rintro ⟨hb, hc, had⟩
    simp [hb, hc, had]

/-- **The upper triangular points of `ker(det) ⊆ O(q₂)` are `diag(t, t⁻¹)`**, over every ring, with
no assumption on `2`. -/
example {A : Type*} [CommRing A] (g : GL (Fin 2) A) :
    g ∈ SplitFormUpperTriangular.pointsSubgroup 2 A ↔
      (g : Matrix (Fin 2) (Fin 2) A) 0 1 = 0 ∧ (g : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 ∧
        (g : Matrix (Fin 2) (Fin 2) A) 0 0 * (g : Matrix (Fin 2) (Fin 2) A) 1 1 = 1 := by
  rw [SplitFormUpperTriangular.mem_pointsSubgroup_iff, det_fin_two]
  set M := (g : Matrix (Fin 2) (Fin 2) A)
  have hq (x : Fin 2 → A) : splitForm A 2 x = x 0 * x 1 := by
    rw [QuadraticForm.splitForm_two, QuadraticMap.proj_apply]
  simp only [hq, mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨h, hdet⟩, hM⟩
    have hc : M 1 0 = 0 := hM (show (0 : Fin 2) < 1 by decide)
    have h1 := h ![0, 1]
    simp only [cons_val_zero, cons_val_one, mul_zero, mul_one, zero_add] at h1
    rw [hc, mul_zero, sub_zero] at hdet
    exact ⟨by linear_combination M 0 0 * h1 - M 0 1 * hdet, hc, hdet⟩
  · rintro ⟨hb, hc, had⟩
    refine ⟨⟨fun x ↦ ?_, by rw [hb, zero_mul, sub_zero, had]⟩, fun i j hij ↦ ?_⟩
    · rw [hb, hc]
      linear_combination x 0 * x 1 * had
    · fin_cases i <;> fin_cases j <;> first | exact hc | simp at hij

/-- **In characteristic two, `ker(det) ⊆ O(q₂)` is larger than its upper triangular subgroup**: it
contains the swap of the two coordinates. -/
example : ∃ g ∈ QuadraticOrthogonal.detKernelPointsSubgroup (ZMod 2) 2 (splitForm (ZMod 2) 2)
    (ZMod 2), g ∉ SplitFormUpperTriangular.pointsSubgroup 2 (ZMod 2) := by
  have hdet : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).det = 1 := by decide
  refine ⟨Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (hdet ▸ isUnit_one), ?_, fun h ↦ ?_⟩
  · refine (QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff _).mpr ⟨fun x ↦ ?_, hdet⟩
    rw [QuadraticForm.splitForm_two]
    -- The matrix of the unit is the swap by definition.
    change (!![0, 1; 1, 0] *ᵥ x) 0 * (!![0, 1; 1, 0] *ᵥ x) 1 = x 0 * x 1
    simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  · exact one_ne_zero (α := ZMod 2) <|
      ((SplitFormUpperTriangular.mem_pointsSubgroup_iff _).mp h).2
        (show (0 : Fin 2) < 1 by decide)

/-! ### `l = 3`: the root map `x_{ε₁}` -/

/-- The short root matrix `x_{ε₁}(a)` of `q₃` is `I + 2a E₀₁ - a E₁₂ - a² E₀₂`. -/
theorem splitFormRootMatrix_short_shortRootIndexThree {A : Type*} [CommRing A] (a : A) :
    splitFormRootMatrix (.short shortRootIndexThree) a =
      !![1, 2 * a, -a ^ 2; 0, 1, -a; 0, 0, 1] := by
  rw [splitFormRootMatrix_short, splitFormShortRootMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq]

/-- **`x_{ε₁}(a)` preserves `q₃`** over every commutative ring: the image of `(x₀, x₁, x₂)` is
`(x₀ + 2a x₁ - a² x₂, x₁ - a x₂, x₂)`, and
`(x₀ + 2a x₁ - a² x₂) x₂ + (x₁ - a x₂)² = x₀x₂ + x₁²`. -/
example {A : Type*} [CommRing A] (a x₀ x₁ x₂ : A) :
    splitFormRootMatrix (.short shortRootIndexThree) a *ᵥ ![x₀, x₁, x₂] =
        ![x₀ + 2 * a * x₁ - a ^ 2 * x₂, x₁ - a * x₂, x₂] ∧
      splitForm A 3 ![x₀ + 2 * a * x₁ - a ^ 2 * x₂, x₁ - a * x₂, x₂] =
        splitForm A 3 ![x₀, x₁, x₂] := by
  have h : splitFormRootMatrix (.short shortRootIndexThree) a *ᵥ ![x₀, x₁, x₂] =
      ![x₀ + 2 * a * x₁ - a ^ 2 * x₂, x₁ - a * x₂, x₂] := by
    rw [splitFormRootMatrix_short_shortRootIndexThree]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  exact ⟨h, h ▸ splitForm_splitFormRootMatrix_mulVec _ _ _⟩

/-- **`δ⁻¹ x_{ε₁}(a) δ` has rows `(1, a, -a²/2)`, `(0, 1, -a)`, `(0, 0, 1)`**, over a ring in which
`2` is invertible. -/
example {A : Type*} [CommRing A] [Invertible (2 : A)] (a : A) :
    (((splitDelta A 3)⁻¹ * splitFormRootHom (.short shortRootIndexThree) A (.ofAdd a) *
        splitDelta A 3 : GL (Fin 3) A) :
        Matrix (Fin 3) (Fin 3) A) = !![1, a, -(⅟2 * a ^ 2); 0, 1, -a; 0, 0, 1] := by
  rw [Units.val_mul, Units.val_mul, coe_splitDelta_inv, coe_splitDelta, coe_splitFormRootHom,
    toAdd_ofAdd, splitFormRootMatrix_short_shortRootIndexThree]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitScale_apply, Matrix.mul_apply, Fin.sum_univ_three]

/-- **`δ⁻¹ x_{ε₁}(a) δ` is a point of `SO_3^J`**, over a ring in which `2` is invertible, by the
comparison `SO_3^J ≅ ker(det) ⊆ O(q₃)`. -/
example {A : Type*} [CommRing A] [Invertible (2 : A)] (a : A) :
    (splitDelta A 3)⁻¹ * splitFormRootHom (.short shortRootIndexThree) A (.ofAdd a) *
      splitDelta A 3 ∈ pointsSubgroup 3 A :=
  (mem_detKernelPointsSubgroup_splitForm_iff (R := ℤ) _).mp
    (splitFormRootHom_mem_detKernelPointsSubgroup _ ℤ _)

end TauCeti.AntidiagonalSpecialOrthogonal
