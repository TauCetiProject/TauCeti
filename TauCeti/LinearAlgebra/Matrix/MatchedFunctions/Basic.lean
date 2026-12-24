/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.MulChar.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Frame

/-!
# Matched functions on complementary matrix blocks

An invertible matrix over a subring gives a column frame from its first columns and an
annihilating row frame from the last rows of its inverse. Functions on these two frame
spaces match if their values differ by the character of the determinant of the completing
matrix. Matching is the finite algebraic input for comparing theta integrals on complementary
spaces.

The partner definition follows `New.areMatched_stdRowDatum_stdColDatum` in `grh-lean`,
`grh/src/Lib/SiegelWeil/Tower/LineGaussSums.lean`, at revision `72fead1`. The matching
construction, uniqueness and translation follow `New.Exchange.areMatched_matchOf`,
`New.AreMatched.unique` and `New.AreMatched.translate` in
`grh/src/New/Determinant/Chain/SquareLaw.lean` at the same revision, including the comparison
of completions `New.Exchange.exists_firstCols_eq_mul_of_invLastRows_eq`. The column covariance
follows `New.AreMatched.right_mul` in `grh/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean`, and
the row covariance follows `New.AreMatched.left_mul` in
`src/Lib/General/LinearAlgebra/PartnerAlgebra.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from `grh-lean`).

Partners can be reindexed along equivalences of the two index types
(`Subring.AreMatrixPartners.reindex`).

The scaling of the column partner by a unit follows `New.AreMatched.right_eq_pow_mul_apply_smul`
in `src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0),
which descends from `grh-lean`.
-/

public section

open Matrix
open scoped MatrixGroups
open TauCeti (fromBlocksGL det_fromBlocksGL)

namespace Subring

variable {A C b a : Type*} [CommRing A] [CommMonoidWithZero C]
  [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]

variable (O : Subring A) (χ : MulChar O C)

/-- Partners have support on complementary blocks of integral invertible matrices and
satisfy the determinant matching identity there. The coordinate order is `b ⊕ a`. -/
structure AreMatrixPartners (Φ : Matrix a (b ⊕ a) A → C) (Ψ : Matrix (b ⊕ a) b A → C) : Prop where
  /-- The row datum is supported on last rows of integral inverses. -/
  row_support : ∀ x, Φ x ≠ 0 → ∃ k : GL (b ⊕ a) O,
    k⁻¹.val.toRows₂.map Subtype.val = x
  /-- The column datum is supported on first columns of integral units. -/
  col_support : ∀ y, Ψ y ≠ 0 → ∃ k : GL (b ⊕ a) O,
    k.val.toCols₁.map Subtype.val = y
  /-- Values on complementary blocks satisfy the determinant identity. -/
  apply_toRows₂_inv_eq : ∀ k : GL (b ⊕ a) O,
    Φ (k⁻¹.val.toRows₂.map Subtype.val) = χ k.val.det * Ψ (k.val.toCols₁.map Subtype.val)

/-- The support conditions and value identity characterizing partners. -/
theorem areMatrixPartners_iff (Φ : Matrix a (b ⊕ a) A → C)
    (Ψ : Matrix (b ⊕ a) b A → C) : O.AreMatrixPartners χ Φ Ψ ↔
    (∀ x, Φ x ≠ 0 → ∃ k : GL (b ⊕ a) O, k⁻¹.val.toRows₂.map Subtype.val = x) ∧
    (∀ y, Ψ y ≠ 0 → ∃ k : GL (b ⊕ a) O, k.val.toCols₁.map Subtype.val = y) ∧
    ∀ k : GL (b ⊕ a) O,
      Φ (k⁻¹.val.toRows₂.map Subtype.val) = χ k.val.det * Ψ (k.val.toCols₁.map Subtype.val) :=
  ⟨fun h ↦ ⟨h.row_support, h.col_support, h.apply_toRows₂_inv_eq⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

variable {O χ} {Φ Φ' : Matrix a (b ⊕ a) A → C} {Ψ Ψ' : Matrix (b ⊕ a) b A → C}

/-- Multiplying both data by the same constant preserves their partnership. -/
theorem AreMatrixPartners.const_mul (h : O.AreMatrixPartners χ Φ Ψ) (c : C) :
    O.AreMatrixPartners χ (fun x ↦ c * Φ x) (fun y ↦ c * Ψ y) := by
  refine ⟨fun x hx ↦ h.row_support x fun h₀ ↦ hx (by simp [h₀]),
    fun y hy ↦ h.col_support y fun h₀ ↦ hy (by simp [h₀]), fun k ↦ ?_⟩
  rw [h.apply_toRows₂_inv_eq k]
  exact mul_left_comm _ _ _

/-- A column datum has at most one row partner. -/
theorem AreMatrixPartners.row_eq (h : O.AreMatrixPartners χ Φ Ψ)
    (h' : O.AreMatrixPartners χ Φ' Ψ) : Φ = Φ' := by
  funext x
  by_cases hx : Φ x = 0
  · by_cases hx' : Φ' x = 0
    · exact hx.trans hx'.symm
    · obtain ⟨k, rfl⟩ := h'.row_support x hx'
      exact (h.apply_toRows₂_inv_eq k).trans (h'.apply_toRows₂_inv_eq k).symm
  · obtain ⟨k, rfl⟩ := h.row_support x hx
    exact (h.apply_toRows₂_inv_eq k).trans (h'.apply_toRows₂_inv_eq k).symm

/-- A row datum has at most one column partner. -/
theorem AreMatrixPartners.col_eq (h : O.AreMatrixPartners χ Φ Ψ)
    (h' : O.AreMatrixPartners χ Φ Ψ') : Ψ = Ψ' := by
  have heq (k : GL (b ⊕ a) O) := (k.det.isUnit.map χ).mul_left_cancel
    ((h.apply_toRows₂_inv_eq k).symm.trans (h'.apply_toRows₂_inv_eq k))
  funext y
  by_cases hy : Ψ y = 0
  · by_cases hy' : Ψ' y = 0
    · exact hy.trans hy'.symm
    · obtain ⟨k, rfl⟩ := h'.col_support y hy'
      exact heq k
  · obtain ⟨k, rfl⟩ := h.col_support y hy
    exact heq k

/-- The column value transforms by the inverse determinant character under a change of basis:
`χ(det u) Ψ(y u) = Ψ(y)` for `u ∈ GL_b(O)`. -/
theorem AreMatrixPartners.col_mul_right (h : O.AreMatrixPartners χ Φ Ψ) (u : GL b O)
    (y : Matrix (b ⊕ a) b A) : χ u.val.det * Ψ (y * u.val.map Subtype.val) = Ψ y := by
  -- At the first columns of `g`, `u` moves to the completion `g (u ⊕ 1)`.
  have key (u : GL b O) (g : GL (b ⊕ a) O) :
      χ u.val.det * Ψ (g.val.toCols₁.map Subtype.val * u.val.map Subtype.val) =
        Ψ (g.val.toCols₁.map Subtype.val) := by
    apply (g.det.isUnit.map χ).mul_left_cancel
    have h' := h.apply_toRows₂_inv_eq (g * fromBlocksGL (u, (1 : GL a O)))
    have hdet : (g * fromBlocksGL (u, (1 : GL a O))).val.det = g.val.det * u.val.det := by
      simp only [Units.val_mul, det_mul, det_fromBlocksGL, Units.val_one, det_one, mul_one]
    rw [GeneralLinearGroup.toRows₂_coe_mul_fromBlocksGL_inv,
      GeneralLinearGroup.toCols₁_coe_mul_fromBlocksGL, hdet, ← coe_subtype,
      Matrix.map_mul (f := O.subtype) (L := g.val.toCols₁)] at h'
    simpa only [inv_one, Units.val_one, Matrix.one_mul, map_mul, mul_assoc, coe_subtype,
      GeneralLinearGroup.val_det_apply, h.apply_toRows₂_inv_eq g] using h'.symm
  by_cases hy : Ψ y = 0
  · -- Then `Ψ (y u) = 0` too: otherwise `y u`, and so `y = (y u) u⁻¹`, is a first-columns frame.
    by_cases hyu : Ψ (y * u.val.map Subtype.val) = 0
    · rw [hy, hyu, mul_zero]
    obtain ⟨g, hg⟩ := h.col_support _ hyu
    have h₁ := key u⁻¹ g
    have hu : u.val.map Subtype.val * u⁻¹.val.map Subtype.val = (1 : Matrix b b A) := by
      rw [← coe_subtype, ← Matrix.map_mul, Units.mul_inv]
      simp
    rw [hg, Matrix.mul_assoc, hu, Matrix.mul_one, hy, mul_zero] at h₁
    exact absurd h₁.symm hyu
  · obtain ⟨g, rfl⟩ := h.col_support y hy
    exact key u g

/-- The row value transforms by the inverse determinant character under a change of basis:
`χ(det u) Φ(u x) = Φ(x)` for `u ∈ GL_a(O)`. -/
theorem AreMatrixPartners.row_mul_left (h : O.AreMatrixPartners χ Φ Ψ) (u : GL a O)
    (x : Matrix a (b ⊕ a) A) : χ u.val.det * Φ (u.val.map Subtype.val * x) = Φ x := by
  have hmap₁ (v : Matrix a a O) (M : Matrix a (b ⊕ a) O) :
      (v * M).map Subtype.val = v.map Subtype.val * M.map Subtype.val := by
    simp only [← coe_subtype, Matrix.map_mul]
  have hmap₂ (v w : Matrix a a O) :
      (v * w).map Subtype.val = v.map Subtype.val * w.map Subtype.val := by
    simp only [← coe_subtype, Matrix.map_mul]
  -- At the last rows of `g⁻¹`, `u` moves to the completion `g (1 ⊕ u⁻¹)`.
  have key (u : GL a O) (g : GL (b ⊕ a) O) :
      χ u.val.det * Φ (u.val.map Subtype.val * g⁻¹.val.toRows₂.map Subtype.val) =
        Φ (g⁻¹.val.toRows₂.map Subtype.val) := by
    have h' := h.apply_toRows₂_inv_eq (g * fromBlocksGL (1, u⁻¹))
    have hdet : (g * fromBlocksGL (1, u⁻¹)).val.det * u.val.det = g.val.det := by
      have h_blk : (fromBlocksGL ((1 : GL b O), u⁻¹)).val.det * u.val.det = 1 := by
        rw [det_fromBlocksGL, Units.val_one, det_one, one_mul, ← det_mul, Units.inv_mul, det_one]
      rw [Units.val_mul, det_mul, mul_assoc, h_blk, mul_one]
    rw [GeneralLinearGroup.toRows₂_coe_mul_fromBlocksGL_inv,
      GeneralLinearGroup.toCols₁_coe_mul_fromBlocksGL, inv_inv, Units.val_one, Matrix.mul_one,
      hmap₁] at h'
    rw [h.apply_toRows₂_inv_eq g, ← hdet, map_mul, mul_comm (χ _) (χ u.val.det), mul_assoc, ← h']
  by_cases hx : Φ x = 0
  · -- Then `Φ (u x) = 0` too: otherwise `u x`, and so `x = u⁻¹ (u x)`, is a last-rows frame.
    by_cases hux : Φ (u.val.map Subtype.val * x) = 0
    · rw [hx, hux, mul_zero]
    obtain ⟨g, hg⟩ := h.row_support _ hux
    have h₁ := key u⁻¹ g
    rw [hg, ← Matrix.mul_assoc, ← hmap₂, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (ZeroMemClass.coe_zero O) (OneMemClass.coe_one O), Matrix.one_mul, hx,
      mul_zero] at h₁
    exact absurd h₁.symm hux
  · obtain ⟨g, rfl⟩ := h.row_support x hx
    exact key u g

/-- Multiplying the argument of a column partner by a unit `ε` of `O` divides its value by
`χ ε ^ #b`. -/
theorem AreMatrixPartners.col_eq_pow_mul_col_smul (h : O.AreMatrixPartners χ Φ Ψ) (ε : Oˣ)
    (y : Matrix (b ⊕ a) b A) :
    Ψ y = χ ε ^ Fintype.card b * Ψ (((ε : O) : A) • y) := by
  have h_smul : y * (GeneralLinearGroup.scalar b ε).val.map Subtype.val = ((ε : O) : A) • y := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply, apply_ite, mul_comm]
  rw [← h.col_mul_right (GeneralLinearGroup.scalar b ε) y, h_smul,
    ← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val,
    map_pow]

variable (O χ Ψ) in
/-- The candidate row partner evaluates the determinant-weighted column datum at a completion
of the given row frame, and is zero if there is no integral completion. The support and
change-of-basis laws in `areMatrixPartners_matrixRowPartner` make it a partner. -/
noncomputable def matrixRowPartner : Matrix a (b ⊕ a) A → C :=
  Function.extend (fun g : GL (b ⊕ a) O ↦ g⁻¹.val.toRows₂.map Subtype.val)
    (fun g ↦ χ g.val.det * Ψ (g.val.toCols₁.map Subtype.val)) 0

/-- The row partner vanishes at matrices with no integral invertible completion. -/
theorem matrixRowPartner_eq_zero (x : Matrix a (b ⊕ a) A)
    (hx : ¬ ∃ g : GL (b ⊕ a) O, g⁻¹.val.toRows₂.map Subtype.val = x) :
    O.matrixRowPartner χ Ψ x = 0 := by
  unfold matrixRowPartner
  exact Function.extend_apply' _ _ _ hx

/-- Determinant covariance makes the candidate row value independent of its completion. -/
theorem matrixRowPartner_apply_toRows₂_inv
    (hequiv : ∀ (g : GL (b ⊕ a) O) (u : GL b O),
      χ u.val.det * Ψ ((g.val.toCols₁ * u.val).map Subtype.val) =
        Ψ (g.val.toCols₁.map Subtype.val)) (g : GL (b ⊕ a) O) :
    O.matrixRowPartner χ Ψ (g⁻¹.val.toRows₂.map Subtype.val) =
      χ g.val.det * Ψ (g.val.toCols₁.map Subtype.val) := by
  unfold matrixRowPartner
  apply Function.FactorsThrough.extend_apply
  intro g k h
  have hr : g⁻¹.val.toRows₂ = k⁻¹.val.toRows₂ := Matrix.map_injective O.subtype_injective h
  obtain ⟨u, ⟨hcol, hdet⟩, _⟩ := g.existsUnique_toCols₁_eq_mul_of_toRows₂_inv_eq k hr
  simp only [hcol, hdet, map_mul, mul_assoc, hequiv]

/-- Frame support and determinant covariance make the candidate row datum a partner. -/
theorem areMatrixPartners_matrixRowPartner
    (hΨ : ∀ y, Ψ y ≠ 0 → ∃ g : GL (b ⊕ a) O, g.val.toCols₁.map Subtype.val = y)
    (hequiv : ∀ (g : GL (b ⊕ a) O) (u : GL b O),
      χ u.val.det * Ψ ((g.val.toCols₁ * u.val).map Subtype.val) =
        Ψ (g.val.toCols₁.map Subtype.val)) :
    O.AreMatrixPartners χ (O.matrixRowPartner χ Ψ) Ψ := by
  refine ⟨fun x hx ↦ ?_, hΨ, fun g ↦ matrixRowPartner_apply_toRows₂_inv hequiv g⟩
  by_contra hn
  exact hx (matrixRowPartner_eq_zero x hn)

/-- Any row partner is equal to the one constructed by `matrixRowPartner`. -/
theorem AreMatrixPartners.eq_matrixRowPartner (h : O.AreMatrixPartners χ Φ Ψ) :
    Φ = O.matrixRowPartner χ Ψ :=
  h.row_eq (areMatrixPartners_matrixRowPartner h.col_support fun g u ↦ by
    rw [← coe_subtype, Matrix.map_mul]
    exact h.col_mul_right u _)

/-- A column datum has a unique row partner exactly when it has frame support and transforms
by the inverse determinant character under changes of basis on frames. -/
theorem existsUnique_areMatrixPartners_iff :
    (∃! Φ, O.AreMatrixPartners χ Φ Ψ) ↔
      (∀ y, Ψ y ≠ 0 → ∃ g : GL (b ⊕ a) O, g.val.toCols₁.map Subtype.val = y) ∧
      ∀ (g : GL (b ⊕ a) O) (u : GL b O),
        χ u.val.det * Ψ ((g.val.toCols₁ * u.val).map Subtype.val) =
          Ψ (g.val.toCols₁.map Subtype.val) := by
  refine ⟨fun ⟨_, h, _⟩ ↦ ⟨h.col_support, fun g u ↦ ?_⟩, fun ⟨hs, he⟩ ↦ ?_⟩
  · rw [← coe_subtype, Matrix.map_mul]
    exact h.col_mul_right u _
  exact ⟨O.matrixRowPartner χ Ψ, areMatrixPartners_matrixRowPartner hs he,
    fun _ h ↦ h.eq_matrixRowPartner⟩

/-- Translating the column frame by the inverse of `k` corresponds to right translation on
row frames, with the row function multiplied by the character of `det k`. -/
theorem AreMatrixPartners.translate (h : O.AreMatrixPartners χ Φ Ψ) (k : GL (b ⊕ a) O) :
    O.AreMatrixPartners χ (fun x ↦ χ k.val.det * Φ (x * k.val.map Subtype.val))
      (fun y ↦ Ψ (k⁻¹.val.map Subtype.val * y)) := by
  have hrow (g l : GL (b ⊕ a) O) :
      (g * l)⁻¹.val.toRows₂.map Subtype.val =
        l⁻¹.val.toRows₂.map Subtype.val * g⁻¹.val.map Subtype.val := by
    simp only [← coe_subtype, GeneralLinearGroup.toRows₂_coe_mul_inv_rev, Matrix.map_mul]
  have hcol (g l : GL (b ⊕ a) O) :
      (g * l).val.toCols₁.map Subtype.val =
        g.val.map Subtype.val * l.val.toCols₁.map Subtype.val := by
    simp only [← coe_subtype, Units.val_mul, Matrix.toCols₁_mul, Matrix.map_mul]
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h.row_support (x * k.val.map Subtype.val) fun hz ↦ hx (by simp [hz])
    refine ⟨k * g, ?_⟩
    rw [hrow, hg, Matrix.mul_assoc, ← coe_subtype, ← Matrix.map_mul, Units.mul_inv]
    simp
  · obtain ⟨g, hg⟩ := h.col_support _ hy
    refine ⟨k * g, ?_⟩
    rw [hcol, hg, ← Matrix.mul_assoc, ← coe_subtype, ← Matrix.map_mul, Units.mul_inv]
    simp
  · have hr := hrow k⁻¹ g
    simp only [inv_inv] at hr
    have hm : k.val * (k⁻¹ * g).val = g.val := by rw [← Units.val_mul, mul_inv_cancel_left]
    rw [← hr, ← hcol, h.apply_toRows₂_inv_eq (k⁻¹ * g), ← mul_assoc, ← map_mul, ← det_mul, hm]

/-- The indicator with value `c` at a column matrix has a unique partner exactly when `c = 0`,
or the group of changes of column basis is trivial and the matrix has an integral completion. -/
theorem existsUnique_areMatrixPartners_single_iff [DecidableEq (Matrix (b ⊕ a) b A)]
    (O : Subring A) (χ : MulChar O C) (Y : Matrix (b ⊕ a) b A) (c : C) :
    (∃! Φ, O.AreMatrixPartners χ Φ (Pi.single Y c)) ↔
      c = 0 ∨ (Subsingleton (GL b O) ∧
        ∃ k : GL (b ⊕ a) O, k.val.toCols₁.map Subtype.val = Y) := by
  rw [existsUnique_areMatrixPartners_iff]
  constructor
  · rintro ⟨hs, hcov⟩
    by_cases hc : c = 0
    · exact Or.inl hc
    obtain ⟨k, rfl⟩ := hs Y (by simpa only [Pi.single_eq_same] using hc)
    refine Or.inr ⟨?_, k, rfl⟩
    apply subsingleton_of_forall_eq 1
    intro u
    have h := hcov k u
    rw [Pi.single_eq_same] at h
    have hne := right_ne_zero_of_mul (h.trans_ne hc)
    have hcol := Matrix.map_injective O.subtype_injective
      (Set.eq_of_mem_singleton (Pi.support_single_subset (Function.mem_support.mpr hne)))
    apply Units.ext
    apply Matrix.mul_right_injective_of_inv _ _ k.toRows₁_coe_inv_mul_toCols₁
    simpa only [Units.val_one, Matrix.mul_one] using hcol
  · rintro (rfl | ⟨hu, k, rfl⟩)
    · simp
    refine ⟨?_, ?_⟩
    · intro y hy
      exact ⟨k, (Set.eq_of_mem_singleton
        (Pi.support_single_subset (Function.mem_support.mpr hy))).symm⟩
    · intro g u
      simp [hu.elim u 1]

/-- **Reindexing partners** along equivalences `a ≃ a'` and `b ≃ b'` of the two index types. -/
theorem AreMatrixPartners.reindex {a' b' : Type*} [Fintype a'] [Fintype b'] [DecidableEq a']
    [DecidableEq b'] (h : O.AreMatrixPartners χ Φ Ψ) (ea : a ≃ a') (eb : b ≃ b') :
    O.AreMatrixPartners χ (fun x ↦ Φ (Matrix.reindex ea.symm (eb.sumCongr ea).symm x))
      (fun y ↦ Ψ (Matrix.reindex (eb.sumCongr ea).symm eb.symm y)) where
  row_support x hx := by
    obtain ⟨k, hk⟩ := h.row_support _ hx
    refine ⟨GeneralLinearGroup.reindex _ (eb.sumCongr ea) k, ?_⟩
    rw [← map_inv]
    apply (Matrix.reindex ea.symm (eb.sumCongr ea).symm).injective
    rw [← hk]
    ext i j
    simp [toRows₂]
  col_support y hy := by
    obtain ⟨k, hk⟩ := h.col_support _ hy
    refine ⟨GeneralLinearGroup.reindex _ (eb.sumCongr ea) k, ?_⟩
    apply (Matrix.reindex (eb.sumCongr ea).symm eb.symm).injective
    rw [← hk]
    ext i j
    simp [toCols₁]
  apply_toRows₂_inv_eq k := by
    have h_det : (GeneralLinearGroup.reindex _ (eb.sumCongr ea).symm k).val.det = k.val.det := by
      simp
    have := h.apply_toRows₂_inv_eq (GeneralLinearGroup.reindex _ (eb.sumCongr ea).symm k)
    rw [h_det, ← map_inv] at this
    convert this using 3
    · ext i j
      simp [toRows₂]
    · ext i j
      simp [toCols₁]

end Subring
