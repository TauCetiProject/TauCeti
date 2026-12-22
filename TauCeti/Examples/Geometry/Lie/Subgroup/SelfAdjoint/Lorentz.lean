/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MinimalParabolic
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# The minimal parabolic subgroup of the Lorentz group

Let `ι` be a finite type with `n - 1` elements. On `ℝ^ι × ℝ²` take the quadratic form
`|x|² + 2 p q`, of signature `(n, 1)`, with matrix `J = lorentzForm ι`. The last two coordinates are
along isotropic lines; an orthogonal change of basis turns `J` into `diag(1, …, 1, -1)`. Let
`O(n, 1)` be the group of `g` with `gᵀ J g = J` (`lorentzGroup ι`) and let `G = SO₀(n, 1)` be its
identity component (`specialLorentzGroup ι`).

The matrix `Y = diag(0, …, 0, 1, -1)` (`boost ι`) spans a maximal abelian subspace `𝔞` of the
symmetric part of the Lie algebra of `G`, in which it is regular. For the minimal parabolic subgroup
`P = M * exp 𝔞 * N` attached to `Y`:

* `M` is `SO(n - 1)`, embedded as the block matrices `diag(A, 1, 1)` (`rotation`,
  `range_rotation`);
* `N` is the additive group `ℝ^(n - 1)`, embedded by the matrices `horospherical v`
  (`range_horospherical`);
* so the elements of `P` are the products `diag(A, 1, 1) * exp (t Y) * horospherical v`
  (`mem_minimalParabolic_iff`).

In particular `M` is connected here, although the `M` of `O(n, 1)` is not: it also contains
`diag(A, 1, 1)` with `det A = -1`, and `-1`.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.Lorentz

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

local notation "𝕄" => Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) ℝ

/-- The matrix of the quadratic form `|x|² + 2 p q` on `ℝ^ι × ℝ²`. -/
def lorentzForm : 𝕄 :=
  fromBlocks 1 0 0 !![0, 1; 1, 0]

/-- The weights `0, …, 0, 1, -1`. -/
def weight : ι ⊕ Fin 2 → ℝ :=
  Sum.elim 0 ![1, -1]

/-- The symmetric matrix `Y = diag(0, …, 0, 1, -1)`. -/
def boost : 𝕄 :=
  diagonal (weight ι)

omit [Fintype ι] in
theorem lorentzForm_transpose : (lorentzForm ι)ᵀ = lorentzForm ι := by
  rw [lorentzForm, fromBlocks_transpose]
  congr 1
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

theorem lorentzForm_mul_self : lorentzForm ι * lorentzForm ι = 1 := by
  rw [lorentzForm, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> simp [one_fin_two]

/-- The group `O(n, 1)` of the `g` with `gᵀ J g = J`. -/
def lorentzGroup : Subgroup (GL (ι ⊕ Fin 2) ℝ) where
  carrier := {g | (g : 𝕄)ᵀ * lorentzForm ι * g = lorentzForm ι}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    rw [Units.val_mul, transpose_mul]
    calc _ = (h : 𝕄)ᵀ * ((g : 𝕄)ᵀ * lorentzForm ι * g) * h := by
          simp only [mul_assoc]
      _ = _ := by rw [hg, hh]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have h1 : (g : 𝕄) * ((g⁻¹ : GL (ι ⊕ Fin 2) ℝ) : 𝕄) = 1 := g.mul_inv
    have h2 : ((g⁻¹ : GL (ι ⊕ Fin 2) ℝ) : 𝕄)ᵀ * (g : 𝕄)ᵀ = 1 := by
      rw [← transpose_mul, h1, transpose_one]
    calc _ = ((g⁻¹ : GL (ι ⊕ Fin 2) ℝ) : 𝕄)ᵀ *
          ((g : 𝕄)ᵀ * lorentzForm ι * g) * ((g⁻¹ : GL (ι ⊕ Fin 2) ℝ) : 𝕄) := by rw [hg]
      _ = (((g⁻¹ : GL (ι ⊕ Fin 2) ℝ) : 𝕄)ᵀ * (g : 𝕄)ᵀ) * lorentzForm ι *
          (g * ((g⁻¹ : GL (ι ⊕ Fin 2) ℝ) : 𝕄)) := by simp only [mul_assoc]
      _ = _ := by rw [h1, h2, one_mul, mul_one]

/-- The group `SO₀(n, 1)`, the identity component of `O(n, 1)`. -/
def specialLorentzGroup : Subgroup (GL (ι ⊕ Fin 2) ℝ) :=
  (lorentzGroup ι).ambientConnectedComponentOfOne

variable {ι}

theorem mem_lorentzGroup {g : GL (ι ⊕ Fin 2) ℝ} :
    g ∈ lorentzGroup ι ↔ (g : 𝕄)ᵀ * lorentzForm ι * g = lorentzForm ι :=
  Iff.rfl

/-- The pairing of two columns of `g` under the form. -/
private theorem transpose_mul_lorentzForm_mul_apply (g : 𝕄) (i j : ι ⊕ Fin 2) :
    (gᵀ * lorentzForm ι * g) i j =
      ∑ k, g (.inl k) i * g (.inl k) j + g (.inr 1) i * g (.inr 0) j +
        g (.inr 0) i * g (.inr 1) j := by
  simp [Matrix.mul_apply, lorentzForm, Fintype.sum_sum_type, Matrix.one_apply, add_assoc]

theorem isClosed_lorentzGroup : IsClosed (lorentzGroup ι : Set (GL (ι ⊕ Fin 2) ℝ)) :=
  isClosed_eq ((Units.continuous_val.matrix_transpose.mul continuous_const).mul
    Units.continuous_val) continuous_const

theorem star_mem_lorentzGroup {g : GL (ι ⊕ Fin 2) ℝ} (hg : g ∈ lorentzGroup ι) :
    star g ∈ lorentzGroup ι := by
  rw [mem_lorentzGroup] at hg ⊢
  rw [Units.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose]
  have h1 : lorentzForm ι * (g : 𝕄)ᵀ * lorentzForm ι * g = 1 := by
    rw [mul_assoc, mul_assoc, ← mul_assoc (g : 𝕄)ᵀ, hg, lorentzForm_mul_self]
  have h2 := mul_eq_one_comm.1 h1
  calc _ = (g : 𝕄) * (lorentzForm ι * (g : 𝕄)ᵀ * lorentzForm ι) *
        lorentzForm ι := by
          simp only [mul_assoc, lorentzForm_mul_self, mul_one]
    _ = _ := by rw [h2, one_mul]

/-- `SO₀(n, 1)` is closed in the general linear group. -/
theorem isClosed_specialLorentzGroup :
    IsClosed (specialLorentzGroup ι : Set (GL (ι ⊕ Fin 2) ℝ)) :=
  Subgroup.isClosed_ambientConnectedComponentOfOne isClosed_lorentzGroup

/-- `SO₀(n, 1)` is stable under transposition. -/
theorem star_mem_specialLorentzGroup {g : GL (ι ⊕ Fin 2) ℝ} (hg : g ∈ specialLorentzGroup ι) :
    star g ∈ specialLorentzGroup ι :=
  Subgroup.mapsTo_ambientConnectedComponentOfOne continuous_star
    (fun _ h ↦ star_mem_lorentzGroup h) (star_one _) hg

instance instConnectedSpaceSpecialLorentzGroup : ConnectedSpace (specialLorentzGroup ι) :=
  Subgroup.connectedSpace_ambientConnectedComponentOfOne _

/-! ### The Lie algebra and the maximal abelian subspace -/

theorem transpose_mul_add_of_mem_linearLieAlgebra {X : 𝕄}
    (hX : X ∈ (specialLorentzGroup ι).linearLieAlgebra) :
    Xᵀ * lorentzForm ι + lorentzForm ι * X = 0 := by
  have h : Xᵀ * lorentzForm ι = lorentzForm ι * (-X) := by
    refine (mul_eq_mul_iff_forall_exp_smul_mul_eq_mul_exp_smul (𝕜 := ℝ)).2 fun t ↦ ?_
    have h1 := mem_lorentzGroup.1 (Subgroup.ambientConnectedComponentOfOne_le _
      (Subgroup.mem_linearLieAlgebra_iff.1 hX t))
    rw [expUnit_coe] at h1
    rw [← transpose_smul, exp_transpose, smul_neg]
    nth_rw 2 [← h1]
    rw [mul_assoc, Matrix.exp_mul_exp_neg, mul_one]
  rw [h, mul_neg, neg_add_cancel]

/-- The exponentials `exp (t Y)` lie in `SO₀(n, 1)`. -/
theorem boost_mem_linearLieAlgebra : boost ι ∈ (specialLorentzGroup ι).linearLieAlgebra := by
  have hO (t : ℝ) : expUnit (t • boost ι) ∈ lorentzGroup ι := by
    have h : (boost ι)ᵀ * lorentzForm ι = lorentzForm ι * (-boost ι) := by
      rw [boost, diagonal_transpose]
      ext i j
      rw [diagonal_mul, mul_neg, Matrix.neg_apply, mul_diagonal]
      rcases i with i | i <;> rcases j with j | j
      · simp [weight]
      · simp [weight, lorentzForm]
      · simp [weight, lorentzForm]
      · fin_cases i <;> fin_cases j <;> simp [weight, lorentzForm]
    have h1 := (mul_eq_mul_iff_forall_exp_smul_mul_eq_mul_exp_smul (𝕜 := ℝ)).1 h t
    rw [mem_lorentzGroup, expUnit_coe, ← exp_transpose, transpose_smul, h1, mul_assoc, smul_neg,
      Matrix.exp_neg_mul_exp, mul_one]
  refine Subgroup.mem_linearLieAlgebra_iff.2 fun t ↦ ?_
  rw [specialLorentzGroup, ← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne]
  refine (isPreconnected_range (continuous_expUnit.comp
    (continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • boost ι)))
    |>.subset_connectedComponentIn ⟨0, by simp⟩ ?_ ⟨t, rfl⟩
  rintro _ ⟨s, rfl⟩
  exact hO s

/-- A matrix commuting with `Y` is block diagonal, with diagonal lower right block. -/
theorem commute_boost_iff {X : 𝕄} :
    Commute X (boost ι) ↔ ∃ (A : Matrix ι ι ℝ) (a b : ℝ), X = fromBlocks A 0 0 !![a, 0; 0, b] := by
  rw [Commute.symm_iff, boost, commute_diagonal_iff]
  constructor
  · intro h
    refine ⟨X.toBlocks₁₁, X (.inr 0) (.inr 0), X (.inr 1) (.inr 1), ?_⟩
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · fin_cases j
      · exact h _ _ (by simp [weight])
      · exact h _ _ (by simp [weight])
    · fin_cases i
      · exact h _ _ (by simp [weight])
      · exact h _ _ (by simp [weight])
    · fin_cases i <;> fin_cases j
      · rfl
      · exact h _ _ (by simp [weight]; norm_num)
      · exact h _ _ (by simp [weight]; norm_num)
      · rfl
  · rintro ⟨A, a, b, rfl⟩ i j hij
    rcases i with i | i <;> rcases j with j | j
    · simp [weight] at hij
    · rfl
    · rfl
    · fin_cases i <;> fin_cases j <;> simp_all [weight]

/-- **The line spanned by `Y` is a maximal abelian subspace** of the symmetric part of the Lie
algebra of `SO₀(n, 1)`. -/
theorem isMaximalAbelianSymmetric_span_boost :
    (specialLorentzGroup ι).IsMaximalAbelianSymmetric (Submodule.span ℝ {boost ι}) where
  isSymm H hH := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hH
    exact (isSymm_diagonal _).smul c
  mem_linearLieAlgebra H hH := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hH
    exact (Subgroup.mem_linearLieSubalgebra_iff isClosed_specialLorentzGroup).1
      (SMulMemClass.smul_mem c ((Subgroup.mem_linearLieSubalgebra_iff
        isClosed_specialLorentzGroup).2 boost_mem_linearLieAlgebra))
  commute H hH H' hH' := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hH
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hH'
    exact ((Commute.refl _).smul_left c).smul_right c'
  mem_of_forall_commute Z hZ hs hc := by
    obtain ⟨A, a, b, rfl⟩ := commute_boost_iff.1 (hc _ (Submodule.mem_span_singleton_self _))
    have h := transpose_mul_add_of_mem_linearLieAlgebra hZ
    rw [hs, lorentzForm, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
      ← fromBlocks_zero, fromBlocks_inj] at h
    obtain ⟨h1, -, -, h2⟩ := h
    have hA : A = 0 := by
      have h3 : (2 : ℝ) • A = 0 := by simpa [two_smul] using h1
      exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
    have hb : b = -a := by
      have h3 := congrFun (congrFun h2 0) 1
      simp at h3
      linarith
    refine Submodule.mem_span_singleton.2 ⟨a, ?_⟩
    subst hA hb
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [boost, weight, diagonal_apply]
    · simp [boost]
    · simp [boost]
    · fin_cases i <;> fin_cases j <;> simp [boost, weight]

/-- `Y` is regular: the restricted roots of `SO₀(n, 1)`, if any, are `±1` on it. -/
theorem isRegularElement_boost :
    (specialLorentzGroup ι).IsRegularElement (Submodule.span ℝ {boost ι}) (boost ι) where
  mem := Submodule.mem_span_singleton_self _
  commute_of_commute Z _ hZ H hH := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hH
    exact hZ.smul_right c

/-! ### The group `M` -/

variable (ι) in
/-- The embedding `A ↦ diag(A, 1, 1)` of `SO(n - 1)`. -/
def rotation : specialOrthogonalGroup ι ℝ →* GL (ι ⊕ Fin 2) ℝ :=
  MonoidHom.toHomUnits
    { toFun A := fromBlocks (A : Matrix ι ι ℝ) 0 0 1
      map_one' := by simp
      map_mul' A B := by simp [fromBlocks_multiply] }

theorem coe_rotation (A : specialOrthogonalGroup ι ℝ) :
    (rotation ι A : 𝕄) = fromBlocks (A : Matrix ι ι ℝ) 0 0 1 := by
  rfl

theorem rotation_injective : Function.Injective (rotation ι) := fun A B h ↦ by
  have := congrArg Units.val h
  rw [coe_rotation, coe_rotation, fromBlocks_inj] at this
  exact Subtype.ext this.1

private theorem continuous_rotation : Continuous (rotation ι) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_subtypeVal.matrix_fromBlocks continuous_const continuous_const
      continuous_const
  · have : (fun A ↦ ((rotation ι A)⁻¹ : GL (ι ⊕ Fin 2) ℝ).val) =
        fun A : specialOrthogonalGroup ι ℝ ↦ fromBlocks (A : Matrix ι ι ℝ)ᵀ 0 0 1 := by
      funext A
      rw [← map_inv, coe_rotation, ← conjTranspose_eq_transpose_of_trivial]
      rfl
    exact this ▸ continuous_subtypeVal.matrix_transpose.matrix_fromBlocks continuous_const
      continuous_const continuous_const

theorem rotation_mem (A : specialOrthogonalGroup ι ℝ) : rotation ι A ∈ specialLorentzGroup ι := by
  rw [specialLorentzGroup, ← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne]
  refine (isPreconnected_range continuous_rotation).subset_connectedComponentIn
    ⟨1, map_one _⟩ ?_ ⟨A, rfl⟩
  rintro _ ⟨B, rfl⟩
  have hB : (B : Matrix ι ι ℝ)ᵀ * B = 1 := (mem_orthogonalGroup_iff' _ _).1 B.property.1
  rw [SetLike.mem_coe, mem_lorentzGroup, coe_rotation, lorentzForm, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp [hB]

/-- For `g ∈ O(n, 1)` the vector `g (0, 1, -1)`, of square length `-2`, has distinct isotropic
coordinates. -/
private theorem isotropic_sub_ne_zero {g : GL (ι ⊕ Fin 2) ℝ} (hg : g ∈ lorentzGroup ι) :
    ((g : 𝕄) (.inr 0) (.inr 0) - (g : 𝕄) (.inr 0) (.inr 1)) -
      ((g : 𝕄) (.inr 1) (.inr 0) - (g : 𝕄) (.inr 1) (.inr 1)) ≠ 0 := by
  intro h0
  have h (i j : Fin 2) : (_ : ℝ) = lorentzForm ι (.inr i) (.inr j) :=
    (transpose_mul_lorentzForm_mul_apply (g : 𝕄) (.inr i) (.inr j)).symm.trans
      (congrFun (congrFun (mem_lorentzGroup.1 hg) (.inr i)) (.inr j))
  have h00 : _ = (0 : ℝ) := h 0 0
  have h01 : _ = (1 : ℝ) := h 0 1
  have h10 : _ = (1 : ℝ) := h 1 0
  have h11 : _ = (0 : ℝ) := h 1 1
  have hs : 0 ≤ ∑ k, ((g : 𝕄) (.inl k) (.inr 0) -
      (g : 𝕄) (.inl k) (.inr 1)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he : ∑ k, ((g : 𝕄) (.inl k) (.inr 0) -
      (g : 𝕄) (.inl k) (.inr 1)) ^ 2 =
      ∑ k, (g : 𝕄) (.inl k) (.inr 0) * (g : 𝕄) (.inl k) (.inr 0) -
      ∑ k, (g : 𝕄) (.inl k) (.inr 0) * (g : 𝕄) (.inl k) (.inr 1) -
      ∑ k, (g : 𝕄) (.inl k) (.inr 1) * (g : 𝕄) (.inl k) (.inr 0) +
      ∑ k, (g : 𝕄) (.inl k) (.inr 1) * (g : 𝕄) (.inl k) (.inr 1) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : ∑ k, ((g : 𝕄) (.inl k) (.inr 0) - (g : 𝕄) (.inl k) (.inr 1)) ^ 2 +
      2 * (((g : 𝕄) (.inr 0) (.inr 0) - (g : 𝕄) (.inr 0) (.inr 1)) *
        ((g : 𝕄) (.inr 1) (.inr 0) - (g : 𝕄) (.inr 1) (.inr 1))) = -2 := by
    rw [he]
    linear_combination h00 - h01 - h10 + h11
  rw [sub_eq_zero.1 h0] at hsum
  linarith [mul_self_nonneg ((g : 𝕄) (.inr 1) (.inr 0) - (g : 𝕄) (.inr 1) (.inr 1))]

private theorem continuous_entry (i j : ι ⊕ Fin 2) :
    Continuous fun g : GL (ι ⊕ Fin 2) ℝ ↦ (g : 𝕄) i j :=
  Units.continuous_val.matrix_elem i j

/-- A continuous function on `O(n, 1)` without zeros keeps its sign on `SO₀(n, 1)`. -/
private theorem pos_of_mem {f : GL (ι ⊕ Fin 2) ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ g ∈ lorentzGroup ι, f g ≠ 0) (h1 : 0 < f 1) {g : GL (ι ⊕ Fin 2) ℝ}
    (hg : g ∈ specialLorentzGroup ι) : 0 < f g := by
  by_contra hle
  obtain ⟨x, hx, hx0⟩ := (lorentzGroup ι).isPreconnected_ambientConnectedComponentOfOne
    |>.intermediate_value hg (one_mem _) hf.continuousOn ⟨not_lt.1 hle, h1.le⟩
  exact h0 x (Subgroup.ambientConnectedComponentOfOne_le _ hx) hx0

/-- The elements of `SO₀(n, 1)` have determinant `1`. -/
theorem det_eq_one_of_mem {g : GL (ι ⊕ Fin 2) ℝ} (hg : g ∈ specialLorentzGroup ι) :
    (g : 𝕄).det = 1 := by
  have hpos : 0 < (g : 𝕄).det :=
    pos_of_mem (f := fun g ↦ (g : 𝕄).det) Units.continuous_val.matrix_det
      (fun g _ ↦ ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero) (by simp) hg
  have h := congrArg Matrix.det
    (mem_lorentzGroup.1 (Subgroup.ambientConnectedComponentOfOne_le _ hg))
  have hJ : (lorentzForm ι).det ≠ 0 := fun h0 ↦ by
    have := congrArg Matrix.det (lorentzForm_mul_self ι)
    simp [h0] at this
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ hJ] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right (by linarith)

/-- **`M = SO(n - 1)`** for `SO₀(n, 1)`. -/
theorem range_rotation :
    (rotation ι).range = (specialLorentzGroup ι).orthogonalCentralizer
      (Submodule.span ℝ {boost ι}) := by
  ext k
  rw [Subgroup.mem_orthogonalCentralizer]
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨rotation_mem A, ?_, fun H hH ↦ ?_⟩
    · have hA : (A : Matrix ι ι ℝ) * (A : Matrix ι ι ℝ)ᵀ = 1 :=
        (mem_orthogonalGroup_iff _ _).1 A.property.1
      rw [mem_unitarySubgroup_GL_iff, coe_rotation, fromBlocks_transpose, fromBlocks_multiply]
      simp [hA]
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hH
      refine Commute.smul_right (commute_boost_iff.2 ⟨A, 1, 1, ?_⟩) c
      rw [coe_rotation, one_fin_two]
  · rintro ⟨hk, hku, hkc⟩
    obtain ⟨A, a, b, hAab⟩ := commute_boost_iff.1 (hkc _ (Submodule.mem_span_singleton_self _))
    have hO := Subgroup.ambientConnectedComponentOfOne_le _ hk
    have hab : a * b = 1 := by
      have h := congrFun (congrFun (mem_lorentzGroup.1 hO) (.inr 0)) (.inr 1)
      rw [transpose_mul_lorentzForm_mul_apply, hAab] at h
      simpa [lorentzForm] using h
    rw [mem_unitarySubgroup_GL_iff, hAab, fromBlocks_transpose, fromBlocks_multiply,
      ← fromBlocks_one, fromBlocks_inj] at hku
    have hA : A * Aᵀ = 1 := by simpa using hku.1
    have ha2 : a * a = 1 := by
      have h := congrFun (congrFun hku.2.2.2 0) 0
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [transpose_apply] using h
    have hpos : 0 < a + b := by
      have h := pos_of_mem
        (((continuous_entry (.inr 0) (.inr 0)).sub (continuous_entry (.inr 0) (.inr 1))).sub
          ((continuous_entry (.inr 1) (.inr 0)).sub (continuous_entry (.inr 1) (.inr 1))))
        (fun g hg ↦ isotropic_sub_ne_zero hg) (by simp) hk
      simpa [hAab] using h
    have ha : a = 1 := by
      rcases mul_self_eq_one_iff.1 ha2 with h | h
      · exact h
      · subst h
        linarith
    have hb : b = 1 := by simpa [ha] using hab
    have hdet : A.det = 1 := by
      have h := det_eq_one_of_mem hk
      rwa [hAab, ha, hb, ← one_fin_two, det_fromBlocks_zero₂₁, det_one, mul_one] at h
    refine ⟨⟨A, (mem_orthogonalGroup_iff _ _).2 hA, hdet⟩, Units.ext ?_⟩
    rw [coe_rotation, hAab, ha, hb, one_fin_two]

/-! ### The group `N` -/

/-- The matrix of `(x, p, q) ↦ (x + q v, p - v ⬝ x - q |v|² / 2, q)`. -/
def horosphericalMatrix (v : ι → ℝ) : 𝕄 :=
  fromBlocks 1 (of fun i ↦ ![0, v i]) (of ![-v, 0]) !![1, -(v ⬝ᵥ v) / 2; 0, 1]

theorem horosphericalMatrix_add (v w : ι → ℝ) :
    horosphericalMatrix (v + w) = horosphericalMatrix v * horosphericalMatrix w := by
  rw [horosphericalMatrix, horosphericalMatrix, horosphericalMatrix, fromBlocks_multiply]
  congr 1
  · ext i j
    simp [Matrix.mul_apply]
  · ext i j
    fin_cases j <;> simp [Matrix.mul_apply, add_comm]
  · ext i j
    fin_cases i <;> simp [add_comm]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vecMul, dotProduct_add, add_dotProduct, dotProduct_comm w v]
    ring

variable (ι) in
/-- The embedding of the additive group `ℝ^(n - 1)` by the matrices of
`(x, p, q) ↦ (x + q v, p - v ⬝ x - q |v|² / 2, q)`. -/
def horospherical : Multiplicative (ι → ℝ) →* GL (ι ⊕ Fin 2) ℝ :=
  MonoidHom.toHomUnits
    { toFun v := horosphericalMatrix v.toAdd
      map_one' := by
        rw [toAdd_one, horosphericalMatrix, ← fromBlocks_one]
        congr 1
        · ext i j
          fin_cases j <;> simp
        · ext i j
          fin_cases i <;> simp
        · simp [one_fin_two]
      map_mul' v w := horosphericalMatrix_add _ _ }

theorem coe_horospherical (v : Multiplicative (ι → ℝ)) :
    (horospherical ι v : 𝕄) = horosphericalMatrix v.toAdd := by
  rfl

theorem horospherical_injective : Function.Injective (horospherical ι) := fun v w h ↦ by
  have := congrArg Units.val h
  rw [coe_horospherical, coe_horospherical] at this
  exact Multiplicative.toAdd.injective (funext fun i ↦ by
    simpa [horosphericalMatrix] using congrFun (congrFun this (.inl i)) (.inr 1))

private theorem continuous_horosphericalMatrix :
    Continuous (horosphericalMatrix : (ι → ℝ) → 𝕄) := by
  refine Continuous.matrix_fromBlocks continuous_const ?_ ?_ ?_
  · refine continuous_matrix fun i j ↦ ?_
    fin_cases j
    · exact continuous_const
    · exact _root_.continuous_apply i
  · refine continuous_matrix fun i j ↦ ?_
    fin_cases i
    · exact (_root_.continuous_apply j).neg
    · exact continuous_const
  · refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact (continuous_id.dotProduct continuous_id).neg.div_const 2
    · exact continuous_const
    · exact continuous_const

private theorem horospherical_mem_lorentzGroup (v : Multiplicative (ι → ℝ)) :
    horospherical ι v ∈ lorentzGroup ι := by
  rw [mem_lorentzGroup, coe_horospherical]
  ext i j
  rw [transpose_mul_lorentzForm_mul_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp [horosphericalMatrix, lorentzForm, Matrix.one_apply, eq_comm]
  · fin_cases j <;> simp [horosphericalMatrix, lorentzForm, Matrix.one_apply]
  · fin_cases i <;> simp [horosphericalMatrix, lorentzForm, Matrix.one_apply]
  · fin_cases i <;> fin_cases j <;> simp [horosphericalMatrix, lorentzForm, dotProduct]
    ring

theorem horospherical_mem (v : Multiplicative (ι → ℝ)) :
    horospherical ι v ∈ specialLorentzGroup ι := by
  have hc : Continuous fun v : ι → ℝ ↦ horospherical ι (.ofAdd v) := by
    refine Units.continuous_iff.2 ⟨continuous_horosphericalMatrix, ?_⟩
    have : (fun v : ι → ℝ ↦ ((horospherical ι (.ofAdd v))⁻¹ : GL (ι ⊕ Fin 2) ℝ).val) =
        fun v ↦ horosphericalMatrix (-v) := by
      funext v
      rw [← map_inv]
      rfl
    exact this ▸ continuous_horosphericalMatrix.comp continuous_neg
  rw [specialLorentzGroup, ← SetLike.mem_coe, Subgroup.coe_ambientConnectedComponentOfOne]
  refine (isPreconnected_range hc).subset_connectedComponentIn
    ⟨0, map_one _⟩ ?_ ⟨v.toAdd, rfl⟩
  rintro _ ⟨w, rfl⟩
  exact horospherical_mem_lorentzGroup _

/-- An element of `O(n, 1)` that is block unipotent for the grading by `Y` is `horospherical v`,
with `v` its last column. -/
private theorem exists_horospherical_eq {u : GL (ι ⊕ Fin 2) ℝ} (hu : u ∈ lorentzGroup ι)
    (h : ∀ i j, weight ι i ≤ weight ι j → (u : 𝕄) i j = (1 : 𝕄) i j) :
    ∃ v, horospherical ι v = u := by
  have hO := mem_lorentzGroup.1 hu
  have h11 (i j : ι) : (u : 𝕄) (.inl i) (.inl j) = (1 : Matrix ι ι ℝ) i j := by
    rw [h _ _ (by simp [weight])]
    simp [Matrix.one_apply]
  have h12 (i : ι) : (u : 𝕄) (.inl i) (.inr 0) = 0 := by
    rw [h _ _ (by simp [weight])]
    simp
  have h21 (i : ι) : (u : 𝕄) (.inr 1) (.inl i) = 0 := by
    rw [h _ _ (by simp [weight])]
    simp
  have h00 : (u : 𝕄) (.inr 0) (.inr 0) = 1 := by
    rw [h _ _ le_rfl, one_apply_eq]
  have h22 : (u : 𝕄) (.inr 1) (.inr 1) = 1 := by
    rw [h _ _ le_rfl, one_apply_eq]
  have h10 : (u : 𝕄) (.inr 1) (.inr 0) = 0 := by
    rw [h _ _ (by simp [weight])]
    simp
  -- The form pairs `u e_i` with `u e_-` to `0`, and `u e_-` with itself to `0`.
  have hφ (i : ι) : (u : 𝕄) (.inr 0) (.inl i) =
      -(u : 𝕄) (.inl i) (.inr 1) := by
    have h1 := congrFun (congrFun hO (.inl i)) (.inr 1)
    rw [transpose_mul_lorentzForm_mul_apply] at h1
    simp only [h11, h21, h22, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, add_zero, mul_one] at h1
    exact eq_neg_of_add_eq_zero_right (h1.trans rfl)
  have hc : (u : 𝕄) (.inr 0) (.inr 1) =
      -((fun i ↦ (u : 𝕄) (.inl i) (.inr 1)) ⬝ᵥ
        fun i ↦ (u : 𝕄) (.inl i) (.inr 1)) / 2 := by
    have h1 := congrFun (congrFun hO (.inr 1)) (.inr 1)
    rw [transpose_mul_lorentzForm_mul_apply, h22, one_mul, mul_one,
      show lorentzForm ι (.inr 1) (.inr 1) = 0 from rfl] at h1
    rw [dotProduct]
    linarith
  refine ⟨.ofAdd fun i ↦ (u : 𝕄) (.inl i) (.inr 1), Units.ext ?_⟩
  rw [coe_horospherical, toAdd_ofAdd, horosphericalMatrix]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact (h11 i j).symm
  · fin_cases j
    · exact (h12 i).symm
    · rfl
  · fin_cases i
    · exact (hφ j).symm
    · exact (h21 j).symm
  · fin_cases i <;> fin_cases j
    · exact h00.symm
    · exact hc.symm
    · exact h10.symm
    · exact h22.symm

/-- **`N = ℝ^(n - 1)`** for `SO₀(n, 1)`. -/
theorem range_horospherical :
    (horospherical ι).range = (specialLorentzGroup ι).dynamicUnipotent (boost ι) := by
  ext u
  rw [boost, Subgroup.mem_dynamicUnipotent_diagonal_iff]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨horospherical_mem v, fun i j hij ↦ ?_⟩
    rw [coe_horospherical, horosphericalMatrix, ← fromBlocks_one]
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · fin_cases j <;> simp_all [weight]
      linarith
    · fin_cases i <;> simp_all [weight]
      linarith
    · fin_cases i <;> fin_cases j <;> simp_all [weight]
      linarith
  · rintro ⟨hu, h⟩
    exact exists_horospherical_eq (Subgroup.ambientConnectedComponentOfOne_le _ hu) h

/-! ### The minimal parabolic subgroup -/

/-- **The minimal parabolic subgroup of `SO₀(n, 1)`** consists of the products
`diag(A, 1, 1) * exp (t Y) * horospherical v` with `A ∈ SO(n - 1)`, `t ∈ ℝ` and `v ∈ ℝ^(n - 1)`. -/
theorem mem_minimalParabolic_iff {g : GL (ι ⊕ Fin 2) ℝ} :
    g ∈ (specialLorentzGroup ι).minimalParabolic (Submodule.span ℝ {boost ι}) (boost ι) ↔
      ∃ A, ∃ t : ℝ, ∃ v, rotation ι A * expUnit (t • boost ι) * horospherical ι v = g := by
  rw [isMaximalAbelianSymmetric_span_boost.mem_minimalParabolic isRegularElement_boost.mem,
    ← range_rotation, ← range_horospherical]
  constructor
  · rintro ⟨_, ⟨A, rfl⟩, H, hH, _, ⟨v, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hH
    exact ⟨A, t, v, rfl⟩
  · rintro ⟨A, t, v, rfl⟩
    exact ⟨_, ⟨A, rfl⟩, _, Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _), _,
      ⟨v, rfl⟩, rfl⟩

/-- **`G = K * P`** for `SO₀(n, 1)`. -/
theorem exists_mul_eq {g : GL (ι ⊕ Fin 2) ℝ} (hg : g ∈ specialLorentzGroup ι) :
    ∃ k ∈ specialLorentzGroup ι ⊓ unitarySubgroup (GL (ι ⊕ Fin 2) ℝ), ∃ A, ∃ t : ℝ, ∃ v,
      k * (rotation ι A * expUnit (t • boost ι) * horospherical ι v) = g := by
  obtain ⟨k, hk, p, hp, rfl⟩ := isMaximalAbelianSymmetric_span_boost.exists_mul_eq
    isClosed_specialLorentzGroup (fun _ h ↦ star_mem_specialLorentzGroup h) inferInstance
    isRegularElement_boost hg
  obtain ⟨A, t, v, rfl⟩ := mem_minimalParabolic_iff.1 hp
  exact ⟨k, hk, A, t, v, rfl⟩

end TauCeti.Examples.Lorentz
