/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.MinimalParabolic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The minimal parabolic subgroup of the Lorentz group

Let `ι` be a finite type with `n - 1` elements. On `ℝ^ι × ℝ²` take the quadratic form
`|x|² + 2 p q`, of signature `(n, 1)`, with matrix `J = lorentzForm ι`. The last two coordinates are
along isotropic lines; an orthogonal change of basis turns `J` into `diag(1, …, 1, -1)`. Let
`O(n, 1)` be the group of `g` with `gᵀ J g = J` (`Matrix.unitaryGroupOf (lorentzForm ι)`) and let
`G = SO₀(n, 1)` be its identity component (`restrictedLorentzGroup ι`).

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

variable {ι} in
omit [Fintype ι] in
private theorem lorentzForm_inl_inr (i : ι) (j : Fin 2) : lorentzForm ι (.inl i) (.inr j) = 0 := by
  rw [lorentzForm, fromBlocks_apply₁₂, Matrix.zero_apply]

omit [Fintype ι] in
private theorem lorentzForm_inr_inr (i j : Fin 2) :
    lorentzForm ι (.inr i) (.inr j) = !![0, 1; 1, 0] i j := by
  rw [lorentzForm, fromBlocks_apply₂₂]

/-- The restricted Lorentz group `SO₀(n, 1)`, the identity component of `O(n, 1)`. -/
def restrictedLorentzGroup : Subgroup (GL (ι ⊕ Fin 2) ℝ) :=
  (unitaryGroupOf (lorentzForm ι)).ambientConnectedComponentOfOne

variable {ι}

/-- Membership in `O(n, 1)`, written with the transpose. -/
theorem mem_unitaryGroupOf_lorentzForm {g : GL (ι ⊕ Fin 2) ℝ} :
    g ∈ unitaryGroupOf (lorentzForm ι) ↔ (g : 𝕄)ᵀ * lorentzForm ι * g = lorentzForm ι := by
  rw [mem_unitaryGroupOf_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- The pairing of two columns of `g` under the form. -/
private theorem transpose_mul_lorentzForm_mul_apply (g : 𝕄) (i j : ι ⊕ Fin 2) :
    (gᵀ * lorentzForm ι * g) i j =
      ∑ k, g (.inl k) i * g (.inl k) j + g (.inr 1) i * g (.inr 0) j +
        g (.inr 0) i * g (.inr 1) j := by
  simp [Matrix.mul_apply, lorentzForm, Fintype.sum_sum_type, Matrix.one_apply, add_assoc]

/-- `SO₀(n, 1)` is closed in the general linear group. -/
theorem isClosed_restrictedLorentzGroup :
    IsClosed (restrictedLorentzGroup ι : Set (GL (ι ⊕ Fin 2) ℝ)) :=
  Subgroup.isClosed_ambientConnectedComponentOfOne (isClosed_unitaryGroupOf _)

/-- `SO₀(n, 1)` is stable under transposition. -/
theorem star_mem_restrictedLorentzGroup {g : GL (ι ⊕ Fin 2) ℝ} (hg : g ∈ restrictedLorentzGroup ι) :
    star g ∈ restrictedLorentzGroup ι :=
  Subgroup.mapsTo_ambientConnectedComponentOfOne continuous_star
    (fun _ ↦ (star_mem_unitaryGroupOf_iff_of_mul_self_eq_one (lorentzForm_mul_self ι)).2)
    (star_one _) hg

instance instConnectedSpaceRestrictedLorentzGroup : ConnectedSpace (restrictedLorentzGroup ι) :=
  Subgroup.connectedSpace_ambientConnectedComponentOfOne _

/-! ### The Lie algebra and the maximal abelian subspace -/

theorem transpose_mul_lorentzForm_add_lorentzForm_mul_eq_zero {X : 𝕄}
    (hX : X ∈ (restrictedLorentzGroup ι).linearLieAlgebra) :
    Xᵀ * lorentzForm ι + lorentzForm ι * X = 0 := by
  have h : Xᵀ * lorentzForm ι = lorentzForm ι * (-X) := by
    refine (mul_eq_mul_iff_forall_exp_smul_mul_eq_mul_exp_smul (𝕜 := ℝ)).2 fun t ↦ ?_
    have h1 := mem_unitaryGroupOf_lorentzForm.1 (Subgroup.ambientConnectedComponentOfOne_le _
      (Subgroup.mem_linearLieAlgebra_iff.1 hX t))
    rw [expUnit_coe] at h1
    rw [← transpose_smul, exp_transpose, smul_neg]
    nth_rw 2 [← h1]
    rw [mul_assoc, Matrix.exp_mul_exp_neg, mul_one]
  rw [h, mul_neg, neg_add_cancel]

/-- The exponentials `exp (t Y)` lie in `SO₀(n, 1)`. -/
theorem boost_mem_linearLieAlgebra : boost ι ∈ (restrictedLorentzGroup ι).linearLieAlgebra := by
  have hO (t : ℝ) : expUnit (t • boost ι) ∈ unitaryGroupOf (lorentzForm ι) := by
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
    rw [mem_unitaryGroupOf_lorentzForm, expUnit_coe, ← exp_transpose, transpose_smul, h1,
      mul_assoc, smul_neg, Matrix.exp_neg_mul_exp, mul_one]
  exact Subgroup.mem_linearLieAlgebra_iff.2
    (Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
      (continuous_expUnit.comp (continuous_id.smul continuous_const)) hO (x₀ := 0) (by simp))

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
    (restrictedLorentzGroup ι).IsMaximalAbelianSymmetric (Submodule.span ℝ {boost ι}) := by
  refine .mk (fun H hH ↦ ?_) (fun H hH ↦ ?_) (fun H hH H' hH' ↦ ?_) fun Z hZ hs hc ↦ ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hH
    exact (isSymm_diagonal _).smul c
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hH
    exact Subgroup.smul_mem_linearLieAlgebra c boost_mem_linearLieAlgebra
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hH
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hH'
    exact ((Commute.refl _).smul_left c).smul_right c'
  · obtain ⟨A, a, b, rfl⟩ := commute_boost_iff.1 (hc _ (Submodule.mem_span_singleton_self _))
    have h := transpose_mul_lorentzForm_add_lorentzForm_mul_eq_zero hZ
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
    (restrictedLorentzGroup ι).IsRegularElement (Submodule.span ℝ {boost ι}) (boost ι) where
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
  · simp_rw [← map_inv, coe_rotation, coe_specialOrthogonalGroup_inv]
    exact continuous_subtypeVal.matrix_transpose.matrix_fromBlocks continuous_const
      continuous_const continuous_const

theorem rotation_mem (A : specialOrthogonalGroup ι ℝ) :
    rotation ι A ∈ restrictedLorentzGroup ι := by
  refine Subgroup.mem_ambientConnectedComponentOfOne_of_continuous continuous_rotation
    (fun B ↦ ?_) (map_one _) A
  have hB : (B : Matrix ι ι ℝ)ᵀ * B = 1 := (mem_orthogonalGroup_iff' _ _).1 B.property.1
  rw [mem_unitaryGroupOf_lorentzForm, coe_rotation, lorentzForm,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [hB]

/-- For `g ∈ O(n, 1)` the vector `g (0, 1, -1)`, of square length `-2`, has distinct isotropic
coordinates. -/
private theorem isotropic_sub_ne_zero {g : GL (ι ⊕ Fin 2) ℝ}
    (hg : g ∈ unitaryGroupOf (lorentzForm ι)) :
    ((g : 𝕄) (.inr 0) (.inr 0) - (g : 𝕄) (.inr 0) (.inr 1)) -
      ((g : 𝕄) (.inr 1) (.inr 0) - (g : 𝕄) (.inr 1) (.inr 1)) ≠ 0 := by
  intro h0
  have h (i j : Fin 2) : (_ : ℝ) = lorentzForm ι (.inr i) (.inr j) :=
    (transpose_mul_lorentzForm_mul_apply (g : 𝕄) (.inr i) (.inr j)).symm.trans
      (congrFun (congrFun (mem_unitaryGroupOf_lorentzForm.1 hg) (.inr i)) (.inr j))
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [lorentzForm_inr_inr, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
    at h00 h01 h10 h11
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
    (h0 : ∀ g ∈ unitaryGroupOf (lorentzForm ι), f g ≠ 0) (h1 : 0 < f 1) {g : GL (ι ⊕ Fin 2) ℝ}
    (hg : g ∈ restrictedLorentzGroup ι) : 0 < f g := by
  by_contra hle
  obtain ⟨x, hx, hx0⟩ :=
    (unitaryGroupOf (lorentzForm ι)).isPreconnected_ambientConnectedComponentOfOne
    |>.intermediate_value hg (one_mem _) hf.continuousOn ⟨not_lt.1 hle, h1.le⟩
  exact h0 x (Subgroup.ambientConnectedComponentOfOne_le _ hx) hx0

/-- The elements of `SO₀(n, 1)` have determinant `1`. -/
theorem det_eq_one_of_mem {g : GL (ι ⊕ Fin 2) ℝ} (hg : g ∈ restrictedLorentzGroup ι) :
    (g : 𝕄).det = 1 := by
  have hpos : 0 < (g : 𝕄).det :=
    pos_of_mem (f := fun g ↦ (g : 𝕄).det) Units.continuous_val.matrix_det
      (fun g _ ↦ ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero) (by simp) hg
  have h := Unitary.star_mul_self_of_mem (det_mem_unitary_of_mem_unitaryGroupOf
    (IsUnit.of_mul_eq_one _ (lorentzForm_mul_self ι))
    (Subgroup.ambientConnectedComponentOfOne_le _ hg))
  rw [star_trivial] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right (by linarith)

/-- **`M = SO(n - 1)`** for `SO₀(n, 1)`. -/
theorem range_rotation :
    (rotation ι).range = (restrictedLorentzGroup ι).orthogonalCentralizer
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
      have h := congrFun (congrFun (mem_unitaryGroupOf_lorentzForm.1 hO) (.inr 0)) (.inr 1)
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
    fin_cases i <;> fin_cases j
    · simp [vecMul]
    · simp only [dotProduct_add, add_dotProduct, dotProduct_comm w v, neg_add_rev, Fin.zero_eta,
        Fin.isValue, Fin.mk_one, of_apply, cons_val', cons_val_one, cons_val_fin_one, cons_val_zero,
        cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.symm_of, zero_vecMul, empty_mul,
        coe_rowEquiv, row_of, vecMul_cons, head_cons, one_smul, tail_cons, smul_cons, smul_eq_mul,
        mul_zero, mul_one, smul_empty, empty_vecMul, add_zero, add_cons, empty_add_empty, zero_smul,
        zero_add, Matrix.add_apply, vecMul, neg_dotProduct, Pi.zero_apply]
      ring
    · simp [vecMul]
    · simp [vecMul]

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

private theorem horospherical_mem_unitaryGroupOf (v : Multiplicative (ι → ℝ)) :
    horospherical ι v ∈ unitaryGroupOf (lorentzForm ι) := by
  rw [mem_unitaryGroupOf_lorentzForm, coe_horospherical]
  ext i j
  rw [transpose_mul_lorentzForm_mul_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp [horosphericalMatrix, lorentzForm, Matrix.one_apply, eq_comm]
  · fin_cases j <;> simp [horosphericalMatrix, lorentzForm, Matrix.one_apply]
  · fin_cases i <;> simp [horosphericalMatrix, lorentzForm, Matrix.one_apply]
  · fin_cases i <;> fin_cases j
    · simp [horosphericalMatrix, lorentzForm, dotProduct]
    · simp [horosphericalMatrix, lorentzForm, dotProduct]
    · simp [horosphericalMatrix, lorentzForm, dotProduct]
    · simp only [horosphericalMatrix, lorentzForm, dotProduct, Fin.isValue, Fin.mk_one,
        fromBlocks_apply₁₂, fromBlocks_apply₂₂, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, one_mul, mul_one]
      ring

theorem horospherical_mem (v : Multiplicative (ι → ℝ)) :
    horospherical ι v ∈ restrictedLorentzGroup ι := by
  have hc : Continuous fun v : ι → ℝ ↦ horospherical ι (.ofAdd v) := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · simpa only [Function.comp_def, coe_horospherical, toAdd_ofAdd] using
        continuous_horosphericalMatrix
    · simp_rw [← map_inv, ← ofAdd_neg, coe_horospherical, toAdd_ofAdd]
      exact continuous_horosphericalMatrix.comp continuous_neg
  exact Subgroup.mem_ambientConnectedComponentOfOne_of_continuous hc
    (fun _ ↦ horospherical_mem_unitaryGroupOf _) (x₀ := 0) (by rw [ofAdd_zero, map_one]) v.toAdd

/-- An element of `O(n, 1)` that is block unipotent for the grading by `Y` is `horospherical v`,
with `v` its last column. -/
private theorem exists_horospherical_eq {u : GL (ι ⊕ Fin 2) ℝ}
    (hu : u ∈ unitaryGroupOf (lorentzForm ι))
    (h : ∀ i j, weight ι i ≤ weight ι j → (u : 𝕄) i j = (1 : 𝕄) i j) :
    ∃ v, horospherical ι v = u := by
  have hO := mem_unitaryGroupOf_lorentzForm.1 hu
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
      Finset.mem_univ, ite_true, add_zero, mul_one, lorentzForm_inl_inr] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hc : (u : 𝕄) (.inr 0) (.inr 1) =
      -((fun i ↦ (u : 𝕄) (.inl i) (.inr 1)) ⬝ᵥ
        fun i ↦ (u : 𝕄) (.inl i) (.inr 1)) / 2 := by
    have h1 := congrFun (congrFun hO (.inr 1)) (.inr 1)
    rw [transpose_mul_lorentzForm_mul_apply, h22, one_mul, mul_one, lorentzForm_inr_inr] at h1
    simp only [of_apply, cons_val_one, cons_val_fin_one] at h1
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
    (horospherical ι).range = (restrictedLorentzGroup ι).dynamicUnipotent (boost ι) := by
  ext u
  rw [boost, Subgroup.mem_dynamicUnipotent_diagonal_iff]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨horospherical_mem v, fun i j hij ↦ ?_⟩
    rw [coe_horospherical, horosphericalMatrix, ← fromBlocks_one]
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · fin_cases j <;> simp_all [weight, (zero_lt_one' ℝ).not_ge]
    · fin_cases i <;> simp_all [weight, (zero_lt_one' ℝ).not_ge]
    · fin_cases i <;> fin_cases j <;> simp_all [weight, (zero_lt_one' ℝ).not_ge]
  · rintro ⟨hu, h⟩
    exact exists_horospherical_eq (Subgroup.ambientConnectedComponentOfOne_le _ hu) h

/-! ### The minimal parabolic subgroup -/

/-- **The minimal parabolic subgroup of `SO₀(n, 1)`** consists of the products
`diag(A, 1, 1) * exp (t Y) * horospherical v` with `A ∈ SO(n - 1)`, `t ∈ ℝ` and `v ∈ ℝ^(n - 1)`. -/
theorem mem_minimalParabolic_iff {g : GL (ι ⊕ Fin 2) ℝ} :
    g ∈ (restrictedLorentzGroup ι).minimalParabolic (Submodule.span ℝ {boost ι}) (boost ι) ↔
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
theorem exists_mul_eq {g : GL (ι ⊕ Fin 2) ℝ} (hg : g ∈ restrictedLorentzGroup ι) :
    ∃ k ∈ restrictedLorentzGroup ι ⊓ unitarySubgroup (GL (ι ⊕ Fin 2) ℝ), ∃ A, ∃ t : ℝ, ∃ v,
      k * (rotation ι A * expUnit (t • boost ι) * horospherical ι v) = g := by
  obtain ⟨k, hk, p, hp, rfl⟩ := isMaximalAbelianSymmetric_span_boost.exists_mul_eq
    isClosed_restrictedLorentzGroup (fun _ h ↦ star_mem_restrictedLorentzGroup h) inferInstance
    isRegularElement_boost hg
  obtain ⟨A, t, v, rfl⟩ := mem_minimalParabolic_iff.1 hp
  exact ⟨k, hk, A, t, v, rfl⟩

end TauCeti.Examples.Lorentz
