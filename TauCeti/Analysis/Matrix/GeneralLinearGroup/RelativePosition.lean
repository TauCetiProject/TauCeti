/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Dynamic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Fintype.Sort
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Limits of a one-parameter group on the flag variety of a symmetric matrix

Let `X` be a symmetric real matrix and `Q` its dynamic parabolic subgroup in `GL m ℝ`, the block
upper triangular group in an eigenbasis of `X`. This file describes the limit points of the family
`exp (-t X) * g * Q` in `GL m ℝ ⧸ Q` as `t → ∞`: if `w * Q` is one and `w⁻¹ * X * w` is symmetric,
for instance for orthogonal `w`, then `w⁻¹ * X * w` commutes with `X`.

The input is the Bruhat decomposition of `GL m ℝ`, which gives `g = q * s * q'` with `q, q' ∈ Q` and
`s⁻¹ * X * s` commuting with `X`: take for `s` a permutation matrix of the eigenbasis. The factor
`exp (-t X) * q * exp (t X)` converges to a matrix commuting with `X`, and
`exp (-t X) * s ∈ s * Q`.

Symmetry of `w⁻¹ * X * w` is needed: for `X = diag(1, 0)`, `g = 1` and `w = 1 + E₁₂ ∈ Q`, the family
is constant and equal to `w * Q`, but `w⁻¹ * X * w = E₁₁ + E₁₂` does not commute with `X`.

## Main results

* `Matrix.GeneralLinearGroup.exists_mul_mul_eq_and_commute_conj_diagonal`: the decomposition
  `g = q * s * q'`, for every real diagonalizable `X`; `Matrix.IsSymm.exists_mul_mul_eq_and_commute`
  is the case of a symmetric `X`.
* `Matrix.IsSymm.commute_of_forall_expUnit_mem_dynamicParabolic`: a symmetric matrix whose
  exponential line lies in `Q` commutes with `X`.
* `Matrix.IsSymm.commute_inv_mul_mul_of_tendsto`: the statement on limit points.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §4.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Subgroup Filter Topology

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The Bruhat decomposition relative to a diagonalizable matrix.** For a real matrix
`X = O * diagonal d * O⁻¹` with dynamic parabolic subgroup `Q` in `GL m ℝ`, every `g` is
`q * s * q'` with `q, q' ∈ Q` and `s⁻¹ * X * s` commuting with `X`. -/
theorem Matrix.GeneralLinearGroup.exists_mul_mul_eq_and_commute_conj_diagonal (O : GL m ℝ)
    (d : m → ℝ) (g : GL m ℝ) :
    ∃ q ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic
        (O * diagonal d * ((O⁻¹ : GL m ℝ) : Matrix m m ℝ)),
      ∃ q' ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic
          (O * diagonal d * ((O⁻¹ : GL m ℝ) : Matrix m m ℝ)),
        ∃ s : GL m ℝ, q * s * q' = g ∧
          Commute (((s⁻¹ : GL m ℝ) : Matrix m m ℝ) *
            (O * diagonal d * ((O⁻¹ : GL m ℝ) : Matrix m m ℝ)) * s)
            (O * diagonal d * ((O⁻¹ : GL m ℝ) : Matrix m m ℝ)) := by
  -- Order the eigenbasis by decreasing eigenvalue.
  obtain ⟨e, he⟩ := Fintype.exists_equiv_fin_antitone_comp_symm d
  have hd {i j : m} (h : d i < d j) : e j < e i :=
    he.reflect_lt (a := e i) (b := e j) (by simpa using h)
  let R := (e.reindexGL ℝ).symm
  obtain ⟨τ, hτ⟩ := TauCeti.exists_mem_doubleCoset_permutationGL (e.reindexGL ℝ (O⁻¹ * g * O))
  obtain ⟨b, hb, b', hb', hbb⟩ := DoubleCoset.mem_doubleCoset.1 hτ
  have hQ {c : GL (Fin (Fintype.card m)) ℝ}
      (hc : c ∈ TauCeti.upperTriangularGroup (Fin (Fintype.card m)) ℝ) :
      O * R c * O⁻¹ ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic
        (O * diagonal d * ((O⁻¹ : GL m ℝ) : Matrix m m ℝ)) := by
    refine mem_dynamicParabolic_units_conj_diagonal_iff.2 ⟨Subgroup.mem_top _, fun i j hij ↦ ?_⟩
    rw [← Units.val_mul, ← Units.val_mul, show O⁻¹ * (O * R c * O⁻¹) * O = R c by group]
    simpa [R] using TauCeti.UpperTriangularGroup.mem_iff.1 hc (hd hij)
  refine ⟨_, hQ hb, _, hQ hb', O * R (TauCeti.permutationGL τ) * O⁻¹, ?_, ?_⟩
  · have h1 : R b * R (TauCeti.permutationGL τ) * R b' = O⁻¹ * g * O := by
      rw [← map_mul, ← map_mul, ← hbb]
      exact (e.reindexGL ℝ).symm_apply_apply _
    calc _ = O * (R b * R (TauCeti.permutationGL τ) * R b') * O⁻¹ := by group
      _ = g := by rw [h1]; group
  · -- In the eigenbasis `s⁻¹ * X * s` is diagonal.
    have hR : diagonal d * (R (TauCeti.permutationGL τ) : Matrix m m ℝ) =
        R (TauCeti.permutationGL τ) * diagonal (d ∘ e.symm ∘ τ ∘ e) := by
      have h := congrArg (fun A ↦ A.submatrix e e)
        (diagonal_mul_permMatrix τ⁻¹ (d ∘ e.symm))
      rw [← TauCeti.permutationGL_coe] at h
      simp only [← submatrix_mul_equiv _ _ _ e, submatrix_diagonal_equiv] at h
      simpa [R, Function.comp_def] using h
    have hs : (((O * R (TauCeti.permutationGL τ) * O⁻¹)⁻¹ : GL m ℝ) : Matrix m m ℝ) *
        (O * diagonal d * ((O⁻¹ : GL m ℝ) : Matrix m m ℝ)) *
          ((O * R (TauCeti.permutationGL τ) * O⁻¹ : GL m ℝ) : Matrix m m ℝ) =
        O * diagonal (d ∘ e.symm ∘ τ ∘ e) * ((O⁻¹ : GL m ℝ) : Matrix m m ℝ) := by
      rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul]
      simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc (diagonal d), hR, mul_assoc]
    rw [hs]
    simpa only [innerAut_apply] using (Matrix.commute_diagonal _ _).map (innerAut O)

namespace Matrix.IsSymm

/-- **The Bruhat decomposition relative to a symmetric matrix.** For a symmetric real matrix `X`
with dynamic parabolic subgroup `Q` in `GL m ℝ`, every `g` is `q * s * q'` with `q, q' ∈ Q` and
`s⁻¹ * X * s` commuting with `X`. -/
theorem exists_mul_mul_eq_and_commute {X : Matrix m m ℝ} (hX : X.IsSymm) (g : GL m ℝ) :
    ∃ q ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic X,
      ∃ q' ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic X, ∃ s : GL m ℝ, q * s * q' = g ∧
        Commute (((s⁻¹ : GL m ℝ) : Matrix m m ℝ) * X * s) X := by
  obtain ⟨O, d, -, rfl⟩ := hX.exists_orthogonal_diagonal
  exact exists_mul_mul_eq_and_commute_conj_diagonal O d g

/-- If `X` and `W` are symmetric real matrices and every `exp (r W)` lies in the dynamic parabolic
subgroup of `X`, then `W` commutes with `X`. -/
theorem commute_of_forall_expUnit_mem_dynamicParabolic {X W : Matrix m m ℝ} (hX : X.IsSymm)
    (hW : W.IsSymm)
    (h : ∀ r : ℝ, TauCeti.expUnit (r • W) ∈ (⊤ : Subgroup (GL m ℝ)).dynamicParabolic X) :
    Commute W X := by
  -- `exp (r W)` is symmetric, so it lies in the Levi subgroup.
  refine (TauCeti.forall_commute_exp_smul_iff.1 fun r ↦ ?_).symm
  have h1 : TauCeti.expUnit (r • W) ∈ (⊤ : Subgroup (GL m ℝ)).dynamicLevi X := by
    rw [← dynamicParabolic_inf_map_inverseTranspose (fun _ _ ↦ mem_top _) hX]
    refine mem_inf.2 ⟨h r, mem_map.2
      ⟨(TauCeti.expUnit (r • W))⁻¹, inv_mem (h r), inverseTranspose_inv_eq_iff_isSymm.2 ?_⟩⟩
    rw [TauCeti.expUnit_coe]
    exact (hW.smul r).exp
  have h2 := (mem_dynamicLevi.1 h1).2
  rw [TauCeti.expUnit_coe] at h2
  exact h2.symm

/-- **Limit points of a one-parameter group on the flag variety.** Let `X` be a symmetric real
matrix with dynamic parabolic subgroup `Q` in `GL m ℝ`, and let `k i` tend to `w` along a filter
along which `t i → ∞`, where `w⁻¹ * X * w` is symmetric, for instance because `w` is orthogonal. If
`exp (-t i X) * g` eventually lies in `k i * Q`, then `w⁻¹ * X * w` commutes with `X`. -/
theorem commute_inv_mul_mul_of_tendsto {X : Matrix m m ℝ} (hX : X.IsSymm) {ι : Type*}
    {l : Filter ι} [l.NeBot] {t : ι → ℝ} (ht : Tendsto t l atTop) {g w : GL m ℝ} {k : ι → GL m ℝ}
    (hk : Tendsto k l (𝓝 w)) (hw : (((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * X * w).IsSymm)
    (hg : ∀ᶠ i in l, (k i)⁻¹ * (TauCeti.expUnit ((-t i) • X) * g) ∈
      (⊤ : Subgroup (GL m ℝ)).dynamicParabolic X) :
    Commute (((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * X * w) X := by
  set Q := (⊤ : Subgroup (GL m ℝ)).dynamicParabolic X
  obtain ⟨q, hq, q', hq', s, rfl, hs⟩ := hX.exists_mul_mul_eq_and_commute g
  obtain ⟨⟨a, u⟩, ⟨ha, hu, rfl⟩, -⟩ := existsUnique_dynamicLevi_mul_dynamicUnipotent
    isClosed_univ hX (exists_mem_top_eq_exp_mul_mul_exp X) hq
  -- The conjugates of `q = a * u` by `exp (t X)` tend to its Levi factor `a`.
  let c (i : ι) : GL m ℝ :=
    TauCeti.expUnit ((-t i) • X) * (a * u) * (TauCeti.expUnit ((-t i) • X))⁻¹
  have hc : Tendsto c l (𝓝 a) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
    refine ((tendsto_dynamicLevi_mul_dynamicUnipotent ha hu).comp ht).congr fun i ↦ ?_
    simp only [c, Function.comp_apply, Units.val_mul, ← TauCeti.expUnit_neg, TauCeti.expUnit_coe,
      neg_smul, neg_neg]
  -- `s⁻¹ * exp (-t X) * s` commutes with `X`, so `exp (-t X) * g ∈ c * s * Q`.
  have hsQ (r : ℝ) : s⁻¹ * TauCeti.expUnit (r • X) * s ∈ Q := by
    refine dynamicLevi_le_dynamicParabolic _ _ (mem_dynamicLevi.2 ⟨mem_top _, ?_⟩)
    rw [← TauCeti.expUnit_units_conj', TauCeti.expUnit_coe, mul_smul_comm, smul_mul_assoc]
    exact (hs.smul_left r).exp_left
  have hkc : ∀ᶠ i in l, (k i)⁻¹ * c i * s ∈ Q := by
    filter_upwards [hg] with i hi
    have h := mul_mem (mul_mem hi (inv_mem hq')) (inv_mem (hsQ (-t i)))
    convert h using 1
    simp only [c]
    group
  have hQc : IsClosed (Q : Set (GL m ℝ)) := isClosed_dynamicParabolic isClosed_univ hX
  have hlim : w⁻¹ * a * s ∈ Q :=
    hQc.mem_of_tendsto ((hk.inv.mul hc).mul tendsto_const_nhds) hkc
  -- So every `exp (r w⁻¹ X w)` lies in `Q`. As it is symmetric, it commutes with `X`.
  have hWQ (r : ℝ) : w⁻¹ * TauCeti.expUnit (r • X) * w ∈ Q := by
    have haX : a⁻¹ * TauCeti.expUnit (r • X) * a = TauCeti.expUnit (r • X) := by
      have h : Commute a (TauCeti.expUnit (r • X)) := Units.ext (by
        simpa only [Units.val_mul, TauCeti.expUnit_coe] using
          ((mem_dynamicLevi.1 ha).2.smul_right r).exp_right.eq)
      rw [mul_assoc, ← h.eq, inv_mul_cancel_left]
    have h := mul_mem (mul_mem hlim (hsQ r)) (inv_mem hlim)
    convert h using 1
    calc w⁻¹ * TauCeti.expUnit (r • X) * w
        = w⁻¹ * a * (a⁻¹ * TauCeti.expUnit (r • X) * a) * (w⁻¹ * a)⁻¹ := by group
      _ = _ := by rw [haX]; group
  set W := ((w⁻¹ : GL m ℝ) : Matrix m m ℝ) * X * w
  have hWe (r : ℝ) : TauCeti.expUnit (r • W) = w⁻¹ * TauCeti.expUnit (r • X) * w := by
    rw [← TauCeti.expUnit_units_conj', mul_smul_comm, smul_mul_assoc]
  exact hX.commute_of_forall_expUnit_mem_dynamicParabolic hw fun r ↦ hWe r ▸ hWQ r

end Matrix.IsSymm
