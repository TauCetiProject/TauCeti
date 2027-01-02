/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.Algebra.Units.Real
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.Triangular
import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Algebra.Order.Ring.MulGrowth
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.LinearAlgebra.Matrix.Antitranspose
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.LLL
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Compact.Powers

/-!
# Standard Siegel domains in `GLₙ(ℝ)`

Every `g` in `GLₙ(ℝ)` has a unique Iwasawa decomposition `g = v * a * k`, with `v` upper
unitriangular, `a` positive diagonal and `k` orthogonal. The standard Siegel domain `Σₙ(u, t)`
consists of the `g` for which the entries of `v` above the diagonal are at most `u` in absolute
value and the ratios `aᵢ / aᵢ₊₁` are at least `t`. For `n = 2` and determinant one these are the
matrices taking `i` to the points `x + iy` of the upper half plane with `|x| ≤ u` and `y ≥ t`.

**Reduction theory for `GLₙ(ℝ)`** says that `GLₙ(ℝ) = GLₙ(ℤ) · Σₙ(u, t)` as soon as `u ≥ 1 / 2` and
`t ≤ 1 / √2`: a Siegel domain meets every orbit of `GLₙ(ℤ)`. It is the reduction of positive
definite forms read in the group. The antitranspose, the reflection of a matrix in its
antidiagonal, reverses products and preserves upper unitriangular, positive diagonal and orthogonal
matrices. Applied to an integral change of variables that reduces the form of the antitranspose of
`g`, it moves `g` itself into the Siegel domain by a matrix in `GLₙ(ℤ)` acting on the left.

## Main declarations

* `TauCeti.RealSiegel.standardDomain`: the standard Siegel domain `Σₙ(u, t)`.
* `TauCeti.RealSiegel.mem_standardDomain_iff_of_eq`: membership is read off from any Iwasawa
  decomposition.
* `TauCeti.RealSiegel.mul_mem_standardDomain_iff`: invariance under right translation by orthogonal
  matrices.
* `TauCeti.RealSiegel.mul_mem_standardDomain_iff_of_mem_posRealSubgroup`: invariance under scaling.
* `TauCeti.RealSiegel.diagonal_mul_mem_standardDomain_iff`: invariance under left translation by
  diagonal matrices with entries `±1`.
* `TauCeti.RealSiegel.isClosed_standardDomain`: Siegel domains are closed.
* `TauCeti.RealSiegel.exists_isCompact_iwasawa_factors`: for `g = v * a * k` in
  `Σₙ(u, t)` with `t > 0`, the factor `k` and the conjugates `a⁻ᵉ * v * aᵉ` with `e ≤ N` stay in a
  compact subset of `GLₙ(ℝ)`.
* `TauCeti.RealSiegel.exists_isCompact_diagonal_mul`: the elements of `Σₙ(u, t)` with `t > 0` are
  positive diagonal matrices times elements of a fixed compact set.
* `TauCeti.RealSiegel.exists_map_mul_mem_standardDomain`: every orbit of `GLₙ(ℤ)` meets
  `Σₙ(1 / 2, 1 / √2)`.
* `TauCeti.RealSiegel.range_map_mul_standardDomain`: `GLₙ(ℝ) = GLₙ(ℤ) · Σₙ(u, t)`.

## References

* V. Platonov, A. Rapinchuk, I. Rapinchuk, *Algebraic Groups and Number Theory*, volume 1, second
  edition, Cambridge University Press, 2023, Section 4.2 (reduction in `GLₙ(ℝ)`).
* A. Borel, *Introduction aux groupes arithmétiques*, Hermann, 1969, Section 1.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti.RealSiegel

variable {n : ℕ} {u u' t t' : ℝ} {g : GL (Fin n) ℝ}

/-- The **standard Siegel domain** `Σₙ(u, t)` in `GLₙ(ℝ)`: the matrices `v * diagonal a * k` with
`v` upper unitriangular, `a` positive and `k` orthogonal, such that `|vᵢⱼ| ≤ u` for `i < j` and
`t ≤ aᵢ / aᵢ₊₁`. -/
def standardDomain (n : ℕ) (u t : ℝ) : Set (GL (Fin n) ℝ) :=
  {g | ∃ (v : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Matrix (Fin n) (Fin n) ℝ),
    v.IsUpperUnitriangular ∧ (∀ i, 0 < a i) ∧ k ∈ orthogonalGroup (Fin n) ℝ ∧
      (∀ i j, i < j → |v i j| ≤ u) ∧ (∀ i j, i ⋖ j → t ≤ a i / a j) ∧
        (g : Matrix (Fin n) (Fin n) ℝ) = v * diagonal a * k}

theorem mem_standardDomain_iff : g ∈ standardDomain n u t ↔
    ∃ (v : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (k : Matrix (Fin n) (Fin n) ℝ),
      v.IsUpperUnitriangular ∧ (∀ i, 0 < a i) ∧ k ∈ orthogonalGroup (Fin n) ℝ ∧
        (∀ i j, i < j → |v i j| ≤ u) ∧ (∀ i j, i ⋖ j → t ≤ a i / a j) ∧
          (g : Matrix (Fin n) (Fin n) ℝ) = v * diagonal a * k :=
  Iff.rfl

/-- Siegel domains grow with the bound `u` and shrink with the bound `t`. -/
theorem standardDomain_subset_standardDomain (hu : u ≤ u') (ht : t' ≤ t) :
    standardDomain n u t ⊆ standardDomain n u' t' := by
  rintro g ⟨v, a, k, hv, ha, hk, hvu, hat, hg⟩
  exact ⟨v, a, k, hv, ha, hk, fun i j hij ↦ (hvu i j hij).trans hu,
    fun i j hij ↦ ht.trans (hat i j hij), hg⟩

/-- The identity lies in the Siegel domain `Σₙ(u, t)` for `0 ≤ u` and `t ≤ 1`. -/
theorem one_mem_standardDomain (hu : 0 ≤ u) (ht : t ≤ 1) : 1 ∈ standardDomain n u t :=
  ⟨1, 1, 1, isUpperUnitriangular_one, fun _ ↦ one_pos, one_mem _,
    fun i j hij ↦ by simpa [one_apply_ne hij.ne] using hu, fun _ _ _ ↦ by simpa using ht, by simp⟩

/-- Membership in a Siegel domain can be read off from any Iwasawa decomposition. -/
theorem mem_standardDomain_iff_of_eq {v k : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    (hv : v.IsUpperUnitriangular) (ha : ∀ i, 0 < a i) (hk : k ∈ orthogonalGroup (Fin n) ℝ)
    (hg : (g : Matrix (Fin n) (Fin n) ℝ) = v * diagonal a * k) :
    g ∈ standardDomain n u t ↔
      (∀ i j, i < j → |v i j| ≤ u) ∧ ∀ i j, i ⋖ j → t ≤ a i / a j := by
  refine ⟨fun ⟨v', a', k', hv', ha', hk', hvu, hat, hg'⟩ ↦ ?_,
    fun h ↦ ⟨v, a, k, hv, ha, hk, h.1, h.2, hg⟩⟩
  obtain ⟨rfl, rfl, -⟩ := GeneralLinearGroup.eq_and_eq_and_eq_of_mul_diagonal_mul_eq
    hv hv' ha ha' hk hk' (by simpa only [RCLike.ofReal_real_eq_id, id] using hg.symm.trans hg')
  exact ⟨hvu, hat⟩

/-- A Siegel domain is invariant under right translation by orthogonal matrices. -/
theorem mul_mem_standardDomain_iff {k : GL (Fin n) ℝ}
    (hk : (k : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ) :
    g * k ∈ standardDomain n u t ↔ g ∈ standardDomain n u t := by
  obtain ⟨v, a, l, hv, ha, hl, hg⟩ := g.exists_eq_mul_diagonal_mul
  simp only [RCLike.ofReal_real_eq_id, id] at hg
  rw [mem_standardDomain_iff_of_eq hv ha hl hg, mem_standardDomain_iff_of_eq hv ha (mul_mem hl hk)
    (by rw [Units.val_mul, hg, Matrix.mul_assoc])]

/-- Siegel domains are invariant under scaling by positive real numbers. -/
theorem mul_mem_standardDomain_iff_of_mem_posRealSubgroup {z : GL (Fin n) ℝ}
    (hz : z ∈ Units.posRealSubgroup (Matrix (Fin n) (Fin n) ℝ)) :
    z * g ∈ standardDomain n u t ↔ g ∈ standardDomain n u t := by
  obtain ⟨r, hr, hrz⟩ := Units.mem_posRealSubgroup_iff_exists_algebraMap_eq.1 hz
  obtain ⟨v, a, k, hv, ha, hk, hg⟩ := g.exists_eq_mul_diagonal_mul
  simp only [RCLike.ofReal_real_eq_id, id] at hg
  rw [mem_standardDomain_iff_of_eq hv ha hk hg, mem_standardDomain_iff_of_eq (a := r • a) hv
    (fun i ↦ mul_pos hr (ha i)) hk
    (by rw [Units.val_mul, hg, ← hrz, Algebra.algebraMap_eq_smul_one, diagonal_smul]; simp)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hr.ne']

/-- A Siegel domain is invariant under left translation by diagonal matrices with entries `±1`. -/
theorem diagonal_mul_mem_standardDomain_iff {s : Fin n → ℝˣ} (hs : ∀ i, |(s i : ℝ)| = 1) :
    GeneralLinearGroup.diagonal s * g ∈ standardDomain n u t ↔ g ∈ standardDomain n u t := by
  obtain ⟨v, a, k, hv, ha, hk, hg⟩ := g.exists_eq_mul_diagonal_mul
  simp only [RCLike.ofReal_real_eq_id, id] at hg
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i ↦ (s i : ℝ)
  have hs' (i) : (s i : ℝ) * s i = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  have hD : D * D = 1 := by simp [D, diagonal_mul_diagonal, hs']
  have hv' : (D * v * D).IsUpperUnitriangular := hv.diagonal_mul_mul_diagonal hs'
  have hk' : D * k ∈ orthogonalGroup (Fin n) ℝ :=
    mul_mem (by rw [mem_orthogonalGroup_iff]; simpa [D] using hD) hk
  rw [mem_standardDomain_iff_of_eq hv ha hk hg, mem_standardDomain_iff_of_eq hv' ha hk' ?_]
  · simp [D, abs_mul, hs]
  · rw [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, hg]
    have hc : D * diagonal a = diagonal a * D := by simp [D, mul_comm]
    calc D * (v * diagonal a * k) = D * v * (D * D) * diagonal a * k := by
          simp [hD, Matrix.mul_assoc]
      _ = D * v * D * (D * diagonal a) * k := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc]; simp only [Matrix.mul_assoc]

/-- Siegel domains are closed. -/
theorem isClosed_standardDomain (n : ℕ) (u t : ℝ) : IsClosed (standardDomain n u t) := by
  -- The Iwasawa factors of `g⁻¹` are continuous functions of `g`, and the bounds are closed
  -- conditions on them.
  let F (g : GL (Fin n) ℝ) := (iwasawaHomeomorph ℝ n).symm g⁻¹
  have hF : Continuous F := (iwasawaHomeomorph ℝ n).symm.continuous.comp continuous_inv
  let v (g : GL (Fin n) ℝ) : GL (Fin n) ℝ := (F g).2.2⁻¹
  let a (g : GL (Fin n) ℝ) : GL (Fin n) ℝ := (F g).2.1⁻¹
  have hv : Continuous v := by fun_prop
  have ha : Continuous a := by fun_prop
  have ha_mem (g) : a g ∈ posDiagonalSubgroup (Fin n) ℝ := inv_mem (F g).2.1.property
  have ha₀ (g i) : 0 < a g i i := apply_diag_pos_of_mem_posDiagonalSubgroup (ha_mem g) i
  have h : standardDomain n u t = {g | (∀ i j, i < j → |v g i j| ≤ u) ∧
      ∀ i j, i ⋖ j → t ≤ a g i i / a g j j} := by
    ext g
    refine mem_standardDomain_iff_of_eq (k := ((F g).1⁻¹ : GL (Fin n) ℝ)) ?_ (ha₀ g) ?_ ?_
    · exact UpperUnitriangularGroup.mem_iff.1 (inv_mem (F g).2.2.property)
    · exact mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (inv_mem (F g).1.property)
    · have h_inv : ((F g).1 * (F g).2.1 * (F g).2.2 : GL (Fin n) ℝ) = g⁻¹ := by
        simpa only [iwasawaHomeomorph_apply, Algebra.algebraMap_self, GeneralLinearGroup.map_id,
          MonoidHom.id_apply] using (iwasawaHomeomorph ℝ n).apply_symm_apply g⁻¹
      have hg : g = v g * a g * ((F g).1 : GL (Fin n) ℝ)⁻¹ :=
        calc g = ((F g).1 * (F g).2.1 * (F g).2.2 : GL (Fin n) ℝ)⁻¹ := by rw [h_inv, inv_inv]
          _ = _ := by simp only [v, a, _root_.mul_inv_rev, mul_assoc]
      rw [← coe_eq_diagonal_of_mem_posDiagonalSubgroup (ha_mem g), ← Units.val_mul, ← Units.val_mul,
        ← hg]
  simp only [h, Set.ofPred_and, Set.ofPred_forall]
  refine .inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_)
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_)
  · exact isClosed_le (by fun_prop) continuous_const
  · exact isClosed_le continuous_const (.div (by fun_prop) (by fun_prop) fun g ↦ (ha₀ g j).ne')

/-- For `n ≤ 1` every standard Siegel domain is the whole group, whatever the bounds. In rank one
this includes the negative scalars, through the orthogonal factor `-1`. -/
theorem standardDomain_eq_univ [Subsingleton (Fin n)] (u t : ℝ) :
    standardDomain n u t = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨v, a, k, hv, ha, hk, hg⟩ := g.exists_eq_mul_diagonal_mul
  simp only [RCLike.ofReal_real_eq_id, id] at hg
  exact ⟨v, a, k, hv, ha, hk, fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim,
    fun i j hij ↦ (hij.lt.ne (Subsingleton.elim i j)).elim, hg⟩

/-- **Conjugation by the torus part is bounded on a Siegel domain.** For every `N` there is a
compact subset `S` of `GLₙ(ℝ)` such that every `g` in `Σₙ(u, t)`, with `0 < t`, has an Iwasawa
decomposition `g = v * a * k` for which `k` and the conjugates `a⁻ᵉ * v * aᵉ` with `e ≤ N` lie in
`S`. For `e = 0` this says that `v` lies in `S`. -/
theorem exists_isCompact_iwasawa_factors (n : ℕ) (u : ℝ) (ht : 0 < t) (N : ℕ) :
    ∃ S : Set (GL (Fin n) ℝ), IsCompact S ∧ ∀ g ∈ standardDomain n u t,
      ∃ (v k : GL (Fin n) ℝ) (s : Fin n → ℝˣ), g = v * GeneralLinearGroup.diagonal s * k ∧
        (v : Matrix (Fin n) (Fin n) ℝ).IsUpperUnitriangular ∧ (∀ i, 0 < (s i : ℝ)) ∧
          (k : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ ∧ k ∈ S ∧
            ∀ e ≤ N, (GeneralLinearGroup.diagonal s ^ e)⁻¹ * v *
              GeneralLinearGroup.diagonal s ^ e ∈ S := by
  set M : ℝ := max t⁻¹ 1 ^ n
  have hM : 1 ≤ M := one_le_pow₀ (le_max_right _ _)
  set C : ℝ := max 1 (|u| * M ^ N)
  refine ⟨_, GeneralLinearGroup.isCompact_setOf_abs_apply_le_and_le_abs_det C one_pos,
    fun g hg ↦ ?_⟩
  obtain ⟨v, a, k, hv, ha, hk, hvu, hat, hg⟩ := mem_standardDomain_iff.1 hg
  let s : Fin n → ℝˣ := fun i ↦ Units.mk0 (a i) (ha i).ne'
  let v' : GL (Fin n) ℝ := GeneralLinearGroup.mk'' v hv.isUnit_det
  let k' : GL (Fin n) ℝ := Unitary.toUnits ⟨k, hk⟩
  have hv' : (v' : Matrix (Fin n) (Fin n) ℝ) = v := GeneralLinearGroup.val_mk'' _ _
  have hk' : (k' : Matrix (Fin n) (Fin n) ℝ) = k := Unitary.val_toUnits_apply _
  refine ⟨v', k', s, Units.ext ?_, by rwa [hv'], ha, by rwa [hk'], ⟨fun i j ↦ ?_, ?_⟩,
    fun e he ↦ ?_⟩
  · simp [hg, hv', hk', s, GeneralLinearGroup.coe_diagonal_apply]
  · rw [hk']
    exact (entry_norm_bound_of_unitary hk i j).trans (le_max_left _ _)
  · rw [hk']
    exact (CStarRing.norm_of_mem_unitary (det_of_mem_unitary hk)).ge
  · have hval : (((GeneralLinearGroup.diagonal s ^ e)⁻¹ * v' * GeneralLinearGroup.diagonal s ^ e :
        GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          diagonal (fun i ↦ (a i ^ e)⁻¹) * v * diagonal (fun i ↦ a i ^ e) := by
      simp only [← map_pow, ← map_inv, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, hv']
      simp [s]
    have huni := hv.diagonal_mul_mul_diagonal (d := fun i ↦ (a i ^ e)⁻¹) (e := fun i ↦ a i ^ e)
      fun i ↦ inv_mul_cancel₀ (pow_pos (ha i) e).ne'
    rw [Set.mem_ofPred_eq, hval, huni.det_eq_one, abs_one]
    refine ⟨fun i j ↦ ?_, le_rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hpos : 0 ≤ (a i)⁻¹ * a j := (mul_pos (inv_pos.2 (ha i)) (ha j)).le
      calc |(diagonal (fun i ↦ (a i ^ e)⁻¹) * v * diagonal (fun i ↦ a i ^ e)) i j|
          = |v i j * ((a i)⁻¹ * a j) ^ e| := by
            rw [mul_diagonal, diagonal_mul]
            ring_nf
        _ = |v i j| * ((a i)⁻¹ * a j) ^ e := by rw [abs_mul, abs_of_nonneg (pow_nonneg hpos e)]
        _ ≤ |u| * M ^ e := mul_le_mul ((hvu i j hij).trans (le_abs_self u))
            (pow_le_pow_left₀ hpos (inv_mul_le_max_inv_pow_of_forall_covBy ht hat hij.le) e)
            (pow_nonneg hpos e) (abs_nonneg u)
        _ ≤ |u| * M ^ N := by gcongr
        _ ≤ C := le_max_right _ _
    · rw [huni.apply_diag, abs_one]
      exact le_max_left _ _
    · rw [huni.isUpperTriangular hij, abs_zero]
      exact zero_le_one.trans (le_max_left _ _)

/-- On the Siegel domain `Σₙ(u, t)` every matrix is `x = a w` with `w` in a fixed compact set and
`a` diagonal with positive entries, of product `|det x|`, such that `a j / a i` is bounded for
`i ≤ j`. -/
theorem exists_isCompact_diagonal_mul (n : ℕ) (u : ℝ) (ht : 0 < t) :
    ∃ (W : Set (GL (Fin n) ℝ)) (M : ℝ), IsCompact W ∧ ∀ x ∈ standardDomain n u t,
      ∃ (a : Fin n → ℝˣ), ∃ w ∈ W, x = GeneralLinearGroup.diagonal a * w ∧
        |(x : Matrix (Fin n) (Fin n) ℝ).det| = ∏ i, (a i : ℝ) ∧ (∀ i, 0 < (a i : ℝ)) ∧
          ∀ i j, i ≤ j → (a j : ℝ) / a i ≤ M := by
  obtain ⟨S, hS, h⟩ := exists_isCompact_iwasawa_factors n u ht 1
  refine ⟨S * S, max t⁻¹ 1 ^ n, hS.mul hS, fun x hx ↦ ?_⟩
  obtain ⟨v, k, a, rfl, hv, ha, hk, hkS, hS'⟩ := h x hx
  have hval : ((v * GeneralLinearGroup.diagonal a * k : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = v * diagonal (fun i ↦ (a i : ℝ)) * k := by
    simp [GeneralLinearGroup.coe_diagonal_apply]
  have hat := ((mem_standardDomain_iff_of_eq hv ha hk hval).1 hx).2
  refine ⟨a, _, Set.mul_mem_mul (hS' 1 le_rfl) hkS, by group, ?_, ha, fun i j hij ↦ ?_⟩
  · have hdet : |(k : Matrix (Fin n) (Fin n) ℝ).det| = 1 :=
      CStarRing.norm_of_mem_unitary (det_of_mem_unitary hk)
    rw [hval, det_mul, det_mul, abs_mul, hdet, hv.det_eq_one, det_diagonal, one_mul, mul_one,
      abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (ha i).le)]
  · rw [div_eq_inv_mul]
    exact inv_mul_le_max_inv_pow_of_forall_covBy ht hat hij

/-- **Every orbit of `GLₙ(ℤ)` on `GLₙ(ℝ)` meets the Siegel domain `Σₙ(1 / 2, 1 / √2)`.** The bound
`1 / √2` is the one given by Lenstra–Lenstra–Lovász reduction; it is not the best possible. -/
theorem exists_map_mul_mem_standardDomain (g : GL (Fin n) ℝ) :
    ∃ γ : GL (Fin n) ℤ,
      GeneralLinearGroup.map (Int.castRingHom ℝ) γ * g ∈ standardDomain n (1 / 2) (√2)⁻¹ := by
  set G : Matrix (Fin n) (Fin n) ℝ := (g : Matrix (Fin n) (Fin n) ℝ).antitranspose with hG
  have hGu : IsUnit G := by
    rw [isUnit_iff_isUnit_det, hG, det_antitranspose]
    exact (isUnit_iff_isUnit_det _).1 g.isUnit
  -- Reduce the form `Gᵀ * G` by an integral change of variables.
  obtain ⟨U, N, d, hN, hd, hNb, hdb, hU⟩ :=
    PosDefForm.exists_actGL_eq_transpose_mul_diagonal_mul
      ⟨Gᴴ * G, .conjTranspose_mul_self G (mulVec_injective_of_isUnit hGu)⟩
  set V : Matrix (Fin n) (Fin n) ℝ := (U : Matrix (Fin n) (Fin n) ℤ).map (↑) with hV
  have hsqrt : diagonal (fun i ↦ √(d i)) * diagonal (fun i ↦ √(d i)) = diagonal d := by
    simp [diagonal_mul_diagonal, Real.mul_self_sqrt (hd _).le]
  have hgram : (G * V)ᴴ * (G * V) =
      (diagonal (fun i ↦ √(d i)) * N)ᴴ * (diagonal (fun i ↦ √(d i)) * N) := by
    rw [PosDefForm.coe_actGL] at hU
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, diagonal_transpose] at hU ⊢
    rw [← hsqrt] at hU
    simpa only [Matrix.mul_assoc] using hU
  obtain ⟨k, hk⟩ := conjTranspose_mul_self_eq_iff_exists_unitary_mul.1 hgram.symm
  -- Reflect `G * V = k * diagonal √d * N` in the antidiagonal.
  have hdet : IsUnit (U : Matrix (Fin n) (Fin n) ℤ).antitranspose.det := by
    rw [det_antitranspose]
    exact (isUnit_iff_isUnit_det _).1 U.isUnit
  refine ⟨GeneralLinearGroup.mk'' _ hdet, N.antitranspose, fun i ↦ √(d i.rev),
    (k : Matrix (Fin n) (Fin n) ℝ).antitranspose, hN.antitranspose,
    fun i ↦ Real.sqrt_pos.2 (hd _), ?_, fun i j hij ↦ by
      simpa only [antitranspose_apply] using hNb _ _ (Fin.rev_lt_rev.2 hij),
    fun i j hij ↦ ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, ← antitranspose_transpose, ← antitranspose_mul,
      (mem_orthogonalGroup_iff' _ _).1 k.property, antitranspose_one]
  · have hrev : j.rev ⋖ i.rev := by
      simpa only [Fin.revOrderIso_apply, OrderDual.ofDual_toDual] using
        (apply_covBy_apply_iff Fin.revOrderIso).2 hij.toDual
    rw [← Real.sqrt_div (hd _).le, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ((le_div_iff₀ (hd _)).2 ?_)
    linarith [hdb _ _ hrev]
  · have hγ : (GeneralLinearGroup.map (Int.castRingHom ℝ) (GeneralLinearGroup.mk'' _ hdet) :
        Matrix (Fin n) (Fin n) ℝ) = V.antitranspose := by
      rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_mk'',
        Int.coe_castRingHom, hV, antitranspose_map]
    have hGV : (G * V).antitranspose = V.antitranspose * g := by
      rw [antitranspose_mul, hG, antitranspose_antitranspose]
    rw [Units.val_mul, hγ, ← hGV, hk, antitranspose_mul, antitranspose_mul,
      antitranspose_diagonal]

/-- **Reduction theory for `GLₙ(ℝ)`**: `GLₙ(ℝ) = GLₙ(ℤ) · Σₙ(u, t)` for `1 / 2 ≤ u` and
`t ≤ 1 / √2`. -/
theorem range_map_mul_standardDomain (hu : 1 / 2 ≤ u) (ht : t ≤ (√2)⁻¹) :
    Set.range (GeneralLinearGroup.map (n := Fin n) (Int.castRingHom ℝ)) * standardDomain n u t =
      Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_map_mul_mem_standardDomain g
  exact Set.mem_mul.2 ⟨_, ⟨γ⁻¹, rfl⟩, _, standardDomain_subset_standardDomain hu ht hγ,
    by rw [map_inv, inv_mul_cancel_left]⟩

end TauCeti.RealSiegel
