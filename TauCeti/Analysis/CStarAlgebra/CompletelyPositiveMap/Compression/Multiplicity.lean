/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Compression.Normal
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Defect
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.HilbertSchmidt
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.PowersStormer

/-!
# Compressions with multiplicity and Ozawa's lemma

Let `e` be a finite orthonormal family in a Hilbert space `H` and let `k i` be natural numbers with
sum `q`. The vectors `e i ⊗ w r` for `r < k i`, where `(w r)` is the standard basis of `ℂ^q`, are
orthonormal in `H ⊗ ℂ^q`, and compressing `T ⊗ 1` to their span gives a unital completely positive
map `φ : B(H) → M_q`, `CompletelyPositiveMap.compressionWithMultiplicity e k`. In the basis above
its entries are `⟪e i, T e j⟫` between two vectors with the same second factor `w r`, and `0`
otherwise.

The multiplicities prescribe the trace. For the density operator `h = ∑ i, (k i / q) e i ⊗ (e i)⋆`,
whose eigenvalues are rational, `tr_q (φ T) = Tr (h T)`. The factor `ℂ^q` provides the `k i`
orthonormal vectors needed in the direction `e i`, even when `H` is finite-dimensional.

The map `φ` is almost multiplicative at the unitaries that almost commute with `h` in trace norm:
its 2-norm defect `d₂(φ, u) = tr_q (φ(u⋆u) - φ(u)⋆φ(u))` satisfies

`d₂(φ, u) ≤ 2 ‖u h u⋆ - h‖₁^{1/2}`

for every unitary `u`. This is Ozawa's lemma. The defect is bounded first by the commutator of `T`
with the half-density `h^{1/2}` in the Hilbert–Schmidt norm, for every operator `T`, and then the
Powers–Størmer inequality compares the commutators with `h^{1/2}` and with `h`.

## Main declarations

* `CompletelyPositiveMap.compressionWithMultiplicity`: the compression of `T ⊗ 1` by the vectors
  `e i ⊗ w r` for `r < k i`.
* `CompletelyPositiveMap.compressionWithMultiplicity_map_one`: it is unital when `e` is orthonormal.
* `CompletelyPositiveMap.normalizedTrace_compressionWithMultiplicity_eq_trace`:
  `tr_q (φ T) = Tr (h T)`.
* `CompletelyPositiveMap.twoNormDefect_compressionWithMultiplicity`: the 2-norm defect is
  `q⁻¹ (∑ j, k j ‖T e j‖² - ∑ j, ∑ i, min (k i) (k j) |⟪e i, T e j⟫|²)`.
* `CompletelyPositiveMap.twoNormDefect_compressionWithMultiplicity_le`:
  `d₂(φ, T) ≤ 2 ‖T h^{1/2}‖_HS ‖T h^{1/2} - h^{1/2} T‖_HS`.
* `CompletelyPositiveMap.twoNormDefect_compressionWithMultiplicity_le_of_mem_unitary`: **Ozawa's
  lemma**, `d₂(φ, u) ≤ 2 ‖u h u⋆ - h‖₁^{1/2}` for unitary `u`.
* `VonNeumannAlgebra.isNormalFunctional_comp_compressionWithMultiplicity`: the map `φ` is normal on
  every von Neumann subalgebra of `B(H)`.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*, Mem. Amer.
  Math. Soc. 184 (2006), no. 865; [arXiv:math/0304009v2](https://arxiv.org/abs/math/0304009v2),
  Lemma 3.1.4, whose proof is credited there to N. Ozawa.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open ContinuousLinearMap InnerProductSpace TauCeti.OperatorIdealFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]

omit [CompleteSpace H] in
/-- One column of the defect estimate. For an orthonormal family `(eᵢ)`, weights `dᵢ ≥ 0` and
`c ≥ 0`, the sum `c² ‖x‖² - ∑ᵢ min (dᵢ²) (c²) |⟪eᵢ, x⟫|²` is at most
`2 ‖c x‖ ‖c x - ∑ᵢ dᵢ ⟪eᵢ, x⟫ eᵢ‖`. -/
private theorem Orthonormal.sq_norm_sub_sum_min_mul_le {e : ι → H} (he : Orthonormal ℂ e)
    {c : ℝ} (hc : 0 ≤ c) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (x : H) :
    c ^ 2 * ‖x‖ ^ 2 - ∑ i, min (d i ^ 2) (c ^ 2) * ‖⟪e i, x⟫_ℂ‖ ^ 2 ≤
      2 * (‖(c : ℂ) • x‖ * ‖(c : ℂ) • x - ∑ i, ((d i : ℂ) * ⟪e i, x⟫_ℂ) • e i‖) := by
  set y := (c : ℂ) • x - ∑ i, ((d i : ℂ) * ⟪e i, x⟫_ℂ) • e i with hy
  -- The coordinates of `y`, and its inner product with `c x`.
  have hey (i : ι) : ‖⟪e i, y⟫_ℂ‖ = |c - d i| * ‖⟪e i, x⟫_ℂ‖ := by
    rw [hy, inner_sub_right, he.inner_right_fintype, inner_smul_right, ← sub_mul,
      ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hxy : c ^ 2 * ‖x‖ ^ 2 - ∑ i, c * d i * ‖⟪e i, x⟫_ℂ‖ ^ 2 ≤ ‖(c : ℂ) • x‖ * ‖y‖ := by
    refine le_of_eq_of_le ?_ (re_inner_le_norm (𝕜 := ℂ) ((c : ℂ) • x) y)
    have hi (i : ι) : ⟪(c : ℂ) • x, ((d i : ℂ) * ⟪e i, x⟫_ℂ) • e i⟫_ℂ =
        ((c * d i * ‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_left, inner_smul_right, ← inner_conj_symm x, Complex.conj_ofReal, mul_assoc,
        Complex.mul_conj']
      push_cast; ring
    rw [hy, inner_sub_right, inner_sum, map_sub, inner_self_eq_norm_sq, norm_smul, mul_pow]
    simp only [hi, ← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hbessel (z : H) : √(∑ i, ‖⟪e i, z⟫_ℂ‖ ^ 2) ≤ ‖z‖ :=
    (Real.sqrt_le_sqrt (he.sum_inner_products_le z)).trans_eq (Real.sqrt_sq (norm_nonneg z))
  -- `c dᵢ - min (dᵢ²) (c²) ≤ c |c - dᵢ|`, and Cauchy–Schwarz.
  have hmin (i : ι) : c * d i - min (d i ^ 2) (c ^ 2) ≤ c * |c - d i| := by
    rcases le_total (d i) c with h | h
    · rw [min_eq_left (pow_le_pow_left₀ (hd i) h 2), abs_of_nonneg (sub_nonneg.2 h)]
      nlinarith [hd i]
    · rw [min_eq_right (pow_le_pow_left₀ hc h 2), abs_of_nonpos (sub_nonpos.2 h)]
      nlinarith
  have hsum : ∑ i, (c * d i - min (d i ^ 2) (c ^ 2)) * ‖⟪e i, x⟫_ℂ‖ ^ 2 ≤
      ‖(c : ℂ) • x‖ * ‖y‖ :=
    calc ∑ i, (c * d i - min (d i ^ 2) (c ^ 2)) * ‖⟪e i, x⟫_ℂ‖ ^ 2
        ≤ ∑ i, ‖⟪e i, (c : ℂ) • x⟫_ℂ‖ * ‖⟪e i, y⟫_ℂ‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hey, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
          exact (mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)).trans_eq (by ring)
      _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
          (mul_le_mul (hbessel _) (hbessel _) (Real.sqrt_nonneg _) (norm_nonneg _))
  simp only [sub_mul, Finset.sum_sub_distrib] at hsum
  linarith

namespace CompletelyPositiveMap

/-- The map `x ↦ x ⊗ 1` from `M_ι` to `M_ι ⊗ M_q` with `q = ∑ i, k i`, cut down to the pairs
`(i, r)` with `r < k i`. -/
private def multiplicityAmpliation (k : ι → ℕ) :
    CStarMatrix ι ι ℂ →CP CStarMatrix (Σ i, Fin (k i)) (Σ i, Fin (k i)) ℂ :=
  (submatrix fun x : Σ i, Fin (k i) ↦
    (⟨x.2.castLE (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x.1)), x.1⟩ :
      Σ _ : Fin (∑ i, k i), ι)).comp
    (blockDiagonal fun _ ↦ CompletelyPositiveMap.id (CStarMatrix ι ι ℂ))

/-- The **compression with multiplicity** `B(H) → M_q`, for a finite family `e` of vectors and
multiplicities `k` with sum `q`: the compression of `T ⊗ 1` by the vectors `e i ⊗ w r` with
`r < k i`, where `(w r)` is the standard basis of `ℂ^q`. Its entry at `((i, r), (j, s))` is
`⟪e i, T e j⟫` if `r = s`, and `0` otherwise. -/
def compressionWithMultiplicity (e : ι → H) (k : ι → ℕ) :
    (H →L[ℂ] H) →CP CStarMatrix (Σ i, Fin (k i)) (Σ i, Fin (k i)) ℂ :=
  (multiplicityAmpliation k).comp (compression e)

variable (e : ι → H) (k : ι → ℕ) (T : H →L[ℂ] H)

/-- The entries of the compression with multiplicity. -/
@[simp]
theorem compressionWithMultiplicity_apply (i j : Σ i, Fin (k i)) :
    compressionWithMultiplicity e k T i j =
      if (i.2 : ℕ) = j.2 then ⟪e i.1, T (e j.1)⟫_ℂ else 0 := by
  rw [compressionWithMultiplicity, comp_apply, multiplicityAmpliation, comp_apply, submatrix_apply]
  split_ifs with h
  · have h' : (i.2.castLE (Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i.1)) : Fin (∑ i, k i)) = j.2.castLE
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j.1)) := Fin.ext h
    rw [h', blockDiagonal_apply_apply, id_apply, compression_apply]
  · exact blockDiagonal_apply_ne _ _ _ _ fun h' ↦ h (congrArg Fin.val h')

/-- The compression with multiplicity by an orthonormal family is unital. -/
theorem compressionWithMultiplicity_map_one [DecidableEq ι] {e : ι → H} (he : Orthonormal ℂ e) :
    compressionWithMultiplicity e k 1 = 1 := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [compressionWithMultiplicity_apply, CStarMatrix.one_apply, one_apply_eq_self,
    orthonormal_iff_ite.1 he]
  by_cases hij : i = j
  · subst hij; simp [Fin.ext_iff]
  · simp [hij]

/-- The compression with multiplicity by an orthonormal family is a contraction. -/
theorem norm_compressionWithMultiplicity_apply_le {e : ι → H} (he : Orthonormal ℂ e) :
    ‖compressionWithMultiplicity e k T‖ ≤ ‖T‖ := by
  classical
  exact CompletelyPositiveMapClass.norm_map_le_of_map_one _
    (compressionWithMultiplicity_map_one k he) T

/-- The normalized trace of the compression with multiplicity is `∑ i, (k i / q) ⟪e i, T e i⟫` with
`q = ∑ j, k j`. For an orthonormal `e` and positive `k i` these functionals of `T` are the rational
density states of `B(H)`. -/
theorem normalizedTrace_compressionWithMultiplicity :
    CStarMatrix.normalizedTrace (compressionWithMultiplicity e k T) =
      ∑ i, ((k i : ℂ) / (∑ j, k j : ℕ)) * ⟪e i, T (e i)⟫_ℂ := by
  rw [CStarMatrix.normalizedTrace_eq_sum, Fintype.card_sigma, Fintype.sum_sigma, Finset.mul_sum]
  simp [div_eq_inv_mul, mul_assoc]

/-- **Prescribed trace.** The normalized trace of the compression with multiplicity is `Tr (h T)`
for the operator `h = ∑ i, (k i / q) e i ⊗ (e i)⋆` with `q = ∑ j, k j`. -/
theorem normalizedTrace_compressionWithMultiplicity_eq_trace :
    CStarMatrix.normalizedTrace (compressionWithMultiplicity e k T) =
      ((∑ i, ((k i : ℂ) / (∑ j, k j : ℕ)) • rankOne ℂ (e i) (e i)) ∘L T).trace := by
  rw [normalizedTrace_compressionWithMultiplicity, trace_sum_smul_rankOne_comp]

/-- **The 2-norm defect of the compression with multiplicity**: with `q = ∑ i, k i`,
`d₂(φ, T) = q⁻¹ (∑ j, k j ‖T e j‖² - ∑ j, ∑ i, min (k i) (k j) |⟪e i, T e j⟫|²)`. -/
theorem twoNormDefect_compressionWithMultiplicity :
    (compressionWithMultiplicity e k).twoNormDefect T =
      ((∑ i, k i : ℕ) : ℝ)⁻¹ * (∑ j, k j * ‖T (e j)‖ ^ 2 -
        ∑ j, ∑ i, (min (k i) (k j) : ℕ) * ‖⟪e i, T (e j)⟫_ℂ‖ ^ 2) := by
  -- There are `min a b` pairs of equal indices below `a` and `b`.
  have hcount (a b : ℕ) :
      ∑ r : Fin a, ∑ s : Fin b, (if (r : ℕ) = s then 1 else 0 : ℂ) = (min a b : ℕ) := by
    have h (r : Fin a) : ∑ s : Fin b, (if (r : ℕ) = s then 1 else 0 : ℂ) =
        if (r : ℕ) < b then 1 else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun s ↦ if (r : ℕ) = s then (1 : ℂ) else 0) b]
      simp
    simp only [h]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r < b then (1 : ℂ) else 0) a, Finset.sum_boole,
      ← Finset.card_range (min a b)]
    congr 2
    ext r
    simp
  -- The diagonal of `φ(T)⋆φ(T)` over the block of `e j` counts each `|⟪e i, T e j⟫|²` as often as
  -- there are pairs of equal indices below `k i` and `k j`.
  have hmul : ∑ x, (star (compressionWithMultiplicity e k T) *
      compressionWithMultiplicity e k T) x x =
        ((∑ j, ∑ i, (min (k i) (k j) : ℕ) * ‖⟪e i, T (e j)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, compressionWithMultiplicity_apply,
      Fintype.sum_sigma, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.sum_comm, Complex.ofReal_natCast, ← hcount, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs
    · rw [Complex.star_def, Complex.conj_mul', one_mul]
    · simp
  rw [twoNormDefect_def, map_sub, Complex.sub_re, normalizedTrace_compressionWithMultiplicity,
    CStarMatrix.normalizedTrace_eq_sum, Fintype.card_sigma, hmul, mul_sub]
  simp only [Fintype.card_fin]
  congr 1
  · rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, div_eq_inv_mul,
      ← mul_assoc, Complex.re_ofReal_mul]
    simp [← Complex.ofReal_pow]
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The defect is controlled by the commutator with the half-density.** For an orthonormal family
`e` and `a = ∑ i, (k i / q)^{1/2} e i ⊗ (e i)⋆` with `q = ∑ j, k j`,
`d₂(φ, T) ≤ 2 ‖T a‖_HS ‖T a - a T‖_HS` for every operator `T`. -/
theorem twoNormDefect_compressionWithMultiplicity_le {e : ι → H} (he : Orthonormal ℂ e) :
    letI a : H →L[ℂ] H := ∑ i, (√(k i / (∑ j, k j : ℕ)) : ℂ) • rankOne ℂ (e i) (e i)
    (compressionWithMultiplicity e k).twoNormDefect T ≤
      2 * ((T ∘L a).hilbertSchmidtNorm * (T ∘L a - a ∘L T).hilbertSchmidtNorm) := by
  classical
  set c : ι → ℝ := fun i ↦ √(k i / (∑ j, k j : ℕ)) with hc
  set a : H →L[ℂ] H := ∑ i, (c i : ℂ) • rankOne ℂ (e i) (e i) with ha
  have hc0 (i : ι) : 0 ≤ c i := Real.sqrt_nonneg _
  have hc2 (i : ι) : c i ^ 2 = ((∑ j, k j : ℕ) : ℝ)⁻¹ * k i := by
    rw [hc, Real.sq_sqrt (by positivity), div_eq_inv_mul]
  -- `T a` and `[T, a]` are Hilbert–Schmidt, as `a` has finite rank.
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
  have haHS : a ∈ ((hilbertSchmidt ℂ).operatorGauge H H).finiteSubmodule :=
    sum_mem fun i _ ↦ Submodule.smul_mem _ _ (rankOne_mem_hilbertSchmidt (e i) (e i))
  have hTa := mul_left_mem_finiteSubmodule T haHS
  have hcomm := sub_mem hTa (mul_right_mem_finiteSubmodule haHS T)
  rw [mem_finiteSubmodule_hilbertSchmidt_iff _ b] at hTa hcomm
  -- The columns of `T a` and `[T, a]` at the vectors `e j`.
  have hae (j : ι) : (T ∘L a) (e j) = (c j : ℂ) • T (e j) := by
    simp [ha, _root_.sum_apply, orthonormal_iff_ite.1 he]
  have hce (j : ι) : (T ∘L a - a ∘L T) (e j) =
      (c j : ℂ) • T (e j) - ∑ i, ((c i : ℂ) * ⟪e i, T (e j)⟫_ℂ) • e i := by
    rw [sub_apply, hae]
    simp [ha, _root_.sum_apply, mul_smul]
  calc (compressionWithMultiplicity e k).twoNormDefect T
      = ∑ j, (c j ^ 2 * ‖T (e j)‖ ^ 2 -
          ∑ i, min (c i ^ 2) (c j ^ 2) * ‖⟪e i, T (e j)⟫_ℂ‖ ^ 2) := by
        simp only [hc2, ← mul_min_of_nonneg _ _
          (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) (∑ j, k j))), mul_assoc, ← Finset.mul_sum,
          ← mul_sub, twoNormDefect_compressionWithMultiplicity, Nat.cast_min,
          Finset.sum_sub_distrib]
    _ ≤ ∑ j, 2 * (‖(T ∘L a) (e j)‖ * ‖(T ∘L a - a ∘L T) (e j)‖) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [hce, hae]
          exact he.sq_norm_sub_sum_min_mul_le (hc0 j) hc0 _
    _ ≤ 2 * ((T ∘L a).hilbertSchmidtNorm * (T ∘L a - a ∘L T).hilbertSchmidtNorm) := by
        rw [← Finset.mul_sum]
        gcongr
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
          (hilbertSchmidtNorm_nonneg _))
        · exact Real.sqrt_le_left (hilbertSchmidtNorm_nonneg _) |>.2
            (sum_sq_norm_apply_le_sq_hilbertSchmidtNorm _ b hTa he)
        · exact Real.sqrt_le_left (hilbertSchmidtNorm_nonneg _) |>.2
            (sum_sq_norm_apply_le_sq_hilbertSchmidtNorm _ b hcomm he)

/-- **Ozawa's lemma.** For an orthonormal family `e`, the density operator
`h = ∑ i, (k i / q) e i ⊗ (e i)⋆` with `q = ∑ j, k j`, and a unitary `u`,
`d₂(φ, u) ≤ 2 ‖u h u⋆ - h‖₁^{1/2}`. The trace norm is finite, as `h` has finite rank. -/
theorem twoNormDefect_compressionWithMultiplicity_le_of_mem_unitary {e : ι → H}
    (he : Orthonormal ℂ e) {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H)) :
    letI h : H →L[ℂ] H := ∑ i, ((k i : ℂ) / (∑ j, k j : ℕ)) • rankOne ℂ (e i) (e i)
    (compressionWithMultiplicity e k).twoNormDefect u ≤
      2 * √(u * h * star u - h).nuclearENorm.toReal := by
  set h : H →L[ℂ] H := ∑ i, ((k i : ℂ) / (∑ j, k j : ℕ)) • rankOne ℂ (e i) (e i) with hh
  refine (twoNormDefect_compressionWithMultiplicity_le k u he).trans ?_
  set a : H →L[ℂ] H := ∑ i, (√(k i / (∑ j, k j : ℕ)) : ℂ) • rankOne ℂ (e i) (e i) with ha
  have hapos : a.IsPositive := isPositive_sum _ fun i _ ↦
    (isPositive_rankOne_self (e i)).smul_of_nonneg (Complex.zero_le_real.2 (Real.sqrt_nonneg _))
  have haa : a * a = h := by
    rw [mul_def, ha, he.sum_smul_rankOne_comp_sum_smul_rankOne, hh]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  have haHS : a ∈ ((hilbertSchmidt ℂ).operatorGauge H H).finiteSubmodule :=
    sum_mem fun i _ ↦ Submodule.smul_mem _ _ (rankOne_mem_hilbertSchmidt (e i) (e i))
  have huu : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  have hiso (x : H) : ‖u x‖ = ‖x‖ := u.norm_map_of_mem_unitary hu x
  have hiso' (x : H) : ‖adjoint u x‖ = ‖x‖ :=
    (star u).norm_map_of_mem_unitary (Unitary.star_mem hu) x
  have h1 : (u ∘L a).hilbertSchmidtNorm ≤ 1 := by
    rw [hilbertSchmidtNorm_isometry_comp u hiso]
    have htr := trace_adjoint_comp_self haHS
    rw [hapos.isSelfAdjoint.adjoint_eq, ← mul_def, haa, hh, trace_sum_smul_rankOne_self] at htr
    have htr' : a.hilbertSchmidtNorm ^ 2 = (∑ i, k i : ℕ) / ((∑ i, k i : ℕ) : ℝ) := by
      apply Complex.ofReal_injective
      rw [← RCLike.ofReal_eq_complex_ofReal, ← htr]
      simp [he.norm_eq_one, Finset.sum_div]
    exact (sq_le_one_iff₀ (hilbertSchmidtNorm_nonneg _)).1 (htr' ▸ div_self_le_one _)
  have hconj : (u * a * star u) * (u * a * star u) = u * h * star u := by
    rw [← haa]
    calc _ = u * a * (star u * u) * a * star u := by noncomm_ring
      _ = _ := by rw [huu]; noncomm_ring
  have h2 : (u ∘L a - a ∘L u).hilbertSchmidtNorm ≤ √(u * h * star u - h).nuclearENorm.toReal := by
    have : u ∘L a - a ∘L u = (u * a * star u - a) ∘L u := by
      rw [← mul_def, ← mul_def, ← mul_def, sub_mul, mul_assoc _ (star u), huu, mul_one]
    rw [this, hilbertSchmidtNorm_comp_coisometry _ _ hiso', ← hconj, ← haa]
    refine Real.le_sqrt_of_sq_le (IsPositive.sq_hilbertSchmidtNorm_sub_le ?_ hapos ?_)
    · exact hapos.conj_adjoint u
    · rw [haa, hconj, ← mem_finiteSubmodule_traceClass_iff_nuclearENorm_ne_top]
      have hhT : h ∈ ((traceClass ℂ).operatorGauge H H).finiteSubmodule := by
        rw [← haa]; exact comp_mem_traceClass haHS haHS
      exact sub_mem (mul_right_mem_finiteSubmodule
        (mul_left_mem_finiteSubmodule u hhT) _) hhT
  have h0 := hilbertSchmidtNorm_nonneg (u ∘L a - a ∘L u)
  exact mul_le_mul_of_nonneg_left ((mul_le_mul h1 h2 h0 zero_le_one).trans_eq (one_mul _))
    zero_le_two

end CompletelyPositiveMap

namespace VonNeumannAlgebra

/-- **Compressions with multiplicity are normal.** The composite of a compression with multiplicity
and any linear functional on the matrices is a normal functional on every von Neumann algebra
`M ⊆ B(H)`. -/
theorem isNormalFunctional_comp_compressionWithMultiplicity (M : VonNeumannAlgebra H) (e : ι → H)
    (k : ι → ℕ) (ω : CStarMatrix (Σ i, Fin (k i)) (Σ i, Fin (k i)) ℂ →ₗ[ℂ] ℂ) :
    M.IsNormalFunctional (ω ∘ₗ
      (CompletelyPositiveMap.compressionWithMultiplicity e k :
        (H →L[ℂ] H) →ₗ[ℂ] CStarMatrix (Σ i, Fin (k i)) (Σ i, Fin (k i)) ℂ) ∘ₗ
      M.toStarSubalgebra.toSubalgebra.val.toLinearMap) := by
  convert M.isNormalFunctional_comp_compression e
    (ω ∘ₗ (CompletelyPositiveMap.multiplicityAmpliation k).toLinearMap) using 1
  ext x
  simp [CompletelyPositiveMap.compressionWithMultiplicity]

end VonNeumannAlgebra
