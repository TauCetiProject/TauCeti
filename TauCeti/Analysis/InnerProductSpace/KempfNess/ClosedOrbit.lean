/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KempfNess.RealReductive
import TauCeti.Analysis.InnerProductSpace.Symmetric.Exponential
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# The Kempf–Ness theorem for real reductive linear groups: closed orbits

Let `G` be a real reductive linear group on a finite-dimensional real inner product space `V`, let
`K` be the group of isometries in `G` and `𝔭` the symmetric part of `G`. This file proves that an
orbit of `G` is closed exactly when it contains a minimal vector
(`Subgroup.IsRealReductiveLinearGroup.isClosed_orbit_iff`), and that the minimal vectors of an orbit
then form one orbit of `K`
(`Subgroup.IsRealReductiveLinearGroup.orbit_inter_minimalVectors`).

If the orbit is closed, it contains a vector of least norm, which is minimal. Conversely let `v` be
minimal. Among the `g ∈ G` with a given value `g v`, choose one that minimizes
`tr (g† g) + tr ((g† g)⁻¹)`, and write `g = k * exp A` with `k ∈ K` and `A ∈ 𝔭`. The first order
condition is

  `∑ i, (exp (2 μ i) - exp (-2 μ i)) * ⟪e i, B (e i)⟫ = 0` for every `B ∈ 𝔭` with `B v = 0`,

where `e` is an orthonormal eigenbasis of `A` with eigenvalues `μ`. If the vectors `g v` stay
bounded and the operators `A` do not, a subsequence of `A / ‖A‖` converges to some `B ∈ 𝔭` of norm
`1`. By convexity `‖exp (t B) v‖` is bounded for `0 ≤ t`, so `B v = 0` by minimality of `v`; but for
`A / ‖A‖` close to `B` the sum above is positive. So the operators `A` stay bounded, and the
compactness of `K` shows that the orbit is closed. This argument does not use the decomposition
`G = K exp(𝔱) K`.

## Main results

* `Subgroup.IsRealReductiveLinearGroup.isClosed_orbit_of_mem_minimalVectors`: the orbit of a minimal
  vector is closed.
* `Subgroup.IsRealReductiveLinearGroup.isClosed_orbit_iff`: an orbit is closed exactly when it
  contains a minimal vector.
* `Subgroup.IsRealReductiveLinearGroup.orbit_inter_minimalVectors`: the minimal vectors in the orbit
  of a minimal vector `w` are the elements of `K w`.

## References

* C. Böhm and R. A. Lafuente, *Real geometric invariant theory*, in *Differential geometry in
  the large*, London Math. Soc. Lecture Note Ser. 463, Cambridge University Press (2021),
  Theorem 1.1. The proof of closedness given there is different.
* R. W. Richardson and P. J. Slodowy, *Minimum vectors for real reductive algebraic groups*,
  J. London Math. Soc. (2) 42 (1990), 409–429.
-/

public section

open NormedSpace Set Filter Topology
open scoped InnerProductSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] {G : Subgroup (V →L[ℝ] V)ˣ} {A B : V →L[ℝ] V} {v w : V}

/-! ### The size of an invertible operator -/

/-- The sum of the squares of the Hilbert–Schmidt norms of `g` and of the adjoint of `g⁻¹`. -/
private noncomputable def size (g : (V →L[ℝ] V)ˣ) : ℝ :=
  ∑ i, (‖(g : V →L[ℝ] V) (stdOrthonormalBasis ℝ V i)‖ ^ 2 +
    ‖star ((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) (stdOrthonormalBasis ℝ V i)‖ ^ 2)

private theorem size_eq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (g : (V →L[ℝ] V)ˣ) :
    size g = ∑ i, (‖(g : V →L[ℝ] V) (e i)‖ ^ 2 +
      ‖star ((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) (e i)‖ ^ 2) := by
  have h (T : V →L[ℝ] V) := LinearMap.sum_norm_apply_sq_eq_sum_norm_apply_sq (T : V →ₗ[ℝ] V)
    (stdOrthonormalBasis ℝ V) e
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [size, Finset.sum_add_distrib, Finset.sum_add_distrib, h, h]

private theorem continuous_size : Continuous (size : (V →L[ℝ] V)ˣ → ℝ) := by
  have h1 : Continuous fun g : (V →L[ℝ] V)ˣ ↦ (g : V →L[ℝ] V) := Units.continuous_val
  have h2 : Continuous fun g : (V →L[ℝ] V)ˣ ↦ star ((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) :=
    (Units.continuous_val.comp continuous_inv).star
  unfold size
  fun_prop

/-- The size of `k * exp A * exp (t B)`, for `k` unitary and `A`, `B` self-adjoint. -/
private theorem size_mul_expUnit_mul_expUnit {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    {k : (V →L[ℝ] V)ˣ} (hk : k ∈ unitarySubgroup (V →L[ℝ] V)ˣ) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (t : ℝ) :
    size (k * TauCeti.expUnit A * TauCeti.expUnit (t • B)) =
      ∑ i, (‖exp A (exp (t • B) (e i))‖ ^ 2 + ‖exp (-A) (exp ((-t) • B) (e i))‖ ^ 2) := by
  have hkn := ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq.1 hk
  have hk' : star ((k⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) = k :=
    Units.star_inv_eq_of_mem_unitary
      (TauCeti.mem_unitary_units_iff.1 (mem_unitarySubgroup_iff.1 hk))
  have hinv : star (((k * TauCeti.expUnit A * TauCeti.expUnit (t • B))⁻¹ : (V →L[ℝ] V)ˣ) :
      V →L[ℝ] V) = k * exp (-A) * exp ((-t) • B) := by
    have hsA : star (exp (-A)) = exp (-A) := hA.neg.exp.star_eq
    have hsB : star (exp ((-t) • B)) = exp ((-t) • B) :=
      ((IsSelfAdjoint.all (-t)).smul hB).exp.star_eq
    rw [mul_inv_rev, mul_inv_rev, ← TauCeti.expUnit_neg, ← TauCeti.expUnit_neg, ← neg_smul,
      Units.val_mul, Units.val_mul, TauCeti.expUnit_coe, TauCeti.expUnit_coe, star_mul, star_mul,
      hk', hsA, hsB]
  rw [size_eq e, hinv]
  simp only [Units.val_mul, TauCeti.expUnit_coe, mul_apply_eq_comp, hkn]

/-! ### The first order condition -/

/-- An orthonormal eigenbasis of a self-adjoint operator. -/
private theorem exists_eigenbasis (hA : IsSelfAdjoint A) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) (μ : Fin (Module.finrank ℝ V) → ℝ),
      ∀ i, A (e i) = μ i • e i :=
  ⟨hA.isSymmetric.eigenvectorBasis rfl, hA.isSymmetric.eigenvalues rfl, fun i ↦
    hA.isSymmetric.apply_eigenvectorBasis rfl i⟩

/-- If the size of `k * exp A` is least among the `k * exp A * exp (t B)`, then
`∑ i, (exp (2 μ i) - exp (-2 μ i)) * ⟪e i, B (e i)⟫ = 0`, for an orthonormal eigenbasis `e` of
`A`. -/
private theorem sum_mul_inner_eq_zero {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {μ : ι → ℝ} (he : ∀ i, A (e i) = μ i • e i) {k : (V →L[ℝ] V)ˣ}
    (hk : k ∈ unitarySubgroup (V →L[ℝ] V)ˣ) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hmin : ∀ t : ℝ, size (k * TauCeti.expUnit A) ≤
      size (k * TauCeti.expUnit A * TauCeti.expUnit (t • B))) :
    ∑ i, (Real.exp (2 * μ i) - Real.exp (-(2 * μ i))) * ⟪e i, B (e i)⟫_ℝ = 0 := by
  have hlocal : IsLocalMin (fun t : ℝ ↦
      ∑ i, (‖exp A (exp (t • B) (e i))‖ ^ 2 + ‖exp (-A) (exp ((-t) • B) (e i))‖ ^ 2)) 0 := by
    refine .of_forall fun t ↦ ?_
    simp only [← size_mul_expUnit_mul_expUnit e hk hA hB]
    simpa only [zero_smul, TauCeti.expUnit_zero, mul_one] using hmin t
  -- the derivative of a summand, for `C = A` and for `C = -A`
  have hd (C : V →L[ℝ] V) (hC : IsSelfAdjoint C) (i : ι) {c : ℝ} (hc : C (e i) = c • e i) :
      HasDerivAt (fun t : ℝ ↦ ‖exp C (exp (t • B) (e i))‖ ^ 2)
        (2 * (Real.exp (2 * c) * ⟪e i, B (e i)⟫_ℝ)) 0 := by
    have h := ((exp C : V →L[ℝ] V).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (B.hasDerivAt_exp_smul_apply 0 (e i))).norm_sq
    have hin : ⟪exp C (e i), exp C (B (e i))⟫_ℝ = Real.exp (2 * c) * ⟪e i, B (e i)⟫_ℝ := by
      have h2 : exp C (exp C (e i)) = Real.exp (2 * c) • e i := by
        rw [C.exp_apply_of_apply_eq_smul hc, map_smul, C.exp_apply_of_apply_eq_smul hc, smul_smul,
          ← Real.exp_eq_exp_ℝ, ← Real.exp_add, two_mul]
      rw [← real_inner_smul_left, ← h2]
      exact (hC.exp.isSymmetric _ _).symm
    simpa [hin, Function.comp_def] using h
  have hderiv := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hd A hA i (he i)).add
    ((hd (-A) hA.neg i (c := -μ i) (by simp [he])).comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      neg_zero.symm)
  have h := hlocal.hasDerivAt_eq_zero (hderiv.congr_of_eventuallyEq (.of_forall fun t ↦ by simp))
  have h2 : ∑ i, (2 * (Real.exp (2 * μ i) * ⟪e i, B (e i)⟫_ℝ) +
      2 * (Real.exp (2 * -μ i) * ⟪e i, B (e i)⟫_ℝ) * -1) =
      2 * ∑ i, (Real.exp (2 * μ i) - Real.exp (-(2 * μ i))) * ⟪e i, B (e i)⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_neg 2 (μ i)]; ring
  rw [h2] at h
  linarith

omit [FiniteDimensional ℝ V] in
/-- The norm of a self-adjoint operator is at most the largest absolute value of an eigenvalue. -/
private theorem exists_norm_le_abs {ι : Type*} [Fintype ι] [Nonempty ι] {e : OrthonormalBasis ι ℝ V}
    {μ : ι → ℝ} (he : ∀ i, A (e i) = μ i • e i) (hA : IsSelfAdjoint A) :
    ∃ i, ‖A‖ ≤ |μ i| ∧ ∀ j, |μ j| ≤ |μ i| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |μ i|) Finset.univ_nonempty
  refine ⟨i, A.opNorm_le_bound (abs_nonneg _) fun x ↦ ?_, fun j ↦ hi j (Finset.mem_univ j)⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, sq_abs, ← e.sum_sq_inner_right, ← e.sum_sq_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h : ⟪e j, A x⟫_ℝ = μ j * ⟪e j, x⟫_ℝ := by
    rw [← real_inner_smul_left, ← he]
    exact (hA.isSymmetric _ _).symm
  rw [h, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.2 (hi j (Finset.mem_univ j))) (sq_nonneg _)

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
/-- A nonzero operator lives on a nonzero space. -/
private theorem nonempty_of_ne_zero {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (hA : A ≠ 0) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hA (ContinuousLinearMap.coe_injective (e.toBasis.ext fun i ↦ h.elim i))

private theorem abs_exp_sub_exp_neg (x : ℝ) : |Real.exp (2 * x) - Real.exp (-(2 * x))| =
    Real.exp (2 * |x|) - Real.exp (-(2 * |x|)) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))]
  · rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (by linarith))), neg_sub,
      mul_neg, neg_neg]

private theorem mul_exp_sub_exp_neg (x : ℝ) :
    (Real.exp (2 * x) - Real.exp (-(2 * x))) * x =
      |Real.exp (2 * x) - Real.exp (-(2 * x))| * |x| := by
  rw [← abs_mul, eq_comm, abs_eq_self]
  rcases le_total 0 x with h | h
  · exact mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 (by linarith))) h

omit [FiniteDimensional ℝ V] in
/-- If `B` is close to `A / ‖A‖`, the sum in the first order condition is positive. -/
private theorem sum_mul_inner_pos {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {μ : ι → ℝ} (he : ∀ i, A (e i) = μ i • e i) (hA : IsSelfAdjoint A) (hA0 : A ≠ 0)
    (hB : Fintype.card ι * ‖B - ‖A‖⁻¹ • A‖ < 1) :
    0 < ∑ i, (Real.exp (2 * μ i) - Real.exp (-(2 * μ i))) * ⟪e i, B (e i)⟫_ℝ := by
  have : Nonempty ι := nonempty_of_ne_zero e hA0
  obtain ⟨j, hj, hmax⟩ := exists_norm_le_abs he hA
  have hn : 0 < ‖A‖ := norm_pos_iff.2 hA0
  set D := B - ‖A‖⁻¹ • A with hD
  set s : ι → ℝ := fun i ↦ Real.exp (2 * μ i) - Real.exp (-(2 * μ i))
  have hsj : 0 < |s j| := abs_pos.2 <| sub_ne_zero.2 fun h ↦
    abs_pos.1 (hn.trans_le hj) (by linarith [Real.exp_injective h])
  have hs (i) : |s i| ≤ |s j| := by
    simp only [s, abs_exp_sub_exp_neg]
    exact sub_le_sub (Real.exp_le_exp.2 (by linarith [hmax i]))
      (Real.exp_le_exp.2 (by linarith [hmax i]))
  have hterm (i) : |s i| * (‖A‖⁻¹ * |μ i|) - |s j| * ‖D‖ ≤ s i * ⟪e i, B (e i)⟫_ℝ := by
    have hBi : ⟪e i, B (e i)⟫_ℝ = ⟪e i, D (e i)⟫_ℝ + ‖A‖⁻¹ * μ i := by
      rw [hD, sub_apply, smul_apply, he, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, e.norm_eq_one]
      ring
    have hDi : |⟪e i, D (e i)⟫_ℝ| ≤ ‖D‖ := by
      simpa [e.norm_eq_one] using (abs_real_inner_le_norm (e i) (D (e i))).trans
        (mul_le_mul_of_nonneg_left (D.le_opNorm (e i)) (norm_nonneg _))
    have h1 : -(|s j| * ‖D‖) ≤ s i * ⟪e i, D (e i)⟫_ℝ := by
      refine (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul]
      exact mul_le_mul (hs i) hDi (abs_nonneg _) (abs_nonneg _)
    have h2 : s i * μ i = |s i| * |μ i| := mul_exp_sub_exp_neg (μ i)
    rw [hBi, mul_add, mul_left_comm (s i), h2]
    linarith
  calc 0 < |s j| * (1 - Fintype.card ι * ‖D‖) := mul_pos hsj (sub_pos.2 hB)
    _ ≤ |s j| * (‖A‖⁻¹ * |μ j|) - Fintype.card ι * (|s j| * ‖D‖) := by
      have : 1 ≤ ‖A‖⁻¹ * |μ j| := by
        rw [← inv_mul_cancel₀ hn.ne']
        exact mul_le_mul_of_nonneg_left hj (inv_nonneg.2 hn.le)
      nlinarith
    _ ≤ ∑ i, |s i| * (‖A‖⁻¹ * |μ i|) - Fintype.card ι * (|s j| * ‖D‖) :=
      sub_le_sub_right (Finset.single_le_sum (f := fun i ↦ |s i| * (‖A‖⁻¹ * |μ i|))
        (fun i _ ↦ by positivity) (Finset.mem_univ j)) _
    _ = ∑ i, (|s i| * (‖A‖⁻¹ * |μ i|) - |s j| * ‖D‖) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i

/-! ### Orbits of minimal vectors -/

/-- The size of `k * exp A`, for `k` unitary and `A` self-adjoint, is at least `‖A‖`. -/
private theorem norm_le_size {k : (V →L[ℝ] V)ˣ} (hk : k ∈ unitarySubgroup (V →L[ℝ] V)ˣ)
    (hA : IsSelfAdjoint A) : ‖A‖ ≤ size (k * TauCeti.expUnit A) := by
  obtain ⟨e, μ, he⟩ := exists_eigenbasis hA
  have hsize := size_mul_expUnit_mul_expUnit e hk hA (.zero _) 0
  simp only [smul_zero, TauCeti.expUnit_zero, mul_one, exp_zero, one_apply_eq_self] at hsize
  rcases eq_or_ne A 0 with rfl | hA0
  · rw [hsize, norm_zero]
    positivity
  have := nonempty_of_ne_zero e hA0
  obtain ⟨j, hj, -⟩ := exists_norm_le_abs he hA
  have hexp (C : V →L[ℝ] V) {c : ℝ} (hc : C (e j) = c • e j) :
      1 + 2 * c ≤ ‖exp C (e j)‖ ^ 2 := by
    rw [C.exp_apply_of_apply_eq_smul hc, norm_smul, e.norm_eq_one, mul_one, ← Real.exp_eq_exp_ℝ,
      Real.norm_eq_abs, Real.abs_exp, ← Real.exp_natCast_mul]
    simpa [add_comm] using Real.add_one_le_exp (2 * c)
  have h1 := hexp A (he j)
  have h2 := hexp (-A) (c := -μ j) (by simp [he])
  have h3 : ‖A‖ ≤ ‖exp A (e j)‖ ^ 2 + ‖exp (-A) (e j)‖ ^ 2 := by
    rcases abs_cases (μ j) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      nlinarith [sq_nonneg ‖exp A (e j)‖, sq_nonneg ‖exp (-A) (e j)‖, norm_nonneg A]
  rw [hsize]
  exact h3.trans (Finset.single_le_sum
    (f := fun i ↦ ‖exp A (e i)‖ ^ 2 + ‖exp (-A) (e i)‖ ^ 2) (fun i _ ↦ by positivity)
    (Finset.mem_univ j))

/-- Bounded polar factors form a compact set. -/
private theorem isCompact_prod_closedBall (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ)) (C : ℝ) :
    IsCompact (((G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ : Subgroup (V →L[ℝ] V)ˣ) :
      Set (V →L[ℝ] V)ˣ) ×ˢ (G.symmetricPart ∩ Metric.closedBall 0 C)) := by
  have : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper_real _
  exact (isCompact_inf_unitarySubgroup hG).prod
    ((isCompact_closedBall _ _).inter_left (isClosed_symmetricPart hG))

/-- Every element of the orbit of `v` is `k (exp A v)` with `k * exp A` of least size. -/
private theorem exists_mul_expUnit_forall_size_le (hG : G.IsRealReductiveLinearGroup)
    (hw : w ∈ MulAction.orbit G v) :
    ∃ k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ, ∃ A ∈ G.symmetricPart,
      (k : V →L[ℝ] V) (exp A v) = w ∧ ∀ B ∈ G.symmetricPart, B v = 0 → ∀ t : ℝ,
        size (k * TauCeti.expUnit A) ≤
          size (k * TauCeti.expUnit A * TauCeti.expUnit (t • B)) := by
  have hpolar := hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG.hasPolarDecomposition
  obtain ⟨⟨g₀, hg₀⟩, hgw⟩ := hw
  let S : Set (V →L[ℝ] V)ˣ := {g | g ∈ G ∧ (g : V →L[ℝ] V) v = w}
  have hS : IsClosed S := hG.isClosed.inter
    (isClosed_eq ((ContinuousLinearMap.apply ℝ V v).continuous.comp Units.continuous_val)
      continuous_const)
  have hc : IsCompact (S ∩ {g | size g ≤ size g₀}) := by
    refine ((isCompact_prod_closedBall hG.isClosed (size g₀)).image (f := fun p ↦
      p.1 * TauCeti.expUnit p.2) (continuous_fst.mul
        (TauCeti.continuous_expUnit.comp continuous_snd))).of_isClosed_subset
      (hS.inter (isClosed_le continuous_size continuous_const)) ?_
    rintro g ⟨⟨hgG, -⟩, hg⟩
    obtain ⟨k, hk, A, hA, rfl⟩ := hpolar g hgG
    exact ⟨(k, A), ⟨hk, hA, mem_closedBall_zero_iff.2
      ((norm_le_size (mem_inf.1 hk).2 (mem_symmetricPart.1 hA).1).trans hg)⟩, rfl⟩
  obtain ⟨g, ⟨⟨hgG, hgv⟩, hg⟩, hmin⟩ := hc.exists_isMinOn ⟨g₀, ⟨hg₀, hgw⟩, le_refl (size g₀)⟩
    continuous_size.continuousOn
  obtain ⟨k, hk, A, hA, rfl⟩ := hpolar g hgG
  refine ⟨k, hk, A, hA, by simpa using hgv, fun B hB hBv t ↦ ?_⟩
  by_cases h : size (k * TauCeti.expUnit A * TauCeti.expUnit (t • B)) ≤ size g₀
  · refine hmin ⟨⟨mul_mem hgG (expUnit_mem_of_mem_symmetricPart (smul_mem_symmetricPart t hB)), ?_⟩,
      h⟩
    have htB : exp (t • B) v = v := ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp [hBv])
    rw [Units.val_mul, mul_apply_eq_comp, TauCeti.expUnit_coe, htB, hgv]
  · exact hg.trans (not_le.1 h).le

/-- The bounded part of the orbit of a minimal vector `v` consists of vectors `k (exp A v)` with
`A` bounded. -/
private theorem exists_forall_mem_orbit_exists_norm_le (hG : G.IsRealReductiveLinearGroup)
    (hv : v ∈ G.minimalVectors) (R : ℝ) :
    ∃ C : ℝ, ∀ w ∈ MulAction.orbit G v, ‖w‖ ≤ R →
      ∃ k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ, ∃ A ∈ G.symmetricPart, ‖A‖ ≤ C ∧
        (k : V →L[ℝ] V) (exp A v) = w := by
  by_contra! hcon
  choose w hw hwR hwC using fun n : ℕ ↦ hcon n
  choose k hk A hA hAw hmin using fun n ↦ exists_mul_expUnit_forall_size_le hG (hw n)
  have hAn (n : ℕ) : (n : ℝ) < ‖A n‖ := not_le.1 fun h ↦ hwC n (k n) (hk n) (A n) (hA n) h (hAw n)
  have hA0 (n : ℕ) : A n ≠ 0 := norm_pos_iff.1 ((Nat.cast_nonneg n).trans_lt (hAn n))
  have hsa (n : ℕ) : IsSelfAdjoint (A n) := (mem_symmetricPart.1 (hA n)).1
  -- A subsequence of the normalized operators converges to `B` in the symmetric part.
  have : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper_real _
  obtain ⟨B, hB1, φ, hφ, hφB⟩ := (isCompact_sphere (0 : V →L[ℝ] V) 1).tendsto_subseq
    (x := fun n ↦ ‖A n‖⁻¹ • A n) fun n ↦ by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hA0 n))]
  have hBp : B ∈ G.symmetricPart := (isClosed_symmetricPart hG.isClosed).mem_of_tendsto hφB
    (.of_forall fun n ↦ smul_mem_symmetricPart _ (hA _))
  have hBsa : IsSelfAdjoint B := (mem_symmetricPart.1 hBp).1
  -- By monotonicity along exponential lines, `exp (t B) v` is bounded for `0 ≤ t`.
  have hBv : B v = 0 := by
    refine hBsa.isSymmetric.apply_eq_zero_of_forall_norm_exp_smul_apply_le
      (mem_minimalVectors.1 hv B hBp) (C := R) fun t ht ↦ ?_
    have hlim : Tendsto (fun n ↦ ‖exp (t • ‖A (φ n)‖⁻¹ • A (φ n)) v‖) atTop
        (𝓝 ‖exp (t • B) v‖) := by
      have hc : Continuous fun C : V →L[ℝ] V ↦ ‖exp (t • C) v‖ :=
        ((ContinuousLinearMap.apply ℝ V v).continuous.comp
          (exp_continuous.comp (continuous_const_smul t))).norm
      exact (hc.tendsto B).comp hφB
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
    have hin : ⟪(‖A (φ n)‖⁻¹ • A (φ n)) v, v⟫_ℝ = 0 :=
      mem_minimalVectors.1 hv _ (smul_mem_symmetricPart _ (hA _))
    have htn : t ≤ ‖A (φ n)‖ := (Nat.ceil_le.1 (hn.trans (hφ.id_le n))).trans (hAn _).le
    refine (((IsSelfAdjoint.all _).smul
      (hsa _)).isSymmetric.norm_exp_smul_apply_le_of_inner_eq_zero hin ht htn).trans ?_
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 (hA0 _)),
      ← ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq.1
        (mem_inf.1 (hk (φ n))).2, hAw]
    exact hwR _
  -- The first order condition for `B` fails when `A n / ‖A n‖` is close to `B`.
  have hD : Tendsto (fun n ↦ (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ) *
      ‖B - ‖A (φ n)‖⁻¹ • A (φ n)‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := B)).sub hφB).norm.const_mul
      (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ)
  obtain ⟨n, hn⟩ := (hD.eventually_lt_const one_pos).exists
  obtain ⟨e, μ, he⟩ := exists_eigenbasis (hsa (φ n))
  exact (sum_mul_inner_pos he (hsa _) (hA0 _) hn).ne'
    (sum_mul_inner_eq_zero he (mem_inf.1 (hk _)).2 (hsa _) hBsa (hmin _ B hBp hBv))

namespace IsRealReductiveLinearGroup

/-- **The orbit of a minimal vector is closed**, for a real reductive linear group on a
finite-dimensional real inner product space. -/
theorem isClosed_orbit_of_mem_minimalVectors (hG : G.IsRealReductiveLinearGroup)
    (hv : v ∈ G.minimalVectors) : IsClosed (MulAction.orbit G v) := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  obtain ⟨C, hC⟩ := exists_forall_mem_orbit_exists_norm_le hG hv (‖z‖ + 1)
  let T : Set V := (fun p : (V →L[ℝ] V)ˣ × (V →L[ℝ] V) ↦ (p.1 : V →L[ℝ] V) (exp p.2 v)) ''
    (((G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ : Subgroup (V →L[ℝ] V)ˣ) : Set (V →L[ℝ] V)ˣ) ×ˢ
      (G.symmetricPart ∩ Metric.closedBall 0 C))
  have hT : IsClosed T := ((isCompact_prod_closedBall hG.isClosed C).image
    ((Units.continuous_val.comp continuous_fst).clm_apply
      ((exp_continuous.comp continuous_snd).clm_apply continuous_const))).isClosed
  have hzT : z ∈ T := by
    rw [← hT.closure_eq]
    refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
    obtain ⟨w, ⟨hwU, hwz⟩, hw⟩ := mem_closure_iff_nhds.1 hz _
      (inter_mem hU (Metric.ball_mem_nhds z one_pos))
    have hwR : ‖w‖ ≤ ‖z‖ + 1 := by
      linarith [norm_le_norm_add_norm_sub' w z, (mem_ball_iff_norm.1 hwz).le]
    obtain ⟨k, hk, A, hA, hAC, h⟩ := hC w hw hwR
    exact ⟨w, hwU, (k, A), ⟨hk, hA, mem_closedBall_zero_iff.2 hAC⟩, h⟩
  obtain ⟨⟨k, A⟩, ⟨hk, hA, -⟩, rfl⟩ := hzT
  exact ⟨⟨k * TauCeti.expUnit A, mul_mem (mem_inf.1 hk).1 (expUnit_mem_of_mem_symmetricPart hA)⟩,
    congr($(TauCeti.expUnit_coe A) v) |> congrArg (k : V →L[ℝ] V)⟩

/-- **The real Kempf–Ness theorem.** For a real reductive linear group on a finite-dimensional real
inner product space, an orbit is closed exactly when it contains a minimal vector. -/
theorem isClosed_orbit_iff (hG : G.IsRealReductiveLinearGroup) (v : V) :
    IsClosed (MulAction.orbit G v) ↔ (MulAction.orbit G v ∩ G.minimalVectors).Nonempty := by
  constructor
  · intro h
    obtain ⟨w, hw, hwmin, -⟩ := G.exists_mem_closure_orbit_mem_minimalVectors_forall_norm_le v
    exact ⟨w, h.closure_eq ▸ hw, hwmin⟩
  · rintro ⟨w, hwv, hw⟩
    rw [← MulAction.orbit_eq_iff.2 hwv]
    exact hG.isClosed_orbit_of_mem_minimalVectors hw

/-- The isometries in a real reductive linear group preserve the minimal vectors. -/
theorem apply_mem_minimalVectors (hG : G.IsRealReductiveLinearGroup) (hv : v ∈ G.minimalVectors)
    {k : (V →L[ℝ] V)ˣ} (hk : k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ) :
    (k : V →L[ℝ] V) v ∈ G.minimalVectors := by
  obtain ⟨hkG, hkU⟩ := mem_inf.1 hk
  refine mem_minimalVectors_of_forall_norm_le fun g hg ↦ ?_
  rw [ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq.1 hkU]
  simpa using norm_le_norm_apply_of_mem_minimalVectors hG.hasPolarDecomposition hv (mul_mem hg hkG)

/-- **The minimal vectors in an orbit form one orbit of `K`.** For a real reductive linear group `G`
on a finite-dimensional real inner product space, the minimal vectors in the orbit of a minimal
vector `w` are the images of `w` under the isometries in `G`. -/
theorem orbit_inter_minimalVectors (hG : G.IsRealReductiveLinearGroup)
    (hw : w ∈ MulAction.orbit G v ∩ G.minimalVectors) :
    MulAction.orbit G v ∩ G.minimalVectors =
      MulAction.orbit (G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ : Subgroup (V →L[ℝ] V)ˣ) w := by
  obtain ⟨hwv, hwmin⟩ := hw
  rw [← MulAction.orbit_eq_iff.2 hwv]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨g, hg⟩, rfl⟩, hu⟩
    obtain ⟨k, hk, A, hA, rfl⟩ :=
      hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG.hasPolarDecomposition g hg
    have hgw : ((k * TauCeti.expUnit A : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) w =
        (k : V →L[ℝ] V) (exp A w) := by
      rw [Units.val_mul, TauCeti.expUnit_coe, mul_apply_eq_comp]
    -- Both vectors have least norm in the orbit, so `exp A` preserves the norm of `w`.
    have h := norm_le_norm_apply_of_mem_minimalVectors hG.hasPolarDecomposition hu (inv_mem hg)
    have hinv : ((k * TauCeti.expUnit A)⁻¹ : (V →L[ℝ] V)ˣ) •
        ((k * TauCeti.expUnit A : (V →L[ℝ] V)ˣ) • w) = w := inv_smul_smul _ _
    have h' : ‖exp A w‖ ≤ ‖w‖ := by
      rw [← ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq.1 (mem_inf.1 hk).2,
        ← hgw]
      exact h.trans_eq (congrArg norm hinv)
    have hA0 := (mem_symmetricPart.1 hA).1.isSymmetric.apply_eq_zero_of_norm_exp_apply_le
      (mem_minimalVectors.1 hwmin A hA) h'
    exact ⟨⟨k, hk⟩, (hgw.trans (congrArg (k : V →L[ℝ] V)
      (ContinuousLinearMap.exp_apply_of_apply_eq_zero hA0))).symm⟩
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    exact ⟨⟨⟨k, (mem_inf.1 hk).1⟩, rfl⟩, hG.apply_mem_minimalVectors hwmin hk⟩

end IsRealReductiveLinearGroup

end Subgroup
