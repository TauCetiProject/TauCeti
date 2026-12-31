/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.KempfNess.RealReductive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.InnerProductSpace.Adjoint.Unitary
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Eigenbasis
import TauCeti.Analysis.InnerProductSpace.Symmetric.Exponential
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Order.Filter.Extr
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# The Kempf–Ness theorem for real reductive linear groups: closed orbits

Let `G` be a real reductive linear group on a finite-dimensional real inner product space `V`, let
`K` be the group of isometries in `G` and `𝔭` the symmetric part of `G`. This file proves that an
orbit of `G` is closed exactly when it contains a minimal vector
(`Subgroup.IsRealReductiveLinearGroup.isClosed_orbit_iff`), and that the minimal vectors of an orbit
then form one orbit of `K`
(`Subgroup.HasPolarDecomposition.orbit_inter_minimalVectors`).

If the orbit is closed, it contains a vector of least norm, which is minimal. Conversely let `v` be
minimal. Among the `g ∈ G` with a given value `g v`, choose one that minimizes
`tr (g† g) + tr ((g† g)⁻¹)`, and write `g = k * exp A` with `k ∈ K` and `A ∈ 𝔭`. The first order
condition is

  `∑ i, sinh (2 μ i) * ⟪e i, B (e i)⟫ = 0` for every `B ∈ 𝔭` with `B v = 0`,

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
* `Subgroup.HasPolarDecomposition.orbit_inter_minimalVectors`: the minimal vectors in the orbit of a
  minimal vector `w` are the elements of `K w`.

## References

* C. Böhm and R. A. Lafuente, *Real geometric invariant theory*, in *Differential geometry in
  the large*, London Math. Soc. Lecture Note Ser. 463, Cambridge University Press (2021),
  Theorem 1.1. The proof of closedness given there is different.
* R. W. Richardson and P. J. Slodowy, *Minimum vectors for real reductive algebraic groups*,
  J. London Math. Soc. (2) 42 (1990), 409–429.
-/

public section

open NormedSpace Set Filter Topology
open TauCeti.UnitarilyInvariantSeminorm (frobenius sq_frobenius_apply)
open scoped InnerProductSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [CompleteSpace V] {G : Subgroup (V →L[ℝ] V)ˣ} {A B : V →L[ℝ] V} {v w : V}

/-! ### The size of an invertible operator -/

/-- The sum of the squares of the Hilbert–Schmidt norms of `g` and of the adjoint of `g⁻¹`. -/
private noncomputable def size (g : (V →L[ℝ] V)ˣ) : ℝ :=
  frobenius ℝ V V (g : V →L[ℝ] V) ^ 2 +
    frobenius ℝ V V (star ((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) : V →L[ℝ] V) ^ 2

private theorem size_eq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) (g : (V →L[ℝ] V)ˣ) :
    size g = ∑ i, (‖(g : V →L[ℝ] V) (e i)‖ ^ 2 +
      ‖star ((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) (e i)‖ ^ 2) := by
  rw [size, sq_frobenius_apply e, sq_frobenius_apply e, ← Finset.sum_add_distrib]
  simp only [ContinuousLinearMap.coe_coe]

private theorem continuous_size : Continuous (size : (V →L[ℝ] V)ˣ → ℝ) := by
  have : Continuous fun g : (V →L[ℝ] V)ˣ ↦ (g : V →L[ℝ] V) := Units.continuous_val
  have : Continuous fun g : (V →L[ℝ] V)ˣ ↦ star ((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) :=
    (Units.continuous_val.comp continuous_inv).star
  simp only [funext (size_eq (stdOrthonormalBasis ℝ V))]
  fun_prop

omit [FiniteDimensional ℝ V] in
/-- The adjoint of the inverse of `exp A` is `exp (-A)`, for `A` self-adjoint. -/
private theorem star_val_inv_expUnit (hA : IsSelfAdjoint A) :
    star (((TauCeti.expUnit A)⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) = exp (-A) := by
  rw [← TauCeti.expUnit_neg, TauCeti.expUnit_coe, hA.neg.exp.star_eq]

/-- The size of `k * exp A * exp (t B)`, for `k` unitary and `A`, `B` self-adjoint. -/
private theorem size_mul_expUnit_mul_expUnit {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    {k : (V →L[ℝ] V)ˣ} (hk : k ∈ unitarySubgroup (V →L[ℝ] V)ˣ) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (t : ℝ) :
    size (k * TauCeti.expUnit A * TauCeti.expUnit (t • B)) =
      ∑ i, (‖exp A (exp (t • B) (e i))‖ ^ 2 + ‖exp (-A) (exp ((-t) • B) (e i))‖ ^ 2) := by
  have hkn := ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq.1 hk
  have hB' := (IsSelfAdjoint.all t).smul hB
  simp only [size_eq e, mul_inv_rev, Units.val_mul, star_mul,
    Units.star_inv_eq_of_mem_unitary (TauCeti.mem_unitary_units_iff.1 hk), star_val_inv_expUnit hA,
    star_val_inv_expUnit hB', TauCeti.expUnit_coe, mul_apply_eq_comp, hkn, neg_smul]

/-! ### The first order condition -/

/-- If the size of `k * exp A` is least among the `k * exp A * exp (t B)`, then
`∑ i, sinh (2 μ i) * ⟪e i, B (e i)⟫ = 0`, for an orthonormal eigenbasis `e` of `A`. -/
private theorem sum_mul_inner_eq_zero {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {μ : ι → ℝ} (he : ∀ i, A (e i) = μ i • e i) {k : (V →L[ℝ] V)ˣ}
    (hk : k ∈ unitarySubgroup (V →L[ℝ] V)ˣ) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hmin : ∀ t : ℝ, size (k * TauCeti.expUnit A) ≤
      size (k * TauCeti.expUnit A * TauCeti.expUnit (t • B))) :
    ∑ i, Real.sinh (2 * μ i) * ⟪e i, B (e i)⟫_ℝ = 0 := by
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
        simp only [C.exp_apply_of_apply_eq_smul hc, map_smul, smul_smul, ← Real.exp_eq_exp_ℝ,
          ← Real.exp_add, two_mul]
      rw [← real_inner_smul_left, ← h2]
      exact (hC.exp.isSymmetric _ _).symm
    simp only [Function.comp_def, zero_smul, exp_zero, one_apply_eq_self] at h
    rwa [hin] at h
  have hderiv := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hd A hA i (he i)).add
    ((hd (-A) hA.neg i (c := -μ i) (by simp [he])).comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      neg_zero.symm)
  have h := hlocal.hasDerivAt_eq_zero (hderiv.congr_of_eventuallyEq (.of_forall fun t ↦ by simp))
  have h2 : ∑ i, (2 * (Real.exp (2 * μ i) * ⟪e i, B (e i)⟫_ℝ) +
      2 * (Real.exp (2 * -μ i) * ⟪e i, B (e i)⟫_ℝ) * -1) =
      4 * ∑ i, Real.sinh (2 * μ i) * ⟪e i, B (e i)⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_neg 2 (μ i), Real.sinh_eq]; ring
  rw [h2] at h
  linarith

/-! ### Orbits of minimal vectors -/

/-- The size of `k * exp A`, for `k` unitary and `A` self-adjoint, is at least `‖A‖`. -/
private theorem norm_le_size {k : (V →L[ℝ] V)ˣ} (hk : k ∈ unitarySubgroup (V →L[ℝ] V)ˣ)
    (hA : IsSelfAdjoint A) : ‖A‖ ≤ size (k * TauCeti.expUnit A) := by
  let e := hA.isSymmetric.eigenvectorBasis rfl
  let μ := hA.isSymmetric.eigenvalues rfl
  have he (i) : A (e i) = μ i • e i := hA.isSymmetric.apply_eigenvectorBasis rfl i
  have hsize := size_mul_expUnit_mul_expUnit e hk hA (.zero _) 0
  simp only [smul_zero, TauCeti.expUnit_zero, mul_one, exp_zero, one_apply_eq_self] at hsize
  rcases eq_or_ne A 0 with rfl | hA0
  · rw [hsize, norm_zero]
    positivity
  obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero hA0
  have : Nontrivial V := nontrivial_of_ne _ _ hx
  obtain ⟨j, hj, -⟩ := e.exists_opNorm_eq_of_eigenbasis he
  rw [Real.norm_eq_abs] at hj
  have hexp {C : V →L[ℝ] V} (hC : IsSelfAdjoint C) {c : ℝ} (hc : C (e j) = c • e j) :
      1 + 2 * c ≤ ‖exp C (e j)‖ ^ 2 := by
    simpa only [hc, real_inner_smul_left, real_inner_self_eq_norm_sq, e.norm_eq_one, one_pow,
      mul_one] using hC.isSymmetric.norm_sq_add_two_mul_inner_le_norm_exp_apply_sq (e j)
  have h1 := hexp hA (he j)
  have h2 := hexp hA.neg (c := -μ j) (by simp [he])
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
  exact (ContinuousLinearMap.isCompact_inf_unitarySubgroup_of_isClosed hG).prod
    ((isCompact_closedBall _ _).inter_left (isClosed_symmetricPart hG))

/-- Every element of the orbit of `v` is `k (exp A v)`, with `k` an isometry in `G` and `A` in the
symmetric part of `G`, such that right multiplication of `k * exp A` by `exp (t B)` does not
decrease the size, for every `B` in the symmetric part of `G` with `B v = 0`. -/
private theorem exists_mul_expUnit_forall_size_le (hG : G.IsRealReductiveLinearGroup)
    (hw : w ∈ MulAction.orbit G v) :
    ∃ k ∈ G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ, ∃ A ∈ G.symmetricPart,
      (k : V →L[ℝ] V) (exp A v) = w ∧ ∀ B ∈ G.symmetricPart, B v = 0 → ∀ t : ℝ,
        size (k * TauCeti.expUnit A) ≤
          size (k * TauCeti.expUnit A * TauCeti.expUnit (t • B)) := by
  have hpolar := hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG.hasPolarDecomposition
  obtain ⟨⟨g₀, hg₀⟩, hgw⟩ := hw
  simp only [smul_eq_apply] at hgw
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
  rw [inter_ofPred_eq_sep] at hmin
  have hminS : IsMinOn size S g := (TauCeti.isMinOn_sublevel_iff hg).1 hmin
  obtain ⟨k, hk, A, hA, rfl⟩ := hpolar g hgG
  refine ⟨k, hk, A, hA, by simpa using hgv, fun B hB hBv t ↦ ?_⟩
  refine hminS ⟨mul_mem hgG (expUnit_mem_of_mem_symmetricPart (smul_mem_symmetricPart t hB)), ?_⟩
  have htB : exp (t • B) v = v := ContinuousLinearMap.exp_apply_of_apply_eq_zero (by simp [hBv])
  rw [Units.val_mul, mul_apply_eq_comp, TauCeti.expUnit_coe, htB, hgv]

omit [FiniteDimensional ℝ V] in
/-- Let `v` be a minimal vector of a closed group `G`, and let `A n` be elements of the symmetric
part of `G` whose norms tend to infinity and for which `A n / ‖A n‖` converges to `B`. If the
vectors `exp (A n) v` are bounded, then `B v = 0`. -/
private theorem apply_eq_zero_of_tendsto_inv_norm_smul (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ))
    (hv : v ∈ G.minimalVectors) {A : ℕ → V →L[ℝ] V} (hA : ∀ n, A n ∈ G.symmetricPart)
    (hAn : Tendsto (fun n ↦ ‖A n‖) atTop atTop)
    (hAB : Tendsto (fun n ↦ ‖A n‖⁻¹ • A n) atTop (𝓝 B)) {R : ℝ} (hR : ∀ n, ‖exp (A n) v‖ ≤ R) :
    B v = 0 := by
  have hB : B ∈ G.symmetricPart := (isClosed_symmetricPart hG).mem_of_tendsto hAB
    (.of_forall fun n ↦ smul_mem_symmetricPart _ (hA n))
  -- By monotonicity along exponential lines, `exp (t B) v` is bounded for `0 ≤ t`.
  refine (mem_symmetricPart.1 hB).1.isSymmetric.apply_eq_zero_of_forall_norm_exp_smul_apply_le
    (mem_minimalVectors.1 hv B hB).ge (C := R) fun t ht ↦ ?_
  have hc : Continuous fun C : V →L[ℝ] V ↦ ‖exp (t • C) v‖ :=
    ((ContinuousLinearMap.apply ℝ V v).continuous.comp
      (exp_continuous.comp (continuous_const_smul t))).norm
  refine le_of_tendsto ((hc.tendsto B).comp hAB) ?_
  filter_upwards [hAn.eventually_ge_atTop t, hAn.eventually_gt_atTop 0] with n htn h0
  have hn := smul_mem_symmetricPart ‖A n‖⁻¹ (hA n)
  refine ((mem_symmetricPart.1 hn).1.isSymmetric.norm_exp_smul_apply_le_of_inner_nonneg
    (mem_minimalVectors.1 hv _ hn).ge ht htn).trans ?_
  rw [smul_inv_smul₀ h0.ne']
  exact hR n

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
  obtain ⟨B, -, φ, hφ, hφB⟩ := (isCompact_sphere (0 : V →L[ℝ] V) 1).tendsto_subseq
    (x := fun n ↦ ‖A n‖⁻¹ • A n) fun n ↦ by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hA0 n))]
  have hBp : B ∈ G.symmetricPart := (isClosed_symmetricPart hG.isClosed).mem_of_tendsto hφB
    (.of_forall fun n ↦ smul_mem_symmetricPart _ (hA _))
  have hBsa : IsSelfAdjoint B := (mem_symmetricPart.1 hBp).1
  have hBv : B v = 0 := apply_eq_zero_of_tendsto_inv_norm_smul hG.isClosed hv (fun n ↦ hA (φ n))
    (tendsto_atTop_mono (fun n ↦ (hAn (φ n)).le)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)) hφB (R := R) fun n ↦ by
      rw [← ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq.1
        (mem_inf.1 (hk (φ n))).2, hAw]
      exact hwR _
  -- The first order condition for `B` fails when `A n / ‖A n‖` is close to `B`.
  have hD : Tendsto (fun n ↦ (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ) *
      ‖B - ‖A (φ n)‖⁻¹ • A (φ n)‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := B)).sub hφB).norm.const_mul
      (Fintype.card (Fin (Module.finrank ℝ V)) : ℝ)
  obtain ⟨n, hn⟩ := (hD.eventually_lt_const one_pos).exists
  have he := (hsa (φ n)).isSymmetric.apply_eigenvectorBasis rfl
  have hsinh : StrictMono fun x : ℝ ↦ Real.sinh (2 * x) :=
    fun _ _ h ↦ Real.sinh_lt_sinh.2 (by linarith)
  exact (OrthonormalBasis.sum_mul_inner_pos_of_eigenbasis _ he (hA0 _) hsinh
    (fun x ↦ by rw [mul_neg, Real.sinh_neg]) hn).ne'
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
    by simp only [smul_eq_apply, Units.val_mul, TauCeti.expUnit_coe, mul_apply_eq_comp]⟩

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

end IsRealReductiveLinearGroup

omit [FiniteDimensional ℝ V] in
/-- **The minimal vectors in an orbit form one orbit of `K`.** For a subgroup `G` of `GL(V)` with a
polar decomposition, on a real Hilbert space `V`, the minimal vectors in the orbit of a minimal
vector `w` are the images of `w` under the isometries in `G`. In particular this holds for every
real reductive linear group. -/
theorem HasPolarDecomposition.orbit_inter_minimalVectors (hG : G.HasPolarDecomposition)
    (hw : w ∈ MulAction.orbit G v ∩ G.minimalVectors) :
    MulAction.orbit G v ∩ G.minimalVectors =
      MulAction.orbit (G ⊓ unitarySubgroup (V →L[ℝ] V)ˣ : Subgroup (V →L[ℝ] V)ˣ) w := by
  obtain ⟨hwv, hwmin⟩ := hw
  rw [← MulAction.orbit_eq_iff.2 hwv]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨g, hg⟩, rfl⟩, hu⟩
    obtain ⟨k, hk, A, hA, rfl⟩ := hasPolarDecomposition_iff_exists_mul_expUnit_eq.1 hG g hg
    simp only [smul_eq_apply] at hu ⊢
    -- Both vectors have least norm in the orbit, so `exp A` preserves the norm of `w`.
    have h := norm_le_norm_apply_of_mem_minimalVectors hG hu (inv_mem hg)
    rw [ContinuousLinearMap.units_inv_apply_apply, Units.val_mul, mul_apply_eq_comp,
      TauCeti.expUnit_coe,
      ContinuousLinearMap.mem_unitarySubgroup_iff_forall_norm_apply_eq.1 (mem_inf.1 hk).2] at h
    have hA0 := (mem_symmetricPart.1 hA).1.isSymmetric.apply_eq_zero_of_norm_exp_apply_le
      (mem_minimalVectors.1 hwmin A hA).ge h
    rw [Units.val_mul, mul_apply_eq_comp, TauCeti.expUnit_coe,
      ContinuousLinearMap.exp_apply_of_apply_eq_zero hA0]
    exact ⟨⟨k, hk⟩, by simp only [smul_eq_apply]⟩
  · rintro _ ⟨⟨k, hk⟩, rfl⟩
    simp only [smul_eq_apply]
    exact ⟨⟨⟨k, (mem_inf.1 hk).1⟩, by simp only [smul_eq_apply]⟩,
      apply_mem_minimalVectors hwmin hk⟩

end Subgroup
