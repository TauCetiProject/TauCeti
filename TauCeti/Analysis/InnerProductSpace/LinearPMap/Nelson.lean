/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
public import TauCeti.Analysis.Normed.Operator.LinearPMap.AnalyticVector
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Complex.IPow
import TauCeti.Analysis.InnerProductSpace.ExponentialSeries
import TauCeti.Analysis.SpecificLimits.ExponentialSeries

/-!
# Nelson's analytic vector theorem

A symmetric partially defined linear map on a real or complex Hilbert space whose analytic vectors
are dense is essentially self-adjoint
(`LinearPMap.IsFormalAdjoint.isSelfAdjoint_closure_of_dense_analyticVectors`).

The proof constructs no self-adjoint extension. Let `v : ℕ → F` be a sequence in a Hilbert space
with `⟪v m, v (n + 1)⟫ = -⟪v (m + 1), v n⟫`, the relation satisfied by the orbit `v n = Tⁿ x` of a
skew-symmetric `T`, and suppose that `∑ rⁿ / n! ‖v n‖` converges for some `r > 0`. For `0 < t < r`
the exponential series `w k = ∑ tⁿ / n! v (n + k)`, formally `exp (t T) v k`, then converges for
every `k` and defines a sequence with the same relation and the same norms `‖w k‖ = ‖v k‖`.
The construction can therefore be repeated with the same `t` any number of times. A continuous
linear functional `L` with `L (v (n + 1)) = L (v n)` is multiplied by `exp t > 1` at each step while
`‖L (w 0)‖` stays bounded by `‖L‖ ‖v 0‖`, so `L (v 0) = 0`.

To treat real and complex scalars together, this is applied in the `L²` product `E × E` to the
orbits of `T (x, y) = (-S y, S x)`, the operator `i S` in real coordinates. It shows that the pair
shift of `S` has dense range, which is the criterion
`LinearPMap.IsFormalAdjoint.isSelfAdjoint_closure_of_denseRange_pairShift`.

## Main results

* `LinearPMap.IsFormalAdjoint.isSelfAdjoint_closure_of_dense_analyticVectors`: **Nelson's analytic
  vector theorem**.
* `LinearPMap.isSelfAdjoint_closure_domRestrict_of_forall_isAnalyticVector`: the restriction of a
  partial linear map to a dense invariant submodule of analytic vectors on which it is symmetric is
  essentially self-adjoint.

## References

* E. Nelson, *Analytic vectors*, Annals of Mathematics 70 (1959), 572–615, Lemma 5.1.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Theorem X.39.
-/

public section

noncomputable section

open Finset
open scoped InnerProductSpace Nat

namespace LinearPMap

section Sequence

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-! ### Iterated exponential steps along a skew-symmetric sequence -/

variable (𝕜) in
/-- The sequence `k ↦ ∑ tⁿ / n! v (n + k)`; for an orbit `v k = Tᵏ x` it is `exp (t T) v k`. -/
private def expStep (t : ℝ) (v : ℕ → F) (k : ℕ) : F :=
  ∑' n, ((t ^ n / n ! : ℝ) : 𝕜) • v (n + k)

variable {t : ℝ} {v : ℕ → F}

private theorem summable_smul_comp_add [CompleteSpace F]
    (hs : ∀ k, Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖) (k : ℕ) :
    Summable fun n ↦ ((t ^ n / n ! : ℝ) : 𝕜) • v (n + k) :=
  Summable.of_norm <| by
    simpa only [norm_smul, RCLike.norm_ofReal, abs_mul, abs_norm] using (hs k).abs

/-- One exponential step preserves all the norms of the sequence. -/
private theorem norm_expStep [CompleteSpace F]
    (hv : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = -⟪v (m + 1), v n⟫_𝕜)
    (hs : ∀ k, Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖) (k : ℕ) :
    ‖expStep 𝕜 t v k‖ = ‖v k‖ :=
  (hs k).norm_tsum_pow_div_factorial_smul_comp_add hv

/-- One exponential step preserves skew-symmetry of the sequence. -/
private theorem inner_expStep_succ [CompleteSpace F]
    (hv : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = -⟪v (m + 1), v n⟫_𝕜)
    (hs : ∀ k, Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖) (m n : ℕ) :
    ⟪expStep 𝕜 t v m, expStep 𝕜 t v (n + 1)⟫_𝕜 =
      -⟪expStep 𝕜 t v (m + 1), expStep 𝕜 t v n⟫_𝕜 :=
  (summable_smul_comp_add hs m).inner_tsum_smul_comp_add_succ (summable_smul_comp_add hs (m + 1))
    (summable_smul_comp_add hs n) (summable_smul_comp_add hs (n + 1)) hv

/-- One exponential step multiplies a functional that is constant on the sequence by `exp t`. -/
private theorem apply_expStep [CompleteSpace F]
    (hs : ∀ k, Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖) {L : F →L[𝕜] 𝕜}
    (hL : ∀ n, L (v (n + 1)) = L (v n)) (k : ℕ) :
    L (expStep 𝕜 t v k) = (Real.exp t : 𝕜) * L (v k) := by
  have hconst (n : ℕ) : L (v (n + k)) = L (v k) := by
    induction n with
    | zero => rw [Nat.zero_add]
    | succ n ih => rw [Nat.add_right_comm, hL, ih]
  have h₁ : HasSum (fun n ↦ L (((t ^ n / n ! : ℝ) : 𝕜) • v (n + k))) (L (expStep 𝕜 t v k)) :=
    (summable_smul_comp_add hs k).hasSum.mapL L
  have hexp : HasSum (fun n : ℕ ↦ t ^ n / n !) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h₂ : HasSum (fun n : ℕ ↦ ((t ^ n / n ! : ℝ) : 𝕜) * L (v k)) ((Real.exp t : 𝕜) * L (v k)) :=
    ((RCLike.hasSum_ofReal 𝕜).2 hexp).mul_right _
  refine h₁.unique ?_
  simpa only [_root_.map_smul, smul_eq_mul, hconst] using h₂

/-- A continuous functional that is constant on a skew-symmetric sequence with convergent
exponential series vanishes on it. -/
private theorem apply_zero_eq_zero_of_skew [CompleteSpace F] (ht : 0 < t)
    (hv : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = -⟪v (m + 1), v n⟫_𝕜)
    (hs : ∀ k, Summable fun n ↦ t ^ n / n ! * ‖v (n + k)‖) {L : F →L[𝕜] 𝕜}
    (hL : ∀ n, L (v (n + 1)) = L (v n)) : L (v 0) = 0 := by
  -- After `j` exponential steps the functional has grown by `exp t ^ j`, the vector not at all.
  have hgrowth (j : ℕ) : ∀ u : ℕ → F, (∀ m n, ⟪u m, u (n + 1)⟫_𝕜 = -⟪u (m + 1), u n⟫_𝕜) →
      (∀ k, Summable fun n ↦ t ^ n / n ! * ‖u (n + k)‖) → (∀ n, L (u (n + 1)) = L (u n)) →
      Real.exp t ^ j * ‖L (u 0)‖ ≤ ‖L‖ * ‖u 0‖ := by
    induction j with
    | zero =>
      intro u _ _ _
      rw [pow_zero, one_mul]
      exact L.le_opNorm _
    | succ j ih =>
      intro u hu hus hLu
      have hstep := ih (expStep 𝕜 t u) (inner_expStep_succ hu hus)
        (fun k ↦ by simpa only [norm_expStep hu hus] using hus k)
        (fun n ↦ by rw [apply_expStep hus hLu, apply_expStep hus hLu, hLu])
      rwa [norm_expStep hu hus, apply_expStep hus hLu, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (Real.exp_pos t), ← mul_assoc, ← pow_succ] at hstep
  exact norm_eq_zero.1 <| TauCeti.eq_zero_of_forall_pow_mul_le (Real.one_lt_exp_iff.2 ht)
    (norm_nonneg _) fun j ↦ hgrowth j v hv hs hL

end Sequence

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {S : E →ₗ.[𝕜] E}

/-! ### Orbits of `i S` in real coordinates -/

/-- The orbit of `(v 0, 0)` under `(x, y) ↦ (-S y, S x)`, for an orbit `v` of `S`. -/
private def rotatedOrbit (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (v : ℕ → E) (n : ℕ) : WithLp 2 (E × E) :=
  WithLp.toLp 2 ((((Complex.I ^ n).re : ℝ) : 𝕜) • v n, (((Complex.I ^ n).im : ℝ) : 𝕜) • v n)

private theorem norm_rotatedOrbit (v : ℕ → E) (n : ℕ) : ‖rotatedOrbit 𝕜 v n‖ = ‖v n‖ := by
  have hI : (Complex.I ^ n).re ^ 2 + (Complex.I ^ n).im ^ 2 = 1 := by
    have h := Complex.normSq_apply (Complex.I ^ n)
    rw [map_pow, Complex.normSq_I, one_pow] at h
    rw [sq, sq, ← h]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [rotatedOrbit, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, RCLike.norm_ofReal, mul_pow, sq_abs]
  rw [← add_mul, hI, one_mul]

private theorem inner_rotatedOrbit_succ {v : ℕ → E}
    (hv : ∀ m n, ⟪v m, v (n + 1)⟫_𝕜 = ⟪v (m + 1), v n⟫_𝕜) (m n : ℕ) :
    ⟪rotatedOrbit 𝕜 v m, rotatedOrbit 𝕜 v (n + 1)⟫_𝕜 =
      -⟪rotatedOrbit 𝕜 v (m + 1), rotatedOrbit 𝕜 v n⟫_𝕜 := by
  simp only [rotatedOrbit, WithLp.prod_inner_apply, inner_smul_left, inner_smul_right,
    Complex.re_I_pow_succ, Complex.im_I_pow_succ, _root_.map_neg, RCLike.conj_ofReal, hv]
  ring

/-- If `S† p = -q` and `S† q = p` weakly, then `p` is orthogonal to the analytic vectors of the
symmetric map `S`. -/
private theorem IsFormalAdjoint.inner_eq_zero_of_isAnalyticVector [CompleteSpace E]
    (hS : S.IsFormalAdjoint S) {p q : E} (hp : ∀ y : S.domain, ⟪p, S y⟫_𝕜 = -⟪q, (y : E)⟫_𝕜)
    (hq : ∀ y : S.domain, ⟪q, S y⟫_𝕜 = ⟪p, (y : E)⟫_𝕜) {x : E} (hx : S.IsAnalyticVector x) :
    ⟪p, x⟫_𝕜 = 0 := by
  obtain ⟨v, rfl, hv, r, hr, hs⟩ := isAnalyticVector_iff_exists_seq.1 hx
  have hdom (n : ℕ) : v n ∈ S.domain := mem_domain_of_mem_graph (hv n)
  have hstep (n : ℕ) : v (n + 1) = S ⟨v n, hdom n⟩ := (image_iff (hdom n)).2 (hv n)
  have hsymm (m n : ℕ) : ⟪v m, v (n + 1)⟫_𝕜 = ⟪v (m + 1), v n⟫_𝕜 :=
    (hS.inner_eq_of_mem_graph (hv m) (hv n)).symm
  have hp' (n : ℕ) : ⟪p, v (n + 1)⟫_𝕜 = -⟪q, v n⟫_𝕜 := by
    rw [hstep n]
    exact hp ⟨v n, hdom n⟩
  have hq' (n : ℕ) : ⟪q, v (n + 1)⟫_𝕜 = ⟪p, v n⟫_𝕜 := by
    rw [hstep n]
    exact hq ⟨v n, hdom n⟩
  have hsum (k : ℕ) : Summable fun n ↦ (r / 2) ^ n / n ! * ‖rotatedOrbit 𝕜 v (n + k)‖ := by
    simpa only [norm_rotatedOrbit] using hs.pow_div_factorial_mul_comp_add
      (by rwa [abs_of_pos (half_pos hr), abs_of_pos hr, half_lt_self_iff]) k
  -- Pairing with `(p, q)` is constant along the rotated orbit.
  have hL (n : ℕ) : innerSL 𝕜 (WithLp.toLp 2 (p, q)) (rotatedOrbit 𝕜 v (n + 1)) =
      innerSL 𝕜 (WithLp.toLp 2 (p, q)) (rotatedOrbit 𝕜 v n) := by
    simp only [innerSL_apply_apply, rotatedOrbit, WithLp.prod_inner_apply, inner_smul_right,
      Complex.re_I_pow_succ, Complex.im_I_pow_succ, RCLike.ofReal_neg, hp', hq']
    ring
  have hzero := apply_zero_eq_zero_of_skew (half_pos hr) (inner_rotatedOrbit_succ hsymm) hsum hL
  simpa only [innerSL_apply_apply, rotatedOrbit, WithLp.prod_inner_apply, pow_zero, Complex.one_re,
    Complex.one_im, RCLike.ofReal_one, RCLike.ofReal_zero, one_smul, zero_smul, inner_zero_right,
    add_zero] using hzero

/-- For a symmetric map with dense analytic vectors, the pair shift `(x, y) ↦ (-x - S y, S x - y)`
has dense range. -/
private theorem IsFormalAdjoint.denseRange_pairShift_neg_one [CompleteSpace E]
    (hS : S.IsFormalAdjoint S) (hd : Dense (S.analyticVectors : Set E)) :
    DenseRange (S.pairShift (-1)) := by
  let e := (WithLp.linearEquiv 2 𝕜 (E × E)).symm
  let K : Submodule 𝕜 (WithLp 2 (E × E)) := LinearMap.range (e.toLinearMap ∘ₗ S.pairShift (-1))
  have hK : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    -- Test orthogonality on the vectors `(x, 0)` and `(0, y)`.
    have horth (x y : S.domain) : ⟪z.fst, -(x : E) - S y⟫_𝕜 + ⟪z.snd, S x - (y : E)⟫_𝕜 = 0 := by
      have h := (Submodule.mem_orthogonal' K z).1 hz _ (LinearMap.mem_range_self _ (x, y))
      simpa only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, WithLp.coe_symm_linearEquiv,
        pairShift_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
        WithLp.toLp_fst, WithLp.toLp_snd, RCLike.ofReal_neg, RCLike.ofReal_one, _root_.neg_smul,
        one_smul, ← sub_eq_add_neg] using h
    have hsnd (x : S.domain) : ⟪z.snd, S x⟫_𝕜 = ⟪z.fst, (x : E)⟫_𝕜 := by
      have h := horth x 0
      rw [LinearPMap.map_zero, ZeroMemClass.coe_zero, sub_zero, sub_zero, inner_neg_right] at h
      linear_combination h
    have hfst (y : S.domain) : ⟪z.fst, S y⟫_𝕜 = -⟪z.snd, (y : E)⟫_𝕜 := by
      have h := horth 0 y
      rw [LinearPMap.map_zero, ZeroMemClass.coe_zero, neg_zero, zero_sub, zero_sub,
        inner_neg_right, inner_neg_right] at h
      linear_combination -h
    have h₁ : z.fst = 0 := hd.eq_zero_of_inner_left 𝕜 fun x hx ↦
      hS.inner_eq_zero_of_isAnalyticVector hfst hsnd (mem_analyticVectors.1 hx)
    have h₂ : z.snd = 0 := by
      refine hd.eq_zero_of_inner_left 𝕜 fun x hx ↦
        hS.inner_eq_zero_of_isAnalyticVector (q := -z.fst) (fun y ↦ ?_) (fun y ↦ ?_)
          (mem_analyticVectors.1 hx)
      · rw [hsnd, inner_neg_left, neg_neg]
      · rw [inner_neg_left, hfst, neg_neg]
    exact (WithLp.ofLp_eq_zero 2).1 (Prod.ext h₁ h₂)
  have hdense : DenseRange (e.toLinearMap ∘ₗ S.pairShift (-1)) := by
    have h : Dense (LinearMap.range (e.toLinearMap ∘ₗ S.pairShift (-1)) :
        Set (WithLp 2 (E × E))) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2
        (Submodule.topologicalClosure_eq_top_iff.2 hK)
    rw [LinearMap.coe_range] at h
    exact h
  exact (WithLp.ofLp_surjective 2).denseRange.comp hdense (WithLp.prod_continuous_ofLp 2 E E)

/-- **Nelson's analytic vector theorem.** A symmetric partially defined linear map on a real or
complex Hilbert space whose analytic vectors are dense is essentially self-adjoint: its closure is
self-adjoint. -/
theorem IsFormalAdjoint.isSelfAdjoint_closure_of_dense_analyticVectors [CompleteSpace E]
    (hS : S.IsFormalAdjoint S) (hd : Dense (S.analyticVectors : Set E)) :
    IsSelfAdjoint S.closure :=
  hS.isSelfAdjoint_closure_of_denseRange_pairShift (hd.mono S.analyticVectors_le_domain)
    (neg_ne_zero.2 one_ne_zero) (hS.denseRange_pairShift_neg_one hd)

/-- **Nelson's theorem on an invariant domain.** Let `D` be a dense submodule invariant under a
partially defined linear map `S` on a real or complex Hilbert space. If `S` is symmetric on `D` and
every vector of `D` is analytic for `S`, then the restriction of `S` to `D` is essentially
self-adjoint. -/
theorem isSelfAdjoint_closure_domRestrict_of_forall_isAnalyticVector [CompleteSpace E]
    {D : Submodule 𝕜 E} (hD : Dense (D : Set E)) (hinv : S.IsInvariant D)
    (hsymm : (S.domRestrict D).IsFormalAdjoint (S.domRestrict D))
    (h : ∀ x ∈ D, S.IsAnalyticVector x) : IsSelfAdjoint (S.domRestrict D).closure :=
  hsymm.isSelfAdjoint_closure_of_dense_analyticVectors <|
    hD.mono fun x hx ↦ mem_analyticVectors.2 ((h x hx).domRestrict hinv hx)

end LinearPMap
