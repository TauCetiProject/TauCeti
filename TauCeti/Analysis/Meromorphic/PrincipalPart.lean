/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Data.Multiset.Fintype
public import TauCeti.Algebra.Polynomial.BigOperators
public import TauCeti.Analysis.Analytic.ExtractZeros
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.Analysis.Calculus.DSlope.Basic
public import TauCeti.Analysis.Meromorphic.Germ
import TauCeti.Analysis.Asymptotics.VectorPolynomial
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Meromorphic.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# The principal part of a meromorphic germ

Let `𝕜` be a nontrivially normed field and `a : 𝕜`. A meromorphic germ `φ` at `a` splits uniquely
as `φ = P((z - a)⁻¹) + g`, where `P` is a polynomial without constant term and `g` is the germ of a
function analytic at `a`. The polynomial `P` is the *principal part*
`TauCeti.meromorphicGerms.principalPart φ`; writing `P = Σ_{k ≥ 1} P_k X ^ k`, the germ `φ` has the
finite principal part `Σ_k P_k (z - a) ^ (-k)` and a regular remainder.

Concretely, if `φ` is represented by `(z - a)⁻ᴺ h z` with `h` analytic at `a`, Taylor's formula
with divided-difference remainder `TauCeti.sum_add_pow_sub_smul_iterate_dslope` splits
`h z = Σ_{j<N} c_j (z - a) ^ j + (z - a) ^ N q z`, where `c_j` are the Taylor coefficients of `h` at
`a` and `q = (swap dslope a)^[N] h` is analytic at `a`. Dividing by `(z - a) ^ N` gives the
principal part `Σ_{j<N} c_j X ^ (N - j)` and the regular remainder `q`
(`TauCeti.meromorphicGerms.principalPart_eq_sum_coeff` and
`TauCeti.meromorphicGerms.coe_sub_evalInvSub_principalPart`).

Uniqueness rests on the order computation `TauCeti.meromorphicOrderAt_eval_inv_sub`: a nonzero
polynomial `P` in `(z - a)⁻¹` has order `-P.natDegree` at `a`, so when `P` has no constant term it
has a pole at `a` and is not the germ of an analytic function. Hence the principal part depends
only on the germ, not on the exponent `N`, the representative or the neighbourhood used to compute
it, and it is linear over `𝕜`.

Over `ℂ` the regular remainder is a germ of the holomorphic structure sheaf; that version of the
splitting is `TauCeti.holomorphicStructureSheaf.regularPart` in
`TauCeti.Geometry.Manifold.Complex.StructureSheaf.MeromorphicGerm`.

## Main declarations

* `Polynomial.meromorphicAt_eval_inv_sub`: a polynomial in `(z - a)⁻¹` is meromorphic at `a`.
* `TauCeti.meromorphicOrderAt_eval_inv_sub`: the order at `a` of `z ↦ P((z - a)⁻¹)`.
* `TauCeti.eq_zero_of_eval_inv_sub_eventuallyEq`: a polynomial without constant term in
  `(z - a)⁻¹` that agrees near `a` with a function continuous at `a` is zero.
* `TauCeti.eq_zero_of_sum_div_sub_pow_eq`: polar terms `c / (z - a) ^ (j + 1)` at the points of
  a multiset whose sum agrees off those points with a function continuous there have zero
  coefficients.
* `TauCeti.multiset_prod_X_sub_C_dvd_of_forall_eval_eq_mul`: a polynomial that is
  `∏_{a ∈ D} (X - a)` times a function continuous at the points of `D` is divisible by that
  product.
* `TauCeti.meromorphicGerms.evalInvSub`: the ring homomorphism `P ↦ P((z - a)⁻¹)` into the
  meromorphic germs at `a`; it is injective (`evalInvSub_injective`).
* `TauCeti.meromorphicGerms.principalPart`: the principal part, a `𝕜`-linear map to polynomials.
* `TauCeti.meromorphicGerms.principalPart_eq_iff`: its characterization: `principalPart φ = P`
  exactly when `P` has no constant term and `φ - P((z - a)⁻¹)` has an analytic representative.
* `TauCeti.meromorphicGerms.principalPart_eq_zero_iff`,
  `TauCeti.meromorphicGerms.principalPart_eq_principalPart_iff`, and
  `TauCeti.meromorphicGerms.principalPart_mk_eq_principalPart_mk_iff`: the principal part vanishes
  exactly on the germs of analytic functions, so two meromorphic germs or functions have equal
  principal parts exactly when their difference agrees on `𝓝[≠] a` with an analytic function.
* `TauCeti.meromorphicGerms.natDegree_principalPart_mk_le`: a pole bound bounds the degree of the
  principal part.
* `TauCeti.meromorphicGerms.principalPart_eq_sum_coeff`: the principal part of
  `(z - a)⁻ᴺ h z` through the Taylor coefficients of `h`.

## References

* Lars V. Ahlfors, *Complex Analysis*, 3rd edition, McGraw-Hill, 1979, Chapter 4, Section 3.
-/

public noncomputable section

open Filter Function Polynomial Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-- A finite sum of pure polar terms at `a` with vector coefficients can only have limit zero
at `a`, even when several terms have the same order. -/
theorem eq_zero_of_tendsto_sum_inv_pow_smul {ι E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    {S : Finset ι} {n : ι → ℕ} {A : ι → E} {L : E}
    (h : Tendsto (fun z ↦ ∑ i ∈ S, ((z - a) ^ (n i + 1))⁻¹ • A i) (𝓝[≠] a) (𝓝 L)) :
    L = 0 := by
  have ht : Tendsto (fun w : 𝕜 ↦ w⁻¹ + a) (Bornology.cobounded 𝕜) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_inv₀_cobounded (α := 𝕜)).add_const a
    · filter_upwards [Bornology.eventually_ne_cobounded (0 : 𝕜)] with w hw
      simp [hw]
  -- Group equal orders after inversion. Subtracting the limit gives constant coefficient -L.
  let b : ℕ → E := Nat.rec (-L) fun m _ ↦ ∑ i ∈ S with n i = m, A i
  have hb0 : b 0 = -L := rfl
  have hbs (m : ℕ) : b (m + 1) = ∑ i ∈ S with n i = m, A i := rfl
  obtain ⟨N, hN⟩ := (S.image n).exists_le
  have hn : ∀ i ∈ S, n i ∈ Finset.range (N + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hN _ (Finset.mem_image_of_mem n hi)))
  suffices b 0 = 0 from neg_eq_zero.mp (hb0.symm.trans this)
  refine eq_zero_of_tendsto_sum_pow_smul (𝕜 := 𝕜) le_rfl (n := N + 1 + 1) (a := b) ?_
    0 (Nat.zero_lt_succ _)
  have hl := (h.comp ht).sub_const L
  rw [sub_self] at hl
  refine hl.congr fun w ↦ ?_
  simp only [Function.comp_apply, add_sub_cancel_right, ← inv_pow, inv_inv]
  rw [Finset.sum_range_succ', pow_zero, one_smul, hb0, sub_eq_add_neg]
  rw [← Finset.sum_fiberwise_of_maps_to hn]
  refine congrArg (· + -L) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [hbs, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]


/-! ### Polynomials in the inverse coordinate -/

/-- A polynomial in the inverse coordinate `(z - a)⁻¹` is meromorphic at `a`. -/
theorem _root_.Polynomial.meromorphicAt_eval_inv_sub (P : 𝕜[X]) (a : 𝕜) :
    MeromorphicAt (fun z ↦ P.eval (z - a)⁻¹) a :=
  ((MeromorphicAt.id a).sub (.const a a)).inv.polynomial_eval P

/-- A nonzero polynomial `P` in the inverse coordinate has order `-P.natDegree` at `a`, since
`(z - a)⁻¹` has order `-1` there. -/
theorem meromorphicOrderAt_eval_inv_sub {P : 𝕜[X]} (hP : P ≠ 0) (a : 𝕜) :
    meromorphicOrderAt (fun z ↦ P.eval (z - a)⁻¹) a = ((-P.natDegree : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_polynomial_eval (n := -1) ?_ (by norm_num) hP, neg_one_mul]
  rw [fun_meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
  norm_cast

/-- A polynomial without constant term in the inverse coordinate `(z - a)⁻¹` agrees with a function
continuous at `a` on a punctured neighbourhood of `a` only if it is zero: otherwise it has a pole at
`a`, so it tends to infinity there. -/
theorem eq_zero_of_eval_inv_sub_eventuallyEq {P : 𝕜[X]} (hP : P.coeff 0 = 0) {g : 𝕜 → 𝕜}
    (hg : ContinuousAt g a) (h : (fun z ↦ P.eval (z - a)⁻¹) =ᶠ[𝓝[≠] a] g) : P = 0 := by
  by_contra hP0
  have hd : P.natDegree ≠ 0 := fun hd ↦ hP0 (by rw [eq_C_of_natDegree_eq_zero hd, hP, C_0])
  have hord : meromorphicOrderAt (fun z ↦ P.eval (z - a)⁻¹) a < 0 := by
    rw [meromorphicOrderAt_eval_inv_sub hP0]
    exact_mod_cast (by omega : -(P.natDegree : ℤ) < 0)
  exact ((tendsto_cobounded_of_meromorphicOrderAt_neg hord).congr' h).not_tendsto
    (Metric.disjoint_cobounded_nhds (g a)) (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Polar terms are independent modulo continuous functions.** Let `D` be a multiset of points of
`𝕜` and let `c` assign a coefficient to each point `⟨a, j⟩` of `D`, `j` below the multiplicity of
`a` in `D`. If the sum of the polar terms `c ⟨a, j⟩ / (z - a) ^ (j + 1)` agrees off the points of
`D` with a function continuous at the points of `D`, then every coefficient vanishes. -/
theorem eq_zero_of_sum_div_sub_pow_eq [DecidableEq 𝕜] {D : Multiset 𝕜} {c : D.ToType → 𝕜}
    {g : 𝕜 → 𝕜} (hg : ∀ a ∈ D, ContinuousAt g a)
    (h : ∀ z ∉ D, ∑ i : D.ToType, c i / (z - i.1) ^ ((i.2 : ℕ) + 1) = g z) : c = 0 := by
  funext i₀
  set a := i₀.1
  -- The polar part at `a`, a polynomial in `(z - a)⁻¹` without constant term, agrees off `a`
  -- with `g` minus the polar terms at the other points of `D`, which is continuous at `a`.
  set P : 𝕜[X] := ∑ i ∈ Finset.univ.filter (fun i : D.ToType ↦ i.1 = a),
    C (c i) * X ^ ((i.2 : ℕ) + 1)
  have hP₀ : P.coeff 0 = 0 := by
    simp [P]
  have hG : ContinuousAt (fun z ↦ g z - ∑ i ∈ Finset.univ.filter (fun i : D.ToType ↦ ¬i.1 = a),
      c i / (z - i.1) ^ ((i.2 : ℕ) + 1)) a := by
    refine (hg a Multiset.coe_mem).sub (tendsto_finsetSum _ fun i hi ↦ ?_)
    exact continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow _)
      (pow_ne_zero _ (sub_ne_zero.2 fun h ↦ (Finset.mem_filter.1 hi).2 h.symm))
  have hPG : (fun z ↦ P.eval (z - a)⁻¹) =ᶠ[𝓝[≠] a] fun z ↦ g z -
      ∑ i ∈ Finset.univ.filter (fun i : D.ToType ↦ ¬i.1 = a),
        c i / (z - i.1) ^ ((i.2 : ℕ) + 1) := by
    have hD : ((D.toFinset.erase a : Finset 𝕜) : Set 𝕜)ᶜ ∈ 𝓝 a :=
      (D.toFinset.erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hD, self_mem_nhdsWithin] with z hz (hza : z ≠ a)
    have hzD := h z fun hz' ↦ hz (by simp [hza, hz'])
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : D.ToType ↦ i.1 = a)] at hzD
    rw [eq_sub_iff_add_eq, ← hzD, eval_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show z - i.1 = z - a by rw [(Finset.mem_filter.1 hi).2], eval_mul, eval_C, eval_pow, eval_X,
      inv_pow, div_eq_mul_inv]
  -- Hence `P = 0`, and its coefficient of `X ^ (j + 1)` is `c ⟨a, j⟩`.
  have hP := congrArg (·.coeff ((i₀.2 : ℕ) + 1)) (eq_zero_of_eval_inv_sub_eventuallyEq hP₀ hG hPG)
  simp only [P, finsetSum_coeff, coeff_zero] at hP
  rwa [Finset.sum_eq_single_of_mem (s := Finset.univ.filter fun i : D.ToType ↦ i.1 = a) i₀
    (by simp [a]) fun i hi hne ↦ by
      rw [coeff_C_mul_X_pow, ite_eq_right]
      refine fun hk ↦ hne (D.coeEmbedding.injective ?_)
      simp only [Multiset.coeEmbedding_apply, Prod.mk.injEq]
      exact ⟨(Finset.mem_filter.1 hi).2, by simpa using hk.symm⟩,
    coeff_C_mul_X_pow, ite_eq_left rfl] at hP

/-! ### Divisibility by a split polynomial -/

/-- **A continuous quotient by a split polynomial is a polynomial.** Let `P = ∏_{a ∈ D} (X - a)`
for a multiset `D` of points of `𝕜`. If a polynomial `Q` equals `P g` on all of `𝕜`, for a function
`g` continuous at the points of `D`, then `P` divides `Q`. -/
theorem multiset_prod_X_sub_C_dvd_of_forall_eval_eq_mul {D : Multiset 𝕜} {Q : 𝕜[X]} {g : 𝕜 → 𝕜}
    (hg : ∀ a ∈ D, ContinuousAt g a)
    (h : ∀ z, Q.eval z = (D.map fun a ↦ X - C a).prod.eval z * g z) :
    (D.map fun a ↦ X - C a).prod ∣ Q := by
  induction D using Multiset.induction_on generalizing Q with
  | empty => simp
  | cons a D ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C] at h ⊢
    have hQ : (X - C a) * (Q /ₘ (X - C a)) = Q :=
      mul_divByMonic_eq_iff_isRoot.2 (by simpa using h a)
    rw [← hQ]
    refine mul_dvd_mul_left _ (ih (fun b hb ↦ hg b (Multiset.mem_cons_of_mem hb)) fun z ↦ ?_)
    -- Off `a` the factor `z - a` cancels; at `a` both sides are continuous.
    have hne (w : 𝕜) (hw : w ≠ a) :
        (Q /ₘ (X - C a)).eval w = (D.map fun a ↦ X - C a).prod.eval w * g w := by
      have hw' := h w
      rw [← hQ, eval_mul, eval_sub, eval_X, eval_C, mul_assoc] at hw'
      exact mul_left_cancel₀ (sub_ne_zero.2 hw) hw'
    rcases eq_or_ne z a with rfl | hz
    · have hQ' := (Polynomial.continuous (Q /ₘ (X - C z))).continuousAt (x := z)
      have hP' := ((Polynomial.continuous (D.map fun a ↦ X - C a).prod).continuousAt (x := z)).mul
        (hg z (Multiset.mem_cons_self z D))
      exact tendsto_nhds_unique (hQ'.tendsto.mono_left nhdsWithin_le_nhds)
        ((hP'.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (eventually_nhdsWithin_of_forall fun w hw ↦
            (hne w (Set.mem_compl_singleton_iff.1 hw)).symm))
    · exact hne z hz

/-- **Principal part splitting of `(z - a)⁻ᴺ h`.** For every function `h` and every `N`, off `a`,
`(z - a)⁻ᴺ h z = P((z - a)⁻¹) + q z` with `P = Σ_{j<N} c_j X ^ (N - j)`, where
`c_j = (swap dslope a)^[j] h a` and `q = (swap dslope a)^[N] h`. -/
theorem inv_pow_sub_mul_eq_eval_inv_sub_add (h : 𝕜 → 𝕜) (N : ℕ) {z : 𝕜} (hz : z ≠ a) :
    ((z - a) ^ N)⁻¹ * h z =
      (∑ j ∈ Finset.range N, C ((swap dslope a)^[j] h a) * X ^ (N - j)).eval (z - a)⁻¹ +
        (swap dslope a)^[N] h z := by
  rw [← smul_eq_mul, inv_pow_sub_smul_eq_iterate_dslope_add_sum h hz N, add_comm, eval_finsetSum,
    ← Finset.sum_range_reflect]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj := Finset.mem_range.1 hj
  rw [show N - 1 - j + 1 = N - j by omega, show N - 1 - (N - 1 - j) = j by omega, eval_mul, eval_C,
    eval_pow, eval_X, inv_pow, smul_eq_mul, mul_comm]

open PowerSeries (coeff) in
/-- The polar part at `a` of the product of `(z - a)⁻ˡ ∑ i < l, (z - a) ^ i * x i` with an analytic
function `g`, in terms of the `x i` and the Taylor coefficients of `g`. -/
theorem exists_analyticAt_inv_pow_mul_eq (x : ℕ → 𝕜) (l : ℕ) {g : 𝕜 → 𝕜} {a : 𝕜}
    (hg : AnalyticAt 𝕜 g a) :
    ∃ ρ : 𝕜 → 𝕜, AnalyticAt 𝕜 ρ a ∧ ∀ z ≠ a,
      (∑ i ∈ Finset.range l, (z - a) ^ i * x i) * ((z - a) ^ l)⁻¹ * g z =
        ∑ k ∈ Finset.Icc 1 l, ((z - a) ^ k)⁻¹ *
          ∑ i ∈ Finset.range (l - k + 1), x i * coeff (l - k - i) (taylorSeries g a) + ρ z := by
  let p : 𝕜 → 𝕜 := fun z ↦ ∑ i ∈ Finset.range l, (z - a) ^ i * x i
  have hp : AnalyticAt 𝕜 p a := by fun_prop
  have hcoeff {s : ℕ} (hs : s < l) : coeff s (taylorSeries (p * g) a) =
      ∑ i ∈ Finset.range (s + 1), x i * coeff (s - i) (taylorSeries g a) := by
    rw [taylorSeries_mul hp hg, PowerSeries.coeff_mul,
       Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        fun i j ↦ coeff i (taylorSeries p a) * coeff j (taylorSeries g a)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [coeff_taylorSeries_sum_range a x (by grind)]
  refine ⟨_, (hp.mul hg).iterate_dslope a l, fun z hz ↦ ?_⟩
  refine Eq.trans (b := ((z - a) ^ l)⁻¹ * (p * g) z) ?_ ?_
  · simp only [p, Pi.mul_apply]
    ac_rfl
  rw [← smul_eq_mul, inv_pow_sub_smul_eq_iterate_dslope_add_sum (p * g) hz l,
    add_comm, Finset.sum_Icc_one_eq_sum_range]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [smul_eq_mul, ← coeff_taylorSeries, show l - 1 - j = l - (j + 1) by omega,
    hcoeff (by grind)]

namespace meromorphicGerms

/-! ### Evaluation at the inverse coordinate -/

variable (a) in
/-- Evaluation at the inverse coordinate: the polynomial `P` gives the meromorphic germ of
`z ↦ P((z - a)⁻¹)` at `a`. -/
def evalInvSub : 𝕜[X] →+* meromorphicGerms 𝕜 a :=
  ((Germ.coeRingHom (𝓝[≠] a)).comp (RingHom.pi fun z ↦ evalRingHom (z - a)⁻¹)).codRestrict _
    fun P ↦ coe_mem_meromorphicGerms.2 (meromorphicAt_eval_inv_sub P a)

@[simp]
theorem _root_.Polynomial.coe_evalInvSub (P : 𝕜[X]) :
    (evalInvSub a P : Germ (𝓝[≠] a) 𝕜) = (fun z ↦ P.eval (z - a)⁻¹ : 𝕜 → 𝕜) :=
  (rfl)

/-- Distinct polynomials in the inverse coordinate have distinct germs at `a`. -/
theorem evalInvSub_injective : Injective (evalInvSub (𝕜 := 𝕜) a) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP ↦ ?_
  by_contra hP0
  have h := meromorphicOrderAt_eval_inv_sub hP0 a
  have hP' := congrArg Subtype.val hP
  rw [coe_evalInvSub, ZeroMemClass.coe_zero, ← Germ.coe_zero, Germ.coe_eq] at hP'
  rw [meromorphicOrderAt_eq_top_iff.2 hP'] at h
  exact WithTop.top_ne_coe h

/-! ### The principal part -/

/-- Every meromorphic germ is a polynomial without constant term in `(z - a)⁻¹` plus the germ of
a function analytic at `a`. -/
private theorem exists_principalPart (φ : meromorphicGerms 𝕜 a) :
    ∃ P : 𝕜[X], P.coeff 0 = 0 ∧ ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧
      ((φ - evalInvSub a P : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g := by
  obtain ⟨f, ⟨N, hN⟩, hφ⟩ := mem_meromorphicGerms_iff.1 φ.property
  refine ⟨_, coeff_zero_sum_C_mul_X_pow_sub
    (fun j ↦ (swap dslope a)^[j] (fun z ↦ (z - a) ^ N • f z) a) N, _,
    hN.iterate_dslope a N, ?_⟩
  rw [AddSubgroupClass.coe_sub, ← hφ, coe_evalInvSub, ← Germ.coe_sub, Germ.coe_eq]
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
  rw [Pi.sub_apply, sub_eq_iff_eq_add', ← inv_pow_sub_mul_eq_eval_inv_sub_add _ N hz,
    smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N (sub_ne_zero.2 hz))]

/-- The polynomial part of a splitting of a meromorphic germ is unique. -/
private theorem eq_of_coe_sub_evalInvSub_eq {φ : meromorphicGerms 𝕜 a} {P Q : 𝕜[X]}
    (hP : P.coeff 0 = 0) (hQ : Q.coeff 0 = 0) {g g' : 𝕜 → 𝕜} (hg : AnalyticAt 𝕜 g a)
    (hg' : AnalyticAt 𝕜 g' a)
    (hφP : ((φ - evalInvSub a P : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g)
    (hφQ : ((φ - evalInvSub a Q : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g') : P = Q := by
  refine sub_eq_zero.1 <| eq_zero_of_eval_inv_sub_eventuallyEq (by rw [coeff_sub, hP, hQ, sub_zero])
    (hg'.sub hg).continuousAt (Germ.coe_eq.1 ?_)
  rw [← coe_evalInvSub, Germ.coe_sub, ← hφP, ← hφQ, ← AddSubgroupClass.coe_sub, map_sub]
  congr 1
  abel

/-- The principal part of a meromorphic germ `φ` at `a`: the unique polynomial `P` without
constant term such that `φ - P((z - a)⁻¹)` is the germ of a function analytic at `a`. It is
linear over `𝕜`. -/
def principalPart : meromorphicGerms 𝕜 a →ₗ[𝕜] 𝕜[X] where
  toFun φ := (exists_principalPart φ).choose
  map_add' φ ψ := by
    obtain ⟨hP, g, hg, hgφ⟩ := (exists_principalPart (φ + ψ)).choose_spec
    obtain ⟨hP₁, g₁, hg₁, hgφ₁⟩ := (exists_principalPart φ).choose_spec
    obtain ⟨hP₂, g₂, hg₂, hgφ₂⟩ := (exists_principalPart ψ).choose_spec
    refine eq_of_coe_sub_evalInvSub_eq hP (by rw [coeff_add, hP₁, hP₂, add_zero]) hg
      (hg₁.add hg₂) hgφ ?_
    rw [map_add, add_sub_add_comm, AddMemClass.coe_add, hgφ₁, hgφ₂]
    rfl
  map_smul' c φ := by
    obtain ⟨hP, g, hg, hgφ⟩ := (exists_principalPart (c • φ)).choose_spec
    obtain ⟨hP₁, g₁, hg₁, hgφ₁⟩ := (exists_principalPart φ).choose_spec
    refine eq_of_coe_sub_evalInvSub_eq (Q := c • (exists_principalPart φ).choose)
      hP (by rw [AddMonoidAlgebra.coeff_smul_apply, hP₁, smul_zero]) hg (hg₁.const_smul (c := c))
      hgφ ?_
    have heval : evalInvSub a (c • (exists_principalPart φ).choose) =
        c • evalInvSub a (exists_principalPart φ).choose := by
      apply Subtype.ext
      simp only [coe_evalInvSub, coe_smul, ← Germ.coe_smul]
      congr 1
      funext z
      simp [Polynomial.smul_eq_C_mul]
    rw [heval, ← smul_sub, coe_smul, hgφ₁, Germ.coe_smul]

/-- The principal part has no constant term. -/
@[simp]
theorem coeff_zero_principalPart (φ : meromorphicGerms 𝕜 a) : (principalPart φ).coeff 0 = 0 :=
  (exists_principalPart φ).choose_spec.1

/-- Subtracting its principal part from a meromorphic germ leaves the germ of an analytic
function. -/
theorem exists_analyticAt_coe_sub_evalInvSub_principalPart (φ : meromorphicGerms 𝕜 a) :
    ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧
      ((φ - evalInvSub a (principalPart φ) : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g :=
  (exists_principalPart φ).choose_spec.2

/-- **Characterization of the principal part.** `principalPart φ = P` exactly when `P` has no
constant term and `φ - P((z - a)⁻¹)` is the germ of a function analytic at `a`. -/
theorem principalPart_eq_iff {φ : meromorphicGerms 𝕜 a} {P : 𝕜[X]} :
    principalPart φ = P ↔ P.coeff 0 = 0 ∧ ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧
      ((φ - evalInvSub a P : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g := by
  refine ⟨?_, fun ⟨hP, g, hg, hgφ⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨coeff_zero_principalPart φ, exists_analyticAt_coe_sub_evalInvSub_principalPart φ⟩
  · obtain ⟨g', hg', hgφ'⟩ := exists_analyticAt_coe_sub_evalInvSub_principalPart φ
    exact eq_of_coe_sub_evalInvSub_eq (coeff_zero_principalPart φ) hP hg' hg hgφ' hgφ

/-- The principal part of a polynomial in the inverse coordinate is the polynomial with its
constant term removed. -/
@[simp]
theorem principalPart_evalInvSub {P : 𝕜[X]} :
    principalPart (evalInvSub a P) = P - C (P.coeff 0) :=
  principalPart_eq_iff.2 ⟨by simp, fun _ ↦ P.coeff 0, analyticAt_const, by
    rw [map_sub, sub_sub_cancel, coe_evalInvSub]
    simp_rw [eval_C]⟩

/-- A polynomial without constant term in the inverse coordinate is its own principal part. -/
theorem principalPart_evalInvSub_of_coeff_zero {P : 𝕜[X]} (hP : P.coeff 0 = 0) :
    principalPart (evalInvSub a P) = P := by
  rw [principalPart_evalInvSub, hP, C_0, sub_zero]

/-- The principal part of a meromorphic germ vanishes exactly when the germ is that of a function
analytic at `a`. -/
theorem principalPart_eq_zero_iff {φ : meromorphicGerms 𝕜 a} :
    principalPart φ = 0 ↔ ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧ (φ : Germ (𝓝[≠] a) 𝕜) = g := by
  simp [principalPart_eq_iff]

/-- Two meromorphic germs at `a` have equal principal parts if and only if their difference is the
germ of a function analytic at `a`. -/
theorem principalPart_eq_principalPart_iff {φ ψ : meromorphicGerms 𝕜 a} :
    principalPart φ = principalPart ψ ↔
      ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧ ((φ - ψ : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) = g := by
  rw [← sub_eq_zero, ← map_sub, principalPart_eq_zero_iff]

/-- Two functions meromorphic at `a` have equal principal parts at `a` if and only if their
difference agrees on `𝓝[≠] a` with a function analytic at `a`. -/
theorem principalPart_mk_eq_principalPart_mk_iff {f₁ f₂ : 𝕜 → 𝕜}
    (hf₁ : MeromorphicAt f₁ a) (hf₂ : MeromorphicAt f₂ a) :
    principalPart (mk f₁ hf₁) = principalPart (mk f₂ hf₂) ↔
      ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g a ∧ f₁ - f₂ =ᶠ[𝓝[≠] a] g := by
  simp_rw [principalPart_eq_principalPart_iff, AddSubgroupClass.coe_sub, coe_mk,
    ← Germ.coe_sub, Germ.coe_eq]

/-- The principal part of the germ of a function meromorphic at `a` vanishes exactly when the
function has nonnegative order at `a`. -/
theorem principalPart_mk_eq_zero_iff {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a) :
    principalPart (mk f hf) = 0 ↔
      0 ≤ meromorphicOrderAt f a := by
  simp_rw [principalPart_eq_zero_iff, coe_mk, hf.meromorphicOrderAt_nonneg_iff, Germ.coe_eq]

/-- A pole bound bounds the degree of the principal part. The constant term of the principal
part is zero, so a removable singularity contributes the zero polynomial. -/
theorem natDegree_principalPart_mk_le {f : 𝕜 → 𝕜} (hf : MeromorphicAt f a) {N : ℕ}
    (hN : ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f a) :
    (principalPart (mk f hf)).natDegree ≤ N := by
  let P := principalPart (mk f hf)
  by_cases hP : P = 0
  · simp [P, hP]
  obtain ⟨g, hg, hfg⟩ := exists_analyticAt_coe_sub_evalInvSub_principalPart (mk f hf)
  rw [AddSubgroupClass.coe_sub, coe_mk, coe_evalInvSub, ← Germ.coe_sub] at hfg
  have hfg' : f =ᶠ[𝓝[≠] a] (fun z ↦ P.eval (z - a)⁻¹) + g := by
    have := Germ.coe_eq.1 hfg
    filter_upwards [this] with z hz
    exact (sub_eq_iff_eq_add.mp hz).trans (add_comm _ _)
  have hord : meromorphicOrderAt f a = ((-P.natDegree : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr hfg']
    apply (meromorphicOrderAt_add_eq_left_of_lt hg.meromorphicAt ?_).trans
      (meromorphicOrderAt_eval_inv_sub hP a)
    rw [meromorphicOrderAt_eval_inv_sub hP a]
    have hdeg : 0 < P.natDegree := Nat.pos_of_ne_zero fun h ↦ hP <| by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h]
      simp [P]
    exact lt_of_lt_of_le (by exact_mod_cast neg_neg_of_pos (Int.natCast_pos.mpr hdeg))
      hg.meromorphicOrderAt_nonneg
  rw [hord, WithTop.coe_le_coe] at hN
  exact_mod_cast neg_le_neg_iff.mp hN

/-- **The principal part through Taylor coefficients.** If `φ` is the germ of `(z - a)⁻ᴺ h z`,
where `h` has the power series `p` at `a`, then the principal part of `φ` is
`Σ_{j<N} p.coeff j • X ^ (N - j)`: the Taylor coefficients of `h` of degree below `N`. -/
theorem principalPart_eq_sum_coeff {φ : meromorphicGerms 𝕜 a} {h : 𝕜 → 𝕜}
    {p : FormalMultilinearSeries 𝕜 𝕜 𝕜} (hp : HasFPowerSeriesAt h p a) {N : ℕ}
    (hφ : (φ : Germ (𝓝[≠] a) 𝕜) = (fun z ↦ ((z - a) ^ N)⁻¹ * h z : 𝕜 → 𝕜)) :
    principalPart φ = ∑ j ∈ Finset.range N, C (p.coeff j) * X ^ (N - j) := by
  simp_rw [← hp.iterate_dslope_apply_eq_coeff]
  refine principalPart_eq_iff.2 ⟨coeff_zero_sum_C_mul_X_pow_sub _ N, _,
    hp.analyticAt.iterate_dslope a N, ?_⟩
  rw [AddSubgroupClass.coe_sub, hφ, coe_evalInvSub, ← Germ.coe_sub, Germ.coe_eq]
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
  rw [Pi.sub_apply, inv_pow_sub_mul_eq_eval_inv_sub_add _ N hz, add_sub_cancel_left]

/-- **The regular remainder through divided differences.** If `φ` is the germ of `(z - a)⁻ᴺ h z`
with `h` analytic at `a`, then `φ` minus its principal part is the germ of the analytic function
`(swap dslope a)^[N] h`, the remainder in Taylor's formula
`h z = Σ_{j<N} c_j (z - a) ^ j + (z - a) ^ N (swap dslope a)^[N] h z`. -/
theorem coe_sub_evalInvSub_principalPart {φ : meromorphicGerms 𝕜 a} {h : 𝕜 → 𝕜}
    (hh : AnalyticAt 𝕜 h a) {N : ℕ}
    (hφ : (φ : Germ (𝓝[≠] a) 𝕜) = (fun z ↦ ((z - a) ^ N)⁻¹ * h z : 𝕜 → 𝕜)) :
    ((φ - evalInvSub a (principalPart φ) : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) =
      (swap dslope a)^[N] h := by
  obtain ⟨p, hp⟩ := hh
  rw [principalPart_eq_sum_coeff hp hφ, AddSubgroupClass.coe_sub, hφ, coe_evalInvSub,
    ← Germ.coe_sub, Germ.coe_eq]
  simp_rw [← hp.iterate_dslope_apply_eq_coeff]
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
  rw [Pi.sub_apply, inv_pow_sub_mul_eq_eval_inv_sub_add _ N hz, add_sub_cancel_left]

end meromorphicGerms

end TauCeti
