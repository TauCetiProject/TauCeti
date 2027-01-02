/-
Copyright (c) 2026 Guojincheng Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guojincheng Yu
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Analysis.Meromorphic.Germ
public import TauCeti.Analysis.Meromorphic.Order
public import TauCeti.NumberTheory.ModularForms.Terry.MeromorphicScalarGauge.Operator
public import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Local zeros of scalar gauges

This file records the native analytic factorization and jet criterion at an interior zero.  It
also gives the exact translation of indicial polynomials, including gauges of negative local
order: `LaurentRegularSingularOperator.coefficientConjugateIndicialPolynomial_eq_taylor` states
that conjugating by the meromorphic monomial `z ^ r`, for an arbitrary integer `r`, translates
the indicial polynomial by `Polynomial.taylor (-(r : ℂ))`.
-/

namespace ModularForm
namespace MeromorphicScalarGauge

@[expose] public noncomputable section

open Filter UpperHalfPlane
open scoped Polynomial Topology

/-- An analytic scalar has exact order `r` at `a`. -/
def HasExactAnalyticOrder (g : ℂ → ℂ) (a : ℂ) (r : ℕ) : Prop :=
  AnalyticAt ℂ g a ∧ analyticOrderAt g a = r

/-- Exact analytic order gives the canonical local unit factorization. -/
theorem HasExactAnalyticOrder.exists_eventuallyEq_pow_mul
    {g : ℂ → ℂ} {a : ℂ} {r : ℕ} (hg : HasExactAnalyticOrder g a r) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧ u a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, g z = (z - a) ^ r * u z := by
  simpa [HasExactAnalyticOrder, smul_eq_mul] using
    (hg.1.analyticOrderAt_eq_natCast.mp hg.2)

/-- An exact-order analytic scalar is nonzero on a sufficiently small punctured neighbourhood. -/
theorem HasExactAnalyticOrder.eventually_ne_zero_nhdsWithin
    {g : ℂ → ℂ} {a : ℂ} {r : ℕ} (hg : HasExactAnalyticOrder g a r) :
    ∀ᶠ z in nhdsWithin a {a}ᶜ, g z ≠ 0 := by
  obtain ⟨u, hu, hua, hfactor⟩ := hg.exists_eventuallyEq_pow_mul
  have hune : ∀ᶠ z in nhds a, u z ≠ 0 := hu.continuousAt.eventually_ne hua
  filter_upwards [hfactor.filter_mono inf_le_left,
    hune.filter_mono inf_le_left, self_mem_nhdsWithin] with z hgz huz hza
  rw [hgz]
  exact mul_ne_zero (pow_ne_zero r (sub_ne_zero.mpr hza)) huz

/-- Exact order is equivalent to vanishing of precisely the lower initial jets. -/
theorem HasExactAnalyticOrder.iff_iteratedDeriv
    {g : ℂ → ℂ} {a : ℂ} {r : ℕ} (hg : AnalyticAt ℂ g a) :
    HasExactAnalyticOrder g a r ↔
      (∀ j < r, iteratedDeriv j g a = 0) ∧ iteratedDeriv r g a ≠ 0 := by
  simp only [HasExactAnalyticOrder, hg, true_and]
  exact analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg

/-- The monomial `z ↦ z^r` has exact analytic order `r` at the origin. -/
theorem monomial_hasExactAnalyticOrder (r : ℕ) :
    HasExactAnalyticOrder (fun z : ℂ ↦ z ^ r) 0 r := by
  have han : AnalyticAt ℂ (fun z : ℂ ↦ z ^ r) 0 := by fun_prop
  rw [HasExactAnalyticOrder.iff_iteratedDeriv han]
  constructor
  · intro j hj
    rw [iteratedDeriv_fun_pow_zero]
    simp [ne_of_lt hj]
  · simp

/-- Native pole-order bound at a point, expressed by Mathlib's meromorphic order. -/
def HasPoleOrderAtMost (f : ℂ → ℂ) (a : ℂ) (m : ℕ) : Prop :=
  ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f a

/-- Native meromorphic pole bounds are stable under subtraction.  This is the concrete
`meromorphicOrderAt` operation used for actual conjugate coefficients, rather than an arbitrary
predicate supplied through `PoleBoundCalculus`. -/
theorem hasPoleOrderAtMost_sub {f g : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hfmero : MeromorphicAt f a) (hgmero : MeromorphicAt g a)
    (hf : HasPoleOrderAtMost f a m) (hg : HasPoleOrderAtMost g a m) :
    HasPoleOrderAtMost (f - g) a m := by
  rw [HasPoleOrderAtMost, sub_eq_add_neg]
  have hneg : ((-(m : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (-g) a := by
    rw [← meromorphicOrderAt_neg]
    exact hg
  exact (le_min hf hneg).trans (meromorphicOrderAt_add hfmero hgmero.neg)

/-- Native meromorphic pole bounds are stable under addition. -/
theorem hasPoleOrderAtMost_add {f g : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hfmero : MeromorphicAt f a) (hgmero : MeromorphicAt g a)
    (hf : HasPoleOrderAtMost f a m) (hg : HasPoleOrderAtMost g a m) :
    HasPoleOrderAtMost (f + g) a m := by
  rw [HasPoleOrderAtMost]
  exact (le_min hf hg).trans (meromorphicOrderAt_add hfmero hgmero)

/-- A finite sum of actual meromorphic functions with a common pole bound has that bound. -/
theorem hasPoleOrderAtMost_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    {a : ℂ} {m : ℕ} (hfmero : ∀ i ∈ s, MeromorphicAt (f i) a)
    (hf : ∀ i ∈ s, HasPoleOrderAtMost (f i) a m) :
    HasPoleOrderAtMost (∑ i ∈ s, f i) a m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [HasPoleOrderAtMost]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact hasPoleOrderAtMost_add
        (hfmero i (Finset.mem_insert_self i s))
        (MeromorphicAt.sum fun j hj ↦ hfmero j (Finset.mem_insert_of_mem hj))
        (hf i (Finset.mem_insert_self i s))
        (ih (fun j hj ↦ hfmero j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Pole orders of actual meromorphic products add. -/
theorem hasPoleOrderAtMost_mul {f g : ℂ → ℂ} {a : ℂ} {m n : ℕ}
    (hfmero : MeromorphicAt f a) (hgmero : MeromorphicAt g a)
    (hf : HasPoleOrderAtMost f a m) (hg : HasPoleOrderAtMost g a n) :
    HasPoleOrderAtMost (f * g) a (m + n) := by
  rw [HasPoleOrderAtMost, meromorphicOrderAt_mul hfmero hgmero]
  calc
    ((-(m + n : ℕ) : ℤ) : WithTop ℤ) =
        ((-(m : ℤ) : ℤ) : WithTop ℤ) + ((-(n : ℤ) : ℤ) : WithTop ℤ) := by
      norm_cast
      omega
    _ ≤ meromorphicOrderAt f a + meromorphicOrderAt g a := add_le_add hf hg

/-- Differentiation raises a pole-order bound by at most one. The order-zero case uses its analytic
representative; a genuine zero or pole uses Mathlib's exact derivative-order formula. -/
theorem hasPoleOrderAtMost_deriv {f : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hfmero : MeromorphicAt f a) (hf : HasPoleOrderAtMost f a m) :
    HasPoleOrderAtMost (deriv f) a (m + 1) := by
  rw [HasPoleOrderAtMost]
  by_cases hnonneg : 0 ≤ meromorphicOrderAt f a
  · obtain ⟨g, hg, hfg⟩ :=
      hfmero.meromorphicOrderAt_nonneg_iff.mp hnonneg
    rw [meromorphicOrderAt_congr hfg.nhdsNE_deriv]
    exact (WithTop.coe_le_coe.mpr
      (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg (m + 1)))).trans
        hg.deriv.meromorphicOrderAt_nonneg
  · have htop : meromorphicOrderAt f a ≠ ⊤ := by
      intro ht
      apply hnonneg
      rw [ht]
      exact le_top
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    have hnneg : n < 0 := by
      have h := hnonneg
      rw [← hn] at h
      norm_cast at h ⊢
      omega
    rw [meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast (ne_of_lt hnneg)) hn.symm]
    rw [HasPoleOrderAtMost, ← hn] at hf
    norm_cast at hf ⊢
    omega

/-- A weaker numerical pole bound follows from a stronger one. -/
theorem HasPoleOrderAtMost.mono {f : ℂ → ℂ} {a : ℂ} {m n : ℕ}
    (hmn : m ≤ n) (hf : HasPoleOrderAtMost f a m) :
    HasPoleOrderAtMost f a n := by
  rw [HasPoleOrderAtMost] at hf ⊢
  exact (WithTop.coe_le_coe.mpr (by omega)).trans hf

/-- An analytic function has every nonnegative pole-order bound. -/
theorem AnalyticAt.hasPoleOrderAtMost {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (m : ℕ) : HasPoleOrderAtMost f a m := by
  rw [HasPoleOrderAtMost]
  exact (WithTop.coe_le_coe.mpr
    (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg m))).trans hf.meromorphicOrderAt_nonneg

/-- At a genuine analytic zero, the logarithmic derivative has exact meromorphic order `-1`. -/
theorem HasExactAnalyticOrder.meromorphicOrderAt_logDeriv
    {g : ℂ → ℂ} {a : ℂ} {r : ℕ} (hg : HasExactAnalyticOrder g a r)
    (hr : r ≠ 0) :
    meromorphicOrderAt (logDeriv g) a = (-1 : ℤ) := by
  apply meromorphicOrderAt_logDeriv_eq_neg_one
  · rw [hg.1.meromorphicOrderAt_eq, hg.2]
    simpa using hr
  · rw [hg.1.meromorphicOrderAt_eq, hg.2]
    simp

/-- The native logarithmic derivative of an analytic scalar has at most a simple pole.  At a
nonzero value its order is nonnegative; at a zero of positive order it is exactly `-1`. -/
theorem HasExactAnalyticOrder.logDeriv_hasPoleOrderAtMost_one
    {g : ℂ → ℂ} {a : ℂ} {r : ℕ} (hg : HasExactAnalyticOrder g a r) :
    HasPoleOrderAtMost (logDeriv g) a 1 := by
  rw [HasPoleOrderAtMost]
  by_cases hr : r = 0
  · have horder : meromorphicOrderAt g a = 0 := by
      rw [hg.1.meromorphicOrderAt_eq, hg.2, hr]
      simp
    exact le_trans (WithTop.coe_le_coe.mpr (by omega : (-1 : ℤ) ≤ 0))
      (meromorphicOrderAt_logDeriv_nonneg hg.1.meromorphicAt horder)
  · rw [hg.meromorphicOrderAt_logDeriv hr]
    norm_num

/-- The actual coefficient `c - g'/g` has at most a simple pole at an analytic gauge zero. Both
meromorphicity and the bound are derived from the analytic coefficient and exact order of `g`. -/
theorem HasExactAnalyticOrder.sub_logDeriv_hasPoleOrderAtMost_one
    {g c : ℂ → ℂ} {a : ℂ} {r : ℕ} (hg : HasExactAnalyticOrder g a r)
    (hc : AnalyticAt ℂ c a) :
    HasPoleOrderAtMost (c - logDeriv g) a 1 := by
  apply hasPoleOrderAtMost_sub hc.meromorphicAt
    (hg.1.meromorphicAt.deriv.div hg.1.meromorphicAt)
  · exact AnalyticAt.hasPoleOrderAtMost hc 1
  · exact hg.logDeriv_hasPoleOrderAtMost_one

/-- A native meromorphic scalar has exact integral order `r` at `a`.  Negative `r` represent
genuine poles rather than a separately assumed formal exponent. -/
def HasExactMeromorphicOrder (g : ℂ → ℂ) (a : ℂ) (r : ℤ) : Prop :=
  MeromorphicAt g a ∧ meromorphicOrderAt g a = r

/-- Exact integral meromorphic order yields the actual local `(z-a)^r` times analytic-unit
factorization, including negative orders. -/
theorem HasExactMeromorphicOrder.exists_eventuallyEq_zpow_mul
    {g : ℂ → ℂ} {a : ℂ} {r : ℤ} (hg : HasExactMeromorphicOrder g a r) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧ u a ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] a, g z = (z - a) ^ r * u z := by
  simpa [HasExactMeromorphicOrder, smul_eq_mul] using
    (meromorphicOrderAt_eq_int_iff hg.1).mp hg.2

/-- At every nonzero integral zero or pole order, the actual logarithmic derivative has an exact
simple pole. -/
theorem HasExactMeromorphicOrder.meromorphicOrderAt_logDeriv
    {g : ℂ → ℂ} {a : ℂ} {r : ℤ} (hg : HasExactMeromorphicOrder g a r)
    (hr : r ≠ 0) :
    meromorphicOrderAt (logDeriv g) a = (-1 : ℤ) := by
  apply meromorphicOrderAt_logDeriv_eq_neg_one
  · rw [hg.2]
    exact_mod_cast hr
  · rw [hg.2]
    simp

/-- Inversion reverses the exact native meromorphic order. -/
theorem HasExactMeromorphicOrder.inv
    {g : ℂ → ℂ} {a : ℂ} {r : ℤ} (hg : HasExactMeromorphicOrder g a r) :
    HasExactMeromorphicOrder g⁻¹ a (-r) := by
  refine ⟨hg.1.inv, ?_⟩
  rw [meromorphicOrderAt_inv, hg.2]
  norm_cast

/-- The intrinsic initial-jet constraints for divisibility by a zero of order `r`. -/
def SatisfiesDivisibilityJets (y : ℂ → ℂ) (a : ℂ) (r : ℕ) : Prop :=
  ∀ j < r, iteratedDeriv j y a = 0

/-- Native analytic order identifies the complete divisibility-jet constraints. -/
theorem satisfiesDivisibilityJets_iff_order
    {y : ℂ → ℂ} {a : ℂ} {r : ℕ} (hy : AnalyticAt ℂ y a) :
    SatisfiesDivisibilityJets y a r ↔ r ≤ analyticOrderAt y a := by
  simpa [SatisfiesDivisibilityJets] using
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hy).symm

@[simp]
theorem satisfiesDivisibilityJets_zero (y : ℂ → ℂ) (a : ℂ) :
    SatisfiesDivisibilityJets y a 0 := by
  simp [SatisfiesDivisibilityJets]

/-- Multiplication by an exact-order gauge imposes all lower jet constraints. -/
theorem satisfiesDivisibilityJets_mul
    {g y : ℂ → ℂ} {a : ℂ} {r : ℕ} (hg : HasExactAnalyticOrder g a r)
    (hy : AnalyticAt ℂ y a) :
    SatisfiesDivisibilityJets (g * y) a r := by
  rw [satisfiesDivisibilityJets_iff_order (hg.1.mul hy)]
  rw [analyticOrderAt_mul hg.1 hy, hg.2]
  exact self_le_add_right _ _

/-- The jet conditions are sufficient: division by the exact-order gauge has a removable
singularity.  The analytic representative is asserted on the punctured neighbourhood because
the pointwise quotient has the arbitrary value `y a / g a` at the zero itself. -/
theorem exists_analyticAt_eventuallyEq_div_of_satisfiesDivisibilityJets
    {g y : ℂ → ℂ} {a : ℂ} {r : ℕ} (hg : HasExactAnalyticOrder g a r)
    (hy : AnalyticAt ℂ y a) (hjet : SatisfiesDivisibilityJets y a r) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧ y / g =ᶠ[nhdsWithin a {a}ᶜ] h := by
  apply (hy.meromorphicAt.div hg.1.meromorphicAt).meromorphicOrderAt_nonneg_iff.mp
  rw [meromorphicOrderAt_div hy.meromorphicAt hg.1.meromorphicAt,
    hy.meromorphicOrderAt_eq, hg.1.meromorphicOrderAt_eq, hg.2]
  have hord : (r : ℕ∞) ≤ analyticOrderAt y a :=
    (satisfiesDivisibilityJets_iff_order hy).mp hjet
  cases ho : analyticOrderAt y a with
  | top => simp
  | coe n =>
      rw [ho] at hord
      norm_cast at hord
      change (0 : WithTop ℤ) ≤ ((n : ℤ) : WithTop ℤ) - ((r : ℤ) : WithTop ℤ)
      have hz : (0 : ℤ) ≤ (n : ℤ) - (r : ℤ) := by omega
      have hw : ((0 : ℤ) : WithTop ℤ) ≤ (((n : ℤ) - (r : ℤ) : ℤ) : WithTop ℤ) :=
        WithTop.coe_le_coe.mpr hz
      simpa using hw

/-- The image, as a punctured local germ at `a`, of a collection of scalar functions under
multiplication by `g`.  Working on the punctured neighbourhood is essential when `g a = 0`:
pointwise division assigns an unrelated value at the center. -/
def PuncturedLocalGaugeImage (g : ℂ → ℂ) (a : ℂ) (S : Set (ℂ → ℂ)) :
    Set (ℂ → ℂ) :=
  {y | ∃ f ∈ S, y =ᶠ[nhdsWithin a {a}ᶜ] g * f}

/-- A collection of punctured local germs extends analytically across `a` when every member
admits a single-valued analytic representative there. -/
def HasAnalyticExtensionAt (S : Set (ℂ → ℂ)) (a : ℂ) : Prop :=
  ∀ y ∈ S, ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧ y =ᶠ[nhdsWithin a {a}ᶜ] h

/-- Multiplication by the gauge lands in its full punctured local image. -/
theorem mul_mem_puncturedLocalGaugeImage (g : ℂ → ℂ) (a : ℂ)
    (S : Set (ℂ → ℂ)) {f : ℂ → ℂ} (hf : f ∈ S) :
    g * f ∈ PuncturedLocalGaugeImage g a S :=
  ⟨f, hf, Filter.EventuallyEq.rfl⟩

/-- Every member of the punctured local image is represented by precisely the advertised scalar
multiple. -/
theorem mem_puncturedLocalGaugeImage_iff (g : ℂ → ℂ) (a : ℂ)
    (S : Set (ℂ → ℂ)) (y : ℂ → ℂ) :
    y ∈ PuncturedLocalGaugeImage g a S ↔
      ∃ f ∈ S, y =ᶠ[nhdsWithin a {a}ᶜ] g * f :=
  Iff.rfl

/-- A realization of the actual field of meromorphic germs at the center. Arbitrary
functions have no image: forming `TauCeti.meromorphicGerms.mk` requires meromorphicity. -/
structure PuncturedGermRealization (R : Type*) [Field R] (a : ℂ) where
  /-- The homomorphism from native meromorphic germs into the coefficient field. -/
  toGerm : TauCeti.meromorphicGerms ℂ a →+* R

open TauCeti.meromorphicGerms

private theorem mk_div {f g : ℂ → ℂ} {a : ℂ}
    (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    TauCeti.meromorphicGerms.mk (f / g) (hf.div hg) =
      TauCeti.meromorphicGerms.mk f hf / TauCeti.meromorphicGerms.mk g hg := by
  apply Subtype.ext
  simp only [TauCeti.meromorphicGerms.coe_mk, TauCeti.meromorphicGerms.coe_div,
    Filter.Germ.coe_div]

private theorem eventually_ne_zero_of_realized_germ
    {R : Type*} [Field R] {g : ℂ → ℂ} {a : ℂ}
    (G : PuncturedGermRealization R a) (hg : MeromorphicAt g a)
    (hG : G.toGerm (TauCeti.meromorphicGerms.mk g hg) ≠ 0) :
    ∀ᶠ z in 𝓝[≠] a, g z ≠ 0 := by
  apply hg.eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro hzero
  exact hG (by simpa only [Pi.zero_def, TauCeti.meromorphicGerms.mk_zero, map_zero]
    using congrArg G.toGerm (mk_eq_mk_iff.mpr hzero :
      TauCeti.meromorphicGerms.mk g hg = TauCeti.meromorphicGerms.mk 0 (.const 0 a)))

/-- Analytic representatives of solutions of the old equation. -/
def Problem.oldLocalAnalyticSolutions {R : Type*} [Field R] (P : Problem R) (a : ℂ)
    (G : PuncturedGermRealization R a) : Set (ℂ → ℂ) :=
  {f | ∃ hf : AnalyticAt ℂ f a,
    P.operator.eval P.derivation P.initialWeight
      (G.toGerm (TauCeti.meromorphicGerms.mk f hf.meromorphicAt)) = 0}

/-- Analytic conjugate solutions with the intrinsic divisibility jets. -/
def Problem.conjugateLocalAnalyticSolutions {R : Type*} [Field R] (P : Problem R)
    (a : ℂ) (r : ℕ) (G : PuncturedGermRealization R a) : Set (ℂ → ℂ) :=
  {y | ∃ hy : AnalyticAt ℂ y a, SatisfiesDivisibilityJets y a r ∧
    P.conjugateEval (G.toGerm (TauCeti.meromorphicGerms.mk y hy.meromorphicAt)) = 0}

/-- Equation-only analytic representatives of conjugate solutions. -/
def Problem.conjugateEquationAnalyticSolutions {R : Type*} [Field R] (P : Problem R)
    (a : ℂ) (G : PuncturedGermRealization R a) : Set (ℂ → ℂ) :=
  {y | ∃ hy : AnalyticAt ℂ y a,
    P.conjugateEval (G.toGerm (TauCeti.meromorphicGerms.mk y hy.meromorphicAt)) = 0}

/-- Meromorphic representatives of punctured conjugate solutions. Analytic extension at the
center is not assumed. -/
def Problem.conjugateEquationPuncturedSolutions {R : Type*} [Field R] (P : Problem R)
    (a : ℂ) (G : PuncturedGermRealization R a) : Set (ℂ → ℂ) :=
  {y | ∃ hy : MeromorphicAt y a, P.conjugateEval (G.toGerm (TauCeti.meromorphicGerms.mk y hy)) = 0}

/-- Every meromorphic solution of the old equation has an analytic solution representative. -/
def Problem.OldEquationRegularAt {R : Type*} [Field R] (P : Problem R) (a : ℂ)
    (G : PuncturedGermRealization R a) : Prop :=
  ∀ (u : ℂ → ℂ) (hu : MeromorphicAt u a),
    P.operator.eval P.derivation P.initialWeight (G.toGerm (TauCeti.meromorphicGerms.mk u hu)) = 0 →
      ∃ f ∈ P.oldLocalAnalyticSolutions a G, u =ᶠ[𝓝[≠] a] f

/-! ### Deriving regularity from the actual ordinary equation -/

/-- Iterated differentiation lowers a negative integral meromorphic order by exactly the number
of derivatives.  The negativity assumption is important: it rules out all the exceptional
zero-order derivatives which can vanish identically. -/
private theorem meromorphicOrderAt_iteratedDeriv_eq_sub_nat
    {u : ℂ → ℂ} {a : ℂ} {n : ℤ} (hn : n < 0)
    (hu : meromorphicOrderAt u a = n) (j : ℕ) :
    meromorphicOrderAt (iteratedDeriv j u) a = (n - j : ℤ) := by
  induction j generalizing u n with
  | zero => simpa using hu
  | succ j ih =>
      rw [iteratedDeriv_succ']
      have hn0 : (n : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_lt hn)
      have hdu : meromorphicOrderAt (deriv u) a = (n - 1 : ℤ) :=
        meromorphicOrderAt_deriv_eq_sub_one hn0 hu
      have hrec := ih (n := n - 1) (by omega) hdu
      rw [hrec]
      norm_cast
      push_cast
      ring

/-- An actual regular monic scalar equation at `a`.  Its coefficients are analytic at `a`, its
putative solution is meromorphic there, and the displayed ordinary differential equation holds
on a punctured neighbourhood.  No extension or holomorphicity of the solution at the center is
part of this definition. -/
def IsRegularScalarSolutionAt (s : ℕ) (c : ℕ → ℂ → ℂ) (u : ℂ → ℂ) (a : ℂ) : Prop :=
  MeromorphicAt u a ∧
    (∀ j < s, AnalyticAt ℂ (c j) a) ∧
    (iteratedDeriv s u + ∑ j ∈ Finset.range s, c j * iteratedDeriv j u) =ᶠ[𝓝[≠] a] 0

/-- At a hypothetical pole of order `n`, every lower-order term of a regular scalar equation is
meromorphic and has order at least `n-s+1`.  This is the finite-sum stage of the removable-pole
argument. -/
private theorem regularScalarLowerTerms_order
    {s : ℕ} {c : ℕ → ℂ → ℂ} {u : ℂ → ℂ} {a : ℂ} {n : ℤ}
    (hnneg : n < 0) (hn : meromorphicOrderAt u a = n)
    (hu : IsRegularScalarSolutionAt s c u a) :
    MeromorphicAt (∑ j ∈ Finset.range s, c j * iteratedDeriv j u) a ∧
      ((n - (s : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (∑ j ∈ Finset.range s, c j * iteratedDeriv j u) a := by
  have hiter (j : ℕ) :
      meromorphicOrderAt (iteratedDeriv j u) a = (n - j : ℤ) :=
    meromorphicOrderAt_iteratedDeriv_eq_sub_nat hnneg hn j
  have hmero_iter (j : ℕ) : MeromorphicAt (iteratedDeriv j u) a :=
    by simpa only [iteratedDeriv_eq_iterate] using (hu.1.iterated_deriv (n := j))
  have hmero_term (j : ℕ) (hj : j < s) :
      MeromorphicAt (c j * iteratedDeriv j u) a :=
    (hu.2.1 j hj).meromorphicAt.mul (hmero_iter j)
  have hbound (j : ℕ) (hj : j < s) :
      ((n - (s : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (c j * iteratedDeriv j u) a := by
    rw [meromorphicOrderAt_mul (hu.2.1 j hj).meromorphicAt (hmero_iter j), hiter]
    have hc := (hu.2.1 j hj).meromorphicOrderAt_nonneg
    apply le_trans
      (show ((n - (s : ℤ) + 1 : ℤ) : WithTop ℤ) ≤
          ((n - j : ℤ) : WithTop ℤ) by
        norm_cast
        have _hjs : (j : ℤ) ≤ (s : ℤ) := by exact_mod_cast hj.le
        omega)
    simpa [add_comm] using add_le_add_right hc ((n - j : ℤ) : WithTop ℤ)
  exact ⟨MeromorphicAt.sum fun j hj ↦ hmero_term j (Finset.mem_range.mp hj),
    le_meromorphicOrderAt_sum
      (fun j hj ↦ hmero_term j (Finset.mem_range.mp hj))
      (fun j hj ↦ hbound j (Finset.mem_range.mp hj))⟩

/-- A meromorphic solution of an actual regular monic scalar equation cannot have
a pole at the ordinary point.  This is the native removable-singularity argument: if the solution
had order `n < 0`, the order `s` derivative would have order `n-s`, strictly below every lower
derivative term, so the monic top term could not cancel. -/
theorem exists_analyticAt_eventuallyEq_of_isRegularScalarSolutionAt
    {s : ℕ} {c : ℕ → ℂ → ℂ} {u : ℂ → ℂ} {a : ℂ}
    (hu : IsRegularScalarSolutionAt s c u a) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f a ∧ u =ᶠ[𝓝[≠] a] f := by
  apply hu.1.meromorphicOrderAt_nonneg_iff.mp
  by_contra hnonneg
  have hne_top : meromorphicOrderAt u a ≠ ⊤ := by
    intro htop
    apply hnonneg
    rw [htop]
    exact le_top
  lift meromorphicOrderAt u a to ℤ using hne_top with n hn
  have hnneg : n < 0 := by
    have h := hnonneg
    norm_cast at h ⊢
    omega
  let lower : ℂ → ℂ := ∑ j ∈ Finset.range s, c j * iteratedDeriv j u
  obtain ⟨hmero_lower, hlower_order⟩ :=
    regularScalarLowerTerms_order hnneg hn.symm hu
  have htop_order :
      meromorphicOrderAt (iteratedDeriv s u) a = (n - s : ℤ) :=
    meromorphicOrderAt_iteratedDeriv_eq_sub_nat hnneg hn.symm s
  have hstrict :
      meromorphicOrderAt (iteratedDeriv s u) a < meromorphicOrderAt lower a := by
    rw [htop_order]
    apply lt_of_lt_of_le _ hlower_order
    norm_cast
    omega
  have hsum_order :
      meromorphicOrderAt (iteratedDeriv s u + lower) a = (n - s : ℤ) := by
    rw [meromorphicOrderAt_add_eq_left_of_lt hmero_lower hstrict, htop_order]
  have hzero_order : meromorphicOrderAt (iteratedDeriv s u + lower) a = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [hu.2.2] with z hz
    simpa only [lower, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply] using hz
  rw [hsum_order] at hzero_order
  exact WithTop.coe_ne_top hzero_order

/-- Realization of an abstract equation as an ordinary regular scalar ODE on actual
meromorphic representatives. The analytic extension is a consequence, not part of the data. -/
structure Problem.RegularScalarRealizationAt {R : Type*} [Field R] (P : Problem R) (a : ℂ)
    (G : PuncturedGermRealization R a) where
  /-- Coefficients below the monic top derivative. -/
  coeff : ℕ → ℂ → ℂ
  /-- The ordinary coefficients are analytic at the center. -/
  coeff_analytic : ∀ j < P.operator.order, AnalyticAt ℂ (coeff j) a
  /-- Evaluation on meromorphic representatives implies the actual ordinary equation. -/
  solution_equation : ∀ (u : ℂ → ℂ) (hu : MeromorphicAt u a),
    P.operator.eval P.derivation P.initialWeight (G.toGerm (TauCeti.meromorphicGerms.mk u hu)) = 0 →
      (iteratedDeriv P.operator.order u +
        ∑ j ∈ Finset.range P.operator.order, coeff j * iteratedDeriv j u) =ᶠ[𝓝[≠] a] 0

/-- The removable-pole argument derives analytic extension from the actual regular equation. -/
theorem Problem.RegularScalarRealizationAt.oldEquationRegularAt
    {R : Type*} [Field R] {P : Problem R} {a : ℂ}
    {G : PuncturedGermRealization R a} (H : P.RegularScalarRealizationAt a G) :
    P.OldEquationRegularAt a G := by
  intro u hu heq
  obtain ⟨f, hf, huf⟩ := exists_analyticAt_eventuallyEq_of_isRegularScalarSolutionAt
    ⟨hu, H.coeff_analytic, H.solution_equation u hu heq⟩
  refine ⟨f, ⟨hf, ?_⟩, huf⟩
  have hfgerm := congrArg G.toGerm (mk_eq_mk_iff.mpr huf.symm :
    TauCeti.meromorphicGerms.mk f hf.meromorphicAt = TauCeti.meromorphicGerms.mk u hu)
  rw [hfgerm]
  exact heq

/-- Every meromorphic punctured conjugate solution is the gauge times an old analytic solution. -/
theorem Problem.mem_puncturedLocalGaugeImage_of_conjugateEquation
    {R : Type*} [Field R] (P : Problem R) {g y : ℂ → ℂ} {a : ℂ}
    (G : PuncturedGermRealization R a) (hg : MeromorphicAt g a)
    (hgerm : G.toGerm (TauCeti.meromorphicGerms.mk g hg) = P.gauge)
    (H : P.RegularScalarRealizationAt a G)
    (hy : y ∈ P.conjugateEquationPuncturedSolutions a G) :
    y ∈ PuncturedLocalGaugeImage g a (P.oldLocalAnalyticSolutions a G) := by
  obtain ⟨hy, heq⟩ := hy
  have hdiv : MeromorphicAt (y / g) a := hy.div hg
  have hold : P.operator.eval P.derivation P.initialWeight
      (G.toGerm (TauCeti.meromorphicGerms.mk (y / g) hdiv)) = 0 := by
    rw [mk_div hy hg, map_div₀, hgerm, div_eq_mul_inv, mul_comm]
    exact (P.conjugateEval_eq_zero_iff (G.toGerm (TauCeti.meromorphicGerms.mk y hy))).mp heq
  obtain ⟨f, hf, hdiv⟩ := H.oldEquationRegularAt (y / g) hdiv hold
  refine ⟨f, hf, ?_⟩
  filter_upwards [hdiv, eventually_ne_zero_of_realized_germ G hg (hgerm ▸ P.gauge_ne_zero)]
    with z hzf hgz
  change y z = g z * f z
  rw [← hzf]
  change y z = g z * (y z / g z)
  field_simp

/-- Meromorphic gauges transport old analytic solutions into meromorphic conjugate solutions. -/
theorem Problem.mem_conjugateEquationPuncturedSolutions_of_mem_gaugeImage
    {R : Type*} [Field R] (P : Problem R) {g y : ℂ → ℂ} {a : ℂ}
    (G : PuncturedGermRealization R a) (hg : MeromorphicAt g a)
    (hgerm : G.toGerm (TauCeti.meromorphicGerms.mk g hg) = P.gauge)
    (hy : y ∈ PuncturedLocalGaugeImage g a (P.oldLocalAnalyticSolutions a G)) :
    y ∈ P.conjugateEquationPuncturedSolutions a G := by
  obtain ⟨f, ⟨hf, heq⟩, hyf⟩ := hy
  have hy : MeromorphicAt y a := (hg.mul hf.meromorphicAt).congr hyf.symm
  refine ⟨hy, ?_⟩
  rw [congrArg G.toGerm (mk_eq_mk_iff.mpr hyf :
    TauCeti.meromorphicGerms.mk y hy =
      TauCeti.meromorphicGerms.mk (g * f) (hg.mul hf.meromorphicAt)),
    mk_mul hg hf.meromorphicAt, map_mul, hgerm]
  exact (P.conjugateEval_mul_eq_zero_iff
    (G.toGerm (TauCeti.meromorphicGerms.mk f hf.meromorphicAt))).2 heq

/-- The full meromorphic punctured solution space is exactly the old analytic scalar image. -/
theorem Problem.mem_conjugateEquationPuncturedSolutions_iff
    {R : Type*} [Field R] (P : Problem R) {g y : ℂ → ℂ} {a : ℂ}
    (G : PuncturedGermRealization R a) (hg : MeromorphicAt g a)
    (hgerm : G.toGerm (TauCeti.meromorphicGerms.mk g hg) = P.gauge)
    (H : P.RegularScalarRealizationAt a G) :
    y ∈ P.conjugateEquationPuncturedSolutions a G ↔
      y ∈ PuncturedLocalGaugeImage g a (P.oldLocalAnalyticSolutions a G) := by
  constructor
  · exact P.mem_puncturedLocalGaugeImage_of_conjugateEquation G hg hgerm H
  · exact P.mem_conjugateEquationPuncturedSolutions_of_mem_gaugeImage
      G hg hgerm

/-- Every meromorphic punctured conjugate solution has a single-valued analytic extension. -/
theorem Problem.conjugateEquationPuncturedSolutions_hasAnalyticExtensionAt
    {R : Type*} [Field R] (P : Problem R) {g : ℂ → ℂ} {a : ℂ}
    (G : PuncturedGermRealization R a) (hg : AnalyticAt ℂ g a)
    (hgerm : G.toGerm (TauCeti.meromorphicGerms.mk g hg.meromorphicAt) = P.gauge)
    (H : P.RegularScalarRealizationAt a G) :
    HasAnalyticExtensionAt (P.conjugateEquationPuncturedSolutions a G) a := by
  intro y hy
  obtain ⟨f, ⟨hf, _⟩, hyf⟩ :=
    P.mem_puncturedLocalGaugeImage_of_conjugateEquation G hg.meromorphicAt hgerm H hy
  exact ⟨g * f, hg.mul hf, hyf⟩

/-- Multiplication by the analytic gauge transports old solutions and supplies all exact jets. -/
theorem Problem.mul_mem_conjugateLocalAnalyticSolutions
    {R : Type*} [Field R] (P : Problem R) {g f : ℂ → ℂ} {a : ℂ} {r : ℕ}
    (G : PuncturedGermRealization R a) (hg : HasExactAnalyticOrder g a r)
    (hgerm : G.toGerm (TauCeti.meromorphicGerms.mk g hg.1.meromorphicAt) = P.gauge)
    (hf : f ∈ P.oldLocalAnalyticSolutions a G) :
    g * f ∈ P.conjugateLocalAnalyticSolutions a r G := by
  obtain ⟨hf, heq⟩ := hf
  refine ⟨hg.1.mul hf, satisfiesDivisibilityJets_mul hg hf, ?_⟩
  rw [mk_mul hg.1.meromorphicAt hf.meromorphicAt, map_mul, hgerm]
  exact (P.conjugateEval_mul_eq_zero_iff
    (G.toGerm (TauCeti.meromorphicGerms.mk f hf.meromorphicAt))).2 heq

/-- The regular old equation forces the divisibility jets of every analytic conjugate solution. -/
theorem Problem.mem_conjugateLocalAnalyticSolutions_of_regular
    {R : Type*} [Field R] (P : Problem R) {g y : ℂ → ℂ} {a : ℂ} {r : ℕ}
    (G : PuncturedGermRealization R a) (hg : HasExactAnalyticOrder g a r)
    (hgerm : G.toGerm (TauCeti.meromorphicGerms.mk g hg.1.meromorphicAt) = P.gauge)
    (hregular : P.OldEquationRegularAt a G)
    (hy : y ∈ P.conjugateEquationAnalyticSolutions a G) :
    y ∈ P.conjugateLocalAnalyticSolutions a r G := by
  obtain ⟨hy, heq⟩ := hy
  have hdiv : MeromorphicAt (y / g) a := hy.meromorphicAt.div hg.1.meromorphicAt
  have hold : P.operator.eval P.derivation P.initialWeight
      (G.toGerm (TauCeti.meromorphicGerms.mk (y / g) hdiv)) = 0 := by
    rw [mk_div hy.meromorphicAt hg.1.meromorphicAt, map_div₀, hgerm,
      div_eq_mul_inv, mul_comm]
    exact (P.conjugateEval_eq_zero_iff
      (G.toGerm (TauCeti.meromorphicGerms.mk y hy.meromorphicAt))).mp heq
  obtain ⟨f, ⟨hf, _⟩, hdiv⟩ := hregular (y / g) hdiv hold
  have hmul : g * f =ᶠ[𝓝[≠] a] y := by
    filter_upwards [hdiv, hg.eventually_ne_zero_nhdsWithin] with z hzf hgz
    change g z * f z = y z
    rw [← hzf]
    change g z * (y z / g z) = y z
    field_simp
  have hmul' : g * f =ᶠ[𝓝 a] y :=
    ((hg.1.mul hf).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hy.continuousAt).mp hmul
  refine ⟨hy, ?_, heq⟩
  intro j hj
  rw [← hmul'.iteratedDeriv_eq j]
  exact satisfiesDivisibilityJets_mul hg hf j hj

/-- Multiplication by an analytic scalar transports a full local analytic solution collection to
punctured germs that extend analytically across the center.  No pointwise nonvanishing
assumption on the scalar is used. -/
theorem PuncturedLocalGaugeImage.hasAnalyticExtensionAt
    {g : ℂ → ℂ} {a : ℂ} {S : Set (ℂ → ℂ)}
    (hg : AnalyticAt ℂ g a) (hS : ∀ f ∈ S, AnalyticAt ℂ f a) :
    HasAnalyticExtensionAt (PuncturedLocalGaugeImage g a S) a := by
  rintro y ⟨f, hf, hy⟩
  exact ⟨g * f, hg.mul (hS f hf), hy⟩

/-- The exact jet conditions recover an analytic quotient representative, and hence recover the
original punctured local germ after multiplying back by the gauge. -/
theorem exists_analyticAt_gauge_mul_eventuallyEq_of_satisfiesDivisibilityJets
    {g y : ℂ → ℂ} {a : ℂ} {r : ℕ} (hg : HasExactAnalyticOrder g a r)
    (hy : AnalyticAt ℂ y a) (hjet : SatisfiesDivisibilityJets y a r) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧
      y / g =ᶠ[nhdsWithin a {a}ᶜ] h ∧
      g * h =ᶠ[nhdsWithin a {a}ᶜ] y := by
  obtain ⟨h, hh, hdiv⟩ :=
    exists_analyticAt_eventuallyEq_div_of_satisfiesDivisibilityJets hg hy hjet
  refine ⟨h, hh, hdiv, ?_⟩
  filter_upwards [hdiv, hg.eventually_ne_zero_nhdsWithin] with z hzh hgz
  change g z * h z = y z
  rw [← hzh]
  change g z * (y z / g z) = y z
  field_simp

/-- Removable division recovers an old analytic solution from the exact conjugate jets. -/
theorem Problem.exists_oldLocalAnalyticSolution_of_conjugate
    {R : Type*} [Field R] (P : Problem R) {g y : ℂ → ℂ} {a : ℂ} {r : ℕ}
    (G : PuncturedGermRealization R a) (hg : HasExactAnalyticOrder g a r)
    (hgerm : G.toGerm (TauCeti.meromorphicGerms.mk g hg.1.meromorphicAt) = P.gauge)
    (hy : y ∈ P.conjugateLocalAnalyticSolutions a r G) :
    ∃ f ∈ P.oldLocalAnalyticSolutions a G,
      y / g =ᶠ[𝓝[≠] a] f ∧ g * f =ᶠ[𝓝[≠] a] y := by
  obtain ⟨hy, hjets, heq⟩ := hy
  obtain ⟨f, hf, hdiv, hmul⟩ :=
    exists_analyticAt_gauge_mul_eventuallyEq_of_satisfiesDivisibilityJets hg hy hjets
  refine ⟨f, ⟨hf, ?_⟩, hdiv, hmul⟩
  have hdivmero := hy.meromorphicAt.div hg.1.meromorphicAt
  rw [congrArg G.toGerm (mk_eq_mk_iff.mpr hdiv.symm :
    TauCeti.meromorphicGerms.mk f hf.meromorphicAt = TauCeti.meromorphicGerms.mk (y / g) hdivmero)]
  rw [mk_div hy.meromorphicAt hg.1.meromorphicAt, map_div₀, hgerm,
    div_eq_mul_inv, mul_comm]
  exact (P.conjugateEval_eq_zero_iff
    (G.toGerm (TauCeti.meromorphicGerms.mk y hy.meromorphicAt))).mp heq

/-- The full analytic conjugate solution space is the analytic part of the old scalar image. -/
theorem Problem.mem_conjugateEquationAnalyticSolutions_iff
    {R : Type*} [Field R] (P : Problem R) {g y : ℂ → ℂ} {a : ℂ}
    (G : PuncturedGermRealization R a) (hg : AnalyticAt ℂ g a)
    (hgerm : G.toGerm (TauCeti.meromorphicGerms.mk g hg.meromorphicAt) = P.gauge)
    (hregular : P.OldEquationRegularAt a G) :
    y ∈ P.conjugateEquationAnalyticSolutions a G ↔
      AnalyticAt ℂ y a ∧
        y ∈ PuncturedLocalGaugeImage g a (P.oldLocalAnalyticSolutions a G) := by
  constructor
  · rintro ⟨hy, heq⟩
    have hdiv := hy.meromorphicAt.div hg.meromorphicAt
    have hold : P.operator.eval P.derivation P.initialWeight
        (G.toGerm (TauCeti.meromorphicGerms.mk (y / g) hdiv)) = 0 := by
      rw [mk_div hy.meromorphicAt hg.meromorphicAt, map_div₀, hgerm,
        div_eq_mul_inv, mul_comm]
      exact (P.conjugateEval_eq_zero_iff
        (G.toGerm (TauCeti.meromorphicGerms.mk y hy.meromorphicAt))).mp heq
    obtain ⟨f, hf, hdiv⟩ := hregular (y / g) hdiv hold
    refine ⟨hy, f, hf, ?_⟩
    filter_upwards [hdiv,
      eventually_ne_zero_of_realized_germ G hg.meromorphicAt (hgerm ▸ P.gauge_ne_zero)]
      with z hzf hgz
    change y z = g z * f z
    rw [← hzf]
    change y z = g z * (y z / g z)
    field_simp
  · rintro ⟨hy, hmul⟩
    obtain ⟨_, heq⟩ := P.mem_conjugateEquationPuncturedSolutions_of_mem_gaugeImage
      G hg.meromorphicAt hgerm hmul
    exact ⟨hy, heq⟩

/-- Analytic representatives already extend analytically across the center. -/
theorem Problem.conjugateEquation_hasAnalyticExtensionAt
    {R : Type*} [Field R] (P : Problem R) {a : ℂ}
    (G : PuncturedGermRealization R a) :
    HasAnalyticExtensionAt (P.conjugateEquationAnalyticSolutions a G) a := by
  rintro y ⟨hy, _⟩
  exact ⟨y, hy, Filter.EventuallyEq.rfl⟩

/-! ### Indicial polynomials from actual Laurent coefficients -/

/-- Laurent coefficient data of an order-`s` regular-singular scalar operator.  Its indicial
polynomial is read from the actual coefficient of degree `i-s` in the coefficient of the
`i`-th ordinary derivative. -/
structure LaurentRegularSingularOperator where
  /-- Differential order. -/
  order : ℕ
  /-- Laurent expansion of every ordinary-derivative coefficient. -/
  coeff : ℕ → LaurentSeries ℂ
  /-- The top coefficient is monic. -/
  coeff_top : coeff order = 1
  /-- No coefficient has a pole worse than the regular-singular bound. -/
  coeff_eq_zero_of_lt : ∀ i ≤ order, ∀ n < (i : ℤ) - order, (coeff i).coeff n = 0

/-- The actual leading Laurent coefficient of derivative order `i`. -/
def LaurentRegularSingularOperator.leadingCoeff
    (L : LaurentRegularSingularOperator) (i : ℕ) : ℂ :=
  (L.coeff i).coeff ((i : ℤ) - L.order)

/-- The indicial polynomial obtained from the actual leading Laurent coefficients. -/
def LaurentRegularSingularOperator.indicialPolynomial
    (L : LaurentRegularSingularOperator) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (L.order + 1),
    Polynomial.C (L.leadingCoeff i) * descPochhammer ℂ i

/-- The Laurent monomial multiplying derivative order `j` when the `i`-th derivative is
conjugated by the genuine meromorphic monomial `z^r`. -/
def principalGaugeJetLaurentCoeff (r : ℤ) (i j : ℕ) : LaurentSeries ℂ :=
  HahnSeries.single ((j : ℤ) - i)
    ((i.choose j : ℂ) * (descPochhammer ℂ (i - j)).eval (-(r : ℂ)))

/-- Reading the degree `j-i` coefficient of the actual Laurent monomial gives the expected
binomial/falling-factorial coefficient. -/
theorem principalGaugeJetLaurentCoeff_coeff (r : ℤ) (i j : ℕ) :
    (principalGaugeJetLaurentCoeff r i j).coeff ((j : ℤ) - i) =
      (i.choose j : ℂ) * (descPochhammer ℂ (i - j)).eval (-(r : ℂ)) := by
  simp [principalGaugeJetLaurentCoeff]

/-- The complete indicial contribution of the `i`-th old coefficient after actual monomial
conjugation.  Each summand is the leading coefficient of
`z^r ∂^i(z⁻ʳ ·)`, not a predeclared polynomial shift. -/
def principalGaugeJetIndicial (r : ℤ) (i : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (i + 1),
    Polynomial.C
        ((principalGaugeJetLaurentCoeff r i j).coeff ((j : ℤ) - i)) *
      descPochhammer ℂ j

/-- Direct calculation of the conjugated `i`-th derivative contribution. -/
theorem eval_principalGaugeJetIndicial (r : ℤ) (i : ℕ) (x : ℂ) :
    (principalGaugeJetIndicial r i).eval x =
      (descPochhammer ℂ i).eval (x - r) := by
  rw [principalGaugeJetIndicial, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C,
    principalGaugeJetLaurentCoeff_coeff]
  simpa only [sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm] using
    (TauCeti.sum_choose_mul_descPochhammer_eval i
      (u := x) (v := -(r : ℂ)) (Commute.all _ _))

/-- The actual Laurent coefficient of derivative order `j` after conjugating every term of `L`
by the meromorphic monomial `z^r`. -/
def LaurentRegularSingularOperator.conjugateCoeff
    (L : LaurentRegularSingularOperator) (r : ℤ) (j : ℕ) : LaurentSeries ℂ :=
  ∑ i ∈ Finset.range (L.order + 1),
    L.coeff i * principalGaugeJetLaurentCoeff r i j

/-- The degree `j-s` coefficient of the constructed conjugate coefficient is the sum of the
actual old leading Laurent coefficients times the differentiated monomial factors. -/
theorem LaurentRegularSingularOperator.conjugateCoeff_leadingCoeff
    (L : LaurentRegularSingularOperator) (r : ℤ) (j : ℕ) :
    (L.conjugateCoeff r j).coeff ((j : ℤ) - L.order) =
      ∑ i ∈ Finset.range (L.order + 1),
        L.leadingCoeff i *
          (principalGaugeJetLaurentCoeff r i j).coeff ((j : ℤ) - i) := by
  rw [LaurentRegularSingularOperator.conjugateCoeff]
  rw [HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [principalGaugeJetLaurentCoeff]
  rw [HahnSeries.coeff_mul_single]
  congr 1
  · rw [LaurentRegularSingularOperator.leadingCoeff]
    congr 1
    ring
  · simp

/-- The indicial polynomial read directly from the leading coefficients of the actually
constructed conjugate Laurent coefficients. -/
def LaurentRegularSingularOperator.coefficientConjugateIndicialPolynomial
    (L : LaurentRegularSingularOperator) (r : ℤ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (L.order + 1),
    Polynomial.C ((L.conjugateCoeff r j).coeff ((j : ℤ) - L.order)) *
      descPochhammer ℂ j

/-- Indicial polynomial obtained by summing the actual leading Laurent contributions of all
conjugated coefficients. -/
def LaurentRegularSingularOperator.conjugateIndicialPolynomial
    (L : LaurentRegularSingularOperator) (r : ℤ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (L.order + 1),
    Polynomial.C (L.leadingCoeff i) * principalGaugeJetIndicial r i

private theorem sum_principalGaugeJetCoeff_eq
    (r : ℤ) {i s : ℕ} (hi : i ≤ s) (x : ℂ) :
    ∑ j ∈ Finset.range (s + 1),
        (principalGaugeJetLaurentCoeff r i j).coeff ((j : ℤ) - i) *
          (descPochhammer ℂ j).eval x =
      (principalGaugeJetIndicial r i).eval x := by
  rw [principalGaugeJetIndicial, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_mul, Polynomial.eval_C]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hi))]
  intro j hj hji
  have hij : i < j := by
    simp only [Finset.mem_range] at hj hji
    omega
  simp [principalGaugeJetLaurentCoeff, Nat.choose_eq_zero_of_lt hij]

/-- The indicial polynomial obtained from the actual conjugate coefficient series agrees with
the sum of the individual differentiated-monomial contributions. -/
theorem LaurentRegularSingularOperator.coefficientConjugateIndicialPolynomial_eq
    (L : LaurentRegularSingularOperator) (r : ℤ) :
    L.coefficientConjugateIndicialPolynomial r = L.conjugateIndicialPolynomial r := by
  apply Polynomial.funext
  intro x
  simp only [LaurentRegularSingularOperator.coefficientConjugateIndicialPolynomial,
    LaurentRegularSingularOperator.conjugateIndicialPolynomial,
    LaurentRegularSingularOperator.conjugateCoeff_leadingCoeff,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ∑ j ∈ Finset.range (L.order + 1),
        L.leadingCoeff i *
          ((principalGaugeJetLaurentCoeff r i j).coeff ((j : ℤ) - i) *
            (descPochhammer ℂ j).eval x) := by
      apply Finset.sum_congr rfl
      intro j _hj
      ring
    _ = L.leadingCoeff i * ∑ j ∈ Finset.range (L.order + 1),
        (principalGaugeJetLaurentCoeff r i j).coeff ((j : ℤ) - i) *
          (descPochhammer ℂ j).eval x := by rw [Finset.mul_sum]
    _ = _ := by
      rw [sum_principalGaugeJetCoeff_eq r
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- Exact translation of indicial polynomials.  Conjugating a regular singular operator by the
meromorphic monomial `z ^ r`, for an arbitrary integer local order `r`, translates its indicial
polynomial by `r`, i.e. applies `Polynomial.taylor (-(r : ℂ))`. -/
theorem LaurentRegularSingularOperator.coefficientConjugateIndicialPolynomial_eq_taylor
    (L : LaurentRegularSingularOperator) (r : ℤ) :
    L.coefficientConjugateIndicialPolynomial r =
      Polynomial.taylor (-(r : ℂ)) L.indicialPolynomial := by
  rw [L.coefficientConjugateIndicialPolynomial_eq]
  apply Polynomial.funext
  intro x
  rw [Polynomial.taylor_eval]
  simp only [LaurentRegularSingularOperator.conjugateIndicialPolynomial,
    LaurentRegularSingularOperator.indicialPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, eval_principalGaugeJetIndicial,
    sub_eq_add_neg]

/-! ### Actual local coefficient recurrence -/

/-- Normalization of the complex derivative in the native Serre operator. -/
def nativeLocalDerivativeScale : ℂ := (2 * Real.pi * Complex.I)⁻¹

/-- Analytic zeroth-order term of the native weight-`w` Serre derivative in the standard complex
coordinate on the upper half-plane. -/
def nativeLocalSerreConnection (w : ℤ) : ℂ → ℂ :=
  fun z ↦ -(w : ℂ) * 12⁻¹ * EisensteinSeries.E2 (ofComplex z)

/-- A changing-weight covariant derivative in a complex local coordinate.  `scale` is the
nonzero normalization of the true complex derivative and `connection w` is the analytic
zeroth-order weight-`w` term. -/
def localCovariantDeriv (scale : ℂ) (connection : ℤ → ℂ → ℂ) (w : ℤ)
    (f : ℂ → ℂ) : ℂ → ℂ :=
  (fun _ ↦ scale) * deriv f + connection w * f

/-- Logarithmic covariant derivative in a complex local coordinate. -/
def localLogCovariantDerivative (scale : ℂ) (connection : ℤ → ℂ → ℂ)
    (w : ℤ) (g : ℂ → ℂ) : ℂ → ℂ :=
  (fun _ ↦ scale) * logDeriv g + connection w

/-- The native Serre derivative pulls back, near every point of the upper half-plane, to the
actual normalized complex derivative plus the analytic `E₂` connection term. -/
theorem nativeSerreDerivative_comp_ofComplex_eventuallyEq
    (F : ℍ → ℂ) {a : ℂ} (ha : 0 < a.im) (w : ℤ) :
    Derivative.serreDerivative w F ∘ ofComplex =ᶠ[𝓝 a]
      localCovariantDeriv nativeLocalDerivativeScale nativeLocalSerreConnection w
        (F ∘ ofComplex) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds ha] with z hz
  simp only [Function.comp_apply, Derivative.serreDerivative_apply,
    Derivative.normalizedDerivOfComplex, localCovariantDeriv,
    nativeLocalDerivativeScale, nativeLocalSerreConnection, Pi.add_apply, Pi.mul_apply]
  rw [ofComplex_apply_of_im_pos hz]
  ring

/-- The native `E₂` connection is analytic at every interior point. -/
theorem nativeLocalSerreConnection_analyticAt {a : ℂ} (ha : 0 < a.im) (w : ℤ) :
    AnalyticAt ℂ (nativeLocalSerreConnection w) a := by
  have hE := (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable).analyticAt
    (isOpen_upperHalfPlaneSet.mem_nhds ha)
  have hc : AnalyticAt ℂ
      (fun z : ℂ ↦ (-(w : ℂ) * 12⁻¹) * (EisensteinSeries.E2 ∘ ofComplex) z) a :=
    analyticAt_const.mul hE
  convert hc using 1
  ext z
  simp [nativeLocalSerreConnection, Function.comp_apply]

/-- The actual native logarithmic Serre derivative pulls back to the local logarithmic covariant
derivative as a punctured germ, including at a zero of the scalar. -/
theorem nativeLogDerivative_comp_ofComplex_eventuallyEq
    {g : ℍ → ℂ} {a : ℂ} {r : ℕ}
    (ha : 0 < a.im) (hg : HasExactAnalyticOrder (g ∘ ofComplex) a r) (l : ℤ) :
    nativeLogDerivative l g ∘ ofComplex =ᶠ[𝓝[≠] a]
      localLogCovariantDerivative nativeLocalDerivativeScale nativeLocalSerreConnection
        l (g ∘ ofComplex) := by
  have hserre := nativeSerreDerivative_comp_ofComplex_eventuallyEq g ha l
  filter_upwards [hserre.filter_mono nhdsWithin_le_nhds,
    hg.eventually_ne_zero_nhdsWithin] with z hs hgz
  simp only [nativeLogDerivative, Function.comp_apply, Pi.div_apply,
    localLogCovariantDerivative, localCovariantDeriv, Pi.add_apply, Pi.mul_apply,
    logDeriv] at hs ⊢
  rw [hs]
  have hgz' : g (ofComplex z) ≠ 0 := hgz
  field_simp [hgz']

/-- The scalar-gauge triangular recurrence in a complex local coordinate.  This is the local
function realization of the finite recurrence, not an abstract field operation. -/
def localGaugeCoeff (scale : ℂ) (connection : ℤ → ℂ → ℂ)
    (q : ℂ → ℂ) : ℕ → ℕ → (ℂ → ℂ)
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j =>
      localCovariantDeriv scale connection (2 * ((n : ℤ) - j))
          (localGaugeCoeff scale connection q n j) -
        q * localGaugeCoeff scale connection q n j +
          if j = 0 then 0 else localGaugeCoeff scale connection q n (j - 1)

/-- Coefficients above the triangular range of the local recurrence vanish. -/
theorem localGaugeCoeff_eq_zero_of_lt (scale : ℂ) (connection : ℤ → ℂ → ℂ)
    (q : ℂ → ℂ) {n j : ℕ} (h : n < j) :
    localGaugeCoeff scale connection q n j = 0 := by
  induction n generalizing j with
  | zero =>
      have hj : j ≠ 0 := by omega
      simp [localGaugeCoeff, hj]
  | succ n ih =>
      have hj : j ≠ 0 := by omega
      have hnj : n < j := by omega
      have hpred : n < j - 1 := by omega
      simp [localGaugeCoeff, localCovariantDeriv, ih hnj, ih hpred, hj]

/-- The diagonal coefficient of the local triangular recurrence is one. -/
theorem localGaugeCoeff_self (scale : ℂ) (connection : ℤ → ℂ → ℂ)
    (q : ℂ → ℂ) (n : ℕ) : localGaugeCoeff scale connection q n n = 1 := by
  induction n with
  | zero => simp [localGaugeCoeff]
  | succ n ih =>
      have hz := localGaugeCoeff_eq_zero_of_lt scale connection q (Nat.lt_succ_self n)
      simp [localGaugeCoeff, localCovariantDeriv, hz, ih]

/-- Every native triangular coefficient, pulled back to an interior complex coordinate, is the
actual local meromorphic recurrence coefficient.  Equality is asserted as a punctured germ, which
is exactly the domain relevant at a zero of the gauge. -/
theorem nativeGaugeCoeff_comp_ofComplex_eventuallyEq
    (q : ℍ → ℂ) {a : ℂ} (ha : 0 < a.im) (n j : ℕ) :
    nativeGaugeCoeff q n j ∘ ofComplex =ᶠ[𝓝[≠] a]
      localGaugeCoeff nativeLocalDerivativeScale nativeLocalSerreConnection
        (q ∘ ofComplex) n j := by
  induction n generalizing j with
  | zero =>
      by_cases hj : j = 0 <;> simp [nativeGaugeCoeff_zero, localGaugeCoeff, hj]
  | succ n ih =>
      have hc := ih j
      have hserre := nativeSerreDerivative_comp_ofComplex_eventuallyEq
        (nativeGaugeCoeff q n j) ha (2 * ((n : ℤ) - j))
      have hcov :
          localCovariantDeriv nativeLocalDerivativeScale nativeLocalSerreConnection
              (2 * ((n : ℤ) - j)) (nativeGaugeCoeff q n j ∘ ofComplex) =ᶠ[𝓝[≠] a]
            localCovariantDeriv nativeLocalDerivativeScale nativeLocalSerreConnection
              (2 * ((n : ℤ) - j))
                (localGaugeCoeff nativeLocalDerivativeScale nativeLocalSerreConnection
                  (q ∘ ofComplex) n j) := by
        filter_upwards [hc, hc.nhdsNE_deriv] with z hz hdz
        simp only [localCovariantDeriv, Pi.add_apply, Pi.mul_apply]
        rw [hz, hdz]
      by_cases hj : j = 0
      · filter_upwards [hserre.filter_mono nhdsWithin_le_nhds, hcov, hc] with z hs hcv hcj
        simp only [Function.comp_apply] at hs hcj ⊢
        subst j
        simp only [nativeGaugeCoeff_succ, localGaugeCoeff, Pi.sub_apply, Pi.mul_apply,
          Pi.add_apply]
        rw [hs, hcv, hcj]
        rfl
      · have hp := ih (j - 1)
        filter_upwards [hserre.filter_mono nhdsWithin_le_nhds, hcov, hc, hp]
          with z hs hcv hcj hpj
        simp only [Function.comp_apply] at hs hcj hpj ⊢
        simp only [nativeGaugeCoeff_succ, localGaugeCoeff, Pi.sub_apply, Pi.mul_apply,
          Pi.add_apply]
        rw [hs, hcv, hcj]
        simp only [hj]
        simp only [↓reduceIte, Function.comp_apply, add_right_inj]
        exact hpj

/-- The local covariant derivative of a meromorphic function is meromorphic. -/
theorem localCovariantDeriv_meromorphicAt {scale : ℂ} {connection : ℤ → ℂ → ℂ}
    {f : ℂ → ℂ} {a : ℂ} (hconnection : ∀ w, AnalyticAt ℂ (connection w) a)
    (hf : MeromorphicAt f a) (w : ℤ) :
    MeromorphicAt (localCovariantDeriv scale connection w f) a := by
  apply MeromorphicAt.add
  · exact (by fun_prop : MeromorphicAt (fun _ : ℂ ↦ scale) a).mul hf.deriv
  · exact (hconnection w).meromorphicAt.mul hf

/-- A local covariant derivative raises an actual pole bound by at most one. -/
theorem localCovariantDeriv_hasPoleOrderAtMost
    {scale : ℂ} {connection : ℤ → ℂ → ℂ} {f : ℂ → ℂ} {a : ℂ} {m : ℕ}
    (hconnection : ∀ w, AnalyticAt ℂ (connection w) a)
    (hfmero : MeromorphicAt f a) (hf : HasPoleOrderAtMost f a m) (w : ℤ) :
    HasPoleOrderAtMost (localCovariantDeriv scale connection w f) a (m + 1) := by
  apply hasPoleOrderAtMost_add
  · exact (by fun_prop : MeromorphicAt (fun _ : ℂ ↦ scale) a).mul hfmero.deriv
  · exact (hconnection w).meromorphicAt.mul hfmero
  · simpa using hasPoleOrderAtMost_mul (m := 0) (n := m + 1) (by fun_prop) hfmero.deriv
      (AnalyticAt.hasPoleOrderAtMost
        (by fun_prop : AnalyticAt ℂ (fun _ : ℂ ↦ scale) a) 0)
      (hasPoleOrderAtMost_deriv (m := m) hfmero hf)
  · apply (hasPoleOrderAtMost_mul (hconnection w).meromorphicAt hfmero
      (AnalyticAt.hasPoleOrderAtMost (hconnection w) 0) hf).mono
    omega

/-- The local logarithmic covariant derivative is genuinely meromorphic. -/
theorem localLogCovariantDerivative_meromorphicAt
    {scale : ℂ} {connection : ℤ → ℂ → ℂ} {g : ℂ → ℂ} {a : ℂ} {r : ℕ}
    (hconnection : ∀ w, AnalyticAt ℂ (connection w) a)
    (hg : HasExactAnalyticOrder g a r) (w : ℤ) :
    MeromorphicAt (localLogCovariantDerivative scale connection w g) a := by
  apply MeromorphicAt.add
  · exact (by fun_prop : MeromorphicAt (fun _ : ℂ ↦ scale) a).mul
      (hg.1.meromorphicAt.deriv.div hg.1.meromorphicAt)
  · exact (hconnection w).meromorphicAt

/-- Exact analytic order of the scalar implies a simple-pole bound for its local logarithmic
covariant derivative. -/
theorem localLogCovariantDerivative_hasPoleOrderAtMost_one
    {scale : ℂ} {connection : ℤ → ℂ → ℂ} {g : ℂ → ℂ} {a : ℂ} {r : ℕ}
    (hconnection : ∀ w, AnalyticAt ℂ (connection w) a)
    (hg : HasExactAnalyticOrder g a r) (w : ℤ) :
    HasPoleOrderAtMost (localLogCovariantDerivative scale connection w g) a 1 := by
  apply hasPoleOrderAtMost_add
  · exact (by fun_prop : MeromorphicAt (fun _ : ℂ ↦ scale) a).mul
      (hg.1.meromorphicAt.deriv.div hg.1.meromorphicAt)
  · exact (hconnection w).meromorphicAt
  · simpa [logDeriv] using hasPoleOrderAtMost_mul (by fun_prop)
      (hg.1.meromorphicAt.deriv.div hg.1.meromorphicAt)
      (AnalyticAt.hasPoleOrderAtMost
        (by fun_prop : AnalyticAt ℂ (fun _ : ℂ ↦ scale) a) 0)
      hg.logDeriv_hasPoleOrderAtMost_one
  · exact AnalyticAt.hasPoleOrderAtMost (hconnection w) 1

/-- The pullback of the genuine native logarithmic Serre derivative is meromorphic at an
interior zero. -/
theorem nativeLogDerivative_comp_ofComplex_meromorphicAt
    {g : ℍ → ℂ} {a : ℂ} {r : ℕ} (ha : 0 < a.im)
    (hg : HasExactAnalyticOrder (g ∘ ofComplex) a r) (l : ℤ) :
    MeromorphicAt (nativeLogDerivative l g ∘ ofComplex) a := by
  have hconnection : ∀ w, AnalyticAt ℂ (nativeLocalSerreConnection w) a :=
    nativeLocalSerreConnection_analyticAt ha
  have hqeq := nativeLogDerivative_comp_ofComplex_eventuallyEq ha hg l
  exact (MeromorphicAt.meromorphicAt_congr hqeq).mpr
    (localLogCovariantDerivative_meromorphicAt hconnection hg l)

/-- The pullback of the genuine native logarithmic Serre derivative has at most a simple pole at
an interior zero. -/
theorem nativeLogDerivative_comp_ofComplex_hasPoleOrderAtMost_one
    {g : ℍ → ℂ} {a : ℂ} {r : ℕ} (ha : 0 < a.im)
    (hg : HasExactAnalyticOrder (g ∘ ofComplex) a r) (l : ℤ) :
    HasPoleOrderAtMost (nativeLogDerivative l g ∘ ofComplex) a 1 := by
  have hconnection : ∀ w, AnalyticAt ℂ (nativeLocalSerreConnection w) a :=
    nativeLocalSerreConnection_analyticAt ha
  rw [HasPoleOrderAtMost,
    meromorphicOrderAt_congr (nativeLogDerivative_comp_ofComplex_eventuallyEq ha hg l)]
  exact localLogCovariantDerivative_hasPoleOrderAtMost_one hconnection hg l

/-- Every coefficient of the actual local recurrence is meromorphic when the connection is
analytic and the logarithmic gauge derivative is meromorphic. -/
theorem localGaugeCoeff_meromorphicAt {scale : ℂ} {connection : ℤ → ℂ → ℂ}
    {q : ℂ → ℂ} {a : ℂ} (hconnection : ∀ w, AnalyticAt ℂ (connection w) a)
    (hq : MeromorphicAt q a) (n j : ℕ) :
    MeromorphicAt (localGaugeCoeff scale connection q n j) a := by
  induction n generalizing j with
  | zero =>
      by_cases hj : j = 0
      · subst j
        rw [localGaugeCoeff]
        exact MeromorphicAt.const 1 a
      · rw [localGaugeCoeff]
        simp only [hj]
        exact MeromorphicAt.const 0 a
  | succ n ih =>
      simp only [localGaugeCoeff]
      apply MeromorphicAt.add
      · exact (localCovariantDeriv_meromorphicAt hconnection (ih j) _).sub (hq.mul (ih j))
      · by_cases hj : j = 0
        · simp only [hj]
          exact MeromorphicAt.const 0 a
        · simpa [hj] using ih (j - 1)

/-- The actual local recurrence coefficient in row `n`, column `j`, has pole order at most
`n-j`, derived from an analytic connection and a simple-pole logarithmic gauge coefficient. -/
theorem localGaugeCoeff_hasPoleOrderAtMost
    {scale : ℂ} {connection : ℤ → ℂ → ℂ} {q : ℂ → ℂ} {a : ℂ}
    (hconnection : ∀ w, AnalyticAt ℂ (connection w) a)
    (hqmero : MeromorphicAt q a) (hq : HasPoleOrderAtMost q a 1)
    {n j : ℕ} (hj : j ≤ n) :
    HasPoleOrderAtMost (localGaugeCoeff scale connection q n j) a (n - j) := by
  induction n generalizing j with
  | zero =>
      have hj0 : j = 0 := by omega
      subst j
      simp [localGaugeCoeff, HasPoleOrderAtMost]
  | succ n ih =>
      by_cases htop : j = n + 1
      · subst j
        rw [localGaugeCoeff_self]
        simp [HasPoleOrderAtMost]
      · have hjn : j ≤ n := by omega
        have hc := ih hjn
        have hcmero := localGaugeCoeff_meromorphicAt
          (scale := scale) hconnection hqmero n j
        have hcov := localCovariantDeriv_hasPoleOrderAtMost
          (scale := scale) hconnection hcmero hc (2 * ((n : ℤ) - j))
        have hqMul := hasPoleOrderAtMost_mul hqmero hcmero hq hc
        have hmain : HasPoleOrderAtMost
            (localCovariantDeriv scale connection (2 * ((n : ℤ) - j))
                (localGaugeCoeff scale connection q n j) -
              q * localGaugeCoeff scale connection q n j) a (n + 1 - j) := by
          apply hasPoleOrderAtMost_sub
          · exact localCovariantDeriv_meromorphicAt hconnection hcmero _
          · exact hqmero.mul hcmero
          · simpa [show n + 1 - j = (n - j) + 1 by omega] using hcov
          · simpa [show n + 1 - j = 1 + (n - j) by omega] using hqMul
        by_cases hzero : j = 0
        · subst j
          simpa [localGaugeCoeff] using hmain
        · have hpred : j - 1 ≤ n := by omega
          have hp := ih hpred
          have hp' : HasPoleOrderAtMost (localGaugeCoeff scale connection q n (j - 1))
              a (n + 1 - j) := by
            simpa [show n + 1 - j = n - (j - 1) by omega] using hp
          simpa [localGaugeCoeff, hzero] using hasPoleOrderAtMost_add
            ((localCovariantDeriv_meromorphicAt hconnection hcmero _).sub
              (hqmero.mul hcmero))
            (localGaugeCoeff_meromorphicAt hconnection hqmero n (j - 1)) hmain hp'

/-- Every coefficient in the actual native Serre gauge recurrence is meromorphic at an interior
zero of the scalar. -/
theorem nativeGaugeCoeff_comp_ofComplex_meromorphicAt
    {g : ℍ → ℂ} {a : ℂ} {r : ℕ} (ha : 0 < a.im)
    (hg : HasExactAnalyticOrder (g ∘ ofComplex) a r) (l : ℤ) (n j : ℕ) :
    MeromorphicAt (nativeGaugeCoeff (nativeLogDerivative l g) n j ∘ ofComplex) a := by
  have hconnection : ∀ w, AnalyticAt ℂ (nativeLocalSerreConnection w) a :=
    nativeLocalSerreConnection_analyticAt ha
  have hqmero := nativeLogDerivative_comp_ofComplex_meromorphicAt ha hg l
  have hlocal := localGaugeCoeff_meromorphicAt
    (scale := nativeLocalDerivativeScale) hconnection hqmero n j
  exact (MeromorphicAt.meromorphicAt_congr
    (nativeGaugeCoeff_comp_ofComplex_eventuallyEq
      (nativeLogDerivative l g) ha n j)).mpr hlocal

/-- Every coefficient in the actual native Serre gauge recurrence has pole order at most `n-j`
at an interior zero of exact order.  This is the concrete native instantiation of the abstract
pole calculus: the result follows from the `E₂` local connection, the real complex derivative,
and the exact logarithmic derivative of the supplied scalar. -/
theorem nativeGaugeCoeff_comp_ofComplex_hasPoleOrderAtMost
    {g : ℍ → ℂ} {a : ℂ} {r : ℕ} (ha : 0 < a.im)
    (hg : HasExactAnalyticOrder (g ∘ ofComplex) a r) (l : ℤ)
    {n j : ℕ} (hj : j ≤ n) :
    HasPoleOrderAtMost
      (nativeGaugeCoeff (nativeLogDerivative l g) n j ∘ ofComplex) a (n - j) := by
  have hconnection : ∀ w, AnalyticAt ℂ (nativeLocalSerreConnection w) a :=
    nativeLocalSerreConnection_analyticAt ha
  have hqmero := nativeLogDerivative_comp_ofComplex_meromorphicAt ha hg l
  have hq := nativeLogDerivative_comp_ofComplex_hasPoleOrderAtMost_one ha hg l
  have hlocal := localGaugeCoeff_hasPoleOrderAtMost
    (scale := nativeLocalDerivativeScale) hconnection hqmero hq hj
  rw [HasPoleOrderAtMost,
    meromorphicOrderAt_congr
      (nativeGaugeCoeff_comp_ofComplex_eventuallyEq
        (nativeLogDerivative l g) ha n j)]
  exact hlocal

/-- Every coefficient of the fully constructed native conjugate operator has its required
regular-singular pole bound when the original native coefficients are analytic at the point. -/
theorem NativeMonicOperator.conjugateCoeff_comp_ofComplex_hasPoleOrderAtMost
    (L : NativeMonicOperator) {g : ℍ → ℂ} {a : ℂ} {r : ℕ} (ha : 0 < a.im)
    (hg : HasExactAnalyticOrder (g ∘ ofComplex) a r) (l : ℤ)
    (hcoeff : ∀ i, AnalyticAt ℂ (L.coeff i ∘ ofComplex) a)
    {j : ℕ} (hj : j ≤ L.order) :
    HasPoleOrderAtMost
      (L.conjugateCoeff (nativeLogDerivative l g) j ∘ ofComplex)
      a (L.order - j) := by
  have heq : L.conjugateCoeff (nativeLogDerivative l g) j ∘ ofComplex =
      ∑ i ∈ Finset.range (L.order + 1),
        (L.coeff i ∘ ofComplex) *
          (nativeGaugeCoeff (nativeLogDerivative l g) i j ∘ ofComplex) := by
    ext z
    simp [NativeMonicOperator.conjugateCoeff, Function.comp_apply]
  rw [heq]
  apply hasPoleOrderAtMost_sum
  · intro i _hi
    exact (hcoeff i).meromorphicAt.mul
      (nativeGaugeCoeff_comp_ofComplex_meromorphicAt ha hg l i j)
  · intro i hi
    have hiord : i ≤ L.order := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    by_cases hji : j ≤ i
    · have hrow := nativeGaugeCoeff_comp_ofComplex_hasPoleOrderAtMost ha hg l hji
      apply (hasPoleOrderAtMost_mul (hcoeff i).meromorphicAt
        (nativeGaugeCoeff_comp_ofComplex_meromorphicAt ha hg l i j)
        (AnalyticAt.hasPoleOrderAtMost (hcoeff i) 0) hrow).mono
      omega
    · rw [nativeGaugeCoeff_eq_zero_of_lt (nativeLogDerivative l g) (by omega)]
      simp [HasPoleOrderAtMost]

end

end MeromorphicScalarGauge
end ModularForm
