/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Topology.Algebra.Ring.Ideal
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Basic
public import TauCeti.RingTheory.Valuation.Continuous.Basic

import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.RingTheory.Valuation.LtAddSubgroup

/-!
# The space `Cont A` of continuous valuations

**Wedhorn, *Adic Spaces* (arXiv:1910.05934v1), Definition 7.7 and Remark 7.9.**

`Cont A` is the subspace of `Spv A` cut out by continuity. Wedhorn defines it in one line —
"the subspace of `Spv (A)` of continuous valuations" — but that line only makes sense because
continuity is a property of the *equivalence class*, not of a chosen representative. That is
what this file supplies, and it is the reason the definition is meaningful at all. Two further
results of Wedhorn's come with it: the discrete case (Remark 7.8(2)) and the pullback along a
continuous ring homomorphism (Remark 7.9).

## Why this is not automatic

A point of `Spv A` is a valuative relation, so a predicate on valuations descends to it only if
equivalent valuations agree on the predicate. For continuity as Wedhorn states it — the
quantifier running over the value group `Γ_v` — that holds, and
`Valuation.IsEquiv.isContinuous_iff` says so. Had continuity instead been asked of every
`γ` in the ambient codomain, it would **not** descend, and `Cont A` would not be well defined;
the module docstring of `TauCeti.RingTheory.Valuation.Continuous.Basic` carries the
counterexample.

So `IsContinuous` is defined here by testing the *canonical* valuation of the point, and
`isContinuous_ofValuation_iff` says the test may equally be run on any representative.

## Main definitions

* `TauCeti.ValuationSpectrum.IsContinuous` : continuity of a point of `Spv A`, in the
  attained-value sense.
* `TauCeti.ValuationSpectrum.cont` : **Wedhorn's `Cont A`**, the set of continuous points, cut
  out by the attained-value test — see its docstring for how that relates to Wedhorn's
  value-group quantifier.

## Main results

* `TauCeti.ValuationSpectrum.isContinuous_ofValuation_iff` : continuity may be tested on any
  representative, not only the canonical one — the well-definedness making `cont` meaningful.
  Membership `ofValuation w ∈ cont A` reduces to it through the `@[simp]` `mem_cont_iff`.
* `TauCeti.ValuationSpectrum.isContinuous_trivialSection_iff` : the trivial valuation of a
  prime is a continuous point exactly when that prime is open — **Remark 4.6**, and the
  continuity input to Proposition 7.51.
* `TauCeti.ValuationSpectrum.IsContinuous.comap` : **Remark 7.9**, that a continuous ring
  homomorphism pulls continuous points back to continuous points. Combined with `mem_cont_iff`
  this is exactly the statement that `comap φ` restricts to a map `Cont B → Cont A`; no separate
  set-level lemma is kept for it, since that would be this one after unfolding.
* `TauCeti.ValuationSpectrum.IsContinuous.quotientLift` : continuity descends to the canonical
  lift through a quotient.
* `TauCeti.ValuationSpectrum.isContinuous_of_isOpen_supp` : a point with open support is
  continuous.
* `TauCeti.ValuationSpectrum.IsContinuous.isClosed_supp` : the support of a continuous point is
  closed.
* `TauCeti.ValuationSpectrum.IsContinuous.of_specializes_of_supp_eq` : a specialization of a
  continuous point with the same support is continuous.
* `TauCeti.ValuationSpectrum.closure_zero_subset_supp_of_isContinuous`,
  `closure_zero_le_supp_of_isContinuous`: every continuous valuation kills the closure of zero.
* `TauCeti.ValuationSpectrum.cont_eq_univ` : **Remark 7.8(2)**, `Cont A = Spv A` for discrete `A`.
* `TauCeti.ValuationSpectrum.cont_eq_empty_of_one_mem_closure_zero` : if `1` belongs to the
  closure of zero, then `Cont A` is empty.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 7.7 and Remarks 7.8, 7.9; Remark
  4.6 and Proposition 7.51 for the trivial valuation of an open prime.

## Provenance

The corresponding development in AINTLIB (`github.com/CBirkbeck/AINTLIB`, Apache-2.0), branch
`dev/adic-spaces` at commit `37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c`, project
`projects/AdicSpaces/`, file `Adic spaces/ContinuousValuations.lean`, was consulted rather than
copied. Its `ValuationSpectrum.IsContinuous` also tests the canonical valuation, but because its
valuation-level predicate quantifies over the ambient codomain it can only offer the one-way
`isContinuous_ofValuation_of`; the `↔` here is what makes `cont` well defined.

`isContinuous_trivialSection_iff` comes from a second file of that same project,
`Adic spaces/AdicSpectrum.lean`, section `Prop752`, which runs the argument inline for maximal
ideals on the way to Wedhorn 7.52(2). It is stated here for prime ideals as a named
characterisation, so that the downstream development can cite it instead of repeating it.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti Valuation

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- **Continuity of a point of `Spv A`.** A point is *continuous* when its canonical valuation
is, in the attained-value sense of `Valuation.IsContinuous`. Any representative would do
— that is `isContinuous_ofValuation_iff` — but the canonical one makes the definition depend on
nothing chosen.

Under `[ContinuousConstSMul Aᵐᵒᵖ A]` this is Wedhorn's Definition 7.7; see `cont`. -/
def IsContinuous (v : Spv A) : Prop :=
  v.valuation.IsContinuous

/-- Continuity of a point, unfolded to its canonical valuation. -/
@[simp]
theorem isContinuous_def (v : Spv A) : v.IsContinuous ↔ v.valuation.IsContinuous :=
  Iff.rfl

/-- **Wedhorn's `Cont A`**: the continuous points of `Spv A`, as a `Set (Spv A)`. Wedhorn calls
it a subspace; here it is the underlying set, and the subspace topology is the one the *coercion*
`↥(cont A)` carries as a subtype of `Spv A`.

Membership is the attained-value test of `Valuation.IsContinuous`, which is Wedhorn's
Definition 7.7 once right multiplication is continuous —
`isContinuous_iff_forall_isOpen_lt_div` is that step, and it is where
`[ContinuousConstSMul Aᵐᵒᵖ A]` is asked for. It is *not* asked for
here: an unused instance argument is a lint violation, and every setting `Cont A` is used in — a
Huber ring, and `Spa` beyond it — is a topological ring, which supplies it at the point of use. -/
def cont (A : Type*) [CommRing A] [TopologicalSpace A] : Set (Spv A) :=
  {v : Spv A | v.IsContinuous}

@[simp]
theorem mem_cont_iff (v : Spv A) : v ∈ cont A ↔ v.IsContinuous := Iff.rfl

/-- **Continuity may be tested on any representative.** This is what makes `cont` well defined:
the point `ofValuation w` is continuous exactly when `w` is, for every `w` in the class, not
merely for the canonical one. It rests on `Valuation.IsEquiv.isContinuous_iff`, and
would fail for a continuity predicate quantified over the ambient codomain.

Not `@[simp]`: `isContinuous_def` already rewrites the left-hand side, so this would not be in
simp-normal form. -/
theorem isContinuous_ofValuation_iff {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation A Γ₀) : (ofValuation w).IsContinuous ↔ w.IsContinuous :=
  (isEquiv_valuation_ofValuation w).isContinuous_iff

/-- **A trivial-valuation point is continuous exactly when its prime ideal is open.** Every
value set of `trivialSection p` is `∅` (testing below a vanishing value) or `p.asIdeal` itself
(testing below a surviving value), so continuity amounts to openness of the prime; conversely
the test below `1` recovers the ideal. This is the continuity interface of the sealed
`trivialSection` — it rests on `trivialSection_vle_iff`, not on the definition's body.

This is the continuity half of **Wedhorn Remark 4.6**, and the input Proposition 7.51 needs to
exhibit an open prime as a support. The argument is AINTLIB's, from the `Prop752` section cited
in this file's Provenance, separated out here as a standalone characterisation. -/
theorem isContinuous_trivialSection_iff (p : PrimeSpectrum A) :
    (trivialSection p).IsContinuous ↔ IsOpen (p.asIdeal : Set A) := by
  classical
  have hset : ∀ b : A,
      {a : A | (trivialSection p).valuation a < (trivialSection p).valuation b}
        = if b ∈ p.asIdeal then (∅ : Set A) else ↑p.asIdeal := by
    intro b
    ext a
    simp only [Set.mem_ofPred_eq, ← not_le, valuation_le_iff, trivialSection_vle_iff, not_or,
      not_not]
    by_cases hb : b ∈ p.asIdeal <;> simp [hb]
  rw [isContinuous_def, Valuation.isContinuous_def]
  constructor
  · intro h
    have h1 : (1 : A) ∉ p.asIdeal := (Ideal.ne_top_iff_one _).mp p.isPrime.ne_top
    have := h 1
    rwa [hset 1, ite_eq_right h1] at this
  · intro hp b
    rw [hset b]
    split_ifs
    · exact isOpen_empty
    · exact hp

/-- **Wedhorn Remark 7.8(2).** Over a discrete ring every point is continuous. -/
@[simp]
theorem cont_eq_univ [DiscreteTopology A] : cont A = Set.univ :=
  Set.eq_univ_of_forall fun v ↦
    (mem_cont_iff v).mpr ((isContinuous_def v).mpr (isContinuous_of_discreteTopology v.valuation))

section SeparatelyContinuousAdd

variable [SeparatelyContinuousAdd A]

/-- The support of a continuous point of `Spv A` is closed. -/
theorem IsContinuous.isClosed_supp {v : Spv A} (hv : v.IsContinuous) :
    IsClosed (v.supp : Set A) :=
  v.supp_eq_valuation_supp ▸ ((isContinuous_def v).mp hv).isClosed_supp

/-- The support of every continuous valuation contains the closure of zero. This is the set-level
form, needing only separately continuous addition; over a topological ring,
`closure_zero_le_supp_of_isContinuous` states it for the ideal `Ideal.closure ⊥`. -/
theorem closure_zero_subset_supp_of_isContinuous {v : Spv A} (hv : v.IsContinuous) :
    closure ({0} : Set A) ⊆ v.supp :=
  closure_minimal (by simp) hv.isClosed_supp

/-- **The `1 ∈ closure {0} → Cont A = ∅` half of Wedhorn Proposition 7.49(1).** If `1 ∈ closure {0}`
in a commutative ring `A` with separately continuous addition, then `Cont A = ∅`. -/
theorem cont_eq_empty_of_one_mem_closure_zero (h : (1 : A) ∈ closure ({0} : Set A)) :
    cont A = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false, mem_cont_iff]
  intro hv
  exact (inferInstance : v.supp.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr
    (closure_zero_subset_supp_of_isContinuous hv h))

/-- **A point with open support is continuous.** For `v(b) ≠ 0` the set `{a | v(a) < v(b)}` is an
additive subgroup containing the support, so it is open as soon as the support is. -/
theorem isContinuous_of_isOpen_supp {v : Spv A} (hv : IsOpen (v.supp : Set A)) :
    v.IsContinuous := by
  rw [isContinuous_def, Valuation.isContinuous_iff_forall_ne_zero]
  intro b hb
  rw [← Valuation.coe_ltAddSubgroupOfNeZero hb]
  refine AddSubgroup.isOpen_mono (H₁ := v.supp.toAddSubgroup) (fun a ha ↦ ?_) hv
  rw [Valuation.mem_ltAddSubgroupOfNeZero, (mem_supp_iff_valuation_eq_zero v a).mp ha]
  exact pos_iff_ne_zero.mpr hb

/-- **Same-support specializations of continuous points are continuous.** If `x` is continuous
and specializes to `x'` with the same support, then `x'` refines `x`: `x(a) < x(b)` forces
`x'(a) < x'(b)`. So `x'` is continuous by `Valuation.IsContinuous.of_lt_imp_lt`. -/
theorem IsContinuous.of_specializes_of_supp_eq {x x' : Spv A} (hx : x.IsContinuous)
    (h : x ⤳ x') (hs : x'.supp = x.supp) : x'.IsContinuous := by
  have h0 := valuation_eq_zero_iff_of_supp_eq hs
  refine (isContinuous_def x').mpr <| ((isContinuous_def x).mp hx).of_lt_imp_lt
    (fun b hb ↦ (h0 b).mpr hb) fun a b hab ↦ (valuation_lt_iff _ _ _).mpr <|
      vlt_of_specializes h ((valuation_lt_iff _ _ _).mp hab) (.inr fun hb ↦ ?_)
  -- `x'(b) = 0` would give `x(b) = 0`, contradicting `x(a) < x(b)`
  have hb0 := (h0 b).mp (by simpa using (valuation_le_iff x' b 0).mpr hb)
  simp [hb0] at hab

end SeparatelyContinuousAdd

section TopologicalRing

variable [IsTopologicalRing A]

/-- The support of every continuous valuation contains the closure of the zero ideal.
Equivalently, every continuous valuation factors through the separation quotient. -/
theorem closure_zero_le_supp_of_isContinuous {v : Spv A} (hv : v.IsContinuous) :
    Ideal.closure (⊥ : Ideal A) ≤ v.supp := by
  intro x hx
  apply closure_zero_subset_supp_of_isContinuous hv
  rwa [← SetLike.mem_coe, Ideal.coe_closure, Submodule.bot_coe] at hx

end TopologicalRing

/-- **Wedhorn Remark 7.9.** A continuous ring homomorphism pulls continuous points back to
continuous points, so it restricts to a map `Cont B → Cont A`. -/
theorem IsContinuous.comap {B : Type*} [CommRing B] [TopologicalSpace B] {φ : A →+* B}
    (hφ : Continuous φ) {v : Spv B} (hv : v.IsContinuous) : (comap φ v).IsContinuous := by
  rw [← ofValuation_valuation v, comap_ofValuation, isContinuous_ofValuation_iff]
  exact (isContinuous_def v |>.mp hv).comap hφ

/-- Continuity of the lifted valuation on the quotient ring `A ⧸ J`. -/
theorem IsContinuous.quotientLift (J : Ideal A) ⦃v : Spv A⦄ (hJ : J ≤ v.supp)
    (hv : v.IsContinuous) : (TauCeti.ValuationSpectrum.quotientLift J hJ).IsContinuous := by
  have hv_cont : Valuation.IsContinuous v.valuation := (isContinuous_def v).mp hv
  have hv_open : ∀ a : A, IsOpen {y : A | v.valuation y < v.valuation a} :=
    Valuation.isContinuous_def.mp hv_cont
  rw [isContinuous_def, Valuation.isContinuous_def]
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have h_eq : Ideal.Quotient.mk J ⁻¹'
        {x : A ⧸ J | (TauCeti.ValuationSpectrum.quotientLift J hJ).valuation x <
          (TauCeti.ValuationSpectrum.quotientLift J hJ).valuation (Ideal.Quotient.mk J a)} =
      {y : A | v.valuation y < v.valuation a} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, valuation_lt_iff]
    rw [← comap_vlt, comap_quotientLift, ← valuation_lt_iff]
  have h_open : IsOpen (Ideal.Quotient.mk J ⁻¹'
        {x : A ⧸ J | (TauCeti.ValuationSpectrum.quotientLift J hJ).valuation x <
          (TauCeti.ValuationSpectrum.quotientLift J hJ).valuation (Ideal.Quotient.mk J a)}) := by
    rw [h_eq]
    exact hv_open a
  -- The quotient topology here is definitionally the coinduced topology. The named
  -- `QuotientRing.isOpenQuotientMap_mk` requires `IsTopologicalRing A`, which this general
  -- continuity statement deliberately does not assume.
  exact isOpen_coinduced.mp h_open

end TauCeti.ValuationSpectrum
