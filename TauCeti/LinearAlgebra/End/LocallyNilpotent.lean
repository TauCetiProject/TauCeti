/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.RingTheory.Finiteness.Nilpotent
public import TauCeti.LinearAlgebra.Graded.LinearMap
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Locally nilpotent endomorphisms and families of endomorphisms

An endomorphism `f` of a module is *locally nilpotent* when every vector is annihilated by some
power of `f`.  Then `1 + f` is invertible.  No global nilpotence bound is needed, so the statement
applies to operators which lower a filtration by direct summands without being nilpotent on the
whole module, such as those of homological perturbation theory on bar constructions.

On a free module `ι →₀ R`, an endomorphism is locally nilpotent as soon as it strictly lowers a
weight on the basis whose strict order is well-founded, for instance any weight on a finite basis.

More generally, a family `f i` of endomorphisms is locally nilpotent when every vector is killed by
all sufficiently long composites `f i₁ ∘ ⋯ ∘ f i_d`. The vectors killed by all composites of
length `d` form a submodule `Module.End.wordKer f d`, and local nilpotence is the statement
`⨆ d, Module.End.wordKer f d = ⊤`. It passes to submodules and quotients stable under the family.
If no nonzero vector is killed by every `f i`, then `Module.End.wordKer f d = ⊥` for every `d`, so
a locally nilpotent family with this property can only act on the zero module. Operators lowering
a grading by `ℕ`, such as divided differences on a polynomial ring, form locally nilpotent families.
Dually, the images of all composites of length `d` span a submodule `Module.End.wordRange f d`.

## Main results

* `IsNilpotent.exists_pow_apply_eq_zero`: a nilpotent endomorphism is locally nilpotent.
* `Module.End.pow_mul_apply_eq_zero_of_commute`,
  `Module.End.exists_pow_mul_apply_eq_zero_of_commute`: multiplying an endomorphism by one that
  commutes with it preserves every exponent killing a given vector, hence local nilpotence.
* `Module.End.isNilpotent_restrict_of_forall_exists_pow_apply_eq_zero`: a locally nilpotent
  endomorphism is nilpotent on every finitely generated stable submodule.
* `Module.End.pow_smul_apply_eq_zero`, `Module.End.exists_pow_smul_apply_eq_zero`: scaling an
  endomorphism preserves every exponent killing a given vector, hence local nilpotence.
* `Algebra.lsmul_smul_pow_apply_eq_zero`, `Algebra.exists_pow_lsmul_smul_apply_eq_zero`: if `t`
  acts locally nilpotently on a module over `K`, so does each multiple `y • t` by a scalar `y` of a
  `K`-algebra structure, through `Algebra.lsmul`.
* `Module.End.eq_zero_of_apply_eq_zero_of_forall_smul_eq_zero`: if `t ∈ K` acts locally
  nilpotently, a `K`-linear endomorphism acting by a unit scalar on the vectors killed by `t` is
  injective.
* `Module.End.sum_range_smul_pow_apply_eq_of_le`: at a vector killed by `f ^ k`, a power series in
  `f` may be truncated at any length beyond `k`.
* `Module.End.locallyNilpotentSeries_apply_eq_sum`: when `f` is locally nilpotent, the power series
  `Module.End.locallyNilpotentSeries f hf c` with coefficients `c` is, at a vector killed by
  `f ^ k`, the series `∑ cᵢ • fⁱ x` truncated at length `k`.
* `Module.End.pow_locallyNilpotentSeries_apply_eq_zero`: a rational power series in `f` without
  constant term is killed, at a vector killed by `f ^ n`, by its own `n`-th power.
* `Module.End.span_range_pow_apply_eq_span_range_fin`: the orbit of a vector killed by
  `u ^ (n + 1)` spans the same submodule as its first `n + 1` vectors.
* `Module.End.ker_pow_inf_ker_pow_le_ker_add_pow_of_commute`: for commuting `f` and `g`,
  `(f + g) ^ (k + m)` kills `ker (f ^ k) ⊓ ker (g ^ m)`.
* `Module.End.exists_pow_add_apply_eq_zero_of_commute`: the sum of two commuting locally nilpotent
  endomorphisms is locally nilpotent.
* `Module.End.neg_pow_apply_eq_zero_iff`: a power of `-f` kills a vector exactly when the same
  power of `f` does.
* `Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero`: `1 + f` is a unit when `f` is
  locally nilpotent.
* `Module.End.bijective_of_sub_mem_filtration`: an endomorphism which is the identity up to a
  map lowering an exhaustive filtration starting at `⊥` is bijective.
* `LinearMap.IsHomogeneous.ringInverse_one_add`: the inverse of `1 + f` has degree zero
  when `f` is locally nilpotent of degree zero.
* `Module.End.exists_pow_apply_eq_zero_of_forall_mem_support_lt`: an endomorphism of `ι →₀ R`
  that strictly lowers a well-founded weight on the basis is locally nilpotent.
* `Module.End.mem_wordKer_iff`: `Module.End.wordKer f d` consists of the vectors killed by the
  composite of every word of length `d` in the family `f`.
* `Module.End.exists_wordKer_eq_top_iff_of_finite`: a locally nilpotent family on a finitely
  generated module has a uniform exponent.
* `Module.End.wordKer_eq_bot_of_iInf_ker_eq_bot`: if the family `f` has no common nonzero kernel
  vector, then neither do its composites of any length.
* `Module.End.wordKer_le_wordKer_pow`, `Module.End.wordKer_le_wordKer_of_mem_span`: words of length
  `d` in positive powers, or in linear combinations, of members of `f` kill `wordKer f d`.
* `Module.End.iSup_wordKer_eq_top_of_surjective`, `Module.End.iSup_wordKer_eq_top_of_injective`:
  local nilpotence of a family passes to quotients and to submodules.
* `Module.End.wordRange_eq_span`: `Module.End.wordRange f d` is spanned by the images of the
  composites of every word of length `d` in the family `f`.
* `Module.End.wordRange_le`: `Module.End.wordRange f` is the smallest filtration starting at `⊤`
  that every `f i` shifts by one step.
* `Module.End.wordRange_eq_bot_iff`: `wordRange f d = ⊥` if and only if `wordKer f d = ⊤`.
-/

public section

/-- A nilpotent endomorphism is locally nilpotent: each vector is killed by some power of it. -/
theorem IsNilpotent.exists_pow_apply_eq_zero {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {f : Module.End R M} (hf : IsNilpotent f) (x : M) : ∃ n, (f ^ n) x = 0 := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, by rw [hn, LinearMap.zero_apply]⟩

/-- Composing with a commuting endomorphism preserves every exponent killing a given vector: if
`f ^ n` kills `x`, so does `(g * f) ^ n` for every `g` commuting with `f`. -/
theorem Module.End.pow_mul_apply_eq_zero_of_commute {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {f g : Module.End R M} (h : Commute g f) {x : M} {n : ℕ} (hn : (f ^ n) x = 0) :
    ((g * f) ^ n) x = 0 := by
  rw [h.mul_pow, _root_.mul_apply_eq_comp, hn, map_zero]

/-- The product of a locally nilpotent endomorphism with an endomorphism commuting with it is
locally nilpotent. -/
theorem Module.End.exists_pow_mul_apply_eq_zero_of_commute {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {f g : Module.End R M} (h : Commute g f)
    (hf : ∀ x, ∃ n, (f ^ n) x = 0) (x : M) : ∃ n, ((g * f) ^ n) x = 0 :=
  (hf x).imp fun _ hn ↦ pow_mul_apply_eq_zero_of_commute h hn

/-- The restriction of a locally nilpotent endomorphism to a finitely generated stable submodule
is nilpotent. -/
theorem Module.End.isNilpotent_restrict_of_forall_exists_pow_apply_eq_zero {R M : Type*}
    [CommSemiring R] [AddCommMonoid M] [Module R M] {f : Module.End R M}
    (hf : ∀ x, ∃ n, (f ^ n) x = 0) {p : Submodule R M} (hp : ∀ x ∈ p, f x ∈ p)
    [Module.Finite R p] : IsNilpotent (f.restrict hp) :=
  Module.End.isNilpotent_iff_of_finite.2 fun x ↦ (hf x).imp fun n hn ↦ Subtype.ext <| by
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, hn, Submodule.coe_zero]

/-- Scaling an endomorphism preserves every exponent killing a given vector: if `f ^ n` kills
`x`, so does `(t • f) ^ n`. The scalar `t` may come from any monoid whose action commutes with
the linear maps, such as the natural numbers or a commutative coefficient semiring. -/
theorem Module.End.pow_smul_apply_eq_zero {R S M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    [LinearMap.CompatibleSMul M M S R] {f : Module.End R M} {x : M} {n : ℕ}
    (hn : (f ^ n) x = 0) (t : S) : ((t • f) ^ n) x = 0 := by
  have h : Commute (t • (1 : Module.End R M)) f := LinearMap.ext fun y ↦ by
    simp [LinearMap.map_smul_of_tower]
  rw [← smul_one_mul t f]
  exact pow_mul_apply_eq_zero_of_commute h hn

/-- Scaling a locally nilpotent endomorphism preserves local nilpotence. The scalar `t` may come
from any monoid whose action commutes with the linear maps. -/
theorem Module.End.exists_pow_smul_apply_eq_zero {R S M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Monoid S] [DistribMulAction S M] [SMulCommClass R S M]
    [LinearMap.CompatibleSMul M M S R] {f : Module.End R M} (hf : ∀ x, ∃ n, (f ^ n) x = 0)
    (t : S) (x : M) : ∃ n, ((t • f) ^ n) x = 0 :=
  (hf x).imp fun _ hn ↦ pow_smul_apply_eq_zero hn t

namespace Algebra

variable {F K X : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K] [AddCommMonoid X]
  [Module K X] {t : K}

/-- A power of `t` killing `v` also kills `v` after multiplying `t` by a scalar `y`. -/
theorem lsmul_smul_pow_apply_eq_zero {v : X} {k : ℕ} (hk : t ^ k • v = 0) (y : F) :
    (lsmul K K X (y • t) ^ k) v = 0 := by
  simp only [← map_pow, lsmul_coe]
  rw [smul_pow, smul_def, mul_smul, hk, smul_zero]

/-- Each multiple `y t`, `y ∈ F`, of an element `t` acting locally nilpotently acts locally
nilpotently. -/
theorem exists_pow_lsmul_smul_apply_eq_zero (ht : ∀ v : X, ∃ n, t ^ n • v = 0) (y : F) (v : X) :
    ∃ n, (lsmul K K X (y • t) ^ n) v = 0 :=
  (ht v).imp fun _ hn ↦ lsmul_smul_pow_apply_eq_zero hn y

end Algebra

/-- **Injectivity from the kernel of a locally nilpotent element.** Let `t ∈ K` act locally
nilpotently on `X`. A `K`-linear endomorphism of `X` acting on the vectors killed by `t` by a unit
scalar `c` kills no nonzero vector. -/
theorem Module.End.eq_zero_of_apply_eq_zero_of_forall_smul_eq_zero {K X : Type*}
    [CommSemiring K] [AddCommMonoid X] [Module K X] {t : K} (ht : ∀ v : X, ∃ n, t ^ n • v = 0)
    (f : Module.End K X) {c : K} (hc : IsUnit c) (hf : ∀ w : X, t • w = 0 → f w = c • w) {v : X}
    (hv : f v = 0) : v = 0 := by
  obtain ⟨k, hk⟩ := ht v
  induction k generalizing v with
  | zero => rwa [pow_zero, one_smul] at hk
  | succ k ih =>
    -- `t v` is again in the kernel and is killed by `t ^ k`, so `t v = 0`, and then `f` acts on
    -- `v` by the unit `c`.
    have htv : t • v = 0 := ih (by rw [map_smul, hv, smul_zero]) (by rwa [smul_smul, ← pow_succ])
    exact hc.smul_left_cancel.1 ((hf v htv).symm.trans (hv.trans (smul_zero _).symm))

/-- A power series in `f` applied to a vector killed by `f ^ k` does not change when it is
truncated at any length beyond `k`, whatever its coefficients. -/
theorem Module.End.sum_range_smul_pow_apply_eq_of_le {R S M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [SMulZeroClass S M] (f : Module.End R M) (c : ℕ → S)
    {x : M} {k l : ℕ} (hk : (f ^ k) x = 0) (hkl : k ≤ l) :
    ∑ i ∈ Finset.range l, c i • (f ^ i) x = ∑ i ∈ Finset.range k, c i • (f ^ i) x := by
  have h : ∑ i ∈ Finset.Ico k l, c i • (f ^ i) x = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [Module.End.pow_map_zero_of_le (Finset.mem_Ico.1 hi).1 hk, smul_zero]
  rw [← Finset.sum_range_add_sum_Ico _ hkl, h, add_zero]

section Series

namespace Module.End

variable {R S M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DistribSMul S M]
  (f : Module.End R M) (hf : ∀ x, ∃ n, (f ^ n) x = 0) (c : ℕ → S)

/-- The series `∑ cᵢ • fⁱ x` truncated at the power of `f` chosen to kill `x` is its truncation at
any power of `f` killing `x`. -/
private theorem sum_range_choose_smul_pow_apply_eq {x : M} {k : ℕ} (hk : (f ^ k) x = 0) :
    ∑ i ∈ Finset.range (hf x).choose, c i • (f ^ i) x = ∑ i ∈ Finset.range k, c i • (f ^ i) x := by
  rw [← sum_range_smul_pow_apply_eq_of_le f c (hf x).choose_spec (le_max_left _ k),
    sum_range_smul_pow_apply_eq_of_le f c hk (le_max_right _ k)]

/-- **A power series in a locally nilpotent endomorphism.** If every vector of `M` is killed by
some power of `f`, then for any coefficients `c` the series `∑ cᵢ • fⁱ x` is a finite sum at every
vector `x`, and it is `R`-linear in `x` when the coefficients commute with the scalars of `R`. At a
vector killed by `f ^ k` it is the series truncated at length `k`
(`Module.End.locallyNilpotentSeries_apply_eq_sum`). -/
noncomputable def locallyNilpotentSeries [SMulCommClass S R M] : M →ₗ[R] M where
  toFun x := ∑ i ∈ Finset.range (hf x).choose, c i • (f ^ i) x
  map_add' x y := by
    obtain ⟨k, hx⟩ := hf x
    obtain ⟨l, hy⟩ := hf y
    have hx' := pow_map_zero_of_le (le_max_left k l) hx
    have hy' := pow_map_zero_of_le (le_max_right k l) hy
    have hxy : (f ^ max k l) (x + y) = 0 := by rw [map_add, hx', hy', add_zero]
    rw [sum_range_choose_smul_pow_apply_eq f hf c hx',
      sum_range_choose_smul_pow_apply_eq f hf c hy', sum_range_choose_smul_pow_apply_eq f hf c hxy,
      ← Finset.sum_add_distrib]
    simp only [map_add, smul_add]
  map_smul' r x := by
    obtain ⟨k, hx⟩ := hf x
    have hrx : (f ^ k) (r • x) = 0 := by rw [map_smul, hx, smul_zero]
    rw [sum_range_choose_smul_pow_apply_eq f hf c hx,
      sum_range_choose_smul_pow_apply_eq f hf c hrx, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_comm]

/-- At a vector killed by `f ^ k`, the power series in `f` with coefficients `c` is the series
`∑ cᵢ • fⁱ x` truncated at length `k`. -/
theorem locallyNilpotentSeries_apply_eq_sum [SMulCommClass S R M] {x : M} {k : ℕ}
    (hk : (f ^ k) x = 0) :
    locallyNilpotentSeries f hf c x = ∑ i ∈ Finset.range k, c i • (f ^ i) x :=
  sum_range_choose_smul_pow_apply_eq f hf c hk

end Module.End

end Series

section RatSeries

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] [Module ℚ M]
  (f : Module.End R M) (hf : ∀ x, ∃ n, (f ^ n) x = 0) (c : ℕ → ℚ)

/-- A rational power series in `f` without constant term lowers the order of nilpotence of `f`
at a vector: if `f ^ (k + 1)` kills `x`, then `f ^ k` kills the value of the series at `x`. -/
theorem pow_apply_locallyNilpotentSeries_eq_zero (hc : c 0 = 0) {x : M} {k : ℕ}
    (hk : (f ^ (k + 1)) x = 0) : (f ^ k) (locallyNilpotentSeries f hf c x) = 0 := by
  rw [locallyNilpotentSeries_apply_eq_sum f hf c hk, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases i with _ | i
  · rw [hc, zero_smul, map_zero]
  · rw [map_rat_smul, ← _root_.mul_apply_eq_comp, ← pow_add,
      pow_map_zero_of_le (by lia) hk, smul_zero]

/-- A rational power series in `f` without constant term is locally nilpotent with the same
orders as `f`: at a vector killed by `f ^ n`, its `n`-th power vanishes. -/
theorem pow_locallyNilpotentSeries_apply_eq_zero (hc : c 0 = 0) {x : M} {n : ℕ}
    (hn : (f ^ n) x = 0) : (locallyNilpotentSeries f hf c ^ n) x = 0 := by
  induction n generalizing x with
  | zero => simpa using hn
  | succ n ih =>
    rw [pow_succ, _root_.mul_apply_eq_comp]
    exact ih (pow_apply_locallyNilpotentSeries_eq_zero f hf c hc hn)

end Module.End

end RatSeries

/-- The orbit `x, u x, u² x, …` of a vector killed by `u ^ (n + 1)` may be truncated to its first
`n + 1` positions without changing its span. -/
theorem Module.End.span_range_pow_apply_eq_span_range_fin {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (u : Module.End R M) {x : M} {n : ℕ}
    (h0 : (u ^ (n + 1)) x = 0) :
    Submodule.span R (Set.range fun i : ℕ ↦ (u ^ i) x) =
      Submodule.span R (Set.range fun i : Fin (n + 1) ↦ (u ^ (i : ℕ)) x) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    rcases le_or_gt i n with hi | hi
    · exact Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
    · simp [Module.End.pow_map_zero_of_le hi h0]
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(i : ℕ), rfl⟩

/-- **Commuting endomorphisms on a common kernel.** For commuting `f` and `g`, the power
`(f + g) ^ (k + m)` kills `ker (f ^ k) ⊓ ker (g ^ m)`: each term `fⁱ gʲ`, `i + j = k + m`, of its
binomial expansion has `k ≤ i` or `m ≤ j`. -/
theorem Module.End.ker_pow_inf_ker_pow_le_ker_add_pow_of_commute {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {f g : Module.End R M} (h : Commute f g) (k m : ℕ) :
    LinearMap.ker (f ^ k) ⊓ LinearMap.ker (g ^ m) ≤ LinearMap.ker ((f + g) ^ (k + m)) := by
  intro v hv
  obtain ⟨hk, hm⟩ := Submodule.mem_inf.1 hv
  rw [LinearMap.mem_ker] at hk hm ⊢
  rw [h.add_pow', LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [LinearMap.smul_apply]
  obtain hi | hj : k ≤ ij.1 ∨ m ≤ ij.2 := by omega
  · rw [(h.pow_pow ij.1 ij.2).eq, _root_.mul_apply_eq_comp, pow_map_zero_of_le hi hk, map_zero,
      smul_zero]
  · rw [_root_.mul_apply_eq_comp, pow_map_zero_of_le hj hm, map_zero, smul_zero]

/-- The sum of two commuting locally nilpotent endomorphisms is locally nilpotent. -/
theorem Module.End.exists_pow_add_apply_eq_zero_of_commute {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {f g : Module.End R M} (h : Commute f g)
    (hf : ∀ x, ∃ n, (f ^ n) x = 0) (hg : ∀ x, ∃ n, (g ^ n) x = 0) (x : M) :
    ∃ n, ((f + g) ^ n) x = 0 := by
  obtain ⟨k, hk⟩ := hf x
  obtain ⟨m, hm⟩ := hg x
  exact ⟨k + m, LinearMap.mem_ker.1 (ker_pow_inf_ker_pow_le_ker_add_pow_of_commute h k m
    (Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 hk, LinearMap.mem_ker.2 hm⟩))⟩

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- A power of `-f` kills a vector exactly when the same power of `f` does, so `-f` is locally
nilpotent exactly when `f` is. -/
@[simp]
theorem Module.End.neg_pow_apply_eq_zero_iff (f : Module.End R M) (n : ℕ) (x : M) :
    ((-f) ^ n) x = 0 ↔ (f ^ n) x = 0 := by
  rcases neg_one_pow_eq_or (Module.End R M) n with h | h <;>
    simp [neg_pow, h]

/-- If every vector is annihilated by some power of `f`, then `1 + f` is invertible. -/
theorem Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero (f : Module.End R M)
    (hf : ∀ x, ∃ n, (f ^ n) x = 0) : IsUnit (1 + f) := by
  have hneg : ∀ (n : ℕ) (x : M), (f ^ n) x = 0 → ((-f) ^ n) x = 0 :=
    fun n x ↦ (f.neg_pow_apply_eq_zero_iff n x).2
  rw [Module.End.isUnit_iff]
  refine ⟨(injective_iff_map_eq_zero (1 + f)).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hf x
    have h := LinearMap.congr_fun (geom_sum_mul_neg (-f) n) x
    rw [sub_neg_eq_add, _root_.mul_apply_eq_comp, hx, map_zero, LinearMap.sub_apply,
      _root_.one_apply_eq_self, hneg n x hn, sub_zero] at h
    exact h.symm
  · obtain ⟨n, hn⟩ := hf y
    refine ⟨(∑ i ∈ Finset.range n, (-f) ^ i) y, ?_⟩
    have h := LinearMap.congr_fun (mul_neg_geom_sum (-f) n) y
    rwa [sub_neg_eq_add, _root_.mul_apply_eq_comp, LinearMap.sub_apply, _root_.one_apply_eq_self,
      hneg n y hn, sub_zero] at h

/-- If `f` is the identity up to a map lowering an exhaustive increasing filtration `p` with
`p 0 = ⊥`, that is `f x - x ∈ p n` whenever `x ∈ p (n + 1)`, then `f` is bijective: `f - 1` is
locally nilpotent. -/
theorem Module.End.bijective_of_sub_mem_filtration {p : ℕ → Submodule R M} (hp0 : p 0 = ⊥)
    (hp : ∀ x, ∃ n, x ∈ p n) {f : Module.End R M}
    (hf : ∀ n x, x ∈ p (n + 1) → f x - x ∈ p n) : Function.Bijective f := by
  have hnil (n : ℕ) : ∀ x ∈ p n, ((f - 1) ^ n) x = 0 := by
    induction n with
    | zero =>
      intro x hx
      rw [hp0, Submodule.mem_bot] at hx
      rw [hx, map_zero]
    | succ n ih =>
      intro x hx
      rw [pow_succ, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
      exact ih _ (hf n x hx)
  have h := (f - 1).isUnit_one_add_of_forall_exists_pow_apply_eq_zero fun x ↦
    (hp x).imp fun n ↦ hnil n x
  rwa [add_sub_cancel, Module.End.isUnit_iff] at h

section Ring

variable {S N : Type*} [Ring S] [AddCommGroup N] [Module S N]

/-- If `f` is locally nilpotent and homogeneous of degree zero for a grading by submodules, then so
is the inverse of `1 + f`: on a homogeneous vector it is a finite geometric series in `-f`. -/
theorem LinearMap.IsHomogeneous.ringInverse_one_add {ι : Type*} [AddMonoid ι]
    {𝒜 : ι → Submodule S N} {f : Module.End S N}
    (hf : LinearMap.IsHomogeneous f 𝒜 𝒜 0) (hnil : ∀ x, ∃ n, (f ^ n) x = 0) :
    LinearMap.IsHomogeneous (Ring.inverse (1 + f)) 𝒜 𝒜 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  obtain ⟨n, hn⟩ := hnil x
  have hpow : ∀ i : ℕ, ((-f) ^ i) x ∈ 𝒜 p := by
    intro i
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', _root_.mul_apply_eq_comp, LinearMap.neg_apply]
      simpa only [add_zero] using neg_mem (hf.map_mem ih)
  set y := (∑ i ∈ Finset.range n, (-f) ^ i) x with hy_def
  have hy : (1 + f) y = x := by
    have h := LinearMap.congr_fun (mul_neg_geom_sum (-f) n) x
    rwa [sub_neg_eq_add, _root_.mul_apply_eq_comp, LinearMap.sub_apply, _root_.one_apply_eq_self,
      neg_pow, _root_.mul_apply_eq_comp, hn, map_zero, sub_zero] at h
  have hinv : Ring.inverse (1 + f) x = y := by
    rw [← hy, ← _root_.mul_apply_eq_comp,
      Ring.inverse_mul_cancel _ (Module.End.isUnit_one_add_of_forall_exists_pow_apply_eq_zero f
        hnil), _root_.one_apply_eq_self]
  rw [hinv, add_zero, hy_def, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ ↦ hpow i

end Ring

section Finsupp

open Finsupp

variable {R ι α : Type*} [Semiring R] [LT α]

/-- **Strictly lowering a well-founded weight on a basis is locally nilpotent.** Let `w` be a
weight on `ι` whose strict order `w j < w i` is well-founded, as is automatic when `ι` is finite
and `α` is a preorder, or when `<` is well-founded on `α`. If an endomorphism `f` of `ι →₀ R`
sends each basis vector `single i 1` into the span of the basis vectors of strictly smaller
weight, then every vector is killed by a power of `f`. -/
theorem Module.End.exists_pow_apply_eq_zero_of_forall_mem_support_lt
    (f : Module.End R (ι →₀ R)) (w : ι → α) (hw : WellFounded (InvImage (· < ·) w))
    (hf : ∀ i, ∀ j ∈ (f (single i 1)).support, w j < w i) (x : ι →₀ R) :
    ∃ k, (f ^ k) x = 0 := by
  let N : Submodule R (ι →₀ R) :=
    { carrier := {x | ∃ k, (f ^ k) x = 0}
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨max a b, ?_⟩
        rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) ha,
          Module.End.pow_map_zero_of_le (le_max_right _ _) hb, add_zero]
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro c x ⟨a, ha⟩
        exact ⟨a, by rw [map_smul, ha, smul_zero]⟩ }
  have hN : ∀ x, x ∈ N ↔ ∃ k, (f ^ k) x = 0 := fun _ ↦ Iff.rfl
  -- Well-founded induction on the weight: `f (single i 1)` involves only basis vectors of
  -- smaller weight, each of which is killed by a power of `f` by induction.
  have hsingle : ∀ i, single i (1 : R) ∈ N := by
    intro i
    induction i using hw.induction with
    | _ i ih =>
      have hfi : f (single i 1) ∈ N := by
        rw [← Finsupp.sum_single (f (single i 1))]
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        rw [← Finsupp.smul_single_one]
        exact N.smul_mem _ (ih j (hf i j hj))
      obtain ⟨k, hk⟩ := (hN _).1 hfi
      exact (hN _).2 ⟨k + 1, by rw [pow_succ, _root_.mul_apply_eq_comp, hk]⟩
  have hx : x ∈ N := by
    induction x using Finsupp.induction_linear with
    | zero => exact N.zero_mem
    | add x y hx hy => exact N.add_mem hx hy
    | single i c =>
      rw [← Finsupp.smul_single_one]
      exact N.smul_mem _ (hsingle i)
  exact (hN x).1 hx

end Finsupp

section Family

namespace Module.End

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The submodule of vectors killed by every composite `f i₁ ∘ ⋯ ∘ f i_d` of `d` members of a
family `f` of endomorphisms (`Module.End.mem_wordKer_iff`). Only `0` is killed by the empty
composite, and `x` is killed by all composites of length `d + 1` exactly when every `f i x` is
killed by all composites of length `d` (`Module.End.mem_wordKer_succ`).

These submodules increase with `d` (`Module.End.monotone_wordKer`). The family is *locally
nilpotent* when they exhaust the module, `⨆ d, wordKer f d = ⊤`: every vector is killed by all
sufficiently long composites (`Module.End.iSup_wordKer_eq_top_iff`). -/
def wordKer (f : ι → Module.End R M) : ℕ → Submodule R M
  | 0 => ⊥
  | d + 1 => ⨅ i, (wordKer f d).comap (f i)

variable (f : ι → Module.End R M)

/-- Only `0` is killed by the empty composite. -/
@[simp]
theorem wordKer_zero : wordKer f 0 = ⊥ :=
  (rfl)

/-- The recursive description of `wordKer f (d + 1)`. -/
theorem wordKer_succ (d : ℕ) : wordKer f (d + 1) = ⨅ i, (wordKer f d).comap (f i) :=
  (rfl)

/-- A vector is killed by all composites of length `d + 1` exactly when its image under every
member of the family is killed by all composites of length `d`. -/
@[simp]
theorem mem_wordKer_succ {d : ℕ} {x : M} : x ∈ wordKer f (d + 1) ↔ ∀ i, f i x ∈ wordKer f d := by
  simp only [wordKer_succ, Submodule.mem_iInf, Submodule.mem_comap]

/-- A vector lies in `wordKer f d` exactly when it is killed by the composite of every word of
length `d` in the family `f`. -/
theorem mem_wordKer_iff {d : ℕ} {x : M} :
    x ∈ wordKer f d ↔ ∀ w : List ι, w.length = d → (w.map f).prod x = 0 := by
  induction d generalizing x with
  | zero => simp [List.length_eq_zero_iff]
  | succ d ih =>
    simp only [mem_wordKer_succ, ih]
    refine ⟨fun h w hw ↦ ?_, fun h i w hw ↦ ?_⟩
    · obtain rfl | ⟨w, i, rfl⟩ := w.eq_nil_or_concat
      · simp at hw
      · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
          Nat.add_right_cancel_iff] at hw
        simpa [_root_.mul_apply_eq_comp] using h i w hw
    · simpa [_root_.mul_apply_eq_comp] using h (w ++ [i]) (by simp [hw])

/-- A vector killed by all composites of length `d` is killed by all longer composites. -/
theorem monotone_wordKer : Monotone (wordKer f) := by
  refine monotone_nat_of_le_succ fun d ↦ ?_
  induction d with
  | zero => exact bot_le
  | succ d ih => exact iInf_mono fun i ↦ Submodule.comap_mono ih

/-- The family `f` is locally nilpotent, `⨆ d, wordKer f d = ⊤`, exactly when every vector is
killed by all composites of some length. -/
theorem iSup_wordKer_eq_top_iff : ⨆ d, wordKer f d = ⊤ ↔ ∀ x, ∃ d, x ∈ wordKer f d := by
  simp only [Submodule.eq_top_iff', Submodule.mem_iSup_of_directed _
    (monotone_wordKer f).directed_le]

/-- On a finitely generated module, a family is locally nilpotent exactly when all its composites of
some fixed length vanish. -/
theorem exists_wordKer_eq_top_iff_of_finite [Module.Finite R M] :
    (∃ d, wordKer f d = ⊤) ↔ ⨆ d, wordKer f d = ⊤ := by
  rw [iSup_wordKer_eq_top_iff]
  refine ⟨fun ⟨d, hd⟩ x ↦ ⟨d, hd ▸ Submodule.mem_top⟩, fun h ↦ ?_⟩
  choose d hd using h
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨t.sup d, top_le_iff.1 (ht ▸ Submodule.span_le.2 fun x hx ↦ ?_)⟩
  exact monotone_wordKer f (Finset.le_sup hx) (hd x)

/-- If no nonzero vector is killed by every member of the family, then no nonzero vector is killed
by all composites of a given length. -/
theorem wordKer_eq_bot_of_iInf_ker_eq_bot (hf : ⨅ i, LinearMap.ker (f i) = ⊥) (d : ℕ) :
    wordKer f d = ⊥ := by
  induction d with
  | zero => exact wordKer_zero f
  | succ d ih => simp only [wordKer_succ, ih, Submodule.comap_bot, hf]

/-- For a nonempty family all of whose members equal `g`, `wordKer` is the kernel of `g ^ d`. -/
theorem wordKer_const [Nonempty ι] (g : Module.End R M) (d : ℕ) :
    wordKer (fun _ : ι ↦ g) d = LinearMap.ker (g ^ d) := by
  induction d with
  | zero => rw [wordKer_zero, pow_zero, Module.End.one_eq_id, LinearMap.ker_id]
  | succ d ih => rw [wordKer_succ, ih, iInf_const, pow_succ, Module.End.mul_eq_comp,
      LinearMap.ker_comp]

/-- Words in the positive powers `f i ^ p` kill what words of the same length in `f` kill. -/
theorem wordKer_le_wordKer_pow {p : ℕ} (hp : p ≠ 0) (d : ℕ) :
    wordKer f d ≤ wordKer (fun i ↦ f i ^ p) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro x hx
    rw [mem_wordKer_succ] at hx ⊢
    intro i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have hstep : ∀ y ∈ wordKer f d, f i y ∈ wordKer f d := fun y hy ↦
      (mem_wordKer_succ f).1 (monotone_wordKer f d.le_succ hy) i
    rw [pow_succ, _root_.mul_apply_eq_comp]
    exact ih (Module.End.pow_apply_mem_of_forall_mem k hstep _ (hx i))

/-- If every `g k` is a linear combination of members of `f`, then every vector killed by the words
of length `d` in `f` is killed by the words of length `d` in `g`. -/
theorem wordKer_le_wordKer_of_mem_span {R κ : Type*} [CommSemiring R] [Module R M]
    {f : ι → Module.End R M} {g : κ → Module.End R M}
    (h : ∀ k, g k ∈ Submodule.span R (Set.range f)) (d : ℕ) : wordKer f d ≤ wordKer g d := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro x hx
    rw [mem_wordKer_succ] at hx ⊢
    intro k
    have hle : Submodule.span R (Set.range f) ≤
        (wordKer f d).comap (LinearMap.applyₗ x : Module.End R M →ₗ[R] M) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hx)
    exact ih (hle (h k))

/-- Changing the sign of each operator preserves every word kernel. -/
@[simp]
theorem wordKer_neg {V : Type*} [AddCommGroup V] [Module R V]
    (g : ι → End R V) (d : ℕ) : wordKer (fun i ↦ -g i) d = wordKer g d := by
  induction d with
  | zero => simp
  | succ d ih =>
    ext x
    rw [mem_wordKer_succ, ih, mem_wordKer_succ]
    simp only [LinearMap.neg_apply, mem_wordKer_iff, map_neg, neg_eq_zero]

variable {f} {f' : ι → Module.End R N} {g : M →ₗ[R] N}

/-- A linear map intertwining two families of endomorphisms maps `wordKer f d` into
`wordKer f' d`. -/
theorem map_wordKer_le (hg : ∀ i, g ∘ₗ f i = f' i ∘ₗ g) (d : ℕ) :
    (wordKer f d).map g ≤ wordKer f' d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_wordKer_succ] at hx
    rw [mem_wordKer_succ]
    intro i
    rw [← LinearMap.comp_apply, ← hg i, LinearMap.comp_apply]
    exact ih (Submodule.mem_map_of_mem (hx i))

/-- An injective linear map intertwining two families of endomorphisms pulls `wordKer f' d` back to
`wordKer f d`. -/
theorem comap_wordKer_of_injective (hg : ∀ i, g ∘ₗ f i = f' i ∘ₗ g)
    (hinj : Function.Injective g) (d : ℕ) : (wordKer f' d).comap g = wordKer f d := by
  induction d with
  | zero => simpa using LinearMap.ker_eq_bot_of_injective hinj
  | succ d ih =>
    ext x
    simp only [Submodule.mem_comap, mem_wordKer_succ]
    refine forall_congr' fun i ↦ ?_
    rw [← ih, Submodule.mem_comap, ← LinearMap.comp_apply g, hg i, LinearMap.comp_apply]

/-- Local nilpotence passes to quotients: the image of a locally nilpotent family under a
surjective intertwining linear map is locally nilpotent. -/
theorem iSup_wordKer_eq_top_of_surjective (hg : ∀ i, g ∘ₗ f i = f' i ∘ₗ g)
    (hsurj : Function.Surjective g) (hf : ⨆ d, wordKer f d = ⊤) : ⨆ d, wordKer f' d = ⊤ := by
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 hsurj, LinearMap.range_eq_map, ← hf,
    Submodule.map_iSup]
  exact iSup_mono (map_wordKer_le hg)

/-- Local nilpotence passes to submodules: a family intertwined by an injective linear map with a
locally nilpotent family is locally nilpotent. -/
theorem iSup_wordKer_eq_top_of_injective (hg : ∀ i, g ∘ₗ f i = f' i ∘ₗ g)
    (hinj : Function.Injective g) (hf' : ⨆ d, wordKer f' d = ⊤) : ⨆ d, wordKer f d = ⊤ := by
  rw [iSup_wordKer_eq_top_iff] at hf' ⊢
  intro x
  obtain ⟨d, hd⟩ := hf' (g x)
  exact ⟨d, comap_wordKer_of_injective hg hinj d ▸ hd⟩

/-! ### Images of words -/

/-- The submodule spanned by the images of all composites `f i₁ ∘ ⋯ ∘ f i_d` of `d` members of a
family `f` of endomorphisms (`Module.End.wordRange_eq_span`). These submodules decrease with `d`
(`Module.End.antitone_wordRange`), starting from the whole module. -/
def wordRange (f : ι → Module.End R M) : ℕ → Submodule R M
  | 0 => ⊤
  | d + 1 => ⨆ i, (wordRange f d).map (f i)

variable (f)

/-- The image of the empty composite is the whole module. -/
@[simp]
theorem wordRange_zero : wordRange f 0 = ⊤ :=
  (rfl)

/-- The recursive description of `wordRange f (d + 1)`. -/
theorem wordRange_succ (d : ℕ) : wordRange f (d + 1) = ⨆ i, (wordRange f d).map (f i) :=
  (rfl)

/-- Every member of the family maps `wordRange f d` into `wordRange f (d + 1)`. -/
theorem map_wordRange_le_succ (d : ℕ) (i : ι) : (wordRange f d).map (f i) ≤ wordRange f (d + 1) :=
  le_iSup (fun i ↦ (wordRange f d).map (f i)) i

/-- The submodules `wordRange f d` decrease with `d`. -/
theorem antitone_wordRange : Antitone (wordRange f) := by
  refine antitone_nat_of_succ_le fun d ↦ ?_
  induction d with
  | zero => exact le_top
  | succ d ih => exact iSup_mono fun i ↦ Submodule.map_mono ih

variable {f} in
/-- `wordRange f` is the smallest filtration starting at `⊤` that every `f i` shifts by one
step. -/
theorem wordRange_le {F : ℕ → Submodule R M} {n : ℕ} (h0 : F 0 = ⊤)
    (hF : ∀ k < n, ∀ i, (F k).map (f i) ≤ F (k + 1)) {d : ℕ} (hd : d ≤ n) :
    wordRange f d ≤ F d := by
  induction d with
  | zero => rw [h0]; exact le_top
  | succ d ih =>
    exact iSup_le fun i ↦ (Submodule.map_mono (ih (Nat.le_of_succ_le hd))).trans (hF d hd i)

/-- The composite of a word of length `d` in the family `f` takes values in `wordRange f d`. -/
theorem prod_map_apply_mem_wordRange (w : List ι) (x : M) :
    (w.map f).prod x ∈ wordRange f w.length := by
  induction w with
  | nil => exact Submodule.mem_top
  | cons i w ih =>
    simpa only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.length_cons] using
      map_wordRange_le_succ f w.length i (Submodule.mem_map_of_mem ih)

/-- `wordRange f d` is spanned by the values of the composites of all words of length `d` in the
family `f`. -/
theorem wordRange_eq_span (d : ℕ) :
    wordRange f d =
      Submodule.span R {y | ∃ w : List ι, w.length = d ∧ ∃ x, (w.map f).prod x = y} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction d with
    | zero => exact fun x _ ↦ Submodule.subset_span ⟨[], rfl, x, by simp⟩
    | succ d ih =>
      refine iSup_le fun i ↦ (Submodule.map_mono ih).trans ((Submodule.map_span_le _ _ _).2 ?_)
      rintro _ ⟨w, rfl, x, rfl⟩
      exact Submodule.subset_span ⟨i :: w, rfl, x, by simp [mul_apply_eq_comp]⟩
  · rintro _ ⟨w, rfl, x, rfl⟩
    exact prod_map_apply_mem_wordRange f w x

/-- All composites of length `d` in the family `f` have zero image exactly when they kill every
vector. -/
theorem wordRange_eq_bot_iff (d : ℕ) : wordRange f d = ⊥ ↔ wordKer f d = ⊤ := by
  simp only [wordRange_eq_span, Submodule.span_eq_bot, Submodule.eq_top_iff', mem_wordKer_iff]
  exact ⟨fun h x w hw ↦ h _ ⟨w, hw, x, rfl⟩, by rintro h _ ⟨w, hw, x, rfl⟩; exact h x w hw⟩

/-- An additive map intertwining two families of endomorphisms maps `wordRange` into
`wordRange`. -/
theorem map_mem_wordRange {N : Type*} [AddCommMonoid N] [Module R N]
    {f : ι → Module.End R M} {f' : ι → Module.End R N} {g : M →+ N}
    (hg : ∀ i x, g (f i x) = f' i (g x)) {d : ℕ} {x : M} (hx : x ∈ wordRange f d) :
    g x ∈ wordRange f' d := by
  induction d generalizing x with
  | zero => exact Submodule.mem_top
  | succ d ih =>
    rw [wordRange_succ] at hx ⊢
    refine Submodule.iSup_induction (p := fun i ↦ (wordRange f d).map (f i))
      (motive := fun y ↦ g y ∈ ⨆ i, (wordRange f' d).map (f' i)) hx
      (fun i y hy ↦ ?_) (by simp)
      (fun y z ihy ihz ↦ by rw [map_add]; exact Submodule.add_mem _ ihy ihz)
    rcases hy with ⟨z, hz, rfl⟩
    rw [hg]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem (ih hz))

end Module.End

end Family
