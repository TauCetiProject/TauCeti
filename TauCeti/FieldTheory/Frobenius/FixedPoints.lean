/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.LinearAlgebra.LinearMap.LocallyFinite
import Mathlib.FieldTheory.Perfect
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.PolynomialFixedPoint
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.RangeSpan
import TauCeti.LinearAlgebra.Basis.Span.Extend
import TauCeti.LinearAlgebra.FiniteDimensional.Semilinear
import TauCeti.LinearAlgebra.LinearIndependent.Iterate
import TauCeti.LinearAlgebra.LinearIndependent.Semilinear
import TauCeti.LinearAlgebra.LinearMap.FixedPoints
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpanningColumns
import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Fixed vectors of Frobenius-semilinear maps over separably closed fields

Let `k` be a separably closed field of characteristic `p > 0`, let `q = p ^ f` with `f > 0`,
and let `σ : k → k` be the `q`-power Frobenius `x ↦ x ^ q`. Let `V` be a finite-dimensional
`k`-vector space and `F : V → V` a `σ`-semilinear map whose range spans `V`; if `k` is algebraically
closed, this says that `F` is injective. This file proves *Lang's lemma*: `V` has a basis of
`F`-fixed vectors. In matrix form, every invertible `A` over `k` can be
written as `B σ(B)⁻¹` for an invertible `B`, where `σ` acts entrywise; this is Lang's theorem for
the general linear group. If `F` is not assumed to be injective, it still has a nonzero fixed vector
as soon as some vector is not killed by any iterate of `F`.

The fixed vectors are not a `k`-subspace, only an `𝔽_q`-subspace, so the result is genuinely
nonlinear. The proof has two steps.

* A nonzero `F`-fixed vector exists. Choose `v` which is not killed by any iterate of `F`, for
  instance any `v ≠ 0` if `F` is injective, and let `v, F v, …, Fⁿ v` be linearly independent with
  `Fⁿ⁺¹ v = ∑ aᵢ Fⁱ v`. The vector `∑ dⱼ Fʲ v` is fixed exactly when its coordinates `dⱼ` satisfy
  `d₀ = a₀ σ(dₙ)` and `dⱼ₊₁ = σ(dⱼ) + aⱼ₊₁ σ(dₙ)`. Writing `t = dₙ`, all coordinates are additive
  polynomials in `t`, and the remaining condition is one polynomial equation
  `∑ σⁿ⁻ⁱ(aᵢ) t ^ (qⁿ⁻ⁱ⁺¹) = t` in `t`, which has a nonzero root in `k`.
* The fixed vectors span. Otherwise `F` induces a semilinear map with spanning range on the quotient
  by their span. It is injective, so it has a nonzero fixed vector by the first step.
  A lift `w` of it satisfies `F w = w + ∑ cᵢ vᵢ` with `vᵢ` fixed, and
  solving the Artin–Schreier equations `sᵢ ^ q - sᵢ = -cᵢ` makes `w + ∑ sᵢ vᵢ` fixed, a
  contradiction.

The fixed vectors also span when `V` has any dimension, if `F` maps linearly independent vectors to
linearly independent vectors and is *locally finite*: every vector then lies in a finite-dimensional
`F`-stable subspace, to which Lang's lemma applies. If `k` is algebraically closed, the first
condition says that `F` is injective. If `K` is a finite subfield of `k` with `q` elements, the
fixed vectors form a `K`-subspace `W` of `V`, and `V` is the base change `k ⊗[K] W`. In this form
the result gives Drinfeld's lemma for finite étale covers of `X × Spec k`, in
`TauCeti.RingTheory.Etale.PartialFrobenius.Descent`.

Lang's lemma is the residue-field step of the Dieudonné–Manin classification: over `k⟦π⟧` with the
coefficientwise Frobenius, an invertible matrix `A` is likewise `B σ(B)⁻¹`, by lifting the
solution modulo `π` through successive approximation, so that unit-root Frobenius modules are
trivial.

## Main results

Over a separably closed field:

* `LinearMap.exists_ne_zero_isFixedPt_of_injective_iterateFrobenius`: an injective
  Frobenius-semilinear map on a nonzero finite-dimensional space has a nonzero fixed vector.
* `LinearMap.span_fixedPoints_eq_top_of_span_range_eq_top_iterateFrobenius`,
  `LinearMap.exists_basis_isFixedPt_of_span_range_eq_top_iterateFrobenius`: if the range of the map
  spans the space, then the fixed vectors span it, and there is a basis of fixed vectors.
* `LinearMap.le_span_fixedPoints_of_linearIndependent_iterateFrobenius`,
  `LinearMap.le_span_fixedPoints_of_linearIndependent`: on a space of any dimension, if the map
  preserves linear independence, then the span of its fixed vectors contains every
  finite-dimensional stable subspace.
* `LinearMap.IsLocallyFinite.span_fixedPoints_eq_top_of_linearIndependent_iterateFrobenius`: if the
  map is also locally finite, then the fixed vectors span the space.
* `LinearMap.IsLocallyFinite.isBaseChange_fixedPoints_of_linearIndependent`: over a finite field
  with `q` elements, a space with a locally finite `q`-Frobenius-semilinear map that preserves
  linear independence is the base change of the subspace of fixed vectors.
* `LinearMap.exists_ne_zero_isFixedPt_of_iterate_ne_zero_iterateFrobenius`: a
  Frobenius-semilinear map, not necessarily injective, has a nonzero fixed vector if some vector is
  not killed by any of its iterates.
* `Matrix.exists_isUnit_mul_map_iterateFrobenius_eq`: Lang's theorem for `GLₙ(k)`, every
  invertible `A` has an invertible `B` with `A σ(B) = B`.

Over an algebraically closed field:

* `LinearMap.span_fixedPoints_eq_top_of_injective_iterateFrobenius`,
  `LinearMap.exists_basis_isFixedPt_of_injective_iterateFrobenius`: the fixed vectors of an
  injective map on a finite-dimensional space span the space, and there is a basis of fixed
  vectors.
* `LinearMap.le_span_fixedPoints_of_injective_iterateFrobenius`,
  `LinearMap.le_span_fixedPoints_of_injective`: on a space of any dimension, the span of the fixed
  vectors of an injective map contains every finite-dimensional stable subspace.
* `LinearMap.IsLocallyFinite.span_fixedPoints_eq_top_of_injective_iterateFrobenius`: the fixed
  vectors also span a space of any dimension, if the map is injective and locally finite.
* `LinearMap.IsLocallyFinite.isBaseChange_fixedPoints`: over a finite field with `q` elements, a
  space with a locally finite injective `q`-Frobenius-semilinear map is the base change of the
  subspace of fixed vectors.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563, for Lang's
  theorem for connected algebraic groups, of which the matrix form here is the case `GLₙ`.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1, for fixed vectors of
  unit-root Frobenius modules.
-/

public section

open Function Polynomial Submodule Module Finset

namespace IsSepClosed

variable {k : Type*} [Field k] [IsSepClosed k]

/-- Over a separably closed field in which `q > 1` is zero, and for coefficients `a₀, …, aₙ` not all
zero, the equation `∑ aᵢ ^ (q ^ (n - i)) t ^ (q ^ (n - i + 1)) = t` has a nonzero solution `t`. -/
private theorem exists_ne_zero_sum_pow_eq_self {q : ℕ} (hq : 1 < q) (hq0 : (q : k) = 0) (a : ℕ → k)
    (n : ℕ) (ha : ∃ i ≤ n, a i ≠ 0) :
    ∃ t : k, t ≠ 0 ∧ ∑ i ∈ range (n + 1), a i ^ q ^ (n - i) * t ^ q ^ (n - i + 1) = t := by
  set g : k[X] := ∑ i ∈ range (n + 1), C (a i ^ q ^ (n - i)) * X ^ q ^ (n - i + 1) with hg_def
  have hcoeff (d : ℕ) : g.coeff d =
      ∑ i ∈ range (n + 1), if d = q ^ (n - i + 1) then a i ^ q ^ (n - i) else 0 := by
    simp only [g, finsetSum_coeff, coeff_C_mul_X_pow]
  have hg : g ≠ 0 := by
    obtain ⟨i₀, hi₀, hai₀⟩ := ha
    intro h
    have h₀ := hcoeff (q ^ (n - i₀ + 1))
    rw [h, coeff_zero, Finset.sum_eq_single i₀] at h₀
    · simp only [↓reduceIte] at h₀
      exact hai₀ (pow_eq_zero_iff (by positivity) |>.1 h₀.symm)
    · intro i hi hne
      refine ite_eq_right_iff.2 fun heq ↦ ?_
      have := Nat.pow_right_injective hq heq
      simp only [mem_range] at hi
      omega
    · intro h
      simp only [mem_range] at h
      omega
  have h2 : X ^ 2 ∣ g := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [hcoeff]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun heq ↦ ?_
    have : q ≤ q ^ (n - i + 1) := Nat.le_self_pow (by omega) q
    omega
  have hd : derivative g = 0 := by
    rw [hg_def, derivative_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [derivative_C_mul, derivative_X_pow]
    simp [hq0]
  obtain ⟨t, ht0, ht⟩ := exists_ne_zero_eval_eq_self hg h2 hd
  refine ⟨t, ht0, ?_⟩
  simpa only [hg_def, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using ht

end IsSepClosed

namespace LinearMap

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
variable {p f : ℕ} [Fact p.Prime] [CharP k p]

section IsSepClosed

variable [IsSepClosed k]

/-- **A nonzero fixed vector, from one vector that is not killed.** Over a separably closed
field `k` of characteristic `p`, a `σ`-semilinear map `F` on a finite-dimensional space, for the
Frobenius `σ x = x ^ p ^ f` with `f ≠ 0`, has a nonzero fixed vector as soon as some vector is not
killed by any iterate of `F`. -/
theorem exists_ne_zero_isFixedPt_of_iterate_ne_zero_iterateFrobenius [FiniteDimensional k V]
    (hf : f ≠ 0) (F : V →ₛₗ[_root_.iterateFrobenius k p f] V) {v : V} (hv : ∀ n, F^[n] v ≠ 0) :
    ∃ x, x ≠ 0 ∧ IsFixedPt F x := by
  set q := p ^ f
  have hq : 1 < q := Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt
  have hσ (c : k) : _root_.iterateFrobenius k p f c = c ^ q := _root_.iterateFrobenius_def p f c
  obtain ⟨n, hli, hspan⟩ := exists_linearIndependent_iterate_mem_span (K := k) (v := v) F (hv 0)
  obtain ⟨a', ha'⟩ := (mem_span_range_iff_exists_fun k).1 hspan
  -- the coefficients of the relation `Fⁿ⁺¹ v = ∑ aᵢ Fⁱ v`, indexed by `ℕ`
  set a : ℕ → k := fun i ↦ if h : i < n + 1 then a' ⟨i, h⟩ else 0
  have hrel : F^[n + 1] v = ∑ i ∈ Finset.range (n + 1), a i • F^[i] v := by
    rw [← ha', ← Fin.sum_univ_eq_sum_range (fun i ↦ a i • F^[i] v)]
    simp [a, Fin.is_le]
  have ha : ∃ i ≤ n, a i ≠ 0 := by
    by_contra! h
    refine hv (n + 1) ?_
    rw [hrel]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), zero_smul]
  obtain ⟨t, ht0, ht⟩ := IsSepClosed.exists_ne_zero_sum_pow_eq_self hq
    (by simp [q, hf]) a n ha
  -- the coordinates of the fixed vector
  set d : ℕ → k := fun j ↦ ∑ i ∈ Finset.range (j + 1), a i ^ q ^ (j - i) * t ^ q ^ (j - i + 1)
    with hd_def
  have hd0 : d 0 = a 0 * t ^ q := by simp [d]
  have hdsucc (j : ℕ) : d (j + 1) = d j ^ q + a (j + 1) * t ^ q := by
    have hpow : d j ^ q =
        ∑ i ∈ Finset.range (j + 1), (a i ^ q ^ (j - i) * t ^ q ^ (j - i + 1)) ^ q :=
      sum_pow_char_pow p f _ _
    rw [hpow]
    simp only [hd_def]
    rw [Finset.sum_range_succ _ (j + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [show j + 1 - i = j - i + 1 by omega]
      ring
    · simp
  have hdn : d n = t := ht
  refine ⟨∑ j ∈ Finset.range (n + 1), d j • F^[j] v, fun hx ↦ ht0 ?_, ?_⟩
  · have := Fintype.linearIndependent_iff.1 hli (fun i ↦ d i)
      (by rwa [Fin.sum_univ_eq_sum_range (fun j ↦ d j • F^[j] v)]) (Fin.last n)
    rwa [Fin.val_last, hdn] at this
  · simp only [IsFixedPt, map_sum, map_smulₛₗ, hσ, ← iterate_succ_apply' F]
    rw [Finset.sum_range_succ, hdn, hrel, Finset.sum_range_succ', Finset.sum_range_succ' _ n,
      hd0]
    simp only [hdsucc, add_smul, mul_smul, smul_add, Finset.smul_sum, Finset.sum_add_distrib,
      iterate_zero, id_eq, smul_comm (t ^ q), Nat.succ_eq_add_one]
    abel

/-- **A nonzero fixed vector.** Over a separably closed field `k` of characteristic `p`, an
injective `σ`-semilinear map `F` on a nonzero finite-dimensional space, for the Frobenius
`σ x = x ^ p ^ f` with `f ≠ 0`, has a nonzero fixed vector. -/
theorem exists_ne_zero_isFixedPt_of_injective_iterateFrobenius [FiniteDimensional k V]
    [Nontrivial V] (hf : f ≠ 0) {F : V →ₛₗ[_root_.iterateFrobenius k p f] V} (hF : Injective F) :
    ∃ x, x ≠ 0 ∧ IsFixedPt F x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact exists_ne_zero_isFixedPt_of_iterate_ne_zero_iterateFrobenius hf F (v := v) fun n h =>
    hv (hF.iterate n (h.trans (iterate_map_zero F n).symm))

/-- **The fixed vectors span, over a separably closed field.** Let `k` be separably closed of
characteristic `p`, and let `F` be a `σ`-semilinear map on a finite-dimensional space, for the
Frobenius `σ x = x ^ p ^ f` with `f ≠ 0`. If the range of `F` spans the space, that is, if the
linearization of `F` is bijective, then the fixed vectors of `F` span the space.

It is not enough that `F` is injective: if `t : k` is not a `p`-th power, then
`(x, y) ↦ (x ^ p ^ f + t * y ^ p ^ f, 0)` is injective, and its fixed vectors lie on a line. -/
theorem span_fixedPoints_eq_top_of_span_range_eq_top_iterateFrobenius [FiniteDimensional k V]
    (hf : f ≠ 0) {F : V →ₛₗ[_root_.iterateFrobenius k p f] V} (hF : span k (Set.range F) = ⊤) :
    span k (fixedPoints F) = ⊤ := by
  set U := span k (fixedPoints F)
  have hq : 1 < p ^ f := Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt
  have hσ (c : k) : _root_.iterateFrobenius k p f c = c ^ p ^ f := _root_.iterateFrobenius_def p f c
  by_contra hU
  have : Nontrivial (V ⧸ U) := Submodule.Quotient.nontrivial_iff.2 hU
  have hrange : span k (Set.range (U.mapQ U F (span_fixedPoints_le_comap F))) = ⊤ := by
    rw [← U.mkQ_surjective.range_comp, ← LinearMap.coe_comp, mapQ_mkQ, LinearMap.coe_comp,
      Set.range_comp]
    exact span_image_eq_top_of_surjective hF U.mkQ_surjective
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_isFixedPt_of_injective_iterateFrobenius hf
    (injective_of_span_range_eq_topₛₗ (f := U.mapQ U F (span_fixedPoints_le_comap F)) hrange)
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective U y
  have hw : F w - w ∈ U := by
    rwa [IsFixedPt, mapQ_apply, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨n, c, g, hcg⟩ := mem_span_set'.1 hw
  choose s hs using fun i ↦ IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p (p ^ f) 1 (-1)
    (c i) (dvd_pow_self p hf) hq (by simp)
  -- correcting `w` by the Artin–Schreier solutions gives a fixed vector
  have hfix : IsFixedPt F (w + ∑ i, s i • (g i : V)) := by
    have hg (i : Fin n) : F (g i) = g i := (g i).property
    rw [IsFixedPt, map_add, map_sum]
    have hs' (i : Fin n) : s i ^ p ^ f = s i - c i := by linear_combination hs i
    have hFw : F w = w + ∑ i, c i • (g i : V) := by rw [hcg]; abel
    simp only [map_smulₛₗ, hσ, hg, hs', sub_smul, Finset.sum_sub_distrib, hFw]
    abel
  refine hy0 ((Submodule.Quotient.mk_eq_zero U).2 ?_)
  have hsum : ∑ i, s i • (g i : V) ∈ U :=
    sum_mem fun i _ ↦ smul_mem _ _ (subset_span (g i).property)
  simpa using sub_mem (subset_span hfix) hsum

/-- **Lang's lemma over a separably closed field.** Let `k` be separably closed of characteristic
`p`. A finite-dimensional space with a `σ`-semilinear map `F` whose range spans the space, for the
Frobenius `σ x = x ^ p ^ f` with `f ≠ 0`, has a basis of `F`-fixed vectors. -/
theorem exists_basis_isFixedPt_of_span_range_eq_top_iterateFrobenius [FiniteDimensional k V]
    (hf : f ≠ 0) {F : V →ₛₗ[_root_.iterateFrobenius k p f] V} (hF : span k (Set.range F) = ⊤) :
    ∃ b : Basis (Fin (finrank k V)) k V, ∀ i, IsFixedPt F (b i) :=
  (finBasis k V).exists_forall_mem_of_span_eq_top
    (span_fixedPoints_eq_top_of_span_range_eq_top_iterateFrobenius hf hF)

/-- **The fixed vectors span the finite-dimensional stable subspaces, over a separably closed
field.** Let `k` be separably closed of characteristic `p`, and let `F` be a `σ`-semilinear map on a
space of any dimension, for the Frobenius `σ x = x ^ p ^ f` with `f ≠ 0`. If `F` preserves linear
independence, that is, if the linearization of `F` is injective, then every finite-dimensional
`F`-stable subspace lies in the span of the fixed vectors of `F`. -/
theorem le_span_fixedPoints_of_linearIndependent_iterateFrobenius (hf : f ≠ 0)
    {F : V →ₛₗ[_root_.iterateFrobenius k p f] V}
    (hF : ∀ ⦃n : ℕ⦄ (v : Fin n → V), LinearIndependent k v → LinearIndependent k (F ∘ v))
    {W : Submodule k V} [FiniteDimensional k W] (hWF : W ≤ W.comap F) :
    W ≤ span k (fixedPoints F) := by
  let F' : W →ₛₗ[_root_.iterateFrobenius k p f] W := F.restrict hWF
  have hF'_apply (x : W) : (F' x : V) = F x := coe_restrict_apply hWF x
  -- `F` maps a basis of `W` to a basis of `W`.
  let b := finBasis k W
  have hb : W.subtype ∘ F' ∘ b = F ∘ W.subtype ∘ b := funext fun i ↦ hF'_apply (b i)
  have hli : LinearIndependent k (F' ∘ b) := by
    refine .of_comp W.subtype ?_
    rw [hb]
    exact hF _ (b.linearIndependent.map' _ W.ker_subtype)
  have hF' : span k (Set.range F') = ⊤ := top_le_iff.1 <|
    (hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge.trans
      (span_mono (Set.range_comp_subset_range _ _))
  have h := span_fixedPoints_eq_top_of_span_range_eq_top_iterateFrobenius hf hF'
  rw [← map_subtype_top W, ← h, map_span]
  refine span_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_fixedPoints, IsFixedPt, subtype_apply, ← hF'_apply, hx.eq]

/-- **The fixed vectors of a locally finite map span, over a separably closed field.** Let `k` be
separably closed of characteristic `p`. On a space of any dimension, the fixed vectors of a locally
finite `σ`-semilinear map that preserves linear independence, for the Frobenius `σ x = x ^ p ^ f`
with `f ≠ 0`, span the space. -/
theorem IsLocallyFinite.span_fixedPoints_eq_top_of_linearIndependent_iterateFrobenius
    {F : V →ₛₗ[_root_.iterateFrobenius k p f] V} (hloc : F.IsLocallyFinite) (hf : f ≠ 0)
    (hF : ∀ ⦃n : ℕ⦄ (v : Fin n → V), LinearIndependent k v → LinearIndependent k (F ∘ v)) :
    span k (fixedPoints F) = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨W, hW, hWF, hv⟩ := isLocallyFinite_iff.1 hloc v
  have : FiniteDimensional k W := Module.Finite.iff_fg.2 hW
  exact le_span_fixedPoints_of_linearIndependent_iterateFrobenius hf hF hWF hv

/-- The version of `le_span_fixedPoints_of_linearIndependent_iterateFrobenius` for the Frobenius of
a finite field `K` with `q` elements: if `F` is an endomorphism of a vector space over a separably
closed extension `Ω` of `K` that is semilinear over `c ↦ c ^ q` and preserves linear independence,
then every finite-dimensional `F`-stable subspace lies in the span of the fixed vectors of `F`. -/
theorem le_span_fixedPoints_of_linearIndependent {K Ω V : Type*} [Field K] [Field Ω]
    [IsSepClosed Ω] [Algebra K Ω] [AddCommGroup V] [Module Ω V] {σ : Ω →+* Ω}
    (hσ : ∀ c, σ c = c ^ Nat.card K) {F : V →ₛₗ[σ] V}
    (hF : ∀ ⦃n : ℕ⦄ (v : Fin n → V), LinearIndependent Ω v → LinearIndependent Ω (F ∘ v))
    {W : Submodule Ω V} [FiniteDimensional Ω W] (hWF : W ≤ W.comap F) :
    W ≤ span Ω (fixedPoints F) := by
  -- if `K` were infinite, then `σ 0 = 0 ^ 0 = 1`
  have : Finite K := Nat.finite_of_card_ne_zero fun h ↦ by simpa [h] using hσ 0
  obtain ⟨p, _⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨f, hf0, hf⟩ : ∃ f : ℕ, f ≠ 0 ∧ Nat.card K = p ^ f := by
    have := Fintype.ofFinite K
    obtain ⟨n, _, hn⟩ := FiniteField.card K p
    exact ⟨n, n.ne_zero, by rw [Nat.card_eq_fintype_card, hn]⟩
  obtain rfl : σ = _root_.iterateFrobenius Ω p f := RingHom.ext fun c ↦ by
    rw [hσ, hf, _root_.iterateFrobenius_def]
  exact le_span_fixedPoints_of_linearIndependent_iterateFrobenius hf0 hF hWF

/-- **Descent of the fixed vectors, over a separably closed field.** Let `K` be a finite field with
`q` elements, `Ω` a separably closed extension, and `F` a locally finite endomorphism of an
`Ω`-vector space `V` that is semilinear over `c ↦ c ^ q` and preserves linear independence. If `W`
is the `K`-subspace of the vectors fixed by `F`, then `V` is the base change `Ω ⊗[K] W`. -/
theorem IsLocallyFinite.isBaseChange_fixedPoints_of_linearIndependent {K Ω V : Type*} [Field K]
    [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [AddCommGroup V] [Module K V] [Module Ω V]
    [IsScalarTower K Ω V] {σ : Ω →+* Ω} (hσ : ∀ c, σ c = c ^ Nat.card K) {F : V →ₛₗ[σ] V}
    (hF : F.IsLocallyFinite)
    (hFli : ∀ ⦃n : ℕ⦄ (v : Fin n → V), LinearIndependent Ω v → LinearIndependent Ω (F ∘ v))
    {W : Submodule K V} (hW : ∀ v, v ∈ W ↔ IsFixedPt F v) :
    IsBaseChange Ω W.subtype := by
  -- if `K` were infinite, then `σ 0 = 0 ^ 0 = 1`
  have : Finite K := Nat.finite_of_card_ne_zero fun h ↦ by simpa [h] using hσ 0
  let b := Basis.ofVectorSpace K W
  have hli : LinearIndependent Ω fun i ↦ (b i : V) := by
    refine LinearIndependent.extend_scalars_of_semilinear_eq (F := K) (fun x hx ↦ ?_) F .id
      injective_id (fun i ↦ (hW _).1 (b i).property)
      b.linearIndependent_coe_basis
    obtain ⟨a, ha⟩ := (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := K)
      x).1 ((hσ x).symm.trans hx)
    exact ⟨a, (Algebra.algebraMap_eq_smul_one a).symm.trans ha⟩
  have htop : ⊤ ≤ span Ω (Set.range fun i ↦ (b i : V)) := by
    intro v _
    obtain ⟨U, hU, hUF, hv⟩ := isLocallyFinite_iff.1 hF v
    have : FiniteDimensional Ω U := Module.Finite.iff_fg.2 hU
    refine span_le.2 (fun w hw ↦ ?_) (le_span_fixedPoints_of_linearIndependent hσ hFli hUF hv)
    exact span_le_restrictScalars K Ω _ (b.span_range_coe.ge ((hW w).2 hw))
  have h := (Basis.mk hli htop).isBaseChange_span (A := K)
  rwa [Basis.coe_mk, b.span_range_coe] at h

end IsSepClosed

variable [IsAlgClosed k]

/-- **The fixed vectors span.** Over an algebraically closed field `k` of characteristic `p`, the
fixed vectors of an injective `σ`-semilinear map on a finite-dimensional space, for the Frobenius
`σ x = x ^ p ^ f` with `f ≠ 0`, span the space. -/
theorem span_fixedPoints_eq_top_of_injective_iterateFrobenius [FiniteDimensional k V]
    (hf : f ≠ 0) {F : V →ₛₗ[_root_.iterateFrobenius k p f] V} (hF : Injective F) :
    span k (fixedPoints F) = ⊤ := by
  have : RingHomSurjective (_root_.iterateFrobenius k p f) :=
    ⟨(bijective_iterateFrobenius k p f).surjective⟩
  exact span_fixedPoints_eq_top_of_span_range_eq_top_iterateFrobenius hf
    (by rw [(surjective_of_injectiveₛₗ hF).range_eq, span_univ])

/-- **The fixed vectors span the finite-dimensional stable subspaces.** Let `F` be an injective
`σ`-semilinear map on a space of any dimension over an algebraically closed field `k` of
characteristic `p`, for the Frobenius `σ x = x ^ p ^ f` with `f ≠ 0`. Then every finite-dimensional
`F`-stable subspace lies in the span of the fixed vectors of `F`. -/
theorem le_span_fixedPoints_of_injective_iterateFrobenius (hf : f ≠ 0)
    {F : V →ₛₗ[_root_.iterateFrobenius k p f] V} (hF : Injective F) {W : Submodule k V}
    [FiniteDimensional k W] (hWF : W ≤ W.comap F) : W ≤ span k (fixedPoints F) :=
  le_span_fixedPoints_of_linearIndependent_iterateFrobenius hf
    (fun _ _ ↦ linearIndependent_comp_of_injective_of_forall_eq_pow
      (_root_.iterateFrobenius_def p f) hF) hWF

/-- **The fixed vectors of a locally finite map span.** The conclusion of
`span_fixedPoints_eq_top_of_injective_iterateFrobenius` holds on a space of any dimension if the
injective semilinear map is locally finite. Local finiteness cannot be dropped: a semilinear shift
`e i ↦ e (i + 1)` on the space with basis `e 0, e 1, …` is injective and fixes only `0`. -/
theorem IsLocallyFinite.span_fixedPoints_eq_top_of_injective_iterateFrobenius
    {F : V →ₛₗ[_root_.iterateFrobenius k p f] V} (hloc : F.IsLocallyFinite) (hf : f ≠ 0)
    (hF : Injective F) :
    span k (fixedPoints F) = ⊤ :=
  hloc.span_fixedPoints_eq_top_of_linearIndependent_iterateFrobenius hf fun _ _ ↦
    linearIndependent_comp_of_injective_of_forall_eq_pow (_root_.iterateFrobenius_def p f) hF

/-- **Lang's lemma.** Over an algebraically closed field `k` of characteristic `p`, a
finite-dimensional space with an injective `σ`-semilinear map `F`, for the Frobenius
`σ x = x ^ p ^ f` with `f ≠ 0`, has a basis of `F`-fixed vectors. -/
theorem exists_basis_isFixedPt_of_injective_iterateFrobenius [FiniteDimensional k V]
    (hf : f ≠ 0) {F : V →ₛₗ[_root_.iterateFrobenius k p f] V} (hF : Injective F) :
    ∃ b : Basis (Fin (finrank k V)) k V, ∀ i, IsFixedPt F (b i) :=
  (finBasis k V).exists_forall_mem_of_span_eq_top
    (span_fixedPoints_eq_top_of_injective_iterateFrobenius hf hF)

/-- The version of `le_span_fixedPoints_of_injective_iterateFrobenius` for the Frobenius of a finite
field `K` with `q` elements: if `F` is an injective endomorphism of a vector space over an
algebraically closed extension `Ω` of `K` that is semilinear over `c ↦ c ^ q`, then every
finite-dimensional `F`-stable subspace lies in the span of the fixed vectors of `F`. -/
theorem le_span_fixedPoints_of_injective {K Ω V : Type*} [Field K] [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [AddCommGroup V] [Module Ω V] {σ : Ω →+* Ω} (hσ : ∀ c, σ c = c ^ Nat.card K)
    {F : V →ₛₗ[σ] V} (hF : Injective F) {W : Submodule Ω V} [FiniteDimensional Ω W]
    (hWF : W ≤ W.comap F) : W ≤ span Ω (fixedPoints F) :=
  le_span_fixedPoints_of_linearIndependent hσ
    (fun _ _ ↦ linearIndependent_comp_of_injective_of_forall_eq_pow hσ hF) hWF

/-- **Descent of the fixed vectors.** Let `K` be a finite field with `q` elements, `Ω` an
algebraically closed extension, and `F` an injective, locally finite endomorphism of an `Ω`-vector
space `V` that is semilinear over `c ↦ c ^ q`. If `W` is the `K`-subspace of the vectors fixed by
`F`, then `V` is the base change `Ω ⊗[K] W`. -/
theorem IsLocallyFinite.isBaseChange_fixedPoints {K Ω V : Type*} [Field K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [AddCommGroup V] [Module K V] [Module Ω V] [IsScalarTower K Ω V]
    {σ : Ω →+* Ω} (hσ : ∀ c, σ c = c ^ Nat.card K) {F : V →ₛₗ[σ] V} (hF : F.IsLocallyFinite)
    (hinj : Injective F) {W : Submodule K V} (hW : ∀ v, v ∈ W ↔ IsFixedPt F v) :
    IsBaseChange Ω W.subtype :=
  hF.isBaseChange_fixedPoints_of_linearIndependent hσ
    (fun _ _ ↦ linearIndependent_comp_of_injective_of_forall_eq_pow hσ hinj) hW

end LinearMap

namespace Matrix

variable {k n : Type*} [Field k] [Fintype n] [DecidableEq n] {p f : ℕ} [Fact p.Prime] [CharP k p]
  [IsSepClosed k]

/-- **Lang's theorem for `GLₙ`.** Over a separably closed field `k` of characteristic `p`,
for the Frobenius `σ x = x ^ p ^ f` with `f ≠ 0` acting entrywise, every invertible matrix `A`
is `B σ(B)⁻¹` for an invertible matrix `B`: `A σ(B) = B`. -/
theorem exists_isUnit_mul_map_iterateFrobenius_eq (hf : f ≠ 0) {A : Matrix n n k}
    (hA : IsUnit A) : ∃ B : Matrix n n k, IsUnit B ∧ A * B.map (iterateFrobenius k p f) = B := by
  set σ := iterateFrobenius k p f
  have hF : span k (Set.range (A.mulVecSemilinear σ)) = ⊤ :=
    TauCeti.span_eq_top_iff_exists_gl_forall_col_mem.2
      ⟨hA.unit, fun j ↦ ⟨Pi.single j 1, by rw [mulVecSemilinear_single_one, hA.unit_spec]⟩⟩
  obtain ⟨B, hB⟩ := TauCeti.span_eq_top_iff_exists_gl_forall_col_mem.1
    (LinearMap.span_fixedPoints_eq_top_of_span_range_eq_top_iterateFrobenius hf hF)
  refine ⟨B, B.isUnit, Matrix.ext_col fun j ↦ ?_⟩
  rw [col_mul_eq_mulVec_col, col_map, ← mulVecSemilinear_apply]
  exact (hB j).eq

end Matrix
