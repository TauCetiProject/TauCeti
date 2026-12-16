/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities

/-!
# The Morse–Bott inequalities for a compact band with untwisted coefficients

Let `f` be a Morse–Bott function on a boundaryless manifold `M` that need not be compact, exhibited
by a family `i j : S j → M` of critical submanifolds (`TauCeti.IsMorseBottFamily`), let `K` be a
commutative noetherian ring with the rank-nullity property (`HasRankNullity`), such as a field or
`ℤ`, and let `a ≤ b` be regular values of `f` with compact band `f⁻¹[a, b]`. The twisted Betti
numbers of a piece are its ordinary Betti numbers over `K` when its negative normal bundle has a
Thom class with coefficients in `K`, and when that bundle is oriented
(`TauCeti.IsMorseBottFamily.twistedBettiNumber_eq_bettiNumber_of_isThomClass` and
`TauCeti.IsMorseBottFamily.twistedBettiNumber_eq_bettiNumber_of_orientation`). So the band
inequalities with twisted coefficients of `TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities`
give the band inequalities with untwisted counts `cₙ = ∑ b_{n - r j}(S j; K)`, over the pieces with
values in `(a, b]` and `r j ≤ n`, when the negative normal bundles have Thom classes over `K` (the
`_of_isThomClass` versions) and, over every such `K`, when they are oriented (the `_of_orientation`
versions).

## Main results

In the namespace `TauCeti.IsMorseBottFamily`:

* `finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass_of_isCriticalBand`,
  `finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass`,
  `sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass`,
  `sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass` and
  `exists_sum_range_monomial_finsum_eq_sublevelPair_add_mul_of_isThomClass`: on a manifold that
  need not be compact, the homology of a critical band and, for a compact band between regular
  values, the weak and strong Morse–Bott inequalities, Euler's equality and the polynomial identity
  with untwisted coefficients, when the negative normal bundles have Thom classes over `K`.
* the same with `_of_orientation` in place of `_of_isThomClass`: the same over every such `K`,
  such as `ℚ` or `ℤ`, when the negative normal bundles are oriented.
* `finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_even` and
  `finrank_singularHomology_sublevelPair_eq_zero_of_odd_of_orientation_of_even`: perfection of a
  compact band over every such `K`, and vanishing of its odd relative Betti numbers, when the
  negative normal bundles are oriented and the pieces have even index and vanishing odd Betti
  numbers.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. Bott, *Lectures on Morse theory, old and new*, Bulletin of the American Mathematical
  Society 7 (1982), 331–358, Section 1.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Limits Module Set Topology
open TauCeti.VectorBundleOrientationCover TauCeti.LocalCoefficientSystem
open Polynomial (monomial)
open scoped ContDiff Manifold Polynomial

universe u


/-! ### The inequalities for a compact band with untwisted coefficients -/

namespace TauCeti.IsMorseBottFamily

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {ι : Type*} {E' H' P : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, (J j).Boundaryless] [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)]
  [∀ j, FiniteDimensional ℝ (P j)] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i f) (K : Type u) [CommRing K]
  [IsNoetherianRing K] [HasRankNullity.{u} K] {r : ι → ℕ}
  {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
  (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, (J j).Boundaryless]
  [∀ j, IsManifold (J j) ∞ (S j)] [IsNoetherianRing K] [HasRankNullity.{u} K] in
/-- If every piece has even index `r j` and vanishing odd Betti numbers over `K`, the count
`cₖ = ∑ b_{k - r j}(S j; K)` of a band, over its pieces of index at most `k`, vanishes for odd
`k`. -/
private theorem finsum_bettiNumber_eq_zero_of_odd (heven : ∀ j, Even (r j))
    (hodd : ∀ j m, Odd m → bettiNumber K (S j) m = 0) {k : ℕ} (hk : Odd k) :
    ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k}, bettiNumber K (S j) (k - r j) = 0 :=
  finsum_mem_of_eqOn_zero fun j hj ↦ hodd j _ (Nat.Odd.sub_even hj.2 hk (heven j))

/-! #### Negative normal bundles with Thom classes -/

section ThomClass

variable (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (hK : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
    letI := (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ (g : ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
      (hV : HasLocalSubbundleFrames (P j) (Fin (r j))
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn g.toRiemannianMetric)),
      letI := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn g.toRiemannianMetric)
      letI := hV.fiberBundle
      ∃ u, IsThomClass (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (Fin (r j) → ℝ)
        (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          g.toRiemannianMetric s) u)

include hK

omit [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless] [IsNoetherianRing K]
  [HasRankNullity.{u} K] in
/-- When the negative normal bundles have Thom classes with coefficients in `K`, relative to the
fibre metrics given by `hK`, the twisted Betti numbers of the pieces are their Betti numbers. -/
private theorem exists_twistedBettiNumber_eq_bettiNumber :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ (g : ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
      (hV : ∀ j, HasLocalSubbundleFrames (P j) (Fin (r j))
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)),
      ∀ j k, h.twistedBettiNumber hn hdim g hV K j k = bettiNumber K (S j) k := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  choose g hV u hu using hK
  exact ⟨g, hV, fun j ↦ h.twistedBettiNumber_eq_bettiNumber_of_isThomClass hn hdim g hV K j
    ⟨u j, hu j⟩⟩

/-- **The homology of a critical band of a Morse–Bott function whose negative normal bundles have
Thom classes.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a
boundaryless manifold `M`, not necessarily compact, and let `K` be a commutative noetherian ring
with the rank-nullity property, such as a field or `ℤ`. Suppose that for each piece `S j` the
negative normal bundle, relative to some smooth fibre metric, has rank `r j` and a Thom class with
coefficients in `K`. Let `f⁻¹[s, t]` be a critical band of `f` (`TauCeti.IsCriticalBand`). Then
`rank Hₙ({f ≤ t}, {f ≤ s}; K) = ∑ b_{n - r j}(S j; K)`, the sum running over the finitely many
pieces with values in `(s, t]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass_of_isCriticalBand
    {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    finrank K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) := by
  obtain ⟨g, hV, hbetti⟩ := h.exists_twistedBettiNumber_eq_bettiNumber hn K hdim hK
  simpa only [hbetti] using
    h.finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand hn hdim
      g hV K hst n

include hcompact ha hb

/-- **The strong Morse–Bott inequalities for a compact band, with negative normal bundles having
Thom classes.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a
boundaryless manifold `M`, not necessarily compact, and let `K` be a commutative noetherian ring
with the rank-nullity property, such as a field or `ℤ`. Suppose that for each piece `S j` the
negative normal bundle, relative to some smooth fibre metric, has rank `r j` and a Thom class with
coefficients in `K`, as it does when it is oriented. Let `a ≤ b` be regular values of `f` with
compact band `f⁻¹[a, b]`. Write `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and
`cₖ = ∑ b_{k - r j}(S j; K)`, the sum running over the finitely many pieces with values in `(a, b]`
and `r j ≤ k`. Then `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) ≤
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j) : ℕ) : ℤ) := by
  obtain ⟨g, hV, hbetti⟩ := h.exists_twistedBettiNumber_eq_bettiNumber hn K hdim hK
  simpa only [hbetti] using
    h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb n

/-- **The weak Morse–Bott inequalities for a compact band, with negative normal bundles having Thom
classes.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass`,
`rank Hₙ({f ≤ b}, {f ≤ a}; K) ≤ ∑ b_{n - r j}(S j; K)`, the sum running over the pieces with values
in `(a, b]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass (n : ℕ) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) ≤
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) :=
  le_of_forall_sum_range_neg_one_pow_mul_le
    (h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass hn
      K hab hcompact ha hb hdim hK) n

/-- **Euler's equality for a compact band of a Morse–Bott function whose negative normal bundles
have Thom classes.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass`, for
every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ (-1)ᵏ bₖ = ∑ₖ₌₀ⁿ (-1)ᵏ cₖ`, where
`bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and `cₖ = ∑ b_{k - r j}(S j; K)` over the pieces with values in
`(a, b]` and `r j ≤ k`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass
    {n : ℕ} (hdimn : finrank ℝ E ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j) : ℕ) : ℤ) := by
  obtain ⟨g, hV, hbetti⟩ := h.exists_twistedBettiNumber_eq_bettiNumber hn K hdim hK
  simpa only [hbetti] using
    h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb hdimn

/-- **The Morse–Bott polynomial identity for a compact band, with negative normal bundles having
Thom classes.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass`, for
every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ cₖ tᵏ = ∑ₖ₌₀ⁿ bₖ tᵏ + (1 + t) Q(t)` for a
polynomial `Q` with natural number coefficients, where `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and
`cₖ = ∑ b_{k - r j}(S j; K)` over the pieces with values in `(a, b]` and `r j ≤ k`. -/
theorem exists_sum_range_monomial_finsum_eq_sublevelPair_add_mul_of_isThomClass {n : ℕ}
    (hdimn : finrank ℝ E ≤ n) :
    ∃ Q : ℕ[X], ∑ k ∈ Finset.range (n + 1),
        monomial k (∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j)) =
      ∑ k ∈ Finset.range (n + 1), monomial k
          (finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K)) +
        (1 + Polynomial.X) * Q := by
  obtain ⟨g, hV, hbetti⟩ := h.exists_twistedBettiNumber_eq_bettiNumber hn K hdim hK
  simpa only [hbetti] using
    h.exists_sum_range_monomial_finsum_twistedBettiNumber_eq_sublevelPair_add_mul hn hdim g hV K
      hab hcompact ha hb hdimn

end ThomClass

/-! #### Oriented negative normal bundles -/

section Orientation

variable (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
  (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
  (o : ∀ j, (h.isNondegenerateCriticalSubmanifold j).NegativeNormalBundleOrientation hn
    h.contMDiff (hdim j) (g j) (hr j))

include o

/-- **The homology of a critical band of a Morse–Bott function with oriented negative normal
bundles.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless
manifold `M`, not necessarily compact, the piece `S j` having index `r j`, let `g j` be smooth fibre
metrics on the normal bundles of the pieces, and suppose that the negative normal bundle of every
piece relative to `g j` is oriented. Let `K` be a commutative noetherian ring with the rank-nullity
property, such as `ℚ` or `ℤ`, and `f⁻¹[s, t]` a critical band of `f` (`TauCeti.IsCriticalBand`).
Then `rank Hₙ({f ≤ t}, {f ≤ s}; K) = ∑ b_{n - r j}(S j; K)`, the sum running over the finitely many
pieces with values in `(s, t]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_isCriticalBand
    {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    finrank K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) :=
  h.finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass_of_isCriticalBand hn K hdim
    (h.exists_isThomClass_of_orientation hn K hdim g hr o) hst n

include hcompact ha hb

/-- **The strong Morse–Bott inequalities for a compact band with oriented negative normal bundles.**
Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless manifold `M`,
not necessarily compact, the piece `S j` having index `r j`, let `g j` be smooth fibre metrics on
the normal bundles of the pieces, and suppose that the negative normal bundle of every piece
relative to `g j` is oriented. Let `K` be a commutative noetherian ring with the rank-nullity
property, such as `ℚ` or `ℤ`, and let `a ≤ b` be regular values of `f` with compact band
`f⁻¹[a, b]`. Write `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and `cₖ = ∑ b_{k - r j}(S j; K)`, the sum
running over the finitely many pieces with values in `(a, b]` and `r j ≤ k`. Then
`bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) ≤
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j) : ℕ) : ℤ) :=
  h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass hn K
    hab hcompact ha hb hdim (h.exists_isThomClass_of_orientation hn K hdim g hr o) n

/-- **The weak Morse–Bott inequalities for a compact band with oriented negative normal bundles.**
Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation`,
`rank Hₙ({f ≤ b}, {f ≤ a}; K) ≤ ∑ b_{n - r j}(S j; K)`, the sum running over the pieces with values
in `(a, b]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_le_finsum_of_orientation (n : ℕ) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) ≤
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) :=
  h.finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass hn K hab hcompact ha hb hdim
    (h.exists_isThomClass_of_orientation hn K hdim g hr o) n

/-- **Euler's equality for a compact band of a Morse–Bott function with oriented negative normal
bundles.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation`, for
every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ (-1)ᵏ bₖ = ∑ₖ₌₀ⁿ (-1)ᵏ cₖ`, where
`bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and `cₖ = ∑ b_{k - r j}(S j; K)` over the pieces with values in
`(a, b]` and `r j ≤ k`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_of_orientation
    {n : ℕ} (hdimn : finrank ℝ E ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j) : ℕ) : ℤ) :=
  h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass hn K
    hab hcompact ha hb hdim (h.exists_isThomClass_of_orientation hn K hdim g hr o) hdimn

/-- **The Morse–Bott polynomial identity for a compact band with oriented negative normal
bundles.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation`, for
every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ cₖ tᵏ = ∑ₖ₌₀ⁿ bₖ tᵏ + (1 + t) Q(t)` for a
polynomial `Q` with natural number coefficients, where `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and
`cₖ = ∑ b_{k - r j}(S j; K)` over the pieces with values in `(a, b]` and `r j ≤ k`. -/
theorem exists_sum_range_monomial_finsum_eq_sublevelPair_add_mul_of_orientation {n : ℕ}
    (hdimn : finrank ℝ E ≤ n) :
    ∃ Q : ℕ[X], ∑ k ∈ Finset.range (n + 1),
        monomial k (∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j)) =
      ∑ k ∈ Finset.range (n + 1), monomial k
          (finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K)) +
        (1 + Polynomial.X) * Q :=
  h.exists_sum_range_monomial_finsum_eq_sublevelPair_add_mul_of_isThomClass hn K hab hcompact ha hb
    hdim (h.exists_isThomClass_of_orientation hn K hdim g hr o) hdimn

section Even

variable (heven : ∀ j, Even (r j)) (hodd : ∀ j m, Odd m → bettiNumber K (S j) m = 0)

include heven hodd

/-- **A Morse–Bott function with oriented negative normal bundles and pieces of even index is
perfect on a compact band.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on
a boundaryless manifold `M`, not necessarily compact, the piece `S j` having even index `r j`, let
`g j` be smooth fibre metrics on the normal bundles of the pieces, and suppose that the negative
normal bundle of every piece relative to `g j` is oriented. Let `K` be a commutative noetherian ring
with the rank-nullity property, such as `ℚ` or `ℤ`, and let `a ≤ b` be regular values of `f` with
compact band `f⁻¹[a, b]`. If the odd Betti numbers of every piece over `K` vanish, then
`rank Hₙ({f ≤ b}, {f ≤ a}; K) = ∑ b_{n - r j}(S j; K)`, the sum running over the pieces with values
in `(a, b]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_even (n : ℕ) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) := by
  refine congrFun (eq_of_forall_sum_range_neg_one_pow_mul_le
    (h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation hn
      K hab hcompact ha hb hdim g hr o) fun k ↦ ?_) n
  rcases k.even_or_odd with hk | hk
  · exact .inr (finsum_bettiNumber_eq_zero_of_odd K heven hodd hk.add_one)
  · exact .inl (finsum_bettiNumber_eq_zero_of_odd K heven hodd hk)

/-- **Odd relative Betti numbers of a compact band vanish for oriented negative normal bundles and
pieces of even index.** Under the hypotheses of
`finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_even`,
`rank Hₙ({f ≤ b}, {f ≤ a}; K) = 0` for every odd `n`. -/
theorem finrank_singularHomology_sublevelPair_eq_zero_of_odd_of_orientation_of_even {n : ℕ}
    (hn' : Odd n) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) = 0 := by
  rw [h.finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_even hn K hab hcompact ha
    hb hdim g hr o heven hodd n, finsum_bettiNumber_eq_zero_of_odd K heven hodd hn']

end Even

end Orientation

end TauCeti.IsMorseBottFamily
