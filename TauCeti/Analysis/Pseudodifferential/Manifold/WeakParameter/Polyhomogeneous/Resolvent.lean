/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Polyhomogeneous.Basic
import TauCeti.Algebra.Ring.Basic
import TauCeti.Analysis.Complex.Cone
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.WeakParameter
import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.WeakParameter.Sobolev
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Polyhomogeneous.Resolvent

/-!
# The weakly homogeneous expansion of the exact resolvent

Let `P` be an operator on the complex-valued smooth functions on a compact manifold `M` whose
principal symbol of order `d` is positive, and let `Q(r)` be a left inverse of `1 - r P` for `r` in
an open set `R` of reciprocal spectral parameters `r = 1 / λ`, contained in a sector
`re r ≤ c |r|`, `c < 1`. Then `-r Q(r)` is the resolvent `(P - λ)⁻¹`. If `(Q(r))` is a weakly
parametric pseudodifferential operator of frequency order `0`, its symbols in all charts have weakly
homogeneous expansions of degree `0`
(`TauCeti.mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`), and if
`(r Q(r))` has frequency order `-d`, its symbols have weakly homogeneous expansions of degree `-d`
(`TauCeti.smul_mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`).
For two-sided inverses and `d > 0`, both hypotheses follow from uniform bounds between two Sobolev
spaces if `R` contains from each of its points a segment of a fixed length
(`TauCeti.mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`,
`TauCeti.smul_mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`).

## Implementation notes

The parametrices of `1 - r P` truncated to `N` terms leave remainders of finite negative order.
Here all the terms are summed asymptotically, in the charts of a finite atlas, to a weakly
polyhomogeneous family `G` whose remainder `E(r) = (1 - r P) G(r) - 1` has every frequency order
(`TauCeti.exists_mem_weaklyPolyhomogeneousPseudodifferentialOperators_sub_smul_comp_sub_id_mem`).
Comparison with the truncations shows that `E(r)` is smoothing uniformly in `r`, and
`TauCeti.mem_weakParameterPseudodifferentialOperators_of_forall_exists_norm_chartReading_le` extends
this to its parameter derivatives. That step needs a segment of a fixed length in the parameter set
from each of its points, so `G` is constructed on an open sector containing `R` and restricted to
`R`. Then `Q(r) - G(r) = -Q(r) E(r)` has every frequency order too, and `Q` inherits the expansions
of `G`.

## Main results

* `TauCeti.exists_mem_weaklyPolyhomogeneousPseudodifferentialOperators_sub_smul_comp_sub_id_mem`:
  a weakly polyhomogeneous right parametrix of `1 - r P` modulo frequency order `-∞`.
* `TauCeti.mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`: the
  inverse of `1 - r P` is weakly polyhomogeneous of degree `0`.
* `TauCeti.smul_mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`:
  multiplied by `r`, it is weakly polyhomogeneous of degree `-d`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §§1–2.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Distributions SchwartzMap Topology ComplexOrder

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {R : Opens ℂ} {d : ℝ}

section Patched

variable {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- Let `G - G'` be the patched quantization of symbols `C` of order `-K`, and `r (G - G')` that of
symbols `C'` of order `-d - K`. If the remainder of the parametrix `G'` of `1 - r P` gains `K`
orders on the Sobolev scale, uniformly in `r`, so does that of `G`. -/
private theorem exists_norm_chartReading_sub_smul_sub_le_of_eq_add
    {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {K s : ℝ}
    {G G' : R → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (C : ι → WeakParameterSymbol n R ℂ ℂ d (0 + -K))
    (C' : ι → WeakParameterSymbol n R ℂ ℂ d (0 + (-d - K)))
    (hG : ∀ r : R, G r = G' r + patchedSymbolQuantization he φ θ fun i ↦ (C i).toSymbol r.property)
    (hC : ∀ r : R, (r : ℂ) • patchedSymbolQuantization he φ θ (fun i ↦ (C i).toSymbol r.property) =
      patchedSymbolQuantization he φ θ fun i ↦ (C' i).toSymbol r.property)
    (h : ∃ D, ∀ (r : R) u, ‖chartReading he φ (s + K) (G' r u - (r : ℂ) • P (G' r u) - u)‖ ≤
      D * ‖chartReading he φ s u‖) :
    ∃ D, ∀ (r : R) u, ‖chartReading he φ (s + K) (G r u - (r : ℂ) • P (G r u) - u)‖ ≤
      D * ‖chartReading he φ s u‖ := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D₁, hD₁⟩ :=
    exists_norm_chartReading_patchedSymbolQuantization_toSymbol_le he hφ he φ θ C s
  obtain ⟨D₂, hD₂⟩ :=
    exists_norm_chartReading_patchedSymbolQuantization_toSymbol_le he hφ he φ θ C' s
  obtain ⟨D₃, hD₃⟩ := exists_norm_chartReading_apply_le (hc' := he) (φ := φ) (t := s + K)
    (s := s - (0 + (-d - K))) hP hφ (by linarith)
  refine ⟨D + D₁ + |D₃| * D₂, fun r u ↦ ?_⟩
  set T := patchedSymbolQuantization he φ θ fun i ↦ (C i).toSymbol r.property
  have hT : ‖chartReading he φ (s + K) (T u)‖ ≤ D₁ * ‖chartReading he φ s u‖ :=
    (norm_chartReading_le_of_le he φ (by linarith) _).trans (hD₁ r (fun _ ↦ r.property) u)
  have hPT : ‖chartReading he φ (s + K) (P ((r : ℂ) • T u))‖ ≤
      |D₃| * (D₂ * ‖chartReading he φ s u‖) := by
    refine (hD₃ _).trans (mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _))
    rw [← LinearMap.smul_apply, hC r]
    exact hD₂ r (fun _ ↦ r.property) u
  have hsum : G r u - (r : ℂ) • P (G r u) - u =
      (G' r u - (r : ℂ) • P (G' r u) - u) + T u - P ((r : ℂ) • T u) := by
    rw [hG r, LinearMap.add_apply, map_add, smul_add, map_smul]
    abel
  rw [hsum, map_sub, map_add, add_mul, add_mul, mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hD r u) hT)) hPT)

end Patched

section Resolvent

variable [CompactSpace M] {P : Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {c : ℝ} (hc : c < 1) (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖)
  (hpos : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
    0 < classicalPrincipalSymbol d P x ξ)

include hc hR hpos in
/-- Weakly polyhomogeneous right parametrices of `1 - r P` whose remainders gain any number of
orders on the Sobolev scale, uniformly in `r`. -/
private theorem exists_parametrix {ι : Type*} [Fintype ι]
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) :
    ∃ G ∈ weaklyPolyhomogeneousPseudodifferentialOperators (n := n) (M := M) R d 0 0,
      (fun r : R ↦ (r : ℂ) • G r) ∈
        weaklyPolyhomogeneousPseudodifferentialOperators R d (-d) (-d) ∧
      ∀ K : ℕ, K ≠ 0 → ∀ s : ℝ, ∃ D, ∀ (r : R) u,
        ‖chartReading he φ (s + K) (G r u - (r : ℂ) • P (G r u) - u)‖ ≤
          D * ‖chartReading he φ s u‖ := by
  have hP := (isClassicalElliptic_of_pos hpos).mem_of_compactSpace
  obtain ⟨ψ, ψ₁, θ, hφψ, hψψ₁, hψ₁θ⟩ := TestFunction.exists_nested_cutoffs (n := ⊤) φ
  obtain ⟨p, hp, a, hph, hah, -, hE⟩ :=
    exists_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le_of_pos hP hpos he hφ
      hφψ hψψ₁ hψ₁θ hc hR
  -- The full parametrices `bᵢ` in the charts, and `bᵢ' = r bᵢ`.
  choose b b' hb hb' hbb' hexp using fun i ↦
    WeakParameterSymbol.exists_isPolyhomogeneous_sub_expansionRightNormalizedResolventParametrix_eq
      (hp i) (hph i) (hah i)
  have hψc (i : ι) : ContDiff ℝ ∞ fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ :=
    (ψ₁ i).contDiff.smul contDiff_const
  set Ψ := fun i ↦ (WeakParameterSymbol.ofSymbol (Symbol.ofSpatial _ (hψc i)) :
    WeakParameterSymbol n R ℂ ℂ d 0)
  have hΨ (i : ι) : (Ψ i).IsPolyhomogeneous 0 := by
    simpa only [ClassicalSymbol.toSymbol_ofSpatial] using
      WeakParameterSymbol.isPolyhomogeneous_ofSymbol (ClassicalSymbol.ofSpatial _ (hψc i))
  have hsmul {m m' : ℝ} {A : ι → WeakParameterSymbol n R ℂ ℂ d m}
      {A' : ι → WeakParameterSymbol n R ℂ ℂ d m'}
      (hA : ∀ i q r, (A' i).coefficient q r = r • (A i).coefficient q r) (r : R) :
      (r : ℂ) • patchedSymbolQuantization he φ θ
          (fun i ↦ ((Ψ i).comp (A i)).toSymbol r.property) =
        patchedSymbolQuantization he φ θ fun i ↦ ((Ψ i).comp (A' i)).toSymbol r.property := by
    rw [← patchedSymbolQuantization_smul]
    exact patchedSymbolQuantization_congr he φ θ fun i ↦ funext fun q ↦ by simp [hA]
  refine ⟨fun r ↦ patchedSymbolQuantization he φ θ fun i ↦ ((Ψ i).comp (b i)).toSymbol r.property,
    ?_, ?_, fun K hK s ↦ ?_⟩
  · simpa using patchedSymbolQuantization_mem_weaklyPolyhomogeneousPseudodifferentialOperators he φ
      θ (fun _ ↦ le_rfl) fun i ↦ (hΨ i).comp (hb i)
  · simp only [hsmul hbb']
    simpa using patchedSymbolQuantization_mem_weaklyPolyhomogeneousPseudodifferentialOperators he φ
      θ (fun _ ↦ le_rfl) fun i ↦ (hΨ i).comp (hb' i)
  · choose C C' hC hC' using fun i ↦ hexp i K
    refine exists_norm_chartReading_sub_smul_sub_le_of_eq_add hP hφ θ
      (fun i ↦ (Ψ i).comp (C i)) (fun i ↦ (Ψ i).comp (C' i)) (fun r ↦ ?_) (hsmul hC')
      ((hE K hK s).imp fun D hD r u ↦ hD r r.property u)
    have h0 : 0 + -(K : ℝ) ≤ 0 + 0 := by simp
    have hCr : patchedSymbolQuantization he φ θ (fun i ↦ ((Ψ i).comp (C i)).toSymbol r.property) =
        patchedSymbolQuantization he φ θ fun i ↦
          (WeakParameterSymbol.inclusion h0 le_rfl ((Ψ i).comp (C i))).toSymbol r.property :=
      patchedSymbolQuantization_congr he φ θ fun i ↦ funext fun q ↦ by simp
    rw [hCr, patchedExpansionRightNormalizedResolventParametrix_def,
      ← patchedSymbolQuantization_add]
    refine patchedSymbolQuantization_congr he φ θ fun i ↦ funext fun q ↦ ?_
    simp [Ψ, ← hC i, Symbol.coefficient_add]

include hc hR hpos

/-- **Weakly polyhomogeneous parametrices of `1 - r P` modulo order `-∞`.** Let `P` have a positive
principal symbol of order `d` on a compact manifold `M` of positive dimension, and let `R` be an
open set of parameters which lies in a sector `re r ≤ c |r|`, `c < 1`. Then there is a weakly
polyhomogeneous pseudodifferential operator `(G(r))` of frequency order and degree `0`, with
`(r G(r))` weakly polyhomogeneous of frequency order and degree `-d`, such that
`(1 - r P) G(r) - 1` has every frequency order. -/
theorem
    exists_mem_weaklyPolyhomogeneousPseudodifferentialOperators_sub_smul_comp_sub_id_mem
    [NeZero n] :
    ∃ G ∈ weaklyPolyhomogeneousPseudodifferentialOperators (n := n) (M := M) R d 0 0,
      (fun r : R ↦ (r : ℂ) • G r) ∈
        weaklyPolyhomogeneousPseudodifferentialOperators R d (-d) (-d) ∧
      ∀ ν : ℝ, (fun r : R ↦ G r - (r : ℂ) • P ∘ₗ G r - LinearMap.id) ∈
        weakParameterPseudodifferentialOperators R d ν := by
  obtain ⟨N, x, φ, hφ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one
    (E := CoordinateSpace n) (M := M)
  replace hφ y := hφ y (mem_univ y)
  -- Construct `G` on an open sector `R' ⊇ R`, which contains a ray from each of its points.
  obtain ⟨c', hc', hRc'⟩ := exists_forall_re_lt_mul_norm
    (zero_notMem_of_isOpen_of_forall_re_le_mul_norm R.isOpen hc hR) hc hR
  let R' : Opens ℂ := ⟨{r | r.re < c' * ‖r‖},
    isOpen_lt Complex.continuous_re (continuous_const.mul continuous_norm)⟩
  -- Membership in `R'` is its defining inequality.
  have hmem (z : ℂ) : z ∈ R' ↔ z.re < c' * ‖z‖ := Iff.rfl
  have hRR' : R ≤ R' := fun r hr ↦ (hmem r).2 (hRc' r hr)
  have hray (r : ℂ) (hr : r ∈ R') : ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, r + t * v ∈ R' := by
    obtain ⟨v, hv, h⟩ := exists_forall_add_mul_mem_of_forall_mul_mem (S := R') (by simp [R'])
      (fun z hz t ht ↦ (hmem _).2 <| by
        rw [Complex.re_ofReal_mul, norm_mul, Complex.norm_of_nonneg ht.le, mul_left_comm]
        exact mul_lt_mul_of_pos_left ((hmem z).1 hz) ht) hr
    exact ⟨v, hv, fun t ht ↦ h t ht.1⟩
  obtain ⟨G, hG, hrG, hE⟩ :=
    exists_parametrix (R := R') hc' (fun r hr ↦ ((hmem r).1 hr).le) hpos _ hφ
  have hle (m μ : ℝ) :=
    weaklyPolyhomogeneousPseudodifferentialOperators_le_weakParameterPseudodifferentialOperators
      (n := n) (M := M) (R := R') (d := d) (m := m) (μ := μ)
  refine ⟨fun r ↦ G ⟨r, hRR' r.property⟩,
    restrict_mem_weaklyPolyhomogeneousPseudodifferentialOperators hRR' hG,
    restrict_mem_weaklyPolyhomogeneousPseudodifferentialOperators hRR' hrG, fun ν ↦
      restrict_mem_weakParameterPseudodifferentialOperators hRR' <|
        mem_weakParameterPseudodifferentialOperators_of_forall_exists_norm_chartReading_le one_pos
          hray hφ (sub_smul_comp_sub_id_mem_weakParameterPseudodifferentialOperators
            (const_mem_weakParameterPseudodifferentialOperators
              (isClassicalElliptic_of_pos hpos).mem_of_compactSpace)
            (hle _ _ hG) (hle _ _ hrG))
          (fun s ↦ ?_) ν⟩
  -- The remainder gains `K + 1 ≥ 2 s` orders.
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * s)
  obtain ⟨D, hD⟩ := hE (K + 1) K.succ_ne_zero (-s)
  refine ⟨D, fun r u ↦ (norm_chartReading_le_of_le _ φ ?_ _).trans (hD r u)⟩
  push_cast
  linarith

variable {Q : R → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  (hl : ∀ r : R, Q r * (1 - (r : ℂ) • P) = 1)

include hl

omit [CompactSpace M] hc hR hpos in
/-- If `Q(r)` is a left inverse of `1 - r P` and `(1 - r P) G(r) - 1` has every frequency order,
then `w(r) Q(r) - w(r) G(r) = -w(r) Q(r) ((1 - r P) G(r) - 1)` has every frequency order, for every
weight `w` with `(w(r) Q(r))` weakly parametric. -/
private theorem smul_sub_smul_mem_of_mul_one_sub_smul_eq_one [NeZero n] {m : ℝ} {w : R → ℂ}
    (hQ : (fun r ↦ w r • Q r) ∈ weakParameterPseudodifferentialOperators R d m)
    {G : R → Module.End ℂ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hE : ∀ ν : ℝ, (fun r : R ↦ G r - (r : ℂ) • P ∘ₗ G r - LinearMap.id) ∈
      weakParameterPseudodifferentialOperators R d ν) (ν : ℝ) :
    (fun r ↦ w r • Q r) - (fun r ↦ w r • G r) ∈ weakParameterPseudodifferentialOperators R d ν := by
  convert neg_mem (comp_mem_weakParameterPseudodifferentialOperators_of_forall_mem_right hQ hE ν)
    using 1
  refine funext fun r ↦ LinearMap.ext fun u ↦ ?_
  simpa [one_sub_mul, smul_sub] using
    congr(w r • $(sub_eq_neg_mul_mul_sub_one_of_mul_eq_one (hl r) (G r)) u)

/-- **The weakly homogeneous expansion of the exact resolvent.** Let `P` have a positive principal
symbol of order `d` on a compact manifold `M`, and let `Q(r)`, `r ∈ R`, be left inverses of
`1 - r P`, which form a weakly parametric pseudodifferential operator of frequency order `0`. Then
`(Q(r))` is weakly polyhomogeneous of degree `0`: its symbol in every chart has an expansion into
terms homogeneous of degrees `0, -1, -2, …` under `(ξ, r) ↦ (t ξ, t ^ (-d) r)` at large frequencies.

The set `R` is open and lies in the sector `re r ≤ c |r|`, `c < 1`. For two-sided inverses and
`d > 0`, if `R` also contains from each of its points a segment of a fixed length, a uniform bound
between two Sobolev spaces suffices for the hypothesis on `Q`, by
`TauCeti.mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`. -/
theorem mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_mul_one_sub_smul_eq_one
    (hQ : Q ∈ weakParameterPseudodifferentialOperators R d 0) :
    Q ∈ weaklyPolyhomogeneousPseudodifferentialOperators R d 0 0 := by
  obtain hn | hn := eq_or_ne n 0
  · exact mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_dim_eq_zero hn hQ
  have : NeZero n := ⟨hn⟩
  obtain ⟨G, hG, -, hE⟩ :=
    exists_mem_weaklyPolyhomogeneousPseudodifferentialOperators_sub_smul_comp_sub_id_mem hc
      hR hpos
  refine mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_forall_sub_mem hG fun ν ↦ ?_
  simpa using smul_sub_smul_mem_of_mul_one_sub_smul_eq_one hl (w := fun _ ↦ 1) (by simpa) hE ν

/-- **The weakly homogeneous expansion of the exact resolvent, with its decay in the parameter.**
Let `P` have a positive principal symbol of order `d` on a compact manifold `M`, and let `Q(r)`,
`r ∈ R`, be left inverses of `1 - r P`, such that `(r Q(r))` is a weakly parametric
pseudodifferential operator of frequency order `-d`. Then `(r Q(r))` is weakly polyhomogeneous of
degree `-d`: its symbol in every chart has an expansion into terms homogeneous of degrees
`-d, -d - 1, -d - 2, …` under `(ξ, r) ↦ (t ξ, t ^ (-d) r)` at large frequencies. At `r = 1 / λ`,
`-r Q(r)` is the resolvent `(P - λ)⁻¹`.

The set `R` is as in
`TauCeti.mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`. For
two-sided inverses and `d > 0`, if `R` also contains from each of its points a segment of a fixed
length, a uniform bound of `r Q(r)` between two Sobolev spaces suffices for the hypothesis on
`Q`, by
`TauCeti.smul_mem_weakParameterPseudodifferentialOperators_of_mul_one_sub_smul_eq_one`. -/
theorem smul_mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_mul_one_sub_smul_eq_one
    (hQ : (fun r : R ↦ (r : ℂ) • Q r) ∈ weakParameterPseudodifferentialOperators R d (-d)) :
    (fun r : R ↦ (r : ℂ) • Q r) ∈
      weaklyPolyhomogeneousPseudodifferentialOperators R d (-d) (-d) := by
  obtain hn | hn := eq_or_ne n 0
  · exact mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_dim_eq_zero hn hQ
  have : NeZero n := ⟨hn⟩
  obtain ⟨G, -, hrG, hE⟩ :=
    exists_mem_weaklyPolyhomogeneousPseudodifferentialOperators_sub_smul_comp_sub_id_mem hc
      hR hpos
  exact mem_weaklyPolyhomogeneousPseudodifferentialOperators_of_forall_sub_mem hrG
    (smul_sub_smul_mem_of_mul_one_sub_smul_eq_one hl hQ hE)

end Resolvent

end TauCeti
