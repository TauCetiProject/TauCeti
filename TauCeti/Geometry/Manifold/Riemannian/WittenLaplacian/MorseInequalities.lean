/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Count
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Hodge
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.SmallComplex
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing

/-!
# Witten's proof of the Morse inequalities

Let `f` be a smooth function with finitely many critical points on a compact oriented Riemannian
manifold `M` without boundary, modelled on `ℝⁿ`, and suppose that the metric is Euclidean near the
critical points, in Morse charts with disjoint images. Witten's analytic proof of the weak Morse
inequalities combines two facts about the Witten Laplacian `Δ_t` in degree `k`:

* for every `t`, the Witten-harmonic `k`-forms, the smooth forms with `Δ_t α = 0`, have dimension
  the `k`-th Betti number `b_k` (`TauCeti.finrank_wittenHarmonicForms`, the Hodge theorem for
  `Δ_t`);
* for large `t`, every space of smooth `k`-forms on which `∫_M ⟨Δ_t α, α⟩ vol ≤ t ∫_M |α|² vol`
  has dimension at most the number `c_k` of critical points of `f` of Morse index `k`
  (`TauCeti.eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian`).

On the Witten-harmonic forms the quadratic form of `Δ_t` vanishes, so `b_k ≤ c_k`
(`TauCeti.finrank_deRhamCohomology_le_ncard_criticalPoints`). Here `b_k` is the dimension of de
Rham cohomology. The weak Morse inequalities for singular homology, proved by attaching handles
along the sublevel sets of a Morse function, are `TauCeti.IsMorse.finrank_singularHomology_le`,
and `TauCeti.IsMorse.finrank_deRhamCohomology_le` deduces them for de Rham cohomology, without an
orientation or a metric.

The strong Morse inequalities come from Witten's small complex
(`TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.SmallComplex`): for large `t`, the
eigenforms of `Δ_t` with eigenvalue at most `1` form a subcomplex of the Witten complex of
dimension `c_k` in degree `k`
(`TauCeti.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq`), whose cohomology is
de Rham cohomology. So `c_k = b_k + q_k + q_{k-1}` with `q_k` the rank of `d_t` in degree `k`
(`TauCeti.finrank_pointSpectralSubspace_wittenLaplacian_succ_eq_add`), and the alternating sums
`c_N - c_{N-1} + ⋯ ± c₀` and `b_N - b_{N-1} + ⋯ ± b₀` differ by `q_N ≥ 0`
(`TauCeti.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le`). Their counterpart for singular
homology is `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_le`.

## The orientation and the metric

The theorems here are proved for oriented manifolds only. The conclusions do not mention the
orientation, but the analysis needs one: it defines the Hodge star, hence the codifferential, the
Witten codifferential `d_t^*` and the Witten Laplacian `Δ_t` (`TauCeti.SmoothForm.codifferential`,
`TauCeti.wittenLaplacian`), and the integral `∫_M ⟨α, β⟩ vol` of the `L²` pairing
(`TauCeti.integralTopForm`, `TauCeti.riemannianVolumeForm`). Reversing the orientation does not
change these operators (`TauCeti.wittenLaplacian_neg_orientation`), but one has to exist. The weak
Morse inequalities need no orientation: they hold on non-orientable closed manifolds such as
`ℝP²`. For a Morse function on a compact Hausdorff manifold without boundary, in `Type`, the weak
and strong inequalities for de Rham cohomology hold with no orientation and no metric, in every
degree: `TauCeti.IsMorse.finrank_deRhamCohomology_le` and
`TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le`, in
`TauCeti.Geometry.Manifold.Morse.DeRham`, deduced from the singular ones by the de Rham theorem.
Witten's analytic argument needs no orientation either, once the formal adjoint of `d` is
taken for the Riemannian density, as with a Hodge star twisted by the orientation line; that
version is not formalised here.

The metric is the given one, and the theorems ask it to be Euclidean near the critical points:
each critical point has a Morse chart whose Euclidean chart is a local Riemannian isometry, and
the images of these charts are pairwise disjoint. For a function with nondegenerate critical
points on a compact manifold, some smooth metric has such charts
(`IsCompact.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_euclideanChart`). De Rham
cohomology does not depend on the metric, so applying the weak inequalities to that metric bounds
`b_k`, for `k ≤ n`, for every Morse function on a compact oriented manifold of positive dimension
`n`.

## Main results

* `TauCeti.finrank_deRhamCohomology_le_ncard_criticalPoints`: Witten's weak Morse inequalities
  `b_k ≤ c_k` for de Rham cohomology, on compact oriented manifolds.
* `TauCeti.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le`: Witten's strong Morse
  inequalities for de Rham cohomology, on compact oriented manifolds.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692,
  Section 2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {k l : ℕ}

/-- **Witten's weak Morse inequalities**, on oriented manifolds. Let `f` be a smooth function with
finitely many critical points on a compact, oriented, Hausdorff Riemannian manifold `M` without
boundary, of positive dimension `n`, modelled on `ℝⁿ`. Suppose that the metric is Euclidean near
the critical points: each critical point `x` has a Morse chart `φₓ` (`TauCeti.MorseChart`) whose
Euclidean chart (`TauCeti.MorseBottChart.euclideanChart`) in the coordinates
`TauCeti.MorseBottChart.euclideanCoord` is a local Riemannian isometry, and the images of these
charts are pairwise disjoint. Then for `k + l = n` the `k`-th de Rham cohomology of `M` has
dimension at most the number of critical points of `f` of Morse index `k`
(`TauCeti.manifoldMorseIndex`).

The orientation `o` and the complementary degree `l` do not appear in the conclusion. The theorem
does not apply to non-orientable manifolds such as `ℝP²`, nor to degrees `k > n`, where the
inequalities also hold (`TauCeti.IsMorse.finrank_deRhamCohomology_le`, for `M` in `Type`). A metric
and charts as above exist for every function with nondegenerate critical points on a compact
manifold (`IsCompact.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_euclideanChart`). -/
theorem finrank_deRhamCohomology_le_ncard_criticalPoints [NeZero n]
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = finrank ℝ (CoordinateSpace n))
    (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (Set.range ((φ x).euclideanChart (φ x).euclideanCoord))
      (Set.range ((φ y).euclideanChart (φ y).euclideanCoord))) :
    finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k) ≤
      {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
        manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard := by
  have : NeZero (finrank ℝ (CoordinateSpace n)) := ⟨by simpa using NeZero.ne n⟩
  obtain ⟨t, ⟨-, hup⟩, ht⟩ :=
    ((eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian o f hkl hfin φ
      hφ hdisj one_pos).and (eventually_ge_atTop 0)).exists
  -- The quadratic form of `Δ_t` vanishes on the Witten-harmonic forms, of dimension `b_k`.
  rw [← finrank_wittenHarmonicForms o f t hkl]
  refine finrank_le_of_rank_le (hup _ fun α hα ↦ ?_)
  rw [(mem_wittenHarmonicForms o f t hkl α).1 hα, SmoothForm.integralTopForm_inner_zero_left]
  exact mul_nonneg ht
    (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.val)

omit [T2Space M] [CompactSpace M] in
/-- The Witten Laplacian in degree `k` does not depend on the proof that `k + l = m`, nor on how
`l` is written. -/
private theorem wittenLaplacian_congr {m l₁ l₂ : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ) (h₁ : k + l₁ = m) (h₂ : k + l₂ = m) :
    wittenLaplacian o f t h₁ = wittenLaplacian o f t h₂ := by
  obtain rfl : l₁ = l₂ := by omega
  rfl

/-- **The Euler data of the small complex.** If the small complex of `Δ_t`, its eigenforms with
eigenvalue at most `1`, has dimension `cᵢ` in every degree `i ≤ n`, then through every degree
`j ≤ n` the alternating sum of the `cᵢ` is that of the Betti numbers `bᵢ` plus the rank `q_j` of
`d_t` in degree `j`. -/
private theorem sum_range_neg_one_pow_mul_ncard_eq_add
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)
    (ht : ∀ i ∈ Finset.range (finrank ℝ (CoordinateSpace n) + 1),
      ∀ h : i + (finrank ℝ (CoordinateSpace n) - i) = finrank ℝ (CoordinateSpace n),
        finrank ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t h) (Set.Iic 1)) =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = i}.ncard)
    (j : ℕ) (hj : j ≤ finrank ℝ (CoordinateSpace n)) :
    ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) *
        {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
          manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = i}.ncard =
      ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) *
          finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M i) +
        finrank ℝ ((Module.End.pointSpectralSubspace (wittenLaplacian o f t
          (show j + (finrank ℝ (CoordinateSpace n) - j) = finrank ℝ (CoordinateSpace n) by
            omega)) (Set.Iic 1)).map (wittenExtDerivₗ f t j)) := by
  have h0 : (0 : ℝ) ∈ Set.Iic 1 := by simp
  induction j with
  | zero =>
    have := finiteDimensional_pointSpectralSubspace_wittenLaplacian o f t
      (show 0 + (finrank ℝ (CoordinateSpace n) - 0) = finrank ℝ (CoordinateSpace n) by omega)
      bddAbove_Iic (Ω := Set.Iic 1)
    rw [Finset.sum_range_one, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul, one_mul,
      ← ht 0 (by simp) (by omega),
      finrank_pointSpectralSubspace_wittenLaplacian_zero_eq_add o f t _ h0]
    -- The two sides differ only in the proofs of `0 + (n - 0) = n` indexing `Δ_t`.
    push_cast
    rfl
  | succ j ih =>
    have hkl : j + 1 + (finrank ℝ (CoordinateSpace n) - (j + 1)) =
        finrank ℝ (CoordinateSpace n) := by omega
    have hkl' : j + (finrank ℝ (CoordinateSpace n) - (j + 1) + 1) =
        finrank ℝ (CoordinateSpace n) := by omega
    have := finiteDimensional_pointSpectralSubspace_wittenLaplacian o f t hkl bddAbove_Iic
      (Ω := Set.Iic 1)
    have hrank := finrank_pointSpectralSubspace_wittenLaplacian_succ_eq_add o f t hkl hkl' h0
    rw [wittenLaplacian_congr o f t hkl'
      (show j + (finrank ℝ (CoordinateSpace n) - j) = finrank ℝ (CoordinateSpace n) by omega),
      ht (j + 1) (Finset.mem_range.2 (by omega)) hkl] at hrank
    rw [sum_range_succ_neg_one_pow_sub_mul, sum_range_succ_neg_one_pow_sub_mul, ih (by omega),
      hrank]
    push_cast
    ring

/-- **Witten's strong Morse inequalities.** Let `f` be a smooth function with finitely many
critical points on a compact, oriented, Hausdorff Riemannian manifold `M` of positive dimension
`n`, modelled on `ℝⁿ`, and suppose that the metric is Euclidean near the critical points, in Morse
charts with disjoint images. Write `bᵢ` for the dimension of the `i`-th de Rham cohomology of `M`
and `cᵢ` for the number of critical points of `f` of Morse index `i`. Then for every `N`,
`b_N - b_{N-1} + ⋯ ± b₀ ≤ c_N - c_{N-1} + ⋯ ± c₀`.

For large `t` the small complex of the Witten Laplacian, its eigenforms with eigenvalue at most
`1` with the differential `d_t`, has dimension `cᵢ` in degree `i`
(`TauCeti.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq`) and cohomology of
dimension `bᵢ` (`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_surjective`,
`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_eq_zero_iff`), so `cᵢ = bᵢ + qᵢ + qᵢ₋₁` with
`qᵢ` the rank of `d_t` in degree `i`, and the alternating sums differ by `q_N ≥ 0`. Above the
dimension `bᵢ = cᵢ = 0`, and `q_n = 0` since there are no forms of degree `n + 1`, so there the
two alternating sums agree. For `M` in `Type`, the inequalities without an orientation or a metric
are `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le`. -/
theorem sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le [NeZero n]
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (Set.range ((φ x).euclideanChart (φ x).euclideanCoord))
      (Set.range ((φ y).euclideanChart (φ y).euclideanCoord))) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - i) *
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M i) ≤
      ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - i) *
        {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
          manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = i}.ncard := by
  -- Choose `t` so large that the small complex has dimension `cᵢ` in every degree `i ≤ n`.
  have hev : ∀ i ∈ Finset.range (finrank ℝ (CoordinateSpace n) + 1), ∀ᶠ t in atTop,
      ∀ h : i + (finrank ℝ (CoordinateSpace n) - i) = finrank ℝ (CoordinateSpace n),
        finrank ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t h) (Set.Iic 1)) =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = i}.ncard := fun i hi ↦
    (eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq o f hfin φ hφ hdisj
      (show i + (finrank ℝ (CoordinateSpace n) - i) = finrank ℝ (CoordinateSpace n) by
        rw [Finset.mem_range] at hi; omega) one_pos).mono fun _ ht _ ↦ ht
  obtain ⟨t, ht⟩ := ((Filter.eventually_all_finset _).2 hev).exists
  have key := sum_range_neg_one_pow_mul_ncard_eq_add o f t ht
  rcases le_or_gt N (finrank ℝ (CoordinateSpace n)) with hN | hN
  · have := key N hN
    omega
  -- At the top degree `q_n = 0`, since there are no forms of degree `n + 1`.
  have hd : wittenExtDerivₗ f t (finrank ℝ (CoordinateSpace n)) = 0 :=
    LinearMap.ext fun _ ↦ SmoothForm.eq_zero_of_finrank_lt (Nat.lt_succ_self _) _
  have htop := key _ le_rfl
  rw [hd, Submodule.map_zero, finrank_bot, Nat.cast_zero, add_zero] at htop
  -- Above the dimension `bᵢ = cᵢ = 0`, so the two alternating sums agree.
  have hb (i : ℕ) (hi : finrank ℝ (CoordinateSpace n) < i) :
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M i) = 0 :=
    have := subsingleton_deRhamCohomology_of_finrank_lt (I := 𝓘(ℝ, CoordinateSpace n)) M hi
    finrank_zero_of_subsingleton
  have hc (i : ℕ) (hi : finrank ℝ (CoordinateSpace n) < i) :
      {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
        manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = i}.ncard = 0 := by
    rw [Set.ncard_eq_zero (hfin.subset (Set.sep_subset _ _))]
    exact Set.eq_empty_of_forall_notMem fun _ hx ↦
      (manifoldMorseIndex_le_finrank.trans_lt hi).ne hx.2
  refine le_of_eq (Nat.le_induction htop.symm (fun j hj ih ↦ ?_) N hN.le)
  rw [sum_range_succ_neg_one_pow_sub_mul, sum_range_succ_neg_one_pow_sub_mul, ih,
    hb (j + 1) (by omega), hc (j + 1) (by omega)]

end TauCeti
