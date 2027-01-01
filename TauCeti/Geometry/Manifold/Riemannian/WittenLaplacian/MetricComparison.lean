/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Count
import TauCeti.Geometry.Manifold.Morse.IsometricChart
import TauCeti.Geometry.Manifold.Riemannian.L2Form.MetricComparison
import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.ExactRank
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.MinMax

/-!
# The low-lying eigenvalues of the Witten Laplacian for an arbitrary metric

Let `f` be a Morse function on a compact oriented manifold `M` without boundary, of positive
dimension and modelled on `ℝⁿ`, with an arbitrary smooth Riemannian metric, and let `Δ_t` be its
Witten Laplacian on `k`-forms. This file proves Witten's count: there is `c > 0` such that for every
`ε > 0` and all large `t` the operator `Δ_t` has, counted with multiplicity, exactly as many
eigenvalues in `[0, ε]` as `f` has critical points of Morse index `k`, and no eigenvalue in
`(ε, c t]`. For metrics that are Euclidean near the critical points this is
`TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`,
with `c = 1`. For a general metric the constant depends on the metric and on `f`, as it must: the
eigenvalues of the harmonic oscillators that approximate `Δ_t` at the critical points are
proportional to `t`, with factors given by the eigenvalues of the Hessian relative to the metric.

The count is transferred from one metric to another. The Witten differential `d_t` does not depend
on the metric, and the `L²` norms of two metrics `g` and `g'` on smooth forms are equivalent with
constants that depend neither on `f` nor on `t`
(`Bundle.ContMDiffRiemannianMetric.exists_norm_toL2Form_le_mul_norm_toL2Form`). By
`TauCeti.norm_sq_wittenExtDerivₗ_le_of_mem_map_pointSpectralSubspace` and
`TauCeti.finrank_le_finrank_map_wittenExtDerivₗ_pointSpectralSubspace`, the rank of `d_t` on the
eigenforms with eigenvalue at most `c` is the largest dimension of a space `V` of `d_t`-exact forms
such that `‖d_t α‖² ≤ c ‖α‖²` whenever `d_t α ∈ V`. So there is `K > 0`, depending only on the two
metrics, such that the rank for `g` at the level `c` is at most the rank for `g'` at the level
`K c`. The number of eigenvalues at most `c` in degree `k` is the `k`-th Betti number plus the ranks
of `d_t` in the degrees `k - 1` and `k`, so it obeys the same comparison
(`Bundle.ContMDiffRiemannianMetric.exists_finrank_pointSpectralSubspace_wittenLaplacian_Iic_le`).
This follows Dodziuk's treatment of the Hodge Laplacian; that `K` does not depend on `t` is what
makes it useful here. Comparing the given metric in both directions with one that is Euclidean near
the critical points gives the count.

## Main results

* `Bundle.ContMDiffRiemannianMetric.exists_finrank_pointSpectralSubspace_wittenLaplacian_Iic_le`:
  for two metrics `g` and `g'` there is `K > 0` such that, for all `f`, all `t` and all `c ≥ 0`, the
  Witten Laplacian of `g` has at most as many eigenvalues in `[0, c]` as that of `g'` has in
  `[0, K c]`.
* `L2Form.exists_eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`:
  Witten's count and the linear gap for an arbitrary metric, for the operator on `L²` forms.
* `exists_eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`: the same
  for the operator on smooth forms.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* J. Dodziuk, *Eigenvalues of the Laplacian on forms*, Proc. Amer. Math. Soc. **85** (1982),
  437–443 (the variational characterization of the eigenvalues on exact forms).
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M] {m k l : ℕ}

namespace TauCeti

/-- The span of the smooth eigenforms of the Witten Laplacian of the metric `g` with eigenvalue at
most `c`. -/
private abbrev lowSpace
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x))
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hkl : k + l = m)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t c : ℝ) :
    Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    ⟨g.toRiemannianMetric⟩
  Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic c)

/-- `lowSpace` is finite-dimensional. -/
private theorem finiteDimensional_lowSpace
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x))
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hkl : k + l = m)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t c : ℝ) :
    FiniteDimensional ℝ (lowSpace g o hkl f t c) :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    ⟨g.toRiemannianMetric⟩
  finiteDimensional_pointSpectralSubspace_wittenLaplacian o f t hkl bddAbove_Iic

/-- **Comparison of the ranks of `d_t`.** For two metrics `g` and `g'` there is `K > 0` such that
the rank of `d_t` on the eigenforms of `Δ_t` for `g` with eigenvalue at most `c` is at most its rank
on those for `g'` with eigenvalue at most `K c`. -/
private theorem exists_finrank_map_wittenExtDerivₗ_lowSpace_le
    (g g' : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x))
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hkl : k + l = m) :
    ∃ K > 0, ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ) {c : ℝ}, 0 ≤ c →
      ∀ c' ≥ K * c, finrank ℝ ((lowSpace g o hkl f t c).map (wittenExtDerivₗ f t k)) ≤
        finrank ℝ ((lowSpace g' o hkl f t c').map (wittenExtDerivₗ f t k)) := by
  rcases l with _ | l
  · refine ⟨1, one_pos, fun f t c _ c' _ ↦ ?_⟩
    -- In the top degree `d_t = 0`. The orientation gives the dimension at each point of `M`.
    have hd : wittenExtDerivₗ (I := 𝓘(ℝ, CoordinateSpace n)) f t k = 0 := by
      ext α x
      have hm : finrank ℝ (CoordinateSpace n) = m := (o.fact_finrank_tangentSpace x).out
      rw [wittenExtDerivₗ_eq_zero_of_finrank_le (by omega)]
    rw [hd, Submodule.map_zero, Submodule.map_zero]
  have hkl₁ : k + 1 + l = m := by omega
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨A, hA, hAle⟩ := g'.exists_norm_toL2Form_le_mul_norm_toL2Form g k
  obtain ⟨B, hB, hBle⟩ := g.exists_norm_toL2Form_le_mul_norm_toL2Form g' (k + 1)
  refine ⟨(B * A) ^ 2, by positivity, fun f t c hc c' hc' ↦ ?_⟩
  have := finiteDimensional_lowSpace g o hkl f t c
  -- The estimate for `x = ‖d_t α‖'`, `y = ‖d_t α‖`, `a = ‖α‖`, `b = ‖α‖'`, primes marking `g'`.
  have key {x y a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hxy : x ≤ B * y) (hya : y ^ 2 ≤ c * a ^ 2)
      (hab : a ≤ A * b) : x ^ 2 ≤ c' * b ^ 2 :=
    calc x ^ 2 ≤ (B * y) ^ 2 := by gcongr
      _ = B ^ 2 * y ^ 2 := by ring
      _ ≤ B ^ 2 * (c * a ^ 2) := by gcongr
      _ ≤ B ^ 2 * (c * (A * b) ^ 2) := by gcongr
      _ = (B * A) ^ 2 * c * b ^ 2 := by ring
      _ ≤ c' * b ^ 2 := by gcongr
  -- On the `d_t`-exact part of the small complex of `g`, `‖d_t α‖² ≤ c ‖α‖²` for the norms of `g`.
  have hg := fun α ↦
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
      ⟨g.toRiemannianMetric⟩
    norm_sq_wittenExtDerivₗ_le_of_mem_map_pointSpectralSubspace o f t hkl₁ hkl hc (α := α)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    ⟨g'.toRiemannianMetric⟩
  refine finrank_le_finrank_map_wittenExtDerivₗ_pointSpectralSubspace o f t hkl₁ hkl
    LinearMap.map_le_range fun α hα ↦ ?_
  exact key (norm_nonneg _) (norm_nonneg _) (hBle _) (hg α hα) (hAle α)

end TauCeti

/-- **Comparison of the eigenvalues for two metrics.** Let `g` and `g'` be two Riemannian metrics on
a compact oriented manifold without boundary. There is `K > 0` such that for every smooth function
`f`, every `t` and every `c ≥ 0`, the eigenforms of the Witten Laplacian of `g` on `k`-forms with
eigenvalue at most `c` span a space of dimension at most that of the span of the eigenforms of the
Witten Laplacian of `g'` with eigenvalue at most `K c`. The constant `K` does not depend on `f`
or on `t`. -/
theorem Bundle.ContMDiffRiemannianMetric.exists_finrank_pointSpectralSubspace_wittenLaplacian_Iic_le
    (g g' : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x))
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hkl : k + l = m) :
    ∃ K > 0, ∀ (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ) {c : ℝ}, 0 ≤ c →
      finrank ℝ (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
          ⟨g.toRiemannianMetric⟩
        Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic c)) ≤
      finrank ℝ (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
          ⟨g'.toRiemannianMetric⟩
        Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic (K * c))) := by
  obtain ⟨K, hK, hle⟩ := exists_finrank_map_wittenExtDerivₗ_lowSpace_le g g' o hkl
  rcases k with _ | k
  · refine ⟨K, hK, fun f t c hc ↦ ?_⟩
    have := finiteDimensional_lowSpace g o hkl f t c
    have := finiteDimensional_lowSpace g' o hkl f t (K * c)
    have hg := letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
        ⟨g.toRiemannianMetric⟩
      finrank_pointSpectralSubspace_wittenLaplacian_zero_eq_add o f t hkl (mem_Iic.2 hc)
    have hg' := letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
        ⟨g'.toRiemannianMetric⟩
      finrank_pointSpectralSubspace_wittenLaplacian_zero_eq_add o f t hkl
        (mem_Iic.2 (mul_nonneg hK.le hc))
    exact hg.le.trans ((Nat.add_le_add_left (hle f t hc _ le_rfl) _).trans hg'.ge)
  · have hkl' : k + (l + 1) = m := by omega
    obtain ⟨K', _, hle'⟩ := exists_finrank_map_wittenExtDerivₗ_lowSpace_le g g' o hkl'
    refine ⟨max K K', lt_max_of_lt_left hK, fun f t c hc ↦ ?_⟩
    have := finiteDimensional_lowSpace g o hkl f t c
    have := finiteDimensional_lowSpace g' o hkl f t (max K K' * c)
    have hg := letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
        ⟨g.toRiemannianMetric⟩
      finrank_pointSpectralSubspace_wittenLaplacian_succ_eq_add o f t hkl hkl' (mem_Iic.2 hc)
    have hg' := letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
        ⟨g'.toRiemannianMetric⟩
      finrank_pointSpectralSubspace_wittenLaplacian_succ_eq_add o f t hkl hkl'
        (mem_Iic.2 (mul_nonneg (hK.le.trans (le_max_left K K')) hc))
    refine hg.le.trans ((Nat.add_le_add (Nat.add_le_add_left (hle' f t hc _ ?_) _)
      (hle f t hc _ ?_)).trans hg'.ge) <;> gcongr <;> simp

namespace TauCeti

/-- For a Morse function there is a metric, Euclidean near the critical points, whose small complex
has the dimension `c_k` in degree `k` at every fixed level and at the level `t`, for large `t`. -/
private theorem exists_eventually_finrank_lowSpace_eq [NeZero n]
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hf : IsMorse 𝓘(ℝ, CoordinateSpace n) f)
    (hkl : k + l = finrank ℝ (CoordinateSpace n)) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x), ∀ ε > 0, ∀ᶠ t in atTop,
      finrank ℝ (lowSpace g o hkl f t ε) = {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
          manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard ∧
        finrank ℝ (lowSpace g o hkl f t t) = {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
          manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard := by
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨g, φ, hφ, hdisj⟩ := isCompact_univ
    |>.exists_contMDiffRiemannianMetric_isLocalRiemannianIsometry_euclideanChart f.contMDiff
      fun x _ hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hx
  refine ⟨g, fun ε hε ↦ ?_⟩
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    ⟨g.toRiemannianMetric⟩
  filter_upwards [eventually_ge_atTop ε,
    L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot o f hkl
      hf.finite_criticalPoints (fun x ↦ φ ⟨x, x.property, mem_univ _⟩) (fun x ↦ hφ _)
      (fun x y hxy ↦ (hdisj fun h ↦ hxy (Subtype.ext (Subtype.mk.inj h))).mono
        subset_closure subset_closure) hε] with t hεt ⟨hcount, hgap⟩
  rw [← L2Form.finrank_pointSpectralSubspace_wittenLaplacian,
    ← L2Form.finrank_pointSpectralSubspace_wittenLaplacian, ← Iic_union_Ioc_eq_Iic hεt,
    LinearPMap.pointSpectralSubspace_union, hgap, sup_bot_eq]
  exact ⟨hcount, hcount⟩

/-- **Witten's count of the low-lying eigenvalues, for an arbitrary metric.** Let `f` be a Morse
function on a compact, oriented, Hausdorff Riemannian manifold `M` of positive dimension `n`,
modelled on `ℝⁿ`, and let `N` be the number of critical points of `f` of Morse index `k`. There is
`c > 0` such that for every `ε > 0` and all large `t`, the Witten Laplacian `Δ_t` on `L²Ωᵏ(M)` has
exactly `N` eigenvalues at most `ε`, counted with multiplicity, and no eigenvalue in `(ε, c t]`.

When the metric is Euclidean near the critical points one can take `c = 1`; see
`TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`. -/
theorem L2Form.exists_eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot
    [NeZero n] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hf : IsMorse 𝓘(ℝ, CoordinateSpace n) f)
    (hkl : k + l = finrank ℝ (CoordinateSpace n)) :
    ∃ c > 0, ∀ ε > 0, ∀ᶠ t in atTop,
      finrank ℝ ((L2Form.wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)) =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard ∧
        (L2Form.wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε (c * t)) = ⊥ := by
  -- Name the installed metric `g`, and compare it with a metric `g'` for which the count is known.
  obtain ⟨g, hg⟩ : ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
      ‹RiemannianBundle fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x› =
        ⟨g.toRiemannianMetric⟩ :=
    ⟨.ofIsContMDiffRiemannianBundle,
      by rw [ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle]⟩
  subst hg
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨g', hg'⟩ := exists_eventually_finrank_lowSpace_eq o hf hkl
  obtain ⟨K, hK, hle⟩ :=
    g.exists_finrank_pointSpectralSubspace_wittenLaplacian_Iic_le g' o hkl
  obtain ⟨K', hK', hle'⟩ :=
    g'.exists_finrank_pointSpectralSubspace_wittenLaplacian_Iic_le g o hkl
  refine ⟨K⁻¹, inv_pos.2 hK, fun ε hε ↦ ?_⟩
  filter_upwards [hg' (K'⁻¹ * ε) (by positivity), eventually_ge_atTop (K * ε),
    eventually_ge_atTop 0] with t ⟨hlow, hup⟩ hεt ht
  have h₁ := hle' f t (c := K'⁻¹ * ε) (by positivity)
  have h₂ := hle f t (c := K⁻¹ * t) (by positivity)
  rw [mul_inv_cancel_left₀ hK'.ne'] at h₁
  rw [mul_inv_cancel_left₀ hK.ne'] at h₂
  obtain ⟨s, b, lam, -, hb, -, hfin, -⟩ :=
    L2Form.exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  refine (L2Form.isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
    |>.finrank_pointSpectralSubspace_Iic_eq_and_Ioc_eq_bot_of_hilbertBasis b hb
      ((le_inv_mul_iff₀ hK).2 hεt) (hfin _) ?_ ?_
  · rw [L2Form.finrank_pointSpectralSubspace_wittenLaplacian]
    exact hlow.ge.trans h₁
  · rw [L2Form.finrank_pointSpectralSubspace_wittenLaplacian]
    exact h₂.trans hup.le

/-- **Witten's count of the low-lying eigenvalues on smooth forms, for an arbitrary metric.** The
statement of
`L2Form.exists_eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot` for
the Witten Laplacian on smooth forms: for large `t` the smooth eigenforms with eigenvalue at most
`ε`, which form the small complex in degree `k`, span a space of dimension the number of critical
points of Morse index `k`, and none has eigenvalue in `(ε, c t]`. -/
theorem exists_eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot
    [NeZero n] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hf : IsMorse 𝓘(ℝ, CoordinateSpace n) f)
    (hkl : k + l = finrank ℝ (CoordinateSpace n)) :
    ∃ c > 0, ∀ ε > 0, ∀ᶠ t in atTop,
      finrank ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic ε)) =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard ∧
        Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Ioc ε (c * t)) = ⊥ := by
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨c, hc, h⟩ :=
    L2Form.exists_eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot
      o hf hkl
  refine ⟨c, hc, fun ε hε ↦ (h ε hε).mono fun t ⟨hcount, hgap⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [← L2Form.finrank_pointSpectralSubspace_wittenLaplacian, hcount]
  · rw [L2Form.pointSpectralSubspace_wittenLaplacian_eq_map] at hgap
    refine Submodule.map_injective_of_injective ?_ (hgap.trans (Submodule.map_bot _).symm)
    exact compactlySupportedForms.toL2Form_comp_ofCompactSpace_injective

end TauCeti
