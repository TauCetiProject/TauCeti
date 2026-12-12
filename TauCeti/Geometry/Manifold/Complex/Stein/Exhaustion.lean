/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Topology.Compactness.SigmaCompact
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.SquareSummable
import TauCeti.Geometry.Manifold.Complex.SquaredDistance
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Topology.Maps.Proper.Metric

/-!
# Holomorphically convex exhaustions of Stein manifolds

On a weakly locally compact σ-compact Stein manifold `M` the holomorphic hull
`TauCeti.mholomorphicHull I K` of a compact set `K` is compact, so the manifold has a compact
exhaustion `K₀ ⊆ interior K₁ ⊆ K₁ ⊆ ⋯` by holomorphically convex compact sets, those equal to
their holomorphic hull (`TauCeti.IsSteinManifold.exists_compactExhaustion_mholomorphicHull_eq`).
Each shell `K (n + 2) \ interior (K (n + 1))` is compact and disjoint from `K n`, so the hull
separators of `TauCeti.Geometry.Manifold.Complex.Stein.Basic`
(`IsCompact.exists_mdifferentiable_eventually_norm_lt_of_disjoint_mholomorphicHull`) apply to it:
there are finitely many global holomorphic functions that are small on a neighbourhood of `K n`
while at each point of the shell one of them is large.

These separators give the classical smooth strictly plurisubharmonic exhaustion of a
second-countable Stein manifold `M` modelled on a finite-dimensional space `E`. At level `n`, take
large powers of the separators of the `n`-th shell, which are larger than `n` on the shell, together
with the coordinates of a global holomorphic map `M → E` whose differential is injective near the
`n`-th point of a countable family; scale everything to be at most `2⁻ⁿ`, with room for the number
of functions, on `K n`. The family is locally dominated by a summable family of constants, so it is
the family of coordinates of a holomorphic map `G : M → ℓ²(ℕ, ℂ)`. Its differential is injective
at every point, because near every point some of its coordinates are those of a map with injective
differential, and `‖G‖` is proper, because on the `n`-th shell some coordinate exceeds `n`
(`TauCeti.IsSteinManifold.exists_mdifferentiable_lp_injective_mfderiv_isProperMap_norm`).
The Levi form of `‖G‖²` is the pullback of the Hermitian metric of `ℓ²` by the differential of
`G`, so `‖G‖²` is a smooth nonnegative proper function that is strictly plurisubharmonic at every
point
(`IsSteinManifold.exists_contMDiff_isProperMap_nonneg_isManifoldStrictlyPlurisubharmonicAt`).
This is the converse of the Stein criterion, by which a manifold with such an exhaustion is
Stein.

## Main results

* `TauCeti.IsSteinManifold.exists_compactExhaustion_mholomorphicHull_eq`: a compact exhaustion by
  holomorphically convex compact sets.
* `TauCeti.IsSteinManifold.exists_mdifferentiable_lp_injective_mfderiv_isProperMap_norm`: a
  holomorphic immersion `G : M → ℓ²(ℕ, ℂ)` whose norm is proper.
* `IsSteinManifold.exists_contMDiff_isProperMap_nonneg_isManifoldStrictlyPlurisubharmonicAt`:
  a smooth nonnegative proper strictly plurisubharmonic function.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., §5.1.
-/

public section

open Function
open scoped ContDiff Manifold Topology

namespace TauCeti

section HolomorphicallyConvex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace IsSteinManifold

variable (I M)

/-- **Holomorphically convex exhaustion.** A weakly locally compact σ-compact Stein manifold, such
as a second-countable one modelled on a finite-dimensional space, has a compact exhaustion
`K₀ ⊆ interior K₁ ⊆ K₁ ⊆ ⋯` by holomorphically convex compact sets: `K n` is its own holomorphic
hull for every `n`. -/
theorem exists_compactExhaustion_mholomorphicHull_eq [IsSteinManifold I M]
    [WeaklyLocallyCompactSpace M] [SigmaCompactSpace M] :
    ∃ K : CompactExhaustion M, ∀ n, mholomorphicHull I (K n) = K n := by
  obtain ⟨K, hK⟩ := (mholomorphicHull (M := M) I).exists_compactExhaustion_forall_isClosed
    fun _ hK ↦ isCompact_mholomorphicHull (I := I) hK
  exact ⟨K, fun n ↦ (hK n).closure_eq⟩

end IsSteinManifold

end HolomorphicallyConvex

/-! ### Strictly plurisubharmonic exhaustions -/

section Plurisubharmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

namespace IsSteinManifold

/-- Separators of the shell `K (n + 2) \ interior (K (n + 1))` of a holomorphically convex compact
exhaustion: finitely many global holomorphic functions, at most `(1 / 2) ^ (n + (m + d))` in
modulus on `K n`, where `m` is their number, and at each point of the shell one of them has
modulus greater than `n`. -/
private theorem exists_separators_shell (K : CompactExhaustion M)
    (hK : ∀ n, mholomorphicHull 𝓘(ℂ, E) (K n) = K n) (n d : ℕ) :
    ∃ (m : ℕ) (g : Fin m → M → ℂ), (∀ i, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (g i)) ∧
      (∀ i, ∀ y ∈ K n, ‖g i y‖ ≤ (1 / 2) ^ (n + (m + d))) ∧
      ∀ x ∈ K (n + 2) \ interior (K (n + 1)), ∃ i, (n : ℝ) < ‖g i x‖ := by
  have hL : IsCompact (K (n + 2) \ interior (K (n + 1))) := (K.isCompact _).diff isOpen_interior
  have hLK : Disjoint (K (n + 2) \ interior (K (n + 1))) (mholomorphicHull 𝓘(ℂ, E) (K n)) := by
    rw [hK]
    exact Set.disjoint_left.2 fun x hx hxn ↦ hx.2 (K.subset_interior_succ n hxn)
  obtain ⟨m, f, hf, hfK, hfL⟩ :=
    (K.isCompact n).exists_mdifferentiable_eventually_norm_lt_of_disjoint_mholomorphicHull hL hLK
      (by norm_num : (0 : ℝ) < 1 / 2) 2
  -- Raise the separators to the power `p = n + (m + d)`: they become small on `K n`, and large
  -- on the shell since `n < 2 ^ n ≤ 2 ^ p`.
  set p := n + (m + d)
  refine ⟨m, fun i ↦ f i ^ p, fun i ↦ (hf i).pow p, fun i y hy ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Pi.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hfK.self_of_nhdsSet y hy i).le p
  · obtain ⟨i, hi⟩ := hfL x hx
    refine ⟨i, ?_⟩
    simp only [Pi.pow_apply, norm_pow]
    calc (n : ℝ) < 2 ^ n := mod_cast Nat.lt_two_pow_self
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      _ ≤ ‖f i x‖ ^ p := pow_le_pow_left₀ (by norm_num) hi.le p

/-- A family indexed by `Σ n, Fin (k n)` whose members of level `n` are at most
`(1 / 2) ^ (n + k n)` in modulus on the `n`-th stage of a compact exhaustion is locally dominated
by a summable family of constants. -/
private theorem exists_summable_bound_of_le_stage {k : ℕ → ℕ} {h : (Σ n, Fin (k n)) → M → ℂ}
    (K : CompactExhaustion M) (hc : ∀ j, Continuous (h j))
    (hK : ∀ j, ∀ y ∈ K j.1, ‖h j y‖ ≤ (1 / 2) ^ (j.1 + k j.1)) (x : M) :
    ∃ U ∈ 𝓝 x, ∃ u : (Σ n, Fin (k n)) → ℝ, Summable u ∧ ∀ j, ∀ y ∈ U, ‖h j y‖ ≤ u j := by
  classical
  -- The bounds are summable: the `k n` bounds of level `n` add up to at most `(1 / 2) ^ n`.
  have ha : Summable fun j : Σ n, Fin (k n) ↦ ((1 : ℝ) / 2) ^ (j.1 + k j.1) := by
    refine (summable_sigma_of_nonneg fun _ ↦ by positivity).2 ⟨fun _ ↦ .of_finite, ?_⟩
    refine summable_geometric_two.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hk : (k n : ℝ) * (1 / 2) ^ k n ≤ 1 := by
      rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      exact_mod_cast Nat.lt_two_pow_self.le
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (k n : ℝ) * (1 / 2) ^ (n + k n) = (1 / 2) ^ n * ((k n : ℝ) * (1 / 2) ^ k n) := by ring
      _ ≤ (1 / 2) ^ n := mul_le_of_le_one_right (by positivity) hk
  obtain ⟨N, hN⟩ := K.exists_mem_nhds x
  choose C hC using fun j ↦ (K.isCompact N).exists_bound_of_continuousOn (hc j).continuousOn
  -- Below level `N` use a bound on the compact set `K N`; from level `N` on, `K N ⊆ K n`.
  have hfin : {j : Σ n, Fin (k n) | j.1 < N}.Finite :=
    (Set.finite_Iio N).preimage' fun n _ ↦
      (Set.finite_range (Sigma.mk n)).subset <| by
        rintro ⟨n', i⟩ hj
        obtain rfl : n' = n := hj
        exact ⟨i, rfl⟩
  refine ⟨K N, hN, fun j ↦ if j.1 < N then C j else (1 / 2) ^ (j.1 + k j.1), ha.congr_cofinite ?_,
    fun j y hy ↦ ?_⟩
  · filter_upwards [hfin.eventually_cofinite_notMem] with j (hj : ¬j.1 < N)
    simp [hj]
  · dsimp only
    split_ifs with hj
    · exact hC j y hy
    · exact hK j y (K.subset (not_lt.1 hj) hy)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 1 M] [IsSteinManifold 𝓘(ℂ, E) M]

/-- Scaled coordinates of global holomorphic maps with injective differentials: for every
`n`, functions `φ n b`, `b : Fin d`, at most `ε n` in modulus on `K n`, such that near every point
`x` the family `(φ n b)_b` for some `n` is a linear injection composed with a global holomorphic
map `M → E` whose differential at `x` is injective. -/
private theorem exists_coordinate_family [SecondCountableTopology M] [Nonempty M]
    (K : CompactExhaustion M) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ φ : ℕ → Fin (Module.finrank ℂ E) → M → ℂ,
      (∀ n b, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (φ n b)) ∧ (∀ n b, ∀ y ∈ K n, ‖φ n b y‖ ≤ ε n) ∧
      ∀ x, ∃ n, ∃ L : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ), Injective L ∧
        ∃ F : M → E, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F ∧
          Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) F x) ∧ ∀ y b, φ n b y = L (F y) b := by
  set d := Module.finrank ℂ E
  -- Every point has a neighbourhood on which a global holomorphic map `M → E` has injective
  -- differential; countably many of them, at points `x n`, cover `M`.
  choose F hF hFx using exists_mdifferentiable_injective_mfderiv (I := 𝓘(ℂ, E)) (M := M)
  have hU (x : M) : {y | Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (F x) y)} ∈ 𝓝 x :=
    ((hF x).contMDiff (n := 1)).contMDiffAt.eventually_injective_mfderiv_of_injective le_rfl
      (hFx x)
  obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds hU
  have hmem (y : M) : ∃ z ∈ s, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (F z) y) := by
    have hy : y ∈ ⋃ z ∈ s, {w | Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (F z) w)} := by
      rw [hsU]
      exact Set.mem_univ y
    simpa using hy
  obtain ⟨z, hz, -⟩ := hmem (Classical.arbitrary M)
  obtain ⟨x, rfl⟩ := hs.exists_eq_range ⟨z, hz⟩
  -- Scale the coordinates of `F (x n)` in a basis by `c n b > 0` to be at most `ε n` on `K n`.
  set e := (Module.finBasis ℂ E).equivFunL
  choose C hC using fun n b ↦ (K.isCompact n).exists_bound_of_continuousOn
    ((continuous_apply b).comp (e.continuous.comp (hF (x n)).continuous)).continuousOn
  set c : ℕ → Fin d → ℝ := fun n b ↦ ε n / (1 + |C n b|)
  have hc (n : ℕ) (b : Fin d) : 0 < c n b := div_pos (hε n) (by positivity)
  set L : ℕ → E →L[ℂ] (Fin d → ℂ) := fun n ↦
    (ContinuousLinearMap.pi fun b ↦ (c n b : ℂ) • ContinuousLinearMap.proj b).comp
      (e : E →L[ℂ] (Fin d → ℂ))
  have hL (n : ℕ) (v : E) (b : Fin d) : L n v b = c n b * e v b := by simp [L]
  refine ⟨fun n b y ↦ L n (F (x n) y) b, fun n b ↦ ?_, fun n b y hy ↦ ?_, fun y ↦ ?_⟩
  · simp only [hL]
    exact mdifferentiable_const.mul (((ContinuousLinearMap.proj b).comp
      (e : E →L[ℂ] (Fin d → ℂ))).differentiable.comp_mdifferentiable (hF (x n)))
  · simp only [hL, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc n b).le]
    calc c n b * ‖e (F (x n) y) b‖ ≤ c n b * (1 + |C n b|) :=
          mul_le_mul_of_nonneg_left ((hC n b y hy).trans ((le_abs_self _).trans (by linarith)))
            (hc n b).le
      _ = ε n := div_mul_cancel₀ _ (by positivity)
  · obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hmem y
    refine ⟨n, L n, fun v w hvw ↦ e.injective (funext fun b ↦ ?_), F (x n), hF (x n), hn,
      fun _ _ ↦ rfl⟩
    have := congrFun hvw b
    rwa [hL, hL, mul_right_inj' (Complex.ofReal_ne_zero.2 (hc n b).ne')] at this

/-- The family of global holomorphic functions behind a strictly plurisubharmonic exhaustion of a
Stein manifold: at level `n`, powers of the separators of the `n`-th shell of a holomorphically
convex exhaustion followed by scaled coordinates of a holomorphic map with injective differential
near some point, all at most `(1 / 2) ^ (n + (m n + d))` in modulus on `K n`. -/
private theorem exists_family_levels [SecondCountableTopology M] [Nonempty M] :
    ∃ (K : CompactExhaustion M) (m : ℕ → ℕ)
      (H : (Σ n, Fin (m n + Module.finrank ℂ E)) → M → ℂ),
      (∀ j, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (H j)) ∧
      (∀ j, ∀ y ∈ K j.1, ‖H j y‖ ≤ (1 / 2) ^ (j.1 + (m j.1 + Module.finrank ℂ E))) ∧
      (∀ n, ∀ x ∈ K (n + 2) \ interior (K (n + 1)), ∃ i, (n : ℝ) < ‖H ⟨n, Fin.castAdd _ i⟩ x‖) ∧
      ∀ x, ∃ n, ∃ L : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ), Injective L ∧
        ∃ F : M → E, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) F ∧
          Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) F x) ∧
          ∀ y b, H ⟨n, Fin.natAdd (m n) b⟩ y = L (F y) b := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K, hK⟩ := exists_compactExhaustion_mholomorphicHull_eq 𝓘(ℂ, E) M
  choose m g hg hgK hgL using fun n ↦ exists_separators_shell K hK n (Module.finrank ℂ E)
  obtain ⟨φ, hφ, hφK, hφF⟩ := exists_coordinate_family (E := E) K
    (ε := fun n ↦ (1 / 2) ^ (n + (m n + Module.finrank ℂ E))) fun _ ↦ by positivity
  refine ⟨K, m, fun j ↦ Fin.append (g j.1) (φ j.1) j.2, fun j ↦ ?_, fun j y hy ↦ ?_,
    fun n y hy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨n, i⟩ := j
    refine Fin.addCases (fun i ↦ ?_) (fun b ↦ ?_) i
    · simpa using hg n i
    · simpa using hφ n b
  · obtain ⟨n, i⟩ := j
    refine Fin.addCases (fun i hy ↦ ?_) (fun b hy ↦ ?_) i hy
    · simpa using hgK n i y hy
    · simpa using hφK n b y hy
  · obtain ⟨i, hi⟩ := hgL n y hy
    exact ⟨i, by simpa using hi⟩
  · obtain ⟨n, L, hL, F, hF, hFx, hφL⟩ := hφF y
    exact ⟨n, L, hL, F, hF, hFx, fun y b ↦ by simpa using hφL y b⟩

/-- **Stein manifolds immerse into `ℓ²`.** A second-countable Stein manifold modelled on a
finite-dimensional space admits a holomorphic map `G` into the Hilbert space `ℓ²(ℕ, ℂ)` with
injective differential at every point whose norm `x ↦ ‖G x‖` is a proper map, so that every
sublevel set `{x | ‖G x‖ ≤ c}` is compact. -/
theorem exists_mdifferentiable_lp_injective_mfderiv_isProperMap_norm [SecondCountableTopology M] :
    ∃ G : M → lp (fun _ : ℕ ↦ ℂ) 2, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, lp (fun _ : ℕ ↦ ℂ) 2) G ∧
      (∀ x, Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, lp (fun _ : ℕ ↦ ℂ) 2) G x)) ∧
      IsProperMap fun x ↦ ‖G x‖ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, mdifferentiable_const, isEmptyElim, isProperMap_iff_isCompact_preimage.2
      ⟨continuous_of_discreteTopology, fun _ _ ↦ (Set.toFinite _).isCompact⟩⟩
  obtain ⟨K, m, H, hH, hHK, hHL, hHF⟩ := exists_family_levels (E := E) (M := M)
  obtain ⟨ι, hι⟩ := exists_injective_nat (Σ n, Fin (m n + Module.finrank ℂ E))
  obtain ⟨G, hG, hGH⟩ := exists_mdifferentiable_lp_nat_apply_eq hH
    (exists_summable_bound_of_le_stage K (fun j ↦ (hH j).continuous) hHK) hι
  refine ⟨G, hG, fun x ↦ ?_, isProperMap_iff_isCompact_preimage.2
    ⟨hG.continuous.norm, fun C hC ↦ ?_⟩⟩
  · obtain ⟨n, L, hL, F, hF, hFx, hHF⟩ := hHF x
    -- Reading off the coordinates `ι ⟨n, natAdd (m n) b⟩` of `G` gives `L ∘ F`.
    set P : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
      ContinuousLinearMap.pi fun b ↦ lp.evalCLM ℂ _ _ (ι ⟨n, Fin.natAdd (m n) b⟩)
    have hPG : P ∘ G = L ∘ F := funext fun y ↦ funext fun b ↦ by
      simp [P, lp.evalCLM_apply, hGH, hHF]
    have hinj : Injective (P.comp (mvfderiv 𝓘(ℂ, E) G x)) := by
      rw [← P.mvfderiv_comp (hG x), hPG, L.mvfderiv_comp (hF x)]
      exact hL.comp (injective_mvfderiv_iff.2 hFx)
    rw [ContinuousLinearMap.coe_comp] at hinj
    exact injective_mvfderiv_iff.1 hinj.of_comp
  · -- A point outside `K (N + 1)` lies in a shell of level at least `N`, where some separator
    -- coordinate of `G` exceeds `N`; take `N` larger than every element of the compact set `C`.
    obtain ⟨c, hc⟩ := hC.bddAbove
    obtain ⟨N, hN⟩ := exists_nat_gt c
    refine (K.isCompact (N + 1)).of_isClosed_subset (hC.isClosed.preimage hG.continuous.norm)
      fun y hyC ↦ ?_
    have hy : ‖G y‖ ≤ c := hc hyC
    by_contra hyK
    have hfind : N + 2 ≤ K.find y := by
      by_contra hlt
      exact hyK (K.mem_iff_find_le.2 (by omega))
    have hshell : y ∈ K (K.find y - 2 + 2) \ interior (K (K.find y - 2 + 1)) := by
      refine ⟨by rw [Nat.sub_add_cancel (by omega : 2 ≤ K.find y)]; exact K.mem_find y,
        fun hy' ↦ ?_⟩
      have := K.mem_iff_find_le.1 (interior_subset hy')
      omega
    obtain ⟨i, hi⟩ := hHL _ y hshell
    have hle := lp.norm_apply_le_norm (by norm_num) (G y) (ι ⟨_, Fin.castAdd _ i⟩)
    rw [hGH] at hle
    have hNle : (N : ℝ) ≤ (K.find y - 2 : ℕ) := by exact_mod_cast (by omega)
    linarith

/-- **Strictly plurisubharmonic exhaustions of Stein manifolds.** A second-countable Stein
manifold modelled on a finite-dimensional space carries a smooth nonnegative proper function `q`,
so that every sublevel set `{x | q x ≤ c}` is compact, that is strictly plurisubharmonic at every
point. The proof takes `q = ‖G‖²` for the map `G` of
`exists_mdifferentiable_lp_injective_mfderiv_isProperMap_norm`. -/
theorem exists_contMDiff_isProperMap_nonneg_isManifoldStrictlyPlurisubharmonicAt
    [SecondCountableTopology M] :
    ∃ q : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ q ∧ IsProperMap q ∧ (∀ x, 0 ≤ q x) ∧
      ∀ x, IsManifoldStrictlyPlurisubharmonicAt E q x := by
  obtain ⟨G, hG, hinj, hGp⟩ :=
    exists_mdifferentiable_lp_injective_mfderiv_isProperMap_norm (E := E) (M := M)
  have hG' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, lp (fun _ : ℕ ↦ ℂ) 2) ∞ G := hG.contMDiff
  refine ⟨fun x ↦ ‖G x‖ ^ 2, ?_, ?_, fun x ↦ by positivity, fun x ↦ ?_⟩
  · exact (contDiff_norm_sq ℂ).contMDiff.comp (by simpa using hG'.restrictScalars ℝ)
  · simpa [Function.comp_def] using (isProperMap_norm_sq_sub (0 : ℝ)).comp hGp
  · simpa using (isManifoldStrictlyPlurisubharmonicAt_norm_sq_sub_comp_iff (a := 0)
      (hG'.contMDiffAt.of_le (by norm_num))).2 (injective_mvfderiv_iff.2 (hinj x))

end IsSteinManifold

end Plurisubharmonic

end TauCeti
