/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Complex
public import TauCeti.Analysis.Complex.Runge.Hull
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Topology.ContinuousMap.Separation

/-!
# Holomorphic hulls and Stein manifolds

Let `M` be a complex manifold modelled on `I : ModelWithCorners ℂ E H`. Its *holomorphic hull*
`TauCeti.mholomorphicHull I K` of a set `K ⊆ M` consists of the points `x` at which every global
holomorphic function `f : M → ℂ` satisfies every modulus bound it satisfies on `K`. For compact
`K` this is the set of `x` with `‖f x‖ ≤ sup_K ‖f‖` for all holomorphic `f`; the hull of the empty
set is empty. Holomorphic functions are `MDifferentiable I 𝓘(ℂ)` maps.

A *Stein manifold* (`TauCeti.IsSteinManifold I M`) is a complex manifold which is
* holomorphically convex: the holomorphic hull of every compact set is compact;
* holomorphically separable: global holomorphic functions separate points;
* at every point some global holomorphic map `M → E` to the model space has injective
  differential.

We show that a complex normed space with compact closed balls, that is a finite-dimensional one such
as `ℂⁿ` for every `n`, is a Stein manifold: continuous linear functionals separate points and bound
compact hulls, and the identity is a global coordinate. A complex manifold of dimension zero is
Stein, since there every function is holomorphic and the hull of a set is the set itself.
Conversely, holomorphic functions on a compact complex manifold without boundary are locally
constant, so a compact Stein manifold without boundary is finite; for instance the Riemann sphere is
not Stein. For the same reason no nonempty compact complex manifold without boundary and of positive
dimension admits a map with everywhere injective differential into a Stein manifold. The separation
axiom also forces every Stein manifold to be Hausdorff. Second countability, which the usual
definition of a Stein manifold includes, is not required here, so for example an uncountable
discrete space satisfies the definition.

## Main declarations

* `TauCeti.mholomorphicHull`: the holomorphic hull of a subset of a complex manifold, with
  `IsCompact.mem_mholomorphicHull_iff` characterizing it on compact sets by suprema.
* `TauCeti.mholomorphicHull_eq_holomorphicHull_univ`: on `ℂ` it is the planar holomorphic hull
  `TauCeti.holomorphicHull Set.univ`.
* `TauCeti.exists_mdifferentiable_norm_lt_one_lt_of_notMem_mholomorphicHull`: a point outside
  the hull of `K` is separated from `K` by a global holomorphic function of modulus less than one
  on `K` and greater than one at the point.
* `IsCompact.exists_mdifferentiable_norm_lt_one_lt_of_disjoint_mholomorphicHull`: a compact set
  `L` disjoint from the hull of `K` is separated from `K` by finitely many such functions.
* `IsCompact.exists_mdifferentiable_eventually_norm_lt_of_disjoint_mholomorphicHull`: when `K` is
  compact as well, powers of these separators are smaller than any `ε > 0` near `K`, while at
  each point of `L` one of them exceeds any given bound.
* `IsCompact.exists_mdifferentiable_sum_norm_sq_lt`: finite separators whose total squared
  modulus is small on `K` and large on `L`.
* `TauCeti.IsSteinManifold`: the class of Stein manifolds.
* `TauCeti.IsSteinManifold.self`: a complex normed space with compact closed balls is Stein.
* `TauCeti.IsSteinManifold.of_subsingleton`: a complex manifold of dimension zero is Stein.
* `TauCeti.IsSteinManifold.exists_fin_mdifferentiable_injective_mfderiv` and
  `TauCeti.isSteinManifold_iff_exists_fin_mdifferentiable_injective_mfderiv`: on a
  finite-dimensional model, injective differentials into the model space are equivalent to finite
  families of global holomorphic functions with jointly injective differential.
* `TauCeti.IsSteinManifold.t2Space`: a Stein manifold is Hausdorff.
* `TauCeti.IsSteinManifold.finite_of_compactSpace`: a compact Stein manifold without boundary is
  finite.
* `TauCeti.not_forall_injective_mfderiv_of_compactSpace`: a nonempty compact complex manifold
  without boundary and of positive dimension has no holomorphic immersion into a Stein manifold.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  Definition 5.1.3.
* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §6.
* H. Grauert and R. Remmert, *Theory of Stein Spaces*, Grundlehren der mathematischen
  Wissenschaften 236, Springer, 1979, Chapter IV, §1.
-/

public section

open Set Function Filter Topology
open scoped Manifold BigOperators

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Holomorphic hulls -/

/-- The holomorphic hull of a subset `K` of a complex manifold `M`: the points at which every
global holomorphic function `M → ℂ` satisfies every real modulus bound it satisfies on `K`. For
compact `K` these are the points `x` with `‖f x‖ ≤ sup_K ‖f‖` for every holomorphic `f`
(`IsCompact.mem_mholomorphicHull_iff`); the hull of the empty set is empty. It is the closure
operator `extentClosure` of the relation `‖f x‖ ≤ B` between points `x` and pairs `(f, B)`. -/
def mholomorphicHull : ClosureOperator (Set M) :=
  extentClosure fun x (fB : {f : M → ℂ // MDifferentiable I 𝓘(ℂ) f} × ℝ) ↦ ‖fB.1.val x‖ ≤ fB.2

variable {I} {K L : Set M} {x : M}

/-- Membership in `TauCeti.mholomorphicHull`. -/
theorem mem_mholomorphicHull_iff :
    x ∈ mholomorphicHull I K ↔
      ∀ f : M → ℂ, MDifferentiable I 𝓘(ℂ) f → ∀ B : ℝ, (∀ y ∈ K, ‖f y‖ ≤ B) → ‖f x‖ ≤ B := by
  simp [mholomorphicHull, mem_lowerPolar_iff, mem_upperPolar_iff, Prod.forall]

/-- Any modulus bound satisfied on `K` by a global holomorphic function also holds on the
holomorphic hull of `K`. -/
theorem norm_le_of_mem_mholomorphicHull (hx : x ∈ mholomorphicHull I K) {f : M → ℂ}
    (hf : MDifferentiable I 𝓘(ℂ) f) {B : ℝ} (hB : ∀ y ∈ K, ‖f y‖ ≤ B) : ‖f x‖ ≤ B :=
  mem_mholomorphicHull_iff.1 hx f hf B hB

/-- The holomorphic hull of the empty set is empty. -/
@[simp]
theorem mholomorphicHull_empty : mholomorphicHull I (∅ : Set M) = ∅ :=
  eq_empty_of_forall_notMem fun _ hx ↦ by
    -- The constant function `1` is bounded by `0` on the empty set.
    have := norm_le_of_mem_mholomorphicHull hx mdifferentiable_const (f := fun _ ↦ 1) (B := 0)
      (by simp)
    norm_num at this

/-- The holomorphic hull is closed, as an intersection of sublevel sets of the continuous
functions `‖f‖`. -/
theorem isClosed_mholomorphicHull : IsClosed (mholomorphicHull I K) := by
  have : mholomorphicHull I K = ⋂ f : {f : M → ℂ // MDifferentiable I 𝓘(ℂ) f},
      ⋂ B : {B : ℝ // ∀ y ∈ K, ‖f.val y‖ ≤ B}, {x | ‖f.val x‖ ≤ B.val} := by
    ext x
    simp [mem_mholomorphicHull_iff]
  rw [this]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun B ↦
    isClosed_le f.property.continuous.norm continuous_const

/-- On a compact set `K`, the holomorphic hull consists of the points at which every global
holomorphic function has modulus at most its supremum on `K`. For empty `K` both sides are
empty, the supremum of the empty set of reals being `0`. -/
theorem _root_.IsCompact.mem_mholomorphicHull_iff (hK : IsCompact K) :
    x ∈ mholomorphicHull I K ↔
      ∀ f : M → ℂ, MDifferentiable I 𝓘(ℂ) f → ‖f x‖ ≤ sSup ((‖f ·‖) '' K) := by
  rw [TauCeti.mem_mholomorphicHull_iff]
  refine ⟨fun hx f hf ↦ hx f hf _ fun y hy ↦ ?_, fun h f hf B hB ↦ ?_⟩
  · exact le_csSup ((hK.image hf.continuous.norm).bddAbove) (mem_image_of_mem _ hy)
  · rcases K.eq_empty_or_nonempty with rfl | hne
    · have := h (fun _ ↦ 1) mdifferentiable_const
      norm_num at this
    · exact (h f hf).trans (csSup_le (hne.image _) (forall_mem_image.2 hB))

/-- On the complex line, the holomorphic hull is the planar holomorphic hull in `ℂ`. -/
theorem mholomorphicHull_eq_holomorphicHull_univ (K : Set ℂ) :
    mholomorphicHull 𝓘(ℂ) K = holomorphicHull univ K := by
  ext z
  simp [mem_mholomorphicHull_iff, mem_holomorphicHull_iff, mdifferentiable_iff_differentiable,
    differentiableOn_univ]

/-- In dimension zero the holomorphic hull of a set is the set itself. -/
@[simp]
theorem mholomorphicHull_eq_self_of_subsingleton [Subsingleton E] (K : Set M) :
    mholomorphicHull I K = K := by
  classical
  refine subset_antisymm (fun x hx ↦ ?_) ((mholomorphicHull I).le_closure K)
  by_contra hxK
  -- Every function is holomorphic, in particular the indicator function of `x`, which vanishes
  -- on `K`.
  have := norm_le_of_mem_mholomorphicHull hx (f := fun y ↦ if y = x then 1 else 0)
    mdifferentiable_of_subsingleton (B := 0) fun y hy ↦ by
      have hyx : y ≠ x := fun h ↦ hxK (h ▸ hy)
      simp [hyx]
  norm_num at this

/-! ### Holomorphic separators -/

/-- A point outside the holomorphic hull of `K` is separated from `K` by a global holomorphic
function whose modulus is less than one on `K` and greater than one at the point. -/
theorem exists_mdifferentiable_norm_lt_one_lt_of_notMem_mholomorphicHull
    (hx : x ∉ mholomorphicHull I K) :
    ∃ f : M → ℂ, MDifferentiable I 𝓘(ℂ) f ∧ (∀ y ∈ K, ‖f y‖ < 1) ∧ 1 < ‖f x‖ := by
  simp only [mem_mholomorphicHull_iff, not_forall, not_le] at hx
  obtain ⟨f, hf, B, hB, hfx⟩ := hx
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨fun _ ↦ 2, mdifferentiable_const, by simp, by norm_num⟩
  -- Divide `f` by a constant `c` strictly between the bound `B ≥ 0` on `K` and `‖f x‖`.
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀ hy₀)
  set c : ℝ := (B + ‖f x‖) / 2 with hc_def
  have hc : 0 < c := by linarith
  have hnorm (y : M) : ‖((c : ℂ)⁻¹ • f) y‖ = c⁻¹ * ‖f y‖ := by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hc.le]
  refine ⟨(c : ℂ)⁻¹ • f, hf.const_smul _, fun y hy ↦ ?_, ?_⟩
  · rw [hnorm, inv_mul_lt_one₀ hc]
    linarith [hB y hy]
  · rw [hnorm, one_lt_inv_mul₀ hc]
    linarith

/-- **Holomorphic separators of a compact set.** If a compact set `L` is disjoint from the
holomorphic hull of `K`, there are finitely many global holomorphic functions whose moduli are less
than one on `K`, such that at every point of `L` one of them has modulus greater than one. -/
theorem _root_.IsCompact.exists_mdifferentiable_norm_lt_one_lt_of_disjoint_mholomorphicHull
    (hL : IsCompact L) (hLK : Disjoint L (mholomorphicHull I K)) :
    ∃ (m : ℕ) (f : Fin m → M → ℂ), (∀ i, MDifferentiable I 𝓘(ℂ) (f i)) ∧
      (∀ i, ∀ y ∈ K, ‖f i y‖ < 1) ∧ ∀ x ∈ L, ∃ i, 1 < ‖f i x‖ := by
  have hsep (x : M) (hx : x ∈ L) :=
    exists_mdifferentiable_norm_lt_one_lt_of_notMem_mholomorphicHull (hLK.notMem_of_mem_left hx)
  choose! g hg hgK hgx using hsep
  -- The open sets `{x | 1 < ‖g b x‖}`, for `b ∈ L`, cover `L`; keep finitely many of them.
  obtain ⟨t, htL, hLt⟩ := hL.elim_nhds_subcover (fun b ↦ {x | 1 < ‖g b x‖}) fun b hb ↦
    (isOpen_lt continuous_const (hg b hb).continuous.norm).mem_nhds (hgx b hb)
  have hmem (i : Fin t.card) : (t.equivFin.symm i : M) ∈ L := htL _ (t.equivFin.symm i).property
  refine ⟨t.card, fun i ↦ g (t.equivFin.symm i), fun i ↦ hg _ (hmem i),
    fun i ↦ hgK _ (hmem i), fun x hx ↦ ?_⟩
  obtain ⟨b, hbt, hxb⟩ := mem_iUnion₂.1 (hLt hx)
  exact ⟨t.equivFin ⟨b, hbt⟩, by simpa using hxb⟩

/-- **Small and large holomorphic separators.** Let `K` and `L` be compact sets with `L` disjoint
from the holomorphic hull of `K`. For every `ε > 0` and every bound `A`, there are finitely many
global holomorphic functions whose moduli are less than `ε` on a neighbourhood of `K`, such that at
every point of `L` one of them has modulus greater than `A`. -/
theorem _root_.IsCompact.exists_mdifferentiable_eventually_norm_lt_of_disjoint_mholomorphicHull
    (hK : IsCompact K) (hL : IsCompact L) (hLK : Disjoint L (mholomorphicHull I K)) {ε : ℝ}
    (hε : 0 < ε) (A : ℝ) :
    ∃ (m : ℕ) (f : Fin m → M → ℂ), (∀ i, MDifferentiable I 𝓘(ℂ) (f i)) ∧
      (∀ᶠ y in 𝓝ˢ K, ∀ i, ‖f i y‖ < ε) ∧ ∀ x ∈ L, ∃ i, A < ‖f i x‖ := by
  obtain ⟨m, g, hg, hgK, hgL⟩ :=
    hL.exists_mdifferentiable_norm_lt_one_lt_of_disjoint_mholomorphicHull hLK
  -- The values of the separators form a map `Φ` to `ℂᵐ`, whose sup norm is less than one on `K`
  -- and greater than one on `L`; by compactness both inequalities hold with a margin.
  set Φ : M → Fin m → ℂ := fun y i ↦ g i y
  have hΦ : Continuous Φ := continuous_pi fun i ↦ (hg i).continuous
  obtain ⟨ρ, hρ0, hρ1, hKρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ y ∈ K, ‖Φ y‖ < ρ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
    obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hKne hΦ.norm.continuousOn
    have h1 : ‖Φ y₀‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i ↦ hgK i y₀ hy₀
    refine ⟨(‖Φ y₀‖ + 1) / 2, by positivity, by linarith, fun y hy ↦ ?_⟩
    linarith [show ‖Φ y‖ ≤ ‖Φ y₀‖ from hmax hy]
  obtain ⟨r, hr1, hLr⟩ : ∃ r : ℝ, 1 < r ∧ ∀ x ∈ L, r ≤ ‖Φ x‖ := by
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · exact ⟨2, by norm_num, by simp⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hL.exists_isMinOn hLne hΦ.norm.continuousOn
    obtain ⟨i, hi⟩ := hgL x₀ hx₀
    exact ⟨‖Φ x₀‖, hi.trans_le (norm_le_pi_norm (Φ x₀) i), fun x hx ↦ hmin hx⟩
  -- Raise the separators to a power `k` with `ρ ^ k < ε` and `A < r ^ k`.
  obtain ⟨k₁, hk₁⟩ := exists_pow_lt_of_lt_one hε hρ1
  obtain ⟨k₂, hk₂⟩ := pow_unbounded_of_one_lt A hr1
  refine ⟨m, fun i ↦ g i ^ (k₁ + k₂), fun i ↦ (hg i).pow _, ?_, fun x hx ↦ ?_⟩
  · filter_upwards [(isOpen_lt hΦ.norm continuous_const).mem_nhdsSet.2 hKρ] with y hy i
    simp only [Pi.pow_apply, norm_pow]
    calc ‖g i y‖ ^ (k₁ + k₂) ≤ ρ ^ (k₁ + k₂) :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (Φ y) i).trans hy.le) _
      _ ≤ ρ ^ k₁ := pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_add_right _ _)
      _ < ε := hk₁
  · -- Some separator has modulus at least `r` at `x`, since otherwise `‖Φ x‖ < r`.
    obtain ⟨i, hi⟩ : ∃ i, r ≤ ‖g i x‖ := by
      by_contra! h
      exact (hLr x hx).not_gt ((pi_norm_lt_iff (by linarith)).2 h)
    refine ⟨i, ?_⟩
    simp only [Pi.pow_apply, norm_pow]
    calc A < r ^ k₂ := hk₂
      _ ≤ r ^ (k₁ + k₂) := pow_le_pow_right₀ hr1.le (Nat.le_add_left _ _)
      _ ≤ ‖g i x‖ ^ (k₁ + k₂) := pow_le_pow_left₀ (by linarith) hi _

/-- Finite holomorphic separators with a bound on the total squared modulus. On `K` the
sum is smaller than `ε`, whereas on the compact set `L`, disjoint from the holomorphic hull
of `K`, it is larger than `A`. -/
theorem _root_.IsCompact.exists_mdifferentiable_sum_norm_sq_lt
    {K L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    (hLK : Disjoint L (mholomorphicHull I K)) {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ (m : ℕ) (f : Fin m → M → ℂ), (∀ i, MDifferentiable I 𝓘(ℂ) (f i)) ∧
      (∀ x ∈ K, (∑ i, ‖f i x‖ ^ 2) < ε) ∧ ∀ x ∈ L, A < ∑ i, ‖f i x‖ ^ 2 := by
  obtain ⟨m, g, hg, hgK, hgL⟩ :=
    hK.exists_mdifferentiable_eventually_norm_lt_of_disjoint_mholomorphicHull
      hL hLK (by norm_num : (0 : ℝ) < 1 / 2) (max A 1)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < m + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨m, fun i ↦ g i ^ (k + 1), fun i ↦ (hg i).pow _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsmall (i : Fin m) : ‖(g i ^ (k + 1)) x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
      have hgi : ‖g i x‖ ≤ (1 / 2 : ℝ) := (hgK.self_of_nhdsSet x hx i).le
      simp only [Pi.pow_apply, norm_pow]
      calc (‖g i x‖ ^ (k + 1)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 := by gcongr
        _ ≤ (1 / 2 : ℝ) ^ k := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (∑ i, ‖(g i ^ (k + 1)) x‖ ^ 2) ≤ m * (1 / 2 : ℝ) ^ k := by
          simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hsmall i)
      _ < ε := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < m + 1)).mp hk
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  · obtain ⟨i, hi⟩ := hgL x hx
    have h1 : 1 ≤ ‖g i x‖ := (le_max_right A 1).trans hi.le
    have hpow : ‖g i x‖ ≤ ‖g i x‖ ^ (k + 1) := le_self_pow₀ h1 (by omega)
    have hsq : ‖g i x‖ ≤ (‖g i x‖ ^ (k + 1)) ^ 2 :=
      hpow.trans (le_self_pow₀ (h1.trans hpow) (by norm_num))
    exact ((lt_of_le_of_lt (le_max_left A 1) hi).trans_le hsq).trans_le
      (by simpa using Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦
        sq_nonneg ‖(g j ^ (k + 1)) x‖) (Finset.mem_univ i))

/-! ### Stein manifolds -/

variable (I M) in
/-- A complex manifold `M` modelled on `I` is a *Stein manifold* if it is holomorphically convex,
global holomorphic functions separate its points, and at every point some global holomorphic map to
the model space `E` has injective differential. Holomorphic maps are `MDifferentiable` maps. The
usual definition also requires `M` to be second countable, which has to be assumed separately
here. -/
class IsSteinManifold : Prop where
  /-- Holomorphic convexity: the holomorphic hull of a compact set is compact. -/
  isCompact_mholomorphicHull {K : Set M} : IsCompact K → IsCompact (mholomorphicHull I K)
  /-- Holomorphic separability: distinct points are separated by a global holomorphic
  function. -/
  exists_mdifferentiable_apply_ne {x y : M} :
    x ≠ y → ∃ f : M → ℂ, MDifferentiable I 𝓘(ℂ) f ∧ f x ≠ f y
  /-- Injective differentials: at every point, some global holomorphic map to the model
  space has injective differential. -/
  exists_mdifferentiable_injective_mfderiv (x : M) :
    ∃ F : M → E, MDifferentiable I 𝓘(ℂ, E) F ∧ Injective (mfderiv I 𝓘(ℂ, E) F x)

namespace IsSteinManifold

/-- A complex normed space with compact closed balls, for instance `ℂⁿ`, is a Stein manifold. -/
instance self [ProperSpace E] : IsSteinManifold 𝓘(ℂ, E) E where
  isCompact_mholomorphicHull {K} hK := by
    -- By Hahn–Banach, the hull of a set bounded by `R` is bounded by `R`.
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_mholomorphicHull
      fun x hx ↦ ?_
    obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℂ x
    have := norm_le_of_mem_mholomorphicHull hx
      (mdifferentiable_iff_differentiable.2 g.differentiable) (B := R) fun y hy ↦
        (g.le_of_opNorm_le hg y).trans (by simpa using mem_closedBall_zero_iff.1 (hR hy))
    simpa [hgx] using this
  exists_mdifferentiable_apply_ne {x y} hxy := by
    obtain ⟨g, hg⟩ := SeparatingDual.exists_separating_of_ne (R := ℂ) hxy
    exact ⟨g, mdifferentiable_iff_differentiable.2 g.differentiable, hg⟩
  exists_mdifferentiable_injective_mfderiv x :=
    ⟨id, mdifferentiable_id, by simpa [mfderiv_id] using injective_id⟩

/-- A complex manifold of dimension zero is a Stein manifold. -/
instance (priority := 100) of_subsingleton [Subsingleton E] : IsSteinManifold I M where
  isCompact_mholomorphicHull hK := by rwa [mholomorphicHull_eq_self_of_subsingleton]
  exists_mdifferentiable_apply_ne {x y} hxy := by
    classical
    exact ⟨fun z ↦ if z = x then 1 else 0, mdifferentiable_of_subsingleton, by simp [hxy.symm]⟩
  exists_mdifferentiable_injective_mfderiv x :=
    -- The tangent space is a type synonym for the model; its subsingleton instance is not
    -- inferred.
    let : Subsingleton (TangentSpace I x) := inferInstanceAs (Subsingleton E)
    ⟨fun _ ↦ 0, mdifferentiable_const, injective_of_subsingleton _⟩

/-- On a Stein manifold modelled on a finite-dimensional complex normed space, at every point
finitely many global holomorphic functions have jointly injective differential. -/
theorem exists_fin_mdifferentiable_injective_mfderiv [FiniteDimensional ℂ E] [IsSteinManifold I M]
    (x : M) :
    ∃ (r : ℕ) (f : Fin r → M → ℂ), (∀ i, MDifferentiable I 𝓘(ℂ) (f i)) ∧
      Injective fun v i ↦ mfderiv I 𝓘(ℂ) (f i) x v := by
  obtain ⟨F, hF, hFinj⟩ := exists_mdifferentiable_injective_mfderiv (I := I) x
  let b := Module.finBasis ℂ E
  let ℓ : Fin (Module.finrank ℂ E) → E →L[ℂ] ℂ := fun i ↦ (b.coord i).toContinuousLinearMap
  refine ⟨Module.finrank ℂ E, fun i ↦ ℓ i ∘ F, fun i ↦ (ℓ i).mdifferentiable.comp hF,
    fun v w hvw ↦ ?_⟩
  rw [← injective_mvfderiv_iff] at hFinj
  apply hFinj (b.repr.injective (Finsupp.ext fun i ↦ ?_))
  have hv := (ℓ i).mvfderiv_comp_apply (hF x) v
  have hw := (ℓ i).mvfderiv_comp_apply (hF x) w
  have hi : mfderiv I 𝓘(ℂ) (ℓ i ∘ F) x v = mfderiv I 𝓘(ℂ) (ℓ i ∘ F) x w := congrFun hvw i
  have hi' : mvfderiv I (ℓ i ∘ F) x v = mvfderiv I (ℓ i ∘ F) x w := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hi]
  simpa only [ℓ, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] using
    hv.symm.trans (hi'.trans hw)

/-- Constructor for `TauCeti.IsSteinManifold` from holomorphic convexity, holomorphic point
separation, and the existence at each point of finitely many global holomorphic functions with
jointly injective differential. -/
theorem of_exists_fin_mdifferentiable_injective_mfderiv
    (hconv : ∀ K : Set M, IsCompact K → IsCompact (mholomorphicHull I K))
    (hsep : ∀ x y : M, x ≠ y → ∃ f : M → ℂ, MDifferentiable I 𝓘(ℂ) f ∧ f x ≠ f y)
    (hdiff : ∀ x : M, ∃ (r : ℕ) (f : Fin r → M → ℂ), (∀ i, MDifferentiable I 𝓘(ℂ) (f i)) ∧
      Injective fun v i ↦ mfderiv I 𝓘(ℂ) (f i) x v) :
    IsSteinManifold I M where
  isCompact_mholomorphicHull {K} hK := hconv K hK
  exists_mdifferentiable_apply_ne {x y} hxy := hsep x y hxy
  exists_mdifferentiable_injective_mfderiv x := by
    obtain ⟨r, f, hf, hinj⟩ := hdiff x
    let Φ : M → Fin r → ℂ := fun y i ↦ f i y
    have hΦ : MDifferentiable I 𝓘(ℂ, Fin r → ℂ) Φ := mdifferentiable_pi_space_iff.2 hf
    have hΦ_inj : Injective (mvfderiv I Φ x) := fun v w hvw ↦ hinj <| funext fun i ↦ by
      have hfi : f i = fun y ↦ Φ y i := rfl
      dsimp only
      rw [hfi, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
        mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
        ← mvfderiv_apply_apply (hΦ x), ← mvfderiv_apply_apply (hΦ x), hvw]
    let D : E →ₗ[ℂ] Fin r → ℂ :=
      (mvfderiv I Φ x).toLinearMap.comp (tangentSpaceCastModel I x).symm.toLinearMap
    have hD_inj : LinearMap.ker D = ⊥ :=
      LinearMap.ker_eq_bot.2 (hΦ_inj.comp (tangentSpaceCastModel I x).symm.injective)
    obtain ⟨L, hL⟩ := D.exists_leftInverse_of_injective hD_inj
    refine ⟨L.toContinuousLinearMap ∘ Φ, L.toContinuousLinearMap.mdifferentiable.comp hΦ, ?_⟩
    rw [← injective_mvfderiv_iff]
    intro v w hvw
    have hv := L.toContinuousLinearMap.mvfderiv_comp_apply (hΦ x) v
    have hw := L.toContinuousLinearMap.mvfderiv_comp_apply (hΦ x) w
    have hLu (u : TangentSpace I x) : L (mvfderiv I Φ x u) = tangentSpaceCastModel I x u := by
      simpa [D] using LinearMap.congr_fun hL (tangentSpaceCastModel I x u)
    exact (tangentSpaceCastModel I x).injective
      ((hLu v).symm.trans ((hv.symm.trans (hvw.trans hw)).trans (hLu w)))

variable (I)

/-- A Stein manifold is Hausdorff. -/
theorem t2Space [IsSteinManifold I M] : T2Space M :=
  -- Global holomorphic functions are continuous and separate points.
  Set.SeparatesPoints.t2Space (B := {g : C(M, ℂ) | MDifferentiable I 𝓘(ℂ) g}) fun _ _ hxy ↦
    let ⟨f, hf, hfxy⟩ := exists_mdifferentiable_apply_ne (I := I) hxy
    ⟨f, ⟨⟨f, hf.continuous⟩, hf, rfl⟩, hfxy⟩

/-- A compact Stein manifold without boundary is finite. -/
theorem finite_of_compactSpace [IsSteinManifold I M] [I.Boundaryless] [IsManifold I 1 M]
    [CompactSpace M] : Finite M := by
  -- Holomorphic functions on a compact complex manifold without boundary are locally constant,
  -- hence constant on connected components; as they separate points, every connected component,
  -- which is open, is a single point.
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.2 fun x ↦ by
    convert isOpen_connectedComponent (x := x)
    refine (eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun y hy ↦ ?_⟩).symm
    by_contra hne
    obtain ⟨f, hf, hfxy⟩ := exists_mdifferentiable_apply_ne (I := I) hne
    exact hfxy (hf.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      hy mem_connectedComponent)
  exact finite_of_compact_of_discrete

end IsSteinManifold

/-- On a complex manifold modelled on a finite-dimensional complex normed space, Steinness is
equivalent to holomorphic convexity, holomorphic point separation, and the existence at each point
of finitely many global holomorphic functions with jointly injective differential. -/
theorem isSteinManifold_iff_exists_fin_mdifferentiable_injective_mfderiv [FiniteDimensional ℂ E] :
    IsSteinManifold I M ↔
      (∀ K : Set M, IsCompact K → IsCompact (mholomorphicHull I K)) ∧
        (∀ x y : M, x ≠ y → ∃ f : M → ℂ, MDifferentiable I 𝓘(ℂ) f ∧ f x ≠ f y) ∧
        ∀ x : M, ∃ (r : ℕ) (f : Fin r → M → ℂ), (∀ i, MDifferentiable I 𝓘(ℂ) (f i)) ∧
          Injective fun v i ↦ mfderiv I 𝓘(ℂ) (f i) x v :=
  ⟨fun _ ↦ ⟨fun _ ↦ IsSteinManifold.isCompact_mholomorphicHull,
    fun _ _ ↦ IsSteinManifold.exists_mdifferentiable_apply_ne,
    IsSteinManifold.exists_fin_mdifferentiable_injective_mfderiv⟩,
    fun ⟨hconv, hsep, hdiff⟩ ↦
      IsSteinManifold.of_exists_fin_mdifferentiable_injective_mfderiv hconv hsep hdiff⟩

/-- **No compact positive-dimensional complex manifold immerses holomorphically into a Stein
manifold.** Let `M` be a nonempty compact boundaryless `C¹` complex manifold modelled on a
nontrivial complex normed space `E`, and let `Y` be a Stein manifold. Then no map `f : M → Y` has
everywhere injective complex differential, even without assuming properness or injectivity of `f`.
In particular, `M` admits no proper holomorphic embedding into any Stein manifold such as
`Fin N → ℂ`. -/
theorem not_forall_injective_mfderiv_of_compactSpace [Nontrivial E] [I.Boundaryless]
    [IsManifold I 1 M] [CompactSpace M] [Nonempty M]
    {F H' Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace H']
    {J : ModelWithCorners ℂ F H'} [TopologicalSpace Y] [ChartedSpace H' Y] [IsSteinManifold J Y]
    (f : M → Y) : ¬ ∀ x, Injective (mfderiv I J f x) := by
  intro hdf
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hf : MDifferentiable I J f := fun x ↦ mdifferentiableAt_of_mfderiv_injective (hdf x)
  obtain ⟨G, hG, hG_inj⟩ :=
    IsSteinManifold.exists_mdifferentiable_injective_mfderiv (I := J) (f x₀)
  have hconst : G ∘ f =ᶠ[𝓝 x₀] fun _ ↦ G (f x₀) :=
    (IsLocallyConstant.iff_eventually_eq _).1 (hG.comp hf).isLocallyConstant x₀
  have hzero : mfderiv I 𝓘(ℂ, F) (G ∘ f) x₀ = 0 :=
    hconst.mfderiv_eq.trans mfderiv_const
  exact mfderiv_ne_zero_of_injective (injective_mfderiv_comp hG_inj (hdf x₀)) hzero

end TauCeti
