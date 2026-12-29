/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.Analysis.Complex.RiemannSurface.Multisection.Normalization
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Unbranched multisections of a compact Riemann surface

Let `R` be a multisection over a connected Riemann surface `M` with a normalization by compact
connected Riemann surfaces `S_c`, with multiplicities `N_c`, projections `p_c : S_c → M` and maps
`u_c` to the total space, so that `R y = ∑ c, N_c • u_c (p_c⁻¹ y)`. This file measures the
collisions of the points of `R y` by the sum of the squares of their multiplicities,

`∑_{e ∈ R y} (multiplicity of e in R y) = ∑_e (multiplicity of e in R y)²`.

At a general point `y` all the points `u_c s`, `p_c s = y`, are distinct and unramified over `M`,
and the sum is `∑ c, N_c² deg p_c`. It is larger exactly where some `p_c` is ramified or two points
of the components have the same image. So it is constant if and only if the components are
unbranched coverings of `M` whose images neither meet nor cross themselves.

## Main results

* `TauCeti.RiemannSurface.MultisectionNormalization.mult_mul_localMultiplicity_le_count`,
  `TauCeti.RiemannSurface.MultisectionNormalization.count_eq_mult_iff`: the multiplicity in the
  multisection of the image of a point of a component, and when it is that of the component.
* `TauCeti.RiemannSurface.MultisectionNormalization.sum_mult_sq_mul_degree_le`,
  `TauCeti.RiemannSurface.MultisectionNormalization.sum_mult_sq_mul_degree_eq_iff`: the lower bound
  for the sum of the squared multiplicities, and the case of equality.
* `TauCeti.RiemannSurface.MultisectionNormalization.forall_sum_map_count_eq_iff`: the sum of the
  squared multiplicities is constant if and only if every component is a covering of the base and
  distinct points of the components over the same point have distinct images.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

namespace MultisectionNormalization

universe u v w

variable {M : Type u} {E : Type v} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace E]
  {R : M → Multiset E} (𝒩 : MultisectionNormalization.{u, v, w} R)

/-- The points of the components of a normalization over a point of the base. -/
private noncomputable def fiber (y : M) : Finset (Σ c, 𝒩.Surface c) :=
  Finset.univ.sigma fun c ↦ ((𝒩.proj c).finite_fiber y).toFinset

/-- The finset `fiber y` consists of the points of the components over `y`. -/
private theorem mem_fiber {y : M} {s : Σ c, 𝒩.Surface c} :
    s ∈ 𝒩.fiber y ↔ 𝒩.proj s.1 s.2 = y := by
  simp [fiber]

/-- The multisection as a sum over the points of the components. -/
private theorem apply_eq_sum_fiber (y : M) :
    R y = ∑ s ∈ 𝒩.fiber y, (𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2) •
      {𝒩.map s.1 s.2} := by
  rw [𝒩.apply_eq_sum y, fiber, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [fiberMultiset_eq_sum ((𝒩.proj c).finite_fiber y), ← Multiset.coe_mapAddMonoidHom, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_replicate, mul_smul, Multiset.nsmul_singleton]

/-- A point `e` occurs in the multisection with the multiplicities of the points of the components
which map to `e`. -/
private theorem count_eq_sum_fiber [DecidableEq E] (y : M) (e : E) :
    (R y).count e = ∑ s ∈ 𝒩.fiber y with 𝒩.map s.1 s.2 = e,
      𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2 := by
  rw [𝒩.apply_eq_sum_fiber y, Multiset.count_sum', Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Multiset.count_singleton, eq_comm]

/-- The sum of the squared multiplicities, as a sum over the points of the components. -/
private theorem sum_map_count_eq_sum_fiber [DecidableEq E] (y : M) :
    ((R y).map fun e ↦ (R y).count e).sum = ∑ s ∈ 𝒩.fiber y,
      𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2 * (R y).count (𝒩.map s.1 s.2) := by
  conv_lhs => enter [1, 2]; rw [𝒩.apply_eq_sum_fiber y]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.sum_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_nsmul, Multiset.coe_mapAddMonoidHom, Multiset.map_singleton, Multiset.sum_nsmul,
    Multiset.sum_singleton, smul_eq_mul]

/-- A point `s` of a component of multiplicity `N` occurs in the multisection at least `N` times the
local multiplicity at `s` of the projection to the base. -/
theorem mult_mul_localMultiplicity_le_count [DecidableEq E] (c : 𝒩.Component) (s : 𝒩.Surface c) :
    𝒩.mult c * localMultiplicity (𝒩.proj c) s ≤ (R (𝒩.proj c s)).count (𝒩.map c s) := by
  rw [𝒩.count_eq_sum_fiber]
  have hmem : (⟨c, s⟩ : Σ c, 𝒩.Surface c) ∈
      (𝒩.fiber (𝒩.proj c s)).filter fun s' ↦ 𝒩.map s'.1 s'.2 = 𝒩.map c s :=
    Finset.mem_filter.2 ⟨𝒩.mem_fiber.2 rfl, rfl⟩
  exact Finset.single_le_sum (f := fun s : Σ c, 𝒩.Surface c ↦
    𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2) (fun _ _ ↦ Nat.zero_le _) hmem

variable [IsManifold 𝓘(ℂ) 1 M]

/-- The number `∑ c, N_c² deg p_c`, as a sum over the points of the components. -/
private theorem sum_mult_sq_mul_degree_eq_sum_fiber [T2Space M] [PreconnectedSpace M] (y : M) :
    ∑ c, 𝒩.mult c ^ 2 * degree (𝒩.proj c) = ∑ s ∈ 𝒩.fiber y,
      𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2 * 𝒩.mult s.1 := by
  rw [fiber, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← (𝒩.proj c).card_fiberMultiset y, card_fiberMultiset ((𝒩.proj c).finite_fiber y),
    fiberMultiplicitySum_eq_sum ((𝒩.proj c).finite_fiber y), Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- A point `s` of a component of multiplicity `N` occurs exactly `N` times in the multisection if
and only if its projection to the base is unramified at `s` and no other point of the components
over the same point of the base has the same image as `s`. -/
theorem count_eq_mult_iff [DecidableEq E] (c : 𝒩.Component) (s : 𝒩.Surface c) :
    (R (𝒩.proj c s)).count (𝒩.map c s) = 𝒩.mult c ↔ localMultiplicity (𝒩.proj c) s = 1 ∧
      ∀ s' : Σ c, 𝒩.Surface c, 𝒩.proj s'.1 s'.2 = 𝒩.proj c s → 𝒩.map s'.1 s'.2 = 𝒩.map c s →
        s' = ⟨c, s⟩ := by
  classical
  have hmem : (⟨c, s⟩ : Σ c, 𝒩.Surface c) ∈
      (𝒩.fiber (𝒩.proj c s)).filter fun s' ↦ 𝒩.map s'.1 s'.2 = 𝒩.map c s :=
    Finset.mem_filter.2 ⟨𝒩.mem_fiber.2 rfl, rfl⟩
  have hc := 𝒩.mult_pos c
  have hs := localMultiplicity_pos (𝒩.proj c) s
  rw [𝒩.count_eq_sum_fiber, ← Finset.add_sum_erase _ _ hmem]
  constructor
  · intro h
    have h1 : localMultiplicity (𝒩.proj c) s = 1 := by
      by_contra hne
      have : 𝒩.mult c * 2 ≤ 𝒩.mult c * localMultiplicity (𝒩.proj c) s :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only at h
      omega
    refine ⟨h1, fun s' hs' he ↦ by_contra fun hne ↦ ?_⟩
    have h0 : ∑ s ∈ ((𝒩.fiber (𝒩.proj c s)).filter fun s' ↦ 𝒩.map s'.1 s'.2 = 𝒩.map c s).erase
        ⟨c, s⟩, 𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2 = 0 := by
      dsimp only at h
      rw [h1] at h
      omega
    exact (Nat.mul_pos (𝒩.mult_pos s'.1) (localMultiplicity_pos (𝒩.proj s'.1) s'.2)).ne'
      (Finset.sum_eq_zero_iff.1 h0 s' (Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2
        ⟨𝒩.mem_fiber.2 hs', he⟩⟩))
  · rintro ⟨h1, h2⟩
    rw [Finset.sum_eq_zero, add_zero]
    · dsimp only
      rw [h1, mul_one]
    · intro s' hs'
      obtain ⟨hne, hs'⟩ := Finset.mem_erase.1 hs'
      obtain ⟨hs', he⟩ := Finset.mem_filter.1 hs'
      exact (hne (h2 s' (𝒩.mem_fiber.1 hs') he)).elim

/-- The summands over a point of the components in `∑ c, N_c² deg p_c` and in the sum of the squared
multiplicities. -/
private theorem mul_mult_le_mul_count [DecidableEq E] {y : M} {s : Σ c, 𝒩.Surface c}
    (hs : s ∈ 𝒩.fiber y) : 𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2 * 𝒩.mult s.1 ≤
      𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2 * (R y).count (𝒩.map s.1 s.2) := by
  obtain rfl := 𝒩.mem_fiber.1 hs
  exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (localMultiplicity_pos _ _)).trans
    (𝒩.mult_mul_localMultiplicity_le_count s.1 s.2))

variable [T2Space M] [PreconnectedSpace M]

/-- **The sum of the squared multiplicities is smallest at general points.** Over every point of the
base, the sum over the elements of the multisection of their multiplicities, which is the sum
`∑ e, m(e)²` of the squared multiplicities (`Multiset.sum_map_count_self`), is at least
`∑ c, N_c² deg p_c`. -/
theorem sum_mult_sq_mul_degree_le [DecidableEq E] (y : M) :
    ∑ c, 𝒩.mult c ^ 2 * degree (𝒩.proj c) ≤ ((R y).map fun e ↦ (R y).count e).sum := by
  rw [𝒩.sum_mult_sq_mul_degree_eq_sum_fiber y, 𝒩.sum_map_count_eq_sum_fiber y]
  exact Finset.sum_le_sum fun s hs ↦ 𝒩.mul_mult_le_mul_count hs

/-- The bound `TauCeti.RiemannSurface.MultisectionNormalization.sum_mult_sq_mul_degree_le` is an
equality at `y` if and only if `y` is a branch value of none of the components and distinct points
of the components over `y` have distinct images. -/
theorem sum_mult_sq_mul_degree_eq_iff [DecidableEq E] (y : M) :
    ∑ c, 𝒩.mult c ^ 2 * degree (𝒩.proj c) = ((R y).map fun e ↦ (R y).count e).sum ↔
      (∀ c, y ∉ (𝒩.proj c).branchValues) ∧
        InjOn (fun s : Σ c, 𝒩.Surface c ↦ 𝒩.map s.1 s.2) {s | 𝒩.proj s.1 s.2 = y} := by
  have hiff (s : Σ c, 𝒩.Surface c) (hs : 𝒩.proj s.1 s.2 = y) :
      𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2 * 𝒩.mult s.1 =
        𝒩.mult s.1 * localMultiplicity (𝒩.proj s.1) s.2 * (R y).count (𝒩.map s.1 s.2) ↔
      localMultiplicity (𝒩.proj s.1) s.2 = 1 ∧ ∀ s' : Σ c, 𝒩.Surface c, 𝒩.proj s'.1 s'.2 = y →
        𝒩.map s'.1 s'.2 = 𝒩.map s.1 s.2 → s' = s := by
    subst hs
    rw [Nat.mul_right_inj (Nat.mul_pos (𝒩.mult_pos _) (localMultiplicity_pos (𝒩.proj _) _)).ne',
      eq_comm, 𝒩.count_eq_mult_iff s.1 s.2]
  rw [𝒩.sum_mult_sq_mul_degree_eq_sum_fiber y, 𝒩.sum_map_count_eq_sum_fiber y,
    Finset.sum_eq_sum_iff_of_le fun s hs ↦ 𝒩.mul_mult_le_mul_count hs]
  simp only [mem_fiber, FiniteHolomorphicMap.notMem_branchValues_iff]
  refine ⟨fun h ↦ ⟨fun c s hs ↦ ((hiff ⟨c, s⟩ hs).1 (h ⟨c, s⟩ hs)).1, fun s hs s' hs' he ↦
    ((hiff s' hs').1 (h s' hs')).2 s hs he⟩, fun h s hs ↦ (hiff s hs).2
      ⟨h.1 s.1 s.2 hs, fun s' hs' he ↦ h.2 hs' hs he⟩⟩

/-- The sum of the squared multiplicities is `∑ c, N_c² deg p_c` over all but finitely many points
of the base. -/
theorem finite_setOf_sum_mult_sq_mul_degree_ne [DecidableEq E] :
    {y | ∑ c, 𝒩.mult c ^ 2 * degree (𝒩.proj c) ≠
      ((R y).map fun e ↦ (R y).count e).sum}.Finite := by
  refine ((finite_iUnion fun c ↦ (𝒩.proj c).finite_branchValues).union
    (𝒩.finite_setOf_map_eq.image fun s ↦ 𝒩.proj s.1 s.2)).subset fun y hy ↦ ?_
  rw [mem_ofPred_eq, ne_eq, 𝒩.sum_mult_sq_mul_degree_eq_iff, not_and_or] at hy
  refine hy.imp (fun h ↦ ?_) fun h ↦ ?_
  · exact mem_iUnion.2 (by_contra fun h' ↦ h fun c hc ↦ h' ⟨c, hc⟩)
  · simp only [InjOn, not_forall] at h
    obtain ⟨s, hs, s', _, he, hne⟩ := h
    exact ⟨s, ⟨s', Ne.symm hne, he⟩, hs⟩

/-- **Multisections with constant collisions are unbranched.** The sum of the squared multiplicities
of the elements of a multisection does not depend on the point of the base if and only if every
component of the normalization is a covering of the base and distinct points of the components over
the same point of the base have distinct images. -/
theorem forall_sum_map_count_eq_iff [DecidableEq E] :
    (∀ y y', ((R y).map fun e ↦ (R y).count e).sum = ((R y').map fun e ↦ (R y').count e).sum) ↔
      (∀ c, IsCoveringMap (𝒩.proj c)) ∧
        ∀ y, InjOn (fun s : Σ c, 𝒩.Surface c ↦ 𝒩.map s.1 s.2) {s | 𝒩.proj s.1 s.2 = y} := by
  have hcov (c : 𝒩.Component) :
      IsCoveringMap (𝒩.proj c) ↔ ∀ y, y ∉ (𝒩.proj c).branchValues := by
    rw [FiniteHolomorphicMap.isCoveringMap_iff_ramificationDegree_eq_zero,
      ← FiniteHolomorphicMap.branchValues_eq_empty_iff, eq_empty_iff_forall_notMem]
  have : (∀ y y', ((R y).map fun e ↦ (R y).count e).sum =
      ((R y').map fun e ↦ (R y').count e).sum) ↔
      ∀ y, ∑ c, 𝒩.mult c ^ 2 * degree (𝒩.proj c) = ((R y).map fun e ↦ (R y).count e).sum := by
    refine ⟨fun h y ↦ ?_, fun h y y' ↦ (h y).symm.trans (h y')⟩
    have : PerfectSpace M := ChartedSpace.perfectSpace (H := ℂ)
    have : Infinite M := infinite_univ_iff.1 (infinite_of_mem_nhds y Filter.univ_mem)
    obtain ⟨y₀, hy₀⟩ := 𝒩.finite_setOf_sum_mult_sq_mul_degree_ne.exists_notMem
    exact (not_not.1 hy₀).trans (h y₀ y)
  rw [this]
  simp only [𝒩.sum_mult_sq_mul_degree_eq_iff, hcov, forall_and]
  exact and_congr_left fun _ ↦ forall_comm
end MultisectionNormalization

end TauCeti.RiemannSurface
