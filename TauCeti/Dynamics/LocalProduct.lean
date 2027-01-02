/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Dynamics.Expansive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Normed.Field.ProdMap
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Hyperbolic local product structure for homeomorphisms

For a map `f` of a pseudometric space, the *local stable set* `W^s_δ(x)`
(`TauCeti.localStableSet f x δ`) consists of the points whose forward orbit stays within `δ` of
that of `x`. For a homeomorphism `f`, the *local unstable set* `W^u_δ(x)`
(`Homeomorph.localUnstableSet f x δ`) is the local stable set of `f⁻¹`.

A homeomorphism has *hyperbolic local product structure*
(`Homeomorph.HasHyperbolicLocalProductStructure`) when it satisfies Bowen's axioms (A2) and (A3):

* (A2) for every `δ > 0` there is `e > 0` such that `W^s_δ(x) ∩ W^u_δ(z)` is nonempty whenever
  `dist x z < e`;
* (A3) at some scale `δ*`, the local stable sets contract exponentially in forward time and the
  local unstable sets in backward time: there are `0 < ρ < 1` and `c ≥ 1` with
  `dist (f^[n] x) (f^[n] y) ≤ c * ρ ^ n * dist x y` for `y ∈ W^s_{δ*}(x)`, and the same for `f⁻¹`
  on `W^u_{δ*}(x)`.

These are the abstract axioms through which uniform hyperbolicity enters Bowen's uniqueness theory
of equilibrium states: they hold for a diffeomorphism restricted to a locally maximal hyperbolic
set, and the dynamical consequences of hyperbolicity used by that theory are derived from them
alone. The first of these consequences, expansivity, is proved here.

## Main results

* `Homeomorph.HasHyperbolicLocalProductStructure.exists_isExpansive`: a homeomorphism with
  hyperbolic local product structure is expansive. More precisely,
  `Homeomorph.isExpansive_toEquiv_of_contraction` makes it expansive with the scale `δ*` of (A3)
  as constant.
* `existsUnique_mem_localStableSet_inter_localUnstableSet`, in the namespace
  `Homeomorph.HasHyperbolicLocalProductStructure`: at small scales `δ`, the intersection
  `W^s_δ(x) ∩ W^u_δ(z)` of close points is a single point, the bracket `[x, z]`;
  `TauCeti.IsExpansive.apply_eq_of_mem_localStableSet_inter_localUnstableSet` states that
  `f [x, z] = [f x, f z]` at scales `δ` with `4 δ` at most an expansivity constant, whenever
  `f x` and `f z` are `δ`-close and both brackets are defined.
* `Homeomorph.HasHyperbolicLocalProductStructure.symm` and `.pow`: the structure passes to `f⁻¹`,
  with the roles of the stable and unstable sets exchanged, and to the powers `f ^ k`, `k ≥ 1`, of
  a homeomorphism that is uniformly continuous in both directions.
* `Homeomorph.HasHyperbolicLocalProductStructure.of_conjugacy`: the structure is invariant under
  conjugacy by a homeomorphism that is Lipschitz in both directions. In particular it depends on
  the metric only up to bi-Lipschitz equivalence.
* `Homeomorph.hasHyperbolicLocalProductStructure_prodCongr_mulLeft₀`: the linear saddle
  `(u, v) ↦ (a u, b v)` of `ℝ × ℝ` with `|b| < 1 < |a|` has hyperbolic local product structure,
  while `Isometry.not_hasHyperbolicLocalProductStructure`: no isometry of a space with a
  non-isolated point has it.
* `Homeomorph.hasHyperbolicLocalProductStructure_of_discreteUniformity`: every homeomorphism of a
  uniformly discrete pseudometric space, in particular of a finite metric space, has hyperbolic
  local product structure.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, §§1–2: the local stable and unstable sets, the axioms (A2) and (A3), and
  Lemma 2.3 on expansivity.
-/

public section

open Function Set Filter
open scoped Topology NNReal

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The local stable set `W^s_δ(x)` of a map `f`: the points `y` whose forward orbit stays within
distance `δ` of that of `x`, `dist (f^[n] x) (f^[n] y) ≤ δ` for every `n : ℕ`. -/
def localStableSet (f : X → X) (x : X) (δ : ℝ) : Set X :=
  {y | ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ δ}

section LocalStableSet

variable {f : X → X} {x y : X} {δ ε : ℝ}

@[simp]
theorem mem_localStableSet_iff :
    y ∈ localStableSet f x δ ↔ ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ δ := Iff.rfl

theorem mem_localStableSet_comm : y ∈ localStableSet f x δ ↔ x ∈ localStableSet f y δ := by
  simp only [mem_localStableSet_iff, dist_comm]

theorem mem_localStableSet_self (hδ : 0 ≤ δ) : x ∈ localStableSet f x δ := by
  simp [hδ]

theorem localStableSet_mono (h : δ ≤ ε) : localStableSet f x δ ⊆ localStableSet f x ε :=
  fun _ hy n ↦ (hy n).trans h

theorem dist_le_of_mem_localStableSet (hy : y ∈ localStableSet f x δ) : dist x y ≤ δ :=
  hy 0

/-- The local stable set is carried into itself by the map. -/
theorem apply_mem_localStableSet (hy : y ∈ localStableSet f x δ) :
    f y ∈ localStableSet f (f x) δ := fun n ↦ by
  simpa only [← iterate_succ_apply] using hy (n + 1)

/-- A local stable set of `f` lies in the local stable set of each iterate `f^[k]` of the same
radius. -/
theorem localStableSet_subset_iterate (k : ℕ) :
    localStableSet f x δ ⊆ localStableSet f^[k] x δ := fun _ hy n ↦ by
  simpa only [← iterate_mul] using hy (k * n)

/-- Conversely, for a uniformly continuous map `f` and `k ≥ 1`, the local stable sets of `f^[k]`
of some positive radius lie in the local stable sets of `f` of a given radius `ε > 0`. -/
theorem exists_localStableSet_iterate_subset (hf : UniformContinuous f) {k : ℕ} (hk : 0 < k)
    (hε : 0 < ε) : ∃ δ > 0, ∀ x, localStableSet f^[k] x δ ⊆ localStableSet f x ε := by
  have hF : UniformContinuous fun a (j : Fin k) ↦ f^[j] a :=
    uniformContinuous_pi.2 fun j ↦ UniformContinuous.iterate f j hf
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.1 hF ε hε
  refine ⟨η / 2, half_pos hη, fun x y hy n ↦ ?_⟩
  have hj := (dist_le_pi_dist _ _ ⟨n % k, Nat.mod_lt n hk⟩).trans
    (hηε ((hy (n / k)).trans_lt (half_lt_self hη))).le
  rwa [← iterate_mul, ← iterate_add_apply, ← iterate_add_apply, Nat.mod_add_div] at hj

end LocalStableSet

end TauCeti

namespace Function.Semiconj

open TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
  {h : X → Y}

/-- A `K`-Lipschitz semiconjugacy from `f` to `g` maps the local stable sets of `f` of radius `δ`
into the local stable sets of `g` of radius `K * δ`. -/
theorem mapsTo_localStableSet (hh : Semiconj h f g) {K : ℝ≥0} (hK : LipschitzWith K h) (x : X)
    (δ : ℝ) : MapsTo h (localStableSet f x δ) (localStableSet g (h x) (K * δ)) := fun y hy n ↦ by
  rw [← (hh.iterate_right n).eq, ← (hh.iterate_right n).eq]
  exact (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hy n) K.coe_nonneg)

end Function.Semiconj

namespace Homeomorph

open TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The local unstable set `W^u_δ(x)` of a homeomorphism `f`: the points `y` whose backward orbit
stays within distance `δ` of that of `x`; it is the local stable set of `f.symm`. -/
def localUnstableSet (f : X ≃ₜ X) (x : X) (δ : ℝ) : Set X :=
  localStableSet f.symm x δ

section LocalUnstableSet

variable {f : X ≃ₜ X} {x y z : X} {δ ε : ℝ}

@[simp]
theorem mem_localUnstableSet_iff :
    y ∈ f.localUnstableSet x δ ↔ ∀ n : ℕ, dist (f.symm^[n] x) (f.symm^[n] y) ≤ δ := Iff.rfl

@[simp]
theorem localStableSet_symm : localStableSet f.symm x δ = f.localUnstableSet x δ := by
  rw [localUnstableSet]

@[simp]
theorem localUnstableSet_symm : f.symm.localUnstableSet x δ = localStableSet f x δ := by
  rw [localUnstableSet, symm_symm]

theorem mem_localUnstableSet_comm : y ∈ f.localUnstableSet x δ ↔ x ∈ f.localUnstableSet y δ :=
  mem_localStableSet_comm

theorem mem_localUnstableSet_self (hδ : 0 ≤ δ) : x ∈ f.localUnstableSet x δ :=
  mem_localStableSet_self hδ

theorem localUnstableSet_mono (h : δ ≤ ε) : f.localUnstableSet x δ ⊆ f.localUnstableSet x ε :=
  localStableSet_mono h

theorem dist_le_of_mem_localUnstableSet (hy : y ∈ f.localUnstableSet x δ) : dist x y ≤ δ :=
  hy 0

/-- The local unstable set is carried into itself by the inverse map. -/
theorem symm_apply_mem_localUnstableSet (hy : y ∈ f.localUnstableSet x δ) :
    f.symm y ∈ f.localUnstableSet (f.symm x) δ :=
  apply_mem_localStableSet hy

/-- The map `f` carries a point of `W^u_δ(x)` into `W^u_δ(f x)` as soon as the two images are
`δ`-close, the only new time constraint. -/
theorem apply_mem_localUnstableSet (hy : y ∈ f.localUnstableSet x δ)
    (h : dist (f x) (f y) ≤ δ) : f y ∈ f.localUnstableSet (f x) δ := by
  refine mem_localUnstableSet_iff.2 fun n ↦ ?_
  cases n with
  | zero => simpa using h
  | succ n => simpa only [iterate_succ_apply, symm_apply_apply] using hy n

/-- The inverse map carries a point of `W^s_δ(x)` into `W^s_δ(f⁻¹ x)` as soon as the two images
are `δ`-close. -/
theorem symm_apply_mem_localStableSet (hy : y ∈ localStableSet f x δ)
    (h : dist (f.symm x) (f.symm y) ≤ δ) : f.symm y ∈ localStableSet f (f.symm x) δ := by
  simpa using f.symm.apply_mem_localUnstableSet (by simpa using hy) h

/-- The local unstable sets of a power `f ^ k` are the local stable sets of the iterate
`f.symm^[k]` of the inverse. -/
@[simp]
theorem localUnstableSet_pow (k : ℕ) :
    (f ^ k).localUnstableSet x δ = localStableSet f.symm^[k] x δ := by
  rw [localUnstableSet, coe_pow_symm]

/-- A point lies in both the local stable and the local unstable set of `x` of radius `δ` exactly
when its orbit stays within `δ` of that of `x` at every integer time. -/
theorem mem_localStableSet_inter_localUnstableSet_iff :
    y ∈ localStableSet f x δ ∩ f.localUnstableSet x δ ↔
      ∀ n : ℤ, dist ((f ^ n) x) ((f ^ n) y) ≤ δ := by
  refine ⟨fun ⟨hs, hu⟩ n ↦ ?_, fun h ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
  · obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa only [zpow_natCast, coe_pow] using hs n
    · simpa only [coe_zpow_neg_natCast] using hu n
  · simpa only [zpow_natCast, coe_pow] using h n
  · simpa only [coe_zpow_neg_natCast] using h (-n)

end LocalUnstableSet

/-- A homeomorphism `f` has hyperbolic local product structure when it satisfies Bowen's axioms
(A2) and (A3): close points `x` and `z` have local stable and unstable sets `W^s_δ(x)` and
`W^u_δ(z)` that meet, at every scale `δ > 0`, and at some scale the local stable sets contract
exponentially in forward time and the local unstable sets in backward time. -/
structure HasHyperbolicLocalProductStructure (f : X ≃ₜ X) : Prop where
  /-- (A2): at every scale `δ > 0`, close points have intersecting local stable and unstable
  sets. -/
  inter_nonempty : ∀ δ > (0 : ℝ), ∃ e > (0 : ℝ), ∀ ⦃x z : X⦄, dist x z < e →
    (localStableSet f x δ ∩ f.localUnstableSet z δ).Nonempty
  /-- (A3): at some scale `δ*`, the local stable sets contract exponentially in forward time and
  the local unstable sets in backward time, at rate `c * ρ ^ n` with `0 < ρ < 1` and `c ≥ 1`. -/
  contraction : ∃ δ > (0 : ℝ), ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ c ≥ (1 : ℝ),
    (∀ ⦃x y : X⦄, y ∈ localStableSet f x δ →
      ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ c * ρ ^ n * dist x y) ∧
    (∀ ⦃x y : X⦄, y ∈ f.localUnstableSet x δ →
      ∀ n : ℕ, dist (f.symm^[n] x) (f.symm^[n] y) ≤ c * ρ ^ n * dist x y)

namespace HasHyperbolicLocalProductStructure

variable {f : X ≃ₜ X}

/-- The inverse of a homeomorphism with hyperbolic local product structure has it, with the roles
of the local stable and unstable sets exchanged. -/
protected theorem symm (hf : f.HasHyperbolicLocalProductStructure) :
    f.symm.HasHyperbolicLocalProductStructure where
  inter_nonempty δ hδ := by
    obtain ⟨e, he, h⟩ := hf.inter_nonempty δ hδ
    refine ⟨e, he, fun x z hxz ↦ ?_⟩
    obtain ⟨w, hw⟩ := h (by rwa [dist_comm] : dist z x < e)
    exact ⟨w, by simpa using hw.2, by simpa using hw.1⟩
  contraction := by
    obtain ⟨δ, hδ, ρ, hρ, c, hc, hs, hu⟩ := hf.contraction
    exact ⟨δ, hδ, ρ, hρ, c, hc, hu, by simpa using hs⟩

/-- Powers `f ^ k`, `k ≥ 1`, of a homeomorphism with hyperbolic local product structure that is
uniformly continuous in both directions have hyperbolic local product structure. The local
stable sets of `f ^ k` at a small scale lie in those of `f`, so they contract at rate `ρ ^ k`. -/
protected theorem pow (hf : f.HasHyperbolicLocalProductStructure) (hu : UniformContinuous f)
    (hu' : UniformContinuous f.symm) {k : ℕ} (hk : 0 < k) :
    (f ^ k).HasHyperbolicLocalProductStructure := by
  refine ⟨fun δ hδ ↦ ?_, ?_⟩
  · obtain ⟨e, he, h⟩ := hf.inter_nonempty δ hδ
    refine ⟨e, he, fun x z hxz ↦ ?_⟩
    obtain ⟨w, hws, hwu⟩ := h hxz
    rw [coe_pow, localUnstableSet_pow]
    exact ⟨w, localStableSet_subset_iterate k hws, localStableSet_subset_iterate k hwu⟩
  · obtain ⟨δ, hδ, ρ, ⟨hρ₀, hρ₁⟩, c, hc, hs, hun⟩ := hf.contraction
    obtain ⟨δ₁, hδ₁, h₁⟩ := exists_localStableSet_iterate_subset hu hk hδ
    obtain ⟨δ₂, hδ₂, h₂⟩ := exists_localStableSet_iterate_subset hu' hk hδ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ρ ^ k, ⟨pow_pos hρ₀ k, pow_lt_one₀ hρ₀.le hρ₁ hk.ne'⟩, c,
      hc, fun x y hy n ↦ ?_, fun x y hy n ↦ ?_⟩
    · rw [coe_pow] at hy ⊢
      rw [← iterate_mul, ← pow_mul]
      exact hs (h₁ x (localStableSet_mono (min_le_left _ _) hy)) (k * n)
    · rw [localUnstableSet_pow] at hy
      rw [coe_pow_symm, ← iterate_mul, ← pow_mul]
      exact hun (h₂ x (localStableSet_mono (min_le_right _ _) hy)) (k * n)

/-- The forward contraction estimate on local stable sets passes along a bi-Lipschitz
conjugacy `φ`, with inverse `ψ`, at a smaller scale and with a larger constant. -/
private theorem contraction_of_semiconj {f : X → X} {g : Y → Y} {φ : X → Y} {ψ : Y → X}
    (hφ : Semiconj φ f g) (hψ : Semiconj ψ g f) (hφψ : LeftInverse φ ψ) {K K' : ℝ≥0}
    (hK : LipschitzWith K φ) (hK' : LipschitzWith K' ψ) (hK'₀ : (0 : ℝ) < K') {δ ρ c : ℝ}
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (hcon : ∀ ⦃x y : X⦄, y ∈ localStableSet f x δ →
      ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ c * ρ ^ n * dist x y)
    ⦃x y : Y⦄ (hy : y ∈ localStableSet g x (δ / K')) (n : ℕ) :
    dist (g^[n] x) (g^[n] y) ≤ K * c * K' * ρ ^ n * dist x y := by
  have hy' : ψ y ∈ localStableSet f (ψ x) δ := by
    simpa only [mul_div_cancel₀ δ hK'₀.ne'] using hψ.mapsTo_localStableSet hK' x _ hy
  calc dist (g^[n] x) (g^[n] y) = dist (φ (f^[n] (ψ x))) (φ (f^[n] (ψ y))) := by
        rw [(hφ.iterate_right n).eq, (hφ.iterate_right n).eq, hφψ x, hφψ y]
    _ ≤ K * dist (f^[n] (ψ x)) (f^[n] (ψ y)) := hK.dist_le_mul _ _
    _ ≤ K * (c * ρ ^ n * (K' * dist x y)) := by
        gcongr
        exact (hcon hy' n).trans (by gcongr; exact hK'.dist_le_mul x y)
    _ = K * c * K' * ρ ^ n * dist x y := by ring

/-- Hyperbolic local product structure is invariant under conjugacy by a homeomorphism `h` that
is Lipschitz in both directions; only the constants `e`, `δ*` and `c` change. Applied to the
identity map between two bi-Lipschitz equivalent metrics, this says that the structure depends on
the metric only up to bi-Lipschitz equivalence. -/
theorem of_conjugacy (hf : f.HasHyperbolicLocalProductStructure) {g : Y ≃ₜ Y} (h : X ≃ₜ Y)
    (hfg : Semiconj h f g) {K K' : ℝ≥0} (hK : LipschitzWith K h)
    (hK' : LipschitzWith K' h.symm) : g.HasHyperbolicLocalProductStructure := by
  have hgf : Semiconj h.symm g f := hfg.inverse_left h.symm_apply_apply h.apply_symm_apply
  have hfg' : Semiconj h f.symm g.symm :=
    hfg.inverses_right f.apply_symm_apply g.symm_apply_apply
  have hgf' : Semiconj h.symm g.symm f.symm :=
    hfg'.inverse_left h.symm_apply_apply h.apply_symm_apply
  have hinv : LeftInverse h h.symm := h.apply_symm_apply
  -- enlarge the Lipschitz constants to positive ones, so that the scales can be divided by them
  obtain ⟨L, hL, hLh⟩ : ∃ L : ℝ≥0, (0 : ℝ) < L ∧ LipschitzWith L h :=
    ⟨K + 1, by positivity, hK.weaken le_self_add⟩
  obtain ⟨L', hL', hLh'⟩ : ∃ L' : ℝ≥0, (0 : ℝ) < L' ∧ LipschitzWith L' h.symm :=
    ⟨K' + 1, by positivity, hK'.weaken le_self_add⟩
  refine ⟨fun δ hδ ↦ ?_, ?_⟩
  · obtain ⟨e, he, hprod⟩ := hf.inter_nonempty (δ / L) (div_pos hδ hL)
    refine ⟨e / L', div_pos he hL', fun x z hxz ↦ ?_⟩
    obtain ⟨w, hws, hwu⟩ :=
      hprod ((hLh'.dist_le_mul x z).trans_lt ((lt_div_iff₀' hL').1 hxz))
    have hLδ : (L : ℝ) * (δ / L) = δ := mul_div_cancel₀ δ hL.ne'
    refine ⟨h w, ?_, ?_⟩
    · simpa only [hinv x, hLδ] using hfg.mapsTo_localStableSet hLh (h.symm x) _ hws
    · simpa only [hinv z, hLδ, localStableSet_symm] using
        hfg'.mapsTo_localStableSet hLh (h.symm z) _ hwu
  · obtain ⟨δ, hδ, ρ, ⟨hρ₀, hρ₁⟩, c, hc, hs, hun⟩ := hf.contraction
    have hc₀ : 0 ≤ c := by linarith
    refine ⟨δ / L', div_pos hδ hL', ρ, ⟨hρ₀, hρ₁⟩, max 1 (L * c * L'), le_max_left _ _,
      fun x y hy n ↦ ?_, fun x y hy n ↦ ?_⟩
    · exact (contraction_of_semiconj hfg hgf hinv hLh hLh' hL' hρ₀.le hc₀ hs hy n).trans
        (by gcongr; exact le_max_right _ _)
    · exact (contraction_of_semiconj hfg' hgf' hinv hLh hLh' hL' hρ₀.le hc₀ hun hy n).trans
        (by gcongr; exact le_max_right _ _)

end HasHyperbolicLocalProductStructure

/-- A homeomorphism has hyperbolic local product structure exactly when its inverse has. -/
@[simp]
theorem hasHyperbolicLocalProductStructure_symm_iff {f : X ≃ₜ X} :
    f.symm.HasHyperbolicLocalProductStructure ↔ f.HasHyperbolicLocalProductStructure :=
  ⟨fun h ↦ by simpa using h.symm, .symm⟩

end Homeomorph

namespace TauCeti

open Homeomorph

variable {X : Type*} [MetricSpace X] {f : X ≃ₜ X} {x y z w w' : X} {δ ε : ℝ}

/-- For a homeomorphism `f` that is expansive with constant `ε`, the intersection
`W^s_δ(a) ∩ W^u_η(b)` has at most one point when `2 δ ≤ ε` and `2 η ≤ ε`: two of its points stay
within `ε` of each other at all integer times. -/
theorem IsExpansive.subsingleton_localStableSet_inter_localUnstableSet
    (h : IsExpansive f.toEquiv ε) {η : ℝ} (hδ : 2 * δ ≤ ε) (hη : 2 * η ≤ ε) (a b : X) :
    (localStableSet f a δ ∩ f.localUnstableSet b η).Subsingleton := by
  rintro w ⟨hws, hwu⟩ w' ⟨hw's, hw'u⟩
  refine h.eq_of_forall_dist_le fun n ↦ ?_
  rw [← coe_zpow]
  refine mem_localStableSet_inter_localUnstableSet_iff.1 ⟨fun m ↦ ?_, fun m ↦ ?_⟩ n
  · linarith [dist_triangle_left (f^[m] w) (f^[m] w') (f^[m] a), hws m, hw's m]
  · linarith [dist_triangle_left (f.symm^[m] w) (f.symm^[m] w') (f.symm^[m] b), hwu m, hw'u m]

/-- The intersections of local stable and unstable sets are carried to each other by an expansive
homeomorphism `f`: if `w ∈ W^s_δ(x) ∩ W^u_δ(z)` and `w' ∈ W^s_δ(f x) ∩ W^u_δ(f z)`, where
`f x` and `f z` are `δ`-close and `4 δ` is at most an expansivity constant, then `f w = w'`. In
terms of the bracket, `f [x, z] = [f x, f z]`. -/
theorem IsExpansive.apply_eq_of_mem_localStableSet_inter_localUnstableSet
    (h : IsExpansive f.toEquiv ε) (hδ : 4 * δ ≤ ε) (hxz : dist (f x) (f z) ≤ δ)
    (hw : w ∈ localStableSet f x δ ∩ f.localUnstableSet z δ)
    (hw' : w' ∈ localStableSet f (f x) δ ∩ f.localUnstableSet (f z) δ) : f w = w' := by
  have hδ₀ : 0 ≤ δ := dist_nonneg.trans hxz
  have hfw : dist (f z) (f w) ≤ 2 * δ := by
    have := dist_le_of_mem_localStableSet (apply_mem_localStableSet hw.1)
    linarith [dist_triangle_left (f z) (f w) (f x), dist_comm (f x) (f z)]
  refine h.subsingleton_localStableSet_inter_localUnstableSet (η := 2 * δ) (by linarith)
    (by linarith) (f x) (f z) ⟨apply_mem_localStableSet hw.1, ?_⟩
    ⟨hw'.1, localUnstableSet_mono (by linarith) hw'.2⟩
  exact apply_mem_localUnstableSet (localUnstableSet_mono (by linarith) hw.2) hfw

end TauCeti

namespace Homeomorph

open TauCeti

variable {X : Type*} [MetricSpace X] {f : X ≃ₜ X}

/-- Under an exponential contraction of the local unstable sets of radius `δ` in backward time,
a point whose orbit stays within `δ` of that of `x` at all integer times is `x`: its forward
iterates stay in the local unstable sets along the orbit of `x`, and pulling them back contracts
their distance to `0`. -/
private theorem eq_of_mem_localStableSet_inter_localUnstableSet {δ ρ c : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ < 1) (hc : 0 ≤ c)
    (hcon : ∀ ⦃x y : X⦄, y ∈ f.localUnstableSet x δ →
      ∀ n : ℕ, dist (f.symm^[n] x) (f.symm^[n] y) ≤ c * ρ ^ n * dist x y)
    {x y : X} (hy : y ∈ localStableSet f x δ ∩ f.localUnstableSet x δ) : x = y := by
  have hmem (m : ℕ) : f^[m] y ∈ f.localUnstableSet (f^[m] x) δ := by
    induction m with
    | zero => exact hy.2
    | succ m ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact apply_mem_localUnstableSet ih (by simpa only [iterate_succ_apply'] using hy.1 (m + 1))
  have hle (m : ℕ) : dist x y ≤ c * ρ ^ m * δ := by
    have hinv : LeftInverse f.symm^[m] f^[m] := (LeftInverse.iterate f.symm_apply_apply m)
    calc dist x y = dist (f.symm^[m] (f^[m] x)) (f.symm^[m] (f^[m] y)) := by rw [hinv, hinv]
      _ ≤ c * ρ ^ m * dist (f^[m] x) (f^[m] y) := hcon (hmem m) m
      _ ≤ c * ρ ^ m * δ := by gcongr; exact hy.1 m
  have hlim : Tendsto (fun m : ℕ ↦ c * ρ ^ m * δ) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).const_mul c).mul_const δ
  exact dist_le_zero.1 (ge_of_tendsto' hlim hle)

/-- A homeomorphism whose local unstable sets of radius `δ` contract exponentially in backward
time is expansive with constant `δ`. Applied to the backward estimate of the contraction axiom
(A3), a homeomorphism with hyperbolic local product structure is expansive with the (A3) scale `δ*`
as constant. -/
theorem isExpansive_toEquiv_of_contraction {δ ρ c : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hc : 0 ≤ c)
    (hcon : ∀ ⦃x y : X⦄, y ∈ f.localUnstableSet x δ →
      ∀ n : ℕ, dist (f.symm^[n] x) (f.symm^[n] y) ≤ c * ρ ^ n * dist x y) :
    IsExpansive f.toEquiv δ := by
  refine isExpansive_toEquiv_iff.2 fun x y hxy ↦ ?_
  by_contra! h
  exact hxy (eq_of_mem_localStableSet_inter_localUnstableSet hρ₀ hρ₁ hc hcon
    (mem_localStableSet_inter_localUnstableSet_iff.2 h))

end Homeomorph

namespace Homeomorph.HasHyperbolicLocalProductStructure

open TauCeti

variable {X : Type*} [MetricSpace X] {f : X ≃ₜ X}

/-- A homeomorphism with hyperbolic local product structure is expansive: for some `δ > 0`, two
points whose orbits stay `δ`-close at all integer times coincide. The constant can be taken to be
the scale of the contraction axiom (A3), see `Homeomorph.isExpansive_toEquiv_of_contraction`. -/
theorem exists_isExpansive (hf : f.HasHyperbolicLocalProductStructure) :
    ∃ δ > 0, IsExpansive f.toEquiv δ := by
  obtain ⟨δ, hδ, ρ, ⟨hρ₀, hρ₁⟩, c, hc, -, hu⟩ := hf.contraction
  exact ⟨δ, hδ, isExpansive_toEquiv_of_contraction hρ₀.le hρ₁ (by linarith) hu⟩

/-- At every sufficiently small scale `δ`, close points `x` and `z` have local stable and unstable
sets `W^s_δ(x)` and `W^u_δ(z)` meeting in exactly one point, the bracket `[x, z]`. -/
theorem existsUnique_mem_localStableSet_inter_localUnstableSet
    (hf : f.HasHyperbolicLocalProductStructure) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∃ e > (0 : ℝ), ∀ ⦃x z : X⦄, dist x z < e →
      ∃! w, w ∈ localStableSet f x δ ∩ f.localUnstableSet z δ := by
  obtain ⟨ε, hε, hexp⟩ := hf.exists_isExpansive
  refine ⟨ε / 2, half_pos hε, fun δ hδ ↦ ?_⟩
  obtain ⟨e, he, hprod⟩ := hf.inter_nonempty δ hδ.1
  refine ⟨e, he, fun x z hxz ↦ ?_⟩
  obtain ⟨w, hw⟩ := hprod hxz
  exact ⟨w, hw, fun w' hw' ↦ hexp.subsingleton_localStableSet_inter_localUnstableSet
    (by linarith [hδ.2]) (by linarith [hδ.2]) x z hw' hw⟩

end Homeomorph.HasHyperbolicLocalProductStructure

namespace Isometry

variable {X : Type*} [MetricSpace X]

/-- An isometry of a space with a non-isolated point has no hyperbolic local product structure:
it would be expansive, and isometries of such spaces are not. -/
theorem not_hasHyperbolicLocalProductStructure {f : X ≃ₜ X} (hf : Isometry f) {x : X}
    (hx : (𝓝[≠] x).NeBot) : ¬ f.HasHyperbolicLocalProductStructure := fun h ↦ by
  obtain ⟨δ, hδ, hexp⟩ := h.exists_isExpansive
  exact Isometry.not_isExpansive (T := f.toEquiv) (by simpa using hf) hx hδ hexp

end Isometry

namespace Homeomorph

open TauCeti

section DiscreteUniformity

variable {X : Type*} [PseudoMetricSpace X] [DiscreteUniformity X]

/-- Every homeomorphism of a uniformly discrete pseudometric space has hyperbolic local product
structure: below a distance under which any two points are equal, the local stable and unstable
sets are singletons. Finite metric spaces are covered by instance. -/
theorem hasHyperbolicLocalProductStructure_of_discreteUniformity (f : X ≃ₜ X) :
    f.HasHyperbolicLocalProductStructure := by
  obtain ⟨r, hr, heq⟩ := Metric.mem_uniformity_dist.1 (DiscreteUniformity.relId_mem_uniformity X)
  refine ⟨fun δ hδ ↦ ⟨r, hr, fun x z hxz ↦ ?_⟩, ⟨r / 2, half_pos hr, 1 / 2,
    ⟨by norm_num, by norm_num⟩, 1, le_rfl, fun x y hy n ↦ ?_, fun x y hy n ↦ ?_⟩⟩
  · obtain rfl : x = z := heq hxz
    exact ⟨x, mem_localStableSet_self hδ.le, mem_localUnstableSet_self hδ.le⟩
  · obtain rfl : x = y := heq ((dist_le_of_mem_localStableSet hy).trans_lt (half_lt_self hr))
    simp
  · obtain rfl : x = y := heq ((dist_le_of_mem_localUnstableSet hy).trans_lt (half_lt_self hr))
    simp

end DiscreteUniformity

/-- On the local stable sets of `(u, v) ↦ (α u, β v)` with `1 < |α|`, the first coordinate is
constant. -/
private theorem fst_eq_of_mem_localStableSet_map_mul_left {α β δ : ℝ} (hα : 1 < |α|)
    {p q : ℝ × ℝ} (hq : q ∈ localStableSet (Prod.map (α * ·) (β * ·)) p δ) :
    dist p.1 q.1 = 0 :=
  eq_zero_of_forall_pow_mul_le (Real.norm_eq_abs α ▸ hα) dist_nonneg fun n ↦
    (le_max_left _ _).trans ((dist_iterate_prodMap_mul_left α β n p q).symm.trans_le (hq n))

/-- On the local stable sets of `(u, v) ↦ (α u, β v)` with `1 < |β|`, the second coordinate is
constant. -/
private theorem snd_eq_of_mem_localStableSet_map_mul_left {α β δ : ℝ} (hβ : 1 < |β|)
    {p q : ℝ × ℝ} (hq : q ∈ localStableSet (Prod.map (α * ·) (β * ·)) p δ) :
    dist p.2 q.2 = 0 :=
  eq_zero_of_forall_pow_mul_le (Real.norm_eq_abs β ▸ hβ) dist_nonneg fun n ↦
    (le_max_right _ _).trans ((dist_iterate_prodMap_mul_left α β n p q).symm.trans_le (hq n))

/-- The linear saddle `(u, v) ↦ (a u, b v)` of `ℝ × ℝ`, with `|b| < 1 < |a|`, has hyperbolic
local product structure for the maximum distance: its local stable sets are vertical segments, its
local unstable sets horizontal segments, and they contract at the rate `max |b| |a|⁻¹`. -/
theorem hasHyperbolicLocalProductStructure_prodCongr_mulLeft₀ {a b : ℝ} (ha : 1 < |a|)
    (hb₀ : b ≠ 0) (hb : |b| < 1) :
    ((Homeomorph.mulLeft₀ a (abs_pos.1 (one_pos.trans ha))).prodCongr
      (Homeomorph.mulLeft₀ b hb₀)).HasHyperbolicLocalProductStructure := by
  have ha₀ : a ≠ 0 := abs_pos.1 (one_pos.trans ha)
  set F := (Homeomorph.mulLeft₀ a ha₀).prodCongr (Homeomorph.mulLeft₀ b hb₀)
  have hF : ⇑F = Prod.map (a * ·) (b * ·) := by
    rw [coe_prodCongr, coe_mulLeft₀, coe_mulLeft₀]
  have hs (x : ℝ × ℝ) (δ : ℝ) :
      localStableSet F x δ = localStableSet (Prod.map (a * ·) (b * ·)) x δ := by
    rw [hF]
  have hFs : ⇑F.symm = Prod.map (a⁻¹ * ·) (b⁻¹ * ·) := by
    rw [prodCongr_symm, coe_prodCongr, mulLeft₀_symm_apply, mulLeft₀_symm_apply]
  have hu (x : ℝ × ℝ) (δ : ℝ) :
      F.localUnstableSet x δ = localStableSet (Prod.map (a⁻¹ * ·) (b⁻¹ * ·)) x δ := by
    rw [← localStableSet_symm, hFs]
  have ha' : |a⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ ha
  have hb' : 1 < |b⁻¹| := by
    rw [abs_inv]
    exact one_lt_inv_iff₀.2 ⟨abs_pos.2 hb₀, hb⟩
  have hρ₀ : 0 < max |b| |a⁻¹| := lt_max_of_lt_right (abs_pos.2 (inv_ne_zero ha₀))
  have hpz (p z : ℝ × ℝ) : dist p.1 z.1 ≤ dist p z ∧ dist p.2 z.2 ≤ dist p z := by
    rw [Prod.dist_eq]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  refine ⟨fun δ hδ ↦ ⟨δ, hδ, fun p z hpz' ↦ ⟨(p.1, z.2), ?_, ?_⟩⟩, ⟨1, one_pos, max |b| |a⁻¹|,
    ⟨hρ₀, max_lt hb ha'⟩, 1, le_rfl, fun p q hq n ↦ ?_, fun p q hq n ↦ ?_⟩⟩
  · rw [hs]
    refine mem_localStableSet_iff.2 fun n ↦ ?_
    rw [dist_iterate_prodMap_mul_left, dist_self, mul_zero, Real.norm_eq_abs]
    exact max_le hδ.le ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (abs_nonneg _)
      hb.le)).trans ((hpz p z).2.trans hpz'.le))
  · rw [hu]
    refine mem_localStableSet_iff.2 fun n ↦ ?_
    rw [dist_iterate_prodMap_mul_left, dist_self, mul_zero, dist_comm, Real.norm_eq_abs]
    exact max_le ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ (abs_nonneg _)
      ha'.le)).trans ((hpz p z).1.trans hpz'.le)) hδ.le
  · rw [hs] at hq
    rw [hF, dist_iterate_prodMap_mul_left, fst_eq_of_mem_localStableSet_map_mul_left ha hq,
      mul_zero, one_mul, max_eq_right (by positivity), Real.norm_eq_abs]
    calc |b| ^ n * dist p.2 q.2 ≤ max |b| |a⁻¹| ^ n * dist p.2 q.2 := by
          gcongr; exact le_max_left _ _
      _ ≤ max |b| |a⁻¹| ^ n * dist p q := by gcongr; exact (hpz p q).2
  · rw [hu] at hq
    rw [hFs, dist_iterate_prodMap_mul_left, snd_eq_of_mem_localStableSet_map_mul_left hb' hq,
      mul_zero, one_mul, max_eq_left (by positivity), Real.norm_eq_abs]
    calc |a⁻¹| ^ n * dist p.1 q.1 ≤ max |b| |a⁻¹| ^ n * dist p.1 q.1 := by
          gcongr; exact le_max_right _ _
      _ ≤ max |b| |a⁻¹| ^ n * dist p q := by gcongr; exact (hpz p q).1

end Homeomorph
