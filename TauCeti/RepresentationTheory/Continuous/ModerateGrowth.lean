/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
public import TauCeti.Topology.Algebra.Group.Height
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Representations of moderate growth

Let `G` be a topological group with a height `H : G → [1, ∞)`. A representation `π` of `G` on a
topological vector space `V` has *moderate growth* relative to `H` if for every continuous seminorm
`p` on `V` there are a continuous seminorm `q` and an exponent `n` with
`p (π g v) ≤ H g ^ n * q v` for all `g` and `v`. On a normed space this says that the operator norms
`‖π g‖` are bounded by a multiple of a power of `H g`
(`ContRepresentation.isOfModerateGrowth_iff_hasModerateGrowth`).

## Main definitions

* `ContRepresentation.IsOfModerateGrowth π H`: the representation `π` has moderate growth relative
  to the height `H`.

## Main results

* `WithSeminorms.isOfModerateGrowth_iff`: it suffices to bound the seminorms of a family which
  defines the topology, and the bounds may contain a constant factor.
* `ContRepresentation.IsOfModerateGrowth.of_hasModerateGrowth`: the condition depends on the height
  only up to polynomial equivalence.
* `ContRepresentation.IsOfModerateGrowth.of_isInducing`,
  `ContRepresentation.IsOfModerateGrowth.subrepresentation`: it passes to subrepresentations.
* `ContRepresentation.IsOfModerateGrowth.continuous_apply_prod`: a strongly continuous
  representation of moderate growth is jointly continuous.

## References

* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §§2.1–2.5.
-/

public section

open Filter TauCeti
open scoped Topology

namespace ContRepresentation

section Defs

variable {𝕜 G V : Type*} [NormedField 𝕜] [Group G] [TopologicalSpace G] [AddCommGroup V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]

/-- A representation `π` has **moderate growth** relative to the height `H` if for every continuous
seminorm `p` there are a continuous seminorm `q` and an exponent `n` with
`p (π g v) ≤ H g ^ n * q v` for all `g` and `v`. A constant factor can be absorbed in `q`. -/
def IsOfModerateGrowth (π : ContRepresentation 𝕜 G V) (H : GroupHeight G) : Prop :=
  ∀ ⦃p : Seminorm 𝕜 V⦄, Continuous p → ∃ q : Seminorm 𝕜 V, Continuous q ∧ ∃ n : ℕ,
    ∀ g v, p (π g v) ≤ H g ^ n * q v

variable {π : ContRepresentation 𝕜 G V} {H H' : GroupHeight G}

theorem isOfModerateGrowth_iff :
    π.IsOfModerateGrowth H ↔ ∀ ⦃p : Seminorm 𝕜 V⦄, Continuous p →
      ∃ q : Seminorm 𝕜 V, Continuous q ∧ ∃ n : ℕ, ∀ g v, p (π g v) ≤ H g ^ n * q v :=
  Iff.rfl

variable (𝕜 V) in
/-- The trivial representation has moderate growth relative to every height. -/
theorem isOfModerateGrowth_trivial (H : GroupHeight G) :
    (trivial 𝕜 G V).IsOfModerateGrowth H :=
  fun p hp ↦ ⟨p, hp, 0, fun g v ↦ by simp⟩

namespace IsOfModerateGrowth

/-- Moderate growth relative to `H` implies moderate growth relative to every height `H'` which
dominates `H` polynomially. -/
theorem of_hasModerateGrowth (h : π.IsOfModerateGrowth H) (hH : HasModerateGrowth ⇑H' ⇑H) :
    π.IsOfModerateGrowth H' := by
  intro p hp
  obtain ⟨q, hq, n, hle⟩ := h hp
  obtain ⟨C, k, hC, hCk⟩ := hH.exists_nonneg_nat H'.one_le
  refine ⟨(C ^ n).toNNReal • q, hq.const_smul (C ^ n).toNNReal, k * n, fun g v ↦ ?_⟩
  calc p (π g v) ≤ H g ^ n * q v := hle g v
    _ ≤ (C * H' g ^ k) ^ n * q v := by
      gcongr
      · exact H.nonneg g
      · exact (Real.le_norm_self _).trans (hCk g)
    _ = H' g ^ (k * n) * ((C ^ n).toNNReal • q) v := by
      rw [smul_apply, NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hC n), smul_eq_mul,
        mul_pow, pow_mul]
      ring

/-- The pullback along a continuous homomorphism has moderate growth relative to the pullback of the
height. -/
theorem restrict {G' : Type*} [Group G'] [TopologicalSpace G'] (h : π.IsOfModerateGrowth H)
    (φ : G' →* G) (hφ : Continuous φ) : (π.restrict φ).IsOfModerateGrowth (H.comp φ hφ) := by
  intro p hp
  obtain ⟨q, hq, n, hle⟩ := h hp
  exact ⟨q, hq, n, fun g v ↦ by simpa using hle (φ g) v⟩

/-- **A strongly continuous representation of moderate growth is jointly continuous.** -/
theorem continuous_apply_prod [PolynormableSpace 𝕜 V] (h : π.IsOfModerateGrowth H)
    (hπ : ∀ v, Continuous fun g ↦ π g v) : Continuous fun p : G × V ↦ π p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g₀, v₀⟩ ↦ ?_
  have hzero : ContinuousAt (fun p : G × V ↦ π p.1 p.2) (g₀, 0) := by
    refine continuousAt_apply_prod_zero_of_withSeminorms (PolynormableSpace.withSeminorms 𝕜 V)
      fun p ↦ ?_
    obtain ⟨q, hq, n, hle⟩ := h p.property
    refine ⟨fun v ↦ (H g₀ + 1) ^ n * q v, ?_, ?_⟩
    · simpa using (hq.tendsto 0).const_mul ((H g₀ + 1) ^ n)
    · filter_upwards [H.continuous.continuousAt.eventually_le_const (lt_add_one (H g₀))]
        with g hg v
      have := H.nonneg g
      exact (hle g v).trans (by gcongr)
  -- Write `π g v = π g (v - v₀) + π g v₀`.
  have hsub : ContinuousAt (fun p : G × V ↦ π p.1 (p.2 - v₀)) (g₀, v₀) :=
    hzero.comp_of_eq (f := fun p : G × V ↦ (p.1, p.2 - v₀))
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousAt (by simp)
  simpa [Pi.add_def] using hsub.add ((hπ v₀).comp continuous_fst).continuousAt

end IsOfModerateGrowth

end Defs

section WithSeminorms

/-- **Moderate growth can be checked on a family of seminorms which defines the topology**, and the
bounds may contain a constant factor. -/
theorem _root_.WithSeminorms.isOfModerateGrowth_iff {𝕜 G V ι : Type*} [NontriviallyNormedField 𝕜]
    [Group G] [TopologicalSpace G] [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [Module 𝕜 V] {p : SeminormFamily 𝕜 V ι} (hp : WithSeminorms p) {π : ContRepresentation 𝕜 G V}
    {H : GroupHeight G} :
    π.IsOfModerateGrowth H ↔ ∀ i, ∃ q : Seminorm 𝕜 V, Continuous q ∧ ∃ (C : ℝ) (n : ℕ),
      ∀ g v, p i (π g v) ≤ C * H g ^ n * q v := by
  refine ⟨fun h i ↦ ?_, fun h r hr ↦ hp.exists_seminorm_le_pow_mul H.one_le h hr⟩
  obtain ⟨q, hq, n, hle⟩ := h (hp.continuous_seminorm i)
  exact ⟨q, hq, 1, n, by simpa using hle⟩

end WithSeminorms

section Induced

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V]
  [PolynormableSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {H : GroupHeight G}

/-- A representation has moderate growth if an intertwining linear map into a representation of
moderate growth induces its topology. -/
theorem IsOfModerateGrowth.of_isInducing {W : Type*} [AddCommGroup W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [Module 𝕜 W] {σ : ContRepresentation 𝕜 G W}
    (h : π.IsOfModerateGrowth H) {T : W →ₗ[𝕜] V} (hT : Topology.IsInducing T)
    (hσ : ∀ g w, T (σ g w) = π g (T w)) : σ.IsOfModerateGrowth H := by
  intro p hp
  obtain ⟨p', hp', hle⟩ := Seminorm.exists_le_comp_of_isInducing hp hT
  obtain ⟨q, hq, n, h⟩ := h hp'
  exact ⟨q.comp T, hq.comp hT.continuous, n,
    fun g w ↦ (hle _).trans (by simpa [hσ] using h g (T w))⟩

/-- A subrepresentation of a representation of moderate growth has moderate growth. -/
theorem IsOfModerateGrowth.subrepresentation (h : π.IsOfModerateGrowth H) {W : Submodule 𝕜 V}
    (hW : ∀ g, ∀ v ∈ W, π g v ∈ W) : (π.subrepresentation W hW).IsOfModerateGrowth H :=
  h.of_isInducing (T := W.subtype) .subtypeVal fun g w ↦ by simp

end Induced

section Normed

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [Group G] [TopologicalSpace G]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {H : GroupHeight G}

/-- A representation on a normed space has moderate growth if and only if the norms of its operators
do. -/
theorem isOfModerateGrowth_iff_hasModerateGrowth :
    π.IsOfModerateGrowth H ↔ HasModerateGrowth H fun g ↦ (π g : V →L[𝕜] V) := by
  rw [HasModerateGrowth.iff_nat H.one_le]
  constructor
  · intro h
    obtain ⟨q, hq, n, hle⟩ := h (p := normSeminorm 𝕜 V)
      (by simpa only [coe_normSeminorm] using continuous_norm)
    simp only [coe_normSeminorm] at hle
    obtain ⟨C, hC, hqC⟩ := q.bound_of_continuous_normedSpace hq
    refine ⟨C, n, fun g ↦ (π g : V →L[𝕜] V).opNorm_le_bound
      (mul_nonneg hC.le (pow_nonneg (H.nonneg g) n)) fun v ↦ (hle g v).trans ?_⟩
    rw [mul_right_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hqC v) (pow_nonneg (H.nonneg g) n)
  · rintro ⟨C, n, h⟩
    refine (norm_withSeminorms 𝕜 V).isOfModerateGrowth_iff.2 fun _ ↦
      ⟨normSeminorm 𝕜 V, by simpa only [coe_normSeminorm] using continuous_norm, C, n, fun g v ↦ ?_⟩
    simpa only [coe_normSeminorm] using (π g : V →L[𝕜] V).le_of_opNorm_le (h g) v

end Normed

end ContRepresentation
