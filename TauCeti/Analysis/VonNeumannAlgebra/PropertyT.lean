/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.HaagerupProperty
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.RingTheory.Finiteness.Subalgebra
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Retraction
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.MetricSpace.SimultaneousApproximation
import TauCeti.Topology.UniformSpace.Cauchy

/-!
# Relative property (T) for tracial inclusions

For a unital inclusion of tracial von Neumann algebras `B ⊆ M`, relative property (T) turns
pointwise approximation of the identity by normal subunital subtracial completely positive
maps into uniform approximation on the operator norm unit ball of `B`. Errors are measured
in the Hilbert space of the trace. Taking `B = ⊤` gives property (T) of `M`.

We use the GNS seminorm of a positive functional so that the same estimates work without
faithfulness or normalization. We also allow a star subalgebra that is not weakly closed.
For a faithful normal tracial state and a weakly closed subalgebra this specializes to the
usual definition. Normality is tested by pullback of normal functionals, as in
`VonNeumannAlgebra.IsHaagerupApproximant`. The net criterion uses the same directed set as
`VonNeumannAlgebra.hasHaagerupApproximation_iff_exists_tendsto_gnsMap`.

Rigidity persists under a normal unital inclusion admitting a normal completely positive
left inverse that preserves the functionals. This allows one to test rigidity in a larger
algebra by compressing its approximating maps.

In an algebra with Haagerup approximation, rigidity is equivalent to total boundedness of
the image of the unit ball in the GNS space. In particular an infinite orthonormal family
in this ball obstructs rigidity.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, Definition 14.2.1 and
  Proposition 16.2.3.
-/

public section

open Filter Topology
open scoped ComplexOrder CStarAlgebra

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
  (B : StarSubalgebra ℂ M.toStarSubalgebra)

/-- **Relative property (T)** of `B ⊆ M` for a positive functional `τ`. For a trace, the
test maps are normal, subunital and subtracial. The finite test set lies in the ambient
algebra, even when `B` is a proper subalgebra. -/
def RelativePropertyT : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (F : Finset M.toStarSubalgebra) (δ : ℝ), 0 < δ ∧
    ∀ φ : M.toStarSubalgebra →CP M.toStarSubalgebra,
      (∀ ω, M.IsNormalFunctional ω → M.IsNormalFunctional (ω ∘ₗ φ.toLinearMap)) →
      φ 1 ≤ 1 → (∀ a, 0 ≤ a → τ (φ a) ≤ τ a) →
      (∀ a ∈ F, dist (τ.toGNS (φ a)) (τ.toGNS a) ≤ δ) →
      ∀ b ∈ B, ‖b‖ ≤ 1 → dist (τ.toGNS (φ b)) (τ.toGNS b) ≤ ε

/-- The finite test criterion for relative property (T). -/
theorem relativePropertyT_iff :
    M.RelativePropertyT τ B ↔
      ∀ ε : ℝ, 0 < ε → ∃ (F : Finset M.toStarSubalgebra) (δ : ℝ), 0 < δ ∧
        ∀ φ : M.toStarSubalgebra →CP M.toStarSubalgebra,
          (∀ ω, M.IsNormalFunctional ω → M.IsNormalFunctional (ω ∘ₗ φ.toLinearMap)) →
          φ 1 ≤ 1 → (∀ a, 0 ≤ a → τ (φ a) ≤ τ a) →
          (∀ a ∈ F, dist (τ.toGNS (φ a)) (τ.toGNS a) ≤ δ) →
          ∀ b ∈ B, ‖b‖ ≤ 1 → dist (τ.toGNS (φ b)) (τ.toGNS b) ≤ ε :=
  Iff.rfl

variable {M τ B}

/-- Rigidity passes to smaller subalgebras of the same ambient algebra. -/
theorem RelativePropertyT.mono (h : M.RelativePropertyT τ B)
    {A : StarSubalgebra ℂ M.toStarSubalgebra} (hAB : A ≤ B) : M.RelativePropertyT τ A := by
  intro ε hε
  obtain ⟨F, δ, hδ, hF⟩ := h ε hε
  exact ⟨F, δ, hδ, fun φ hn h1 ht hf b hb ↦ hF φ hn h1 ht hf b (hAB hb)⟩

/-- Pointwise GNS convergence to the identity is uniform on the unit ball of a rigid
subalgebra. The approximating family may be indexed by an arbitrary filter. -/
theorem RelativePropertyT.tendstoUniformlyOn (h : M.RelativePropertyT τ B)
    {ι : Type*} {l : Filter ι} (φ : ι → M.toStarSubalgebra →CP M.toStarSubalgebra)
    (hn : ∀ i ω, M.IsNormalFunctional ω → M.IsNormalFunctional (ω ∘ₗ (φ i).toLinearMap))
    (h1 : ∀ i, φ i 1 ≤ 1) (ht : ∀ i a, 0 ≤ a → τ (φ i a) ≤ τ a)
    (hlim : ∀ a, Tendsto (fun i ↦ τ.toGNS (φ i a)) l (𝓝 (τ.toGNS a))) :
    TendstoUniformlyOn (fun i a ↦ τ.toGNS (φ i a)) τ.toGNS l {b | b ∈ B ∧ ‖b‖ ≤ 1} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨F, δ, hδ, hF⟩ := h _ (half_pos hε)
  filter_upwards [(eventually_all_finset F).mpr fun a _ ↦
    Metric.tendsto_nhds.mp (hlim a) δ hδ] with i hi b hb
  rw [dist_comm]
  exact (hF _ (hn i) (h1 i) (ht i) (fun a ha ↦ (hi a ha).le) b hb.1 hb.2).trans_lt
    (half_lt_self hε)

/-- The net criterion for relative property (T). It suffices to test nets indexed by finite
subsets and precision, even without a separability hypothesis. -/
theorem relativePropertyT_iff_tendstoUniformlyOn :
    M.RelativePropertyT τ B ↔
      ∀ φ : Finset M.toStarSubalgebra × ℕ → M.toStarSubalgebra →CP M.toStarSubalgebra,
        (∀ i ω, M.IsNormalFunctional ω → M.IsNormalFunctional (ω ∘ₗ (φ i).toLinearMap)) →
        (∀ i, φ i 1 ≤ 1) → (∀ i a, 0 ≤ a → τ (φ i a) ≤ τ a) →
        (∀ a, Tendsto (fun i ↦ τ.toGNS (φ i a)) atTop (𝓝 (τ.toGNS a))) →
        TendstoUniformlyOn (fun i a ↦ τ.toGNS (φ i a)) τ.toGNS atTop {b | b ∈ B ∧ ‖b‖ ≤ 1} := by
  classical
  refine ⟨fun h ↦ h.tendstoUniformlyOn, fun h ε hε ↦ ?_⟩
  by_contra! hbad
  obtain ⟨φ, hφ, hlim⟩ := TauCeti.exists_net_tendsto_of_forall_finset_dist_lt
    (p := fun φ : M.toStarSubalgebra →CP M.toStarSubalgebra ↦
      (∀ ω, M.IsNormalFunctional ω → M.IsNormalFunctional (ω ∘ₗ φ.toLinearMap)) ∧
      φ 1 ≤ 1 ∧ (∀ a, 0 ≤ a → τ (φ a) ≤ τ a) ∧
      ∃ b ∈ B, ‖b‖ ≤ 1 ∧ ε < dist (τ.toGNS (φ b)) (τ.toGNS b))
    (F := fun a φ ↦ τ.toGNS (φ a)) (x := τ.toGNS) fun s δ hδ ↦ by
      obtain ⟨φ, hn, h1, ht, hF, hb⟩ := hbad s _ (half_pos hδ)
      exact ⟨φ, ⟨hn, h1, ht, hb⟩, fun a ha ↦ (hF a ha).trans_lt (half_lt_self hδ)⟩
  have hu := h φ (fun i ↦ (hφ i).1) (fun i ↦ (hφ i).2.1) (fun i ↦ (hφ i).2.2.1) hlim
  obtain ⟨i, hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε hε).exists
  obtain ⟨b, hB, hnorm, hdist⟩ := (hφ i).2.2.2
  rw [dist_comm] at hdist
  exact hdist.not_ge (hi b ⟨hB, hnorm⟩).le

/-- A subalgebra whose unit ball has totally bounded GNS image is rigid. -/
theorem relativePropertyT_of_totallyBounded
    (hB : TotallyBounded (τ.toGNS '' {b | b ∈ B ∧ ‖b‖ ≤ 1})) : M.RelativePropertyT τ B := by
  refine relativePropertyT_iff_tendstoUniformlyOn.mpr fun φ _ h1 ht hlim ↦ ?_
  have hu := TauCeti.tendstoUniformlyOn_of_lipschitzWith
    (F := fun i ↦ ⇑((φ i).gnsMap τ τ)) (f := id) (K := 1)
    (.of_forall fun i ↦ ((φ i).gnsMap τ τ).lipschitzWith.weaken
      (by exact_mod_cast (φ i).norm_gnsMap_le_one τ τ (h1 i) (ht i))) hB
    (fun v _ ↦ (CompletelyPositiveMap.tendsto_gnsMap_apply_iff φ τ h1 ht).mpr hlim v)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi b hb
  simpa only [id_eq, CompletelyPositiveMap.gnsMap_apply_toGNS _ _ _ (h1 i) (ht i)] using
    hi _ (Set.mem_image_of_mem τ.toGNS hb)

/-- Every finite-dimensional subalgebra is relatively rigid. -/
theorem relativePropertyT_of_finiteDimensional [FiniteDimensional ℂ B] :
    M.RelativePropertyT τ B := by
  let := FiniteDimensional.proper ℂ B
  apply relativePropertyT_of_totallyBounded
  refine ((isCompact_closedBall (0 : B) 1).image
    (τ.toGNS.continuous.comp continuous_subtypeVal)).totallyBounded.subset ?_
  rintro _ ⟨b, ⟨hb, hnorm⟩, rfl⟩
  exact ⟨⟨b, hb⟩, by simpa using hnorm, rfl⟩

/-- The scalar subalgebra is rigid in every ambient algebra. -/
@[simp]
theorem relativePropertyT_bot : M.RelativePropertyT τ ⊥ := by
  -- The underlying module of the bottom star subalgebra is the usual scalar subalgebra.
  let : FiniteDimensional ℂ (⊥ : StarSubalgebra ℂ M.toStarSubalgebra) :=
    Subalgebra.finite_bot
  exact relativePropertyT_of_finiteDimensional

/-- In the presence of Haagerup approximation, a rigid subalgebra has precompact
operator norm unit ball in the GNS metric. -/
theorem RelativePropertyT.totallyBounded (h : M.RelativePropertyT τ B)
    (hM : M.HasHaagerupApproximation τ) :
    TotallyBounded (τ.toGNS '' {b | b ∈ B ∧ ‖b‖ ≤ 1}) := by
  apply TauCeti.totallyBounded_of_forall_exists_totallyBounded
  intro V hV
  obtain ⟨ε, hε, hVε⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨F, δ, hδ, hF⟩ := h _ (half_pos hε)
  obtain ⟨φ, hφ, hf⟩ := (M.hasHaagerupApproximation_iff τ).mp hM F δ hδ
  refine ⟨_, hφ.compact.totallyBounded_image_closedBall ‖τ.toGNS‖, ?_⟩
  rintro _ ⟨b, ⟨hb, hnorm⟩, rfl⟩
  have hle : ‖τ.toGNS b‖ ≤ ‖τ.toGNS‖ :=
    τ.toGNS.unit_le_opNorm b hnorm
  refine ⟨_, Set.mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hle), hVε ?_⟩
  rw [ContinuousLinearMap.coe_coe, φ.gnsMap_apply_toGNS τ τ hφ.map_one_le hφ.apply_le, dist_comm]
  exact (hF φ hφ.normal hφ.map_one_le hφ.apply_le (fun a ha ↦ (hf a ha).le)
    b hb hnorm).trans_lt (half_lt_self hε)

/-- The compactness characterization of rigidity in an algebra with Haagerup approximation. -/
theorem HasHaagerupApproximation.relativePropertyT_iff_totallyBounded
    (hM : M.HasHaagerupApproximation τ) :
    M.RelativePropertyT τ B ↔ TotallyBounded (τ.toGNS '' {b | b ∈ B ∧ ‖b‖ ≤ 1}) :=
  ⟨fun h ↦ h.totallyBounded hM, relativePropertyT_of_totallyBounded⟩

/-- An infinite orthonormal family in the GNS image of the unit ball of a rigid subalgebra
obstructs Haagerup approximation. In particular this applies to trace-orthogonal unitaries
for a normalized trace. -/
theorem RelativePropertyT.not_hasHaagerupApproximation_of_orthonormal
    (h : M.RelativePropertyT τ B) {ι : Type*} [Infinite ι] {v : ι → M.toStarSubalgebra}
    (hv : ∀ i, v i ∈ B) (hv₁ : ∀ i, ‖v i‖ ≤ 1)
    (ho : Orthonormal ℂ fun i ↦ τ.toGNS (v i)) : ¬ M.HasHaagerupApproximation τ := by
  intro hM
  obtain ⟨F, δ, hδ, hF⟩ := h (1 / 2) (by norm_num)
  obtain ⟨φ, hφ, hf⟩ := (M.hasHaagerupApproximation_iff τ).mp hM F δ hδ
  obtain ⟨i, hi⟩ := ((ho.tendsto_norm_apply_cofinite hφ.compact).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  rw [φ.gnsMap_apply_toGNS τ τ hφ.map_one_le hφ.apply_le] at hi
  have hd := hF φ hφ.normal hφ.map_one_le hφ.apply_le (fun a ha ↦ (hf a ha).le)
    _ (hv i) (hv₁ i)
  rw [dist_comm] at hd
  have hle := norm_le_norm_add_const_of_dist_le hd
  rw [ho.1 i] at hle
  linarith

section Transfer

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra K} {σ : N.toStarSubalgebra →ₚ[ℂ] ℂ}

/-- **Persistence of rigidity under expected inclusions.** If `ι : M → N` has a completely
positive left inverse `E` preserving the chosen functionals, and both maps are normal, then
the image of a rigid subalgebra of `M` is rigid in `N`. -/
theorem RelativePropertyT.map (h : M.RelativePropertyT τ B)
    (ι : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra)
    (E : N.toStarSubalgebra →CP M.toStarSubalgebra)
    (hleft : Function.LeftInverse E ι) (ht : ∀ a, τ (E a) = σ a)
    (hι : ∀ ω, N.IsNormalFunctional ω →
      M.IsNormalFunctional (ω ∘ₗ (ι : M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra)))
    (hE : ∀ ω, M.IsNormalFunctional ω → N.IsNormalFunctional (ω ∘ₗ E.toLinearMap)) :
    N.RelativePropertyT σ (B.map ι) := by
  classical
  have hE₁ : E 1 ≤ 1 := by simpa using (hleft 1).le
  have hEτ : ∀ a, 0 ≤ a → τ (E a) ≤ σ a := fun a _ ↦ (ht a).le
  have hισ (a) : σ (ι a) = τ a := by rw [← ht, hleft a]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt (sq_pos_of_pos hε) (2 * ‖σ.toGNS‖)
  obtain ⟨F, δ, hδ, hF⟩ := h η hη
  refine ⟨F.image ι, δ, hδ, ?_⟩
  intro φ hn h1 hσ hf y hy hy₁
  obtain ⟨b, hb, rfl⟩ := StarSubalgebra.mem_map.mp hy
  -- Compress the test map and use contractivity of the expectation on the finite set.
  have hcomp : dist (τ.toGNS (E (φ (ι b)))) (τ.toGNS b) ≤ η := by
    suffices hd : dist (τ.toGNS ((E.comp (φ.comp (.ofClass ι))) b)) (τ.toGNS b) ≤ η by
      simpa using hd
    rw [NonUnitalStarAlgHom.norm_map ι hleft.injective] at hy₁
    refine hF _ ?_ ?_ ?_ ?_ b hb hy₁
    · intro ω hω
      simpa only [CompletelyPositiveMap.toLinearMap_comp,
        CompletelyPositiveMapClass.toLinearMap_toCompletelyPositiveLinearMap,
        LinearMap.comp_assoc] using hι _ (hn _ (hE ω hω))
    · have hmono : Monotone E := by simpa using E.toPositiveLinearMap.monotone
      simpa using (hmono h1).trans hE₁
    · intro a ha
      simpa [ht, hισ] using hσ (ι a) (map_nonneg ι ha)
    · intro a ha
      have hd := E.norm_toGNS_map_le σ τ hE₁ hEτ (φ (ι a) - ι a)
      simp only [map_sub, hleft a] at hd
      have hfa := hf _ (Finset.mem_image_of_mem ι ha)
      rw [dist_eq_norm] at hfa
      simpa only [CompletelyPositiveMap.comp_apply,
        CompletelyPositiveMapClass.coe_toCompletelyPositiveLinearMap, dist_eq_norm] using
        hd.trans hfa
  -- The expectation is isometric on the included GNS classes.
  have heq : ‖τ.toGNS (E (ι b))‖ = ‖σ.toGNS (ι b)‖ := by
    rw [hleft b]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_pow, PositiveLinearMap.norm_toGNS_sq]
    rw [← map_star, ← map_mul, hισ]
  have hsq := E.dist_toGNS_sq_le_of_norm_eq σ τ hE₁ hEτ heq
    (φ.norm_toGNS_map_le σ σ h1 hσ (ι b))
  rw [hleft b] at hsq
  refine (sq_le_sq₀ dist_nonneg hε.le).mp (hsq.trans (le_trans ?_ hηε.le))
  have hnorm := σ.toGNS.unit_le_opNorm (ι b) hy₁
  gcongr

end Transfer

end VonNeumannAlgebra
