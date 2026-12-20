/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree

/-!
# Bubble trees for families of data on an open set containing `{p₀} × Z`

The parametric bubble-tree theorem `exists_strictMono_forall_mem_exists_isBubbleTree_parametric`, in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, takes the Floer data of a family on a
product `C × U` of a neighbourhood `C` of the limit parameter `p₀` and an open set `U` of the plane
containing the bubbling points. Families of perturbations
used for transversality are given instead on an open set `W` of pairs `(p, z)` containing
`A × S` for a compact window `A` of parameters and the domain `S`, and are tame and bounded over
the compact products in `W`. This file finds the product: by the tube lemma, a closed ball about
`p₀` times an open neighbourhood of the finitely many bubbling points lies in `W`, and over it the
parametric theorem gives a bubble tree at every bubbling point along one subsequence
(`exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_coe_subset`, in
the same namespace).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Bubble trees at all the bubbling points at once, for a family of data on an open set
containing `{p₀} × Z`.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, and let the family of Floer
data `J_p`, `K_{s,p}`, `K_{t,p}`, over a finite-dimensional normed space `P` of parameters, be
jointly `C²` in the charts of `M` on an open set `W` of pairs `(p, z)`. Let the structures be tamed
by `ω` at the points `(p, z) ∈ W` with `z` in an open set `V` of the plane, and uniformly tame with
respect to `e`, with bounded Hamiltonian vector fields, over every compact product `C × D ⊆ W` with
`D ⊆ V`. Let `uₙ` be smooth solutions on `V` of the Floer equation for the data at parameters
`pₙ → p₀`, with integrable energy densities, and let a finite set `Z ⊆ V` with `{p₀} × Z ⊆ W`, at
each point `z` of which the structure `J_{p₀}(z, ·)` is a smooth almost complex structure, carry
masses `m z > 0`: for small `r > 0`, the energies of `uₙ` over `B_r(z)` converge to
`m z + ∫_{B_r(z) \ {z}} f` for a function `f` integrable on `V \ Z`. Then along one subsequence `φ`
every `z ∈ Z` carries a bubble tree of mass `m z`, for the structure `J₀ = J_{p₀}(z, ·)` frozen at
`z` and the energies of the data at the parameters `p_{φ n}`, with a mass gap `η > 0` depending on
`z`.

This is `exists_strictMono_forall_mem_exists_isBubbleTree_parametric` without a product
neighbourhood `C × U ⊆ W` of `{p₀} × Z` given in advance: by the tube lemma, a closed ball about
`p₀` times an open neighbourhood of `Z` lies in `W ∩ (P × V)`. -/
theorem exists_strictMono_forall_mem_exists_isBubbleTree_parametric_of_singleton_prod_coe_subset
    (hω : ω.IsNondegenerate) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {V : Set (ℝ × ℝ)} (hW : IsOpen W) (hV : IsOpen V)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p z, (p, z) ∈ W → z ∈ V → ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ C D, IsCompact C → IsCompact D → C ×ˢ D ⊆ W → D ⊆ V → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ C D, IsCompact C → IsCompact D → C ×ˢ D ⊆ W → D ⊆ V → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → M}
    {Z : Finset (ℝ × ℝ)} {m f : ℝ × ℝ → ℝ}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) V)
    (hfl : ∀ n, ∀ y ∈ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
      (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) V)
    (hZV : ↑Z ⊆ V) (hZW : {p₀} ×ˢ (Z : Set (ℝ × ℝ)) ⊆ W)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p₀ z x v = J₀ x v)
    (hf : IntegrableOn f (V \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J p₀ z x v = J₀ x v) ∧ ∃ η > 0,
        IsBubbleTree ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z) := by
  -- Open neighbourhoods `a` of `p₀` and `b` of `Z` with `a × b ⊆ W ∩ (P × V)`, by the tube lemma.
  obtain ⟨a, b, ha, hb, hpa, hZb, hab⟩ := generalized_tube_lemma (isCompact_singleton (x := p₀))
    Z.finite_toSet.isCompact (hW.inter (isOpen_univ.prod hV))
    (subset_inter hZW (prod_mono (subset_univ _) hZV))
  -- A closed ball `C` about `p₀` inside `a`, a compact neighbourhood of `p₀`.
  obtain ⟨ρ, hρ, hρa⟩ := Metric.isOpen_iff.1 ha p₀ (hpa rfl)
  have hCb : closedBall p₀ (ρ / 2) ×ˢ b ⊆ W ∩ univ ×ˢ V :=
    (prod_mono ((closedBall_subset_ball (half_lt_self hρ)).trans hρa) subset_rfl).trans hab
  have hCW : closedBall p₀ (ρ / 2) ×ˢ b ⊆ W := hCb.trans inter_subset_left
  have hbV : b ⊆ V := fun z hz ↦
    (hCb (show (p₀, z) ∈ _ from ⟨mem_closedBall_self (half_pos hρ).le, hz⟩)).2.2
  have hC : IsCompact (closedBall p₀ (ρ / 2)) := isCompact_closedBall _ _
  exact exists_strictMono_forall_mem_exists_isBubbleTree_parametric hω he he_inj hW
    (closedBall_mem_nhds _ (half_pos hρ)) hb hCW hJ hXs hXt
    (fun q hq z hz ↦ hJt q z (hCW ⟨hq, hz⟩) (hbV hz))
    (fun D hD hDb ↦ hJc _ D hC hD ((prod_mono subset_rfl hDb).trans hCW) (hDb.trans hbV))
    (fun D hD hDb ↦ hB _ D hC hD ((prod_mono subset_rfl hDb).trans hCW) (hDb.trans hbV))
    hp (fun n ↦ (hu n).mono hbV) (fun n y hy ↦ hfl n y (hbV hy))
    (fun n ↦ (hint n).mono_set hbV) hZb hJ₀ (hf.mono_set (sdiff_subset_sdiff_left hbV)) hm hm₀

end TauCeti.SmoothTwoForm.IsNondegenerate
