/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Global
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocalUniqueness.Glue
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Gluing

/-!
# Delzant uniqueness

Let a torus `G` act smoothly and effectively on two compact connected symplectic manifolds
`(M₁, σ₁)` and `(M₂, σ₂)` without boundary, preserving the forms, with moment maps `μ₁` and `μ₂`,
and with `dim M₁ = dim M₂ = 2 dim G`: two symplectic toric manifolds for the same torus. The
uniqueness half of Delzant's classification says that if `μ₁` and `μ₂` have the same image, then
there is a `G`-equivariant symplectomorphism `Φ : M₁ → M₂` with `μ₂ ∘ Φ = μ₁`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_diffeomorph_of_range_eq`).

Call a map `Θ : M₁ → M₂` a *local isomorphism over* an open set `O ⊆ 𝔤*` when at every point
of `μ₁⁻¹(O)` it is smooth, pulls `σ₂` back to `σ₁`, commutes with the action and satisfies
`μ₂ ∘ Θ = μ₁`. The proof assembles a local isomorphism over a neighbourhood of the moment polytope
`Δ = conv μ₁(M₁)` from three facts.

* **Local models.** Every point of `𝔤*` has a neighbourhood carrying a local isomorphism: over a
  point of the common image `μ₁(M₁) = μ₂(M₂)` the local model is defined over the full preimages of
  a neighbourhood
  (`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_partialDiffeomorph_preimage_subset`), and
  over the complement of the image there is nothing to map.
* **Local isomorphisms are partial diffeomorphisms.** A local isomorphism over an open set `V` is
  a partial diffeomorphism from `μ₁⁻¹(V)` onto `μ₂⁻¹(V)`
  (`exists_partialDiffeomorph_coe_eq_of_isSymplecticMapOn`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`).
* **Gluing across convex overlaps.** Two local isomorphisms over convex open sets `U` and `V`
  differ over `U ∩ V` by a moment twist by a single gradient, since `U ∩ V ∩ interior Δ` is
  convex, and cutting off that twist glues them into a local isomorphism near `A ∪ B` for any
  closed `A ⊆ U` and `B ⊆ V`
  (`exists_gluing_of_starConvex_inter_interior_convexHull_range`, in the namespace
  `TauCeti.SmoothTwoForm.HamiltonianTorusData`).

A property of open sets that holds locally, passes to subsets and glues across convex overlaps
holds near every nonempty compact convex set
(`IsCompact.exists_isOpen_superset_of_convex_glue`), which gives a local isomorphism over a
neighbourhood of `Δ`, that is a smooth equivariant symplectic map `Θ : M₁ → M₂` with
`μ₂ ∘ Θ = μ₁`. Such a map is a diffeomorphism
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_diffeomorph_coe_eq_of_isSymplecticMap`).

This is the vanishing of the obstruction to gluing the local models on the convex polytope: over
convex overlaps the comparison automorphisms are gradient twists, and the sweep of the polytope
only ever glues across convex overlaps.

## Main results

* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_diffeomorph_of_range_eq`:
  **Delzant uniqueness.** Two symplectic toric manifolds for the same torus whose moment maps have
  the same image are equivariantly symplectomorphic, by a map intertwining the moment maps.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230 (uniqueness by gluing local models
  over the faces of the polytope).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 28–29.
-/

public section

noncomputable section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [T2Space M₁]
  [CompactSpace M₁] [PreconnectedSpace M₁] [MulAction G M₁] [ContMDiffSMul I 𝓘(ℝ, E₁) ∞ G M₁]
  [FaithfulSMul G M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂] [T2Space M₂]
  [CompactSpace M₂] [PreconnectedSpace M₂] [MulAction G M₂] [ContMDiffSMul I 𝓘(ℝ, E₂) ∞ G M₂]
  [FaithfulSMul G M₂]
  {σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁} {μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)}
  {σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂} {μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- `Θ` is a local isomorphism over `O`: at every point over `O` it is smooth, commutes with the
action and intertwines the moment maps, and it pulls `σ₂` back to `σ₁` there. -/
private def IsLocalIso (σ₁ : SmoothTwoForm 𝓘(ℝ, E₁) M₁) (σ₂ : SmoothTwoForm 𝓘(ℝ, E₂) M₂)
    (μ₁ : M₁ → Module.Dual ℝ (GroupLieAlgebra I G)) (μ₂ : M₂ → Module.Dual ℝ (GroupLieAlgebra I G))
    (Θ : M₁ → M₂) (O : Set (StrongDual ℝ E)) : Prop :=
  (∀ x, (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E) ∈ O →
    ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ Θ x ∧ (∀ g : G, Θ (g • x) = g • Θ x) ∧ μ₂ (Θ x) = μ₁ x) ∧
    σ₁.IsSymplecticMapOn σ₂ Θ
      ((fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ E)) ⁻¹' O)

omit [T2Space G] [IsTopologicalGroup G] in
/-- **Local models.** If the moment maps have the same image, every point of `𝔤*` has an open
neighbourhood carrying a local isomorphism: the local model over a point of the image, and any map
away from the image. -/
private theorem exists_isLocalIso_nhds [Nonempty M₂] (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (hμ : range μ₁ = range μ₂) (c : StrongDual ℝ E) :
    ∃ U, IsOpen U ∧ c ∈ U ∧ ∃ Θ, IsLocalIso σ₁ σ₂ μ₁ μ₂ Θ U := by
  set p₁ : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x)
  by_cases hc : c ∈ range p₁
  · obtain ⟨x₁, rfl⟩ := hc
    obtain ⟨Ψ, hg, hσ, hμΨ, W, hW, hxW, hs, -⟩ :=
      exists_partialDiffeomorph_preimage_subset h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ hμ x₁
    exact ⟨W, hW, hxW, Ψ, fun x hx ↦
      ⟨Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hs hx)), fun g ↦ (hg g x (hs hx)).2,
        hμΨ x (hs hx)⟩, hσ.mono hs⟩
  · exact ⟨(range p₁)ᶜ, (isCompact_range
      h₁.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous).isClosed.isOpen_compl, hc,
      fun _ ↦ Classical.arbitrary M₂, fun x hx ↦ absurd (mem_range_self x) hx,
      isSymplecticMapOn_iff.2 fun x hx ↦ absurd (mem_range_self x) hx⟩

/-- **Gluing across a convex overlap.** If every value of `μ₂` is a value of `μ₁`, local
isomorphisms over convex open sets `U` and `V` glue to a local isomorphism over a neighbourhood
of `A ∪ B`, for all closed `A ⊆ U` and `B ⊆ V`. -/
private theorem exists_isLocalIso_of_convex [Nonempty M₁] (h₁ : σ₁.HamiltonianTorusData μ₁)
    (hσ₁ : σ₁.IsSymplectic) (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E)
    (h₂ : σ₂.HamiltonianTorusData μ₂) (hσ₂ : σ₂.IsSymplectic)
    (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E) (hμ : range μ₂ ⊆ range μ₁)
    {U V : Set (StrongDual ℝ E)} (hU : IsOpen U) (hV : IsOpen V) (hUc : Convex ℝ U)
    (hVc : Convex ℝ V) {Φ Θ : M₁ → M₂} (hΦ : IsLocalIso σ₁ σ₂ μ₁ μ₂ Φ U)
    (hΘ : IsLocalIso σ₁ σ₂ μ₁ μ₂ Θ V) {A B : Set (StrongDual ℝ E)} (hA : IsClosed A)
    (hB : IsClosed B) (hAU : A ⊆ U) (hBV : B ⊆ V) :
    ∃ O, IsOpen O ∧ A ∪ B ⊆ O ∧ ∃ Θ', IsLocalIso σ₁ σ₂ μ₁ μ₂ Θ' O := by
  set p₁ : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x)
  -- `Θ` is a partial diffeomorphism from `μ₁⁻¹(V)` onto `μ₂⁻¹(V)`.
  obtain ⟨Ψ, hΨ, hΨs, hΨt⟩ := exists_partialDiffeomorph_coe_eq_of_isSymplecticMapOn h₁ hσ₁
    hdim₁ h₂ hσ₂ hdim₂ hμ hV (fun x hx ↦ (hΘ.1 x hx).1) hΘ.2 (fun x hx ↦ (hΘ.1 x hx).2.1)
    fun x hx ↦ (hΘ.1 x hx).2.2
  -- The overlap meets the interior of the polytope in a convex, hence star-convex, set.
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, StarConvex ℝ c₀ (U ∩ V ∩ interior (convexHull ℝ (range p₁))) := by
    rcases (U ∩ V ∩ interior (convexHull ℝ (range p₁))).eq_empty_or_nonempty with h | ⟨c₀, hc₀⟩
    · exact ⟨0, h ▸ starConvex_empty 0⟩
    · exact ⟨c₀, ((hUc.inter hVc).inter (convex_convexHull ℝ _).interior).starConvex hc₀⟩
  obtain ⟨Θ', O, -, -, hO, hABO, -, -, -, -, hΘ', hΘ'σ, hΘ'g, hμΘ', -, -⟩ :=
    h₁.exists_gluing_of_starConvex_inter_interior_convexHull_range hσ₁ hdim₁ hU hV hc₀
      (fun x hx ↦ (hΦ.1 x hx).1) hΦ.2 (fun x hx ↦ (hΦ.1 x hx).2.1) (fun x hx ↦ (hΦ.1 x hx).2.2)
      Ψ hΨs.ge (hΨt ▸ preimage_mono inter_subset_right)
      (fun g x hx ↦ by
        rw [hΨs] at hx ⊢
        exact ⟨by simpa only [mem_preimage, h₁.apply_smul_eq] using hx,
          by rw [hΨ, (hΘ.1 x hx).2.1]⟩)
      (by rw [hΨ, hΨs]; exact hΘ.2) (fun x hx ↦ by rw [hΨs] at hx; rw [hΨ]; exact (hΘ.1 x hx).2.2)
      hA hB hAU hBV
  exact ⟨O, hO, hABO, Θ', fun x hx ↦ ⟨hΘ' x hx, hΘ'g x hx, hμΘ' x hx⟩, hΘ'σ⟩

/-- **Delzant uniqueness.** Let a torus `G` act smoothly and effectively on two nonempty compact
connected symplectic manifolds `(M₁, σ₁)` and `(M₂, σ₂)` without boundary, preserving the forms,
with moment maps `μ₁` and `μ₂`, and with `dim M₁ = dim M₂ = 2 dim G`. If `μ₁` and `μ₂` have the
same image, then there is a `G`-equivariant symplectomorphism `Φ : M₁ → M₂` with
`μ₂ ∘ Φ = μ₁`. -/
theorem exists_diffeomorph_of_range_eq [Nonempty M₁]
    (h₁ : σ₁.HamiltonianTorusData μ₁) (hσ₁ : σ₁.IsSymplectic)
    (hdim₁ : finrank ℝ E₁ = 2 * finrank ℝ E) (h₂ : σ₂.HamiltonianTorusData μ₂)
    (hσ₂ : σ₂.IsSymplectic) (hdim₂ : finrank ℝ E₂ = 2 * finrank ℝ E)
    (hμ : range μ₁ = range μ₂) :
    ∃ Φ : M₁ ≃ₘ⟮𝓘(ℝ, E₁), 𝓘(ℝ, E₂)⟯ M₂, σ₁.IsSymplectomorphism σ₂ Φ ∧
      (∀ (g : G) (x : M₁), Φ (g • x) = g • Φ x) ∧ ∀ x, μ₂ (Φ x) = μ₁ x := by
  have : Nonempty M₂ := by
    obtain ⟨y, -⟩ : μ₁ (Classical.arbitrary M₁) ∈ range μ₂ := hμ ▸ mem_range_self _
    exact ⟨y⟩
  set p₁ : M₁ → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x)
  have hp₁ : Continuous p₁ := h₁.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous
  -- Local isomorphisms glue to one over a neighbourhood of the polytope.
  obtain ⟨O, -, hKO, Θ, hΘ, hΘσ⟩ :=
    (isCompact_range hp₁).convexHull.exists_isOpen_superset_of_convex_glue (convex_convexHull ℝ _)
      ((range_nonempty p₁).mono (subset_convexHull ℝ _))
      (fun _ _ hVU ⟨Θ, hΘ⟩ ↦ ⟨Θ, fun x hx ↦ hΘ.1 x (hVU hx), hΘ.2.mono fun _ hx ↦ hVU hx⟩)
      (fun c _ ↦ exists_isLocalIso_nhds h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ hμ c)
      fun _ _ hU hV hUc hVc ⟨_, hΦ⟩ ⟨_, hΘ⟩ _ _ hA hB hAU hBV ↦
        exists_isLocalIso_of_convex h₁ hσ₁ hdim₁ h₂ hσ₂ hdim₂ hμ.ge hU hV hUc hVc hΦ hΘ hA hB hAU
          hBV
  -- It is defined everywhere, so it is a diffeomorphism.
  have hall (x : M₁) : p₁ x ∈ O := hKO (subset_convexHull ℝ _ (mem_range_self x))
  obtain ⟨Φ, hΦ, hΦσ, -, -⟩ := h₁.exists_diffeomorph_coe_eq_of_isSymplecticMap hσ₁ hdim₁ h₂ hσ₂
    hdim₂.le (fun x ↦ (hΘ x (hall x)).1) (isSymplecticMapOn_univ.1 (hΘσ.mono fun x _ ↦ hall x))
    (fun g x ↦ (hΘ x (hall x)).2.1 g) fun x ↦ (hΘ x (hall x)).2.2
  exact ⟨Φ, hΦσ, fun g x ↦ by rw [hΦ, (hΘ x (hall x)).2.1 g], fun x ↦ by
    rw [hΦ, (hΘ x (hall x)).2.2]⟩

end TauCeti.SmoothTwoForm.HamiltonianTorusData
