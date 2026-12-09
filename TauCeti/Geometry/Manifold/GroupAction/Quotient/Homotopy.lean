/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Descent

/-!
# Equivariant homotopies on orbit spaces

Let finite-dimensional Lie groups `G` and `G₂` act smoothly, freely and properly on boundaryless
manifolds `M` and `M₂`, so that the orbit spaces `M ⧸ G` and `M₂ ⧸ G₂` are manifolds
(`ProperSMul.orbitRelQuotientChartedSpace`), and let `σ : G → G₂`. A smooth family of maps
`Φ : M × N → M₂`, parametrized by any manifold `N`, possibly with boundary or corners, and
equivariant in its first argument, `Φ (g • x, n) = σ g • Φ (x, n)`, induces the family

`([x], n) ↦ [Φ (x, n)]`

of maps of orbit spaces, and this family is again smooth
(`ProperSMul.exists_contMDiff_orbitRelQuotient_prod_eq`). The descended map is smooth near a
point `([x], n)` because it is `(q, n) ↦ [Φ (s q, n)]` over the domain `U` of a smooth local
section `s` of the orbit projection of `M` through `x`
(`ProperSMul.exists_contMDiffOn_section_quotientMk`).

For `N = [0, 1]` this says that an equivariant homotopy between two equivariant maps
`f₀, f₁ : M → M₂` descends to a homotopy between the induced maps of orbit spaces
(`MulActionHom.orbitRelQuotientMap`). By homotopy invariance of de Rham cohomology
(`TauCeti.deRhamCohomology.map_eq_of_homotopy`), equivariantly homotopic maps therefore induce the
same map `H^k(M₂ ⧸ G₂) → H^k(M ⧸ G)` in every degree
(`ProperSMul.deRhamCohomology_map_orbitRelQuotientMap_eq_of_homotopy`). In particular the
diffeomorphism of orbit spaces (`ProperSMul.orbitRelQuotientDiffeomorph`) induced by an
equivariant diffeomorphism acts on de Rham cohomology as the map induced by any equivariant map
equivariantly homotopic to it
(`ProperSMul.deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy`),
so two equivariant diffeomorphisms joined by an equivariant homotopy act in the same way
(`ProperSMul.deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_of_homotopy`).

## Main results

* `ProperSMul.exists_contMDiff_orbitRelQuotient_prod_eq`: a smooth family of equivariant maps
  descends to a smooth family of maps of orbit spaces.
* `ProperSMul.deRhamCohomology_map_orbitRelQuotientMap_eq_of_homotopy`: equivariantly homotopic
  maps induce the same map on the de Rham cohomology of the orbit spaces.
* `ProperSMul.deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy`:
  the diffeomorphism of orbit spaces induced by an equivariant diffeomorphism acts on cohomology as
  the map induced by any equivariant map equivariantly homotopic to it.
* `ProperSMul.deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_of_homotopy`:
  equivariantly homotopic equivariant diffeomorphisms induce the same isomorphism on the cohomology
  of the orbit spaces.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotient manifolds).
* Raoul Bott and Loring W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §4 (homotopy invariance of de Rham cohomology).
-/

public section

open Set
open scoped ContDiff Manifold Topology

namespace ProperSMul

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [Group G₂] [LieGroup I₂ ∞ G₂]
  {E₂' : Type*} [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂'] [FiniteDimensional ℝ E₂']
  {H₂' : Type*} [TopologicalSpace H₂'] {I₂' : ModelWithCorners ℝ E₂' H₂'} [I₂'.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂' M₂] [IsManifold I₂' ∞ M₂] [MulAction G₂ M₂]
  [ContMDiffSMul I₂ I₂' ∞ G₂ M₂] [ProperSMul G₂ M₂] [IsCancelSMul G₂ M₂]
  {σ : G → G₂}

/-- **Smooth families of equivariant maps descend to orbit spaces.** Let `G` and `G₂` act freely
and properly on `M` and `M₂`, let `σ : G → G₂`, and let `Φ : M × N → M₂` be a `C^m` map,
`m ≤ ∞`, from the product with any manifold `N` that is equivariant in its first argument,
`Φ (g • x, n) = σ g • Φ (x, n)`. Then `([x], n) ↦ [Φ (x, n)]` is a well-defined `C^m` map
`(M ⧸ G) × N → M₂ ⧸ G₂`. -/
theorem exists_contMDiff_orbitRelQuotient_prod_eq {m : ℕ∞ω} (hm : m ≤ ∞)
    {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    {Φ : M × N → M₂} (hΦ : ContMDiff (I'.prod IN) I₂' m Φ)
    (hΦG : ∀ (g : G) x n, Φ (g • x, n) = σ g • Φ (x, n)) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    ∃ Ψ : MulAction.orbitRel.Quotient G M × N → MulAction.orbitRel.Quotient G₂ M₂,
      ContMDiff (𝓘(ℝ, QuotientModelSpace E E').prod IN) 𝓘(ℝ, QuotientModelSpace E₂ E₂') m Ψ ∧
        ∀ x n, Ψ (Quotient.mk _ x, n) = Quotient.mk _ (Φ (x, n)) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  -- For a fixed parameter `n`, the orbit of `Φ (x, n)` depends only on the orbit of `x`.
  have hinv (n : N) (g : G) (x : M) :
      (Quotient.mk (MulAction.orbitRel G₂ M₂) (Φ (g • x, n))) =
        Quotient.mk (MulAction.orbitRel G₂ M₂) (Φ (x, n)) := by
    rw [hΦG]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  refine ⟨fun p ↦ MulAction.orbitRelQuotientLift
    (fun x ↦ Quotient.mk (MulAction.orbitRel G₂ M₂) (Φ (x, p.2))) (hinv p.2) p.1,
    fun ⟨q, n⟩ ↦ ?_, fun x n ↦ MulAction.orbitRelQuotientLift_mk x⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  -- Over the domain `U` of a smooth local section `s` through `x`, the descended map is
  -- `(q, n) ↦ [Φ (s q, n)]`.
  obtain ⟨U, hU, hxU, s, -, hs, hsec⟩ :=
    exists_contMDiffOn_section_quotientMk (I := I) (G := G) (I' := I') x
  have hUN : U ×ˢ (univ : Set N) ∈ 𝓝 (Quotient.mk (MulAction.orbitRel G M) x, n) :=
    prod_mem_nhds (hU.mem_nhds hxU) Filter.univ_mem
  have hon : ContMDiffOn (𝓘(ℝ, QuotientModelSpace E E').prod IN)
      𝓘(ℝ, QuotientModelSpace E₂ E₂') m
      (fun p ↦ Quotient.mk (MulAction.orbitRel G₂ M₂) (Φ (s p.1, p.2))) (U ×ˢ univ) :=
    ((contMDiff_quotientMk (I := I₂) (G := G₂) (I' := I₂') (M := M₂)).of_le hm).comp_contMDiffOn
      (hΦ.comp_contMDiffOn
        (((hs.of_le hm).comp contMDiffOn_fst fun p (hp : p ∈ U ×ˢ univ) ↦ hp.1).prodMk
          contMDiffOn_snd))
  refine (hon.contMDiffAt hUN).congr_of_eventuallyEq ?_
  filter_upwards [hUN] with ⟨q', n'⟩ hp
  dsimp only
  conv_lhs => rw [← hsec q' hp.1]
  exact MulAction.orbitRelQuotientLift_mk _

/-- **Equivariantly homotopic maps induce the same map on the cohomology of orbit spaces.** Let `G`
and `G₂` act freely and properly on `M` and `M₂`, and let `f₀, f₁ : M → M₂` be smooth maps,
equivariant along `σ : G → G₂`, joined by a smooth homotopy `Φ : M × [0, 1] → M₂` that is
equivariant in its first argument. Then the induced maps of orbit spaces
`M ⧸ G → M₂ ⧸ G₂` induce the same map on de Rham cohomology in every degree. -/
theorem deRhamCohomology_map_orbitRelQuotientMap_eq_of_homotopy {f₀ f₁ : M →ₑ[σ] M₂}
    (hf₀ : ContMDiff I' I₂' ∞ f₀) (hf₁ : ContMDiff I' I₂' ∞ f₁) {Φ : M × Icc (0 : ℝ) 1 → M₂}
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) I₂' ∞ Φ)
    (hΦG : ∀ (g : G) x t, Φ (g • x, t) = σ g • Φ (x, t)) (h₀ : ∀ x, Φ (x, 0) = f₀ x)
    (h₁ : ∀ x, Φ (x, 1) = f₁ x) (k : ℕ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    deRhamCohomology.map (MulActionHom.orbitRelQuotientMap f₀)
        (contMDiff_orbitRelQuotientMap (I := I) (I₂ := I₂) le_rfl hf₀) k =
      deRhamCohomology.map (MulActionHom.orbitRelQuotientMap f₁)
        (contMDiff_orbitRelQuotientMap (I := I) (I₂ := I₂) le_rfl hf₁) k := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  obtain ⟨Ψ, hΨ, hΨmk⟩ :=
    exists_contMDiff_orbitRelQuotient_prod_eq (I := I) (I₂ := I₂) le_rfl hΦ hΦG
  refine deRhamCohomology.map_eq_of_homotopy _ _ hΨ (fun q ↦ ?_) (fun q ↦ ?_) k
  all_goals
    induction q using Quotient.inductionOn with
    | h x => simp [hΨmk, h₀, h₁]

/-- **A diffeomorphism equivariantly homotopic to an equivariant map acts on the cohomology of
orbit spaces as that map.** Let `G` and `G₂` act freely and properly on `M` and `M₂`, let
`e : M ≃ M₂` be a diffeomorphism and `f₀ : M → M₂` a smooth map, both equivariant along an
isomorphism `φ : G ≃* G₂`, and let `Φ : M × [0, 1] → M₂` be a smooth homotopy from `f₀` to `e`
that is equivariant in its first argument. Then the diffeomorphism of orbit spaces
`M ⧸ G ≃ M₂ ⧸ G₂` induced by `e` acts on de Rham cohomology in every degree as the map of orbit
spaces induced by `f₀`. -/
theorem deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy
    (φ : G ≃* G₂) (e : M ≃ₘ⟮I', I₂'⟯ M₂) (he : ∀ (g : G) x, e (g • x) = φ g • e x)
    {f₀ : M →ₑ[φ] M₂} (hf₀ : ContMDiff I' I₂' ∞ f₀) {Φ : M × Icc (0 : ℝ) 1 → M₂}
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) I₂' ∞ Φ)
    (hΦG : ∀ (g : G) x t, Φ (g • x, t) = φ g • Φ (x, t)) (h₀ : ∀ x, Φ (x, 0) = f₀ x)
    (h₁ : ∀ x, Φ (x, 1) = e x) (k : ℕ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    (deRhamCohomology.equivOfDiffeomorph (orbitRelQuotientDiffeomorph I I₂ le_rfl φ e he) k :
        _ →ₗ[ℝ] _) =
      deRhamCohomology.map (MulActionHom.orbitRelQuotientMap f₀)
        (contMDiff_orbitRelQuotientMap (I := I) (I₂ := I₂) le_rfl hf₀) k := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  rw [deRhamCohomology_map_orbitRelQuotientMap_eq_of_homotopy (I := I) (I₂ := I₂)
    (f₁ := ⟨e, he⟩) hf₀ e.contMDiff hΦ hΦG h₀ h₁ k]
  refine LinearMap.ext fun c ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, deRhamCohomology.equivOfDiffeomorph_apply]
  exact LinearMap.congr_fun (deRhamCohomology.map_congr _ _
    (coe_orbitRelQuotientDiffeomorph I I₂ le_rfl φ e he) k) c

/-- **Equivariantly homotopic diffeomorphisms act in the same way on the cohomology of orbit
spaces.** Let `G` and `G₂` act freely and properly on `M` and `M₂`, and let `e, e' : M ≃ M₂` be
diffeomorphisms, equivariant along an isomorphism `φ : G ≃* G₂`, joined by a smooth homotopy
`Φ : M × [0, 1] → M₂` that is equivariant in its first argument. Then the diffeomorphisms of orbit
spaces `M ⧸ G ≃ M₂ ⧸ G₂` induced by `e` and `e'` induce the same isomorphism on de Rham cohomology
in every degree. -/
theorem deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_of_homotopy
    (φ : G ≃* G₂) (e e' : M ≃ₘ⟮I', I₂'⟯ M₂) (he : ∀ (g : G) x, e (g • x) = φ g • e x)
    (he' : ∀ (g : G) x, e' (g • x) = φ g • e' x) {Φ : M × Icc (0 : ℝ) 1 → M₂}
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) I₂' ∞ Φ)
    (hΦG : ∀ (g : G) x t, Φ (g • x, t) = φ g • Φ (x, t)) (h₀ : ∀ x, Φ (x, 0) = e x)
    (h₁ : ∀ x, Φ (x, 1) = e' x) (k : ℕ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    deRhamCohomology.equivOfDiffeomorph (orbitRelQuotientDiffeomorph I I₂ le_rfl φ e he) k =
      deRhamCohomology.equivOfDiffeomorph (orbitRelQuotientDiffeomorph I I₂ le_rfl φ e' he') k := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  refine LinearEquiv.toLinearMap_injective ?_
  rw [deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy
      (f₀ := ⟨e, he⟩) φ e he e.contMDiff (Φ := fun p ↦ e p.1) (e.contMDiff.comp contMDiff_fst)
      (fun g x _ ↦ he g x) (fun _ ↦ rfl) (fun _ ↦ rfl) k,
    deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy
      (f₀ := ⟨e, he⟩) φ e' he' e.contMDiff hΦ hΦG h₀ h₁ k]

end ProperSMul
