/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LocalPresentation
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Toric.Delzant.Labeled.Basic

import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Fiber
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LocalUniqueness
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.StabilizerEquiv

/-!
# Toric orbifolds with the same labelled polytope are locally isomorphic

Let `(σ₁, π₁ : G₁ → T, μ₁)` and `(σ₂, π₂ : G₂ → T, μ₂)` present two compact connected symplectic
toric orbifolds `P₁ / K₁` and `P₂ / K₂` for the same torus `T`, where `Kᵢ` is the kernel of `πᵢ`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`). Suppose that they have the same moment
polytope, with the same labels on its facets. This file proves that the two orbifolds are isomorphic
over a neighbourhood of every point of the polytope: if `μ₁ x₁ = μ₂ x₂`, there are an open
neighbourhood `W` of this value in `𝔱*` and morphisms of toric orbifolds over `W` between `P₁ / K₁`
and `P₂ / K₂`, inverse to each other over `W`, which match the classes of `x₁` and `x₂`.

This is the local step of the uniqueness theorem of Lerman and Tolman. The presentations are by
arbitrary extensions `G₁` and `G₂` of `T`, which need not be related: it is not assumed that there
is a homomorphism between them, and `P₁` and `P₂` can have different dimensions. For two
presentations by the same group with the same stabilizers, an equivariant diffeomorphism is
constructed in `TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.LocalUniqueness`.

## The proof

The labelled polytope determines the isotropy group `A = G_{x₁}` with its homomorphism to `T`, so
there is an isomorphism `G_{x₁} ≃ G_{x₂}` over `T`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_continuousMulEquiv_stabilizer`). Slices
`S₁` and `S₂` for the two actions are thus slices along homomorphisms from the same group `A`, and
near the classes of `x₁` and `x₂` the orbifolds are presented by the same group `T × A`, acting on
`T × S₁` and `T × S₂`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_associatedProd_of_isSliceAlong`). The
points `(1, 0)` of these products have the same stabilizer, the graph of `A → T`, and the moment
maps have images with the same germ. The local uniqueness theorem for one compact group gives an
equivariant symplectic diffeomorphism between neighbourhoods of the two points, which descends to
the orbifolds. Its domain contains the part of the orbifold over an open set of moment values, since
invariant open subsets of `Pᵢ` are preimages of open subsets of `𝔱*`.

## Main results

* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isToricOrbifoldIsoOn_of_labeled`: toric
  orbifolds with the same labelled moment polytope are locally isomorphic over the polytope.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isToricOrbifoldIsoOn_of_mulEquiv`: the
  same conclusion from an isomorphism of isotropy groups over `T` and moment images with the same
  germ.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isToricOrbifoldIsoOn_of_isSliceAlong`:
  the same conclusion from slices along homomorphisms from a common compact group.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isToricOrbifoldIsoOn_of_presentation`:
  equivariant local isomorphisms between presentations of open parts of the two orbifolds, by a
  common group, descend to the orbifolds.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Sections 6
  and 7 and Theorem 1.5.
-/

public section

noncomputable section

open Filter Function Module MulAction Set Topology Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace H₁ G₁] [Group G₁] [LieGroup I₁ ∞ G₁]
  {EP₁ HP₁ : Type*} [NormedAddCommGroup EP₁] [NormedSpace ℝ EP₁] [FiniteDimensional ℝ EP₁]
  [TopologicalSpace HP₁] {IP₁ : ModelWithCorners ℝ EP₁ HP₁}
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace HP₁ P₁] [IsManifold IP₁ ∞ P₁]
  [MulAction G₁ P₁] [ContMDiffSMul I₁ IP₁ ∞ G₁ P₁]
  {σ₁ : SmoothTwoForm IP₁ P₁} {π₁ : G₁ →* T} {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)}
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [Group G₂] [LieGroup I₂ ∞ G₂]
  {EP₂ HP₂ : Type*} [NormedAddCommGroup EP₂] [NormedSpace ℝ EP₂] [FiniteDimensional ℝ EP₂]
  [TopologicalSpace HP₂] {IP₂ : ModelWithCorners ℝ EP₂ HP₂}
  {P₂ : Type*} [TopologicalSpace P₂] [ChartedSpace HP₂ P₂] [IsManifold IP₂ ∞ P₂]
  [MulAction G₂ P₂] [ContMDiffSMul I₂ IP₂ ∞ G₂ P₂]
  {σ₂ : SmoothTwoForm IP₂ P₂} {π₂ : G₂ →* T} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}

/-! ### Descending equivariant local isomorphisms -/

section Descend

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {ρ : G →* T}
  {EM₁ HM₁ : Type*} [NormedAddCommGroup EM₁] [NormedSpace ℝ EM₁] [FiniteDimensional ℝ EM₁]
  [TopologicalSpace HM₁] {J₁ : ModelWithCorners ℝ EM₁ HM₁} [J₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace HM₁ M₁] [IsManifold J₁ ∞ M₁]
  [MulAction G M₁] [ContMDiffSMul I J₁ ∞ G M₁]
  {Ω₁ : SmoothTwoForm J₁ M₁} {ν₁ : M₁ → Dual ℝ (GroupLieAlgebra IT T)}
  {EM₂ HM₂ : Type*} [NormedAddCommGroup EM₂] [NormedSpace ℝ EM₂] [FiniteDimensional ℝ EM₂]
  [TopologicalSpace HM₂] {J₂ : ModelWithCorners ℝ EM₂ HM₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace HM₂ M₂] [IsManifold J₂ ∞ M₂]
  [MulAction G M₂] [ContMDiffSMul I J₂ ∞ G M₂]
  {Ω₂ : SmoothTwoForm J₂ M₂} {ν₂ : M₂ → Dual ℝ (GroupLieAlgebra IT T)}
  {χ₁ : Quotient (orbitRel ρ.ker M₁) → Quotient (orbitRel π₁.ker P₁)}
  {χ₂ : Quotient (orbitRel ρ.ker M₂) → Quotient (orbitRel π₂.ker P₂)}

omit [LieGroup IT ∞ T] in
/-- The part `μ ∈ W` for a set `W` of continuous linear forms, read in the algebraic dual. -/
private theorem mem_image_toLinearMap_iff {W : Set (StrongDual ℝ ET)}
    {ν : Dual ℝ (GroupLieAlgebra IT T)} : ν ∈ (ContinuousLinearMap.toLinearMap '' W : Set _) ↔
      (LinearMap.toContinuousLinearMap ν : StrongDual ℝ ET) ∈ W := by
  refine ⟨?_, fun h ↦ ⟨_, h, rfl⟩⟩
  rintro ⟨L, hL, rfl⟩
  exact hL

omit [LieGroup IT ∞ T] [I₁.Boundaryless] in
/-- The part of a presentation over an open set of continuous linear forms is open. -/
private theorem isOpen_preimage_toLinearMap_image (h : σ₁.IsToricOrbifoldPresentation I₁ π₁ μ₁)
    {W : Set (StrongDual ℝ ET)} (hW : IsOpen W) :
    IsOpen (μ₁ ⁻¹' (ContinuousLinearMap.toLinearMap '' W)) := by
  convert hW.preimage h.contMDiff_toContinuousLinearMap.continuous using 1
  exact Set.ext fun x ↦ mem_image_toLinearMap_iff (ν := μ₁ x)

omit [TopologicalSpace G₂] [FiniteDimensional ℝ EP₂] in
/-- **The morphism induced by an equivariant local isomorphism of presentations.** Let `(Ωᵢ, ρ, νᵢ)`
on `Mᵢ` present open parts of the orbifolds `Pᵢ / Kᵢ`, embedded by `χᵢ`, and let `Φ` be an
equivariant symplectic partial diffeomorphism from `M₁` to `M₂` matching the moment maps. If the
part of `P₁ / K₁` over `U` lies in the image of the source of `Φ`, the map `[q] ↦ [Φ q]` is a
morphism over `U` from `P₁ / K₁` to `P₂ / K₂`. -/
private theorem exists_isToricOrbifoldMapOn_apply_eq
    (h₁ : σ₁.IsToricOrbifoldPresentation I₁ π₁ μ₁)
    (hΩ₁ : Ω₁.IsToricOrbifoldPresentation I ρ ν₁) (hΩ₂ : Ω₂.IsToricOrbifoldPresentation I ρ ν₂)
    (hχ₁ : IsToricOrbifoldMap Ω₁ ρ ν₁ σ₁ π₁ μ₁ χ₁) (hχ₁i : Injective χ₁)
    (hχ₂ : IsToricOrbifoldMap Ω₂ ρ ν₂ σ₂ π₂ μ₂ χ₂) [Nonempty M₁]
    (Φ : PartialDiffeomorph J₁ J₂ M₁ M₂ ∞)
    (hΦG : ∀ g : G, ∀ q ∈ Φ.source, g • q ∈ Φ.source ∧ Φ (g • q) = g • Φ q)
    (hΦΩ : Ω₁.IsSymplecticMapOn Ω₂ Φ Φ.source) (hΦν : ∀ q ∈ Φ.source, ν₂ (Φ q) = ν₁ q)
    {U : Set (Dual ℝ (GroupLieAlgebra IT T))} (hU : IsOpen (ν₁ ⁻¹' U))
    (hUΦ : ∀ x, μ₁ x ∈ U → ∃ q ∈ Φ.source, χ₁ (Quotient.mk _ q) = Quotient.mk _ x) :
    ∃ φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂),
      IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ ∧
      ∀ q, ν₁ q ∈ U → q ∈ Φ.source ∧ φ (χ₁ (Quotient.mk _ q)) = χ₂ (Quotient.mk _ (Φ q)) := by
  -- The points of `M₁` over `U` lie in the source.
  have hsrc : ν₁ ⁻¹' U ⊆ Φ.source := fun q hq ↦ by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (χ₁ (Quotient.mk _ q))
    obtain ⟨q', hq', hqx⟩ := hUΦ x (hχ₁.apply_eq hx.symm ▸ hq)
    obtain ⟨k, rfl⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1
      (hχ₁i (hqx.trans hx))
    exact (hΦG k q' hq').1
  let f (c : Quotient (orbitRel ρ.ker M₁)) : Quotient (orbitRel ρ.ker M₂) := Quotient.mk _ (Φ c.out)
  have hf (q) (hq : q ∈ Φ.source) : f (Quotient.mk _ q) = Quotient.mk _ (Φ q) := by
    obtain ⟨k, hk⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1
      (Quotient.out_eq (Quotient.mk (orbitRel ρ.ker M₁) q)).symm
    refine (congrArg (Quotient.mk _) (congrArg Φ hk.symm)).trans ?_
    rw [Subgroup.smul_def, (hΦG k q hq).2]
    exact MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.2 ⟨k⁻¹, inv_smul_smul _ _⟩
  have hfm : IsToricOrbifoldMapOn Ω₁ ρ ν₁ Ω₂ ρ ν₂ U f :=
    .of_isSymplecticMapOn hΩ₂.apply_smul_eq Φ.open_source Φ.contMDiffOn_toFun hΦΩ (MonoidHom.id G)
      (fun _ ↦ rfl) hΦG hΦν hf hsrc
  have hχ₁U := (isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ.1 hχ₁).mono (subset_univ U)
  have hχ₂U := (isToricOrbifoldMap_iff_isToricOrbifoldMapOn_univ.1 hχ₂).mono (subset_univ U)
  obtain ⟨ξ, hξ⟩ := hχ₁U.exists_inverse hΩ₁ h₁ hU hχ₁i.injOn fun x hx ↦ by
    obtain ⟨q, -, hqx⟩ := hUΦ x hx
    exact ⟨q, hχ₁.apply_eq hqx ▸ hx, hqx⟩
  refine ⟨χ₂ ∘ f ∘ ξ, hχ₂U.comp (hfm.comp hξ.isToricOrbifoldMapOn_inv hΩ₁.surjective_hom)
    hΩ₂.surjective_hom, fun q hq ↦ ⟨hsrc hq, ?_⟩⟩
  rw [comp_apply, comp_apply, hξ.left_inv hq, hf q (hsrc hq)]

omit [FiniteDimensional ℝ ET] [LieGroup IT ∞ T] [TopologicalSpace G₁] [FiniteDimensional ℝ EP₁]
  [TopologicalSpace G₂] [FiniteDimensional ℝ EP₂] [TopologicalSpace G] [FiniteDimensional ℝ EM₁]
  [J₁.Boundaryless] [FiniteDimensional ℝ EM₂] in
/-- In the situation of `exists_isToricOrbifoldMapOn_apply_eq`, the morphism `[q] ↦ [Φ q]` is
bijective over `U` if the parts over `U` lie in the images of the source and the target of `Φ`. -/
private theorem injOn_and_exists_apply_eq
    (hχ₁ : IsToricOrbifoldMap Ω₁ ρ ν₁ σ₁ π₁ μ₁ χ₁) (hχ₂ : IsToricOrbifoldMap Ω₂ ρ ν₂ σ₂ π₂ μ₂ χ₂)
    (hχ₂i : Injective χ₂) (Φ : PartialDiffeomorph J₁ J₂ M₁ M₂ ∞)
    (hΦG : ∀ g : G, ∀ q ∈ Φ.source, g • q ∈ Φ.source ∧ Φ (g • q) = g • Φ q)
    (hΦν : ∀ q ∈ Φ.source, ν₂ (Φ q) = ν₁ q) {U : Set (Dual ℝ (GroupLieAlgebra IT T))}
    (hU₁ : ∀ x, μ₁ x ∈ U → ∃ q ∈ Φ.source, χ₁ (Quotient.mk _ q) = Quotient.mk _ x)
    (hU₂ : ∀ y, μ₂ y ∈ U → ∃ p ∈ Φ.target, χ₂ (Quotient.mk _ p) = Quotient.mk _ y)
    {φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)}
    (hφ : ∀ q, ν₁ q ∈ U → φ (χ₁ (Quotient.mk _ q)) = χ₂ (Quotient.mk _ (Φ q))) :
    InjOn φ (Quotient.mk _ '' (μ₁ ⁻¹' U)) ∧
      ∀ y, μ₂ y ∈ U → ∃ x, μ₁ x ∈ U ∧ φ (Quotient.mk _ x) = Quotient.mk _ y := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hxx'
    obtain ⟨q, hq, hqx⟩ := hU₁ x hx
    obtain ⟨q', hq', hqx'⟩ := hU₁ x' hx'
    rw [← hqx, ← hqx', hφ q (hχ₁.apply_eq hqx ▸ hx), hφ q' (hχ₁.apply_eq hqx' ▸ hx')] at hxx'
    obtain ⟨k, hk⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 (hχ₂i hxx')
    obtain ⟨hkq, hΦk⟩ := hΦG k q hq
    rw [← hqx, ← hqx', ← Φ.injOn hkq hq' (hΦk.trans hk)]
    exact congrArg χ₁ (MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.2 ⟨k, rfl⟩)
  · obtain ⟨p, hp, hpy⟩ := hU₂ y hy
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ Φ.source, Φ q = p := ⟨_, Φ.map_target hp, Φ.right_inv hp⟩
    have hqU : ν₁ q ∈ U := by rwa [← hΦν q hq, hχ₂.apply_eq hpy]
    obtain ⟨x, hx⟩ := Quotient.exists_rep (χ₁ (Quotient.mk _ q))
    exact ⟨x, hχ₁.apply_eq hx.symm ▸ hqU, by rw [hx, hφ q hqU, hpy]⟩

variable [CompactSpace T] [IP₁.Boundaryless]
  [CompactSpace (Quotient (orbitRel π₁.ker P₁))] [PreconnectedSpace (Quotient (orbitRel π₁.ker P₁))]

omit [TopologicalSpace G] [FiniteDimensional ℝ EM₁] [J₁.Boundaryless] in
/-- An invariant open subset `O` of a presentation of an open part of a compact connected toric
orbifold `P₁ / K₁` is the part over an open set of moment values: some open `W ⊆ 𝔱*` contains `μ₁ x`
exactly when the class of `x` comes from a point of `O`. -/
private theorem exists_isOpen_mem_iff [ContinuousConstSMul G M₁]
    (h₁ : σ₁.IsToricOrbifoldPresentation I₁ π₁ μ₁)
    (hρ : Surjective ρ) (hχ₁ : IsToricOrbifoldMap Ω₁ ρ ν₁ σ₁ π₁ μ₁ χ₁) (hχo : IsOpenMap χ₁)
    {O : Set M₁} (hO : IsOpen O) (hOG : ∀ g : G, ∀ q ∈ O, g • q ∈ O) :
    ∃ W : Set (StrongDual ℝ ET), IsOpen W ∧ ∀ x,
      (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ ET) ∈ W ↔
        ∃ q ∈ O, χ₁ (Quotient.mk _ q) = Quotient.mk _ x := by
  have : ContinuousConstSMul ρ.ker M₁ := ⟨fun k ↦ continuous_const_smul (k : G)⟩
  have hS : IsOpen {x : P₁ | ∃ q ∈ O, χ₁ (Quotient.mk _ q) = Quotient.mk _ x} := by
    have := (hχo _ (isOpenQuotientMap_quotientMk.isOpenMap O hO)).preimage
      (continuous_quotient_mk' (s := orbitRel π₁.ker P₁))
    convert this using 1
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_image, exists_exists_and_eq_and]
    rfl
  obtain ⟨W, hW, hWS⟩ := h₁.exists_isOpen_preimage_eq_of_smul_mem hS fun g x ⟨q, hq, hqx⟩ ↦ by
    obtain ⟨g', hg'⟩ := hρ (π₁ g)
    exact ⟨g' • q, hOG g' q hq, hχ₁.mk_smul hg' hqx⟩
  exact ⟨W, hW, fun x ↦ Set.ext_iff.1 hWS x⟩

variable [I₂.Boundaryless] [IP₂.Boundaryless]
  [CompactSpace (Quotient (orbitRel π₂.ker P₂))] [PreconnectedSpace (Quotient (orbitRel π₂.ker P₂))]

/-- **Equivariant local isomorphisms of presentations descend to the orbifolds.** Let `(Ωᵢ, ρ, νᵢ)`
be presentations on `Mᵢ`, for `i = 1, 2`, by the same homomorphism `ρ : G → T`, of open parts of the
compact connected toric orbifolds `Pᵢ / Kᵢ`, embedded by `χᵢ`. Let `Φ` be a `G`-equivariant partial
diffeomorphism from `M₁` to `M₂`, defined at `q`, which pulls `Ω₂` back to `Ω₁` and matches the
moment maps. Then there are an open neighbourhood `W` in `𝔱*` of the moment value `μ₁ x₁`, where
`χ₁ [q] = [x₁]`, and morphisms of toric orbifolds `φ : P₁ / K₁ → P₂ / K₂` and
`ψ : P₂ / K₂ → P₁ / K₁` over `W` which are inverse to each other over `W`, with
`φ [x₁] = χ₂ [Φ q]`. -/
theorem exists_isToricOrbifoldIsoOn_of_presentation
    (h₁ : σ₁.IsToricOrbifoldPresentation I₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I₂ π₂ μ₂)
    (hΩ₁ : Ω₁.IsToricOrbifoldPresentation I ρ ν₁) (hΩ₂ : Ω₂.IsToricOrbifoldPresentation I ρ ν₂)
    (hχ₁ : IsToricOrbifoldMap Ω₁ ρ ν₁ σ₁ π₁ μ₁ χ₁) (hχ₁o : IsOpenEmbedding χ₁)
    (hχ₂ : IsToricOrbifoldMap Ω₂ ρ ν₂ σ₂ π₂ μ₂ χ₂) (hχ₂o : IsOpenEmbedding χ₂)
    (Φ : PartialDiffeomorph J₁ J₂ M₁ M₂ ∞)
    (hΦG : ∀ g : G, ∀ q ∈ Φ.source, g • q ∈ Φ.source ∧ Φ (g • q) = g • Φ q)
    (hΦΩ : Ω₁.IsSymplecticMapOn Ω₂ Φ Φ.source) (hΦν : ∀ q ∈ Φ.source, ν₂ (Φ q) = ν₁ q)
    {q : M₁} (hq : q ∈ Φ.source) {x₁ : P₁} (hx₁ : χ₁ (Quotient.mk _ q) = Quotient.mk _ x₁) :
    ∃ (W : Set (StrongDual ℝ ET))
      (φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂))
      (ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)),
      IsOpen W ∧ (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ ET) ∈ W ∧
      IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (ContinuousLinearMap.toLinearMap '' W) φ ψ ∧
      φ (Quotient.mk _ x₁) = χ₂ (Quotient.mk _ (Φ q)) := by
  have : ContinuousSMul G M₁ := ContMDiffSMul.continuousSMul (I := I) (I' := J₁) ∞
  have : ContinuousSMul G M₂ := ContMDiffSMul.continuousSMul (I := I) (I' := J₂) ∞
  have : Nonempty M₁ := ⟨q⟩
  have : Nonempty P₁ := ⟨x₁⟩
  -- The images of the source and of the target of `Φ` are the parts over open sets `W₁` and `W₂`.
  obtain ⟨W₁, hW₁, hW₁x⟩ := h₁.exists_isOpen_mem_iff hΩ₁.surjective_hom hχ₁ hχ₁o.isOpenMap
    Φ.open_source fun g q hq ↦ (hΦG g q hq).1
  obtain ⟨W₂, hW₂, hW₂y⟩ := h₂.exists_isOpen_mem_iff hΩ₂.surjective_hom hχ₂ hχ₂o.isOpenMap
    Φ.open_target fun g p hp ↦ by
      rw [← Φ.right_inv hp, ← (hΦG g _ (Φ.map_target hp)).2]
      exact Φ.map_source (hΦG g _ (Φ.map_target hp)).1
  have hW := hW₁.inter hW₂
  have hmem (ν : Dual ℝ (GroupLieAlgebra IT T)) := mem_image_toLinearMap_iff (W := W₁ ∩ W₂) (ν := ν)
  have hU₁ (x) (hx : μ₁ x ∈ (ContinuousLinearMap.toLinearMap '' (W₁ ∩ W₂) : Set _)) :=
    (hW₁x x).1 ((hmem _).1 hx).1
  obtain ⟨φ, hφ, hφχ⟩ := h₁.exists_isToricOrbifoldMapOn_apply_eq hΩ₁ hΩ₂ hχ₁ hχ₁o.injective hχ₂
    Φ hΦG hΦΩ hΦν (U := ContinuousLinearMap.toLinearMap '' (W₁ ∩ W₂))
    (hΩ₁.isOpen_preimage_toLinearMap_image hW) hU₁
  obtain ⟨hinj, hsurj⟩ := injOn_and_exists_apply_eq hχ₁ hχ₂ hχ₂o.injective Φ hΦG hΦν hU₁
    (fun y hy ↦ (hW₂y y).1 ((hmem _).1 hy).2) fun q hq ↦ (hφχ q hq).2
  obtain ⟨ψ, hψ⟩ := hφ.exists_inverse h₁ h₂
    (h₁.isOpen_preimage_toLinearMap_image hW) hinj hsurj
  -- The moment value `μ₁ x₁` is that of a point in the class `χ₂ [Φ q]`.
  obtain ⟨x₂, hx₂⟩ := Quotient.exists_rep (χ₂ (Quotient.mk _ (Φ q)))
  have hμ : μ₁ x₁ = μ₂ x₂ :=
    (hχ₁.apply_eq hx₁).symm.trans ((hΦν q hq).symm.trans (hχ₂.apply_eq hx₂.symm))
  have hx₁W : (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ ET) ∈ W₁ ∩ W₂ :=
    ⟨(hW₁x x₁).2 ⟨q, hq, hx₁⟩, hμ ▸ (hW₂y x₂).2 ⟨Φ q, Φ.map_source hq, hx₂.symm⟩⟩
  refine ⟨W₁ ∩ W₂, φ, ψ, hW, hx₁W, hψ, ?_⟩
  rw [← hx₁]
  exact (hφχ q (hχ₁.apply_eq hx₁ ▸ (hmem _).2 hx₁W)).2

end Descend

/-! ### Slices along homomorphisms from a common group -/

section Slice

variable [CompactSpace T] [IT.Boundaryless] [IP₁.Boundaryless] [I₂.Boundaryless]
  [IP₂.Boundaryless]
  [CompactSpace (Quotient (orbitRel π₁.ker P₁))] [PreconnectedSpace (Quotient (orbitRel π₁.ker P₁))]
  [CompactSpace (Quotient (orbitRel π₂.ker P₂))] [PreconnectedSpace (Quotient (orbitRel π₂.ker P₂))]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA} [IA.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [Group A] [LieGroup IA ∞ A]
  [CompactSpace A]
  {ES₁ HS₁ : Type*} [NormedAddCommGroup ES₁] [NormedSpace ℝ ES₁] [FiniteDimensional ℝ ES₁]
  [TopologicalSpace HS₁] {J₁ : ModelWithCorners ℝ ES₁ HS₁} [J₁.Boundaryless]
  {S₁ : Type*} [TopologicalSpace S₁] [T2Space S₁] [PreconnectedSpace S₁] [ChartedSpace HS₁ S₁]
  [IsManifold J₁ ∞ S₁] [MulAction A S₁] [ContMDiffSMul IA J₁ ∞ A S₁]
  {ES₂ HS₂ : Type*} [NormedAddCommGroup ES₂] [NormedSpace ℝ ES₂] [FiniteDimensional ℝ ES₂]
  [TopologicalSpace HS₂] {J₂ : ModelWithCorners ℝ ES₂ HS₂} [J₂.Boundaryless]
  {S₂ : Type*} [TopologicalSpace S₂] [T2Space S₂] [PreconnectedSpace S₂] [ChartedSpace HS₂ S₂]
  [IsManifold J₂ ∞ S₂] [MulAction A S₂] [ContMDiffSMul IA J₂ ∞ A S₂]
  {θ₁ : A →* G₁} {s₁ : S₁ → P₁} {θ₂ : A →* G₂} {s₂ : S₂ → P₂}

omit [IT.Boundaryless] [FiniteDimensional ℝ EA] [IA.Boundaryless] [LieGroup IA ∞ A] [CompactSpace A]
  [FiniteDimensional ℝ ES₁] [T2Space S₁] [PreconnectedSpace S₁] [IsManifold J₁ ∞ S₁]
  [ContMDiffSMul IA J₁ ∞ A S₁] in
/-- The moment map `(t, y) ↦ μ₁ (s₁ y)` of the presentation on `T × S₁` maps the neighbourhoods of
`(1, y)` to the neighbourhoods of `μ₁ (s₁ y)` in the moment image. -/
private theorem map_nhds_associatedProd_eq (h₁ : σ₁.IsToricOrbifoldPresentation I₁ π₁ μ₁)
    (hs₁ : IsSliceAlong I₁ IA J₁ IP₁ θ₁ s₁) (y : S₁) :
    map (fun q : AssociatedProd (π₁.comp θ₁) S₁ ↦
        (LinearMap.toContinuousLinearMap (μ₁ (s₁ q.snd)) : StrongDual ℝ ET)) (𝓝 (.mk _ 1 y)) =
      𝓝[range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ ET)]
        (LinearMap.toContinuousLinearMap (μ₁ (s₁ y))) := by
  rw [← h₁.map_nhds_eq_nhdsWithin_range, hs₁.map_nhds_eq fun g x ↦ by rw [h₁.apply_smul_eq]]
  -- `AssociatedProd` is a product as a topological space, with second projection `snd`.
  have hsnd : map (AssociatedProd.snd : AssociatedProd (π₁.comp θ₁) S₁ → S₁) (𝓝 (.mk _ 1 y)) =
      𝓝 y := map_snd_nhds ((1 : T), y)
  rw [← hsnd, Filter.map_map]
  rfl

/-- **Toric orbifolds with slices along a common group are locally isomorphic.** Let
`(σᵢ, πᵢ : Gᵢ → T, μᵢ)`, for `i = 1, 2`, present compact connected symplectic toric orbifolds
`Pᵢ / Kᵢ` for the same compact torus `T`. Let `sᵢ : Sᵢ → Pᵢ` be slices with connected `Sᵢ` along
homomorphisms `θᵢ : A → Gᵢ` from the same compact group, with `π₁ ∘ θ₁ = π₂ ∘ θ₂`. Let `y₁ ∈ S₁` and
`y₂ ∈ S₂` have the same stabilizer in `A`, and let `s₁ y₁` and `s₂ y₂` have the same moment value,
near which the images of `μ₁` and `μ₂` agree. Then there are an open neighbourhood `W` in `𝔱*` of
this value and morphisms of toric orbifolds `φ : P₁ / K₁ → P₂ / K₂` and `ψ : P₂ / K₂ → P₁ / K₁` over
`W` which are inverse to each other over `W`, with `φ [s₁ y₁] = [s₂ y₂]`. -/
theorem exists_isToricOrbifoldIsoOn_of_isSliceAlong
    (h₁ : σ₁.IsToricOrbifoldPresentation I₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I₂ π₂ μ₂)
    (hs₁ : IsSliceAlong I₁ IA J₁ IP₁ θ₁ s₁) (hs₂ : IsSliceAlong I₂ IA J₂ IP₂ θ₂ s₂)
    (hθ : ∀ a, π₁ (θ₁ a) = π₂ (θ₂ a)) {y₁ : S₁} {y₂ : S₂}
    (hstab : stabilizer A y₁ = stabilizer A y₂) (hμ : μ₁ (s₁ y₁) = μ₂ (s₂ y₂))
    (hrange : (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ ET))
      =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ (s₁ y₁)) : StrongDual ℝ ET)]
        range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ ET)) :
    ∃ (W : Set (StrongDual ℝ ET))
      (φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂))
      (ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)),
      IsOpen W ∧ (LinearMap.toContinuousLinearMap (μ₁ (s₁ y₁)) : StrongDual ℝ ET) ∈ W ∧
      IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (ContinuousLinearMap.toLinearMap '' W) φ ψ ∧
      φ (Quotient.mk _ (s₁ y₁)) = Quotient.mk _ (s₂ y₂) := by
  have : Nonempty P₁ := ⟨s₁ y₁⟩
  have : Nonempty S₁ := ⟨y₁⟩
  have : Nonempty S₂ := ⟨y₂⟩
  have := h₁.preconnectedSpace_torus
  have hθ₁ := h₁.contMDiff_hom.comp hs₁.contMDiff_hom
  have hθ₂ := h₂.contMDiff_hom.comp hs₂.contMDiff_hom
  have := AssociatedProd.contMDiffSMul (J := J₁) (S := S₁) (θ := π₁.comp θ₁) hθ₁
  have := AssociatedProd.contMDiffSMul (J := J₂) (S := S₂) (θ := π₂.comp θ₂) hθ₂
  -- The presentations by `T × A` on `T × S₁` and `T × S₂`.
  obtain ⟨Ω₁, χ₁, hΩ₁, hχ₁, hχ₁o, hχ₁s⟩ := h₁.exists_associatedProd_of_isSliceAlong hs₁
  obtain ⟨Ω₂, χ₂, hΩ₂, hχ₂, hχ₂o, hχ₂s⟩ := h₂.exists_associatedProd_of_isSliceAlong hs₂
  -- The stabilizers of the points `(1, y₁)` and `(1, y₂)` are the graph of the same homomorphism.
  have hstab' : stabilizer (T × A) (AssociatedProd.mk (π₁.comp θ₁) 1 y₁) =
      stabilizer (T × A) (AssociatedProd.mk (π₂.comp θ₂) 1 y₂) := by
    ext p
    rw [AssociatedProd.mem_stabilizer_mk_one_iff, AssociatedProd.mem_stabilizer_mk_one_iff, hstab,
      MonoidHom.comp_apply, MonoidHom.comp_apply, hθ]
  obtain ⟨B, hB, hBG, hBS⟩ := hΩ₁.exists_continuousLinearEquiv_of_map_nhds_eq hΩ₂ hstab' hμ (by
    rw [h₁.map_nhds_associatedProd_eq hs₁, h₂.map_nhds_associatedProd_eq hs₂, ← hμ]
    exact nhdsWithin_eq_iff_eventuallyEqSet.2 hrange)
  obtain ⟨Φ, hq, hΦq, hΦG, hΦΩ, hΦν⟩ :=
    hΩ₁.exists_partialDiffeomorph_apply_eq hΩ₂ hstab' hμ B hBS hBG hB
  have h1 := hχ₁s 1 y₁
  have h2 := hχ₂s 1 y₂
  rw [map_one, one_smul] at h1 h2
  have := h₁.exists_isToricOrbifoldIsoOn_of_presentation h₂ hΩ₁ hΩ₂ hχ₁ hχ₁o hχ₂ hχ₂o Φ hΦG hΦΩ
    hΦν hq h1
  rwa [hΦq, h2] at this

end Slice

/-! ### Toric orbifolds with the same labelled polytope -/

variable [CompactSpace T] [IT.Boundaryless] [IP₁.Boundaryless] [I₂.Boundaryless]
  [IP₂.Boundaryless]
  [CompactSpace (Quotient (orbitRel π₁.ker P₁))] [PreconnectedSpace (Quotient (orbitRel π₁.ker P₁))]
  [CompactSpace (Quotient (orbitRel π₂.ker P₂))] [PreconnectedSpace (Quotient (orbitRel π₂.ker P₂))]

/-- **Toric orbifolds with isomorphic isotropy groups and the same moment image are locally
isomorphic.** Let `(σᵢ, πᵢ : Gᵢ → T, μᵢ)`, for `i = 1, 2`, present compact connected symplectic
toric orbifolds `Pᵢ / Kᵢ` for the same compact torus `T`. Let `x₁ ∈ P₁` and `x₂ ∈ P₂` have the same
moment value, near which the images of `μ₁` and `μ₂` agree, and let `θ` be an isomorphism over `T`
from the stabilizer of `x₁` in `G₁` to that of `x₂` in `G₂`. Then there are an open neighbourhood
`W` in `𝔱*` of the moment value and morphisms of toric orbifolds `φ : P₁ / K₁ → P₂ / K₂` and
`ψ : P₂ / K₂ → P₁ / K₁` over `W` which are inverse to each other over `W`, with `φ [x₁] = [x₂]`. -/
theorem exists_isToricOrbifoldIsoOn_of_mulEquiv
    (h₁ : σ₁.IsToricOrbifoldPresentation I₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I₂ π₂ μ₂)
    {x₁ : P₁} {x₂ : P₂} (θ : stabilizer G₁ x₁ ≃ₜ* stabilizer G₂ x₂)
    (hθ : ∀ g, π₂ (θ g : G₂) = π₁ (g : G₁)) (hμ : μ₁ x₁ = μ₂ x₂)
    (hrange : (range fun x ↦ (LinearMap.toContinuousLinearMap (μ₁ x) : StrongDual ℝ ET))
      =ᶠ[𝓝 (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ ET)]
        range fun x ↦ (LinearMap.toContinuousLinearMap (μ₂ x) : StrongDual ℝ ET)) :
    ∃ (W : Set (StrongDual ℝ ET))
      (φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂))
      (ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)),
      IsOpen W ∧ (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ ET) ∈ W ∧
      IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (ContinuousLinearMap.toLinearMap '' W) φ ψ ∧
      φ (Quotient.mk _ x₁) = Quotient.mk _ x₂ := by
  have : T2Space G₁ := I₁.t2Space_of_lieGroup ∞
  have : T2Space G₂ := I₂.t2Space_of_lieGroup ∞
  have := h₁.properSMul
  have := h₂.properSMul
  -- The stabilizers are compact Lie groups, and `θ` is smooth.
  have hK₁ := ProperSMul.isCompact_stabilizer (G := G₁) x₁
  have : CompactSpace (stabilizer G₁ x₁) := isCompact_iff_compactSpace.mp hK₁
  let d₁ := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I₁) hK₁.isClosed
  let d₂ := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I₂)
    (ProperSMul.isCompact_stabilizer (G := G₂) x₂).isClosed
  have := d₁.finiteDimensional
  have := d₂.finiteDimensional
  obtain ⟨V₁, _, _, W₁, _, _, s₁, h0₁, -, hW₁, hs₁, hsx₁⟩ :=
    ProperSMul.exists_isSliceAlong_stabilizer (I := I₁) (IP := IP₁) x₁ d₁
  obtain ⟨V₂, _, _, W₂, _, _, s₂, h0₂, -, hW₂, hs₂, hsx₂⟩ :=
    ProperSMul.exists_isSliceAlong_stabilizer (I := I₂) (IP := IP₂) x₂ d₂
  let _ := d₁.chartedSpace
  let _ := d₂.chartedSpace
  have := d₁.lieGroup
  have := d₂.lieGroup
  have : PreconnectedSpace W₁ := isPreconnected_iff_preconnectedSpace.1 hW₁.isPreconnected
  have : PreconnectedSpace W₂ := isPreconnected_iff_preconnectedSpace.1 hW₂.isPreconnected
  let F₁ := (Lie.lieSubalgebraOfSubgroup (I := I₁) (stabilizer G₁ x₁)).toSubmodule
  let F₂ := (Lie.lieSubalgebraOfSubgroup (I := I₂) (stabilizer G₂ x₂)).toSubmodule
  let e : stabilizer G₁ x₁ ≃* stabilizer G₂ x₂ := θ.toMulEquiv
  have he := Lie.contMDiff_of_continuous_monoidHom (I := 𝓘(ℝ, F₁)) (I' := 𝓘(ℝ, F₂))
    (e : stabilizer G₁ x₁ →* stabilizer G₂ x₂) θ.continuous
  -- The stabilizer of `x₁` acts on the second slice through `θ`.
  let _ := MulAction.compHom W₂ (e : stabilizer G₁ x₁ →* stabilizer G₂ x₂)
  have : ContMDiffSMul 𝓘(ℝ, F₁) 𝓘(ℝ, V₂) ∞ (stabilizer G₁ x₁) W₂ :=
    MulAction.contMDiffSMul_compHom he
  have hs₂' := hs₂.comp_mulEquiv e he
  -- It fixes the origins of both slices.
  have hstab : stabilizer (stabilizer G₁ x₁) (⟨0, h0₁⟩ : W₁) =
      stabilizer (stabilizer G₁ x₁) (⟨0, h0₂⟩ : W₂) := by
    ext a
    rw [← hs₁.apply_mem_stabilizer_iff, ← hs₂'.apply_mem_stabilizer_iff, hsx₁, hsx₂]
    exact iff_of_true a.property (θ a).property
  have := h₁.exists_isToricOrbifoldIsoOn_of_isSliceAlong h₂ hs₁ hs₂' (fun a ↦ (hθ a).symm) hstab
    (by rwa [hsx₁, hsx₂]) (by rwa [hsx₁])
  rwa [hsx₁, hsx₂] at this

/-- **Toric orbifolds with the same labelled moment polytope are locally isomorphic.** Let
`(σᵢ, πᵢ : Gᵢ → T, μᵢ)`, for `i = 1, 2`, present compact connected symplectic toric orbifolds
`Pᵢ / Kᵢ` for the same compact torus `T`, with the same moment polytope, given by a rational simple
presentation `(u, c)`, and the same labels `m j`, the orders of the orbifold isotropy groups over
the open facets. If `x₁ ∈ P₁` and `x₂ ∈ P₂` have the same moment value, then there are an open
neighbourhood `W` in `𝔱*` of this value and morphisms of toric orbifolds `φ : P₁ / K₁ → P₂ / K₂` and
`ψ : P₂ / K₂ → P₁ / K₁` over `W` which are inverse to each other over `W`, with `φ [x₁] = [x₂]`.

The extensions `G₁` and `G₂` of `T` are arbitrary, and so are the dimensions of `P₁` and `P₂`. -/
theorem exists_isToricOrbifoldIsoOn_of_labeled [T2Space T] {N ι : Type*} [AddCommGroup N] [Finite ι]
    {i : N →+ ET} {u : ι → N} {c : ι → ℝ} {m : ι → ℕ}
    (h₁ : σ₁.IsToricOrbifoldPresentation I₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation I₂ π₂ μ₂)
    (hi : Toric.IsIntegralLattice i)
    (hT : ∀ τ : ET, mulInvariantExp (I := IT) (G := T) ((2 * Real.pi) • τ) = 1 ↔ τ ∈ range i)
    (hS : Toric.IsRationalSimple i u c)
    (hΔ₁ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET))
    (hΔ₂ : Toric.facetPolyhedron i u c =
      range fun y ↦ (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET))
    (hm₁ : ∀ y j, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ₁ y) : StrongDual ℝ ET) = {j} →
        Nat.card (stabilizer π₁.ker y) = m j)
    (hm₂ : ∀ y j, activeSet (Toric.facetPairing i u) c
      (LinearMap.toContinuousLinearMap (μ₂ y) : StrongDual ℝ ET) = {j} →
        Nat.card (stabilizer π₂.ker y) = m j)
    {x₁ : P₁} {x₂ : P₂} (hμ : μ₁ x₁ = μ₂ x₂) :
    ∃ (W : Set (StrongDual ℝ ET))
      (φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂))
      (ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)),
      IsOpen W ∧ (LinearMap.toContinuousLinearMap (μ₁ x₁) : StrongDual ℝ ET) ∈ W ∧
      IsToricOrbifoldIsoOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (ContinuousLinearMap.toLinearMap '' W) φ ψ ∧
      φ (Quotient.mk _ x₁) = Quotient.mk _ x₂ := by
  obtain ⟨θ, hθ⟩ :=
    h₁.exists_continuousMulEquiv_stabilizer h₂ hi hT hS hΔ₁ hΔ₂ hm₁ hm₂ hμ
  exact h₁.exists_isToricOrbifoldIsoOn_of_mulEquiv h₂ θ hθ hμ
    (.of_eq (hΔ₁.symm.trans hΔ₂))

end TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation
