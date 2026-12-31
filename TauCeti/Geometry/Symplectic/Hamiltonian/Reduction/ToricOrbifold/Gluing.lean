/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.MomentTwist
import TauCeti.Analysis.Convex.DualHull
import TauCeti.Analysis.Convex.Gluing
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ToricOrbifold.Convexity

/-!
# Gluing local isomorphisms of toric orbifolds

Let `(σ₁, π₁ : G₁ → T, μ₁)` and `(σ₂, π₂ : G₂ → T, μ₂)` present two symplectic toric orbifolds
`P₁ / K₁` and `P₂ / K₂` for the same compact connected torus `T`, where `Kᵢ` is the kernel of `πᵢ`
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation`). The groups `G₁` and `G₂`, and the dimensions
of `P₁` and `P₂`, can be different. Suppose that `P₁ / K₁` is compact and connected, that `P₂ / K₂`
is connected, and that the two orbifolds are isomorphic over a neighbourhood of every moment value
of the first. This file shows that they are isomorphic
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isToricOrbifoldIso_of_forall_exists`), if
the automorphisms of `P₁ / K₁` over open sets of moment values are locally moment twists by
gradients. That the moment images agree, and that `P₂ / K₂` is compact, is part of the conclusion.

The condition on automorphisms holds for the toric orbifolds of Delzant's construction
(`TauCeti.Toric.exists_hasFDerivAt_apply_mk_eq_mk_smul_of_isToricOrbifoldMapOn`), so a connected
toric orbifold which is locally isomorphic to one of these is globally isomorphic to it. This is the
step from local to global in the theorem of Lerman and Tolman that a compact toric orbifold is
determined by its labeled polytope.

**The proof.** Morphisms over two open sets of moment values which agree over the intersection glue
to a morphism over the union (`TauCeti.SmoothTwoForm.exists_isToricOrbifoldMapOn_union`). Let `φ`
and `φ'` be isomorphisms over convex open sets `U` and `V`. Over `U ∩ V` they differ by the
automorphism `φ⁻¹ ∘ φ'` of `P₁ / K₁`, which is locally a gradient twist. The set `U ∩ V` meets the
interior of the moment polytope in a convex set, so this automorphism extends from a given closed
subset of `U ∩ V` to an automorphism `θ` of the whole orbifold
(`TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isToricOrbifoldIso_forall_eq`), and `φ`
can be replaced by `φ ∘ θ`, which agrees with `φ'` there. So local isomorphisms glue across convex
overlaps, and `IsCompact.exists_isOpen_superset_of_convex_glue` gives an isomorphism over a
neighbourhood of the moment polytope of `P₁ / K₁`. As this polytope is closed, the part of
`P₂ / K₂` over it is open and closed, hence everything.

## Main results

* `TauCeti.SmoothTwoForm.exists_isToricOrbifoldMapOn_union`: morphisms of toric orbifolds over two
  open sets of moment values glue if they agree over the intersection.
* `TauCeti.SmoothTwoForm.IsToricOrbifoldPresentation.exists_isToricOrbifoldIso_of_forall_exists`:
  locally isomorphic toric orbifolds are isomorphic, if automorphisms are locally gradient twists.

## References

* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008, Section 7.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339 (the case of manifolds).
-/

public section

noncomputable section

open Function Module MulAction NormedSpace Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

/-! ### Gluing morphisms -/

section Morphisms

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T]
  {G₁ G₂ : Type*} [Group G₁] [Group G₂]
  {E₁ H₁ P₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G₁ P₁]
  {E₂ H₂ P₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G₂ P₂]
  {σ₁ : SmoothTwoForm I₁ P₁} {π₁ : G₁ →* T} {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)}
  {σ₂ : SmoothTwoForm I₂ P₂} {π₂ : G₂ →* T} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}

/-- **Gluing morphisms of toric orbifolds.** Let the moment map of the source be invariant, and let
`U` and `V` be sets of moment values with open preimages. Morphisms `φ` over `U` and `φ'` over `V`
which agree over `U ∩ V` are the restrictions of a morphism over `U ∪ V`. -/
theorem exists_isToricOrbifoldMapOn_union (hμ : ∀ (g : G₁) (x : P₁), μ₁ (g • x) = μ₁ x)
    {U V : Set (Dual ℝ (GroupLieAlgebra IT T))} (hU : IsOpen (μ₁ ⁻¹' U)) (hV : IsOpen (μ₁ ⁻¹' V))
    {φ φ' : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)}
    (hφ : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ)
    (hφ' : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ V φ')
    (h : ∀ x, μ₁ x ∈ U → μ₁ x ∈ V → φ (Quotient.mk _ x) = φ' (Quotient.mk _ x)) :
    ∃ Φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂),
      IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (U ∪ V) Φ ∧
      (∀ x, μ₁ x ∈ U → Φ (Quotient.mk _ x) = φ (Quotient.mk _ x)) ∧
      ∀ x, μ₁ x ∈ V → Φ (Quotient.mk _ x) = φ' (Quotient.mk _ x) := by
  classical
  -- Use `φ` at the classes of the points over `U`, and `φ'` elsewhere.
  let S : Set (Quotient (orbitRel π₁.ker P₁)) := Quotient.mk _ '' (μ₁ ⁻¹' U)
  have hS (x : P₁) : Quotient.mk _ x ∈ S ↔ μ₁ x ∈ U := by
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ mem_image_of_mem _ hx⟩
    obtain ⟨k, rfl⟩ := MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 hyx
    rwa [Subgroup.smul_def, hμ]
  have hΦU (x : P₁) (hx : μ₁ x ∈ U) : S.piecewise φ φ' (Quotient.mk _ x) = φ (Quotient.mk _ x) :=
    piecewise_eq_of_mem _ _ _ ((hS x).2 hx)
  have hΦV (x : P₁) (hx : μ₁ x ∈ V) :
      S.piecewise φ φ' (Quotient.mk _ x) = φ' (Quotient.mk _ x) := by
    by_cases hxU : μ₁ x ∈ U
    · rw [hΦU x hxU, h x hxU hx]
    · exact piecewise_eq_of_notMem _ _ _ (mt (hS x).1 hxU)
  refine ⟨S.piecewise φ φ', ?_, hΦU, hΦV⟩
  rw [union_eq_iUnion, isToricOrbifoldMapOn_iUnion_iff, Bool.forall_bool]
  exact ⟨hφ'.congr hV hμ hΦV, hφ.congr hU hμ hΦU⟩

/-! ### Isomorphisms over a set of moment values -/

variable [FiniteDimensional ℝ ET] {U V : Set (StrongDual ℝ ET)}
  {φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)}
  {ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)}

/-- A set of moment values, given in the continuous dual, read in the algebraic dual. -/
private theorem mem_image_toLinearMap_iff {ν : Dual ℝ (GroupLieAlgebra IT T)} :
    ν ∈ (ContinuousLinearMap.toLinearMap '' U : Set (Dual ℝ (GroupLieAlgebra IT T))) ↔
      (LinearMap.toContinuousLinearMap ν : StrongDual ℝ ET) ∈ U := by
  -- `GroupLieAlgebra IT T` is the tangent space of `T` at `1`, which is `ET` by definition.
  exact ⟨fun ⟨_, hc, h⟩ ↦ h ▸ hc, fun h ↦ ⟨_, h, rfl⟩⟩

/-- The morphisms `φ : P₁ / K₁ → P₂ / K₂` and `ψ : P₂ / K₂ → P₁ / K₁` over the set `U` of moment
values are inverse to each other over `U`. -/
private structure IsIsoOver (σ₁ : SmoothTwoForm I₁ P₁) (π₁ : G₁ →* T)
    (μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)) (σ₂ : SmoothTwoForm I₂ P₂) (π₂ : G₂ →* T)
    (μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)) (U : Set (StrongDual ℝ ET))
    (φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂))
    (ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)) : Prop where
  map : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (ContinuousLinearMap.toLinearMap '' U) φ
  inv : IsToricOrbifoldMapOn σ₂ π₂ μ₂ σ₁ π₁ μ₁ (ContinuousLinearMap.toLinearMap '' U) ψ
  left_inv (x : P₁) (hx : LinearMap.toContinuousLinearMap (μ₁ x) ∈ U) :
    ψ (φ (Quotient.mk _ x)) = Quotient.mk _ x
  right_inv (y : P₂) (hy : LinearMap.toContinuousLinearMap (μ₂ y) ∈ U) :
    φ (ψ (Quotient.mk _ y)) = Quotient.mk _ y

private theorem IsIsoOver.mono (h : IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ ψ) (hVU : V ⊆ U) :
    IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ V φ ψ where
  map := h.map.mono (image_mono hVU)
  inv := h.inv.mono (image_mono hVU)
  left_inv x hx := h.left_inv x (hVU hx)
  right_inv y hy := h.right_inv y (hVU hy)

end Morphisms

/-! ### Gluing isomorphisms -/

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ET HT : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] [FiniteDimensional ℝ ET]
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT}
  {T : Type*} [TopologicalSpace T] [ChartedSpace HT T] [CommGroup T] [LieGroup IT ∞ T] [T2Space T]
  {EG₁ HG₁ : Type*} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
  [TopologicalSpace HG₁] {J₁ : ModelWithCorners ℝ EG₁ HG₁} [J₁.Boundaryless]
  {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace HG₁ G₁] [Group G₁] [LieGroup J₁ ∞ G₁]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G₁ P₁] [ContMDiffSMul J₁ I₁ ∞ G₁ P₁]
  {EG₂ HG₂ : Type*} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
  [TopologicalSpace HG₂] {J₂ : ModelWithCorners ℝ EG₂ HG₂}
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace HG₂ G₂] [Group G₂] [LieGroup J₂ ∞ G₂]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {P₂ : Type*} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G₂ P₂] [ContMDiffSMul J₂ I₂ ∞ G₂ P₂]
  {σ₁ : SmoothTwoForm I₁ P₁} {π₁ : G₁ →* T} {μ₁ : P₁ → Dual ℝ (GroupLieAlgebra IT T)}
  {σ₂ : SmoothTwoForm I₂ P₂} {π₂ : G₂ →* T} {μ₂ : P₂ → Dual ℝ (GroupLieAlgebra IT T)}
  {U V : Set (StrongDual ℝ ET)}
  {φ φ' : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂)}
  {ψ ψ' : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)}

namespace IsIsoOver

omit [T2Space T] [J₁.Boundaryless] [I₁.Boundaryless] in
/-- Isomorphisms over open sets `U` and `V` which agree over `U ∩ V` glue to one over `U ∪ V`. -/
private theorem exists_union (h : IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ ψ)
    (h' : IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ V φ' ψ')
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂)
    (hU : IsOpen U) (hV : IsOpen V)
    (heq : ∀ x, LinearMap.toContinuousLinearMap (μ₁ x) ∈ U →
      LinearMap.toContinuousLinearMap (μ₁ x) ∈ V → φ (Quotient.mk _ x) = φ' (Quotient.mk _ x)) :
    ∃ Φ Ψ, IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ (U ∪ V) Φ Ψ := by
  have hpre₁ {W : Set (StrongDual ℝ ET)} (hW : IsOpen W) :
      IsOpen (μ₁ ⁻¹' (ContinuousLinearMap.toLinearMap '' W)) := by
    convert hW.preimage h₁.contMDiff_toContinuousLinearMap.continuous using 1
    exact ext fun _ ↦ mem_image_toLinearMap_iff
  have hpre₂ {W : Set (StrongDual ℝ ET)} (hW : IsOpen W) :
      IsOpen (μ₂ ⁻¹' (ContinuousLinearMap.toLinearMap '' W)) := by
    convert hW.preimage h₂.contMDiff_toContinuousLinearMap.continuous using 1
    exact ext fun _ ↦ mem_image_toLinearMap_iff
  -- The inverses agree over `U ∩ V` as well.
  have heq' (y : P₂) (hyU : LinearMap.toContinuousLinearMap (μ₂ y) ∈ U)
      (hyV : LinearMap.toContinuousLinearMap (μ₂ y) ∈ V) :
      ψ (Quotient.mk _ y) = ψ' (Quotient.mk _ y) := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (ψ' (Quotient.mk _ y))
    have hμ := h'.inv.apply_eq (mem_image_toLinearMap_iff.2 hyV) hx.symm
    rw [hμ] at hyU hyV
    rw [← hx, ← h'.right_inv y (hμ ▸ hyV), ← hx, ← heq x hyU hyV, h.left_inv x hyU]
  obtain ⟨Φ, hΦ, hΦU, hΦV⟩ := exists_isToricOrbifoldMapOn_union h₁.apply_smul_eq (hpre₁ hU)
    (hpre₁ hV) h.map h'.map fun x hxU hxV ↦
      heq x (mem_image_toLinearMap_iff.1 hxU) (mem_image_toLinearMap_iff.1 hxV)
  obtain ⟨Ψ, hΨ, hΨU, hΨV⟩ := exists_isToricOrbifoldMapOn_union h₂.apply_smul_eq (hpre₂ hU)
    (hpre₂ hV) h.inv h'.inv fun y hyU hyV ↦
      heq' y (mem_image_toLinearMap_iff.1 hyU) (mem_image_toLinearMap_iff.1 hyV)
  simp only [mem_image_toLinearMap_iff] at hΦU hΦV hΨU hΨV
  replace hΦ := hΦ.mono (image_union ContinuousLinearMap.toLinearMap U V).le
  replace hΨ := hΨ.mono (image_union ContinuousLinearMap.toLinearMap U V).le
  refine ⟨Φ, Ψ, hΦ, hΨ, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Quotient.exists_rep (Φ (Quotient.mk _ x))
    have hμ := hΦ.apply_eq (mem_image_toLinearMap_iff.2 hx) hy.symm
    rcases hx with hx | hx
    · rw [← hy, hΨU y (hμ ▸ hx), hy, hΦU x hx, h.left_inv x hx]
    · rw [← hy, hΨV y (hμ ▸ hx), hy, hΦV x hx, h'.left_inv x hx]
  · obtain ⟨x, hx⟩ := Quotient.exists_rep (Ψ (Quotient.mk _ y))
    have hμ := hΨ.apply_eq (mem_image_toLinearMap_iff.2 hy) hx.symm
    rcases hy with hy | hy
    · rw [← hx, hΦU x (hμ ▸ hy), hx, hΨU y hy, h.right_inv y hy]
    · rw [← hx, hΦV x (hμ ▸ hy), hx, hΨV y hy, h'.right_inv y hy]

omit [T2Space T] [TopologicalSpace G₂] [FiniteDimensional ℝ E₂] in
/-- Precomposing an isomorphism over `U` with an automorphism of the first orbifold gives an
isomorphism over `U`. -/
private theorem comp_iso (h : IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ ψ)
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁)
    {θ : Quotient (orbitRel π₁.ker P₁) ≃ Quotient (orbitRel π₁.ker P₁)}
    (hθ : IsToricOrbifoldIso σ₁ π₁ μ₁ σ₁ π₁ μ₁ θ) :
    IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ U (φ ∘ θ) (θ.symm ∘ ψ) where
  map := h.map.comp (hθ.isToricOrbifoldMapOn _) h₁.surjective_hom
  inv := ((hθ.symm h₁ h₁).isToricOrbifoldMapOn _).comp h.inv h₁.surjective_hom
  left_inv x hx := by
    obtain ⟨x', hx'⟩ := Quotient.exists_rep (θ (Quotient.mk _ x))
    rw [comp_apply, comp_apply, θ.symm_apply_eq, ← hx']
    exact h.left_inv x' (hθ.apply_eq hx'.symm ▸ hx)
  right_inv y hy := by rw [comp_apply, comp_apply, θ.apply_symm_apply, h.right_inv y hy]

variable [CompactSpace T] [PreconnectedSpace T] [CompactSpace (Quotient (orbitRel π₁.ker P₁))]
  [PreconnectedSpace (Quotient (orbitRel π₁.ker P₁))]

/-- **Gluing across a convex overlap.** If the automorphisms of `P₁ / K₁` over open sets of moment
values are locally moment twists by gradients, isomorphisms over convex open sets `U` and `V` give
one over a neighbourhood of `A ∪ B`, for all closed `A ⊆ U` and `B ⊆ V`. -/
private theorem exists_superset_union (h : IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ ψ)
    (h' : IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ V φ' ψ')
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂)
    (haut : ∀ (W : Set (StrongDual ℝ ET))
      (α : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₁.ker P₁)), IsOpen W →
      IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₁ π₁ μ₁ (ContinuousLinearMap.toLinearMap '' W) α →
      ∀ x, LinearMap.toContinuousLinearMap (μ₁ x) ∈ W →
        ∃ O : Set (StrongDual ℝ ET), IsOpen O ∧ LinearMap.toContinuousLinearMap (μ₁ x) ∈ O ∧
          ∃ (k : StrongDual ℝ ET → ET) (F : StrongDual ℝ ET → ℝ), ContDiffOn ℝ ∞ k O ∧
            (∀ c ∈ O, HasFDerivAt F (inclusionInDoubleDual ℝ ET (k c)) c) ∧
            ∀ y, LinearMap.toContinuousLinearMap (μ₁ y) ∈ O →
              α (Quotient.mk _ y) = h₁.momentTwist k (Quotient.mk _ y))
    (hU : IsOpen U) (hV : IsOpen V) (hUc : Convex ℝ U) (hVc : Convex ℝ V)
    {A B : Set (StrongDual ℝ ET)} (hA : IsClosed A) (hB : IsClosed B) (hAU : A ⊆ U) (hBV : B ⊆ V) :
    ∃ O, IsOpen O ∧ A ∪ B ⊆ O ∧ ∃ Φ Ψ, IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ O Φ Ψ := by
  -- Shrink `U` and `V`, so that the closures meet in a closed subset of `U ∩ V`.
  obtain ⟨U', hU', hAU', hU'U⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨V', hV', hBV', hV'V⟩ := normal_exists_closure_subset hB hV hBV
  -- Over `U ∩ V` the two isomorphisms differ by the automorphism `ψ ∘ φ'` of `P₁ / K₁`.
  have hα : IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₁ π₁ μ₁
      (ContinuousLinearMap.toLinearMap '' (U ∩ V)) (ψ ∘ φ') :=
    (h.mono inter_subset_left).inv.comp (h'.mono inter_subset_right).map h₂.surjective_hom
  obtain ⟨θ, O, -, hθ, -, hO, -, -, hθα, -⟩ := h₁.exists_isToricOrbifoldIso_forall_eq
    (hU.inter hV) (isClosed_closure.inter isClosed_closure) (inter_subset_inter hU'U hV'V)
    (fun hne ↦ (((hUc.inter hVc).inter
      (LinearMap.convex_range_toContinuousLinearMap_iff.2 h₁.convex_range).interior)
        |>.isSimplyConnected hne))
    (haut _ _ (hU.inter hV) hα)
  -- `φ ∘ θ` agrees with `φ'` over the intersection of the closures.
  refine ⟨U' ∪ V', hU'.union hV', union_subset_union hAU' hBV',
    ((h.comp_iso h₁ hθ).mono (subset_closure.trans hU'U)).exists_union
      (h'.mono (subset_closure.trans hV'V)) h₁ h₂ hU' hV' fun x hxU hxV ↦ ?_⟩
  have hxU' := hU'U (subset_closure hxU)
  have hxV' := hV'V (subset_closure hxV)
  obtain ⟨y, hy⟩ := Quotient.exists_rep (φ' (Quotient.mk _ x))
  have hμ := h'.map.apply_eq (mem_image_toLinearMap_iff.2 hxV') hy.symm
  rw [comp_apply, hθα x (hO ⟨subset_closure hxU, subset_closure hxV⟩), comp_apply, ← hy,
    h.right_inv y (hμ ▸ hxU')]

end IsIsoOver

namespace IsToricOrbifoldPresentation

variable [CompactSpace T] [PreconnectedSpace T] [CompactSpace (Quotient (orbitRel π₁.ker P₁))]
  [PreconnectedSpace (Quotient (orbitRel π₁.ker P₁))]
  [PreconnectedSpace (Quotient (orbitRel π₂.ker P₂))]

/-- **Locally isomorphic toric orbifolds are isomorphic.** Let `(σᵢ, πᵢ : Gᵢ → T, μᵢ)`, for
`i = 1, 2`, present two symplectic toric orbifolds `Pᵢ / Kᵢ` for a compact connected torus `T`,
where `Kᵢ` is the kernel of `πᵢ`. Let `P₁ / K₁` be nonempty, compact and connected, and `P₂ / K₂`
connected. Suppose that

* `haut`: every morphism from `P₁ / K₁` to itself over an open set of moment values is near each of
  these values the moment twist of a smooth gradient;
* `hloc`: every moment value of `P₁ / K₁` has an open neighbourhood `U` with morphisms of toric
  orbifolds `φ : P₁ / K₁ → P₂ / K₂` and `ψ : P₂ / K₂ → P₁ / K₁` over `U`, inverse to each other
  over `U`.

Then the toric orbifolds `P₁ / K₁` and `P₂ / K₂` are isomorphic. In particular `P₂ / K₂` is compact,
and the moment images agree (`TauCeti.SmoothTwoForm.IsToricOrbifoldIso.range_eq`). -/
theorem exists_isToricOrbifoldIso_of_forall_exists [Nonempty P₁]
    (h₁ : σ₁.IsToricOrbifoldPresentation J₁ π₁ μ₁) (h₂ : σ₂.IsToricOrbifoldPresentation J₂ π₂ μ₂)
    (haut : ∀ (W : Set (StrongDual ℝ ET))
      (α : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₁.ker P₁)), IsOpen W →
      IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₁ π₁ μ₁ (ContinuousLinearMap.toLinearMap '' W) α →
      ∀ x, LinearMap.toContinuousLinearMap (μ₁ x) ∈ W →
        ∃ O : Set (StrongDual ℝ ET), IsOpen O ∧ LinearMap.toContinuousLinearMap (μ₁ x) ∈ O ∧
          ∃ (k : StrongDual ℝ ET → ET) (F : StrongDual ℝ ET → ℝ), ContDiffOn ℝ ∞ k O ∧
            (∀ c ∈ O, HasFDerivAt F (inclusionInDoubleDual ℝ ET (k c)) c) ∧
            ∀ y, LinearMap.toContinuousLinearMap (μ₁ y) ∈ O →
              α (Quotient.mk _ y) = h₁.momentTwist k (Quotient.mk _ y))
    (hloc : ∀ x : P₁, ∃ (U : Set (StrongDual ℝ ET))
      (φ : Quotient (orbitRel π₁.ker P₁) → Quotient (orbitRel π₂.ker P₂))
      (ψ : Quotient (orbitRel π₂.ker P₂) → Quotient (orbitRel π₁.ker P₁)),
      IsOpen U ∧ LinearMap.toContinuousLinearMap (μ₁ x) ∈ U ∧
      IsToricOrbifoldMapOn σ₁ π₁ μ₁ σ₂ π₂ μ₂ (ContinuousLinearMap.toLinearMap '' U) φ ∧
      IsToricOrbifoldMapOn σ₂ π₂ μ₂ σ₁ π₁ μ₁ (ContinuousLinearMap.toLinearMap '' U) ψ ∧
      (∀ y, LinearMap.toContinuousLinearMap (μ₁ y) ∈ U →
        ψ (φ (Quotient.mk _ y)) = Quotient.mk _ y) ∧
      ∀ y, LinearMap.toContinuousLinearMap (μ₂ y) ∈ U →
        φ (ψ (Quotient.mk _ y)) = Quotient.mk _ y) :
    ∃ φ : Quotient (orbitRel π₁.ker P₁) ≃ Quotient (orbitRel π₂.ker P₂),
      IsToricOrbifoldIso σ₁ π₁ μ₁ σ₂ π₂ μ₂ φ := by
  set p₁ : P₁ → StrongDual ℝ ET := fun x ↦ LinearMap.toContinuousLinearMap (μ₁ x)
  have hcompact : IsCompact (range p₁) := h₁.isCompact_range_toContinuousLinearMap
  -- The local isomorphisms glue to one over a neighbourhood `O` of the moment polytope.
  obtain ⟨O, hO, hp₁O, Φ, Ψ, hΦ⟩ := hcompact.exists_isOpen_superset_of_convex_glue
    (L := fun U ↦ ∃ φ ψ, IsIsoOver σ₁ π₁ μ₁ σ₂ π₂ μ₂ U φ ψ)
    (LinearMap.convex_range_toContinuousLinearMap_iff.2 h₁.convex_range) (range_nonempty p₁)
    (fun _ _ hVU ⟨φ, ψ, h⟩ ↦ ⟨φ, ψ, h.mono hVU⟩)
    (forall_mem_range.2 fun x ↦
      let ⟨U, φ, ψ, hU, hxU, hφ, hψ, hl, hr⟩ := hloc x
      ⟨U, hU, hxU, φ, ψ, hφ, hψ, hl, hr⟩)
    fun _ _ hU hV hUc hVc ⟨_, _, h⟩ ⟨_, _, h'⟩ _ _ hA hB hAU hBV ↦
      h.exists_superset_union h' h₁ h₂ haut hU hV hUc hVc hA hB hAU hBV
  have hall₁ (x : P₁) : p₁ x ∈ O := hp₁O (mem_range_self x)
  -- The part of `P₂ / K₂` over `O` is the part over the polytope, so it is open and closed.
  have hall₂ (y : P₂) : LinearMap.toContinuousLinearMap (μ₂ y) ∈ O := by
    obtain ⟨μ', hμ'⟩ := h₂.exists_forall_quotientMk_eq
    have hc := h₂.continuous_toContinuousLinearMap_quotient hμ'
    have hpre : (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ ET)) ⁻¹' O =
        (fun q ↦ (LinearMap.toContinuousLinearMap (μ' q) : StrongDual ℝ ET)) ⁻¹' range p₁ := by
      refine Subset.antisymm (fun q ↦ ?_) (preimage_mono hp₁O)
      induction q using Quotient.inductionOn with | h y =>
      intro hy
      obtain ⟨x, hx⟩ := Quotient.exists_rep (Ψ (Quotient.mk _ y))
      rw [mem_preimage, hμ'] at hy ⊢
      exact ⟨x, congrArg (fun ν ↦ (LinearMap.toContinuousLinearMap ν : StrongDual ℝ ET))
        (hΦ.inv.apply_eq (mem_image_toLinearMap_iff.2 hy) hx.symm).symm⟩
    obtain ⟨x₀⟩ := ‹Nonempty P₁›
    obtain ⟨y₀, hy₀⟩ := Quotient.exists_rep (Φ (Quotient.mk _ x₀))
    have huniv := IsClopen.eq_univ ⟨hpre ▸ hcompact.isClosed.preimage hc, hO.preimage hc⟩
      ⟨Quotient.mk _ y₀, by
        rw [mem_preimage, hμ', ← hΦ.map.apply_eq (mem_image_toLinearMap_iff.2 (hall₁ x₀)) hy₀.symm]
        exact hall₁ x₀⟩
    have := huniv.ge (mem_univ (Quotient.mk _ y))
    rwa [mem_preimage, hμ'] at this
  have hmem (x : P₁) := mem_image_toLinearMap_iff.2 (hall₁ x)
  refine ⟨⟨Φ, Ψ, fun q ↦ ?_, fun q ↦ ?_⟩, ⟨isOrbitSpaceSymplecticMap_iff.2 fun x ↦
    hΦ.map.exists_lift (hmem x), fun hg _ _ hx ↦ hΦ.map.mk_smul hg (hmem _) hx,
    fun hx ↦ hΦ.map.apply_eq (hmem _) hx⟩⟩
  · induction q using Quotient.inductionOn with | h x => exact hΦ.left_inv x (hall₁ x)
  · induction q using Quotient.inductionOn with | h y => exact hΦ.right_inv y (hall₂ y)

end IsToricOrbifoldPresentation

end TauCeti.SmoothTwoForm
