/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
public import TauCeti.AlgebraicTopology.Cohomology.TorusBorel.Homotopy
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Localization

/-!
# The localization theorem at the finite Borel stages

Let `T = (S¹)^ι` be the torus of a finite type `ι`, acting continuously on a compact Hausdorff
space `M`, and let `ETₙ ×_T M → (CPⁿ)^ι` be the `n`-th finite Borel construction
(`TauCeti.ComplexProjectiveSpace.TorusBorel`). Write `pᵢ : (CPⁿ)^ι → CPⁿ` for the projections and
`c ∈ H²(CPⁿ; ℤ)` for the first Chern class of the Hopf line, so that a weight `a ∈ ℤ^ι` has the
class `∑ᵢ aᵢ pᵢ^* c ∈ H²((CPⁿ)^ι; ℤ)`.

Suppose that the fixed locus of `M` has an invariant open neighbourhood `V` which retracts onto a
space `A` with trivial action through equivariant maps: continuous equivariant maps `i : A → V`
and `r : V → A` with `r ∘ i = id`, and a homotopy from `i ∘ r` to the identity of `V` through
equivariant maps. For instance `A` is the fixed locus itself, and `V` an equivariant tubular
neighbourhood of it. The Borel construction of `A` is the product `(CPⁿ)^ι × A`, and the Borel map

`β : (CPⁿ)^ι × A → ETₙ ×_T M`, `(x, v) ↦ [x, i v]`,

compares the equivariant cohomology of `M` with that of its fixed locus. This file proves the
localization theorem of Atiyah–Bott and Quillen for `β` at the finite stages: there are finitely
many nonzero weights, independent of `n`, whose product `e` kills the kernel and the cokernel of
the pullback `β^* : H*(ETₙ ×_T M; ℤ) → H*((CPⁿ)^ι × A; ℤ)`
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_mul_of_retraction`,
in the namespace `TauCeti.ComplexProjectiveSpace`). That is,

* if `β^* y = 0`, then `π^* e * y = 0`, for the projection `π : ETₙ ×_T M → (CPⁿ)^ι`;
* for every class `z` of `(CPⁿ)^ι × A`, the product `pr₁^* e * z` lies in the image of `β^*`.

The map `β` factors through the Borel construction of `V`. The restriction from `M` to `V` has
kernel and cokernel killed by such a product of weights
(`exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_mul`), and the Borel map
of the retraction `(CPⁿ)^ι × A → ETₙ ×_T V` induces isomorphisms in every degree
(`isIso_singularCohomologyMap_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm`), both in the
namespace `TauCeti.ComplexProjectiveSpace`, hence a bijection of cohomology rings
(`TopCat.bijective_singularCohomologyAlgHom`) under which the projection of `ETₙ ×_T V` to
`(CPⁿ)^ι` becomes the first projection of the product.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, §III.3.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap Metric MonoidalCategory TauCeti.AssociatedBundle

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι] {M : Type} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-- **The localization theorem at the finite Borel stages.** Let the torus `T = (S¹)^ι` act
continuously on a compact Hausdorff space `M`, and let `V ⊆ M` be an invariant open set containing
every fixed point which retracts onto a space `A` with trivial action through equivariant maps:
`i : A → V` and `r : V → A` are continuous and equivariant, `r ∘ i = id`, and a homotopy through
equivariant maps joins `i ∘ r` to the identity of `V`. Then there are finitely many nonzero weights
`a¹, …, aʳ ∈ ℤ^ι`, with product `e = ∏ⱼ (∑ᵢ aʲᵢ pᵢ^* c)` in the integral cohomology ring of
`(CPⁿ)^ι`, such that for every `n` the pullback along the Borel map
`β : (CPⁿ)^ι × A → ETₙ ×_T M`, `(x, v) ↦ [x, i v]`, has kernel and cokernel killed by `e`:

* if `β^* y = 0`, then `π^* e * y = 0`;
* for every class `z` of `(CPⁿ)^ι × A`, the product `pr₁^* e * z` lies in the image of `β^*`.

The weights do not depend on `n`. -/
theorem exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_mul_of_retraction
    [CompactSpace M] [T2Space M] (V : SubMulAction (ι → sphere (0 : ℂ) 1) M)
    (hV : IsOpen (V : Set M)) (hfix : ∀ v : M, (∀ t : ι → sphere (0 : ℂ) 1, t • v = v) → v ∈ V)
    {A : Type} [TopologicalSpace A] [MulAction (ι → sphere (0 : ℂ) 1) A]
    [ContinuousSMul (ι → sphere (0 : ℂ) 1) A] (hA : ∀ (t : ι → sphere (0 : ℂ) 1) (v : A), t • v = v)
    (i : A →[ι → sphere (0 : ℂ) 1] V) (r : V →[ι → sphere (0 : ℂ) 1] A) (hi : Continuous i)
    (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
    (hH : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : V), H (s, t • v) = t • H (s, v)) :
    ∃ l : List (ι → ℤ), (∀ a ∈ l, a ≠ 0) ∧ ∀ n : ℕ,
      (∀ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap i ∘
              (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hA).symm,
              (continuous_totalSpaceMap i hi).comp (Homeomorph.continuous _)⟩ ≫
            TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n)) V.subtype,
              continuous_totalSpaceMap _ continuous_subtypeVal⟩) y = 0 →
        TopCat.singularCohomologyAlgHom
          (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M)
          (l.map fun a ↦ DirectSum.of _ 2
            ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
              (∑ i, a i • TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
                (hopfLineFirstChernClass n)))).prod * y = 0) ∧
      ∀ z, ∃ y, TopCat.singularCohomologyAlgHom (k := ℤ)
          (TopCat.ofHom ⟨totalSpaceMap i ∘
              (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hA).symm,
              (continuous_totalSpaceMap i hi).comp (Homeomorph.continuous _)⟩ ≫
            TopCat.ofHom ⟨totalSpaceMap (P := MapFiber (torusModelProj ι n)) V.subtype,
              continuous_totalSpaceMap _ continuous_subtypeVal⟩) y =
          TopCat.singularCohomologyAlgHom
            (TopCat.ofHom (ContinuousMap.fst : C((ι → ComplexProjectiveSpace n) × A, _)))
            (l.map fun a ↦ DirectSum.of _ 2
              ((TopCat.of (ι → ComplexProjectiveSpace n)).uliftIntegralCohomologyEquiv 2
                (∑ i, a i • TopCat.singularCohomologyMap
                  (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i))
                  2 (hopfLineFirstChernClass n)))).prod * z := by
  obtain ⟨l, hl0, hl⟩ :=
    exists_forall_ne_zero_mul_eq_zero_and_exists_singularCohomologyAlgHom_eq_mul V hV hfix
  refine ⟨l, hl0, fun n ↦ ?_⟩
  obtain ⟨hker, hcoker⟩ := hl n
  -- The Borel map of the retraction induces a bijection of cohomology rings. The cohomology ring
  -- is formed with the `ℤ`-linear structure `ModuleCat.instLinear` of the category of `ℤ`-modules.
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  have hbij := TopCat.bijective_singularCohomologyAlgHom (k := ℤ) _
    (isIso_singularCohomologyMap_totalSpaceMap_comp_prodHomeomorphOfTrivial_symm (n := n) ℤ ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) hA i r hi hr hri H hH)
  -- Under it, the projection of `ETₙ ×_T V` becomes the first projection of the product.
  have hproj : TopCat.ofHom ⟨totalSpaceMap i ∘
        (prodHomeomorphOfTrivial (MapFiber (torusModelProj ι n)) hA).symm,
        (continuous_totalSpaceMap i hi).comp (Homeomorph.continuous _)⟩ ≫
      projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) V =
      TopCat.ofHom (ContinuousMap.fst : C((ι → ComplexProjectiveSpace n) × A, _)) := by
    refine TopCat.ext fun x ↦ ?_
    simp only [CategoryTheory.comp_apply, TopCat.hom_ofHom, ContinuousMap.coe_mk,
      Function.comp_apply, totalSpaceMap_proj, ContinuousMap.fst_apply]
    exact (fst_prodHomeomorphOfTrivial hA _).symm.trans
      (congrArg Prod.fst ((prodHomeomorphOfTrivial _ hA).apply_symm_apply x))
  refine ⟨fun y hy ↦ hker y (hbij.1 ?_), fun z ↦ ?_⟩
  · rwa [map_zero, ← AlgHom.comp_apply, ← TopCat.singularCohomologyAlgHom_comp]
  · obtain ⟨w, rfl⟩ := hbij.2 z
    obtain ⟨y, hy⟩ := hcoker w
    refine ⟨y, ?_⟩
    rw [TopCat.singularCohomologyAlgHom_comp, AlgHom.comp_apply, hy, map_mul, ← hproj,
      TopCat.singularCohomologyAlgHom_comp, AlgHom.comp_apply]

end TauCeti.ComplexProjectiveSpace
