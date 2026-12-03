/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Prod.FirstChernClass
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Topology.VectorBundle.Complex.Structure
public import TauCeti.Topology.VectorBundle.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Complex vector bundles from smooth complex structures are smooth

Let `V` be a `C^n` real vector bundle over a manifold `B`, with finite-dimensional model fibre `F`,
and let `J` be a continuous complex structure on `V`
(`TauCeti.Bundle.ContinuousComplexStructure`), so that the fibres of `V`, with `J` as
multiplication by `i`, form a complex vector bundle `J.Fiber` with model fibre a complex space `G`
(`TauCeti.Bundle.ContinuousComplexStructure.vectorPrebundle`). This file shows that when `J` is a
`C^n` section of the endomorphism bundle of `V`, the underlying real vector bundle of `J.Fiber` is
a `C^n` vector bundle
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiffVectorBundle_restrictScalars`).

The coordinate changes of `J.Fiber` between its preferred trivializations at `b₀` and `b₁` are,
on the overlap of their base sets,

`b ↦ φ₁⁻¹ ∘ (A₁ b)⁻¹ ∘ g₀₁ b ∘ A₀ b ∘ φ₀`

(`TauCeti.Bundle.ContinuousComplexStructure.coordChangeL_trivializationAt_apply`), where `g₀₁` is
the coordinate change of `V`, `φ₀` and `φ₁` are fixed real-linear identifications of `G` with `F`,
and `Aᵢ b = (1 - J' b ∘ J' bᵢ) / 2` is built from `J' b`, the value of `J` read in the
trivialization of `V` at `bᵢ` (`TauCeti.Bundle.ContinuousComplexStructure.complexLinearPart`).
When `J` is `C^n`, so is `J' b` on the base set of that trivialization
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiffOn_coord`), hence so is `Aᵢ b`
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiffOn_complexLinearPart`); inversion is analytic
on the invertible operators (`contDiffAt_ringInverse`), so `(Aᵢ b)⁻¹` is `C^n` where `Aᵢ b` is
invertible (`TauCeti.Bundle.ContinuousComplexStructure.contMDiffOn_inverse_complexLinearPart`),
and `g₀₁` is `C^n` because `V` is a `C^n` vector bundle.

For an almost complex manifold `(M, J)` with `J` of class `C^n`, this makes the tangent bundle
with `J` as multiplication by `i` a complex vector bundle whose underlying real bundle is `C^n`
(`TauCeti.ContMDiffAlmostComplexStructure.contMDiffVectorBundle_restrictScalars`).

Over a compact surface, the first Chern class of a complex vector bundle is additive under direct
sums when the underlying real bundles are `C^n`, `n ≥ 1`
(`TauCeti.firstChernClass_prod_eq_add_of_finrank_le_two`). With the result above this applies to
the complex vector bundles given by `C^n` complex structures:
`c₁(J₁.Fiber ⊕ J₂.Fiber) = c₁(J₁.Fiber) + c₁(J₂.Fiber)`
(`TauCeti.Bundle.ContinuousComplexStructure.firstChernClass_prod_eq_add_of_finrank_le_two`). This
is the form in which the Whitney sum formula enters the adjunction formula for an embedded
pseudoholomorphic curve `u : Σ → X`: the restriction of `(TX, J)` to the curve is the sum of the
tangent bundle of `Σ` and of the normal bundle with the induced complex structure, both given by
complex structures on real bundles.

## Main results

* `TauCeti.Bundle.ContinuousComplexStructure.contMDiffOn_coord`: a `C^n` complex structure read in
  a trivialization of `V` is `C^n` on its base set.
* `TauCeti.Bundle.ContinuousComplexStructure.contMDiffVectorBundle_restrictScalars`: the complex
  vector bundle given by a `C^n` complex structure on a `C^n` real vector bundle is a `C^n` real
  vector bundle.
* `TauCeti.ContMDiffAlmostComplexStructure.contMDiffVectorBundle_restrictScalars`: the same for the
  tangent bundle of a manifold with a `C^n` almost complex structure.
* `TauCeti.Bundle.ContinuousComplexStructure.firstChernClass_prod_eq_add_of_finrank_le_two`: the
  Whitney sum formula for `c₁` over a surface, for complex vector bundles given by `C^n` complex
  structures.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (complex vector bundles as real vector bundles with a complex structure,
  and the Whitney product formula).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.1 (the tangent bundle of an almost complex manifold as a complex vector bundle) and
  Theorem 2.6.4 (the adjunction formula).
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V IB] (J : ContinuousComplexStructure F V)

omit [FiniteDimensional ℝ F] in
/-- **A `C^n` complex structure read in a trivialization is `C^n`.** If `J` is a `C^n` section of
the endomorphism bundle of `V`, then `J.coord b₀`, the value of `J` read in the trivialization of
`V` at `b₀`, is `C^n` on the base set of that trivialization. -/
theorem contMDiffOn_coord
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n fun b ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) (b₀ : B) :
    ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n (J.coord b₀) (trivializationAt F V b₀).baseSet := by
  let e := trivializationAt (F →L[ℝ] F) (fun b ↦ V b →L[ℝ] V b) b₀
  -- Read the section in the trivialization at `b₀` of the endomorphism bundle, whose base set is
  -- that of the trivialization of `V` at `b₀` and whose fibre coordinate is `J.coord b₀`.
  have hmaps : MapsTo (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b))
      (trivializationAt F V b₀).baseSet e.source := fun b hb ↦ by
    rw [e.mem_source, hom_trivializationAt_baseSet]
    exact ⟨hb, hb⟩
  exact ((e.contMDiffOn_iff hmaps).1 hJ.contMDiffOn).2.congr fun b _ ↦ J.coord_eq_inCoordinates b₀ b

omit [FiniteDimensional ℝ F] in
/-- **The complex linear part `(1 - J' b ∘ J' b₀) / 2` is `C^n`** on the base set of the
trivialization of `V` at `b₀`, when `J` is a `C^n` section of the endomorphism bundle. -/
theorem contMDiffOn_complexLinearPart
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n fun b ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) (b₀ : B) :
    ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n (J.complexLinearPart b₀)
      (trivializationAt F V b₀).baseSet := by
  have h : ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n
      (fun b ↦ ContinuousLinearMap.id ℝ F - (J.coord b₀ b).comp (J.coord b₀ b₀))
      (trivializationAt F V b₀).baseSet :=
    contMDiffOn_const.sub ((J.contMDiffOn_coord hJ b₀).clm_comp contMDiffOn_const)
  refine (((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (F →L[ℝ] F)).contMDiff.comp_contMDiffOn h).congr
    fun b _ ↦ ?_
  ext w
  simp [complexLinearPart_apply]

/-- **The inverse of the complex linear part is `C^n`** on the set `J.unitSet b₀` where the
complex linear part is invertible, when `J` is a `C^n` section of the endomorphism bundle. -/
theorem contMDiffOn_inverse_complexLinearPart
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n fun b ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) (b₀ : B) :
    ContMDiffOn IB 𝓘(ℝ, F →L[ℝ] F) n (fun b ↦ Ring.inverse (J.complexLinearPart b₀ b))
      (J.unitSet b₀) := by
  have := FiniteDimensional.completeSpace ℝ F
  intro b hb
  obtain ⟨u, hu⟩ := (J.mem_unitSet_iff.1 hb).2
  have hc : ContDiffAt ℝ n Ring.inverse (J.complexLinearPart b₀ b) :=
    hu ▸ contDiffAt_ringInverse ℝ u
  exact hc.contMDiffAt.comp_contMDiffWithinAt b
    ((J.contMDiffOn_complexLinearPart hJ b₀).mono (J.unitSet_subset b₀) b hb)

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]

/-- **The complex vector bundle of a `C^n` complex structure is `C^n`.** Let `V` be a `C^n` real
vector bundle with finite-dimensional model fibre, and `J` a complex structure on `V` which is a
`C^n` section of its endomorphism bundle. Then the complex vector bundle `J.Fiber`, with model
fibre `G`, is a `C^n` vector bundle over `ℝ`: its coordinate changes are `C^n`. -/
theorem contMDiffVectorBundle_restrictScalars
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n fun b ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J b)) :
    let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
    ContMDiffVectorBundle n G J.Fiber IB := by
  let := VectorBundle.restrictScalars ℝ ℂ G J.Fiber
  refine ⟨fun e e' _ _ ↦ ?_⟩
  obtain ⟨b₀, rfl⟩ := J.exists_eq_trivializationAt G e
  obtain ⟨b₁, rfl⟩ := J.exists_eq_trivializationAt G e'
  rw [baseSet_trivializationAt, baseSet_trivializationAt]
  have hsub : J.unitSet b₀ ∩ J.unitSet b₁ ⊆
      (trivializationAt F V b₀).baseSet ∩ (trivializationAt F V b₁).baseSet :=
    inter_subset_inter (J.unitSet_subset b₀) (J.unitSet_subset b₁)
  -- The explicit coordinate change `φ₁⁻¹ ∘ (A₁ b)⁻¹ ∘ g₀₁ b ∘ A₀ b ∘ φ₀` is `C^n`.
  have hc : ContMDiffOn IB 𝓘(ℝ, G →L[ℝ] G) n (fun b ↦
      ((J.modelEquiv G b₁).symm : F →L[ℝ] G).comp ((Ring.inverse (J.complexLinearPart b₁ b)).comp
        (((trivializationAt F V b₀).coordChangeL ℝ (trivializationAt F V b₁) b : F →L[ℝ] F).comp
          ((J.complexLinearPart b₀ b).comp (J.modelEquiv G b₀ : G →L[ℝ] F)))))
      (J.unitSet b₀ ∩ J.unitSet b₁) :=
    contMDiffOn_const.clm_comp
      (((J.contMDiffOn_inverse_complexLinearPart hJ b₁).mono inter_subset_right).clm_comp
        (((contMDiffOn_coordChangeL (IB := IB) _ _).mono hsub).clm_comp
          ((((J.contMDiffOn_complexLinearPart hJ b₀).mono (J.unitSet_subset b₀)).mono
            inter_subset_left).clm_comp contMDiffOn_const)))
  refine hc.congr fun b hb ↦ ?_
  ext z
  have hb' : b ∈ (trivializationAt G J.Fiber b₀).baseSet ∩
      (trivializationAt G J.Fiber b₁).baseSet := by
    rwa [baseSet_trivializationAt, baseSet_trivializationAt]
  -- The real coordinate change has the values of the complex one.
  have hR : (trivializationAt G J.Fiber b₀).coordChangeL ℝ (trivializationAt G J.Fiber b₁) b z =
      (trivializationAt G J.Fiber b₀).coordChangeL ℂ (trivializationAt G J.Fiber b₁) b z := by
    rw [Trivialization.coordChangeL_apply _ _ hb', Trivialization.coordChangeL_apply _ _ hb']
  simp only [ContinuousLinearEquiv.coe_coe, hR, J.coordChangeL_trivializationAt_apply G hb,
    ContinuousLinearMap.comp_apply]

end TauCeti.Bundle.ContinuousComplexStructure

namespace TauCeti.ContMDiffAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]

/-- **The tangent bundle of a `C^n` almost complex manifold is a `C^n` complex vector bundle.**
For an almost complex structure `J` of class `C^n`, the tangent spaces with `J` as multiplication by
`i` form a complex vector bundle, with model fibre `G`, whose underlying real bundle is `C^n`. -/
theorem contMDiffVectorBundle_restrictScalars (J : ContMDiffAlmostComplexStructure I n M) :
    let := VectorBundle.restrictScalars ℝ ℂ G J.toContinuousComplexStructure.Fiber
    ContMDiffVectorBundle n G J.toContinuousComplexStructure.Fiber I := by
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  refine J.toContinuousComplexStructure.contMDiffVectorBundle_restrictScalars G
    (J.toEndomorphism.contMDiff.congr fun x ↦ ?_)
  congr 1
  ext v
  exact J.toContinuousComplexStructure_apply x v

end TauCeti.ContMDiffAlmostComplexStructure

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {n : ℕ∞ω} {X : Type*} {M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace M] [ChartedSpace X M] [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, X) n M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁]
  [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle n F₁ V₁ 𝓘(ℝ, X)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul ℝ (V₂ x)] [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂]
  [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle n F₂ V₂ 𝓘(ℝ, X)]
  (G₁ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [Fact (finrank ℝ F₁ = 2 * finrank ℂ G₁)]
  (G₂ : Type*) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
  [Fact (finrank ℝ F₂ = 2 * finrank ℂ G₂)]

/-- **The Whitney sum formula for `c₁` over a surface, for complex structures.** Let `M` be a
compact Hausdorff `C^n` manifold, `1 ≤ n ≤ ∞`, of real dimension at most two, and let `J₁` and
`J₂` be complex structures on `C^n` real vector bundles `V₁` and `V₂` over `M` which are `C^n`
sections of their endomorphism bundles. Then the complex vector bundles they define satisfy
`c₁(J₁.Fiber ⊕ J₂.Fiber) = c₁(J₁.Fiber) + c₁(J₂.Fiber)`. -/
theorem firstChernClass_prod_eq_add_of_finrank_le_two [ENat.LEInfty n]
    (J₁ : ContinuousComplexStructure F₁ V₁) (J₂ : ContinuousComplexStructure F₂ V₂)
    (hJ₁ : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F₁ →L[ℝ] F₁)) n fun x ↦
      TotalSpace.mk' (F₁ →L[ℝ] F₁) (E := fun x ↦ V₁ x →L[ℝ] V₁ x) x (J₁ x))
    (hJ₂ : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F₂ →L[ℝ] F₂)) n fun x ↦
      TotalSpace.mk' (F₂ →L[ℝ] F₂) (E := fun x ↦ V₂ x →L[ℝ] V₂ x) x (J₂ x))
    (hX : finrank ℝ X ≤ 2) (hn : 1 ≤ n := by norm_num) :
    firstChernClass (G₁ × G₂) (J₁.Fiber ×ᵇ J₂.Fiber) =
      firstChernClass G₁ J₁.Fiber + firstChernClass G₂ J₂.Fiber := by
  have := J₁.contMDiffVectorBundle_restrictScalars G₁ hJ₁
  have := J₂.contMDiffVectorBundle_restrictScalars G₂ hJ₂
  exact TauCeti.firstChernClass_prod_eq_add_of_finrank_le_two hX hn

end TauCeti.Bundle.ContinuousComplexStructure
