/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.Complex.Cayley

/-!
# Smoothness of Cayley paths of complex structures on symplectic vector bundles

For a field `σ` of symplectic forms on the fibres of a real vector bundle `V → B` of finite rank,
a complex structure `J₀` compatible with `σ` and a complex structure `J₁` tamed by `σ`, the Cayley
path `J_t = TauCeti.Bundle.ContinuousComplexStructure.cayleyPath h₀ h₁ t` of
`TauCeti.Topology.VectorBundle.Complex.Cayley` joins `J₀` to `J₁` through tame structures. This
file shows that over a manifold `B`, for `C^n` structures `J₀` and `J₁`, the path is jointly `C^n`
in the time and the base point.

At `b`, the value of `J_t` is the rational expression `TauCeti.cayleyPathFormula` in `J₀ b` and
`J₁ b`. Read in a trivialization this is the same rational expression in the coordinates of
`J₀ b` and `J₁ b`, and that expression is a smooth map of operators wherever its denominators
are invertible. Hence the expression is `C^n` as a section of the endomorphism bundle along any
`C^n` base map wherever its two denominators are invertible
(`ContMDiffAt.cayleyPathFormula_hom_bundle`).

## Main results

* `ContMDiffAt.cayleyPathFormula_hom_bundle`: the Cayley path expression of two sections of an
  endomorphism bundle is `C^n` wherever its denominators are invertible.
* `TauCeti.Bundle.ContinuousComplexStructure.contMDiff_cayleyPath`,
  `TauCeti.Bundle.ContinuousComplexStructure.contMDiff_cayleyPath_family`: joint `C^n`
  regularity in the time and the base point.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (contractibility of the spaces of compatible and tame
  complex structures on a symplectic vector bundle).
-/

public section

noncomputable section

open Bundle Filter Real
open scoped Manifold Topology ContDiff

section Coordinates

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]

/-- **Smoothness of the Cayley path expression in an endomorphism bundle.** For families `A q`
and `C q` of endomorphisms of the fibres over a base map `f`, `C^n` at `q₀` as sections of the
endomorphism bundle, and a time `c` which is `C^n` at `q₀`, the Cayley path expression
`cayleyPathFormula (c q) (A q) (C q)` is `C^n` at `q₀` as soon as both its denominators are
invertible at `q₀`. Only pointwise regularity and invertibility are needed. -/
theorem ContMDiffAt.cayleyPathFormula_hom_bundle {n : WithTop ℕ∞} {f : P → B} {c : P → ℝ}
    {A C : (q : P) → V (f q) →L[ℝ] V (f q)} {q₀ : P}
    (hf : ContMDiffAt IP IB n f q₀) (hc : ContMDiffAt IP 𝓘(ℝ) n c q₀)
    (hA : ContMDiffAt IP (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) (f q) (A q)) q₀)
    (hC : ContMDiffAt IP (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) (f q) (C q)) q₀)
    (hu₁ : IsUnit (1 - A q₀ * C q₀))
    (hu₂ : IsUnit (1 - c q₀ • TauCeti.cayleyFormula (A q₀) (C q₀))) :
    ContMDiffAt IP (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) (f q)
        (TauCeti.cayleyPathFormula (c q) (A q) (C q))) q₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨hf, ?_⟩
  have hb₀ := mem_baseSet_trivializationAt F V (f q₀)
  have hu₁' := (ContinuousLinearMap.isUnit_one_sub_inCoordinates_mul_iff hb₀).2 hu₁
  have hu₂' := (ContinuousLinearMap.isUnit_one_sub_smul_cayleyFormula_inCoordinates_iff hb₀).2 hu₂
  -- In coordinates, the expression is the composite of the smooth rational map on operators with
  -- the coordinates of `c`, `A` and `C`.
  refine ((TauCeti.contDiffAt_cayleyPathFormula hu₁' hu₂').comp_contMDiffAt
    (f := fun q ↦ (c q, ContinuousLinearMap.inCoordinates F V F V (f q₀) (f q) (f q₀) (f q) (A q),
      ContinuousLinearMap.inCoordinates F V F V (f q₀) (f q) (f q₀) (f q) (C q)))
    (hc.prodMk_space (((contMDiffAt_hom_bundle _).1 hA).2.prodMk_space
      ((contMDiffAt_hom_bundle _).1 hC).2))).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds
    ((trivializationAt F V (f q₀)).open_baseSet.mem_nhds hb₀)] with q hq
  exact ContinuousLinearMap.inCoordinates_cayleyPathFormula hq _ _ _

end Coordinates

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {σ : ∀ b, SymplecticForm (V b)} {J₀ J₁ : ContinuousComplexStructure F V}
  (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
  (h₁ : ∀ b, (σ b).Tames (J₁.almostComplexStructureAt b))

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] {n : ℕ∞}

/-- **Smooth families of Cayley paths.** For families `K₀ p` of complex structures compatible with
`σ` and `K₁ p` of complex structures tamed by `σ`, depending `C^n` on a parameter `p` in a
manifold `P` in the sense that `(p, b) ↦ K₀ p b` and `(p, b) ↦ K₁ p b` are `C^n` sections of the
endomorphism bundle along the projection `P × B → B`, and a `C^n` time `τ p`, the Cayley paths
`(p, b) ↦ cayleyPath (K₀ p) (K₁ p) (τ p) b` form a `C^n` section along the same projection. -/
theorem contMDiff_cayleyPath_family {K₀ K₁ : P → ContinuousComplexStructure F V}
    (hc₀ : ∀ p b, (σ b).Compatible ((K₀ p).almostComplexStructureAt b))
    (hc₁ : ∀ p b, (σ b).Tames ((K₁ p).almostComplexStructureAt b))
    (hs₀ : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
        (K₀ q.1 q.2)))
    (hs₁ : ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
        (K₁ q.1 q.2)))
    {τ : P → ℝ} (hτ : ContMDiff IP 𝓘(ℝ) n τ) :
    ContMDiff (IP.prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun q : P × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) q.2
        (cayleyPath (hc₀ q.1) (hc₁ q.1) (τ q.1) q.2)) := by
  simp only [cayleyPath_apply]
  exact fun q₀ ↦ ContMDiffAt.cayleyPathFormula_hom_bundle contMDiffAt_snd
    (smoothTransition.contDiff.contMDiff.comp (hτ.comp contMDiff_fst)).contMDiffAt
    (hs₀ q₀) (hs₁ q₀)
    (isUnit_one_sub_mul_of_tames (hc₀ q₀.1 q₀.2).tames (hc₁ q₀.1 q₀.2))
    (isUnit_one_sub_smul_cayleyFormula (hc₀ q₀.1 q₀.2) (hc₁ q₀.1 q₀.2)
      (smoothTransition.abs_le_one (τ q₀.1)))

/-- **The Cayley path is jointly smooth.** For `C^n` structures `J₀` and `J₁`, `(t, b) ↦ J_t b` is
a `C^n` section of the endomorphism bundle of `V` along the projection `ℝ × B → B`. -/
theorem contMDiff_cayleyPath
    (hJ₀ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₀ b)))
    (hJ₁ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₁ b))) :
    ContMDiff (𝓘(ℝ).prod IB) (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun p : ℝ × B ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) p.2
        (cayleyPath h₀ h₁ p.1 p.2)) :=
  -- This is the case of constant endpoint families, with the time as parameter.
  contMDiff_cayleyPath_family (K₀ := fun _ : ℝ ↦ J₀) (K₁ := fun _ : ℝ ↦ J₁) (fun _ ↦ h₀)
    (fun _ ↦ h₁) (hJ₀.comp contMDiff_snd) (hJ₁.comp contMDiff_snd) contMDiff_id

/-- For `C^n` structures `J₀` and `J₁`, the Cayley path at each time is a `C^n` section of the
endomorphism bundle of `V`. -/
theorem contMDiff_cayleyPath_apply
    (hJ₀ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₀ b)))
    (hJ₁ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b (J₁ b)))
    (t : ℝ) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun b ↦ V b →L[ℝ] V b) b
        (cayleyPath h₀ h₁ t b)) :=
  (contMDiff_cayleyPath h₀ h₁ hJ₀ hJ₁).comp (contMDiff_const.prodMk contMDiff_id)

end TauCeti.Bundle.ContinuousComplexStructure
