/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.ComplexStructure
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Reduction
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis.Smooth

/-!
# Smoothness of the unitary frame bundle

Let `E → B` be a smooth vector bundle of rank four with a smooth metric, and let `J` be a fibrewise
orthogonal complex structure on `E`, smooth on the total space. The unitary frames of `J` form a
principal bundle `TauCeti.OrthonormalFrameBundle.unitaryFrameLift` with structure group the
centralizer `U(2) = U(ℝ⁴, J₀)` of a model complex structure `J₀` in the orthogonal group. Its atlas
is given by the local unitary frames `TauCeti.OrthonormalFrameBundle.localUnitaryFrame`, the
Gram–Schmidt frames of `E` corrected by `OrthonormalBasis.unitaryToAdaptedFourBasis`. Both the
Gram–Schmidt frames and the correction
(`OrthonormalBasis.contMDiffOn_unitaryToAdaptedFourBasis_comp`) are smooth, hence so are the local
unitary frames. It follows that the unitary frame bundle is a smooth principal bundle and that its
inclusion into the orthonormal frame bundle is smooth, for the smooth structure of `U(2)` as an
embedded Lie subgroup. The same holds with `C^n` in place of smooth, for `n ≤ ∞`.

## Main results

* `Bundle.Trivialization.contMDiffOn_localUnitaryFrame`: the local unitary frames are
  smooth.
* `TauCeti.OrthonormalFrameBundle.contMDiffFiberBundle_unitaryFrameLift`: the unitary frame bundle
  is a smooth principal bundle.
* `TauCeti.OrthonormalFrameBundle.contMDiff_fiberwiseMap_frameFiber_unitaryFrameLift`: its
  inclusion into the orthonormal frame bundle is smooth.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter IX, §4 (the bundle of unitary frames of an almost Hermitian manifold).
-/

public section

noncomputable section

open Bundle Manifold Module Set TauCeti TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

universe w

namespace TauCeti.OrthonormalFrameBundle

/-! ### The local unitary frames -/

section Local

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ∞ω} [ENat.LEInfty n]
  [ContMDiffVectorBundle n F E IB] [IsContMDiffRiemannianBundle IB n F E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {J : ∀ b, E b ≃ₗᵢ[ℝ] E b}
  (e : Trivialization F (π F E)) [MemTrivializationAtlas e]

/-- If `J` is `C^n` on the total space over the base set of `e`, the complex structure
`localComplexStructure` read in the local Gram–Schmidt frame of `e` is `C^n` over that base set. -/
theorem _root_.Bundle.Trivialization.contMDiffOn_localComplexStructure
    {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (cF : Module.Basis ι ℝ F) (β : OrthonormalBasis ι ℝ V)
    (hJ : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
      (fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
      (TotalSpace.proj ⁻¹' e.baseSet)) :
    ContMDiffOn IB (Unitary.model (V →L[ℝ] V)) n (localComplexStructure J e cF β) e.baseSet := by
  intro y hy
  rw [Unitary.contMDiffWithinAt_iff, TauCeti.contMDiffWithinAt_clm_apply]
  intro v
  refine (((e.contMDiffOn_orthonormalFrameAt_symm cF β).comp
    (hJ.comp (e.contMDiffOn_totalSpaceMk_orthonormalFrameAt cF β v) fun _ hy ↦ hy)
      fun y hy ↦ hy).congr fun y _ ↦ ?_) y hy
  simp

/-- If `J` is `C^n` on the total space over the base set of `e`, the corrected Gram–Schmidt frame
`localUnitaryFrame` is a `C^n` local section of the orthonormal frame bundle over
`unitaryFrameBaseSet`. -/
theorem _root_.Bundle.Trivialization.contMDiffOn_localUnitaryFrame
    [FiniteDimensional ℝ F] [ContinuousFiberNorm F E]
    [Fact (finrank ℝ V = 4)] [Fact (finrank ℝ V = finrank ℝ F)]
    (cF : Module.Basis (Fin 4) ℝ F) (β : OrthonormalBasis (Fin 4) ℝ V) (c : V)
    (hJ : ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
      (fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
      (TotalSpace.proj ⁻¹' e.baseSet))
    (hJ₂ : ∀ y ∈ unitaryFrameBaseSet J e cF β c, ∀ v, J y (J y v) = -v) :
    ContMDiffOn IB (IB.prod (Unitary.model (V →L[ℝ] V))) n
      (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)
        ⟨y, localUnitaryFrame J e cF β c y⟩) (unitaryFrameBaseSet J e cF β c) := by
  simp only [localUnitaryFrame_def]
  refine ContMDiffOn.totalSpaceMk_smul (f := fun y ↦ y)
    ((e.contMDiffOn_orthonormalFrameAt cF β).mono fun _ hy ↦ (mem_unitaryFrameBaseSet_iff.1 hy).1)
    (OrthonormalBasis.contMDiffOn_unitaryToAdaptedFourBasis_comp β c
      ((Trivialization.contMDiffOn_localComplexStructure e cF β hJ).mono
        fun _ hy ↦ (mem_unitaryFrameBaseSet_iff.1 hy).1)
      (fun y hy ↦ Trivialization.localComplexStructure_apply_apply e cF β (hJ₂ y hy))
      fun y hy ↦ (mem_unitaryFrameBaseSet_iff.1 hy).2)

end Local

/-! ### The unitary frame bundle -/

section Lift

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

-- Instance search does not find `NormedStarGroup.to_continuousStar` for operators on
-- `EuclideanSpace`; with it the orthogonal group and its subgroups are topological groups.
local instance : ContinuousStar (ℝ⁴ →L[ℝ] ℝ⁴) :=
  NormedStarGroup.to_continuousStar (E := ℝ⁴ →L[ℝ] ℝ⁴)

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {X : Type*} [TopologicalSpace X] [ChartedSpace HB X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x} {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v) (hF : finrank ℝ F = 4)

variable {n : ℕ∞ω} [ENat.LEInfty n]
  [ContMDiffVectorBundle n F E IB] [IsContMDiffRiemannianBundle IB n F E]
  (hJs : ContMDiff (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) n
    fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))

include hJs in
/-- The local sections giving the atlas of the unitary frame bundle are `C^n` as sections of the
orthonormal frame bundle. -/
private theorem contMDiffOn_extendSection_unitarySectionAtlas [FiniteDimensional ℝ F]
    [Fact (finrank ℝ ℝ⁴ = finrank ℝ F)] (x : X) :
    ContMDiffOn IB (IB.prod (Unitary.model (ℝ⁴ →L[ℝ] ℝ⁴))) n
      (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (ℝ⁴ →L[ℝ] ℝ⁴)) (Fiber ℝ F E ℝ⁴)
        ⟨y, ((unitarySectionAtlas hJ hJ₂ hJ₀ hF).extendSection x y).val⟩)
      ((unitarySectionAtlas hJ hJ₂ hJ₀ hF).baseSet x) := by
  have : Fact (finrank ℝ ℝ⁴ = 4) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨cF, β, -, -, hx⟩ := exists_sectionAt_unitarySectionAtlas_eq hJ hJ₂ hJ₀ hF
  obtain ⟨j, h, h'⟩ := hx x
  rw [h]
  exact (Trivialization.contMDiffOn_localUnitaryFrame (trivializationAt F E x) cF β (β j)
    hJs.contMDiffOn
    fun y _ ↦ hJ₂ y).congr
    fun y hy ↦ by
      rw [SectionAtlas.extendSection_of_mem _ (h.ge hy), h']

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (d : Lie.EmbeddedLieSubgroupData (Unitary.model (ℝ⁴ →L[ℝ] ℝ⁴)) (Subgroup.centralizer {J₀}) E')

include hJs in
/-- **The unitary frame bundle is a `C^n` principal bundle** when the vector bundle, its metric and
the complex structure `J` are `C^n`, for the smooth structure of the centralizer of `J₀` as an
embedded Lie subgroup of the orthogonal group. -/
theorem contMDiffFiberBundle_unitaryFrameLift :
    letI := d.chartedSpace
    ContMDiffFiberBundle n (Subgroup.centralizer {J₀}) (unitaryFrameLift hJ hJ₂ hJ₀ hF).P
      IB 𝓘(ℝ, E') := by
  have : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  have : Fact (finrank ℝ ℝ⁴ = finrank ℝ F) := ⟨by rw [finrank_euclideanSpace_fin, hF]⟩
  exact contMDiffFiberBundle_reductionLift_withSectionAtlas _ _
    (contMDiffOn_extendSection_unitarySectionAtlas hJ hJ₂ hJ₀ hF hJs) d

include hJs in
/-- **The inclusion of the unitary frame bundle into the orthonormal frame bundle is `C^n`** when
the vector bundle, its metric and the complex structure `J` are `C^n`. -/
theorem contMDiff_fiberwiseMap_frameFiber_unitaryFrameLift [FiniteDimensional ℝ F]
    [Fact (finrank ℝ ℝ⁴ = finrank ℝ F)] :
    letI := d.chartedSpace
    ContMDiff (IB.prod 𝓘(ℝ, E')) (IB.prod (Unitary.model (ℝ⁴ →L[ℝ] ℝ⁴))) n
      (fiberwiseMap (F := Subgroup.centralizer {J₀}) (F' := unitary (ℝ⁴ →L[ℝ] ℝ⁴))
        (unitaryFrameLift hJ hJ₂ hJ₀ hF).frameFiber) :=
  contMDiff_fiberwiseMap_frameFiber_reductionLift_withSectionAtlas _ _
    (contMDiffOn_extendSection_unitarySectionAtlas hJ hJ₂ hJ₀ hF hJs) d

end Lift

end TauCeti.OrthonormalFrameBundle
