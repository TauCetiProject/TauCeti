/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
public import TauCeti.Geometry.Manifold.PontryaginThom.NormalFraming
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# The tube of a framed pseudoholomorphic torus

Let `T` be an embedded pseudoholomorphic torus `f : ℂ ⧸ Λ → X` in an almost complex four-manifold
`(X, J)`, with a nowhere vanishing smooth section `e` of its complex normal line. The section
identifies each normal space `ν_x` with `ℂ` by `c ↦ c e(x)`, and this identification carries
multiplication by `I` to the complex structure that `J` induces on `ν_x`.

Read over the reals, these identifications are a smooth framing of the normal bundle, so the torus
has a tubular neighbourhood `τ : (ℂ ⧸ Λ) × ℂ → X` with `τ (x, 0) = f x` whose fibre derivative at
`(x, 0)` is `c ↦ c e(x)` modulo the tangent plane.

## Main definitions

* `TauCeti.NormallyFramedTorus.normalFraming`: the real isomorphism `ℂ ≃ ν_x`, `c ↦ c e(x)`.

## Main results

* `TauCeti.NormallyFramedTorus.normalFraming_I_mul`: the framing is complex linear.
* `TauCeti.NormallyFramedTorus.contMDiff_normalFraming`: the framing is smooth.
* `TauCeti.NormallyFramedTorus.exists_isFramedTube`: the torus has a tube with this framing.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* J. Milnor, *Topology from the Differentiable Viewpoint*, §7 (framed submanifolds).
-/

public section

noncomputable section

open Bundle Set Module Complex
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

namespace NormallyFramedTorus

variable {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}
  (T : NormallyFramedTorus J hW)

/-- The **normal framing** of a framed torus: the real isomorphism `c ↦ c e(x)` of `ℂ` onto the
normal space at `x`, where `e` is the frame of the complex normal line. -/
def normalFraming (x : ℂ ⧸ T.lattice) :
    ℂ ≃L[ℝ] T.toSmoothEmbedding.isImmersion.NormalSpace x (by simp) :=
  letI := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) _ _
  letI := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) _ _
  letI JN := T.toSmoothEmbedding.normalComplexStructure (P := ℂ) _ J _ T.mapsTo_tangentRange
  letI e : ℂ ≃L[ℂ] JN.Fiber x :=
    (VectorBundle.lineCoord (F := ℂ) (E := JN.Fiber) (Module.finrank_self ℂ)
      (T.frame_ne_zero x)).symm
  letI e' : ℂ ≃L[ℝ] JN.Fiber x := e.restrictScalars' ℝ
  e'.trans (JN.fiberEquiv x)

/-- The normal framing sends `c` to the multiple `c e(x)` of the frame. -/
theorem normalFraming_apply (x : ℂ ⧸ T.lattice) (c : ℂ) :
    letI := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    T.normalFraming x c = (T.toSmoothEmbedding.normalComplexStructure (P := ℂ) _ J
      _ T.mapsTo_tangentRange).fiberEquiv x (c • T.frame x) := by
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let JN := T.toSmoothEmbedding.normalComplexStructure (P := ℂ) (by simp) J (by simp [hW])
    T.mapsTo_tangentRange
  let e : ℂ ≃L[ℂ] JN.Fiber x := (VectorBundle.lineCoord (F := ℂ) (E := JN.Fiber)
    (Module.finrank_self ℂ) (T.frame_ne_zero x)).symm
  exact congrArg (JN.fiberEquiv x) ((congrFun (e.coe_restrictScalars' ℝ) c).trans
    (VectorBundle.lineCoord_symm_apply (F := ℂ) (E := JN.Fiber) (Module.finrank_self ℂ)
      (T.frame_ne_zero x) c))

/-- The normal framing carries multiplication by `I` to the complex structure induced by `J` on the
normal space. -/
theorem normalFraming_I_mul (x : ℂ ⧸ T.lattice) (c : ℂ) :
    T.normalFraming x (I * c) = T.toSmoothEmbedding.normalComplexStructureAt (by simp) J x
      (T.mapsTo_tangentRange x) (T.normalFraming x c) := by
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  rw [normalFraming_apply, normalFraming_apply, mul_smul,
    Bundle.ContinuousComplexStructure.fiberEquiv_I_smul,
    SmoothEmbedding.normalComplexStructure_apply]

/-- The images of `1` and `I` under the normal framing are a smooth frame of the real normal
bundle. -/
theorem isLocalFrameOn_normalFraming :
    letI := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ (fun (i : Fin 2) x ↦ T.normalFraming x (basisOneI i)) univ := by
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  have h0 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun x ↦ TotalSpace.mk' ℂ
      (E := fun x ↦ T.toSmoothEmbedding.isImmersion.NormalSpace x (by simp)) x
        (T.normalFraming x 1) := by
    simp only [normalFraming_apply, one_smul]
    exact fun x ↦ Bundle.ContinuousComplexStructure.contMDiffWithinAt_section_fiberEquiv ℂ _
      (T.toSmoothEmbedding.contMDiff_normalComplexStructure (m := ∞) _ J (by simp) _
        T.mapsTo_tangentRange x) (T.contMDiff_frame x)
  refine .of_linearEquiv basisOneI (fun x ↦ (T.normalFraming x).toLinearEquiv) (fun _ _ _ ↦ rfl)
    fun i ↦ ContMDiff.contMDiffOn ?_
  fin_cases i
  · simpa using h0
  · have h1 := (T.toSmoothEmbedding.contMDiff_normalComplexStructureAt (P := ℂ) (m := ∞) (by simp) J
      (by simp) _ T.mapsTo_tangentRange).comp h0
    refine h1.congr fun x ↦ ?_
    simp [← T.normalFraming_I_mul]

/-- For each `c`, the normal vectors `c e(x)` form a smooth section of the real normal bundle. -/
theorem contMDiff_normalFraming (c : ℂ) :
    letI := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun x ↦ TotalSpace.mk' ℂ
      (E := fun x ↦ T.toSmoothEmbedding.isImmersion.NormalSpace x (by simp)) x
        (T.normalFraming x c) := by
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  have := T.toSmoothEmbedding.normalSpaceContMDiffVectorBundle (P := ℂ) (m := ∞) (by simp)
    (by simp) (by simp [hW])
  have h (i) := contMDiffOn_univ.1 (T.isLocalFrameOn_normalFraming.contMDiffOn i)
  have hc (x) : T.normalFraming x c = c.re • T.normalFraming x 1 + c.im • T.normalFraming x I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.re_add_im]
  simp only [hc]
  exact (contMDiff_const.smul_section (by simpa using h 0)).add_section
    (contMDiff_const.smul_section (by simpa using h 1))

/-- **The tube of a framed torus.** A framed pseudoholomorphic torus in a second countable Hausdorff
manifold without boundary has a tube `τ : (ℂ ⧸ Λ) × ℂ → X`, a local diffeomorphism, whose derivative
along the fibre `{x} × ℂ` at `(x, 0)` is the normal framing. -/
theorem exists_isFramedTube [T2Space X] [SecondCountableTopology X] [I'.Boundaryless] :
    ∃ τ : (ℂ ⧸ T.lattice) × ℂ → X, IsFramedTube T.toSmoothEmbedding τ ∧
      IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' ∞ τ ∧ ∀ x c,
        T.toSmoothEmbedding.isImmersion.normalClass x (by simp)
          (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I' τ (x, 0) (0, c)) = T.normalFraming x c := by
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  have := T.toSmoothEmbedding.normalSpaceContMDiffVectorBundle (P := ℂ) (m := ∞) (by simp)
    (by simp) (by simp [hW])
  let φ := T.isLocalFrameOn_normalFraming.trivialization isOpen_univ basisOneI
  have hφ : φ.toOpenPartialHomeomorph ∈ (contMDiffFiberwiseLinear _ ℂ 𝓘(ℝ, ℂ) ∞).maximalAtlas _ :=
    T.isLocalFrameOn_normalFraming.trivialization_mem_maximalAtlas isOpen_univ basisOneI
  have hb : φ.baseSet = univ := IsLocalFrameOn.baseSet_trivialization _ _ _
  have hs : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ φ := by
    have := Trivialization.contMDiffOn_of_mem_maximalAtlas hφ
    rwa [φ.source_eq, hb, preimage_univ, contMDiffOn_univ] at this
  have hs' : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      φ.toOpenPartialHomeomorph.symm := by
    have ht (p) : p ∈ φ.target := by simp [φ.target_eq, hb]
    intro p
    rw [← contMDiffWithinAt_univ, Trivialization.contMDiffWithinAt_iff_of_mem_maximalAtlas hφ
      (φ.map_target (ht p))]
    exact ⟨contMDiffWithinAt_fst.congr (fun q _ ↦ φ.proj_symm_apply (ht q))
        (φ.proj_symm_apply (ht p)),
      contMDiffWithinAt_snd.congr (fun q _ ↦ congrArg Prod.snd (φ.apply_symm_apply (ht q)))
        (congrArg Prod.snd (φ.apply_symm_apply (ht p)))⟩
  obtain ⟨τ, h1, h2, -, h3⟩ := T.toSmoothEmbedding.exists_isFramedTube_tubeNormalMap_eq
    _ _ φ hb hs hs'
    isOpen_univ (subset_univ _)
  refine ⟨τ, h1, h2, fun x c ↦ ?_⟩
  rw [← Manifold.IsImmersion.tubeNormalMap_apply, h3,
    IsLocalFrameOn.trivialization_symm_apply _ _ _ (mem_univ x)]
  simp only [← map_smul, ← map_sum, Basis.sum_repr]

end NormallyFramedTorus

end TauCeti
