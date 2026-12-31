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
* `TauCeti.NormallyFramedTorus.mvfderiv_J_apply_of_normalClass_eq`: a function whose derivative
  along the torus reads the normal class in the framing is complex linear there.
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
local instance instFactFinrankComplexTorusTube : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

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
  rw [normalFraming, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.coe_restrictScalars',
    VectorBundle.lineCoord_symm_apply]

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

variable {T} in
/-- **A function reading the normal class has complex-linear derivative along the torus.** If the
derivative of `N : X → ℂ` at a point `f x` of the torus reads the normal class of a tangent vector
in the framing of `T`, then it is complex linear: `dN (J v) = I dN (v)`. -/
theorem mvfderiv_J_apply_of_normalClass_eq {N : X → ℂ} {x : ℂ ⧸ T.lattice}
    (hNc : ∀ v : TangentSpace I' (T.toSmoothEmbedding x),
      T.toSmoothEmbedding.isImmersion.normalClass x (by simp) v =
        T.normalFraming x (mvfderiv I' N (T.toSmoothEmbedding x) v))
    (v : TangentSpace I' (T.toSmoothEmbedding x)) :
    mvfderiv I' N (T.toSmoothEmbedding x) (J (T.toSmoothEmbedding x) v) =
      I * mvfderiv I' N (T.toSmoothEmbedding x) v := by
  refine (T.normalFraming x).injective ?_
  rw [normalFraming_I_mul, ← hNc, ← hNc, SmoothEmbedding.normalComplexStructureAt_normalClass]

/-- For each `c`, the normal vectors `c e(x)` form a smooth section of the real normal bundle. -/
theorem contMDiff_normalFraming (c : ℂ) :
    letI := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun x ↦ TotalSpace.mk' ℂ
      (E := fun x ↦ T.toSmoothEmbedding.isImmersion.NormalSpace x (by simp)) x
        (T.normalFraming x c) := by
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  simp only [normalFraming_apply]
  exact fun x ↦ Bundle.ContinuousComplexStructure.contMDiffWithinAt_section_fiberEquiv ℂ _
    (T.toSmoothEmbedding.contMDiff_normalComplexStructure (m := ∞) _ J (by simp) _
      T.mapsTo_tangentRange x) ((contMDiff_const (c := c)).smul_totalSpace T.contMDiff_frame x)

/-- The images of `1` and `I` under the normal framing are a smooth frame of the real normal
bundle. -/
theorem isLocalFrameOn_normalFraming :
    letI := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ (fun (i : Fin 2) x ↦ T.normalFraming x (basisOneI i)) univ := by
  let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
  exact .of_linearEquiv basisOneI (fun x ↦ (T.normalFraming x).toLinearEquiv) (fun _ _ _ ↦ rfl)
    fun i ↦ (T.contMDiff_normalFraming _).contMDiffOn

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
    have := Trivialization.contMDiffOn_symm_of_mem_maximalAtlas hφ
    rwa [φ.target_eq, hb, univ_prod_univ, contMDiffOn_univ] at this
  obtain ⟨τ, h1, h2, -, h3⟩ := T.toSmoothEmbedding.exists_isFramedTube_tubeNormalMap_eq
    _ _ φ hb hs hs'
    isOpen_univ (subset_univ _)
  refine ⟨τ, h1, h2, fun x c ↦ ?_⟩
  rw [← Manifold.IsImmersion.tubeNormalMap_apply, h3,
    IsLocalFrameOn.trivialization_symm_apply _ _ _ (mem_univ x)]
  simp only [← map_smul, ← map_sum, Basis.sum_repr]

end NormallyFramedTorus

end TauCeti
