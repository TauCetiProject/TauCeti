/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.AmbientMap.Equiv
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Taubes's label of a torus under pseudoholomorphic diffeomorphisms

Let `v : X ≃ X'` be a pseudoholomorphic diffeomorphism of almost complex four-manifolds `(X, J)` and
`(X', K)`. A framed pseudoholomorphic torus `T` in `X` has an image in `X'`: the same lattice, the
embedding `v ∘ T`, and the frame carried along the isomorphism of complex normal lines induced by
`dv` (`TauCeti.NormallyFramedTorus.map`). The normal operators of `T` and of its image, read in the
two frames, have the same coefficients, so the twisted determinant signs agree, and with them
Taubes's labels `(σ, i)` (`TauCeti.NormallyFramedTorus.label_map`).

## Main definitions

* `TauCeti.NormallyFramedTorus.map`: the image of a framed torus under a pseudoholomorphic
  diffeomorphism.

## Main results

* `TauCeti.NormallyFramedTorus.twistSign_map`: the image has the same twisted signs.
* `TauCeti.NormallyFramedTorus.label_map`: the image has the same label.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

namespace TauCeti.NormallyFramedTorus

open SmoothAlmostComplexStructure

variable {W H' X X' : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [TopologicalSpace X'] [ChartedSpace H' X'] [IsManifold I' ∞ X']

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

variable {J : SmoothAlmostComplexStructure I' X} {K : SmoothAlmostComplexStructure I' X'}
  {hW : finrank ℝ W = 4}

/-- **The image of a framed torus under a pseudoholomorphic diffeomorphism** `v : X ≃ X'`: the
embedding is composed with `v`, and the frame is carried along the isomorphism of complex normal
lines induced by the differential of `v`. -/
@[expose] def map (T : NormallyFramedTorus J hW) (v : X ≃ₘ⟮I', I'⟯ X')
    (hv : IsPseudoholomorphic J K v) : NormallyFramedTorus K hW :=
  have hT : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ T.lattice)) K
      (T.toSmoothEmbedding.transDiffeomorph v) := by
    rw [SmoothEmbedding.coe_transDiffeomorph]
    exact hv.comp T.isPseudoholomorphic
  { lattice := T.lattice
    toSmoothEmbedding := T.toSmoothEmbedding.transDiffeomorph v
    isPseudoholomorphic := hT
    frame := fun x ↦ SmoothEmbedding.normalEquivOfComp (P := ℂ) (P' := ℂ) _ _ _ _ _ _
      (SmoothEmbedding.coe_transDiffeomorph _ v).symm
      (fun _ ↦ v.isInvertible_mfderiv (by simp)) (fun _ ↦ hv.isPseudoholomorphicAt _) x (T.frame x)
    frame_ne_zero := fun x ↦ (map_ne_zero_iff _ (ContinuousLinearEquiv.injective _)).2
      (T.frame_ne_zero x)
    contMDiff_frame := SmoothEmbedding.contMDiff_section_normalEquivOfComp (n := ∞) (n' := ∞)
      (m := ∞) _ _ _ _ _ _ _ _ _ (by simp) (by simp) v.contMDiff T.contMDiff_frame }

/-- The image of a framed torus under a pseudoholomorphic diffeomorphism has the same lattice. -/
@[simp]
theorem lattice_map (T : NormallyFramedTorus J hW) (v : X ≃ₘ⟮I', I'⟯ X')
    (hv : IsPseudoholomorphic J K v) : (T.map v hv).lattice = T.lattice :=
  (rfl)

/-- The embedding of the image of a framed torus `T` under `v` is the embedding of `T` followed by
`v`. -/
@[simp]
theorem toSmoothEmbedding_map (T : NormallyFramedTorus J hW) (v : X ≃ₘ⟮I', I'⟯ X')
    (hv : IsPseudoholomorphic J K v) :
    (T.map v hv).toSmoothEmbedding = T.toSmoothEmbedding.transDiffeomorph v :=
  (rfl)

/-- The frame of the image of a framed torus `T` under `v` at `x` is the frame of `T` at `x`,
carried along the isomorphism of complex normal lines induced by the differential of `v`. -/
@[simp]
theorem frame_map (T : NormallyFramedTorus J hW) (v : X ≃ₘ⟮I', I'⟯ X')
    (hv : IsPseudoholomorphic J K v) (x : ℂ ⧸ T.lattice) :
    (T.map v hv).frame x = SmoothEmbedding.normalEquivOfComp (P := ℂ) (P' := ℂ) _ _ _ _ _ _
      (SmoothEmbedding.coe_transDiffeomorph _ v).symm (fun _ ↦ v.isInvertible_mfderiv (by simp))
      (fun _ ↦ hv.isPseudoholomorphicAt _) x (T.frame x) :=
  (rfl)

/-- The image of the framed torus `T.map v hv` is the image under `v` of the image of `T`. -/
theorem range_toSmoothEmbedding_map (T : NormallyFramedTorus J hW) (v : X ≃ₘ⟮I', I'⟯ X')
    (hv : IsPseudoholomorphic J K v) :
    range (T.map v hv).toSmoothEmbedding = v '' range T.toSmoothEmbedding :=
  T.toSmoothEmbedding.range_transDiffeomorph v

variable [I'.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X' ↦ TangentSpace I' y)]

/-- The normal operators of a framed torus and of its image agree on constants. -/
private theorem normalOperator_map_const (T : NormallyFramedTorus J hW) (v : X ≃ₘ⟮I', I'⟯ X')
    (hv : IsPseudoholomorphic J K v) (c : ℂ) (x : ℂ ⧸ T.lattice) :
    (T.map v hv).normalOperator (fun _ ↦ c) x = T.normalOperator (fun _ ↦ c) x := by
  have : IsContMDiffRiemannianBundle I' 1 W (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I' 1 W (fun y : X' ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  rw [normalOperator_def, normalOperator_def]
  exact SmoothEmbedding.lineFrameOperator_normalEquivOfComp (P := ℂ) (P' := ℂ) _ _ _ _ _ _
    (SmoothEmbedding.coe_transDiffeomorph _ v).symm (fun _ ↦ v.isInvertible_mfderiv (by simp))
    (by simp) (by simp) (v.contMDiff.of_le (by simp)) T.isPseudoholomorphic hv T.frame_ne_zero _
    (fun _ ↦ rfl) (T.contMDiff_frame.mdifferentiable (by simp) x) mdifferentiableAt_const

/-- **The twisted signs of a framed torus are invariant under pseudoholomorphic
diffeomorphisms**: the twisted signs of a framed torus and of its image agree. -/
@[simp]
theorem twistSign_map (T : NormallyFramedTorus J hW) (v : X ≃ₘ⟮I', I'⟯ X')
    (hv : IsPseudoholomorphic J K v) : (T.map v hv).twistSign = T.twistSign := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have h (c : ℂ) (x : ℂ ⧸ T.lattice) : (T.map v hv).normalOperator (fun _ ↦ c) x (1 : ℂ) =
      T.normalOperator (fun _ ↦ c) x (1 : ℂ) :=
    congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) (normalOperator_map_const T v hv c x)
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := ℂ ⧸ T.lattice) (F := ℂ)
    (V := Trivial (ℂ ⧸ T.lattice) ℂ)
  refine ((T.map v hv).torusTwistSign_normalOperator A (p := 2) (by simp) (by simp)).symm.trans
    (Eq.trans ?_ (T.torusTwistSign_normalOperator A (p := 2) (by simp) (by simp)))
  refine torusTwistSign_congr _ _ _ _ _ (funext fun x ↦ ?_) (funext fun x ↦ ?_) _ _
  · exact (torusLinearCoeff_apply _ x).trans ((congrArg₂ (fun a b : ℂ ↦ (a - Complex.I * b) / 2)
      (h 1 x) (h Complex.I x)).trans (torusLinearCoeff_apply _ x).symm)
  · exact (torusConjCoeff_apply _ x).trans ((congrArg₂ (fun a b : ℂ ↦ (a + Complex.I * b) / 2)
      (h 1 x) (h Complex.I x)).trans (torusConjCoeff_apply _ x).symm)

/-- **Taubes's label is invariant under pseudoholomorphic diffeomorphisms.** The image of a framed
torus under a pseudoholomorphic diffeomorphism of four-manifolds has the same label `(σ, i)`. The
metrics on the two manifolds, through which the normal operators are defined, are unrelated. -/
@[simp]
theorem label_map (T : NormallyFramedTorus J hW) (v : X ≃ₘ⟮I', I'⟯ X')
    (hv : IsPseudoholomorphic J K v) : (T.map v hv).label = T.label :=
  Prod.ext ((label_fst _).trans ((congrFun (twistSign_map T v hv) 0).trans (label_fst T).symm))
    ((label_snd _).trans ((congrArg (twistLabel (ZLattice.finrank_addSubgroup_eq_two T.lattice))
      (twistSign_map T v hv)).trans (label_snd T).symm))

end TauCeti.NormallyFramedTorus
