/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Rank
public import TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus.Dilation
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.LineFrame
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Uniformization

/-!
# The label of an embedded pseudoholomorphic torus

Taubes's count of pseudoholomorphic curves in a symplectic four-manifold `X` weights an embedded
square-zero torus `C` by its label `(σ, i)`: the determinant sign `σ` of its normal Cauchy–Riemann
operator, and the number `i` of negative signs among its three nontrivial real twists. To read
these signs one uniformizes `C` as `ℂ ⧸ Λ`, parametrizes it by an embedding `f : ℂ ⧸ Λ → X` and
trivializes its normal line by a frame `e`, in which the normal operator becomes
`∂bar + ν + μ conj` on complex functions on `ℂ ⧸ Λ`. The count runs over subsets of `X`, so the
label must not depend on these choices. This file proves that it depends only on the subset `C`.

* A **framed torus** `(Λ, f, e)` is a `TauCeti.NormallyFramedTorus`. Its normal operator read in the
  frame is `TauCeti.NormallyFramedTorus.normalOperator`, and its determinant signs twisted by the
  sign characters of `Λ` are `TauCeti.NormallyFramedTorus.twistSign`.
* **Two framed tori with the same image** have parametrizations `f` and `f' = f ∘ φ` that differ by
  a diffeomorphism `φ : ℂ ⧸ Λ' → ℂ ⧸ Λ`. It is holomorphic since `f` and `f'` are `J`-holomorphic,
  so `φ x = b + a x` with `a Λ' = Λ` (`TauCeti.exists_eq_add_torusDilation_of_injective`). The
  frame of `f` pulls back to a smooth frame of `f'`
  (`TauCeti.SmoothEmbedding.exists_contMDiff_normalMap_fiberEquiv_eq`), in which the normal operator
  of `f'` is the pullback of that of `f`
  (`TauCeti.SmoothEmbedding.lineFrameOperator_normalCauchyRiemannOperator_comp_right`), with the
  coefficients `conj a ν (b + a x)` and `conj a μ (b + a x)`. The signs are invariant under
  translations, dilations and changes of frame, so they agree under the isomorphism `Λ' ≃ Λ`,
  `g ↦ a g`.
* The signs do not depend on the metric of `X` either, which only enters the construction of the
  normal operator.

## Main definitions

* `TauCeti.NormallyFramedTorus J hW`: an embedded `J`-holomorphic torus `ℂ ⧸ Λ → X` with a smooth
  frame of its normal line, in a four-manifold.
* `TauCeti.NormallyFramedTorus.ofNormalSection`: the framed torus of a `J`-holomorphic embedding
  with a smooth nowhere vanishing section of its real normal bundle.
* `TauCeti.NormallyFramedTorus.ofField`: the framed torus of a `J`-holomorphic embedding with a
  nowhere tangent smooth vector field along it.
* `TauCeti.NormallyFramedTorus.twistSign`: its twisted determinant signs.
* `TauCeti.NormallyFramedTorus.label`: its label `(σ, i)`.

## Main results

* `TauCeti.NormallyFramedTorus.exists_torusCoeff_eq_of_range_eq`: the coefficients of the normal
  operators of two framed tori with the same image.
* `TauCeti.NormallyFramedTorus.exists_twistSign_comp_eq_of_range_eq`: the twisted signs depend only
  on the image, up to an isomorphism of lattices.
* `TauCeti.NormallyFramedTorus.label_eq_of_range_eq`: the label depends only on the image.
* `TauCeti.NormallyFramedTorus.label_congr_riemannianBundle`: it does not depend on the metric,
  because the coefficients of the normal operator do not
  (`TauCeti.NormallyFramedTorus.torusCoeff_congr_riemannianBundle`).
* `TauCeti.NormallyFramedTorus.label_eq_of_torusConjCoeff_eq_zero`: a nondegenerate torus with
  complex-linear normal operator has label `(+, 0)`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal

namespace TauCeti

open SmoothAlmostComplexStructure

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

/-- An **embedded pseudoholomorphic torus with a framed normal line** in an almost complex
four-manifold `(X, J)`: a full lattice `Λ ⊆ ℂ`, a smooth `J`-holomorphic embedding `ℂ ⧸ Λ → X`, and
a smooth nowhere vanishing section of its complex normal line. These are the choices through which
the twisted determinant signs of a square-zero torus in `X` are read. -/
structure NormallyFramedTorus (J : SmoothAlmostComplexStructure I' X) (hW : finrank ℝ W = 4) where
  /-- The lattice `Λ` uniformizing the torus as `ℂ ⧸ Λ`. -/
  lattice : AddSubgroup ℂ
  /-- The lattice is discrete. -/
  [discreteTopology : DiscreteTopology lattice]
  /-- The lattice is full. -/
  [isZLattice : IsZLattice ℝ lattice.toIntSubmodule]
  /-- The parametrization of the torus. -/
  toSmoothEmbedding : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (ℂ ⧸ lattice) X
  /-- The parametrization is `J`-holomorphic. -/
  isPseudoholomorphic :
    IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ lattice)) J toSmoothEmbedding
  /-- The frame of the complex normal line. -/
  frame :
    letI := toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    Π x, (toSmoothEmbedding.normalComplexStructure (P := ℂ) (by simp) J (by simp [hW]) fun x ↦
      SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
        (isPseudoholomorphic.isPseudoholomorphicAt x)).Fiber x
  /-- The frame vanishes nowhere. -/
  frame_ne_zero : ∀ x, frame x ≠ 0
  /-- The frame is smooth. -/
  contMDiff_frame :
    letI := toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (frame y)

namespace NormallyFramedTorus

attribute [instance] discreteTopology isZLattice

variable {J : SmoothAlmostComplexStructure I' X} {hW : finrank ℝ W = 4}

/-- The tangent planes of a framed pseudoholomorphic torus are `J`-invariant. -/
theorem mapsTo_tangentRange (T : NormallyFramedTorus J hW) (x : ℂ ⧸ T.lattice) :
    MapsTo (J (T.toSmoothEmbedding x))
      (T.toSmoothEmbedding.isImmersion.tangentRange x (by simp))
      (T.toSmoothEmbedding.isImmersion.tangentRange x (by simp)) :=
  SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
    (T.isPseudoholomorphic.isPseudoholomorphicAt x)

section OfNormalSection

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (ℂ ⧸ Λ) X)
  (hf : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) J f)

section

variable (s : ∀ x, f.isImmersion.NormalSpace x (by simp))
  (hs : letI := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      fun x ↦ TotalSpace.mk' ℂ (E := fun x ↦ f.isImmersion.NormalSpace x (by simp)) x (s x))
  (hs₀ : ∀ x, s x ≠ 0)

/-- **Framing by a normal section.** A `J`-holomorphic embedding `f` of `ℂ ⧸ Λ`, with a smooth
nowhere vanishing section `s` of its real normal bundle, is a framed torus, framed by `s` read in
the complex normal line. The definition is exposed because the type of the frame of a framed torus
depends on its lattice and its embedding, so that statements about the frame of `ofNormalSection`
need these two fields to unfold. -/
@[expose] def ofNormalSection : NormallyFramedTorus J hW where
  lattice := Λ
  toSmoothEmbedding := f
  isPseudoholomorphic := hf
  frame x :=
    letI := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) _ _
    letI := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) _ _
    ((f.normalComplexStructure (P := ℂ) _ J _ fun x ↦
      SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
        (hf.isPseudoholomorphicAt x)).fiberEquiv x).symm (s x)
  frame_ne_zero x := (map_ne_zero_iff _ (ContinuousLinearEquiv.injective _)).2 (hs₀ x)
  contMDiff_frame := by
    let := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    let := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    exact Bundle.ContinuousComplexStructure.contMDiff_section_fiberEquiv_symm ℂ _
      (f.contMDiff_normalComplexStructure (m := ∞) _ J (by simp) _ _) hs

/-- The framed torus `ofNormalSection f hf s hs hs₀` is uniformized by the lattice of `f`. -/
@[simp]
theorem lattice_ofNormalSection : (ofNormalSection (hW := hW) f hf s hs hs₀).lattice = Λ :=
  (rfl)

/-- The embedding of the framed torus `ofNormalSection f hf s hs hs₀` is `f`. -/
@[simp]
theorem toSmoothEmbedding_ofNormalSection :
    (ofNormalSection (hW := hW) f hf s hs hs₀).toSmoothEmbedding = f :=
  (rfl)

/-- The frame of `ofNormalSection f hf s hs hs₀` at `x` is `s x`, read in the complex normal
line. -/
@[simp]
theorem frame_ofNormalSection (x : ℂ ⧸ Λ) :
    letI := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    (ofNormalSection (hW := hW) f hf s hs hs₀).frame x =
      ((f.normalComplexStructure (P := ℂ) (by simp) J (by simp [hW]) fun x ↦
        SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
          (hf.isPseudoholomorphicAt x)).fiberEquiv x).symm (s x) :=
  (rfl)

end

variable (v : ∀ x, TangentSpace I' (f x))
  (hv : ContMDiff 𝓘(ℝ, ℂ) I'.tangent ∞ fun x ↦ (⟨f x, v x⟩ : TangentBundle I' X))
  (hv₀ : ∀ x, v x ∉ f.isImmersion.tangentRange x (by simp))

/-- **Framing by a transverse field.** A `J`-holomorphic embedding `f` of `ℂ ⧸ Λ`, with a smooth
vector field `v` along `f` that is nowhere tangent to `f`, is a framed torus, framed by the class of
`v` in the normal line. It is exposed for the same reason as `ofNormalSection`. -/
@[expose] def ofField : NormallyFramedTorus J hW :=
  ofNormalSection f hf (fun x ↦ f.isImmersion.normalClass x (by simp) (v x))
    (f.contMDiff_normalClass_section (by simp) (m := ∞) (by simp) (by simp [hW]) v hv)
    fun x ↦ (f.isImmersion.normalClass_eq_zero_iff x (by simp) _).not.2 (hv₀ x)

/-- The framed torus `ofField f hf v hv hv₀` is uniformized by the lattice of `f`. -/
@[simp]
theorem lattice_ofField : (ofField (hW := hW) f hf v hv hv₀).lattice = Λ :=
  (rfl)

/-- The embedding of the framed torus `ofField f hf v hv hv₀` is `f`. -/
@[simp]
theorem toSmoothEmbedding_ofField :
    (ofField (hW := hW) f hf v hv hv₀).toSmoothEmbedding = f :=
  (rfl)

/-- The image of the framed torus `ofField f hf v hv hv₀` is that of `f`. -/
theorem range_toSmoothEmbedding_ofField :
    range (ofField (hW := hW) f hf v hv hv₀).toSmoothEmbedding = range f :=
  (rfl)

/-- The frame of `ofField f hf v hv hv₀` at `x` is the class of `v x` in the normal line. -/
@[simp]
theorem frame_ofField (x : ℂ ⧸ Λ) :
    letI := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    (ofField (hW := hW) f hf v hv hv₀).frame x =
      ((f.normalComplexStructure (P := ℂ) (by simp) J (by simp [hW]) fun x ↦
        SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
          (hf.isPseudoholomorphicAt x)).fiberEquiv x).symm
            (f.isImmersion.normalClass x (by simp) (v x)) :=
  (rfl)

end OfNormalSection

variable [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  (T : NormallyFramedTorus J hW)

/-- The **normal operator of a framed torus**: the normal Cauchy–Riemann operator of the torus read
in the frame of its normal line, as an operator on complex functions on `ℂ ⧸ Λ`. -/
def normalOperator :
    (ℂ ⧸ T.lattice → ℂ) → Π x : ℂ ⧸ T.lattice, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ :=
  letI := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) _ _
  letI := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) _ _
  lineFrameOperator T.frame T.frame_ne_zero
    (T.toSmoothEmbedding.normalCauchyRiemannOperator ℂ (by simp)
      (ofComplexManifold ℂ (ℂ ⧸ T.lattice)) J (by simp [hW]) T.mapsTo_tangentRange)

omit [I'.Boundaryless] in
/-- The normal operator of a framed torus is the normal Cauchy–Riemann operator of its
parametrization read in its frame by `TauCeti.lineFrameOperator`. -/
theorem normalOperator_def :
    T.normalOperator =
      letI := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
      letI := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
      lineFrameOperator T.frame T.frame_ne_zero
        (T.toSmoothEmbedding.normalCauchyRiemannOperator ℂ (by simp)
          (ofComplexManifold ℂ (ℂ ⧸ T.lattice)) J (by simp [hW]) T.mapsTo_tangentRange) :=
  (rfl)

/-- The normal operator of a framed torus is a real Cauchy–Riemann operator on the trivial line. -/
theorem isRealCauchyRiemannOperator_normalOperator
    [IsContMDiffRiemannianBundle I' 1 W (fun y : X ↦ TangentSpace I' y)] :
    IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ T.lattice))
      (V := Trivial (ℂ ⧸ T.lattice) ℂ) T.normalOperator :=
  T.toSmoothEmbedding.isRealCauchyRiemannOperator_lineFrameOperator_normalCauchyRiemannOperator J
    _ _ _ T.isPseudoholomorphic _ (T.contMDiff_frame.mdifferentiable (by simp))

variable [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

/-- The normal operator of a framed torus sends smooth functions to smooth one-forms. -/
theorem contMDiffCovariantDerivativeOn_normalOperator :
    ContMDiffCovariantDerivativeOn ℂ ∞ (V := Trivial (ℂ ⧸ T.lattice) ℂ) T.normalOperator univ :=
  T.toSmoothEmbedding.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator
    J _ _ _ T.isPseudoholomorphic _ T.contMDiff_frame

/-- The **twisted signs of a framed torus**: the determinant signs `TauCeti.torusTwistSign` of its
normal operator `∂bar + ν + μ conj` twisted by the sign characters of `Λ`. They are computed with
the exponent `2` and some atlas, but every exponent `1 < p < ∞` and every atlas gives the same signs
(`TauCeti.NormallyFramedTorus.torusTwistSign_normalOperator`). -/
def twistSign : (T.lattice →+ ZMod 2) → SignType :=
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  torusTwistSign (Classical.choice FiniteBundleAtlas.nonempty)
    T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusLinearCoeff
    T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusConjCoeff
    (p := 2) (by simp) (by simp)

/-- The twisted signs of a framed torus are the signs `TauCeti.torusTwistSign` of the coefficients
of its normal operator, for every atlas and every exponent `1 < p < ∞`. -/
theorem torusTwistSign_normalOperator
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ T.lattice) ℂ (Trivial (ℂ ⧸ T.lattice) ℂ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusLinearCoeff
      T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusConjCoeff hp hp_top =
      T.twistSign := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  exact (torusTwistSign_eq_of_exponent A _ _ hp hp_top (p' := 2) (by simp) (by simp)).trans
    (torusTwistSign_eq_of_atlas _ _ _ A _ _)

/-- The coefficients of the normal operator of `T'`, when its values on constants are those of the
normal operator of `T` pulled back along `φ x = b + a x`, whose differential is multiplication by
`a`: they are `conj a ν (b + a x)` and `conj a μ (b + a x)`. -/
private theorem torusCoeff_eq_of_normalOperator (T T' : NormallyFramedTorus J hW) {a : ℂ}
    (ha : a ≠ 0) (h : ∀ z, a * z ∈ T.lattice ↔ z ∈ T'.lattice) (b : ℂ ⧸ T.lattice)
    (hop : ∀ (c : ℂ) x (v : ℂ), T'.normalOperator (fun _ ↦ c) x v =
      T.normalOperator (fun _ ↦ c) (b + torusDilation T.lattice T'.lattice ha h x) (a * v)) :
    torusLinearCoeff T'.normalOperator = (fun x ↦ conj a *
        torusLinearCoeff T.normalOperator (b + torusDilation T.lattice T'.lattice ha h x)) ∧
      torusConjCoeff T'.normalOperator = fun x ↦ conj a *
        torusConjCoeff T.normalOperator (b + torusDilation T.lattice T'.lattice ha h x) := by
  have : IsContMDiffRiemannianBundle I' 1 W (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  have hop' (c : ℂ) (x) : T'.normalOperator (fun _ ↦ c) x =
      torusCauchyRiemannOperator T'.lattice
        (fun y ↦ conj a *
          torusLinearCoeff T.normalOperator (b + torusDilation T.lattice T'.lattice ha h y))
        (fun y ↦ conj a *
          torusConjCoeff T.normalOperator (b + torusDilation T.lattice T'.lattice ha h y))
        (fun _ ↦ c) x := by
    refine ContinuousLinearMap.ext fun (v : ℂ) ↦ ?_
    rw [hop, T.isRealCauchyRiemannOperator_normalOperator.apply_eq_torusCauchyRiemannOperator
      mdifferentiableAt_const, torusCauchyRiemannOperator_apply, torusCauchyRiemannOperator_apply]
    -- `∂bar` of a constant vanishes. The vectors `a v` and `v` lie in `ℂ`, which is only
    -- definitionally the tangent space, so `simp` cannot find them and they are given explicitly.
    rw [dbarFunction_const_apply _ c _ (a * v), dbarFunction_const_apply _ c x v, map_mul]
    ring
  exact ⟨torusLinearCoeff_eq_of_apply_const hop', torusConjCoeff_eq_of_apply_const hop'⟩

omit [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- Two framed tori with the same image differ by a diffeomorphism of their parametrizing tori,
which is holomorphic because both parametrizations are `J`-holomorphic. -/
private theorem exists_diffeomorph_comp_eq (T T' : NormallyFramedTorus J hW)
    (h : range T.toSmoothEmbedding = range T'.toSmoothEmbedding) :
    ∃ φ : (ℂ ⧸ T'.lattice) ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ T.lattice),
      T.toSmoothEmbedding ∘ φ = T'.toSmoothEmbedding ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := by
  obtain ⟨φ, hφ⟩ := T'.toSmoothEmbedding.isSmoothEmbedding_toFun.exists_diffeomorph_of_range_eq
    T.toSmoothEmbedding.isSmoothEmbedding_toFun h.symm
  have hcomp : T.toSmoothEmbedding ∘ φ = T'.toSmoothEmbedding := funext hφ
  refine ⟨φ, hcomp, fun x ↦ isPseudoholomorphicAt_ofComplexManifold_iff.1
    (IsPseudoholomorphicAt.of_comp (v := T.toSmoothEmbedding) ?_
      (T.isPseudoholomorphic.isPseudoholomorphicAt (φ x))
      (T.toSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (φ x))
      (φ.contMDiff.mdifferentiable (by simp) x))⟩
  rw [hcomp]
  exact T'.isPseudoholomorphic.isPseudoholomorphicAt x

/-- **The normal operators of two framed tori with the same image.** Let `T` and `T'` be framed
pseudoholomorphic tori with the same image in `X`. Their parametrizations differ by an affine
isomorphism `x ↦ b + a x` of `ℂ ⧸ Λ'` onto `ℂ ⧸ Λ`, and there is a smooth nowhere vanishing
function `g` on `ℂ ⧸ Λ'` such that the coefficients `ν'` and `μ'` of the normal operator of `T'`
are `conj a ν (b + a x) + ∂bar g / g` and `conj a μ (b + a x) conj g / g`, where `ν` and `μ` are
those of `T`. -/
theorem exists_torusCoeff_eq_of_range_eq (T T' : NormallyFramedTorus J hW)
    (h : range T.toSmoothEmbedding = range T'.toSmoothEmbedding) :
    ∃ (a : ℂ) (ha : a ≠ 0) (hΛ : ∀ z, a * z ∈ T.lattice ↔ z ∈ T'.lattice) (b : ℂ ⧸ T.lattice)
      (g : ℂ ⧸ T'.lattice → ℂ), (∀ x, T'.toSmoothEmbedding x =
        T.toSmoothEmbedding (b + torusDilation T.lattice T'.lattice ha hΛ x)) ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ x, g x ≠ 0) ∧
      (∀ x, torusLinearCoeff T'.normalOperator x =
        conj a * torusLinearCoeff T.normalOperator
            (b + torusDilation T.lattice T'.lattice ha hΛ x) +
          (ofComplexManifold ℂ (ℂ ⧸ T'.lattice)).dbarFunction g x (1 : ℂ) / g x) ∧
      ∀ x, torusConjCoeff T'.normalOperator x =
        conj a * torusConjCoeff T.normalOperator
          (b + torusDilation T.lattice T'.lattice ha hΛ x) * conj (g x) / g x := by
  -- The reparametrization `φ` is affine, since it is holomorphic.
  obtain ⟨φ, hcomp, hφh⟩ := T.exists_diffeomorph_comp_eq T' h
  obtain ⟨a, ha, hΛ, b, hb⟩ := exists_eq_add_torusDilation_of_injective hφh φ.injective
  -- The frame of `T`, pulled back along `φ`.
  let hJ := T.mapsTo_tangentRange
  let hJ' := T'.mapsTo_tangentRange
  obtain ⟨e', he's, hrel⟩ := SmoothEmbedding.exists_contMDiff_normalMap_fiberEquiv_eq (P := ℂ)
    (by simp) φ hcomp (by simp [hW]) hJ hJ' T.contMDiff_frame
  have he' (y) : e' y ≠ 0 := fun h₀ ↦ T.frame_ne_zero (φ y) <| by
    have := hrel y
    rw [h₀, map_zero, map_zero, eq_comm, map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)]
      at this
    exact this
  let T'' : NormallyFramedTorus J hW :=
    { T' with frame := e', frame_ne_zero := he', contMDiff_frame := he's }
  have hd (x : ℂ ⧸ T'.lattice) (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x v = a * v := by
    rw [show (φ : ℂ ⧸ T'.lattice → ℂ ⧸ T.lattice) = _ from funext hb]
    exact mfderiv_add_torusDilation_apply ha hΛ b x v
  have hop (c : ℂ) (x) (v : ℂ) : T''.normalOperator (fun _ ↦ c) x v =
      T.normalOperator (fun _ ↦ c) (b + torusDilation T.lattice T'.lattice ha hΛ x) (a * v) := by
    refine (SmoothEmbedding.lineFrameOperator_normalCauchyRiemannOperator_comp_right (P := ℂ)
      (σ := fun _ ↦ c) (by simp) hcomp (by simp [hW])
      (.of_forall T.isPseudoholomorphic.isPseudoholomorphicAt) (.of_forall hφh) hJ hJ'
      T.frame_ne_zero he' (T.contMDiff_frame.mdifferentiable (by simp) _)
      (he's.mdifferentiable (by simp) x) (.of_forall hrel) mdifferentiableAt_const v).trans ?_
    rw [hd]
    exact congrArg (fun y ↦ T.normalOperator (fun _ ↦ c) y (a * v)) (hb x)
  obtain ⟨hν, hμ⟩ := T.torusCoeff_eq_of_normalOperator T'' ha hΛ b hop
  -- The frame of `T'` is `g` times the frame of `T` pulled back along `φ`.
  obtain ⟨g, hg, hg₀, -, hgν, hgμ⟩ :=
    T'.toSmoothEmbedding.exists_torusCoeff_lineFrameOperator_normalCauchyRiemannOperator_eq J
      (by simp) (by simp [hW]) hJ' T'.isPseudoholomorphic he' T'.frame_ne_zero he's
      T'.contMDiff_frame
  exact ⟨a, ha, hΛ, b, g, fun x ↦ (congrFun hcomp x).symm.trans (congrArg _ (hb x)), hg, hg₀,
    fun x ↦ (hgν x).trans (congrArg (· + _) (congrFun hν x)),
    fun x ↦ (hgμ x).trans (congrArg (· * _ / _) (congrFun hμ x))⟩

/-- **The twisted signs of an embedded torus depend only on its image.** Let `T` and `T'` be framed
pseudoholomorphic tori with the same image in `X`. There is an isomorphism of their lattices
`ε : Λ' ≃ Λ` such that `T'.twistSign (χ ∘ ε) = T.twistSign χ` for every sign character `χ` of
`Λ`. -/
theorem exists_twistSign_comp_eq_of_range_eq (T T' : NormallyFramedTorus J hW)
    (h : range T.toSmoothEmbedding = range T'.toSmoothEmbedding) :
    ∃ ε : T'.lattice ≃+ T.lattice, ∀ χ,
      T'.twistSign (χ.comp ε.toAddMonoidHom) = T.twistSign χ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨a, ha, hΛ, b, g, -, hg, hg₀, hν', hμ'⟩ := T.exists_torusCoeff_eq_of_range_eq T' h
  have hν := T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusLinearCoeff
  have hμ := T.contMDiffCovariantDerivativeOn_normalOperator.contMDiff_torusConjCoeff
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ b + x :=
    contMDiff_const.add contMDiff_id (f := fun _ ↦ b)
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ ↦ conj a * z :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hδ := (torusDilation T.lattice T'.lattice ha hΛ).contMDiff
  refine ⟨torusDilationLatticeEquiv T.lattice T'.lattice ha hΛ, fun χ ↦ ?_⟩
  -- Change the frame, then dilate, then translate.
  exact (congrFun (torusTwistSign_eq_of_frame _
    (hc.comp ((hν.comp hτ).comp hδ)) (hc.comp ((hμ.comp hτ).comp hδ))
    _ _ hg hg₀ hν' hμ' _ _) _).trans
      ((torusTwistSign_comp_torusDilationLatticeEquiv (hν.comp hτ) (hμ.comp hτ) ha hΛ _ _
        (fun _ ↦ rfl) (fun _ ↦ rfl) _ _ χ).trans
        (congrFun (torusTwistSign_eq_of_translation hν hμ (hν.comp hτ) (hμ.comp hτ) b
          (fun _ ↦ rfl) (fun _ ↦ rfl) _ _) χ))

/-- **Taubes's label `(σ, i)` of a framed torus**: `σ` is the untwisted determinant sign of its
normal operator, which is `±1` when the operator is nondegenerate and `0` otherwise, and `i` is the
number of the three nonzero sign characters with twisted sign `-1`. -/
def label : SignType × Fin 4 :=
  (T.twistSign 0, twistLabel (ZLattice.finrank_addSubgroup_eq_two T.lattice) T.twistSign)

/-- The sign `σ` of the label is the untwisted sign. -/
@[simp]
theorem label_fst : T.label.1 = T.twistSign 0 := (rfl)

/-- The index `i` of the label is the twist label of the twisted signs. -/
@[simp]
theorem label_snd :
    T.label.2 = twistLabel (ZLattice.finrank_addSubgroup_eq_two T.lattice) T.twistSign := (rfl)

variable {T} in
/-- **The label of an embedded torus depends only on its image.** Framed pseudoholomorphic tori
with the same image in `X` have the same label `(σ, i)`. -/
theorem label_eq_of_range_eq {T' : NormallyFramedTorus J hW}
    (h : range T.toSmoothEmbedding = range T'.toSmoothEmbedding) : T.label = T'.label := by
  obtain ⟨ε, hε⟩ := T.exists_twistSign_comp_eq_of_range_eq T' h
  have hs : T.twistSign = T'.twistSign ∘ ε.symm.addMonoidHomCongrLeft :=
    funext fun χ ↦ (hε χ).symm
  refine Prod.ext ?_ (Fin.ext ?_)
  · rw [label_fst, label_fst, ← hε, AddMonoidHom.zero_comp]
  · rw [label_snd, label_snd, val_twistLabel, val_twistLabel, hs,
      twistIndex_comp_addMonoidHomCongrLeft]

variable {T} in
/-- The label `(σ, i)` depends only on the lattice and on the coefficients of the normal operator,
even for tori that are pseudoholomorphic for different structures. -/
theorem label_eq_of_torusCoeff_eq {J' : SmoothAlmostComplexStructure I' X}
    {T' : NormallyFramedTorus J' hW} (hΛ : T'.lattice = T.lattice)
    (hν : ∀ z : ℂ, torusLinearCoeff T'.normalOperator z = torusLinearCoeff T.normalOperator z)
    (hμ : ∀ z : ℂ, torusConjCoeff T'.normalOperator z = torusConjCoeff T.normalOperator z) :
    T'.label = T.label := by
  obtain ⟨Λ, f, hf, e, he, hes⟩ := T
  obtain ⟨Λ', f', hf', e', he', hes'⟩ := T'
  obtain rfl : Λ' = Λ := hΛ
  have h : twistSign ⟨Λ', f', hf', e', he', hes'⟩ = twistSign ⟨Λ', f, hf, e, he, hes⟩ :=
    torusTwistSign_congr _ _ _ _ _ (funext fun x ↦ QuotientAddGroup.induction_on x hν)
      (funext fun x ↦ QuotientAddGroup.induction_on x hμ) _ _
  rw [label, label, h]

/-- **Degenerate twists.** The sign of a framed torus twisted by `χ` is `0` exactly when its normal
equation `∂bar v + ν v + μ conj v = 0` has a nonzero `C¹` solution on `ℂ` twisted by `χ`. -/
theorem twistSign_eq_zero_iff (χ : T.lattice →+ ZMod 2) :
    T.twistSign χ = 0 ↔
      signTwisted ℝ T.lattice.subtype χ ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ torusLinearCoeff T.normalOperator z)
          (fun z : ℂ ↦ torusConjCoeff T.normalOperator z) ≠ ⊥ :=
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  torusTwistSign_eq_zero_iff _ _ _ _ _ χ

/-- **The label of a torus with complex-linear normal operator is `(+, 0)`** when its untwisted
normal operator is nondegenerate. -/
theorem label_eq_of_torusConjCoeff_eq_zero (h : ∀ x, torusConjCoeff T.normalOperator x = 0)
    (h₀ : T.twistSign 0 ≠ 0) : T.label = (1, 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have h₁ : T.twistSign 0 ≠ -1 := torusTwistSign_ne_neg_one _ _ _ h _ _ 0
  refine Prod.ext ?_
    (twistLabel_torusTwistSign_eq_zero _ _ _ (ZLattice.finrank_addSubgroup_eq_two T.lattice) h _ _)
  rw [label_fst]
  generalize T.twistSign 0 = s at h₀ h₁
  cases s <;> simp_all

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The coefficients of the normal operator of a framed torus do not depend on the metric** of `X`
through which its normal Cauchy–Riemann operator is defined: the functions `ν` and `μ` of
`∂bar + ν + μ conj` are the same for any two smooth metrics. -/
theorem torusCoeff_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I' y))
    (hg : letI := g; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)) :
    (letI := g; torusLinearCoeff T.normalOperator) =
        (letI := g'; torusLinearCoeff T.normalOperator) ∧
      (letI := g; torusConjCoeff T.normalOperator) =
        (letI := g'; torusConjCoeff T.normalOperator) := by
  have h1 : (letI := g; IsContMDiffRiemannianBundle I' 1 W (fun y : X ↦ TangentSpace I' y)) :=
    letI := g; .of_le (n := ∞) (by simp)
  have h1' : (letI := g'; IsContMDiffRiemannianBundle I' 1 W (fun y : X ↦ TangentSpace I' y)) :=
    letI := g'; .of_le (n := ∞) (by simp)
  have hop (c : ℂ) (x) : (letI := g; T.normalOperator) (fun _ ↦ c) x =
      (letI := g'; T.normalOperator) (fun _ ↦ c) x := by
    let := T.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    let := T.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    rw [(letI := g; T.normalOperator_def), (letI := g'; T.normalOperator_def)]
    refine (letI := g; lineFrameOperator_apply _ T.frame_ne_zero _ _ x).trans
      (.trans (congrArg _ ?_) (letI := g'; lineFrameOperator_apply _ T.frame_ne_zero _ _ x).symm)
    exact T.toSmoothEmbedding.normalCauchyRiemannOperator_congr_riemannianBundle (by simp)
      (by simp [hW]) (.of_forall T.isPseudoholomorphic.isPseudoholomorphicAt) _ g g' h1 h1'
      (mdifferentiableAt_const.smul_totalSpace (T.contMDiff_frame.mdifferentiable (by simp) x))
  exact ⟨funext fun x ↦ by rw [torusLinearCoeff_apply, torusLinearCoeff_apply, hop, hop],
    funext fun x ↦ by rw [torusConjCoeff_apply, torusConjCoeff_apply, hop, hop]⟩

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The twisted signs of a framed torus do not depend on the metric** of `X` through which its
normal Cauchy–Riemann operator is defined. -/
theorem twistSign_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I' y))
    (hg : letI := g; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)) :
    (letI := g; T.twistSign) = (letI := g'; T.twistSign) :=
  torusTwistSign_congr _ _ _ _ _ (T.torusCoeff_congr_riemannianBundle g g' hg hg').1
    (T.torusCoeff_congr_riemannianBundle g g' hg hg').2 _ _

omit [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The label of a framed torus does not depend on the metric** of `X`. -/
theorem label_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I' y))
    (hg : letI := g; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)) :
    (letI := g; T.label) = (letI := g'; T.label) := by
  simp only [label, T.twistSign_congr_riemannianBundle g g' hg hg']

end NormallyFramedTorus

end TauCeti
