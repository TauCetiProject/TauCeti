/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Isomorphism
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Clifford.Projection
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Clifford
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Complexification

/-!
# The spinor bundle of a `Spinᶜ` structure with its Riemannian metric

Let `s` be a `Spinᶜ` structure of rank four on `E → B`, with spinor bundle `W = W⁺ ⊕ W⁻`. The fibres
`W⁺_x × W⁻_x` of the direct sum carry the maximum norm. The metric of `W` as a Clifford module is
instead the orthogonal sum

`⟪(ψ⁺, ψ⁻), (φ⁺, φ⁻)⟫ = ⟪ψ⁺, φ⁺⟫ + ⟪ψ⁻, φ⁻⟫`

of the real parts of the Hermitian metrics of `W^±` (`TauCeti.SpinCStructure.spinorMetric`). This
file introduces the copy of `W` whose fibres carry this inner product
(`TauCeti.SpinCStructure.metricSpinorBundle`) and the structure of `W` on it, in the form in which
analysis on a Riemannian bundle of Clifford modules uses it.

A vector `ψ` of the copy is read through its components `(ψ⁺, ψ⁻)`, a continuous linear equivalence
from the fibre of the copy to `W⁺_x × W⁻_x` (`TauCeti.SpinCStructure.spinorComponents`). The bundle
maps below are defined through it and characterized by the components of their values.

* **Frames.** A point `p` of the principal bundle over `x` identifies `W_x` with the model Clifford
  module: the half-spinor frames `W^±_x → W` are isometries onto the two eigenspaces of the
  chirality, which are orthogonal, so their sum is a linear isometry `W_x ≃ W`
  (`TauCeti.SpinCStructure.spinorFrame`). Together with the frame `E x ≃ V` of the same point `p` it
  carries Clifford multiplication to that of the model, and multiplication by `i` to multiplication
  by `i`.
* **Clifford multiplication** `c` and **the complex structure** `i`
  (`TauCeti.SpinCStructure.metricCliffordMul`, `TauCeti.SpinCStructure.spinorComplexStructure`), as
  bundle maps of the copy.
* **The Clifford projection.** For a field `Ω` of two-vectors the Clifford projection `P_x(Ω x)` of
  `W⁺_x`, extended by zero to `W⁻_x`, is a field of endomorphisms of `W`
  (`TauCeti.SpinCStructure.spinorProjection`). It is self-adjoint and complex linear, and it is a
  projection when `Ω` is self-dual of norm `√2`, as for the symplectic form of a compatible metric.
* **The positive half-spinors** embed isometrically (`TauCeti.SpinCStructure.positiveSpinor`).
* **Smooth sections.** A section of the copy is smooth exactly when its two components are. The
  complex structure is smooth, and Clifford multiplication and the inclusion of the positive
  half-spinors carry differentiable, respectively smooth, sections to such sections.

## Main definitions

* `TauCeti.SpinCStructure.spinorMetric`: the orthogonal-sum metric on `W⁺ ⊕ W⁻`.
* `TauCeti.SpinCStructure.metricSpinorBundle`: the spinor bundle with this metric on its fibres.
* `TauCeti.SpinCStructure.spinorComponents`: the components `(ψ⁺, ψ⁻)` of a vector of this bundle.
* `TauCeti.SpinCStructure.spinorFrame`: the isometric frame `W_x ≃ W` of a point of the principal
  bundle.
* `TauCeti.SpinCStructure.metricCliffordMul`, `TauCeti.SpinCStructure.spinorComplexStructure`,
  `TauCeti.SpinCStructure.spinorProjection`: Clifford multiplication, multiplication by `i` and the
  Clifford projection of a field of two-vectors.
* `TauCeti.SpinCStructure.positiveSpinor`: the isometric inclusion `W⁺_x → W_x`.

## Main results

* `TauCeti.SpinCStructure.spinorFrame_metricCliffordMul`,
  `TauCeti.SpinCStructure.spinorFrame_spinorComplexStructure`,
  `TauCeti.SpinCStructure.spinorFrame_spinorProjection`: the three bundle maps in a frame.
* `TauCeti.SpinCStructure.inner_spinorProjection_left_eq_right`,
  `TauCeti.SpinCStructure.spinorProjection_spinorProjection`,
  `TauCeti.SpinCStructure.spinorProjection_comp_spinorComplexStructure`: the Clifford projection is
  self-adjoint, idempotent and complex linear.
* `TauCeti.SpinCStructure.contMDiffAt_section_metricSpinorBundle_iff`,
  `TauCeti.SpinCStructure.mdifferentiableAt_section_metricSpinorBundle_iff`: a section is smooth or
  differentiable at a point exactly when its half-spinor components are.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §5 (Dirac bundles).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d).
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

/-- The real inner product `Re ⟪·, ·⟫` of the model half-spinors, through which the half-spinor
fibres carry their real inner products. -/
local instance instInnerProductSpaceRealHalfSpinModelSpinorMetric {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
    {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
    {b : OrthonormalBasis (Fin 4) ℝ V} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ} :
    InnerProductSpace ℝ (o.HalfSpinModel hQ b ρ hρ ε) :=
  InnerProductSpace.complexToReal

namespace TauCeti.SpinCStructure

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC]

variable (o hQ b ρ hρ IB) in
/-- **The metric of the spinor bundle** `W⁺ ⊕ W⁻`: the orthogonal sum
`⟪ψ⁺, φ⁺⟫ + ⟪ψ⁻, φ⁻⟫` of the real inner products of the half-spinor bundles
(`TauCeti.SpinCStructure.spinorMetric_inner`), a smooth Riemannian metric on the direct sum. -/
def spinorMetric :
    ContMDiffRiemannianMetric IB ∞
      (o.HalfSpinModel hQ b ρ hρ 1 × o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
      (s.halfSpinorBundle o hQ b ρ hρ 1 ×ᵇ s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ))) :=
  (ContMDiffRiemannianMetric.ofInnerProductSpace IB ∞ (o.HalfSpinModel hQ b ρ hρ 1)
    (s.halfSpinorBundle o hQ b ρ hρ 1)).prod
      (ContMDiffRiemannianMetric.ofInnerProductSpace IB ∞ (o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
        (s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ))))

/-- The metric on `W⁺ ⊕ W⁻` is the orthogonal sum of the metrics of the half-spinor bundles. -/
theorem spinorMetric_def :
    s.spinorMetric o hQ b ρ hρ IB =
      (ContMDiffRiemannianMetric.ofInnerProductSpace IB ∞ (o.HalfSpinModel hQ b ρ hρ 1)
        (s.halfSpinorBundle o hQ b ρ hρ 1)).prod
          (ContMDiffRiemannianMetric.ofInnerProductSpace IB ∞
            (o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))
            (s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)))) :=
  (rfl)

/-- The metric of the spinor bundle: `⟪ψ, φ⟫ = ⟪ψ⁺, φ⁺⟫ + ⟪ψ⁻, φ⁻⟫`. -/
@[simp]
theorem spinorMetric_inner (x : B)
    (ψ φ : (s.halfSpinorBundle o hQ b ρ hρ 1 ×ᵇ s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ))) x) :
    (s.spinorMetric o hQ b ρ hρ IB).inner x ψ φ = ⟪ψ.1, φ.1⟫_ℝ + ⟪ψ.2, φ.2⟫_ℝ := by
  rw [spinorMetric, ContMDiffRiemannianMetric.prod_inner,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner]

variable (o hQ b ρ hρ IB) in
/-- **The spinor bundle `W⁺ ⊕ W⁻` with its Riemannian metric**: the copy of the direct sum whose
fibres carry the inner product `⟪ψ⁺, φ⁺⟫ + ⟪ψ⁻, φ⁻⟫`
(`TauCeti.SpinCStructure.inner_metricSpinorBundle`), in place of the maximum norm of the product. -/
abbrev metricSpinorBundle : B → Type _ :=
  WithFiberMetric (s.spinorMetric o hQ b ρ hρ IB).toContinuousRiemannianMetric

variable (o hQ b ρ hρ IB) in
/-- **The components** `(ψ⁺, ψ⁻)` of a vector `ψ` of the spinor bundle with its metric: the inverse
of the transport `TauCeti.WithFiberMetric.toWithFiberMetric` of `W⁺_x × W⁻_x` to the copy. It is not
an isometry, since the product carries the maximum norm. -/
def spinorComponents (x : B) :
    s.metricSpinorBundle o hQ b ρ hρ IB x ≃L[ℝ]
      s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x :=
  (WithFiberMetric.toWithFiberMetric
    (s.spinorMetric o hQ b ρ hρ IB).toContinuousRiemannianMetric x).symm

/-- The components of a vector of the copy are the vector itself, as an element of the product.
Statements about sections of the copy are reduced to sections of `W⁺ ⊕ W⁻` by this identity. -/
theorem spinorComponents_apply {x : B} (ψ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    s.spinorComponents o hQ b ρ hρ IB x ψ = ψ :=
  WithFiberMetric.toWithFiberMetric_symm_apply _ x ψ

/-- Two vectors of the spinor bundle with the same components are equal. -/
@[ext]
theorem metricSpinorBundle_ext {x : B} {ψ φ : s.metricSpinorBundle o hQ b ρ hρ IB x}
    (h₁ : (s.spinorComponents o hQ b ρ hρ IB x ψ).1 = (s.spinorComponents o hQ b ρ hρ IB x φ).1)
    (h₂ : (s.spinorComponents o hQ b ρ hρ IB x ψ).2 = (s.spinorComponents o hQ b ρ hρ IB x φ).2) :
    ψ = φ :=
  (s.spinorComponents o hQ b ρ hρ IB x).injective (Prod.ext h₁ h₂)

/-- The inner product of the fibres of the spinor bundle: `⟪ψ, φ⟫ = ⟪ψ⁺, φ⁺⟫ + ⟪ψ⁻, φ⁻⟫`. -/
theorem inner_metricSpinorBundle {x : B} (ψ φ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    ⟪ψ, φ⟫_ℝ =
      ⟪(s.spinorComponents o hQ b ρ hρ IB x ψ).1, (s.spinorComponents o hQ b ρ hρ IB x φ).1⟫_ℝ +
        ⟪(s.spinorComponents o hQ b ρ hρ IB x ψ).2,
          (s.spinorComponents o hQ b ρ hρ IB x φ).2⟫_ℝ := by
  rw [← s.spinorMetric_inner (IB := IB), spinorComponents_apply, spinorComponents_apply]
  exact WithFiberMetric.inner_eq _ x ψ φ

/-- The norm of the fibres of the spinor bundle: `‖ψ‖² = ‖ψ⁺‖² + ‖ψ⁻‖²`. -/
theorem norm_sq_metricSpinorBundle {x : B} (ψ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    ‖ψ‖ ^ 2 = ‖(s.spinorComponents o hQ b ρ hρ IB x ψ).1‖ ^ 2 +
      ‖(s.spinorComponents o hQ b ρ hρ IB x ψ).2‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_metricSpinorBundle]

/-! ### Isometric frames -/

variable (o hQ b ρ hρ IB) in
/-- **The isometric frame of the spinor bundle** of a point `p` of the principal bundle over `x`:
the sum `(ψ⁺, ψ⁻) ↦ [p, ·]⁻¹ ψ⁺ + [p, ·]⁻¹ ψ⁻` of the two half-spinor frames, a linear isometry from
`W_x` onto the model Clifford module `W` (`TauCeti.SpinCStructure.spinorFrame_apply`). -/
def spinorFrame {x : B} (p : s.P x) : s.metricSpinorBundle o hQ b ρ hρ IB x ≃ₗᵢ[ℝ] W :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := ((halfSpinorFrame o hQ b ρ hρ 1 s p).toLinearMap ∘ₗ LinearMap.fst ℝ _ _ +
        (halfSpinorFrame o hQ b ρ hρ (-(1 : ℂ)) s p).toLinearMap ∘ₗ LinearMap.snd ℝ _ _) ∘ₗ
          (s.spinorComponents o hQ b ρ hρ IB x).toLinearMap
      norm_map' := fun ψ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
        ((s.norm_halfSpinorFrame_add_sq p _ _).trans (s.norm_sq_metricSpinorBundle ψ).symm) }
    fun w ↦ let ⟨ψ, φ, h⟩ := s.exists_halfSpinorFrame_add_eq p w
      ⟨(s.spinorComponents o hQ b ρ hρ IB x).symm (ψ, φ), by simpa using h⟩

/-- The frame of the spinor bundle is the sum of the half-spinor frames. -/
theorem spinorFrame_apply {x : B} (p : s.P x) (ψ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    s.spinorFrame o hQ b ρ hρ IB p ψ =
      halfSpinorFrame o hQ b ρ hρ 1 s p (s.spinorComponents o hQ b ρ hρ IB x ψ).1 +
        halfSpinorFrame o hQ b ρ hρ (-(1 : ℂ)) s p (s.spinorComponents o hQ b ρ hρ IB x ψ).2 :=
  (rfl)

variable (o hQ b ρ hρ IB) in
/-- **Clifford multiplication on the spinor bundle with its metric**: the map
`TauCeti.SpinCStructure.spinorCliffordMul`, `c(v) (ψ⁺, ψ⁻) = (c(v) ψ⁻, c(v) ψ⁺)`, on the fibres of
`TauCeti.SpinCStructure.metricSpinorBundle`. -/
def metricCliffordMul (x : B) :
    E x →L[ℝ] s.metricSpinorBundle o hQ b ρ hρ IB x →L[ℝ] s.metricSpinorBundle o hQ b ρ hρ IB x :=
  s.spinorCliffordMul o hQ b ρ hρ x

/-- Clifford multiplication does not depend on the metric of the fibres. -/
theorem metricCliffordMul_def :
    s.metricCliffordMul o hQ b ρ hρ IB = s.spinorCliffordMul o hQ b ρ hρ :=
  -- The fibre of the copy unfolds to `W⁺_x × W⁻_x`, on which `spinorCliffordMul` acts. This form is
  -- the one that `CovariantDerivative.isCliffordCompatible_withFiberMetric_iff` takes.
  (rfl)

/-- Clifford multiplication exchanges the half-spinors: `c(v) (ψ⁺, ψ⁻) = (c(v) ψ⁻, c(v) ψ⁺)`. -/
@[simp]
theorem spinorComponents_metricCliffordMul {x : B} (v : E x)
    (ψ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    s.spinorComponents o hQ b ρ hρ IB x (s.metricCliffordMul o hQ b ρ hρ IB x v ψ) =
      (s.cliffordMul o hQ b ρ hρ (neg_neg (1 : ℂ)).symm x v
          (s.spinorComponents o hQ b ρ hρ IB x ψ).2,
        s.cliffordMul o hQ b ρ hρ rfl x v (s.spinorComponents o hQ b ρ hρ IB x ψ).1) := by
  rw [metricCliffordMul_def, spinorComponents_apply, spinorComponents_apply]
  exact s.spinorCliffordMul_apply v ψ

/-- **The frames are Clifford linear**: the frames of `W_x` and `E x` of the same point `p` carry
`c(v)` to Clifford multiplication by the image of `v` on the model. -/
@[simp]
theorem spinorFrame_metricCliffordMul {x : B} (p : s.P x) (v : E x)
    (ψ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    s.spinorFrame o hQ b ρ hρ IB p (s.metricCliffordMul o hQ b ρ hρ IB x v ψ) =
      ρ (ι Q (s.vectorFrame b p v)) (s.spinorFrame o hQ b ρ hρ IB p ψ) := by
  rw [spinorFrame_apply, spinorFrame_apply, spinorComponents_metricCliffordMul,
    halfSpinorFrame_cliffordMul,
    halfSpinorFrame_cliffordMul, map_add, add_comm]

variable (o hQ b ρ hρ IB) in
/-- **The complex structure of the spinor bundle with its metric**: multiplication by `i` on the
fibres of `TauCeti.SpinCStructure.metricSpinorBundle`. -/
def spinorComplexStructure (x : B) :
    s.metricSpinorBundle o hQ b ρ hρ IB x →L[ℝ] s.metricSpinorBundle o hQ b ρ hρ IB x :=
  ContinuousLinearEquiv.toContinuousLinearMap (Complex.smulIEquiv
    (s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x))

/-- The complex structure of the spinor bundle is multiplication by `i` on the direct sum. -/
theorem spinorComplexStructure_def :
    s.spinorComplexStructure o hQ b ρ hρ IB = fun x ↦ ContinuousLinearEquiv.toContinuousLinearMap
      (Complex.smulIEquiv
        (s.halfSpinorBundle o hQ b ρ hρ 1 x × s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x)) :=
  -- As for `metricCliffordMul_def`: the fibre of the copy unfolds to `W⁺_x × W⁻_x`.
  (rfl)

/-- The complex structure of the spinor bundle: `(ψ⁺, ψ⁻) ↦ (i ψ⁺, i ψ⁻)`. -/
@[simp]
theorem spinorComponents_spinorComplexStructure {x : B}
    (ψ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    s.spinorComponents o hQ b ρ hρ IB x (s.spinorComplexStructure o hQ b ρ hρ IB x ψ) =
      (Complex.I • (s.spinorComponents o hQ b ρ hρ IB x ψ).1,
        Complex.I • (s.spinorComponents o hQ b ρ hρ IB x ψ).2) := by
  rw [spinorComplexStructure_def, spinorComponents_apply, spinorComponents_apply]
  -- The fibre of the copy unfolds to `W⁺_x × W⁻_x`, so `ψ` is the pair `(ψ.1, ψ.2)` by eta, and
  -- `i • (ψ.1, ψ.2)` is `(i • ψ.1, i • ψ.2)` by the definition of the scalar action on a product.
  -- The copy is not syntactically the product, so neither step can be done by rewriting.
  exact Complex.smulIEquiv_apply (ψ.1, ψ.2)

/-- The frames of the spinor bundle commute with multiplication by `i`. -/
@[simp]
theorem spinorFrame_spinorComplexStructure {x : B} (p : s.P x)
    (ψ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    s.spinorFrame o hQ b ρ hρ IB p (s.spinorComplexStructure o hQ b ρ hρ IB x ψ) =
      Complex.I • s.spinorFrame o hQ b ρ hρ IB p ψ := by
  rw [spinorFrame_apply, spinorFrame_apply, spinorComponents_spinorComplexStructure,
    halfSpinorFrame_smul, halfSpinorFrame_smul, smul_add]

/-! ### The Clifford projection -/

variable (o hQ b ρ hρ IB) in
/-- **The Clifford projection of the spinor bundle** for a field `Ω` of two-vectors: the
endomorphism `(ψ⁺, ψ⁻) ↦ (P_x(Ω x) ψ⁺, 0)` of `W_x`, for the Clifford projection
`TauCeti.SpinCStructure.cliffordProjection` of the positive half-spinors. When `Ω x` is self-dual of
norm `√2`, as for the symplectic form of a compatible metric, this is the orthogonal projection of
`W` to the `2`-eigenspace in `W⁺` of the Clifford map of `Ω`, which is the canonical line when `s`
is the canonical `Spinᶜ` structure. -/
def spinorProjection (Ω : Π x, ⋀[ℝ]^2 (E x)) (x : B) :
    s.metricSpinorBundle o hQ b ρ hρ IB x →L[ℝ] s.metricSpinorBundle o hQ b ρ hρ IB x :=
  (s.spinorComponents o hQ b ρ hρ IB x).symm.toContinuousLinearMap ∘L
    ((s.cliffordProjection o hQ b ρ hρ x (Ω x)).restrictScalars ℝ).prodMap
      (0 : s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x →L[ℝ]
        s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x) ∘L
      (s.spinorComponents o hQ b ρ hρ IB x).toContinuousLinearMap

/-- The Clifford projection of the spinor bundle acts on `W⁺` and vanishes on `W⁻`. -/
@[simp]
theorem spinorComponents_spinorProjection (Ω : Π x, ⋀[ℝ]^2 (E x)) {x : B}
    (ψ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    s.spinorComponents o hQ b ρ hρ IB x (s.spinorProjection o hQ b ρ hρ IB Ω x ψ) =
      (s.cliffordProjection o hQ b ρ hρ x (Ω x) (s.spinorComponents o hQ b ρ hρ IB x ψ).1, 0) :=
  (s.spinorComponents o hQ b ρ hρ IB x).apply_symm_apply _

variable (o hQ b ρ hρ IB) in
/-- **The inclusion of the positive half-spinors** `ψ ↦ (ψ, 0)` in the spinor bundle with its
metric, a linear isometry on each fibre. -/
def positiveSpinor (x : B) :
    s.halfSpinorBundle o hQ b ρ hρ 1 x →ₗᵢ[ℝ] s.metricSpinorBundle o hQ b ρ hρ IB x where
  toLinearMap := (s.spinorComponents o hQ b ρ hρ IB x).symm.toLinearMap ∘ₗ
    LinearMap.inl ℝ (s.halfSpinorBundle o hQ b ρ hρ 1 x)
      (s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)) x)
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((s.norm_sq_metricSpinorBundle _).trans ?_)
    simp

/-- The inclusion of the positive half-spinors is `ψ ↦ (ψ, 0)`. -/
@[simp]
theorem spinorComponents_positiveSpinor {x : B} (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.spinorComponents o hQ b ρ hρ IB x (s.positiveSpinor o hQ b ρ hρ IB x ψ) = (ψ, 0) :=
  (s.spinorComponents o hQ b ρ hρ IB x).apply_symm_apply _

/-- On the positive half-spinors the frame of the spinor bundle is the half-spinor frame. -/
@[simp]
theorem spinorFrame_positiveSpinor {x : B} (p : s.P x) (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.spinorFrame o hQ b ρ hρ IB p (s.positiveSpinor o hQ b ρ hρ IB x ψ) =
      halfSpinorFrame o hQ b ρ hρ 1 s p ψ := by
  rw [spinorFrame_apply, spinorComponents_positiveSpinor, map_zero, add_zero]

/-- On the positive half-spinors the projection of the spinor bundle is the Clifford projection. -/
@[simp]
theorem spinorProjection_positiveSpinor (Ω : Π x, ⋀[ℝ]^2 (E x)) {x : B}
    (ψ : s.halfSpinorBundle o hQ b ρ hρ 1 x) :
    s.spinorProjection o hQ b ρ hρ IB Ω x (s.positiveSpinor o hQ b ρ hρ IB x ψ) =
      s.positiveSpinor o hQ b ρ hρ IB x (s.cliffordProjection o hQ b ρ hρ x (Ω x) ψ) := by
  apply metricSpinorBundle_ext <;> simp

/-- **The projection of the spinor bundle in a frame**: on a spinor that the frame carries to a
positive half-spinor `φ` of the model, it is the Clifford projection of `φ`. -/
theorem spinorFrame_spinorProjection {x : B} (p : s.P x) (Ω : Π x, ⋀[ℝ]^2 (E x))
    {ψ : s.metricSpinorBundle o hQ b ρ hρ IB x} {φ : positiveHalfSpinors o ρ}
    (h : s.spinorFrame o hQ b ρ hρ IB p ψ = φ) :
    s.spinorFrame o hQ b ρ hρ IB p (s.spinorProjection o hQ b ρ hρ IB Ω x ψ) =
      SeibergWitten.cliffordProjection o ρ
        (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap (Ω x)) φ := by
  obtain ⟨φ, hφ⟩ := φ
  obtain ⟨a, rfl⟩ := s.exists_halfSpinorFrame_eq (o := o) (hQ := hQ) (b := b) (hρ := hρ) (ε := 1) p
    (positiveHalfSpinors_eq_eigenspace o ρ ▸ hφ)
  obtain rfl : ψ = s.positiveSpinor o hQ b ρ hρ IB x a :=
    (s.spinorFrame o hQ b ρ hρ IB p).injective (h.trans (s.spinorFrame_positiveSpinor p a).symm)
  rw [spinorProjection_positiveSpinor, spinorFrame_positiveSpinor,
    halfSpinorFrame_cliffordProjection]

/-- The Clifford projection of the spinor bundle is complex linear. -/
theorem spinorProjection_comp_spinorComplexStructure (Ω : Π x, ⋀[ℝ]^2 (E x)) (x : B) :
    (s.spinorProjection o hQ b ρ hρ IB Ω x).comp (s.spinorComplexStructure o hQ b ρ hρ IB x) =
      (s.spinorComplexStructure o hQ b ρ hρ IB x).comp (s.spinorProjection o hQ b ρ hρ IB Ω x) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  apply metricSpinorBundle_ext <;> simp

/-- The Clifford projection of the spinor bundle is self-adjoint. -/
theorem inner_spinorProjection_left_eq_right (Ω : Π x, ⋀[ℝ]^2 (E x)) {x : B}
    (ψ φ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    ⟪s.spinorProjection o hQ b ρ hρ IB Ω x ψ, φ⟫_ℝ =
      ⟪ψ, s.spinorProjection o hQ b ρ hρ IB Ω x φ⟫_ℝ := by
  rw [inner_metricSpinorBundle, inner_metricSpinorBundle, spinorComponents_spinorProjection,
    spinorComponents_spinorProjection, inner_zero_left, inner_zero_right]
  simp only [add_zero]
  have h := (s.isSelfAdjoint_cliffordProjection (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)
    (Ω x)).isSymmetric (s.spinorComponents o hQ b ρ hρ IB x ψ).1
      (s.spinorComponents o hQ b ρ hρ IB x φ).1
  refine (inner_real_eq_re_inner ℂ _ _).trans ((congrArg RCLike.re h).trans ?_)
  exact (inner_real_eq_re_inner ℂ _ _).symm

/-! ### Smooth sections -/

/-- The two half-spinor models. -/
local notation "S⁺⁻" => o.HalfSpinModel hQ b ρ hρ 1 × o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))

/-- A section of the spinor bundle with its metric is smooth at a point exactly when both of its
half-spinor components are. -/
theorem contMDiffAt_section_metricSpinorBundle_iff {n : ℕ∞ω}
    {ψ : Π y, s.metricSpinorBundle o hQ b ρ hρ IB y} {x : B} :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, S⁺⁻)) n (fun y ↦ TotalSpace.mk' S⁺⁻ y (ψ y)) x ↔
      ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y
          (s.spinorComponents o hQ b ρ hρ IB y (ψ y)).1) x ∧
      ContMDiffAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ)))) n
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))) y
          (s.spinorComponents o hQ b ρ hρ IB y (ψ y)).2) x := by
  -- The copy has the total space, topology and charts of `W⁺ ⊕ W⁻`.
  simp only [spinorComponents_apply]
  exact contMDiffAt_section_prod_iff

/-- A section of the spinor bundle with its metric is differentiable at a point exactly when both of
its half-spinor components are. -/
theorem mdifferentiableAt_section_metricSpinorBundle_iff
    {ψ : Π y, s.metricSpinorBundle o hQ b ρ hρ IB y} {x : B} :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, S⁺⁻)) (fun y ↦ TotalSpace.mk' S⁺⁻ y (ψ y)) x ↔
      MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1))
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y
          (s.spinorComponents o hQ b ρ hρ IB y (ψ y)).1) x ∧
      MDifferentiableAt IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))))
        (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ (-(1 : ℂ))) y
          (s.spinorComponents o hQ b ρ hρ IB y (ψ y)).2) x := by
  -- The copy has the total space, topology and charts of `W⁺ ⊕ W⁻`.
  simp only [spinorComponents_apply]
  exact mdifferentiableAt_section_prod_iff

/-- Multiplication by `i` is a smooth field of endomorphisms of the spinor bundle. -/
theorem contMDiff_spinorComplexStructure :
    ContMDiff IB (IB.prod 𝓘(ℝ, S⁺⁻ →L[ℝ] S⁺⁻)) ∞
      (fun x ↦ TotalSpace.mk' (S⁺⁻ →L[ℝ] S⁺⁻)
        (E := fun y ↦ s.metricSpinorBundle o hQ b ρ hρ IB y →L[ℝ]
          s.metricSpinorBundle o hQ b ρ hρ IB y) x
        (s.spinorComplexStructure o hQ b ρ hρ IB x)) := by
  rw [spinorComplexStructure_def]
  -- The copy has the total space, topology and charts of `W⁺ ⊕ W⁻`.
  exact contMDiff_smulIEquiv_bundle (G := S⁺⁻)
    (W := s.halfSpinorBundle o hQ b ρ hρ 1 ×ᵇ s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)))

/-- A `C^n` section `ψ` of `W⁺` is a `C^n` section `(ψ, 0)` of the spinor bundle. -/
theorem contMDiff_positiveSpinor {n : ℕ∞ω} {ψ : Π y, s.halfSpinorBundle o hQ b ρ hρ 1 y}
    (hψ : ContMDiff IB (IB.prod 𝓘(ℝ, o.HalfSpinModel hQ b ρ hρ 1)) n
      (fun y ↦ TotalSpace.mk' (o.HalfSpinModel hQ b ρ hρ 1) y (ψ y))) :
    ContMDiff IB (IB.prod 𝓘(ℝ, S⁺⁻)) n
      (fun y ↦ TotalSpace.mk' S⁺⁻ y (s.positiveSpinor o hQ b ρ hρ IB y (ψ y))) := by
  refine fun x ↦ s.contMDiffAt_section_metricSpinorBundle_iff.2 ?_
  simp only [spinorComponents_positiveSpinor]
  exact ⟨hψ x, (contMDiff_zeroSection ℝ (s.halfSpinorBundle o hQ b ρ hρ (-(1 : ℂ)))) x⟩

/-- Clifford multiplication `c(Y) ψ` of a vector field and a spinor field differentiable at `x` is
differentiable at `x`. -/
theorem mdifferentiableAt_metricCliffordMul
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
    [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ F)]
    (s : SpinCStructure F E 4) [ContMDiffFiberBundle ∞ SpinC s.P IB IC]
    (hs : ContMDiff (IB.prod IC) (IB.prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)) {x : B} {Y : Π y, E y}
    {ψ : Π y, s.metricSpinorBundle o hQ b ρ hρ IB y}
    (hY : MDiffAt (T% Y) x)
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, S⁺⁻)) (fun y ↦ TotalSpace.mk' S⁺⁻ y (ψ y)) x) :
    MDifferentiableAt IB (IB.prod 𝓘(ℝ, S⁺⁻)) (fun y ↦ TotalSpace.mk' S⁺⁻ y
      (s.metricCliffordMul o hQ b ρ hρ IB y (Y y) (ψ y))) x := by
  have hψ' := s.mdifferentiableAt_section_metricSpinorBundle_iff.1 hψ
  refine s.mdifferentiableAt_section_metricSpinorBundle_iff.2 ?_
  simp only [spinorComponents_metricCliffordMul]
  refine ⟨?_, ?_⟩
  · simpa only [cliffordMulL_apply_apply] using
      ((s.contMDiff_cliffordMulL (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) hs
        (neg_neg (1 : ℂ)).symm x).mdifferentiableAt (by simp)).clm_bundle_apply₂ hY hψ'.2
  · simpa only [cliffordMulL_apply_apply] using
      ((s.contMDiff_cliffordMulL (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (ε := 1) hs
        rfl x).mdifferentiableAt (by simp)).clm_bundle_apply₂ hY hψ'.1

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance finiteDimensional_metricSpinorModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The Clifford projection of the spinor bundle is idempotent where `Ω` is self-dual of norm
`√2`. -/
theorem spinorProjection_spinorProjection [∀ y, Fact (finrank ℝ (E y) = 4)]
    {Ω : Π x, ⋀[ℝ]^2 (E x)} {x : B} (hΩ : Ω x ∈ s.selfDualForms o b x) (hΩ₂ : ‖Ω x‖ ^ 2 = 2)
    (ψ : s.metricSpinorBundle o hQ b ρ hρ IB x) :
    s.spinorProjection o hQ b ρ hρ IB Ω x (s.spinorProjection o hQ b ρ hρ IB Ω x ψ) =
      s.spinorProjection o hQ b ρ hρ IB Ω x ψ := by
  apply metricSpinorBundle_ext <;>
    simp [s.cliffordProjection_cliffordProjection_apply hΩ hΩ₂]

end TauCeti.SpinCStructure
