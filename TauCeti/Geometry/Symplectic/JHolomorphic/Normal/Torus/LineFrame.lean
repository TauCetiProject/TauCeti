/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.LineFrame
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Coefficient
import TauCeti.Geometry.Manifold.VectorBundle.Section.LineTrivialization

/-!
# Normal operators of tori in a frame of the normal line

Let `C = ℂ ⧸ Λ` be a torus and `D` a real Cauchy–Riemann operator on a complex line bundle `V` over
`C`, for instance the normal Cauchy–Riemann operator `D_N` of an embedded pseudoholomorphic torus
in an almost complex four-manifold (`TauCeti.SmoothEmbedding.normalCauchyRiemannOperator`), on its
complex normal line. A nowhere vanishing section `e` of `V` reads `D` as the operator
`D_e σ = e⁻¹ D (σ e)` on functions on `C` (`TauCeti.lineFrameOperator`), a real Cauchy–Riemann
operator on the trivial line. So `D_e = ∂bar + ν_e + μ_e conj` with the coefficients
`ν_e = torusLinearCoeff D_e` and `μ_e = torusConjCoeff D_e`
(`TauCeti.IsRealCauchyRiemannOperator.apply_eq_torusCauchyRiemannOperator`), and in the frame `e`

`D (σ e) = (∂bar σ + ν_e σ + μ_e conj σ) e`

(`TauCeti.IsRealCauchyRiemannOperator.apply_smul_eq_torusCauchyRiemannOperator_smul`).

**Change of frame.** If `e' = g e` for a nowhere vanishing function `g`, the coefficients in the
two frames are related by

`ν_(e') = ν_e + ∂bar g / g`,  `μ_(e') = μ_e conj g / g`

(`TauCeti.IsRealCauchyRiemannOperator.torusLinearCoeff_lineFrameOperator_of_eq_smul`,
`TauCeti.IsRealCauchyRiemannOperator.torusConjCoeff_lineFrameOperator_of_eq_smul`), and any two
smooth frames are related in this way
(`TauCeti.IsRealCauchyRiemannOperator.exists_torusCoeff_lineFrameOperator_eq`). This is the law
under which the twisted determinant signs of the model operator `∂bar + ν + μ conj` are invariant
(`TauCeti.torusTwistSign_eq_of_frame`). Hence for smooth `D` the twisted signs
`TauCeti.torusTwistSign` of `D_e`, the determinant signs of `D` twisted by the four real sign
lines of the torus, do not depend on the smooth frame `e`
(`TauCeti.IsRealCauchyRiemannOperator.torusTwistSign_lineFrameOperator_eq`).

**The normal operator of an embedded torus.** For a smooth pseudoholomorphic embedding of `C`
whose complex normal line has a smooth nowhere vanishing section `e`, the normal operator read in
`e` is a smooth real Cauchy–Riemann operator on the trivial line
(in the namespace `TauCeti.SmoothEmbedding`,
`isRealCauchyRiemannOperator_lineFrameOperator_normalCauchyRiemannOperator` and
`contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator`),
so its twisted signs are defined. In two smooth normal frames its coefficients are related as above
(`TauCeti.SmoothEmbedding.exists_torusCoeff_lineFrameOperator_normalCauchyRiemannOperator_eq`), and
its twisted signs are the same
(`TauCeti.SmoothEmbedding.torusTwistSign_lineFrameOperator_normalCauchyRiemannOperator_eq`). These
are the four twisted determinant signs that label the torus in Taubes's count of
pseudoholomorphic curves; the untwisted one is the sign of the canonical orientation of `D_e` as a
real Cauchy–Riemann operator on the trivial line (in the namespace
`TauCeti.IsRealCauchyRiemannOperator`,
`detLineSign_canonicalDetLineOrientation_eq_torusTwistSign_zero`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators in a trivialization).
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal

namespace TauCeti

open SmoothAlmostComplexStructure

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
  {V : ℂ ⧸ Λ → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle ℂ V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ ℂ V]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {D : (Π x, V x) → Π x : ℂ ⧸ Λ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {e : Π x, V x} {he : ∀ x, e x ≠ 0}

namespace IsRealCauchyRiemannOperator

section Coefficients

variable (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ)) D)
  (hes : MDifferentiable 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) fun y ↦ TotalSpace.mk' ℂ y (e y))

include hD hes

/-- **A real Cauchy–Riemann operator on a line bundle over a torus in a frame.** In a
differentiable frame `e`, `D (σ e) = (∂bar σ + ν σ + μ conj σ) e` at every point where `σ` is
differentiable, with the coefficients `ν` and `μ` of the operator `D_e` read in the frame. -/
theorem apply_smul_eq_torusCauchyRiemannOperator_smul {σ : ℂ ⧸ Λ → ℂ} {x : ℂ ⧸ Λ}
    (hσ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ x) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    D (fun y ↦ σ y • e y) x v =
      torusCauchyRiemannOperator Λ (torusLinearCoeff (TauCeti.lineFrameOperator e he D))
        (torusConjCoeff (TauCeti.lineFrameOperator e he D)) σ x v • e x := by
  rw [apply_smul_eq_lineFrameOperator_smul e he,
    (hD.lineFrameOperator he hes).apply_eq_torusCauchyRiemannOperator hσ]

/-- In the frame `g e`, the operator `D_(g e)` agrees on constants with the model operator whose
coefficients are those of `D_e` changed by `g`. -/
private theorem lineFrameOperator_const_of_eq_smul {e' : Π x, V x} {he' : ∀ x, e' x ≠ 0}
    {g : ℂ ⧸ Λ → ℂ} (hg : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g) (hg₀ : ∀ x, g x ≠ 0)
    (hge : ∀ x, e' x = g x • e x) (c : ℂ) (x : ℂ ⧸ Λ) :
    TauCeti.lineFrameOperator e' he' D (fun _ ↦ c) x =
      torusCauchyRiemannOperator Λ
        (fun y ↦ torusLinearCoeff (TauCeti.lineFrameOperator e he D) y +
          (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction g y (1 : ℂ) / g y)
        (fun y ↦ torusConjCoeff (TauCeti.lineFrameOperator e he D) y * conj (g y) / g y)
        (fun _ ↦ c) x := by
  obtain rfl : e' = fun y ↦ g y • e y := funext hge
  have hgc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y ↦ g y * c) x :=
    (hg x).mul mdifferentiableAt_const
  rw [lineFrameOperator_smul_frame (he := he) D hg₀,
    (hD.lineFrameOperator he hes).apply_eq_torusCauchyRiemannOperator hgc,
    torusCauchyRiemannOperator_mul hg hg₀ (fun _ ↦ rfl) (fun _ ↦ rfl)
      (w := fun _ ↦ c) mdifferentiable_const x,
    smul_smul, inv_mul_cancel₀ (hg₀ x), one_smul]

/-- **The linear coefficient under a change of frame.** If `e' = g e` for a differentiable nowhere
vanishing function `g`, the linear coefficients of `D` in the frames `e'` and `e` are related by
`ν_(e') = ν_e + ∂bar g / g`. -/
theorem torusLinearCoeff_lineFrameOperator_of_eq_smul {e' : Π x, V x} {he' : ∀ x, e' x ≠ 0}
    {g : ℂ ⧸ Λ → ℂ} (hg : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g) (hg₀ : ∀ x, g x ≠ 0)
    (hge : ∀ x, e' x = g x • e x) (x : ℂ ⧸ Λ) :
    torusLinearCoeff (TauCeti.lineFrameOperator e' he' D) x =
      torusLinearCoeff (TauCeti.lineFrameOperator e he D) x +
        (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction g x (1 : ℂ) / g x :=
  congrFun (torusLinearCoeff_eq_of_apply_const
    (lineFrameOperator_const_of_eq_smul hD hes hg hg₀ hge)) x

/-- **The antilinear coefficient under a change of frame.** If `e' = g e` for a differentiable
nowhere vanishing function `g`, the antilinear coefficients of `D` in the frames `e'` and `e` are
related by `μ_(e') = μ_e conj g / g`. -/
theorem torusConjCoeff_lineFrameOperator_of_eq_smul {e' : Π x, V x} {he' : ∀ x, e' x ≠ 0}
    {g : ℂ ⧸ Λ → ℂ} (hg : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g) (hg₀ : ∀ x, g x ≠ 0)
    (hge : ∀ x, e' x = g x • e x) (x : ℂ ⧸ Λ) :
    torusConjCoeff (TauCeti.lineFrameOperator e' he' D) x =
      torusConjCoeff (TauCeti.lineFrameOperator e he D) x * conj (g x) / g x :=
  congrFun (torusConjCoeff_eq_of_apply_const
    (lineFrameOperator_const_of_eq_smul hD hes hg hg₀ hge)) x

end Coefficients

section Sobolev

variable [IsZLattice ℝ Λ.toIntSubmodule] (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)]

omit [IsZLattice ℝ Λ.toIntSubmodule] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] in
/-- **The coefficients in two smooth frames.** For a real Cauchy–Riemann operator `D` on a complex
line bundle over a torus and two smooth nowhere vanishing sections `e` and `e'`, there is a smooth
nowhere vanishing function `g` with `e' = g e`, and the coefficients `ν` and `μ` of `D` read in the
frame `e` become `ν + ∂bar g / g` and `μ conj g / g` in the frame `e'`. -/
theorem exists_torusCoeff_lineFrameOperator_eq
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ)) D)
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y))
    {e' : Π x, V x} {he' : ∀ x, e' x ≠ 0}
    (he's : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e' y)) :
    ∃ g : ℂ ⧸ Λ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ x, g x ≠ 0) ∧ (∀ x, e' x = g x • e x) ∧
      (∀ x, torusLinearCoeff (TauCeti.lineFrameOperator e' he' D) x =
        torusLinearCoeff (TauCeti.lineFrameOperator e he D) x +
          (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction g x (1 : ℂ) / g x) ∧
      ∀ x, torusConjCoeff (TauCeti.lineFrameOperator e' he' D) x =
        torusConjCoeff (TauCeti.lineFrameOperator e he D) x * conj (g x) / g x := by
  -- The coordinate function `g` of `e'` in the frame `e`, with `e' = g e`.
  set g : ℂ ⧸ Λ → ℂ := fun y ↦ VectorBundle.lineCoord (Module.finrank_self ℂ) (he y) (e' y)
  have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g :=
    VectorBundle.contMDiff_lineCoord_apply (Module.finrank_self ℂ) hes he he's
  have hg₀ (x : ℂ ⧸ Λ) : g x ≠ 0 := by simpa [g] using he' x
  have hge (x : ℂ ⧸ Λ) : e' x = g x • e x := (VectorBundle.lineCoord_smul_self _ _ _).symm
  have hesd := hes.mdifferentiable (by simp)
  have hgd := hg.mdifferentiable (by simp)
  exact ⟨g, hg, hg₀, hge, hD.torusLinearCoeff_lineFrameOperator_of_eq_smul hesd hgd hg₀ hge,
    hD.torusConjCoeff_lineFrameOperator_of_eq_smul hesd hgd hg₀ hge⟩

/-- **The twisted signs do not depend on the frame.** For a smooth real Cauchy–Riemann operator
`D` on a complex line bundle over a torus and two smooth nowhere vanishing sections `e` and `e'`,
the operators `D_e` and `D_(e')` read in the two frames have the same twisted determinant signs
`TauCeti.torusTwistSign`. -/
theorem torusTwistSign_lineFrameOperator_eq
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ)) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y))
    {e' : Π x, V x} {he' : ∀ x, e' x ≠ 0}
    (he's : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e' y))
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A ((hDs.lineFrameOperator he' he's).contMDiff_torusLinearCoeff)
        ((hDs.lineFrameOperator he' he's).contMDiff_torusConjCoeff) hp hp_top =
      torusTwistSign A ((hDs.lineFrameOperator he hes).contMDiff_torusLinearCoeff)
        ((hDs.lineFrameOperator he hes).contMDiff_torusConjCoeff) hp hp_top := by
  obtain ⟨g, hg, hg₀, -, hν, hμ⟩ := hD.exists_torusCoeff_lineFrameOperator_eq hes he's
  exact torusTwistSign_eq_of_frame A _ _ _ _ hg hg₀ hν hμ hp hp_top

end Sobolev

end IsRealCauchyRiemannOperator

/-! ### The normal operator of an embedded torus -/

namespace SmoothEmbedding

variable {W P H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (ℂ ⧸ Λ) X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ W - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))
  [IsZLattice ℝ Λ.toIntSubmodule] (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

omit [IsZLattice ℝ Λ.toIntSubmodule] in
/-- **The coefficients of the normal operator of an embedded torus in two frames.** Let `f` be a
smooth pseudoholomorphic embedding of the torus `ℂ ⧸ Λ` whose complex normal line has smooth
nowhere vanishing sections `e` and `e'`. Then `e' = g e` for a smooth nowhere vanishing function
`g`, and the coefficients `ν` and `μ` of the normal operator read in the frame `e` are
`ν + ∂bar g / g` and `μ conj g / g` in the frame `e'`. -/
theorem exists_torusCoeff_lineFrameOperator_normalCauchyRiemannOperator_eq
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI D := f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ (ℂ ⧸ Λ)) J hdim hJ
    ∀ {e e' : Π x, (JN).Fiber x} (he : ∀ x, e x ≠ 0) (he' : ∀ x, e' x ≠ 0),
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e' y)) →
      ∃ g : ℂ ⧸ Λ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ x, g x ≠ 0) ∧ (∀ x, e' x = g x • e x) ∧
        (∀ x, torusLinearCoeff (lineFrameOperator e' he' D) x =
          torusLinearCoeff (lineFrameOperator e he D) x +
            (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction g x (1 : ℂ) / g x) ∧
        ∀ x, torusConjCoeff (lineFrameOperator e' he' D) x =
          torusConjCoeff (lineFrameOperator e he D) x * conj (g x) / g x := by
  intro e e' he he' hes he's
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
  have hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ (ℂ ⧸ Λ))
      (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ (ℂ ⧸ Λ)) J hdim hJ) :=
    isRealCauchyRiemannOperator_normalCauchyRiemannOperator P ℂ h2 hdim hf
  exact hD.exists_torusCoeff_lineFrameOperator_eq hes he's

/-- **The twisted signs of an embedded torus do not depend on the normal frame.** Let `f` be a
smooth pseudoholomorphic embedding of the torus `ℂ ⧸ Λ` whose complex normal line has smooth
nowhere vanishing sections `e` and `e'`. Then the normal Cauchy–Riemann operator of `f` read in the
frames `e` and `e'` has the same twisted determinant signs `TauCeti.torusTwistSign`. -/
theorem torusTwistSign_lineFrameOperator_normalCauchyRiemannOperator_eq
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e e' : Π x, (JN).Fiber x} (he : ∀ x, e x ≠ 0) (he' : ∀ x, e' x ≠ 0)
      (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e y))
      (he's : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e' y))
      (hp : 1 < p) (hp_top : p ≠ ⊤),
      torusTwistSign A
          (f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J hn hdim
            hJ hf he' he's).contMDiff_torusLinearCoeff
          (f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J hn hdim
            hJ hf he' he's).contMDiff_torusConjCoeff hp hp_top =
        torusTwistSign A
          (f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J hn hdim
            hJ hf he hes).contMDiff_torusLinearCoeff
          (f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J hn hdim
            hJ hf he hes).contMDiff_torusConjCoeff hp hp_top := by
  intro e e' he he' hes he's hp hp_top
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := f.contMDiffVectorBundle_normalComplexStructure hn J ℂ (m := ∞) (by simp) hdim hJ
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by simp
  exact IsRealCauchyRiemannOperator.torusTwistSign_lineFrameOperator_eq A
    (isRealCauchyRiemannOperator_normalCauchyRiemannOperator P ℂ h2 hdim hf)
    (contMDiffCovariantDerivativeOn_normalCauchyRiemannOperator f J hn hdim hJ hf) hes he's hp
    hp_top

end SmoothEmbedding

end TauCeti
