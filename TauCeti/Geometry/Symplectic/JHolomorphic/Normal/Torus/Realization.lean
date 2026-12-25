/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.LineFrame
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.Algebra.Quotient.Tangent
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.StructureChange
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Generic
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ZerothOrder
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Cutoff

/-!
# Realizing normal operators of an embedded torus by compatible almost complex structures

Let `C = ℂ ⧸ Λ` be a complex torus and `f : C → X` a pseudoholomorphic embedding for an almost
complex structure `J` compatible with a two-form `σ`, whose normal bundle is a complex line bundle
with a smooth nowhere vanishing section `e`. Read in the frame `e`, the normal Cauchy–Riemann
operator of `f` is `∂bar + ν + μ conj` with smooth functions `ν` and `μ` on `C`
(`TauCeti.torusLinearCoeff` and `TauCeti.torusConjCoeff` of `TauCeti.lineFrameOperator`). This file
shows that the coefficients can be moved arbitrarily by moving `J`.

* **Realization.** For all smooth `a` and `b` on `C` and every neighbourhood `U` of the torus, there
  is a structure `J'` compatible with `σ`, equal to `J` on the torus and outside `U`, for which the
  torus is still pseudoholomorphic and the normal operator in the frame `e` is
  `∂bar + (ν + a) + (μ + b) conj`
  (`TauCeti.SmoothEmbedding.exists_compatible_torusCoeff_eq_add`).
* **Nondegeneracy.** In particular there is such a `J'` for which the normal operator, twisted by
  any of the four real sign lines of the torus, is nondegenerate: all twisted signs
  `TauCeti.torusTwistSign`, which are zero exactly for degenerate operators, are nonzero, in every
  smooth normal frame
  (`TauCeti.SmoothEmbedding.exists_compatible_forall_torusTwistSign_ne_zero`).

**Proof.** Take a compatible variation `η` of `J` that vanishes along the torus and whose normal
derivative on `∂f` is `c e ↦ (a c + b conj c) e`, and let `J' = (1 + η)⁻¹ J (1 + η)` near the torus.
The normal operator changes by exactly the normal derivative of `η` on `∂f`. For the second
statement, twisted operators become nondegenerate after changing `ν` by a suitable smooth function
(`TauCeti.exists_contMDiff_forall_norm_lt_forall_torusTwistSign_ne_zero`), and the first statement
realizes the change.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (the nondegeneracy conditions on the tori of square zero).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.2 (transversality by variation of the almost complex structure).
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal Topology

namespace TauCeti

open SmoothAlmostComplexStructure

namespace SmoothEmbedding

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ] [IsZLattice ℝ Λ.toIntSubmodule]
  {W P H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [T2Space X] [SigmaCompactSpace X]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  {σ : SmoothTwoForm I' X}
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (ℂ ⧸ Λ) X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ W - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The standard complex structure of the torus. -/
local notation "jΛ" => (ofComplexManifold ℂ (ℂ ⧸ Λ))

omit [IsZLattice ℝ Λ.toIntSubmodule] [FiniteDimensional ℝ W] [I'.Boundaryless] [T2Space X]
  [SigmaCompactSpace X] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- The derivative of `f` on the constant vector field `1` of the torus is a smooth field along
`f`. -/
private theorem contMDiff_mfderiv_apply_one :
    ContMDiff 𝓘(ℝ, ℂ) I'.tangent ∞ fun x : ℂ ⧸ Λ ↦
      TotalSpace.mk' W (f x) (mfderiv 𝓘(ℝ, ℂ) I' f x (1 : ℂ)) := by
  have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      fun x : ℂ ⧸ Λ ↦ (⟨x, (1 : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) (ℂ ⧸ Λ)) :=
    fun x ↦ AddSubgroup.contMDiffAt_vectorField_quotient_iff.2 contMDiffAt_const
  exact (f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp h

omit [IsZLattice ℝ Λ.toIntSubmodule] [T2Space X] [SigmaCompactSpace X]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- **The normal operator on constant multiples of a frame, after a Cayley change of `J`.** Let `J'`
be the structure with Cayley coordinate `η` near `f x`, where `η` vanishes at `f x`, and let the
frames `e` for `J` and `e'` for `J'` have the same underlying normal vectors. If the derivative of
`η` in the direction `c e x` sends `∂f` to a vector with normal class `z e x`, then the normal
operators read in the frames differ by `z` on the constant `c`. -/
private theorem lineFrameOperator_const_apply_one_eq_add
    {J' : SmoothAlmostComplexStructure I' X}
    (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    {η : Cₛ^∞⟮I'; W →L[ℝ] W, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x} (he : ∀ x, e x ≠ 0)
      {e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x} (he' : ∀ x, e' x ≠ 0),
      (∀ x, (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x (e' x) =
        (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x)) →
      (∀ x, J'.toEndomorphism (f x) = J.toEndomorphism (f x)) →
      ∀ {x : ℂ ⧸ Λ} {c z : ℂ}, η (f x) = 0 →
      (∀ y, η y * J.toEndomorphism y = -(J.toEndomorphism y * η y)) →
      (∀ᶠ y in 𝓝 (f x), (1 + η y) * J'.toEndomorphism y = J.toEndomorphism y * (1 + η y)) →
      f.isImmersion.normalClass x hn (sectionLinearization (F := W →L[ℝ] W)
          (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id η (f x)
          (f.normalRepresentative x hn
            ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x (c • e x)))
          (mfderiv 𝓘(ℝ, ℂ) I' f x (1 : ℂ))) =
        (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (z • e x) →
      lineFrameOperator e' he' (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ') (fun _ ↦ c) x
          (1 : ℂ) =
        lineFrameOperator e he (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ) (fun _ ↦ c) x
          (1 : ℂ) + z := by
  intro e he e' he' hee hval x c z h0 hanti hJη hz
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  -- The complex structures of the two normal lines agree, so the frames have the same multiples.
  have hsmul (z : ℂ) (x : ℂ ⧸ Λ) :
      (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x (z • e' x) =
        (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (z • e x) := by
    rw [Bundle.ContinuousComplexStructure.fiberEquiv_smul,
      Bundle.ContinuousComplexStructure.fiberEquiv_smul, hee, normalComplexStructure_apply,
      normalComplexStructure_apply, normalComplexStructureAt_congr (hval x) (hJ' x) (hJ x)]
  have h := fiberEquiv_normalCauchyRiemannOperator_eq_add_of_one_add_mul_eq (P := P)
    (j := jΛ) hdim hJ hJ' (fun y ↦ (f.normalComplexStructure hn J hdim hJ).fiberEquiv y (c • e y))
    h0 (.of_forall hanti) hJη (1 : ℂ)
  have h₁ : (fun y ↦ ((f.normalComplexStructure hn J' hdim hJ').fiberEquiv y).symm
      ((f.normalComplexStructure hn J hdim hJ).fiberEquiv y (c • e y))) = fun y ↦ c • e' y :=
    funext fun y ↦ by rw [← hsmul, ContinuousLinearEquiv.symm_apply_apply]
  have h₂ : (fun y ↦ ((f.normalComplexStructure hn J hdim hJ).fiberEquiv y).symm
      ((f.normalComplexStructure hn J hdim hJ).fiberEquiv y (c • e y))) = fun y ↦ c • e y :=
    funext fun y ↦ ContinuousLinearEquiv.symm_apply_apply _ _
  rw [hz, h₁, h₂] at h
  have k' := apply_smul_eq_lineFrameOperator_smul e' he'
    (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ') (fun _ ↦ c) x (1 : ℂ)
  have k := apply_smul_eq_lineFrameOperator_smul e he
    (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ) (fun _ ↦ c) x (1 : ℂ)
  refine smul_left_injective ℂ (he x)
    (((f.normalComplexStructure hn J hdim hJ).fiberEquiv x).injective ?_)
  refine (hsmul _ x).symm.trans ((congrArg _ k'.symm).trans (h.trans ?_))
  refine (congrArg (· + _) (congrArg _ k)).trans ?_
  rw [← map_add, ← add_smul]

/-- **Realization of zeroth-order changes of the normal operator.** Let `f` be a pseudoholomorphic
embedding of the torus for a structure `J` compatible with `σ`, with a smooth normal frame `e`. For
smooth functions `a` and `b` on the torus and an open set `U` containing its image, there is a
structure `J'` compatible with `σ`, equal to `J` on the torus and outside `U`, for which `f` is
pseudoholomorphic and whose normal operator has the coefficients `ν + a` and `μ + b`, where `ν` and
`μ` are those of `J`. Here the frame `e'` for `J'` consists of the same normal vectors as `e`. -/
theorem exists_compatible_torusCoeff_eq_add (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic jΛ J f)
    {U : Set X} (hU : IsOpen U) (hfU : range f ⊆ U) {a b : ℂ ⧸ Λ → ℂ}
    (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x} (he : ∀ x, e x ≠ 0),
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      ∃ (J' : SmoothAlmostComplexStructure I' X)
        (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
          (f.isImmersion.tangentRange x hn))
        (e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x) (he' : ∀ x, e' x ≠ 0),
        σ.Compatible J' ∧ IsPseudoholomorphic jΛ J' f ∧
        (∀ y ∉ U, J'.toEndomorphism y = J.toEndomorphism y) ∧
        (∀ x, J'.toEndomorphism (f x) = J.toEndomorphism (f x)) ∧
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e' y)) ∧
        (∀ x, (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x (e' x) =
          (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x)) ∧
        torusLinearCoeff (lineFrameOperator e' he'
            (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ')) =
          torusLinearCoeff (lineFrameOperator e he
            (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + a ∧
        torusConjCoeff (lineFrameOperator e' he'
            (f.normalCauchyRiemannOperator P hn jΛ J' hdim hJ')) =
          torusConjCoeff (lineFrameOperator e he
            (f.normalCauchyRiemannOperator P hn jΛ J hdim hJ)) + b := by
  intro e he hes
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hcl : IsClosed (range f) := (isCompact_range f.contMDiff.continuous).isClosed
  have hm : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by simp
  obtain ⟨η, hη, hη0, hηe⟩ :=
    f.exists_contMDiffSection_compatibleTangentSpace_normalClass_eq J hn hdim hJ h₀ hcl
      f.contMDiff_mfderiv_apply_one (fun x h ↦ one_ne_zero (α := ℂ)
        (f.isImmersion.mfderiv_injective hn x (h.trans (map_zero _).symm))) ha hb he hes
  obtain ⟨J', hJ'σ, hJ'U, hJ'f, hJη⟩ := h₀.exists_compatible_one_add_mul_eq hη hcl hU hfU
    (by rintro _ ⟨x, rfl⟩; exact hη0 x)
  have hval (x : ℂ ⧸ Λ) : J'.toEndomorphism (f x) = J.toEndomorphism (f x) :=
    hJ'f _ (mem_range_self x)
  have hf' : IsPseudoholomorphic jΛ J' f :=
    isPseudoholomorphic_iff.2 fun x ↦ (hf.isPseudoholomorphicAt x).congr_target (hval x).symm
  have hJ' (x : ℂ ⧸ Λ) :=
    mapsTo_tangentRange_of_isPseudoholomorphicAt hn (hf'.isPseudoholomorphicAt x)
  let e' (x : ℂ ⧸ Λ) : (f.normalComplexStructure hn J' hdim hJ').Fiber x :=
    ((f.normalComplexStructure hn J' hdim hJ').fiberEquiv x).symm
      ((f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x))
  have hee (x : ℂ ⧸ Λ) : (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x (e' x) =
      (f.normalComplexStructure hn J hdim hJ).fiberEquiv x (e x) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have he' (x : ℂ ⧸ Λ) : e' x ≠ 0 := by simpa [e'] using he x
  have hanti (y : X) : η y * J.toEndomorphism y = -(J.toEndomorphism y * η y) := by
    ext v
    simpa using (SymplecticForm.mem_compatibleTangentSpace.1 (hη y)).1 v
  have key (c : ℂ) (x : ℂ ⧸ Λ) := f.lineFrameOperator_const_apply_one_eq_add J hn hdim hJ hJ' he he'
    hee hval (hη0 x) hanti (nhds_le_nhdsSet (mem_range_self x) hJη) (hηe x c)
  refine ⟨J', hJ', e', he', hJ'σ, hf', hJ'U, hval, ?_, hee, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · exact (f.normalComplexStructure hn J' hdim hJ').contMDiff_section_fiberEquiv_symm ℂ
      (f.contMDiff_normalComplexStructure hn J' hm hdim hJ')
      ((f.normalComplexStructure hn J hdim hJ).contMDiff_section_fiberEquiv ℂ
        (f.contMDiff_normalComplexStructure hn J hm hdim hJ) hes)
  · rw [Pi.add_apply, torusLinearCoeff_apply, torusLinearCoeff_apply, key, key, map_one, conj_I]
    linear_combination (b x - a x) / 2 * I_mul_I
  · rw [Pi.add_apply, torusConjCoeff_apply, torusConjCoeff_apply, key, key, map_one, conj_I]
    linear_combination (a x - b x) / 2 * I_mul_I

/-- **Compatible structures with nondegenerate twisted normal operators.** Let `f` be a
pseudoholomorphic embedding of the torus for a structure `J` compatible with `σ`, whose complex
normal line bundle has a smooth nowhere vanishing section. In every neighbourhood `U` of the torus,
`J` can be changed to a structure `J'` compatible with `σ` and equal to `J` on the torus, for which
the normal line bundle still has such a section, and the twisted determinant signs of the normal
operator are nonzero for all sign characters `χ`, in every smooth normal frame. -/
theorem exists_compatible_forall_torusTwistSign_ne_zero [Finite (Λ →+ ZMod 2)]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic jΛ J f)
    {U : Set X} (hU : IsOpen U) (hfU : range f ⊆ U)
    (hframe : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∃ e : Π x, (f.normalComplexStructure hn J hdim hJ).Fiber x, (∀ x, e x ≠ 0) ∧
        ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y))) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ (J' : SmoothAlmostComplexStructure I' X)
      (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
        (f.isImmersion.tangentRange x hn))
      (hf' : IsPseudoholomorphic jΛ J' f), σ.Compatible J' ∧
        (∀ y ∉ U, J'.toEndomorphism y = J.toEndomorphism y) ∧
        (∀ x, J'.toEndomorphism (f x) = J.toEndomorphism (f x)) ∧
        (∃ e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x, (∀ x, e' x ≠ 0) ∧
          ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e' y))) ∧
        ∀ {e' : Π x, (f.normalComplexStructure hn J' hdim hJ').Fiber x} (he' : ∀ x, e' x ≠ 0)
          (hes' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (e' y))
          (χ : Λ →+ ZMod 2),
          torusTwistSign A
            (f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J' hn
              hdim hJ' hf' he' hes').contMDiff_torusLinearCoeff
            (f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J' hn
              hdim hJ' hf' he' hes').contMDiff_torusConjCoeff hp hp_top χ ≠ 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  obtain ⟨e, he, hes⟩ := hframe
  have hD := f.contMDiffCovariantDerivativeOn_lineFrameOperator_normalCauchyRiemannOperator J hn
    hdim hJ hf he hes
  obtain ⟨a, ha, -, hne⟩ := exists_contMDiff_forall_norm_lt_forall_torusTwistSign_ne_zero A
    hD.contMDiff_torusLinearCoeff hD.contMDiff_torusConjCoeff hp hp_top one_pos
  obtain ⟨J', hJ', e₁, he₁, hJ'σ, hf', hJ'U, hval, hes₁, -, hν, hμ⟩ :=
    f.exists_compatible_torusCoeff_eq_add J hn hdim hJ h₀ hf hU hfU ha
      (contMDiff_const (c := (0 : ℂ))) he hes
  refine ⟨J', hJ', hf', hJ'σ, hJ'U, hval, ⟨e₁, he₁, hes₁⟩, fun {e'} he' hes' χ ↦ ?_⟩
  rw [f.torusTwistSign_lineFrameOperator_normalCauchyRiemannOperator_eq J' hn hdim hJ' A hf' he₁ he'
    hes₁ hes' hp hp_top]
  -- The twisted signs depend only on the coefficients, which are `ν + a` and `μ`.
  have hcongr {ν₁ μ₁ ν₂ μ₂ : ℂ ⧸ Λ → ℂ} (hν₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₁)
      (hμ₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₁) (hν₂ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν₂)
      (hμ₂ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ₂) (h₁ : ν₁ = ν₂) (h₂ : μ₁ = μ₂) :
      torusTwistSign A hν₁ hμ₁ hp hp_top χ = torusTwistSign A hν₂ hμ₂ hp hp_top χ := by
    subst h₁ h₂; rfl
  rw [hcongr _ _ (hD.contMDiff_torusLinearCoeff.add ha) hD.contMDiff_torusConjCoeff hν
    (hμ.trans (add_zero _))]
  exact hne χ

end SmoothEmbedding

end TauCeti
