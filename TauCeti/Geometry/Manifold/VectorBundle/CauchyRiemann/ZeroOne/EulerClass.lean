/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Basic
public import TauCeti.Geometry.Manifold.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Conjugate
import TauCeti.Topology.VectorBundle.Orientation.Complex.Conjugate
import TauCeti.Topology.VectorBundle.Orientation.Complex.DisjointZeros
import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The first Chern class of the bundle of `(0,1)`-forms on a Riemann surface

Let `M` be a Riemann surface and `L → M` a smooth complex line bundle. The `(0,1)`-forms with values
in `L`, the real linear maps `η : T_x M → L_x` with `η (i v) = -i η v`, form a smooth complex line
bundle `Λ^{0,1} ⊗ L` (`TauCeti.SmoothAlmostComplexStructure.zeroOneFormSubmodule`, with its bundle
structure `TauCeti.SmoothAlmostComplexStructure.zeroOneFiberBundle`). It is the target bundle of a
real Cauchy–Riemann operator on `L`. This file computes its first Chern class: for `M` compact,

`c₁(Λ^{0,1} ⊗ L) = c₁(L) + c₁(TM)`

(`TauCeti.complexEulerClass_zeroOneFormSubmodule`), where the first Chern class of a complex line
bundle is its Euler class `TauCeti.complexEulerClass` and `TM` is the holomorphic tangent bundle.
Evaluated on the fundamental class, `c₁(Λ^{0,1} ⊗ L)[M] = c₁(L)[M] + χ(M)`
(`TauCeti.evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule`), since
`c₁(TM)[M] = χ(M)`.

On a tangent plane `ℂ` a `(0,1)`-form is conjugate linear, `η v = conj v • η 1`
(`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_eq_conj_smul`), so a nonzero one
vanishes only at `0` (`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_ne_zero`). Hence
evaluation `(η, v) ↦ η v` is a complex bilinear pairing of `Λ^{0,1} ⊗ L` with the conjugate
`conj TM` of the tangent bundle (`TauCeti.ConjugateBundle`) into `L`, nondegenerate in each
variable. Choose a vector field `X` with finitely many zeros and a `(0,1)`-form `η₀` with finitely
many zeros, none of them a zero of `X`
(`TauCeti.exists_contMDiffSection_regular_finite_zero_forall_mem_ne_zero`).
Off the zeros of `X`, evaluation at `X` is an isomorphism `Λ^{0,1} ⊗ L ≃ L` carrying `η₀` to
`η₀ X`; off the zeros of `η₀`, the map `conj v ↦ η₀ v` is an isomorphism `conj TM ≃ L` carrying
`conj X` to `η₀ X`. Additivity of the Euler class for sections with disjoint zero sets
(`TauCeti.complexEulerClass_eq_add_of_disjoint`) gives `c₁(L) = c₁(Λ^{0,1} ⊗ L) + c₁(conj TM)`,
and `c₁(conj TM) = -c₁(TM)` (`TauCeti.complexEulerClass_conjugateBundle_eq_neg_of_finrank_eq_one`).

This is the Euler number used in the surjectivity half of the vanishing theorem for real
Cauchy–Riemann operators on line bundles (McDuff–Salamon, Theorem C.1.10 (iii)): the cokernel is
read through the kernel of the formal adjoint, whose elements are sections of `Λ^{0,1} ⊗ L`, and
it vanishes when `c₁(L)[M] + χ(M) > 0`.

## Main results

* `TauCeti.complexEulerClass_zeroOneFormSubmodule`: `c₁(Λ^{0,1} ⊗ L) = c₁(L) + c₁(TM)`.
* `TauCeti.evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule`:
  `c₁(Λ^{0,1} ⊗ L)[M] = c₁(L)[M] + χ(M)`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix C.1, Theorem C.1.10 and its proof (p. 603).
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §20 (the first Chern class of a tensor product of line bundles).
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]

local instance instVectorBundleRealZeroOneEulerClass : VectorBundle ℝ ℂ V :=
  VectorBundle.restrictScalars ℝ ℂ ℂ V

/-- The model fibre `Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ` of the bundle of `(0,1)`-forms with
values in a line bundle on a Riemann surface has complex dimension one. -/
theorem finrank_zeroOneFormModel :
    finrank ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) = 0 + 1 := by
  simp [Complex.finrank_real_complex]

omit [TopologicalSpace (TotalSpace ℂ V)] [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] in
/-- Evaluation of `(0,1)`-forms at a tangent vector `v`, a complex linear map
`(Λ^{0,1} ⊗ L)_b → L_b`. -/
private def evalCLM (b : M) (v : TangentSpace 𝓘(ℝ, ℂ) b) :
    (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) b →L[ℂ] V b where
  toFun η := (η : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_eval_const v).comp continuous_subtypeVal

omit [TopologicalSpace (TotalSpace ℂ V)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle ℂ V]
  [VectorBundle ℂ ℂ V] in
/-- A `(0,1)`-form `η` read on the conjugate of the holomorphic tangent plane, `conj v ↦ η v`,
which is complex linear because `η` is conjugate linear. -/
private def conjApplyCLM (b : M) {η : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b}
    (hη : (ofComplexManifold ℂ M).IsZeroOneForm η) :
    Conjugate (TangentSpace 𝓘(ℂ, ℂ) b) →L[ℂ] V b where
  toFun v := η (Conjugate.ofConj (V := TangentSpace 𝓘(ℂ, ℂ) b) v)
  map_add' v w := map_add _ _ _
  map_smul' c v := by
    let w : ℂ := Conjugate.ofConj (V := TangentSpace 𝓘(ℂ, ℂ) b) v
    have h := hη.apply_eq_conj_smul (starRingEnd ℂ c * w)
    rw [map_mul, Complex.conj_conj, mul_smul, ← hη.apply_eq_conj_smul w] at h
    -- `ofConj (c • v)` is `conj c * w` by the definition of the conjugate scalar action.
    exact h
  cont := η.continuous

variable [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)]

/-- Off the zeros of a continuous vector field `X`, evaluation at `X` is a continuous family of
isomorphisms `Λ^{0,1} ⊗ L ≃ L`. -/
private theorem exists_zeroOneForm_equiv_of_ne_zero
    {X : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x} (hX : Continuous fun x ↦ TotalSpace.mk' ℂ x (X x)) :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    letI := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
    ∀ {Z : Set M} (_ : ∀ x ∉ Z, X x ≠ 0),
      ∃ φ : ∀ b, (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) b ≃L[ℂ] V b,
        ContinuousOn (fun p : TotalSpace (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
          (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) ↦
            TotalSpace.mk' ℂ p.proj (φ p.proj p.snd)) (π _ _ ⁻¹' Zᶜ) ∧
        ∀ b ∉ Z, ∀ η, φ b η = (η : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b) (X b) := by
  classical
  let := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
  let := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
  let := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
  intro Z hX₀
  let := VectorBundle.isTopologicalAddGroup ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
  let := VectorBundle.continuousSMul ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
  let (b : M) : T2Space ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) b) :=
    (VectorBundle.continuousLinearEquivAt ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) b).symm.toHomeomorph.t2Space
  let (b : M) : T2Space (V b) :=
    (VectorBundle.continuousLinearEquivAt ℂ ℂ V b).symm.toHomeomorph.t2Space
  have hW (b : M) : finrank ℂ ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) b) = 1 :=
    (VectorBundle.finrank_eq ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) b).trans
        finrank_zeroOneFormModel
  have hV (b : M) : finrank ℂ (V b) = 1 := (VectorBundle.finrank_eq ℂ ℂ V b).trans (finrank_self ℂ)
  -- Evaluation at a nonzero vector is nonzero, since a nonzero `(0,1)`-form vanishes only at `0`.
  have hev (b : M) (hb : b ∉ Z) : evalCLM (V := V) b (X b) ≠ 0 := by
    have := Module.nontrivial_of_finrank_eq_succ (hW b)
    obtain ⟨η, hη⟩ := exists_ne (0 : (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) b)
    exact fun h ↦ (((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff b _).1
      η.property).apply_ne_zero (fun h' ↦ hη (Subtype.ext h')) (w := X b) (hX₀ b hb)
        (DFunLike.congr_fun h η)
  -- Where `X` vanishes, any isomorphism will do.
  let e : (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) ≃L[ℂ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_zeroOneFormModel.trans (finrank_self ℂ).symm)
  let φ (b : M) : (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) b ≃L[ℂ] V b :=
    if h : b ∉ Z then
      (evalCLM (V := V) b (X b)).continuousLinearEquivOfRankOne (hW b) (hV b) (hev b h)
    else ((VectorBundle.continuousLinearEquivAt ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) b).trans e).trans
        (VectorBundle.continuousLinearEquivAt ℂ ℂ V b).symm
  have hφ (b : M) (hb : b ∉ Z) (η) :
      φ b η = (η : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b) (X b) := by
    simp only [φ, hb, not_false_eq_true, ↓reduceDIte]
    exact (evalCLM b (X b)).continuousLinearEquivOfRankOne_apply _ _ _ η
  -- Continuity is that of evaluation in the real Hom bundle.
  have hincl : Continuous fun p : TotalSpace (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) ↦
      TotalSpace.mk' (ℂ →L[ℝ] ℂ) (E := fun x ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) p.proj
        (p.snd : TangentSpace 𝓘(ℝ, ℂ) p.proj →L[ℝ] V p.proj) :=
    (isEmbedding_totalSpace_subbundle (ℂ →L[ℝ] ℂ) _ _).continuous
  exact ⟨φ, (hincl.clm_bundle_apply (hX.comp (FiberBundle.continuous_proj _ _))).continuousOn.congr
    fun p hp ↦ congrArg (TotalSpace.mk' ℂ p.proj) (hφ p.proj hp p.snd), hφ⟩

/-- Off the zeros of a continuous `(0,1)`-form `η₀`, the maps `conj v ↦ η₀ v` are a continuous
family of isomorphisms `conj TM ≃ L`. -/
private theorem exists_conjugateBundle_equiv_of_ne_zero :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    ∀ {η₀ : ∀ x, (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x}
      (_ : Continuous fun x ↦
        TotalSpace.mk' (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) x (η₀ x))
      {Z : Set M} (_ : ∀ x ∉ Z, η₀ x ≠ 0),
      ∃ φ : ∀ b, Conjugate (TangentSpace 𝓘(ℂ, ℂ) b) ≃L[ℂ] V b,
        ContinuousOn (fun p : TotalSpace (Conjugate ℂ)
          (ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type)) ↦
            TotalSpace.mk' ℂ p.proj (φ p.proj p.snd)) (π _ _ ⁻¹' Zᶜ) ∧
        ∀ b ∉ Z, ∀ v, φ b v = (η₀ b : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b)
          (Conjugate.ofConj (V := TangentSpace 𝓘(ℂ, ℂ) b) v) := by
  classical
  let := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
  let := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
  intro η₀ hη Z hη₀
  let := VectorBundle.isTopologicalAddGroup ℂ (Conjugate ℂ)
    (ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type))
  let := VectorBundle.continuousSMul ℂ (Conjugate ℂ)
    (ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type))
  let (b : M) : T2Space (V b) :=
    (VectorBundle.continuousLinearEquivAt ℂ ℂ V b).symm.toHomeomorph.t2Space
  have hV (b : M) : finrank ℂ (V b) = 1 := (VectorBundle.finrank_eq ℂ ℂ V b).trans (finrank_self ℂ)
  have hT (b : M) : finrank ℂ (Conjugate (TangentSpace 𝓘(ℂ, ℂ) b)) = 1 :=
    Conjugate.finrank_complex.trans (finrank_self ℂ)
  have hη01 (x : M) := ((ofComplexManifold ℂ M).mem_zeroOneFormSubmodule_iff x _).1 (η₀ x).property
  -- A nonzero `(0,1)`-form does not vanish at `1`.
  have hmul (b : M) (hb : b ∉ Z) : conjApplyCLM b (hη01 b) ≠ 0 := fun h ↦
    (hη01 b).apply_ne_zero (fun h' ↦ hη₀ b hb (Subtype.ext h')) one_ne_zero
      (DFunLike.congr_fun h (Conjugate.toConj (1 : ℂ)))
  -- Where `η₀` vanishes, any isomorphism will do.
  let e : Conjugate ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.ofFinrankEq Conjugate.finrank_complex
  let φ (b : M) : Conjugate (TangentSpace 𝓘(ℂ, ℂ) b) ≃L[ℂ] V b :=
    if h : b ∉ Z then
      (conjApplyCLM b (hη01 b)).continuousLinearEquivOfRankOne (hT b) (hV b) (hmul b h)
    else ((VectorBundle.continuousLinearEquivAt ℂ (Conjugate ℂ)
      (ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type)) b).trans e).trans
        (VectorBundle.continuousLinearEquivAt ℂ ℂ V b).symm
  have hφ (b : M) (hb : b ∉ Z) (v) :
      φ b v = (η₀ b : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] V b)
        (Conjugate.ofConj (V := TangentSpace 𝓘(ℂ, ℂ) b) v) := by
    simp only [φ, hb, not_false_eq_true, ↓reduceDIte]
    exact (conjApplyCLM b (hη01 b)).continuousLinearEquivOfRankOne_apply _ _ _ v
  -- Continuity is that of evaluation in the real Hom bundle, along the identity of tangent
  -- spaces from the conjugate holomorphic tangent bundle to the real tangent bundle.
  have hconj : Continuous fun p : TotalSpace (Conjugate ℂ)
      (ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type)) ↦
        TotalSpace.mk' ℂ (E := (TangentSpace 𝓘(ℝ, ℂ) : M → Type)) p.proj
          (Conjugate.ofConj (V := TangentSpace 𝓘(ℂ, ℂ) p.proj) p.snd) :=
    ((TangentBundle.restrictScalarsHomeomorph ℝ M).continuous.comp
      (ConjugateBundle.toConjHomeomorph ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type)).symm.continuous).congr
        fun p ↦ by
          rw [Function.comp_apply, ConjugateBundle.toConjHomeomorph_symm_apply,
            TangentBundle.restrictScalarsHomeomorph_apply]
          -- `tangentSpaceCastModel` is the identity of `ℂ`.
          rfl
  have hηhom : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] ℂ)
      (E := fun x ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) x
        (η₀ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) :=
    (isEmbedding_totalSpace_subbundle (ℂ →L[ℝ] ℂ) _ _).continuous.comp hη
  exact ⟨φ, ((hηhom.comp (FiberBundle.continuous_proj _ _)).clm_bundle_apply
    hconj).continuousOn.congr fun p hp ↦ congrArg (TotalSpace.mk' ℂ p.proj) (hφ p.proj hp p.snd),
    hφ⟩

/-- **Euler classes from a vector field and a `(0,1)`-form with disjoint zeros.** If a continuous
vector field `X` and a continuous `(0,1)`-form `η₀` with values in `L` have their zeros in disjoint
closed sets, then `c₁(L) = c₁(Λ^{0,1} ⊗ L) + c₁(conj TM)`: evaluation at `X` identifies
`Λ^{0,1} ⊗ L` with `L` off the zeros of `X`, and `conj v ↦ η₀ v` identifies `conj TM` with `L` off
the zeros of `η₀`, both carrying their sections to `η₀ X`. -/
private theorem complexEulerClass_eq_add_conjugateBundle_of_disjoint
    {X : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x} (hX : Continuous fun x ↦ TotalSpace.mk' ℂ x (X x)) :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    letI := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
    ∀ {η₀ : ∀ x, (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x}
      (_ : Continuous fun x ↦
        TotalSpace.mk' (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) x (η₀ x))
      {Z₁ Z₂ : Set M} (_ : IsClosed Z₁) (_ : IsClosed Z₂) (_ : Disjoint Z₁ Z₂)
      (_ : ∀ x ∉ Z₁, η₀ x ≠ 0) (_ : ∀ x ∉ Z₂, X x ≠ 0),
      complexEulerClass ℂ V (finrank_self ℂ) =
        complexEulerClass (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
          (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
          finrank_zeroOneFormModel +
        complexEulerClass (Conjugate ℂ) (ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type))
          (Conjugate.finrank_complex.trans (finrank_self ℂ)) := by
  let := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
  let := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
  let := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
  intro η₀ hη Z₁ Z₂ hZ₁ hZ₂ hZ hη₀ hX₀
  obtain ⟨φ₁, hc₁, hφ₁⟩ := exists_zeroOneForm_equiv_of_ne_zero (V := V) hX hX₀
  obtain ⟨φ₂, hc₂, hφ₂⟩ := exists_conjugateBundle_equiv_of_ne_zero hη hη₀
  -- The section `conj X` of the conjugate holomorphic tangent bundle.
  have hs₂ : Continuous fun x ↦ TotalSpace.mk' (Conjugate ℂ)
      (E := ConjugateBundle (TangentSpace 𝓘(ℂ, ℂ) : M → Type)) x
        (Conjugate.toConj (V := TangentSpace 𝓘(ℂ, ℂ) x) (X x)) :=
    ((ConjugateBundle.toConjHomeomorph ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type)).continuous.comp
      ((TangentBundle.restrictScalarsHomeomorph ℝ M).symm.continuous.comp hX)).congr fun x ↦ by
        rw [Function.comp_apply, Function.comp_apply,
          TangentBundle.restrictScalarsHomeomorph_symm_apply,
          ConjugateBundle.toConjHomeomorph_apply]
        -- `tangentSpaceCastModel` is the identity of `ℂ`.
        rfl
  have hη₀X : Continuous fun x ↦
      TotalSpace.mk' ℂ x ((η₀ x : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) (X x)) :=
    ((isEmbedding_totalSpace_subbundle (ℂ →L[ℝ] ℂ) _ _).continuous.comp hη).clm_bundle_apply hX
  exact complexEulerClass_eq_add_of_disjoint (r := 0) finrank_zeroOneFormModel
    (Conjugate.finrank_complex.trans (finrank_self ℂ)) (finrank_self ℂ) hZ₁ hZ₂ hZ hη hη₀ hs₂
    (fun x hx h ↦ hX₀ x hx (Conjugate.toConj.injective h)) hη₀X hc₁
    (fun b hb ↦ hφ₁ b hb (η₀ b)) hc₂ (fun b hb ↦ hφ₂ b hb _)

variable [T2Space M] [CompactSpace M]

/-- **The first Chern class of the bundle of `(0,1)`-forms.** On a compact Riemann surface `M`, the
complex line bundle `Λ^{0,1} ⊗ L` of `(0,1)`-forms with values in a smooth complex line bundle `L`
has first Chern class `c₁(L) + c₁(TM)`, with `TM` the holomorphic tangent bundle. First Chern
classes are the Euler classes `TauCeti.complexEulerClass`. -/
theorem complexEulerClass_zeroOneFormSubmodule :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    letI := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
    complexEulerClass (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
        (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
        finrank_zeroOneFormModel =
      complexEulerClass ℂ V (finrank_self ℂ) +
        complexEulerClass ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) (finrank_self ℂ) := by
  let := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
  let := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
  let := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
  let := VectorBundle.restrictScalars ℝ ℂ (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
  let := (ofComplexManifold ℂ M).zeroOneContMDiffVectorBundle (F := ℂ) (V := V) ∞ le_rfl
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ (m := ∞) (by simp) ‹_›
  have : Nontrivial (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ) :=
    Module.nontrivial_of_finrank_eq_succ finrank_zeroOneFormModel
  -- A vector field `X` with finitely many zeros, and a `(0,1)`-form `η₀` with finitely many zeros,
  -- none of them a zero of `X`.
  obtain ⟨X, -, hXfin, -⟩ := exists_contMDiffSection_regular_finite_zero_forall_mem_ne_zero
    (n := 1) (X := ℂ) (F := ℂ) (V := (TangentSpace 𝓘(ℝ, ℂ) : M → Type)) rfl
    (Set.countable_empty (α := M))
  obtain ⟨η₀, -, hηfin, hηX⟩ := exists_contMDiffSection_regular_finite_zero_forall_mem_ne_zero
    (n := 1) (X := ℂ) (F := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
    (V := fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x)
    (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]) hXfin.countable
  have key := complexEulerClass_eq_add_conjugateBundle_of_disjoint X.contMDiff.continuous
    η₀.contMDiff.continuous hηfin.isClosed hXfin.isClosed
    (Set.disjoint_left.2 fun x hx hx' ↦ hηX x hx' hx) (fun _ hx ↦ hx) (fun _ hx ↦ hx)
  rw [complexEulerClass_conjugateBundle_eq_neg_of_finrank_eq_one] at key
  rw [key, neg_add_cancel_right]

/-- **The first Chern number of the bundle of `(0,1)`-forms.** On a compact Riemann surface `M`, the
complex line bundle `Λ^{0,1} ⊗ L` of `(0,1)`-forms with values in a smooth complex line bundle `L`
has first Chern number `c₁(L)[M] + χ(M)`. -/
theorem evalFundamentalClass_complexEulerClass_zeroOneFormSubmodule :
    letI := subbundleTopology (ℂ →L[ℝ] ℂ) (F' := Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
      ((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V))
    letI := (ofComplexManifold ℂ M).zeroOneFiberBundle (F := ℂ) (V := V) ∞ le_rfl
    letI := (ofComplexManifold ℂ M).zeroOneVectorBundle (F := ℂ) (V := V) ∞ le_rfl
    ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass (Fin (finrank ℝ ℂ / 2 * finrank ℂ ℂ) → ℂ)
          (fun x ↦ (ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) x) (r := 0)
          finrank_zeroOneFormModel)).down =
      ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (finrank_self ℂ))).down + eulerChar M := by
  rw [complexEulerClass_zeroOneFormSubmodule, map_add, ULift.add_down,
    evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar]

end TauCeti
