/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Sections
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.CompatiblePart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Topology
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.NormalGradient
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Lift
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteSpan
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Smul
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.StructureChange
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Cutoff
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Interpolation

/-!
# Zeroth-order changes of the normal operator given by a `(0,1)`-form and a normal section

Let `f : S → X` be a pseudoholomorphic embedding of a closed Riemann surface for an almost complex
structure `J` compatible with a two-form `σ`, and let `N` be its complex normal bundle, of any rank.
Moving `J` among compatible structures that agree with `J` along `f` changes the normal
Cauchy–Riemann operator `D_N` by a zeroth-order term. For a smooth `(0,1)`-form `α` with values in
`N` and a smooth section `ν` of `N`, this file realizes the terms `t ⟪ν, ·⟫ α`: there is a family
`J' t` of compatible structures, `-1 ≤ t ≤ 1`, continuous for the `C^∞` topology, with `J' 0 = J`
and normal operators

`D_N μ + t ⟪ν, μ⟫ α`

(`TauCeti.SmoothEmbedding.exists_continuousOn_compatible_normalCauchyRiemannOperator_eq_add`). Here
`⟪ν, μ⟫` is the inner product of the representatives of `ν` and `μ` orthogonal to `f`. Unlike
`TauCeti.SmoothEmbedding.exists_contMDiffSection_compatibleTangentSpace_normalClass_eq`, this needs
no nowhere vanishing vector field on `S` and no trivialization of `N`.

**Construction.**

* There is a compatible variation `T` of `J` with `[T (df v)] = α v` in `N`. Take vector fields
  `t i` on `S` spanning every tangent space. For `c i = σ(J df(t i), df(t i))`, some compatible
  variation `T i` sends `df(t i)` to `c i ²` times a representative of `ρ⁻¹ α (t i)`, where
  `ρ = ∑ i, c i ²`. Both `[T i ∘ df]` and `α` are complex antilinear on the complex line `T_x S`, so
  `[T i (df v)] = c i ² ρ⁻¹ α v` for all `v`, and `T = ∑ i, T i` works.
* There is a function `ψ` on `X` that vanishes along `f` and whose differential there is `⟪ν, ·⟫`
  (`TauCeti.SmoothEmbedding.exists_contMDiffMap_mvfderiv_eq_inner_normalRepresentative`).
* The variation `η = ψ T` vanishes along `f`, and its derivative in the direction `μ` is
  `⟪ν, μ⟫ T`. For any compatible variation `η` vanishing along an embedding with closed image, the
  Cayley parametrizations `(1 + t η)⁻¹ J (1 + t η)` near `f` form a family `J' t` with normal
  operators `D_N μ + t [(∂_μ η) (df v)]` (`TauCeti.SmoothEmbedding.`
  `exists_continuousOn_compatible_normalCauchyRiemannOperator_eq_add_normalClass`).
  This step is adapted from the construction for embedded tori,
  `TauCeti.SmoothEmbedding.exists_continuousOn_compatible_torusCoeff_eq_add`.

## Main results

* `TauCeti.SmoothEmbedding.`
  `exists_contMDiffSection_compatibleTangentSpace_normalClass_mfderiv_eq`: every `N`-valued
  `(0,1)`-form is the normal part of a compatible variation along `f`.
* `TauCeti.SmoothEmbedding.`
  `exists_continuousOn_compatible_normalCauchyRiemannOperator_eq_add_normalClass`: the zeroth-order
  term `t [(∂_μ η) (df v)]` of a compatible variation `η` vanishing along `f` is realized by a
  continuous family of compatible structures.
* `TauCeti.SmoothEmbedding.exists_continuousOn_compatible_normalCauchyRiemannOperator_eq_add`: the
  terms `t ⟪ν, ·⟫ α` are realized by a continuous family of compatible structures.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.2 (the variations of the almost complex structure in the transversality argument).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module TopologicalSpace TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.SmoothEmbedding

variable {V P H' S X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ V H'}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S] [T2Space S] [CompactSpace S]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [T2Space X] [SigmaCompactSpace X]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ P = 2 * finrank ℂ G)]
  (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ S X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ ℂ)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

variable {σ : SmoothTwoForm I' X}

omit [T2Space S] [CompactSpace S] [T2Space X] [SigmaCompactSpace X] in
/-- **Compatible variations are determined on a complex line.** Let `A` be a compatible variation at
`f x` and `α` a `(0,1)`-form at `x` with values in the normal bundle. If `[A (df t)] = c α t` for
one `t ≠ 0`, then `[A (df v)] = c α v` for all `v`. -/
private theorem normalClass_apply_mfderiv_eq (h₀ : σ.Compatible J)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) {x : S} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {A : TangentSpace I' (f x) →L[ℝ] TangentSpace I' (f x)}
      (_ : A.toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt (f x)).compatibleTangentSpace
        (J.almostComplexStructureAt (f x)))
      {α : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (JN).Fiber x} (_ : (ofComplexManifold ℂ S).IsZeroOneForm α)
      {t : TangentSpace 𝓘(ℝ, ℂ) x} (_ : t ≠ 0) {c : ℝ}
      (_ : f.isImmersion.normalClass x hn (A (mfderiv 𝓘(ℝ, ℂ) I' f x t)) =
        c • (JN).fiberEquiv x (α t)) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      f.isImmersion.normalClass x hn (A (mfderiv 𝓘(ℝ, ℂ) I' f x v)) =
        c • (JN).fiberEquiv x (α v) := by
  intro A hA α hα t ht c h v
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have hAJ := (SymplecticForm.mem_compatibleTangentSpace.1 hA).1
  simp only [ContinuousLinearMap.coe_coe, almostComplexStructureAt_apply] at hAJ
  -- The normal projection of `A ∘ df`, as a form with values in the complex normal bundle.
  let β : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] (JN).Fiber x :=
    ((JN).fiberEquiv x).symm.toContinuousLinearMap.comp
      ((f.isImmersion.normalClassL x hn).comp (A.comp (mfderiv 𝓘(ℝ, ℂ) I' f x)))
  have hβ (w : TangentSpace 𝓘(ℝ, ℂ) x) : (JN).fiberEquiv x (β w) =
      f.isImmersion.normalClass x hn (A (mfderiv 𝓘(ℝ, ℂ) I' f x w)) := by
    simp [β]
  have hβ₀₁ : (ofComplexManifold ℂ S).IsZeroOneForm β := isZeroOneForm_iff.2 fun w ↦ by
    apply ((JN).fiberEquiv x).injective
    rw [map_neg, Bundle.ContinuousComplexStructure.fiberEquiv_I_smul, hβ, hβ,
      normalComplexStructure_apply, normalComplexStructureAt_normalClass,
      (hf.isPseudoholomorphicAt x).mfderiv_apply_commute, hAJ, map_neg]
  -- The `(0,1)`-form `β - c α` vanishes at `t ≠ 0`, so it is zero.
  have hδ : (ofComplexManifold ℂ S).IsZeroOneForm (β - c • α) := isZeroOneForm_iff.2 fun w ↦ by
    simp only [sub_apply, smul_apply, isZeroOneForm_iff.1 hβ₀₁, isZeroOneForm_iff.1 hα, smul_sub,
      smul_neg, smul_comm c Complex.I]
    abel
  have h0 : β - c • α = 0 := by
    by_contra hne
    exact hδ.apply_ne_zero hne ht (((JN).fiberEquiv x).injective (by simp [hβ, h]))
  rw [← hβ, sub_eq_zero.1 h0]
  simp

omit [FiniteDimensional ℝ V] [T2Space X] [SigmaCompactSpace X] in
/-- There are finitely many smooth vector fields `t i` on the closed surface `S` for which the
function `∑ i, σ(J df(t i), df(t i))²` has no zeros. -/
private theorem exists_fin_vectorFields_sum_sq_ne_zero (h₀ : σ.Compatible J) :
    ∃ (m : ℕ) (t : Fin m → Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℝ, ℂ) : S → Type _)⟯), ∀ x,
      ∑ i, σ.flat (f x) (J.toEndomorphism (f x) (mfderiv 𝓘(ℝ, ℂ) I' f x (t i x)))
        (mfderiv 𝓘(ℝ, ℂ) I' f x (t i x)) ^ 2 ≠ 0 := by
  obtain ⟨m, t, ht⟩ := exists_fin_spanning_contMDiffSection (I := 𝓘(ℝ, ℂ)) (M := S) (n := ∞)
    (F := ℂ) (V := TangentSpace 𝓘(ℝ, ℂ))
  refine ⟨m, t, fun x h ↦ ?_⟩
  -- Since `σ` tames `J`, all the `t i` vanish at a zero.
  have hz (i : Fin m) : t i x = 0 := by
    by_contra hne
    have hui : mfderiv 𝓘(ℝ, ℂ) I' f x (t i x) ≠ 0 := fun h ↦
      hne (f.isImmersion.mfderiv_injective (by simp) x (h.trans (map_zero _).symm))
    exact (h₀.tames.flat_toEndomorphism_apply_neg hui).ne
      ((Finset.sum_sq_eq_zero_iff _ _).1 h i (Finset.mem_univ i))
  have hspan := ht x
  simp only [hz] at hspan
  have : Nontrivial (TangentSpace 𝓘(ℝ, ℂ) x) := inferInstanceAs (Nontrivial ℂ)
  refine bot_ne_top (α := Submodule ℝ (TangentSpace 𝓘(ℝ, ℂ) x)) ?_
  rw [← hspan, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨i, rfl⟩
  rfl

/-- **Normal `(0,1)`-forms are compatible variations.** Let `f` be a pseudoholomorphic embedding of
a closed Riemann surface for a structure `J` compatible with `σ`. For every smooth `(0,1)`-form `α`
with values in the normal bundle there is a smooth section `T` of the endomorphisms of `TX`,
anticommuting with `J` and skew-adjoint for `σ`, with `[T (df v)] = α v` in the normal bundle. -/
theorem exists_contMDiffSection_compatibleTangentSpace_normalClass_mfderiv_eq
    (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ∀ α : smoothZeroOneSections G (JN).Fiber,
      ∃ T : Cₛ^∞⟮I'; V →L[ℝ] V, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯,
        (∀ y, (T y).toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt y).compatibleTangentSpace
          (J.almostComplexStructureAt y)) ∧
        ∀ x v, f.isImmersion.normalClass x hn (T (f x) (mfderiv 𝓘(ℝ, ℂ) I' f x v)) =
          (JN).fiberEquiv x (α.val x v) := by
  intro α
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have hcl : IsClosed (range f) := (isCompact_range f.contMDiff.continuous).isClosed
  -- The vector fields `t i`, their images `u i`, and the function `ρ = ∑ i, c i ^ 2`.
  obtain ⟨m, t, hρ0⟩ := f.exists_fin_vectorFields_sum_sq_ne_zero J h₀
  let u (i : Fin m) (x : S) : TangentSpace I' (f x) := mfderiv 𝓘(ℝ, ℂ) I' f x (t i x)
  have hu (i : Fin m) : ContMDiff 𝓘(ℝ, ℂ) I'.tangent ∞ fun x ↦ TotalSpace.mk' V (f x) (u i x) :=
    (f.contMDiff.contMDiff_tangentMap hm).comp (t i).contMDiff
  let c (i : Fin m) (x : S) : ℝ := σ.flat (f x) (J.toEndomorphism (f x) (u i x)) (u i x)
  have hc (i : Fin m) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (c i) := by
    simpa only [c, SmoothTwoForm.flat_apply] using σ.contMDiff_apply (fun x ↦
      ((J.toEndomorphism.contMDiff.comp f.contMDiff) x).clm_bundle_apply (hu i x)) (hu i)
  let ρ (x : S) : ℝ := ∑ i, c i x ^ 2
  have hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ ρ := contMDiff_finsetSum fun i _ ↦ (hc i).pow 2
  -- Compatible variations with `T i (u i) = c i ^ 2 • w i`, for smooth fields `w i` along `f`
  -- representing `ρ⁻¹ α (t i)`.
  choose w hw hwα using fun i : Fin m ↦
    f.exists_contMDiff_normalClass_eq (m := ⊤) hn hm hdim ((JN).contMDiff_section_fiberEquiv G
      (f.contMDiff_normalComplexStructure hn J hm hdim hJ)
        (ContMDiff.smul_totalSpace (fun x ↦ (hρ x).inv₀ (hρ0 x)) fun x ↦
          (α.val.contMDiff x).clm_bundle_apply ((t i).contMDiff x)))
  choose T hT hTu hT0 using fun i ↦
    h₀.exists_contMDiffSection_compatibleTangentSpace_apply_eq_sq_smul f.isEmbedding
      f.isImmersion.isImmersionAt hcl (hu i) (hw i)
  refine ⟨∑ i, T i, fun y ↦ ?_, fun x v ↦ ?_⟩
  · rw [show ((∑ i, T i : Cₛ^∞⟮I'; V →L[ℝ] V,
        fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯) y).toLinearMap =
        ∑ i, (T i y).toLinearMap by ext v; simp]
    exact Submodule.sum_mem _ fun i _ ↦ hT i y
  · have hi (i : Fin m) : f.isImmersion.normalClass x hn
        (T i (f x) (mfderiv 𝓘(ℝ, ℂ) I' f x v)) =
          (c i x ^ 2 * (ρ x)⁻¹) • (JN).fiberEquiv x (α.val x v) := by
      by_cases hz : t i x = 0
      · have huz : u i x = 0 := by simp [u, hz]
        have hcz : c i x = 0 := by simp only [c, huz, map_zero]
        simp [hT0 i x huz, hcz]
      · refine f.normalClass_apply_mfderiv_eq J hn hdim hJ h₀ hf (hT i (f x))
          (mem_smoothZeroOneSections_iff.1 α.property x) hz ?_ v
        rw [show mfderiv 𝓘(ℝ, ℂ) I' f x (t i x) = u i x from rfl, hTu, map_smul, hwα, map_smul,
          smul_smul]
    rw [ContMDiffSection.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
    simp only [hi]
    rw [← Finset.sum_smul, ← Finset.sum_mul, mul_inv_cancel₀ (hρ0 x), one_smul]

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]

/-- **Compatible variations with normal derivative `⟪ν, ·⟫ α`.** For a smooth `(0,1)`-form `α` with
values in the normal bundle and a smooth normal section `ν` there is a compatible variation `η` of
`J` that vanishes along `f` and satisfies `[(∂_μ η) (df v)] = ⟪ν, μ⟫ α v` for all normal vectors
`μ`, where normal vectors are represented orthogonally to `f`. -/
theorem exists_contMDiffSection_compatibleTangentSpace_normalClass_eq_inner_smul
    (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    ∀ (α : smoothZeroOneSections G (JN).Fiber) {ν : Π x, f.isImmersion.NormalSpace x hn},
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, P)) ∞ (fun x ↦ TotalSpace.mk' P x (ν x)) →
      ∃ η : Cₛ^∞⟮I'; V →L[ℝ] V, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯,
        (∀ y, (η y).toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt y).compatibleTangentSpace
          (J.almostComplexStructureAt y)) ∧
        (∀ x, η (f x) = 0) ∧
        ∀ x (n : f.isImmersion.NormalSpace x hn) (v : TangentSpace 𝓘(ℝ, ℂ) x),
          f.isImmersion.normalClass x hn (sectionLinearization (F := V →L[ℝ] V)
            (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id η (f x)
            (f.normalRepresentative x hn n) (mfderiv 𝓘(ℝ, ℂ) I' f x v)) =
          (inner ℝ (f.normalRepresentative x hn (ν x)) (f.normalRepresentative x hn n) : ℝ) •
            (JN).fiberEquiv x (α.val x v) := by
  intro α ν hν
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  have hcl : IsClosed (range f) := (isCompact_range f.contMDiff.continuous).isClosed
  obtain ⟨ψ, hψ⟩ :=
    f.exists_contMDiffMap_mvfderiv_eq_inner_normalRepresentative hn hdim hcl hν
  obtain ⟨T, hT, hTα⟩ :=
    f.exists_contMDiffSection_compatibleTangentSpace_normalClass_mfderiv_eq J hn hdim hJ h₀ hf α
  refine ⟨⟨fun y ↦ ψ y • T y, ψ.contMDiff.smul_section T.contMDiff⟩, fun y ↦ ?_, fun x ↦ ?_,
    fun x n v ↦ ?_⟩
  · exact Submodule.smul_mem _ (ψ y) (hT y)
  · exact (congrArg (· • T (f x)) (hψ x).1).trans (zero_smul ℝ _)
  · have hd : MDifferentiableAt I' 𝓘(ℝ, V →L[ℝ] V) (fun y ↦ (trivializationAt (V →L[ℝ] V)
        (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) (f x) ⟨y, T y⟩).2) (f x) :=
      ((contMDiffAt_totalSpace_iff.1 (T.contMDiff (f x))).2).mdifferentiableAt (by simp)
    have key := sectionLinearization_smul_of_eq_zero (F := V →L[ℝ] V) (IM := I') (b := _root_.id)
      (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) (s := T) (φ := ψ)
      continuousAt_id (ψ.contMDiff.mdifferentiableAt (by simp)) (hψ x).1 hd
      (f.normalRepresentative x hn n)
    refine (congrArg (fun L : TangentSpace I' (f x) →L[ℝ] TangentSpace I' (f x) ↦
      f.isImmersion.normalClass x hn (L (mfderiv 𝓘(ℝ, ℂ) I' f x v))) key).trans ?_
    rw [smul_apply, map_smul, (hψ x).2, hTα]

omit [T2Space S] [CompactSpace S]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)] in
/-- **Realizing the zeroth-order term of a compatible variation vanishing along `f`.** Let `f` be a
pseudoholomorphic embedding with closed image for a structure `J` compatible with `σ`, `η` a
compatible variation of `J` that vanishes along `f`, and `W` an open set containing the image.
There is a family `J' t` of structures compatible with `σ`, for `-1 ≤ t ≤ 1`, continuous for the
`C^∞` topology and starting at `J' 0 = J`, whose members equal `J` along `f` and outside `W`, for
which `f` is pseudoholomorphic and whose normal operators are `D_N μ + t [(∂_μ η) (df v)]`, where
normal vectors `μ` are represented orthogonally to `f`. The sections of the normal bundle, with its
complex structures for `J` and for `J' t`, are identified by the underlying normal vectors `n`. -/
theorem exists_continuousOn_compatible_normalCauchyRiemannOperator_eq_add_normalClass
    [I'.Boundaryless] {ι : Type*}
    (E : ι → Trivialization (V →L[ℝ] V)
      (π (V →L[ℝ] V) (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
    [∀ i, MemTrivializationAtlas (E i)]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (E i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)
    (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    (hcl : IsClosed (range f)) {W : Set X} (hW : IsOpen W) (hfW : range f ⊆ W)
    {η : Cₛ^∞⟮I'; V →L[ℝ] V, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯}
    (hη : ∀ y, (η y).toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt y).compatibleTangentSpace
      (J.almostComplexStructureAt y))
    (hη0 : ∀ x, η (f x) = 0) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := SmoothAlmostComplexStructure.frameTopology E U hU
    ∃ J' : ℝ → SmoothAlmostComplexStructure I' X, ContinuousOn J' (Icc (-1) 1) ∧ J' 0 = J ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, σ.Compatible (J' t) ∧
      (∀ y ∉ W, (J' t).toEndomorphism y = J.toEndomorphism y) ∧
      (∀ x, (J' t).toEndomorphism (f x) = J.toEndomorphism (f x)) ∧
      IsPseudoholomorphic (ofComplexManifold ℂ S) (J' t) f ∧
      ∀ (hJ' : ∀ x, MapsTo (J' t (f x)) (f.isImmersion.tangentRange x hn)
          (f.isImmersion.tangentRange x hn))
        (n : Π x, f.isImmersion.NormalSpace x hn) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        (f.normalComplexStructure hn (J' t) hdim hJ').fiberEquiv x
            (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) (J' t) hdim hJ'
              (fun y ↦ ((f.normalComplexStructure hn (J' t) hdim hJ').fiberEquiv y).symm (n y))
              x v) =
          (JN).fiberEquiv x (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ
              (fun y ↦ ((JN).fiberEquiv y).symm (n y)) x v) +
            t • f.isImmersion.normalClass x hn (sectionLinearization (F := V →L[ℝ] V)
              (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id η (f x)
              (f.normalRepresentative x hn (n x)) (mfderiv 𝓘(ℝ, ℂ) I' f x v)) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  obtain ⟨J', hJ'c, hJ'0, hJ'⟩ := h₀.exists_continuousOn_compatible_one_add_mul_eq E U hU hcover hη
    hcl hW hfW (by rintro _ ⟨x, rfl⟩; exact hη0 x)
  have hanti (y : X) : η y * J.toEndomorphism y = -(J.toEndomorphism y * η y) := by
    ext v
    simpa using (SymplecticForm.mem_compatibleTangentSpace.1 (hη y)).1 v
  refine ⟨J', hJ'c, hJ'0, fun t ht ↦ ?_⟩
  obtain ⟨hJ'σ, hJ'V, hJ'f, hJη⟩ := hJ' t ht
  have hval (x : S) : (J' t).toEndomorphism (f x) = J.toEndomorphism (f x) :=
    hJ'f _ (mem_range_self x)
  refine ⟨hJ'σ, hJ'V, hval, isPseudoholomorphic_iff.2 fun x ↦
    (hf.isPseudoholomorphicAt x).congr_target (hval x).symm, fun hJ' n x v ↦ ?_⟩
  have hs := sectionLinearization_const_smul (F := V →L[ℝ] V) (IM := I') (b := _root_.id)
    (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) (s := η) t
    (x := f x) continuousAt_id (f.normalRepresentative x hn (n x))
  rw [fiberEquiv_normalCauchyRiemannOperator_eq_add_of_one_add_mul_eq hdim hJ hJ' n (η := t • η)
    (by simp [hη0 x]) (.of_forall fun y ↦ by simp [hanti y])
    (hJη.filter_mono (nhds_le_nhdsSet (mem_range_self x))), ContMDiffSection.coe_smul, Pi.smul_def,
    hs, smul_apply, map_smul]

/-- **Realizing the zeroth-order terms `t ⟪ν, ·⟫ α`.** Let `f` be a pseudoholomorphic embedding of a
closed Riemann surface for a structure `J` compatible with `σ`, `α` a smooth `(0,1)`-form with
values in its normal bundle, `ν` a smooth normal section, and `W` an open set containing the image.
There is a family `J' t` of structures compatible with `σ`, for `-1 ≤ t ≤ 1`, continuous for the
`C^∞` topology and starting at `J' 0 = J`, whose members equal `J` along `f` and outside `W`, for
which `f` is pseudoholomorphic and whose normal operators are `D_N μ + t ⟪ν, μ⟫ α`. The sections of
the normal bundle, with its complex structures for `J` and for `J' t`, are identified by the
underlying normal vectors `n`. -/
theorem exists_continuousOn_compatible_normalCauchyRiemannOperator_eq_add [I'.Boundaryless]
    {ι : Type*}
    (E : ι → Trivialization (V →L[ℝ] V)
      (π (V →L[ℝ] V) (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
    [∀ i, MemTrivializationAtlas (E i)]
    (U : ι → Opens X) (hU : ∀ i, (U i : Set X) ⊆ (E i).baseSet) (hcover : ∀ y, ∃ i, y ∈ U i)
    (h₀ : σ.Compatible J) (hf : IsPseudoholomorphic (ofComplexManifold ℂ S) J f)
    {W : Set X} (hW : IsOpen W) (hfW : range f ⊆ W) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
    letI := SmoothAlmostComplexStructure.frameTopology E U hU
    ∀ (α : smoothZeroOneSections G (JN).Fiber) {ν : Π x, f.isImmersion.NormalSpace x hn},
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, P)) ∞ (fun x ↦ TotalSpace.mk' P x (ν x)) →
      ∃ J' : ℝ → SmoothAlmostComplexStructure I' X, ContinuousOn J' (Icc (-1) 1) ∧ J' 0 = J ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, σ.Compatible (J' t) ∧
        (∀ y ∉ W, (J' t).toEndomorphism y = J.toEndomorphism y) ∧
        (∀ x, (J' t).toEndomorphism (f x) = J.toEndomorphism (f x)) ∧
        IsPseudoholomorphic (ofComplexManifold ℂ S) (J' t) f ∧
        ∀ (hJ' : ∀ x, MapsTo (J' t (f x)) (f.isImmersion.tangentRange x hn)
            (f.isImmersion.tangentRange x hn))
          (n : Π x, f.isImmersion.NormalSpace x hn) (x : S) (v : TangentSpace 𝓘(ℝ, ℂ) x),
          (f.normalComplexStructure hn (J' t) hdim hJ').fiberEquiv x
              (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) (J' t) hdim hJ'
                (fun y ↦ ((f.normalComplexStructure hn (J' t) hdim hJ').fiberEquiv y).symm (n y))
                x v) =
            (JN).fiberEquiv x (f.normalCauchyRiemannOperator P hn (ofComplexManifold ℂ S) J hdim hJ
                (fun y ↦ ((JN).fiberEquiv y).symm (n y)) x v) +
              (t * inner ℝ (f.normalRepresentative x hn (ν x))
                (f.normalRepresentative x hn (n x))) • (JN).fiberEquiv x (α.val x v) := by
  intro α ν hν
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ G (JN).Fiber
  obtain ⟨η, hη, hη0, hηα⟩ :=
    f.exists_contMDiffSection_compatibleTangentSpace_normalClass_eq_inner_smul J hn hdim hJ h₀ hf
      α hν
  obtain ⟨J', hJ'c, hJ'0, hJ'⟩ :=
    f.exists_continuousOn_compatible_normalCauchyRiemannOperator_eq_add_normalClass J hn hdim hJ
      E U hU hcover h₀ hf (isCompact_range f.contMDiff.continuous).isClosed hW hfW hη hη0
  refine ⟨J', hJ'c, hJ'0, fun t ht ↦ ?_⟩
  obtain ⟨hJ'σ, hJ'V, hval, hJ'f, hD⟩ := hJ' t ht
  refine ⟨hJ'σ, hJ'V, hval, hJ'f, fun hJ' n x v ↦ ?_⟩
  rw [hD, hηα, smul_smul]

end TauCeti.SmoothEmbedding
