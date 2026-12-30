/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import TauCeti.Algebra.Module.LinearMap.Index
import TauCeti.Analysis.Calculus.ImplicitFunction.Data
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Zero sets of Fredholm maps on a scale of spaces

Let `f : E → F` and `f' : E' → F'` be `C^n` maps between Banach spaces, `n ≠ 0`, intertwined near
a zero `a` of `f'` by injective bounded maps `i : E' → E` and `j : F' → F`, so that
`f (i x) = j (f' x)`. The model is a nonlinear elliptic equation, read on two Sobolev completions of
the same space of sections. Assume that the derivative `D` of `f` at `i a` is a Fredholm operator
with the regularity property of `TauCeti.Analysis.Fredholm.Regularity`: if `D x = j y`, then
`x = i x'` for some `x'`. Then near `a` the map `i` identifies the zero set of `f'` with that of
`f`. There is a `C^n` map `σ : E → E'` near `i a` which on the zero set of `f` is an inverse of `i`
(`ContinuousLinearMap.IsFredholm.exists_contDiffAt_zeroSet_of_regularity`). So all solutions of
`f = 0` near `i a` are in `E'`, a family of them which converges to `i a` in `E` converges to `a` in
`E'`, and a family of them through `i a` which is `C^n` in `E` is `C^n` in `E'`.

Regularity is only assumed for the linear operator `D`, at the one point `i a`. The derivative need
not be onto, and the zero sets need not be manifolds.

## The argument

If `D` is onto, so is the derivative `D'` of `f'`, and `i` maps `ker D'` onto `ker D`. Let `P` be a
projection onto `ker D`. By the implicit function theorem `x ↦ (f' x, i⁻¹ P (i x))` has a `C^n`
inverse `τ` near `a`, and `σ z = τ (0, i⁻¹ (P z))` is the required map: `i (σ z)` and `z` have the
same image under the local diffeomorphism `(f, P)`. In general `j` embeds the cokernel of `D'`
into that of `D`, so there is a finite-dimensional subspace `C ⊆ F'` with `range D' + C = F'`. Let
`C₂ ⊆ F` be a finite-dimensional complement of `range D + range j`. The compositions of `f'` and
`f` with the projections to `F' / C` and `F / (j C + C₂)` have onto derivatives, and the zeros of
`f'` and `f` are among theirs.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1, for the example of pseudoholomorphic curves, and Appendix A.3, for the implicit
  function theorem for Fredholm maps.
-/

public section

namespace ContinuousLinearMap

open Filter Set
open scoped Topology ContDiff

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E E' F F' : Type*}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
variable [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [CompleteSpace F']
variable {f : E → F} {f' : E' → F'} {D : E →L[𝕜] F} {D' : E' →L[𝕜] F'} {i : E' →L[𝕜] E}
  {a : E'} {n : ℕ∞ω}

omit [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F] [CompleteSpace F'] in
/-- Given a finite-dimensional complement `C` of `range D'`, the subspace `C₁ = j C + C₂` of `F`,
where `C₂` is a complement of `range D + range j`, is finite-dimensional, spans `F` together with
`range D`, and its elements in `range D + range j` lie in `j C`. -/
private theorem exists_submodule_sup_range_eq_top {j : F' →L[𝕜] F}
    (hcomm : ∀ x, D (i x) = j (D' x)) (hDF : D.IsFredholm) {C : Submodule 𝕜 F'}
    [FiniteDimensional 𝕜 C] (hC : IsCompl D'.range C) :
    ∃ C₁ : Submodule 𝕜 F, FiniteDimensional 𝕜 C₁ ∧ C ≤ C₁.comap (j : F' →ₗ[𝕜] F) ∧
      C₁ ⊔ D.range = ⊤ ∧
        ∀ z ∈ C₁, z ∈ D.range ⊔ (j : F' →ₗ[𝕜] F).range → ∃ c ∈ C, j c = z := by
  have := hDF.finite_coker
  set R : Submodule 𝕜 F := D.range ⊔ (j : F' →ₗ[𝕜] F).range
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl R
  have : FiniteDimensional 𝕜 (F ⧸ R) :=
    .of_surjective (Submodule.factor le_sup_left) (Submodule.factor_surjective _)
  have : FiniteDimensional 𝕜 C₂ := (Submodule.quotientEquivOfIsCompl _ _ hC₂).finiteDimensional
  refine ⟨C.map (j : F' →ₗ[𝕜] F) ⊔ C₂, inferInstance,
    (Submodule.le_comap_map _ _).trans (Submodule.comap_mono le_sup_left), ?_, ?_⟩
  · rw [eq_top_iff, ← hC₂.sup_eq_top]
    refine sup_le (sup_le le_sup_right ?_) (le_sup_of_le_left le_sup_right)
    rw [LinearMap.range_eq_map, ← hC.sup_eq_top, Submodule.map_sup]
    refine sup_le ?_ (le_sup_of_le_left le_sup_left)
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact Submodule.mem_sup_right ⟨i x, hcomm x⟩
  · intro z hz hzR
    obtain ⟨_, ⟨c, hc, rfl⟩, c₂, hc₂, rfl⟩ := Submodule.mem_sup.1 hz
    have hc₂R : c₂ ∈ R := by
      simpa using R.sub_mem hzR (Submodule.mem_sup_right ⟨c, rfl⟩)
    obtain rfl : c₂ = 0 := Submodule.disjoint_def.1 hC₂.disjoint _ hc₂R hc₂
    exact ⟨c, hc, by simp⟩

omit [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F] [CompleteSpace F'] in
/-- Under the regularity property there are finite-dimensional `C ⊆ F'` and `C₁ ⊆ F` with `j C ⊆ C₁`
such that the compositions of `D'` and `D` with the projections to `F' / C` and `F / C₁` are onto,
and `i` restricts to an isomorphism of their kernels, which are finite-dimensional. -/
private theorem exists_submodule_comp_mkQL_surjective {j : F' →L[𝕜] F}
    (hcomm : ∀ x, D (i x) = j (D' x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hDF : D.IsFredholm) (hreg : ∀ x y, D x = j y → ∃ x', i x' = x) :
    ∃ (C : Submodule 𝕜 F') (C₁ : Submodule 𝕜 F), FiniteDimensional 𝕜 C ∧ FiniteDimensional 𝕜 C₁ ∧
      C ≤ C₁.comap (j : F' →ₗ[𝕜] F) ∧ Function.Surjective (C.mkQL.comp D') ∧
      Function.Surjective (C₁.mkQL.comp D) ∧ FiniteDimensional 𝕜 (C₁.mkQL.comp D).ker ∧
      ∃ e : (C.mkQL.comp D').ker ≃ₗ[𝕜] (C₁.mkQL.comp D).ker, ∀ x, (e x : E) = i x := by
  have := hDF.finite_coker
  -- `j` embeds the cokernel of `D'` into that of `D`.
  have : FiniteDimensional 𝕜 (F' ⧸ D'.range) :=
    .of_injective (D'.range.mapQ D.range (j : F' →ₗ[𝕜] F)
      (LinearMap.range_le_comap_range_of_apply_eq (f' := (D' : E' →ₗ[𝕜] F')) hcomm))
      ((Submodule.mapQ_injective_iff _ _ _ _).2
        (LinearMap.comap_range_eq_range_of_regularity (f' := (D' : E' →ₗ[𝕜] F')) hcomm hj
          hreg).le)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl D'.range
  have hCfin : FiniteDimensional 𝕜 C := (Submodule.quotientEquivOfIsCompl _ _ hC).finiteDimensional
  obtain ⟨C₁, _, hCC₁, hsup, hC₁⟩ := exists_submodule_sup_range_eq_top hcomm hDF hC
  have : IsClosed (C₁ : Set F) := C₁.isClosed_of_finiteDimensional
  have hs' : Function.Surjective (C.mkQL.comp D') := by
    refine LinearMap.range_eq_top.1 ((LinearMap.range_comp (D' : E' →ₗ[𝕜] F') C.mkQ).trans ?_)
    rw [Submodule.map_mkQ_eq_top, sup_comm]
    exact hC.sup_eq_top
  have hs : Function.Surjective (C₁.mkQL.comp D) :=
    LinearMap.range_eq_top.1 ((LinearMap.range_comp (D : E →ₗ[𝕜] F) C₁.mkQ).trans
      ((Submodule.map_mkQ_eq_top _ _).2 hsup))
  -- `i` identifies the kernels of the two compositions.
  let jC : F' ⧸ C →ₗ[𝕜] F ⧸ C₁ := C.mapQ C₁ (j : F' →ₗ[𝕜] F) hCC₁
  have hjC : Function.Injective jC := by
    refine (Submodule.mapQ_injective_iff _ _ _ _).2 fun y hy ↦ ?_
    obtain ⟨c, hc, hcy⟩ := hC₁ _ hy (Submodule.mem_sup_right ⟨y, rfl⟩)
    exact hj hcy ▸ hc
  have hL : (C₁.mkQL.comp D).IsFredholm :=
    (Submodule.isFredholm_mkQL (.of_finiteDimensional C₁)).comp hDF
  refine ⟨C, C₁, hCfin, inferInstance, hCC₁, hs', hs, hL.finite_ker,
    LinearMap.kerEquivOfRegularity (f := (C₁.mkQL.comp D : E →ₗ[𝕜] F ⧸ C₁))
    (f' := (C.mkQL.comp D' : E' →ₗ[𝕜] F' ⧸ C)) (i := (i : E' →ₗ[𝕜] E)) (j := jC)
    (fun x ↦ congrArg C₁.mkQ (hcomm x)) hi hjC ?_,
    fun x ↦ LinearMap.coe_kerEquivOfRegularity_apply ..⟩
  intro x y hxy
  obtain ⟨y, rfl⟩ := C.mkQ_surjective y
  have hmem : D x - j y ∈ C₁ := (Submodule.Quotient.eq C₁).1 hxy
  obtain ⟨c, -, hc⟩ := hC₁ _ hmem (Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩)
    (Submodule.mem_sup_right ⟨y, rfl⟩))
  exact hreg x (y + c) (by rw [map_add, hc, add_sub_cancel])

/-- The case of an onto derivative: `σ z = τ (0, e⁻¹ (P z))` for the implicit function `τ`, the
local inverse of `x ↦ (f' x, e⁻¹ (P (i x)))`, where `P` projects to `ker D` and
`e : ker D' ≃ ker D` is `i`. -/
private theorem exists_contDiffAt_zeroSet_of_surjective [FiniteDimensional 𝕜 D.ker] (hn : n ≠ 0)
    (hf : ContDiffAt 𝕜 n f (i a)) (hD : HasFDerivAt f D (i a)) (hf' : ContDiffAt 𝕜 n f' a)
    (hD' : HasFDerivAt f' D' a) (h0 : f' a = 0) (hzero : ∀ᶠ x in 𝓝 a, f' x = 0 → f (i x) = 0)
    (hs : Function.Surjective D) (hs' : Function.Surjective D') (e : D'.ker ≃L[𝕜] D.ker)
    (he : ∀ x, (e x : E) = i x) :
    ∃ σ : E → E', ContDiffAt 𝕜 n σ (i a) ∧ σ (i a) = a ∧
      (∀ᶠ z in 𝓝 (i a), f z = 0 → i (σ z) = z ∧ f' (σ z) = 0) ∧
        ∀ᶠ x in 𝓝 a, f' x = 0 → σ (i x) = x := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional D.ker
  set Q : E →L[𝕜] D'.ker := (e.symm : D.ker →L[𝕜] D'.ker).comp P
  have hQ (x : D'.ker) : Q.comp i x = x := by simp [Q, ← he, hP]
  -- The local diffeomorphisms `(f, P)` near `i a` and `(f', Q ∘ i)` near `a`.
  set φ := (hf.hasStrictFDerivAt hD hn).implicitFunctionDataOfProj (LinearMap.range_eq_top.2 hs) P
    hP
  set φ' := (hf'.hasStrictFDerivAt hD' hn).implicitFunctionDataOfProj
    (LinearMap.range_eq_top.2 hs') (Q.comp i) hQ
  have hpt : φ'.prodFun φ'.pt = (0, Q (i a)) := by
    simp only [φ', ImplicitFunctionData.prodFun_apply,
      HasStrictFDerivAt.implicitFunctionDataOfProj_pt,
      HasStrictFDerivAt.implicitFunctionDataOfProj_leftFun,
      HasStrictFDerivAt.implicitFunctionDataOfProj_rightFun, h0, ContinuousLinearMap.comp_apply]
  have hσc : ContDiffAt 𝕜 n (fun z ↦ φ'.implicitFunction 0 (Q z)) (i a) := by
    have h := φ'.contDiffAt_implicitFunction (by simpa [φ'] using hf')
      (by simpa [φ'] using (Q.comp i).contDiff.contDiffAt) hn
    rw [hpt] at h
    exact ContDiffAt.comp (i a) (g := φ'.implicitFunction.uncurry) (f := fun z ↦ (0, Q z)) h
      (contDiffAt_const.prodMk Q.contDiff.contDiffAt)
  have himage : ∀ᶠ x in 𝓝 a, φ'.implicitFunction (f' x) (Q (i x)) = x := by
    simpa [φ'] using φ'.implicitFunction_apply_image
  have hσa : φ'.implicitFunction 0 (Q (i a)) = a := by
    simpa [h0] using himage.self_of_nhds
  have hσt : Tendsto (fun z ↦ φ'.implicitFunction 0 (Q z)) (𝓝 (i a)) (𝓝 a) := by
    simpa only [ContinuousAt, hσa] using hσc.continuousAt
  refine ⟨fun z ↦ φ'.implicitFunction 0 (Q z), hσc, hσa, ?_, ?_⟩
  · have hr := φ'.prodFun_implicitFunction
    rw [hpt] at hr
    have hc : Tendsto (fun z ↦ ((0 : F'), Q z)) (𝓝 (i a)) (𝓝 (0, Q (i a))) :=
      (continuous_const.prodMk Q.continuous).continuousAt
    have hsrc : φ.toOpenPartialHomeomorph.source ∈ 𝓝 (i a) := by
      simpa [φ] using φ.toOpenPartialHomeomorph.open_source.mem_nhds
        φ.pt_mem_toOpenPartialHomeomorph_source
    filter_upwards [hc.eventually hr, hσt.eventually hzero, hsrc,
      ((i.continuous.tendsto a).comp hσt).eventually hsrc] with z hz hz0 hzs hzs' hfz
    simp only [φ', ImplicitFunctionData.prodFun_apply,
      HasStrictFDerivAt.implicitFunctionDataOfProj_leftFun,
      HasStrictFDerivAt.implicitFunctionDataOfProj_rightFun, ContinuousLinearMap.comp_apply] at hz
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hz
    refine ⟨φ.toOpenPartialHomeomorph.injOn hzs' hzs ?_, h₁⟩
    simp only [φ, ImplicitFunctionData.toOpenPartialHomeomorph_apply,
      HasStrictFDerivAt.implicitFunctionDataOfProj_leftFun,
      HasStrictFDerivAt.implicitFunctionDataOfProj_rightFun]
    exact Prod.ext ((hz0 h₁).trans hfz.symm) (e.symm.injective h₂)
  · filter_upwards [himage] with x hx hfx
    rwa [hfx] at hx

/-- **Solutions near a solution do not depend on the regularity level.** Let `f : E → F` and
`f' : E' → F'` be `C^n` maps, `n ≠ 0`, between Banach spaces with `f (i x) = j (f' x)` for `x` near
a zero `a` of `f'`, where `i : E' → E` and `j : F' → F` are bounded and injective. Suppose that the
derivative `D` of `f` at `i a` is Fredholm and that `D x = j y` only when `x` is in the range of
`i`. Then there is a map `σ : E → E'`, `C^n` at `i a` with `σ (i a) = a`, such that `i (σ z) = z`
and `f' (σ z) = 0` for every zero `z` of `f` near `i a`, and `σ (i x) = x` for every zero `x` of
`f'` near `a`. -/
theorem IsFredholm.exists_contDiffAt_zeroSet_of_regularity {j : F' →L[𝕜] F} (hn : n ≠ 0)
    (hf : ContDiffAt 𝕜 n f (i a)) (hD : HasFDerivAt f D (i a)) (hf' : ContDiffAt 𝕜 n f' a)
    (h0 : f' a = 0) (hcomm : ∀ᶠ x in 𝓝 a, f (i x) = j (f' x)) (hi : Function.Injective i)
    (hj : Function.Injective j) (hDF : D.IsFredholm)
    (hreg : ∀ x y, D x = j y → ∃ x', i x' = x) :
    ∃ σ : E → E', ContDiffAt 𝕜 n σ (i a) ∧ σ (i a) = a ∧
      (∀ᶠ z in 𝓝 (i a), f z = 0 → i (σ z) = z ∧ f' (σ z) = 0) ∧
        ∀ᶠ x in 𝓝 a, f' x = 0 → σ (i x) = x := by
  set D' := fderiv 𝕜 f' a
  have hD' : HasFDerivAt f' D' a := (hf'.differentiableAt hn).hasFDerivAt
  -- The derivatives are intertwined as well.
  have hDcomm (x : E') : D (i x) = j (D' x) := by
    have h₁ : HasFDerivAt (fun x ↦ f (i x)) (D.comp i) a := hD.comp a i.hasFDerivAt
    exact congrArg (· x) (h₁.unique ((j.hasFDerivAt.comp a hD').congr_of_eventuallyEq hcomm))
  obtain ⟨C, C₁, _, _, hjC, hs', hs, _, e, he⟩ :=
    exists_submodule_comp_mkQL_surjective hDcomm hi hj hDF hreg
  have := e.symm.finiteDimensional
  have : IsClosed (C : Set F') := C.isClosed_of_finiteDimensional
  have : IsClosed (C₁ : Set F) := C₁.isClosed_of_finiteDimensional
  let jC : F' ⧸ C →ₗ[𝕜] F ⧸ C₁ := C.mapQ C₁ (j : F' →ₗ[𝕜] F) hjC
  obtain ⟨σ, hσ, hσa, h₁, h₂⟩ := exists_contDiffAt_zeroSet_of_surjective (i := i) hn
    (C₁.mkQL.contDiff.contDiffAt.comp (i a) hf) (C₁.mkQL.hasFDerivAt.comp (i a) hD)
    (C.mkQL.contDiff.contDiffAt.comp a hf') (C.mkQL.hasFDerivAt.comp a hD')
    ((congrArg C.mkQL h0).trans (map_zero _))
    (hcomm.mono fun x hx h ↦ (congrArg C₁.mkQ hx).trans ((congrArg jC h).trans (map_zero jC)))
    hs hs' e.toContinuousLinearEquiv he
  refine ⟨σ, hσ, hσa, ?_, h₂.mono fun x hx h ↦ hx ((congrArg C.mkQL h).trans (map_zero _))⟩
  have hσt : Tendsto σ (𝓝 (i a)) (𝓝 a) := by simpa only [ContinuousAt, hσa] using hσ.continuousAt
  filter_upwards [h₁, hσt.eventually hcomm] with z hz hzc h
  have hiz := (hz ((congrArg C₁.mkQL h).trans (map_zero _))).1
  exact ⟨hiz, hj (by rw [← hzc, hiz, h, map_zero])⟩

end ContinuousLinearMap
