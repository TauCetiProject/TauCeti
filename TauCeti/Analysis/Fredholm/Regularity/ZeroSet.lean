/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import TauCeti.Analysis.Fredholm.Regularity
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Zero sets of Fredholm maps on a scale of spaces

Let `f : E → F` and `f' : E' → F'` be `C^n` maps between Banach spaces, `n ≠ 0`, intertwined near
a zero `a` of `f'` by injective bounded maps `i : E' → E` and `j : F' → F`, so that
`f (i x) = j (f' x)`. The model is a nonlinear elliptic equation, read on two Sobolev completions of
the same space of sections. Assume that the derivative `D` of `f` at `i a` is a Fredholm operator
with the regularity property of `TauCeti.Analysis.Fredholm.Regularity`: if `D x = j y`, then
`x = i x'` for some `x'`; and that `j` has dense range. Then near `a` the map `i` identifies the
zero set of `f'` with that of `f`. There is a `C^n` map `σ : E → E'` near `i a` which on the zero
set of `f` is an inverse of `i`
(`ContinuousLinearMap.IsFredholm.exists_contDiffAt_zeroSet_of_regularity`). So all solutions of
`f = 0` near `i a` are in `E'`, a family of them which converges to `i a` in `E` converges to `a` in
`E'`, and a family of them through `i a` which is `C^n` in `E` is `C^n` in `E'`.

Regularity is only assumed for the linear operator `D`, at the one point `i a`. The derivative need
not be onto, and the zero sets need not be manifolds.

## The argument

If `D` is onto, so is the derivative `D'` of `f'`, and `i` maps `ker D'` onto `ker D`. Let `P` be a
projection onto `ker D`. By the inverse function theorem `x ↦ (f' x, i⁻¹ P (i x))` has a `C^n`
inverse `τ` near `a`, and `σ z = τ (0, i⁻¹ (P z))` is the required map: `i (σ z)` and `z` have the
same image under the local diffeomorphism `(f, P)`. In general let `C ⊆ F'` be a finite-dimensional
subspace with `range D' + C = F'`. The compositions of `f'` and `f` with the projections to `F' / C`
and `F / j C` have onto derivatives, and the zeros of `f'` and `f` are among theirs.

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

omit [CompleteSpace E] [CompleteSpace F] in
/-- If `D'` is onto, `i` restricts to an isomorphism `e` from `ker D'` to `ker D`, and `P` is a
projection onto `ker D`, then `(D', e⁻¹ ∘ P ∘ i)` is invertible. -/
private theorem isInvertible_prod_symm_comp (hD' : Function.Surjective D')
    {P : E →L[𝕜] D.ker} (hP : ∀ x : D.ker, P x = x) (e : D'.ker ≃L[𝕜] D.ker)
    (he : ∀ x, (e x : E) = i x) :
    (D'.prod ((e.symm : D.ker →L[𝕜] D'.ker).comp (P.comp i))).IsInvertible := by
  have hq (x : D'.ker) : e.symm (P (i x)) = x := by rw [← he, hP, e.symm_apply_apply]
  refine isInvertible_iff_bijective.2 ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hx
    exact congrArg Subtype.val ((hq ⟨x, h₁⟩).symm.trans h₂)
  · rintro ⟨y, k⟩
    obtain ⟨x, rfl⟩ := hD' y
    refine ⟨x + (k - e.symm (P (i x)) : D'.ker), Prod.ext ?_ ?_⟩
    · simp
    · have := hq (k - e.symm (P (i x)))
      simp_all

omit [CompleteSpace E] [CompleteSpace E'] [CompleteSpace F] [CompleteSpace F'] in
/-- Under the regularity property there are finite-dimensional `C ⊆ F'` and `C₁ ⊆ F` with `j C ⊆ C₁`
such that the compositions of `D'` and `D` with the projections to `F' / C` and `F / C₁` are onto,
and `i` restricts to an isomorphism of their kernels, which are finite-dimensional. -/
private theorem exists_submodule_comp_mkQL_surjective {j : F' →L[𝕜] F}
    (hcomm : ∀ x, D (i x) = j (D' x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjd : DenseRange j) (hDF : D.IsFredholm) (hreg : ∀ x y, D x = j y → ∃ x', i x' = x) :
    ∃ (C : Submodule 𝕜 F') (C₁ : Submodule 𝕜 F), FiniteDimensional 𝕜 C ∧ FiniteDimensional 𝕜 C₁ ∧
      C ≤ C₁.comap (j : F' →ₗ[𝕜] F) ∧ Function.Surjective (C.mkQL.comp D') ∧
      Function.Surjective (C₁.mkQL.comp D) ∧ FiniteDimensional 𝕜 (C₁.mkQL.comp D).ker ∧
      ∃ e : (C.mkQL.comp D').ker ≃ₗ[𝕜] (C₁.mkQL.comp D).ker, ∀ x, (e x : E) = i x := by
  have := hDF.finiteDimensional_coker_of_regularity (T' := (D' : E' →ₗ[𝕜] F')) (i := i) (j := j)
    hcomm hj hjd hreg
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl D'.range
  have hCfin : FiniteDimensional 𝕜 C := (Submodule.quotientEquivOfIsCompl _ _ hC).finiteDimensional
  set C₁ : Submodule 𝕜 F := C.map (j : F' →ₗ[𝕜] F)
  have : IsClosed (C₁ : Set F) := C₁.isClosed_of_finiteDimensional
  have hs' : Function.Surjective (C.mkQL.comp D') := by
    refine LinearMap.range_eq_top.1 ((LinearMap.range_comp (D' : E' →ₗ[𝕜] F') C.mkQ).trans ?_)
    rw [Submodule.map_mkQ_eq_top, sup_comm]
    exact hC.sup_eq_top
  have hs : Function.Surjective (C₁.mkQL.comp D) := by
    refine LinearMap.range_eq_top.1 ((LinearMap.range_comp (D : E →ₗ[𝕜] F) C₁.mkQ).trans ?_)
    rw [Submodule.map_mkQ_eq_top, eq_top_iff, ← hDF.range_sup_range_eq_top (j := (j : F' →ₗ[𝕜] F))
      hjd]
    refine sup_le le_sup_right ?_
    rw [LinearMap.range_eq_map, ← hC.sup_eq_top, Submodule.map_sup]
    refine sup_le ?_ le_sup_left
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact Submodule.mem_sup_right ⟨i x, hcomm x⟩
  -- `i` identifies the kernels of the two compositions.
  let jC : F' ⧸ C →ₗ[𝕜] F ⧸ C₁ := C.mapQ C₁ (j : F' →ₗ[𝕜] F) (Submodule.le_comap_map _ _)
  have hjC : Function.Injective jC := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.comap_map_eq_of_injective hj,
      Submodule.mkQ_map_self]
  have hL : (C₁.mkQL.comp D).IsFredholm :=
    (Submodule.isFredholm_mkQL (.of_finiteDimensional C₁)).comp hDF
  refine ⟨C, C₁, hCfin, inferInstance, Submodule.le_comap_map _ _, hs', hs, hL.finite_ker,
    LinearMap.kerEquivOfRegularity (f := (C₁.mkQL.comp D : E →ₗ[𝕜] F ⧸ C₁))
    (f' := (C.mkQL.comp D' : E' →ₗ[𝕜] F' ⧸ C)) (i := (i : E' →ₗ[𝕜] E)) (j := jC)
    (fun x ↦ congrArg C₁.mkQ (hcomm x)) hi hjC ?_,
    fun x ↦ LinearMap.coe_kerEquivOfRegularity_apply ..⟩
  intro x y hxy
  obtain ⟨y, rfl⟩ := C.mkQ_surjective y
  obtain ⟨c, -, hc⟩ := (Submodule.Quotient.eq C₁).1 hxy
  exact hreg x (y + c) (by rw [map_add]; exact (sub_eq_iff_eq_add'.1 hc.symm))

/-- The case of an onto derivative: `σ z = τ (0, e⁻¹ (P z))` for the local inverse `τ` of
`x ↦ (f' x, e⁻¹ (P (i x)))`, where `P` projects to `ker D` and `e : ker D' ≃ ker D` is `i`. -/
private theorem exists_contDiffAt_zeroSet_of_surjective [FiniteDimensional 𝕜 D.ker] (hn : n ≠ 0)
    (hf : ContDiffAt 𝕜 n f (i a)) (hD : HasFDerivAt f D (i a)) (hf' : ContDiffAt 𝕜 n f' a)
    (hD' : HasFDerivAt f' D' a) (h0 : f' a = 0) (hzero : ∀ᶠ x in 𝓝 a, f' x = 0 → f (i x) = 0)
    (hs : Function.Surjective D) (hs' : Function.Surjective D') (e : D'.ker ≃L[𝕜] D.ker)
    (he : ∀ x, (e x : E) = i x) :
    ∃ σ : E → E', ContDiffAt 𝕜 n σ (i a) ∧ σ (i a) = a ∧
      (∀ᶠ z in 𝓝 (i a), f z = 0 → i (σ z) = z ∧ f' (σ z) = 0) ∧
        ∀ᶠ x in 𝓝 a, f' x = 0 → σ (i x) = x := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional D.ker
  -- The local diffeomorphisms `(f, P)` near `i a` and `(f', e⁻¹ P i)` near `a`.
  set Q : E →L[𝕜] D'.ker := (e.symm : D.ker →L[𝕜] D'.ker).comp P
  obtain ⟨L, hL⟩ : (D.prod P).IsInvertible := by
    have := isInvertible_prod_symm_comp (i := .id 𝕜 E) hs hP (.refl 𝕜 _) fun _ ↦ rfl
    simpa using this
  obtain ⟨L', hL'⟩ := isInvertible_prod_symm_comp hs' hP e he
  have hΦ : HasStrictFDerivAt (fun z ↦ (f z, P z)) (L : E →L[𝕜] F × D.ker) (i a) := by
    rw [hL]
    exact (hf.hasStrictFDerivAt hD hn).prodMk P.hasStrictFDerivAt
  have hΦ'c : ContDiffAt 𝕜 n (fun x ↦ (f' x, Q (i x))) a :=
    hf'.prodMk (Q.comp i).contDiff.contDiffAt
  have hΦ' : HasFDerivAt (fun x ↦ (f' x, Q (i x))) (L' : E' →L[𝕜] F' × D'.ker) a := by
    rw [hL']
    exact hD'.prodMk (Q.comp i).hasFDerivAt
  have hΦ's := hΦ'c.hasStrictFDerivAt hΦ' hn
  set τ := hΦ'c.localInverse hΦ' hn
  have hσ0 : ((0 : F'), Q (i a)) = (f' a, Q (i a)) := by rw [h0]
  have hσc : ContDiffAt 𝕜 n (fun z ↦ τ (0, Q z)) (i a) := by
    refine ContDiffAt.comp (i a) (g := τ) ?_ (contDiffAt_const.prodMk Q.contDiff.contDiffAt)
    rw [hσ0]
    exact hΦ'c.to_localInverse hΦ' hn
  have hσa : τ (0, Q (i a)) = a := by
    rw [hσ0]
    exact hΦ'c.localInverse_apply_image hΦ' hn
  have hσt : Tendsto (fun z ↦ τ (0, Q z)) (𝓝 (i a)) (𝓝 a) := by
    simpa only [ContinuousAt, hσa] using hσc.continuousAt
  refine ⟨fun z ↦ τ (0, Q z), hσc, hσa, ?_, ?_⟩
  · have hr : ∀ᶠ z in 𝓝 (i a), (f' (τ (0, Q z)), Q (i (τ (0, Q z)))) = (0, Q z) := by
      have hc : Tendsto (fun z ↦ ((0 : F'), Q z)) (𝓝 (i a)) (𝓝 (f' a, Q (i a))) := by
        rw [← hσ0]
        exact (continuous_const.prodMk Q.continuous).continuousAt
      exact hc.eventually hΦ's.eventually_right_inverse
    have hsrc := (hΦ.toOpenPartialHomeomorph _).open_source.mem_nhds
      hΦ.mem_toOpenPartialHomeomorph_source
    filter_upwards [hr, hσt.eventually hzero, hsrc,
      ((i.continuous.tendsto a).comp hσt).eventually hsrc] with z hz hz0 hzs hzs' hfz
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hz
    refine ⟨(hΦ.toOpenPartialHomeomorph _).injOn hzs' hzs ?_, h₁⟩
    exact Prod.ext ((hz0 h₁).trans hfz.symm) (e.symm.injective h₂)
  · filter_upwards [hΦ's.eventually_left_inverse] with x hx hfx
    rwa [hfx] at hx

/-- **Solutions near a solution do not depend on the regularity level.** Let `f : E → F` and
`f' : E' → F'` be `C^n` maps, `n ≠ 0`, between Banach spaces with `f (i x) = j (f' x)` for `x` near
a zero `a` of `f'`, where `i : E' → E` and `j : F' → F` are bounded and injective and `j` has dense
range. Suppose that the derivative `D` of `f` at `i a` is Fredholm and that `D x = j y` only when
`x` is in the range of `i`. Then there is a map `σ : E → E'`, `C^n` at `i a` with `σ (i a) = a`,
such that `i (σ z) = z` and `f' (σ z) = 0` for every zero `z` of `f` near `i a`, and `σ (i x) = x`
for every zero `x` of `f'` near `a`. -/
theorem IsFredholm.exists_contDiffAt_zeroSet_of_regularity {j : F' →L[𝕜] F} (hn : n ≠ 0)
    (hf : ContDiffAt 𝕜 n f (i a)) (hD : HasFDerivAt f D (i a)) (hf' : ContDiffAt 𝕜 n f' a)
    (h0 : f' a = 0) (hcomm : ∀ᶠ x in 𝓝 a, f (i x) = j (f' x)) (hi : Function.Injective i)
    (hj : Function.Injective j) (hjd : DenseRange j) (hDF : D.IsFredholm)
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
    exists_submodule_comp_mkQL_surjective hDcomm hi hj hjd hDF hreg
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
