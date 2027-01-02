/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Gradient fields on star-convex sets

A covector field `L : E → E →L[ℝ] F` is the gradient of a function `S : E → F` on a set `D` when
`dS = L` on `D`, that is `S` has derivative `L c` at every `c ∈ D`. The one-form
`β = ofSubsingletonLIE 0 ∘ L` has exterior derivative

`dβ(v, w) = dL(v)(w) - dL(w)(v)`

(`TauCeti.extDeriv_ofSubsingletonLIE_apply_pair`). On an open star-convex set, a closed `Cʳ`
covector field, `r ≥ 1`, is the gradient of a `Cʳ⁺¹` function
(`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero`), by the Poincaré lemma
`StarConvex.exists_contDiffOn_forall_extDeriv_eq`. Equivalently, a `Cʳ` covector field with
symmetric derivative is a gradient
(`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`). Closedness along a
subset `C ⊆ D` star-convex with respect to the same centre already makes `L` the gradient of a
function smooth on `D` at the points of `C`
(`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero_of_subset`,
`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric_of_subset`), since the
correction term of the homotopy formula at `c` only sees `dβ` on the segment from the centre to
`c`; `C` need not be open, as for a field whose derivative is only known to be symmetric on the
part of a ball in a closed orthant. Mathlib's
`Convex.exists_forall_hasFDerivWithinAt_of_fderivWithin_symmetric` gives a primitive on a convex
set `C` with derivative only within `C`; here the primitive is smooth on the open set `D` and has
derivative `L c` at the points of `C`. Mathlib's
`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric` gives a potential on convex sets for a
covector field that is only differentiable. The star-convex version here instead needs `L` to be
`Cʳ` with `r ≥ 1`, and it also shows that the potential is `Cʳ⁺¹`.

On an open set `s` that is star-convex about `0`, a covector field `L` with symmetric derivative and
`L x x = 0` on `s` vanishes on `s` (`TauCeti.eqOn_zero_of_apply_self_eq_zero_of_fderiv_flip_eq`),
since `t ↦ t L(tx)` is constant.

In coordinates on `ι → ℝ`, the gradient field of `h : (ι → ℝ) → (ι → ℝ)` is the one-form
`∑ⱼ hⱼ dcⱼ`, with value `v ↦ h ⬝ v` (`TauCeti.sum_smul_proj_apply`). Its derivative is
`(v, w) ↦ dh(v) ⬝ w` (`TauCeti.fderiv_sum_smul_proj_apply`).
So the derivative of a differentiable gradient field is symmetric, `∂ⱼ hᵢ = ∂ᵢ hⱼ`
(`TauCeti.fderiv_dotProduct_comm_of_eventually_hasFDerivAt`), by Mathlib's
`second_derivative_symmetric_of_eventually_of_real`, and conversely on an open star-convex set
(`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm`).

On the dual `E*` of a finite-dimensional space, write a gradient as `dF(c) = b ↦ b (k c)` for a
map `k : E* → E`. Its derivative is symmetric, `b' (dk b) = b (dk b')`
(`TauCeti.apply_fderiv_comm_of_eventually_hasFDerivAt`), and `F` is `Cⁿ⁺¹` where `k` is `Cⁿ`
(`TauCeti.contDiffOn_succ_of_forall_hasFDerivAt`). A smooth such gradient on an open set `W` can be
cut off to a gradient on all of `E*` which agrees with it near a closed subset of `W` and vanishes
outside a closed subset of `W`
(`TauCeti.exists_contDiff_forall_hasFDerivAt_eqOn_of_isClosed`), by cutting off the potential `F`
(`ContDiffOn.exists_contDiff_eventuallyEq_on_isClosed`). Translating the argument of such a
gradient `k = ∇F` gives the gradient of the translate of `F`
(`TauCeti.contDiffOn_and_hasFDerivAt_comp_sub`), and adding a constant `d` to `k` gives the gradient
of `F + (c ↦ c d)` (`HasFDerivAt.add_inclusionInDoubleDual`).
For vectors `b_j ∈ E` and offsets `c_j`, if `f` is Fréchet differentiable at the point
`(y b_j - c_j)_j`, with partial derivatives `a_j` there, then the function
`y ↦ f ((y b_j - c_j)_j)` on `E*` has gradient `∑ⱼ aⱼ bⱼ` at `y`
(`TauCeti.hasFDerivAt_comp_apply_sub`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11 (closed and exact covector fields) and Chapter 17 (the Poincaré
  lemma).
-/

public section

open Set Filter Topology ContinuousAlternatingMap
open ContinuousLinearMap (proj)
open scoped ContDiff

namespace TauCeti

/-- **Covector fields with symmetric derivative have closed one-forms.** If the derivative
of `L : E → E →L[𝕜] F` at `x` is symmetric, `dL(v)(w) = dL(w)(v)`, then the one-form
`ofSubsingletonLIE 0 ∘ L` has exterior derivative zero at `x`. Where `L` is not differentiable, both
derivatives take the value zero. -/
theorem extDeriv_ofSubsingletonLIE_eq_zero {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {L : E → E →L[𝕜] F} {x : E} (hsym : ∀ v w, fderiv 𝕜 L x v w = fderiv 𝕜 L x w v) :
    extDeriv (fun y ↦ ofSubsingletonLIE (0 : Fin 1) (L y)) x = 0 := by
  ext m
  have hm : m = ![m 0, m 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hm, extDeriv_ofSubsingletonLIE_apply_pair]
  simp [hsym]

/-- **A closed one-form whose contraction with the position vector field vanishes is zero.** Let `α`
be a one-form, differentiable with symmetric derivative on an open set `s` that is star-shaped about
`0`. If `α x x = 0` for every `x ∈ s`, then `α = 0` on `s`. -/
theorem eqOn_zero_of_apply_self_eq_zero_of_fderiv_flip_eq {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set E}
    {α : E → E →L[ℝ] V} (hs : IsOpen s) (hstar : StarConvex ℝ 0 s) (hα : DifferentiableOn ℝ α s)
    (hsymm : ∀ x ∈ s, (fderiv ℝ α x).flip = fderiv ℝ α x) (h0 : ∀ x ∈ s, α x x = 0) :
    EqOn α 0 s := by
  intro x hx
  ext v
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ s := fun t ht ↦ by
    simpa using hstar hx (sub_nonneg.2 ht.2) ht.1 (by simp)
  have hat : ∀ y ∈ s, HasFDerivAt α (fderiv ℝ α y) y := fun y hy ↦
    ((hα y hy).differentiableAt (hs.mem_nhds hy)).hasFDerivAt
  -- Differentiating `α y y = 0` and using the symmetry of the derivative.
  have hrad : ∀ y ∈ s, α y v + fderiv ℝ α y y v = 0 := fun y hy ↦ by
    have h1 := (hat y hy).clm_apply_id
    have h2 : HasFDerivAt (fun z ↦ α z z) (0 : E →L[ℝ] V) y :=
      (hasFDerivAt_const (0 : V) y).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hs.mem_nhds hy) h0)
    have h3 := congrArg (fun L : E →L[ℝ] V ↦ L v) (h1.unique h2)
    rw [hsymm y hy] at h3
    simpa using h3
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t • α (t • x) v) 0 t := fun t ht ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ α (t • x)) (fderiv ℝ α (t • x) x) t := by
      simpa [Function.comp_def] using
        (hat _ (hmem t ht)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const x)
    have h2 : HasDerivAt (fun t : ℝ ↦ α (t • x) v) (fderiv ℝ α (t • x) x v) t := by
      simpa using h1.clm_apply (hasDerivAt_const t v)
    refine ((hasDerivAt_id' t).fun_smul h2).congr_deriv ?_
    calc _ = α (t • x) v + fderiv ℝ α (t • x) (t • x) v := by simp [add_comm]
      _ = 0 := hrad _ (hmem t ht)
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (by simp)
  simpa using hconst

variable {ι : Type*} [Fintype ι] {h : (ι → ℝ) → ι → ℝ} {c : ι → ℝ}

/-- **The derivative of a coordinate one-form.** The covector field `∑ⱼ hⱼ dcⱼ` of a map
`h : (ι → ℝ) → (ι → ℝ)` differentiable at `c` has derivative `(v, w) ↦ dh(v) ⬝ w` at `c`. -/
theorem fderiv_sum_smul_proj_apply (hh : DifferentiableAt ℝ h c) (v w : ι → ℝ) :
    fderiv ℝ (fun c ↦ ∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c v w =
      fderiv ℝ h c v ⬝ᵥ w := by
  have hd : HasFDerivAt (fun c' ↦ ∑ j, h c' j • (proj j : (ι → ℝ) →L[ℝ] ℝ))
      (∑ j, (((proj j : (ι → ℝ) →L[ℝ] ℝ).comp (fderiv ℝ h c)).smulRight
        (proj j : (ι → ℝ) →L[ℝ] ℝ))) c :=
    HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_pi'.1 hh.hasFDerivAt j).smul_const (proj j : (ι → ℝ) →L[ℝ] ℝ)
  simp [hd.fderiv, dotProduct]

/-- **Gradient fields have symmetric derivatives.** If `dS = ∑ⱼ hⱼ dcⱼ` near `c` and `h` is
differentiable at `c`, then the derivative of `h` at `c` is symmetric: `dh(v) ⬝ w = dh(w) ⬝ v`,
that is `∂ⱼ hᵢ = ∂ᵢ hⱼ`. This is Mathlib's `second_derivative_symmetric_of_eventually_of_real`
in coordinates. -/
theorem fderiv_dotProduct_comm_of_eventually_hasFDerivAt {S : (ι → ℝ) → ℝ}
    (hh : DifferentiableAt ℝ h c)
    (hS : ∀ᶠ c' in 𝓝 c, HasFDerivAt S (∑ j, h c' j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c')
    (v w : ι → ℝ) :
    fderiv ℝ h c v ⬝ᵥ w = fderiv ℝ h c w ⬝ᵥ v := by
  have hL : DifferentiableAt ℝ (fun c ↦ ∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c :=
    DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_pi.1 hh j).smul_const _
  rw [← fderiv_sum_smul_proj_apply hh, ← fderiv_sum_smul_proj_apply hh]
  exact second_derivative_symmetric_of_eventually_of_real hS hL.hasFDerivAt v w

/-- **The derivative of a gradient on a dual space is symmetric.** If a function `F` on the dual of
`E` has differential `b ↦ b (k c')` at every `c'` near `c`, for a map `k` with values in `E` which
is differentiable at `c`, then `b' (dk b) = b (dk b')` at `c`: both sides are second derivatives of
`F`. -/
theorem apply_fderiv_comm_of_eventually_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ} {c : StrongDual ℝ E}
    (hF : ∀ᶠ c' in 𝓝 c, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c')) c')
    (hk : DifferentiableAt ℝ k c) (b b' : StrongDual ℝ E) :
    b' (fderiv ℝ k c b) = b (fderiv ℝ k c b') := by
  have hk' : HasFDerivAt (fun c ↦ NormedSpace.inclusionInDoubleDual ℝ E (k c))
      ((NormedSpace.inclusionInDoubleDual ℝ E).comp (fderiv ℝ k c)) c :=
    (NormedSpace.inclusionInDoubleDual ℝ E).hasFDerivAt.comp _ hk.hasFDerivAt
  simpa using second_derivative_symmetric_of_eventually_of_real hF hk' b b'

/-- **A function with a `Cⁿ` gradient is `Cⁿ⁺¹`.** If a function `F` on an open set `W` of the dual
of `E` has differential `b ↦ b (k c)` at every `c ∈ W`, for a map `k` with values in `E` which is
`Cⁿ` on `W`, then `F` is `Cⁿ⁺¹` on `W`. In particular `F` is smooth where `k` is. -/
theorem contDiffOn_succ_of_forall_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (StrongDual ℝ E)} (hW : IsOpen W) {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ}
    {n : ℕ∞} (hk : ContDiffOn ℝ n k W)
    (hF : ∀ c ∈ W, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) :
    ContDiffOn ℝ (n + 1) F W :=
  (contDiffOn_succ_iff_fderiv_of_isOpen hW).2
    ⟨fun c hc ↦ (hF c hc).differentiableAt.differentiableWithinAt, by simp,
      ((NormedSpace.inclusionInDoubleDual ℝ E).contDiff.comp_contDiffOn hk).congr
        fun c hc ↦ by rw [(hF c hc).fderiv, Function.comp_apply]⟩

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cutting off a gradient.** Let `F` be a function on an open set `W` of the dual `E*` of a
finite-dimensional space whose differential at `c ∈ W` is `b ↦ b (k c)` for a smooth `k : E* → E`
on `W`, and let `K ⊆ W` be closed. Then there are a smooth `k' : E* → E` and a function `F'` on all
of `E*` with differential `b ↦ b (k' c)` at every `c`, such that `k' = k` on an open neighbourhood
`O` of `K` and `k'` vanishes outside a closed subset `D` of `W`. -/
theorem exists_contDiff_forall_hasFDerivAt_eqOn_of_isClosed {W K : Set (StrongDual ℝ E)}
    (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W) {k : StrongDual ℝ E → E}
    {F : StrongDual ℝ E → ℝ} (hk : ContDiffOn ℝ ∞ k W)
    (hF : ∀ c ∈ W, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) :
    ∃ (k' : StrongDual ℝ E → E) (F' : StrongDual ℝ E → ℝ) (O D : Set (StrongDual ℝ E)),
      IsOpen O ∧ K ⊆ O ∧ IsClosed D ∧ D ⊆ W ∧ ContDiff ℝ ∞ k' ∧
      (∀ c, HasFDerivAt F' (NormedSpace.inclusionInDoubleDual ℝ E (k' c)) c) ∧
      EqOn k' k O ∧ ∀ c ∉ D, k' c = 0 := by
  -- Cut `F` off to a smooth `G`, equal to `F` near `K` and vanishing off `tsupport G ⊆ W`; then
  -- `k'` is the gradient of `G`.
  obtain ⟨G, hG, hGW, -, hGF⟩ :=
    (contDiffOn_succ_of_forall_hasFDerivAt hW hk hF).exists_contDiff_eventuallyEq_on_isClosed
      hK hW hKW
  refine ⟨fun c ↦ (inclusionInDoubleDualEquiv ℝ E).symm (fderiv ℝ G c), G,
    {c | G =ᶠ[𝓝 c] F} ∩ W, tsupport G, isOpen_setOfPred_eventually_nhds.inter hW,
    fun c hc ↦ ⟨hGF c hc, hKW hc⟩, isClosed_tsupport G, hGW,
    (hG.fderiv_right (m := ∞) le_rfl).continuousLinearMap_comp
      ((inclusionInDoubleDualEquiv ℝ E).symm : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E),
    fun c ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [← inclusionInDoubleDualEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact (hG.differentiable (by simp) c).hasFDerivAt
  · dsimp only
    rw [hc.1.fderiv_eq, (hF c hc.2).fderiv, ← inclusionInDoubleDualEquiv_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  · simp [fderiv_of_notMem_tsupport ℝ hc]

end Cutoff

/-- **Translating a gradient.** If `k = ∇F` is smooth on `V`, then `c ↦ k (c - d)` is smooth and
is the gradient of the smooth function `c ↦ F (c - d)` on every set `W` mapped into `V` by
`c ↦ c - d`. -/
theorem contDiffOn_and_hasFDerivAt_comp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V W : Set (StrongDual ℝ E)} {d : StrongDual ℝ E}
    (hWV : MapsTo (fun c ↦ c - d) W V) {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ}
    (hk : ContDiffOn ℝ ∞ k V) (hF : ContDiffOn ℝ ∞ F V)
    (hkF : ∀ c ∈ V, HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) :
    ContDiffOn ℝ ∞ (fun c ↦ k (c - d)) W ∧ ContDiffOn ℝ ∞ (fun c ↦ F (c - d)) W ∧
      ∀ c ∈ W, HasFDerivAt (fun c ↦ F (c - d))
        (NormedSpace.inclusionInDoubleDual ℝ E (k (c - d))) c :=
  ⟨hk.comp (contDiff_id.sub contDiff_const).contDiffOn hWV,
    hF.comp (contDiff_id.sub contDiff_const).contDiffOn hWV,
    fun _ hc ↦ (hasFDerivAt_comp_sub d).2 (hkF _ (hWV hc))⟩

/-- **Shifting a gradient by a constant.** If `k = ∇F` at `c`, then `k + d` is the gradient of
`F + (c ↦ c d)` at `c`. -/
theorem _root_.HasFDerivAt.add_inclusionInDoubleDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : StrongDual ℝ E → E} {F : StrongDual ℝ E → ℝ} {c : StrongDual ℝ E}
    (hF : HasFDerivAt F (NormedSpace.inclusionInDoubleDual ℝ E (k c)) c) (d : E) :
    HasFDerivAt (fun c ↦ F c + NormedSpace.inclusionInDoubleDual ℝ E d c)
      (NormedSpace.inclusionInDoubleDual ℝ E (k c + d)) c := by
  rw [map_add]
  exact hF.add (NormedSpace.inclusionInDoubleDual ℝ E d).hasFDerivAt

/-- **Gradients in affine evaluation coordinates.** Let `b_j` be finitely many vectors of `E` and
`c_j` scalars. If `f` has derivative `∑ⱼ aⱼ dxⱼ` at the point `(y b_j - c_j)_j`, then the function
`y ↦ f ((y b_j - c_j)_j)` on the dual `E*` has gradient `∑ⱼ aⱼ bⱼ` at `y`. -/
theorem hasFDerivAt_comp_apply_sub {𝕜 κ E : Type*} [NontriviallyNormedField 𝕜] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {b : κ → E} {c a : κ → 𝕜} {f : (κ → 𝕜) → 𝕜}
    {y : StrongDual 𝕜 E} (h : HasFDerivAt f (∑ j, a j • (proj j : (κ → 𝕜) →L[𝕜] 𝕜))
      fun j ↦ y (b j) - c j) :
    HasFDerivAt (fun y : StrongDual 𝕜 E ↦ f fun j ↦ y (b j) - c j)
      (NormedSpace.inclusionInDoubleDual 𝕜 E (∑ j, a j • b j)) y := by
  have hL : HasFDerivAt (fun (y : StrongDual 𝕜 E) (j : κ) ↦ y (b j) - c j)
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.apply 𝕜 𝕜 (b j)) y :=
    hasFDerivAt_pi.2 fun j ↦ (ContinuousLinearMap.apply 𝕜 𝕜 (b j)).hasFDerivAt.sub_const _
  refine (h.comp y hL).congr_fderiv ?_
  ext y'
  simp [NormedSpace.dual_def]

end TauCeti

namespace StarConvex

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : Set E} {c₀ : E} {L : E → E →L[ℝ] F} {r : ℕ∞}

/-- **Covector fields closed along a star-convex subset are gradients there.** Let `D` be an open
set, star-convex with respect to `c₀`, let `C ⊆ D` be star-convex with respect to `c₀`, and let
`L : E → E →L[ℝ] F` be `Cʳ` on `D`, `r ≥ 1`, with one-form closed at the points of `C`:
`d(ofSubsingletonLIE 0 ∘ L) = 0` on `C`. Then there is a `Cʳ` function `S` on `D` with `dS = L` at
every point of `C`. The set `C` need not be open, so this also applies to fields that are closed
only on a closed region with boundary, such as the part of a ball in a closed orthant. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero_of_subset
    (hD : StarConvex ℝ c₀ D) (hDo : IsOpen D) {C : Set E} (hC : StarConvex ℝ c₀ C) (hCD : C ⊆ D)
    (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L D)
    (hdL : ∀ c ∈ C, extDeriv (fun y ↦ ofSubsingletonLIE (0 : Fin 1) (L y)) c = 0) :
    ∃ S : E → F, ContDiffOn ℝ r S D ∧ ∀ c ∈ C, HasFDerivAt S (L c) c := by
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)).ne'
  set β := fun y ↦ ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1) (L y)
  have hβ : ContDiffOn ℝ r β D :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).contDiff.comp_contDiffOn hL
  -- The Poincaré homotopy `α = K β` of the one-form of `L` is a `0`-form, that is a function `S`.
  set α := TauCeti.poincareHomotopy c₀ β
  have hα : ContDiffOn ℝ r α D := hD.contDiffOn_poincareHomotopy hDo hβ
  let e := constOfIsEmptyLIE ℝ E F (Fin 0)
  set S : E → F := fun y ↦ e.symm (α y)
  have hS : ContDiffOn ℝ r S D := e.symm.contDiff.comp_contDiffOn hα
  have hαS : α = fun y ↦ constOfIsEmpty ℝ E (Fin 0) (S y) := by
    funext y
    exact (e.apply_symm_apply (α y)).symm
  refine ⟨S, hS, fun c hc ↦ ?_⟩
  -- The homotopy formula `d (K β) + K (d β) = β` at `c`, where `K (d β)` only sees `d β` on the
  -- segment `[c₀, c] ⊆ C`, on which it vanishes.
  have h0 : TauCeti.poincareHomotopy c₀ (extDeriv β) c = 0 := by
    rw [TauCeti.poincareHomotopy_congr (ω₂ := 0) fun y hy ↦ hdL y (hC.segment_subset hc hy),
      TauCeti.poincareHomotopy_zero, Pi.zero_apply]
  have heq : extDeriv α c = β c := by
    simpa [h0] using hD.extDeriv_poincareHomotopy_add_poincareHomotopy_extDeriv hDo
      (hβ.of_le (by exact_mod_cast hr)) (hCD hc)
  rw [hαS, extDeriv_constOfIsEmpty] at heq
  have hder : fderiv ℝ S c = L c :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)).injective heq
  rw [← hder]
  exact ((hS.differentiableOn hr' c (hCD hc)).differentiableAt (hDo.mem_nhds (hCD hc))).hasFDerivAt

/-- **Closed covector fields on star-convex sets are exact.** Let `D` be an open set, star-convex
with respect to `c₀`, and let `L : E → E →L[ℝ] F` be `Cʳ` on `D`, `r ≥ 1`, with closed one-form:
`d(ofSubsingletonLIE 0 ∘ L) = 0` on `D`. Then `L` is the gradient of a `Cʳ⁺¹` function `S` on
`D`: `dS = L`. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero (hD : StarConvex ℝ c₀ D)
    (hDo : IsOpen D) (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L D)
    (hdL : ∀ c ∈ D, extDeriv (fun y ↦ ofSubsingletonLIE (0 : Fin 1) (L y)) c = 0) :
    ∃ S : E → F, ContDiffOn ℝ (r + 1) S D ∧ ∀ c ∈ D, HasFDerivAt S (L c) c := by
  obtain ⟨S, -, hSL⟩ :=
    hD.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero_of_subset hDo hD subset_rfl hr hL
      hdL
  -- `S` is one degree smoother than its derivative `L`.
  exact ⟨S, (contDiffOn_succ_iff_fderiv_of_isOpen hDo).2
    ⟨fun c hcD ↦ (hSL c hcD).differentiableAt.differentiableWithinAt, by simp,
      hL.congr fun c hcD ↦ (hSL c hcD).fderiv⟩, hSL⟩

/-- **Covector fields with symmetric derivative along a star-convex subset are gradients there.**
Let `D` be an open set, star-convex with respect to `c₀`, let `C ⊆ D` be star-convex with respect
to `c₀`, and let `L : E → E →L[ℝ] F` be `Cʳ` on `D`, `r ≥ 1`, with symmetric derivative at the
points of `C`: `dL(v)(w) = dL(w)(v)`. Then there is a `Cʳ` function `S` on `D` with `dS = L` at
every point of `C`. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric_of_subset
    (hD : StarConvex ℝ c₀ D) (hDo : IsOpen D) {C : Set E} (hC : StarConvex ℝ c₀ C) (hCD : C ⊆ D)
    (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L D)
    (hsym : ∀ c ∈ C, ∀ v w, fderiv ℝ L c v w = fderiv ℝ L c w v) :
    ∃ S : E → F, ContDiffOn ℝ r S D ∧ ∀ c ∈ C, HasFDerivAt S (L c) c :=
  hD.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero_of_subset hDo hC hCD hr hL
    fun c hc ↦ TauCeti.extDeriv_ofSubsingletonLIE_eq_zero (hsym c hc)

/-- **Covector fields with symmetric derivative on star-convex sets are gradients.** Let `D` be an
open set, star-convex with respect to `c₀`, and let `L : E → E →L[ℝ] F` be `Cʳ` on `D`, `r ≥ 1`,
with symmetric derivative: `dL(v)(w) = dL(w)(v)` on `D`. Then `L` is the gradient of a `Cʳ⁺¹`
function `S` on `D`: `dS = L`. For convex `D`, the existence of `S` is Mathlib's
`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric (hD : StarConvex ℝ c₀ D)
    (hDo : IsOpen D) (hr : 1 ≤ r) (hL : ContDiffOn ℝ r L D)
    (hsym : ∀ c ∈ D, ∀ v w, fderiv ℝ L c v w = fderiv ℝ L c w v) :
    ∃ S : E → F, ContDiffOn ℝ (r + 1) S D ∧ ∀ c ∈ D, HasFDerivAt S (L c) c := by
  -- The one-form of `L` is closed, since the derivative of `L` is symmetric.
  exact hD.exists_contDiffOn_forall_hasFDerivAt_of_extDeriv_eq_zero hDo hr hL fun c hcD ↦
    TauCeti.extDeriv_ofSubsingletonLIE_eq_zero (hsym c hcD)

end General

variable {ι : Type*} [Fintype ι] {h : (ι → ℝ) → ι → ℝ}

/-- **Closed coordinate one-forms on star-convex sets are exact.** Let `D` be an open set,
star-convex with respect to `c₀`, and let `h : (ι → ℝ) → (ι → ℝ)` be `Cʳ` on `D`, `r ≥ 1`, with
symmetric derivative: `dh(v) ⬝ w = dh(w) ⬝ v` on `D`. Then `h` is the gradient of a `Cʳ⁺¹`
function `S` on `D`: `dS = ∑ⱼ hⱼ dcⱼ`. This is
`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric` in coordinates. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm {D : Set (ι → ℝ)}
    {c₀ : ι → ℝ} (hD : StarConvex ℝ c₀ D) (hDo : IsOpen D) {r : ℕ∞} (hr : 1 ≤ r)
    (hh : ContDiffOn ℝ r h D)
    (hsym : ∀ c ∈ D, ∀ v w, fderiv ℝ h c v ⬝ᵥ w = fderiv ℝ h c w ⬝ᵥ v) :
    ∃ S : (ι → ℝ) → ℝ, ContDiffOn ℝ (r + 1) S D ∧
      ∀ c ∈ D, HasFDerivAt S (∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c := by
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)).ne'
  refine hD.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric
    (L := fun c ↦ ∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) hDo hr
    (ContDiffOn.sum fun j _ ↦ (contDiffOn_pi.1 hh j).smul_const _) fun c hcD v w ↦ ?_
  have hhd := (hh.differentiableOn hr' c hcD).differentiableAt (hDo.mem_nhds hcD)
  rw [TauCeti.fderiv_sum_smul_proj_apply hhd, TauCeti.fderiv_sum_smul_proj_apply hhd,
    hsym c hcD]

/-- **Coordinate one-forms closed along a star-convex subset are gradients there.** Let `D` be an
open set, star-convex with respect to `c₀`, let `C ⊆ D` be star-convex with respect to `c₀`, and
let `h : (ι → ℝ) → (ι → ℝ)` be `Cʳ` on `D`, `r ≥ 1`, with symmetric derivative at the points of
`C`: `dh(v) ⬝ w = dh(w) ⬝ v`. Then there is a `Cʳ` function `S` on `D` with `dS = ∑ⱼ hⱼ dcⱼ` at
every point of `C`. This is
`StarConvex.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric_of_subset` in coordinates. -/
theorem exists_contDiffOn_forall_hasFDerivAt_of_fderiv_dotProduct_comm_of_subset
    {D C : Set (ι → ℝ)} {c₀ : ι → ℝ} (hD : StarConvex ℝ c₀ D) (hDo : IsOpen D)
    (hC : StarConvex ℝ c₀ C) (hCD : C ⊆ D) {r : ℕ∞} (hr : 1 ≤ r) (hh : ContDiffOn ℝ r h D)
    (hsym : ∀ c ∈ C, ∀ v w, fderiv ℝ h c v ⬝ᵥ w = fderiv ℝ h c w ⬝ᵥ v) :
    ∃ S : (ι → ℝ) → ℝ, ContDiffOn ℝ r S D ∧
      ∀ c ∈ C, HasFDerivAt S (∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) c := by
  have hr' : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)).ne'
  refine hD.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric_of_subset
    (L := fun c ↦ ∑ j, h c j • (proj j : (ι → ℝ) →L[ℝ] ℝ)) hDo hC hCD hr
    (ContDiffOn.sum fun j _ ↦ (contDiffOn_pi.1 hh j).smul_const _) fun c hc v w ↦ ?_
  have hhd := (hh.differentiableOn hr' c (hCD hc)).differentiableAt (hDo.mem_nhds (hCD hc))
  rw [TauCeti.fderiv_sum_smul_proj_apply hhd, TauCeti.fderiv_sum_smul_proj_apply hhd,
    hsym c hc]

end StarConvex
