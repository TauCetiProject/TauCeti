/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# The Laplacian of a closed `J`-invariant two-form

Let `V` be a finite-dimensional real inner product space with an orthogonal almost complex
structure `J`, and let `G` be a field of real two-forms on `V` that is closed, `dG = 0`, and
`J`-invariant, `G(J p, J q) = G(p, q)`: a closed real `(1,1)`-form, such as the curvature of a
connection whose self-dual part is a multiple of the Kähler form. Its trace is the function
`tr G = ∑ᵢ G(fᵢ, J fᵢ)`, for any orthonormal basis `f`.

On a Kähler manifold the Kähler identities express the Hodge Laplacian of such a form through its
trace, `Δ G = d d^c (tr G)` up to sign and normalization conventions. On flat `V` with constant `J`
this reads, on the pair `(v, J v)`,

`Δ (G(v, J v)) = (D² tr G(v, v) + D² tr G(J v, J v)) / 2`

for every vector `v`, with `Δ` the Euclidean Laplacian and `D²` the second derivative
(`TauCeti.AlmostComplexStructure.laplacian_apply_eq_of_extDeriv_eq_zero`). The value
`G(v, J v)` is the Hermitian part of `G` on `v`, so this computes the Laplacian of the Hermitian
part of a closed `(1,1)`-form from the second derivatives of a single function, its trace. For the
curvature of Seiberg–Witten solutions at large parameter the curvature equation expresses this trace
through the modulus of the spinor, and the identity gives the differential inequality for the
minimum principle applied to the least eigenvalue of the Hermitian part of the curvature.

The proof is linear algebra on the second derivative `T = D²G(x)`. Closedness gives
`T(u, a)(p, q) - T(u, p)(a, q) + T(u, q)(a, p) = 0`, `J`-invariance passes to `T`, and the
symmetry of second derivatives gives `T(u, a) = T(a, u)`. Moving `J` across the sum over an
orthonormal basis, `∑ᵢ β(J fᵢ, fᵢ) = -∑ᵢ β(fᵢ, J fᵢ)` for every bilinear form `β`
(`TauCeti.AlmostComplexStructure.sum_apply_apply_left_eq_neg`), these turn the divergence of each
first derivative into a derivative of the trace.

## Main results

* `TauCeti.AlmostComplexStructure.sum_apply_apply_left_eq_neg`: for orthogonal `J`, an
  orthonormal basis `f` and a bilinear form `β`, `∑ᵢ β(J fᵢ, fᵢ) = -∑ᵢ β(fᵢ, J fᵢ)`.
* `TauCeti.AlmostComplexStructure.laplacian_apply_eq_of_extDeriv_eq_zero`: the Laplacian of
  `G(v, J v)` for a closed `J`-invariant two-form `G`, `C²` at the point.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §7 (the
  Kähler identities).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3.
-/

public section

open InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (J : AlmostComplexStructure V)

/-- **Moving an orthogonal `J` across a trace.** For an almost complex structure `J` preserving
the inner product, a bilinear form `β` and an orthonormal basis `f`,
`∑ᵢ β(J fᵢ, fᵢ) = -∑ᵢ β(fᵢ, J fᵢ)`, since `J` is skew-adjoint. -/
theorem sum_apply_apply_left_eq_neg (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (β : LinearMap.BilinForm ℝ V) {ι : Type*} [Fintype ι] (f : OrthonormalBasis ι ℝ V) :
    ∑ i, β (J (f i)) (f i) = -∑ i, β (f i) (J (f i)) := by
  have hskew (u w : V) : ⟪u, J w⟫ = -⟪J u, w⟫ := by
    have h := hJ u (J w)
    rw [J.apply_apply, inner_neg_right] at h
    linarith
  have h₁ (i : ι) : β (J (f i)) (f i) = ∑ j, ⟪f j, J (f i)⟫ * β (f j) (f i) := by
    conv_lhs => rw [← f.sum_repr' (J (f i))]
    simp
  have h₂ (j : ι) : β (f j) (J (f j)) = ∑ i, ⟪f i, J (f j)⟫ * β (f j) (f i) := by
    conv_lhs => rw [← f.sum_repr' (J (f j))]
    simp
  calc ∑ i, β (J (f i)) (f i) = ∑ i, ∑ j, -(⟪f i, J (f j)⟫ * β (f j) (f i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h₁]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hskew, real_inner_comm (f i) (J (f j)), neg_mul]
    _ = -∑ j, β (f j) (J (f j)) := by
        rw [Finset.sum_comm]
        simp [h₂, Finset.sum_neg_distrib]

/-- The divergence of the derivative `S` of a closed `J`-invariant two-form is a derivative of its
trace: if `S a (p, q) - S p (a, q) + S q (a, p) = 0` and `S a (J p, J q) = S a (p, q)`, then
`∑ᵢ S w (fᵢ, J fᵢ) = 2 ∑ᵢ S fᵢ (fᵢ, J w)`. -/
private theorem sum_apply_eq_two_mul_sum (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (S : V →L[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ)
    (hS : ∀ a p q, S a ![p, q] - S p ![a, q] + S q ![a, p] = 0)
    (hSJ : ∀ a p q, S a ![J p, J q] = S a ![p, q]) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (w : V) :
    ∑ i, S w ![f i, J (f i)] = 2 * ∑ i, S (f i) ![f i, J w] := by
  let β : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ (fun p q ↦ S p ![w, q])
    (fun p p' q ↦ by simp) (fun c p q ↦ by simp)
    (fun p q q' ↦ (S p).apply_vecCons_add_right w q q')
    (fun c p q ↦ (S p).apply_vecCons_smul_right c w q)
  have hswap := J.sum_apply_apply_left_eq_neg hJ β f
  simp only [β, LinearMap.mk₂_apply] at hswap
  have hcl (i : ι) : S w ![f i, J (f i)] = S (f i) ![w, J (f i)] - S (J (f i)) ![w, f i] := by
    linear_combination hS w (f i) (J (f i))
  have hrot (i : ι) : S (f i) ![w, J (f i)] = S (f i) ![f i, J w] := by
    rw [← hSJ (f i) w (J (f i)), J.apply_apply, (S (f i)).apply_vecCons_neg_right,
      (S (f i)).apply_vecCons_swap, neg_neg]
  simp only [hcl, Finset.sum_sub_distrib, hswap, ← hrot]
  ring

variable {J}

/-- The second derivative of a field of two-forms read through a fixed linear functional. -/
private theorem iteratedFDeriv_two_comp_apply {G : V → V [⋀^Fin 2]→L[ℝ] ℝ} {x : V}
    (hG : ContDiffAt ℝ 2 G x) (L : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ) (u u' : V) :
    iteratedFDeriv ℝ 2 (fun y ↦ L (G y)) x ![u, u'] = L (fderiv ℝ (fderiv ℝ G) x u u') := by
  have h := L.iteratedFDeriv_comp_left hG (i := 2) le_rfl
  simp only [Function.comp_def] at h
  simp [h, iteratedFDeriv_two_apply]

/-- Evaluation of two-forms at a pair of vectors, as a continuous linear functional. -/
private noncomputable def evalPair (p q : V) : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ V) ℝ ![p, q]).comp
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)

private theorem evalPair_apply (p q : V) (ω : V [⋀^Fin 2]→L[ℝ] ℝ) :
    evalPair p q ω = ω ![p, q] :=
  (rfl)

/-- If a two-form field `G`, `C²` at `x`, is closed near `x`, then so is each directional
derivative of its derivative at `x`: `D²G(u, a)(p, q) - D²G(u, p)(a, q) + D²G(u, q)(a, p) = 0`. -/
private theorem fderiv_fderiv_apply_sub_add_eq_zero {G : V → V [⋀^Fin 2]→L[ℝ] ℝ} {x : V}
    (hG : ContDiffAt ℝ 2 G x) (hdG : ∀ᶠ y in 𝓝 x, extDeriv G y = 0) (u a p q : V) :
    fderiv ℝ (fderiv ℝ G) x u a ![p, q] - fderiv ℝ (fderiv ℝ G) x u p ![a, q] +
      fderiv ℝ (fderiv ℝ G) x u q ![a, p] = 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have H (a : V) (m : Fin 2 → V) :=
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).continuousAlternatingMap_apply_const m
  have hev : (fun y ↦ fderiv ℝ G y a ![p, q] - fderiv ℝ G y p ![a, q] +
      fderiv ℝ G y q ![a, p]) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hdG.mono fun y hy ↦ by
      dsimp only
      rw [← extDeriv_apply_triple, hy]
      rfl
  have h := congrArg (· u) ((((H a ![p, q]).sub (H p ![a, q])).add (H q ![a, p])).unique
    ((hasFDerivAt_const 0 x).congr_of_eventuallyEq hev))
  simpa using h

/-- If a two-form field `G`, `C²` at `x`, is `J`-invariant near `x`, then so is each second
derivative of `G` at `x`. -/
private theorem fderiv_fderiv_apply_apply_apply_eq {G : V → V [⋀^Fin 2]→L[ℝ] ℝ} {x : V}
    (hG : ContDiffAt ℝ 2 G x) (hGJ : ∀ᶠ y in 𝓝 x, ∀ p q, G y ![J p, J q] = G y ![p, q])
    (u a p q : V) :
    fderiv ℝ (fderiv ℝ G) x u a ![J p, J q] = fderiv ℝ (fderiv ℝ G) x u a ![p, q] := by
  have hG₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y :=
    (hG.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have H (m : Fin 2 → V) :=
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).continuousAlternatingMap_apply_const m
  have hev : (fun y ↦ fderiv ℝ G y a ![J p, J q]) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ G y a ![p, q] :=
    (hG₁.and hGJ.eventually_nhds).mono fun y ⟨hy, hJy⟩ ↦ by
      dsimp only
      rw [← fderiv_continuousAlternatingMap_apply_const_apply hy,
        ← fderiv_continuousAlternatingMap_apply_const_apply hy]
      have hJz : (fun z ↦ G z ![J p, J q]) =ᶠ[𝓝 y] fun z ↦ G z ![p, q] :=
        hJy.mono fun z hz ↦ hz p q
      rw [hJz.fderiv_eq]
  have h := congrArg (· u) ((H ![J p, J q]).unique ((H ![p, q]).congr_of_eventuallyEq hev))
  simpa using h

variable [FiniteDimensional ℝ V]

/-- **The Laplacian of the Hermitian part of a closed `(1,1)`-form.** Let `J` be an almost complex
structure preserving the inner product, and let `G` be a field of two-forms, `C²` at `x`, closed
and `J`-invariant near `x`. Then, for every vector `v` and every orthonormal basis `f`, with the
trace `tr G = ∑ᵢ G(fᵢ, J fᵢ)`,

`Δ (G(v, J v)) = (D² tr G(v, v) + D² tr G(J v, J v)) / 2`

at `x`. This is the flat form of the Kähler identity for closed `(1,1)`-forms. -/
theorem laplacian_apply_eq_of_extDeriv_eq_zero (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    {G : V → V [⋀^Fin 2]→L[ℝ] ℝ} {x : V} (hG : ContDiffAt ℝ 2 G x)
    (hdG : ∀ᶠ y in 𝓝 x, extDeriv G y = 0)
    (hGJ : ∀ᶠ y in 𝓝 x, ∀ p q, G y ![J p, J q] = G y ![p, q])
    {ι : Type*} [Fintype ι] (f : OrthonormalBasis ι ℝ V) (v : V) :
    Δ (fun y ↦ G y ![v, J v]) x =
      (fderiv ℝ (fderiv ℝ fun y ↦ ∑ i, G y ![f i, J (f i)]) x v v +
        fderiv ℝ (fderiv ℝ fun y ↦ ∑ i, G y ![f i, J (f i)]) x (J v) (J v)) / 2 := by
  set T := fderiv ℝ (fderiv ℝ G) x
  have hTc := fderiv_fderiv_apply_sub_add_eq_zero hG hdG
  have hTJ := fderiv_fderiv_apply_apply_apply_eq hG hGJ
  have hsymm (u a : V) : T u a = T a u := hG.isSymmSndFDerivAt (by simp) u a
  -- The second derivatives of `G(v, J v)` and of the trace.
  have hLap : Δ (fun y ↦ G y ![v, J v]) x = ∑ k, T (f k) (f k) ![v, J v] := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ f]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa only [evalPair_apply] using iteratedFDeriv_two_comp_apply hG (evalPair v (J v)) _ _
  have htr (u : V) : fderiv ℝ (fderiv ℝ fun y ↦ ∑ i, G y ![f i, J (f i)]) x u u =
      ∑ i, T u u ![f i, J (f i)] := by
    have h := iteratedFDeriv_two_comp_apply hG (∑ i, evalPair (f i) (J (f i))) u u
    simp only [_root_.sum_apply, evalPair_apply, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact h
  -- The divergence of each `T u` is a derivative of the trace.
  have hdiv (u w : V) := sum_apply_eq_two_mul_sum J hJ (T u) (hTc u) (hTJ u) f w
  have hk (k : ι) : T (f k) (f k) ![v, J v] =
      T v (f k) ![f k, J v] - T (J v) (f k) ![f k, v] := by
    rw [hsymm v (f k), hsymm (J v) (f k)]
    linear_combination hTc (f k) (f k) v (J v)
  have h₁ := hdiv v v
  have e₁ : J (J (J v)) = -J v := J.apply_apply (J v)
  have e₂ : J (J (J (J v))) = v := by rw [J.apply_apply (J (J v)), J.apply_apply v, neg_neg]
  have h₂ := hdiv (J v) (J (J (J v)))
  rw [e₂, e₁] at h₂
  simp only [map_neg, ContinuousAlternatingMap.neg_apply, Finset.sum_neg_distrib] at h₂
  rw [hLap, htr, htr, Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_sub_distrib]
  linear_combination (-1 / 2 : ℝ) * h₁ + (1 / 2 : ℝ) * h₂

end TauCeti.AlmostComplexStructure
