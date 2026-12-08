/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-!
# Smooth functions of squares, and smooth functions invariant under a torus

A smooth function `f (p, x)` of a parameter `p` and a real variable `x` which is even in `x` is a
smooth function of `(p, x²)`: there is a `C^∞` function `g` with `g (p, x²) = f (p, x)`
(`ContDiff.exists_contDiff_apply_sq_eq`). This is Whitney's theorem on smooth even functions, with
smooth dependence on parameters. Unlike the finite-order version
`Function.Even.exists_contDiff_apply_sq_eq`, which loses half of the derivatives, nothing is lost
in the smooth category.

Applying it to one coordinate after the other, a smooth function `h (p, x)` of `x : ι → ℝ`,
for a finite type `ι`, which depends only on the absolute values `|x i|`, is a smooth function
of `(p, (x i ^ 2)ᵢ)` (`ContDiff.exists_contDiff_apply_pi_sq_eq`). A function on `ι → ℂ` invariant
under the standard action of the torus `ι → Circle`, `(c • z) i = c i * z i`, restricts to such
a function on the real points. This gives **Schwarz's theorem for the standard torus action**: a
smooth function `f (p, z)` invariant under the torus in `z` is a smooth function of
`(p, (‖z i‖ ^ 2)ᵢ)` (`ContDiff.exists_contDiff_apply_norm_sq_eq`). Up to the factor `1 / 2`, the
functions `‖z i‖ ^ 2` are the components of the moment map of the standard torus action on
`ι → ℂ`, so a torus-invariant smooth function on the local model `(ι → ℂ) × P` of a toric
manifold near a face of its moment polytope is a smooth function of the moment map and the
parameters. This is the smoothness needed to write an equivariant symplectomorphism of such a local
model which preserves the moment map as a moment twist by the gradient of a smooth function of the
moment map, also at the points with nontrivial stabilizers.

## Proof

For `t > 0` put `G (p, t) = f (p, √t)`. Write `∂ₓ f (p, x) = x • D (p, x)` by Hadamard division
(`ContDiff.exists_contDiff_sub_eq_smul`), which applies since `∂ₓ f` is odd in `x`; then `D` is
smooth and even. For `t > 0` the chain rule gives

`∂ₜ G (p, t) = D (p, √t) / 2` and `∂ₚ G (p, t) = (∂ₚ f) (p, √t)`.

Both right-hand sides are of the same form as `G`, for the smooth even functions `D / 2` and
`∂ₚ f`, so they are continuous up to `t = 0`, and Mathlib's
`hasFDerivWithinAt_closure_of_tendsto_fderiv` makes them the derivative of `G` within the closed
half-space `t ≥ 0`. By induction on `n`, with the target space varying, `G` is `C^n` on the closed
half-space for every `n`. Seeley's extension
(`TauCeti.HalfSpaceExtension.exists_contDiff_eqOn_Ici_prod`) extends it to a smooth function on the
whole space, and `G (p, x²) = f (p, |x|) = f (p, x)`.

In several variables, after the coordinates of a finite set `s` have been squared, the next
coordinate `i` is squared by the one-variable theorem, applied to the even part in `x i` of the
function obtained so far, with all other coordinates as parameters.

## Main results

* `ContDiff.exists_contDiff_apply_sq_eq`: a smooth function even in the real variable is a smooth
  function of the square of that variable, with smooth dependence on a parameter.
* `ContDiff.exists_contDiff_apply_pi_sq_eq`: a smooth function of finitely many real variables
  depending only on their absolute values is a smooth function of their squares.
* `ContDiff.exists_contDiff_apply_norm_sq_eq`: a smooth function on `ι → ℂ` invariant under the
  standard torus is a smooth function of the squared norms of the coordinates.

## References

* H. Whitney, *Differentiable even functions*, Duke Math. J. **10** (1943), 159–160.
* G. W. Schwarz, *Smooth functions invariant under the action of a compact Lie group*, Topology
  **14** (1975), 63–68.
* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France **116** (1988), 315–339 (smooth invariant functions on the local models of toric
  manifolds).
-/

public section

open Set Filter Topology Real
open scoped ContDiff

universe u v w

namespace TauCeti

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-! ### Derivatives of an even function -/

section Even

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P × ℝ → G}

/-- The derivative of a function even in its real variable, read at `(p, x)`, is the derivative at
`(p, -x)` composed with the reflection `(v, t) ↦ (v, -t)`. -/
private theorem fderiv_apply_eq_fderiv_neg_apply (hf : Differentiable ℝ f)
    (heven : ∀ p x, f (p, -x) = f (p, x)) (p : P) (x : ℝ) (v : P) (t : ℝ) :
    fderiv ℝ f (p, x) (v, t) = fderiv ℝ f (p, -x) (v, -t) := by
  set R : P × ℝ →L[ℝ] P × ℝ := (ContinuousLinearMap.id ℝ P).prodMap (-ContinuousLinearMap.id ℝ ℝ)
  have hR : f ∘ R = f := funext fun ⟨q, y⟩ ↦ by simpa [R] using heven q y
  have h := (hf (R (p, x))).hasFDerivAt.comp (p, x) R.hasFDerivAt
  rw [hR] at h
  rw [h.fderiv]
  simp [R]

/-- The derivative in the parameter of a function even in its real variable is even. -/
private theorem fderiv_apply_inl_neg (hf : Differentiable ℝ f)
    (heven : ∀ p x, f (p, -x) = f (p, x)) (p : P) (x : ℝ) (v : P) :
    fderiv ℝ f (p, -x) (v, 0) = fderiv ℝ f (p, x) (v, 0) := by
  simpa using (fderiv_apply_eq_fderiv_neg_apply hf heven p x v 0).symm

/-- The derivative in the real variable of a function even in that variable is odd. -/
private theorem fderiv_apply_inr_neg (hf : Differentiable ℝ f)
    (heven : ∀ p x, f (p, -x) = f (p, x)) (p : P) (x : ℝ) :
    fderiv ℝ f (p, -x) (0, 1) = -fderiv ℝ f (p, x) (0, 1) := by
  rw [fderiv_apply_eq_fderiv_neg_apply hf heven p x 0 1, ← map_neg]
  simp

/-- **Hadamard division of the odd derivative.** For a smooth function even in its real variable,
`∂ₓ f (p, x) = x • D (p, x)` with `D` smooth and even in `x`. -/
private theorem exists_contDiff_fderiv_apply_eq_smul [CompleteSpace G] (hf : ContDiff ℝ ∞ f)
    (heven : ∀ p x, f (p, -x) = f (p, x)) :
    ∃ D : P × ℝ → G, ContDiff ℝ ∞ D ∧ (∀ p x, D (p, -x) = D (p, x)) ∧
      ∀ p x, fderiv ℝ f (p, x) (0, 1) = x • D (p, x) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hΦ : ContDiff ℝ ∞ fun q : P × ℝ ↦ fderiv ℝ f q (0, 1) :=
    (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  obtain ⟨D, hD, hdiv⟩ := ContDiff.exists_contDiff_sub_eq_smul (k := ⊤)
    (Φ := fun q : P × ℝ ↦ fderiv ℝ f q (0, 1)) (by simpa using hΦ)
  -- The odd function `∂ₓ f (p, ·)` vanishes at `0`.
  have h0 : ∀ p, fderiv ℝ f (p, 0) (0, 1) = 0 := fun p ↦ by
    have h := fderiv_apply_inr_neg hdiff heven p 0
    rw [neg_zero] at h
    have h2 : (2 : ℝ) • fderiv ℝ f (p, 0) (0, 1) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hD' : ∀ p x, fderiv ℝ f (p, x) (0, 1) = x • D (p, x) := fun p x ↦ by
    simpa [h0] using hdiv p x
  refine ⟨D, hD, fun p x ↦ ?_, hD'⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine smul_right_injective G (neg_ne_zero.2 hx) ?_
    simp only
    rw [← hD', fderiv_apply_inr_neg hdiff heven, hD', neg_smul]

end Even

/-! ### Composition with the square root on the closed half-space -/

section Sqrt

/-- The open half-space `t > 0` of `P × ℝ` is convex. -/
private theorem convex_univ_prod_Ioi : Convex ℝ (univ ×ˢ Ioi (0 : ℝ) : Set (P × ℝ)) :=
  convex_univ.prod (convex_Ioi 0)

omit [NormedSpace ℝ P] in
/-- The closure of the open half-space `t > 0` is the closed half-space `t ≥ 0`. -/
private theorem closure_univ_prod_Ioi :
    closure (univ ×ˢ Ioi (0 : ℝ) : Set (P × ℝ)) = univ ×ˢ Ici 0 := by
  rw [closure_prod_eq, closure_univ, closure_Ioi]

private theorem uniqueDiffOn_univ_prod_Ici :
    UniqueDiffOn ℝ (univ ×ˢ Ici (0 : ℝ) : Set (P × ℝ)) := by
  refine uniqueDiffOn_convex (convex_univ.prod (convex_Ici 0)) ⟨(0, 1), ?_⟩
  rw [interior_prod_eq, interior_univ, interior_Ici]
  exact ⟨mem_univ _, one_pos⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P × ℝ → G}

/-- The candidate derivative of `(p, t) ↦ f (p, √t)`: the derivative in the parameter is that of
`f` at `(p, √t)`, and the derivative in `t` is `D (p, √t) / 2`. -/
private noncomputable def sqrtDeriv (f : P × ℝ → G) (D : P × ℝ → G) (q : P × ℝ) :
    P × ℝ →L[ℝ] G :=
  ((fderiv ℝ f (q.1, √q.2)).comp (ContinuousLinearMap.inl ℝ P ℝ)).comp
      (ContinuousLinearMap.fst ℝ P ℝ) +
    (ContinuousLinearMap.snd ℝ P ℝ).smulRight ((2 : ℝ)⁻¹ • D (q.1, √q.2))

/-- On the open half-space, `(p, t) ↦ f (p, √t)` has the derivative `sqrtDeriv f D`. -/
private theorem hasFDerivAt_sqrt (hf : Differentiable ℝ f) {D : P × ℝ → G}
    (hD : ∀ p x, fderiv ℝ f (p, x) (0, 1) = x • D (p, x)) {q : P × ℝ} (hq : 0 < q.2) :
    HasFDerivAt (fun q : P × ℝ ↦ f (q.1, √q.2)) (sqrtDeriv f D q) q := by
  obtain ⟨p, s⟩ := q
  have hs : √s ≠ 0 := (sqrt_pos.2 hq).ne'
  have hsq : HasFDerivAt (fun q : P × ℝ ↦ √q.2) ((1 / (2 * √s)) • ContinuousLinearMap.snd ℝ P ℝ)
      (p, s) := (hasDerivAt_sqrt hq.ne').comp_hasFDerivAt (p, s) hasFDerivAt_snd
  have h := (hf (p, √s)).hasFDerivAt.comp (p, s) (hasFDerivAt_fst.prodMk hsq)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ ?_)
  have hvt : ((v, (1 / (2 * √s)) • t) : P × ℝ) = (v, 0) + ((1 / (2 * √s)) * t) • (0, 1) := by
    simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.coe_snd']
  rw [hvt, map_add, map_smul, hD, smul_smul, sqrtDeriv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', smul_smul]
  congr 2
  field_simp

/-- Within the closed half-space, `(p, t) ↦ f (p, √t)` has the derivative `sqrtDeriv f D`, also
at the boundary points `t = 0`. -/
private theorem hasFDerivWithinAt_sqrt (hf : ContDiff ℝ ∞ f) {D : P × ℝ → G} (hDc : Continuous D)
    (hD : ∀ p x, fderiv ℝ f (p, x) (0, 1) = x • D (p, x)) (q : P × ℝ) :
    HasFDerivWithinAt (fun q : P × ℝ ↦ f (q.1, √q.2)) (sqrtDeriv f D q) (univ ×ˢ Ici 0) q := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hcont : Continuous (sqrtDeriv f D) := by
    have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    unfold sqrtDeriv
    fun_prop
  have hopen : IsOpen (univ ×ˢ Ioi (0 : ℝ) : Set (P × ℝ)) := isOpen_univ.prod isOpen_Ioi
  rw [← closure_univ_prod_Ioi]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy ↦ (hasFDerivAt_sqrt hdiff hD hy.2).differentiableAt.differentiableWithinAt)
    convex_univ_prod_Ioi hopen
    (fun y _ ↦ (hf.continuous.comp (by fun_prop)).continuousWithinAt) ?_
  refine ((hcont.tendsto q).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((hasFDerivAt_sqrt hdiff hD hy.2).fderiv).symm

/-- `(p, t) ↦ f (p, √t)` is `C^n` on the closed half-space `t ≥ 0`, for every smooth `f` even in
its real variable. The target space varies in the induction: the derivative in the parameter
takes values in `P →L[ℝ] G`, so the statement is made for targets in the universe of that space. -/
private theorem contDiffOn_sqrt_aux (n : ℕ) :
    ∀ {G : Type max u v} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {f : P × ℝ → G}, ContDiff ℝ ∞ f → (∀ p x, f (p, -x) = f (p, x)) →
      ContDiffOn ℝ n (fun q : P × ℝ ↦ f (q.1, √q.2)) (univ ×ˢ Ici 0) := by
  induction n with
  | zero =>
    intro G _ _ _ f hf _
    exact contDiffOn_zero.2 (hf.continuous.comp (by fun_prop)).continuousOn
  | succ n ih =>
    intro G _ _ _ f hf heven
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    obtain ⟨D, hD, hDeven, hDdiv⟩ := exists_contDiff_fderiv_apply_eq_smul hf heven
    have hderiv : ∀ q ∈ (univ ×ˢ Ici (0 : ℝ) : Set (P × ℝ)),
        HasFDerivWithinAt (fun q : P × ℝ ↦ f (q.1, √q.2)) (sqrtDeriv f D q) (univ ×ˢ Ici 0) q :=
      fun q _ ↦ hasFDerivWithinAt_sqrt hf hD.continuous hDdiv q
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin uniqueDiffOn_univ_prod_Ici]
    refine ⟨fun q hq ↦ (hderiv q hq).differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun q hq ↦
      (hderiv q hq).fderivWithin (uniqueDiffOn_univ_prod_Ici q hq)
    -- Both pieces of `sqrtDeriv f D` are again of the form `(p, t) ↦ g (p, √t)`.
    have hP : ContDiffOn ℝ n
        (fun q : P × ℝ ↦ (fderiv ℝ f (q.1, √q.2)).comp (ContinuousLinearMap.inl ℝ P ℝ))
        (univ ×ˢ Ici 0) :=
      ih (G := P →L[ℝ] G) (f := fun q ↦ (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ P ℝ))
        ((hf.fderiv_right (m := ∞) le_rfl).clm_comp contDiff_const)
        fun p x ↦ ContinuousLinearMap.ext fun v ↦ fderiv_apply_inl_neg hdiff heven p x v
    have hX : ContDiffOn ℝ n (fun q : P × ℝ ↦ (2 : ℝ)⁻¹ • D (q.1, √q.2)) (univ ×ˢ Ici 0) :=
      ih (f := fun q ↦ (2 : ℝ)⁻¹ • D q) (hD.const_smul _) fun p x ↦ by rw [hDeven]
    exact (hP.clm_comp contDiffOn_const).add (contDiffOn_const.smulRight hX)

/-- `(p, t) ↦ f (p, √t)` is smooth on the closed half-space `t ≥ 0`, for every smooth `f` even in
its real variable. -/
private theorem contDiffOn_sqrt {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : P × ℝ → F} (hf : ContDiff ℝ ∞ f)
    (heven : ∀ p x, f (p, -x) = f (p, x)) :
    ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ f (q.1, √q.2)) (univ ×ˢ Ici 0) := by
  -- Run the induction for the copy of `f` in `ULift.{u} F`, which lives in the universe of the
  -- derivatives in the parameter.
  set e : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have h := contDiffOn_infty.2 fun n ↦ contDiffOn_sqrt_aux.{u, v} n (G := ULift.{u} F)
    (f := e.symm ∘ f) (e.symm.contDiff.comp hf) fun p x ↦ by simp [heven]
  simpa [Function.comp_def] using e.contDiff.comp_contDiffOn h

end Sqrt

end TauCeti

/-! ### Smooth functions of squares -/

open TauCeti

variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Whitney's theorem on smooth even functions, with parameters.** A smooth function `f (p, x)`
which is even in the real variable `x` is a smooth function of `(p, x²)`. -/
theorem ContDiff.exists_contDiff_apply_sq_eq {f : P × ℝ → F} (hf : ContDiff ℝ ∞ f)
    (heven : ∀ p x, f (p, -x) = f (p, x)) :
    ∃ g : P × ℝ → F, ContDiff ℝ ∞ g ∧ ∀ p x, g (p, x ^ 2) = f (p, x) := by
  -- Extend `(t, p) ↦ f (p, √t)` from the closed half-space `t ≥ 0` by Seeley's extension.
  have hon : ContDiffOn ℝ ∞ (fun w : ℝ × P ↦ f (w.2, √w.1)) (Ici 0 ×ˢ univ) :=
    (contDiffOn_sqrt hf heven).comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun w hw ↦ ⟨mem_univ _, hw.1⟩
  obtain ⟨g₀, hg₀, hg₀eq⟩ := HalfSpaceExtension.exists_contDiff_eqOn_Ici_prod (n := ⊤) hon
  refine ⟨fun q ↦ g₀ (q.2, q.1), hg₀.comp (contDiff_snd.prodMk contDiff_fst), fun p x ↦ ?_⟩
  have hx : (x ^ 2, p) ∈ (Ici 0 ×ˢ univ : Set (ℝ × P)) := ⟨sq_nonneg x, mem_univ p⟩
  simp only [hg₀eq hx, sqrt_sq_eq_abs]
  rcases abs_choice x with h | h <;> simp [h, heven]

/-- Squaring one coordinate: for a smooth `g (p, y)` and a coordinate `i`, the even part of `g` in
`y i` is a smooth function of `(p, y)` with `y i` replaced by its square. -/
private theorem exists_contDiff_apply_update_sq_eq {ι : Type w} [Fintype ι] [DecidableEq ι]
    {g : P × (ι → ℝ) → F} (hg : ContDiff ℝ ∞ g) (i : ι) :
    ∃ g' : P × (ι → ℝ) → F, ContDiff ℝ ∞ g' ∧ ∀ p y t,
      g' (p, Function.update y i (t ^ 2)) =
        (2 : ℝ)⁻¹ • (g (p, Function.update y i t) + g (p, Function.update y i (-t))) := by
  have hupd : ContDiff ℝ ∞ fun r : (P × (ι → ℝ)) × ℝ ↦ Function.update r.1.2 i r.2 :=
    contDiff_pi.2 fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simpa using contDiff_snd
      · simp only [Function.update_apply, hj, ite_false]
        fun_prop
  -- The even part of `g` in the coordinate `i`, with all coordinates as parameters.
  set e : (P × (ι → ℝ)) × ℝ → F := fun r ↦ (2 : ℝ)⁻¹ •
    (g (r.1.1, Function.update r.1.2 i r.2) + g (r.1.1, Function.update r.1.2 i (-r.2)))
  have he : ContDiff ℝ ∞ e := by
    refine ContDiff.const_smul _ (ContDiff.add ?_ ?_)
    · exact hg.comp ((contDiff_fst.comp contDiff_fst).prodMk hupd)
    · exact hg.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (hupd.comp (contDiff_fst.prodMk contDiff_snd.neg)))
  obtain ⟨g', hg', hg'e⟩ := he.exists_contDiff_apply_sq_eq fun r t ↦ by
    simp only [e, neg_neg, add_comm]
  refine ⟨fun q ↦ g' (q, q.2 i), hg'.comp (contDiff_id.prodMk (by fun_prop)), fun p y t ↦ ?_⟩
  simp [hg'e, e]

/-- **Smooth functions of finitely many squares, with parameters.** A smooth function `h (p, x)`
of finitely many real variables `x : ι → ℝ` which only depends on their absolute values `|x i|`
is a smooth function of `(p, (x i ^ 2)ᵢ)`. -/
theorem ContDiff.exists_contDiff_apply_pi_sq_eq {ι : Type w} [Fintype ι] {h : P × (ι → ℝ) → F}
    (hh : ContDiff ℝ ∞ h) (habs : ∀ p x y, (∀ i, |x i| = |y i|) → h (p, x) = h (p, y)) :
    ∃ g : P × (ι → ℝ) → F, ContDiff ℝ ∞ g ∧ ∀ p x, g (p, fun i ↦ x i ^ 2) = h (p, x) := by
  classical
  -- Square the coordinates of a finite set `s` one at a time: `sq s x` squares exactly those.
  let sq (s : Finset ι) (x : ι → ℝ) : ι → ℝ := fun i ↦ if i ∈ s then x i ^ 2 else x i
  suffices H : ∀ s : Finset ι, ∃ g : P × (ι → ℝ) → F, ContDiff ℝ ∞ g ∧
      ∀ p x, g (p, sq s x) = h (p, x) by
    obtain ⟨g, hg, hgh⟩ := H Finset.univ
    exact ⟨g, hg, fun p x ↦ by simpa [sq] using hgh p x⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨h, hh, fun p x ↦ by simp [sq]⟩
  | insert i s hi ih =>
    obtain ⟨g, hg, hgh⟩ := ih
    obtain ⟨g', hg', hg'g⟩ := exists_contDiff_apply_update_sq_eq hg i
    refine ⟨g', hg', fun p x ↦ ?_⟩
    -- Squaring the coordinate `i` of `sq s x`, and undoing it in `x` or in its reflection.
    have h₀ : sq (insert i s) x = Function.update (sq s x) i (x i ^ 2) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [sq]
      · simp [sq, hj]
    have h₁ : Function.update (sq s x) i (x i) = sq s x := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [sq, hi]
      · simp [hj]
    have h₂ : Function.update (sq s x) i (-x i) = sq s (Function.update x i (-x i)) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [sq, hi]
      · simp [sq, hj]
    rw [h₀, hg'g, h₁, h₂, hgh, hgh, habs p (Function.update x i (-x i)) x fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]]
    module

/-- **Schwarz's theorem for the standard torus action, with parameters.** A smooth function
`f (p, z)` of finitely many complex variables `z : ι → ℂ` which is invariant under the torus
`ι → Circle`, acting by `(c • z) i = c i * z i`, is a smooth function of
`(p, (‖z i‖ ^ 2)ᵢ)`. -/
theorem ContDiff.exists_contDiff_apply_norm_sq_eq {ι : Type w} [Fintype ι]
    {f : P × (ι → ℂ) → F} (hf : ContDiff ℝ ∞ f)
    (hinv : ∀ p (c : ι → Circle) z, f (p, c • z) = f (p, z)) :
    ∃ g : P × (ι → ℝ) → F, ContDiff ℝ ∞ g ∧ ∀ p z, g (p, fun i ↦ ‖z i‖ ^ 2) = f (p, z) := by
  -- The restriction of `f` to the real points depends only on the absolute values.
  set h : P × (ι → ℝ) → F := fun q ↦ f (q.1, fun i ↦ (q.2 i : ℂ))
  have hh : ContDiff ℝ ∞ h := hf.comp (contDiff_fst.prodMk (contDiff_pi.2 fun i ↦
    Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).comp contDiff_snd)))
  have habs : ∀ p x y, (∀ i, |x i| = |y i|) → h (p, x) = h (p, y) := by
    intro p x y hxy
    -- Rotate the coordinates where `y i = -x i` by the half turn `Circle.exp π`.
    have hc : (fun i ↦ (if y i = x i then 1 else Circle.exp π)) • (fun i ↦ (x i : ℂ)) =
        fun i ↦ (y i : ℂ) := by
      ext i
      rw [Pi.smul_apply', Circle.smul_def, smul_eq_mul]
      split_ifs with hi
      · simp [hi]
      · have hy : y i = -x i := ((abs_eq_abs.1 (hxy i).symm).resolve_left hi)
        simp [Circle.coe_exp, Complex.exp_pi_mul_I, hy]
    simp only [h, ← hc, hinv]
  obtain ⟨g, hg, hgh⟩ := hh.exists_contDiff_apply_pi_sq_eq habs
  refine ⟨g, hg, fun p z ↦ ?_⟩
  -- Rotating each coordinate by the inverse of its phase makes it the real number `‖z i‖`.
  have hc : (fun i ↦ Circle.exp (-Complex.arg (z i))) • z = fun i ↦ ((‖z i‖ : ℝ) : ℂ) := by
    ext i
    rw [Pi.smul_apply', Circle.smul_def, smul_eq_mul, Circle.coe_exp]
    nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I (z i)]
    rw [mul_left_comm, ← Complex.exp_add]
    simp
  rw [hgh p fun i ↦ ‖z i‖, ← hinv p (fun i ↦ Circle.exp (-Complex.arg (z i))) z, hc]
