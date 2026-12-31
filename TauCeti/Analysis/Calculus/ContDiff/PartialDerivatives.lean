/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.MixedPartial
import TauCeti.Analysis.Calculus.FDeriv.PartialDerivatives
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Normed.Module.Multilinear.Curry

/-!
# Higher regularity from partial derivatives

A function on an open subset of a finite-dimensional real vector space is `C^{n+1}` as soon as its
partial derivatives along the vectors of a basis exist and are `C^n`
(`TauCeti.contDiffOn_succ_of_hasLineDerivAt`).

This is applied to families `h t` of functions of `z` depending on a parameter `t`, both in
finite-dimensional spaces. Suppose that `h` has derivatives `k e` in the directions `e` of the
parameter space, and that the derivative of order `i + 1` in `z` of `h` and those of the `k e` of
the orders up to `i` are `C^n` in `(t, z)`. Then the derivative of order `i` in `z` of `h` is
`C^{n+1}` in `(t, z)` (`TauCeti.contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt`). No mixed
derivative is assumed to exist: the derivatives in `z` are differentiated in `t` by Peano's theorem
(`TauCeti.hasLineDerivAt_iteratedFDeriv`).

## Main results

* `TauCeti.contDiffOn_succ_of_hasLineDerivAt`: `C^n` partial derivatives give `C^{n+1}`.
* `TauCeti.hasLineDerivAt_iteratedFDeriv`: derivatives in a parameter commute with the derivatives
  of all orders in the variable.
* `TauCeti.contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt`: one more order of joint regularity for
  the derivatives in the variable of a family of functions.

## References

* W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., Theorems 9.21 and 9.41.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Partial derivatives of class `C^n` give a function of class `C^{n+1}`**: on an open subset of
a finite-dimensional space, it is enough that the derivatives along the vectors of a basis exist and
are `C^n`. -/
theorem contDiffOn_succ_of_hasLineDerivAt {κ : Type*} [Finite κ] (b : Module.Basis κ ℝ E)
    {n : ℕ∞} {f : E → F} {g : κ → E → F} {s : Set E} (hs : IsOpen s)
    (hf : ∀ x ∈ s, ∀ k, HasLineDerivAt ℝ f (g k x) x (b k))
    (hg : ∀ k, ContDiffOn ℝ n (g k) s) : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f s := by
  classical
  have := Fintype.ofFinite κ
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hb (k : κ) : b.equivFunL.symm (Pi.single k 1) = b k :=
    b.equivFun.symm_apply_eq.2 (by simp [Finsupp.coe_single])
  obtain ⟨h₁, hd⟩ := contDiffOn_one_of_hasDerivAt_coord b.equivFunL hs (f := f) (g := g)
    (fun x hx k ↦ by rw [hb]; exact hf x hx k) fun k ↦ (hg k).continuousOn
  simp only [hb] at hd
  refine contDiffOn_succ_of_fderiv_apply (h₁.differentiableOn one_ne_zero) (by simp)
    fun v ↦ ?_
  -- The derivative is determined by its values on the basis.
  have hv : ContDiffOn ℝ n (fun x ↦ ∑ k, b.repr v k • g k x) s :=
    ContDiffOn.sum fun k _ ↦ contDiffOn_const.smul (hg k)
  refine hv.congr fun x hx ↦ ?_
  rw [fderivWithin_of_isOpen hs hx]
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, hd x hx]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (E F) in
/-- Left currying of `(i + 1)`-multilinear maps, as a continuous linear equivalence. -/
private noncomputable def curryLeftL (i : ℕ) : (E [×i + 1]→L[ℝ] F) ≃L[ℝ] (E →L[ℝ] E [×i]→L[ℝ] F) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ ↦ E) F).toContinuousLinearEquiv

private theorem curryLeftL_apply {i : ℕ} (m : E [×i + 1]→L[ℝ] F) :
    curryLeftL E F i m = m.curryLeft := by
  rw [curryLeftL, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    continuousMultilinearCurryLeftEquiv_eq_curryLeft]

/-- **Derivatives in a parameter commute with derivatives of all orders in the variable.** Let `h t`
be a family of functions which are `C^i` in `z`, with derivative `k t` in the direction `e` of the
parameter space, also `C^i` in `z`, on an open set of pairs `(t, z)`. If the derivatives in `z` of
`k` of the orders up to `i` are continuous in `(t, z)`, then the derivative of order `i` of `h` has
a derivative in the direction `e`, which is the derivative of order `i` in `z` of `k`. -/
theorem hasLineDerivAt_iteratedFDeriv {O : Set (P × E)} (hO : IsOpen O) {h k : P → E → F} {e : P}
    {i : ℕ} (hh : ∀ q ∈ O, ContDiffAt ℝ i (h q.1) q.2) (hk : ∀ q ∈ O, ContDiffAt ℝ i (k q.1) q.2)
    (hd : ∀ q ∈ O, HasLineDerivAt ℝ (h · q.2) (k q.1 q.2) q.1 e)
    (hc : ∀ j ≤ i, ContinuousOn (fun q : P × E ↦ iteratedFDeriv ℝ j (k q.1) q.2) O)
    {q : P × E} (hq : q ∈ O) :
    HasLineDerivAt ℝ (fun t ↦ iteratedFDeriv ℝ i (h t) q.2) (iteratedFDeriv ℝ i (k q.1) q.2)
      q.1 e := by
  induction i generalizing q with
  | zero =>
    have hL := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.hasFDerivAt
      (x := h q.1 q.2)
    have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL (hd q hq) (by simp)
    simpa [HasLineDerivAt, iteratedFDeriv_zero_eq_comp, Function.comp_def] using this
  | succ i ih =>
    obtain ⟨t, z⟩ := q
    have hi : (i : ℕ∞ω) ≤ (i + 1 : ℕ) := by exact_mod_cast i.le_succ
    have hi' : (i : ℕ∞ω) < (i + 1 : ℕ) := by exact_mod_cast i.lt_succ_self
    replace ih := fun q hq ↦ ih (fun q hq ↦ (hh q hq).of_le hi) (fun q hq ↦ (hk q hq).of_le hi)
      (fun j hj ↦ hc j (hj.trans i.le_succ)) (q := q) hq
    have hφ : Continuous fun p : E × ℝ ↦ (t + p.2 • e, p.1) := by fun_prop
    have hO' : ∀ᶠ p : E × ℝ in 𝓝 z ×ˢ 𝓝 0, (t + p.2 • e, p.1) ∈ O := by
      rw [← nhds_prod_eq]
      exact hφ.continuousAt.eventually_mem (hO.mem_nhds (by simpa using hq))
    have hO₀ : ∀ᶠ τ : ℝ in 𝓝 0, (t + τ • e, z) ∈ O :=
      (tendsto_const_nhds.prodMk tendsto_id).eventually hO'
    -- The line `τ ↦ t + τ e` turns this into a statement about a real parameter.
    have key := hasDerivWithinAt_spatialDeriv_of_continuousWithinAt (s := univ) (x := z) (t := 0)
      (u := fun y τ ↦ iteratedFDeriv ℝ i (h (t + τ • e)) y)
      (v := fun τ ↦ (iteratedFDeriv ℝ (i + 1) (h (t + τ • e)) z).curryLeft)
      (g := fun y τ ↦ iteratedFDeriv ℝ i (k (t + τ • e)) y)
      (w := fun y τ ↦ (iteratedFDeriv ℝ (i + 1) (k (t + τ • e)) y).curryLeft) convex_univ
      (mem_univ _)
      (by rw [nhdsWithin_univ]
          exact hO₀.mono fun τ hτ ↦ (hh _ hτ).hasFDerivAt_iteratedFDeriv hi')
      (by rw [nhdsWithin_univ]
          exact hO'.mono fun p hp ↦ (ih _ hp).hasDerivAt_add_smul.hasDerivWithinAt)
      (by rw [nhdsWithin_univ]
          exact hO'.mono fun p hp ↦ (hk _ hp).hasFDerivAt_iteratedFDeriv hi')
      (by
        rw [univ_prod_univ, continuousWithinAt_univ]
        have hw := ContinuousAt.comp_of_eq (x := (z, (0 : ℝ)))
          (g := fun q : P × E ↦ iteratedFDeriv ℝ (i + 1) (k q.1) q.2)
          ((hc (i + 1) le_rfl).continuousAt (hO.mem_nhds hq)) hφ.continuousAt (by simp)
        simpa only [Function.comp_def, curryLeftL_apply] using
          (curryLeftL E F i).continuous.continuousAt.comp hw)
    rw [hasDerivWithinAt_univ] at key
    have hL (m : E [×i + 1]→L[ℝ] F) : (curryLeftL E F i).symm m.curryLeft = m := by
      rw [← curryLeftL_apply, ContinuousLinearEquiv.symm_apply_apply]
    simpa [Function.comp_def, HasLineDerivAt, hL] using
      (curryLeftL E F i).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) key

/-- **One more order of joint regularity for a family of functions.** Let `h t` be functions of `z`,
depending on a parameter `t`, on an open set of pairs `(t, z)` in finite-dimensional spaces. Suppose
that the `h t` are `C^{i+1}` in `z`, that `h` has derivatives `k e` in the directions `e` of the
parameter space, which are `C^i` in `z`, and that the derivative of order `i + 1` in `z` of `h` and
those of the `k e` of the orders up to `i` are `C^n` in `(t, z)`. Then the derivative of order `i`
in `z` of `h` is `C^{n+1}` in `(t, z)`. -/
theorem contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ P] {O : Set (P × E)} (hO : IsOpen O) {n : ℕ∞} {h : P → E → F}
    {k : P → P → E → F} {i : ℕ} (hh : ∀ q ∈ O, ContDiffAt ℝ (i + 1) (h q.1) q.2)
    (hk : ∀ e, ∀ q ∈ O, ContDiffAt ℝ i (k e q.1) q.2)
    (hd : ∀ e, ∀ q ∈ O, HasLineDerivAt ℝ (h · q.2) (k e q.1 q.2) q.1 e)
    (hhn : ContDiffOn ℝ n (fun q : P × E ↦ iteratedFDeriv ℝ (i + 1) (h q.1) q.2) O)
    (hkn : ∀ e, ∀ j ≤ i, ContDiffOn ℝ n (fun q : P × E ↦ iteratedFDeriv ℝ j (k e q.1) q.2) O) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) (fun q : P × E ↦ iteratedFDeriv ℝ i (h q.1) q.2) O := by
  let bP := Module.finBasis ℝ P
  let bE := Module.finBasis ℝ E
  refine contDiffOn_succ_of_hasLineDerivAt (bP.prod bE) hO (g := Sum.elim
    (fun a q ↦ iteratedFDeriv ℝ i (k (bP a) q.1) q.2)
    (fun c q ↦ (iteratedFDeriv ℝ (i + 1) (h q.1) q.2).curryLeft (bE c))) ?_ ?_
  · rintro q hq (a | c)
    · simpa [HasLineDerivAt] using hasLineDerivAt_iteratedFDeriv hO
        (fun q hq ↦ (hh q hq).of_le (by exact_mod_cast i.le_succ)) (hk (bP a)) (hd (bP a))
        (fun j hj ↦ (hkn (bP a) j hj).continuousOn) hq
    · simpa [HasLineDerivAt] using ((hh q hq).hasFDerivAt_iteratedFDeriv
        (by exact_mod_cast i.lt_succ_self)).hasLineDerivAt (bE c)
  · rintro (a | c)
    · exact hkn (bP a) i le_rfl
    · simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.apply_apply, curryLeftL_apply, Sum.elim_inr] using
        ((ContinuousLinearMap.apply ℝ (E [×i]→L[ℝ] F) (bE c)).comp
          (curryLeftL E F i : (E [×i + 1]→L[ℝ] F) →L[ℝ] _)).contDiff.comp_contDiffOn hhn

end TauCeti
