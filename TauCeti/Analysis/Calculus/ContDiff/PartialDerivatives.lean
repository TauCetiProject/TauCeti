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
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Higher regularity from partial derivatives

A function on an open subset of a finite-dimensional real vector space is `C^{n+1}` as soon as its
partial derivatives along the vectors of a basis exist and are `C^n`
(`TauCeti.contDiffOn_succ_of_hasLineDerivAt`).

This is applied to families `h t` of functions of `z` depending on a parameter `t`, both in
finite-dimensional spaces. Suppose that the functions `h t` are smooth, that `h` has derivatives
`k e` in the directions `e` of the parameter space, which are again smooth in `z`, and that the
derivatives of all orders in `z` of `h` and of the `k e` are `C^n` in `(t, z)`. Then the derivatives
of all orders in `z` of `h` are `C^{n+1}` in `(t, z)`
(`TauCeti.contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt`). No mixed derivative is assumed to
exist: the derivatives in `z` are differentiated in `t` by Peano's theorem
(`TauCeti.hasLineDerivAt_iteratedFDeriv`).

## Main results

* `TauCeti.contDiffOn_succ_of_hasLineDerivAt`: `C^n` partial derivatives give `C^{n+1}`.
* `TauCeti.hasLineDerivAt_iteratedFDeriv`: derivatives in a parameter commute with the derivatives
  of all orders in the variable.
* `TauCeti.contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt`: one more order of joint regularity for
  the derivatives of all orders of a family of smooth functions.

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

/-- **Derivatives in a parameter commute with derivatives of all orders in the variable.** Let `h t`
be a family of functions which are smooth in `z`, with derivative `k t` in the direction `e` of the
parameter space, also smooth in `z`, on an open set of pairs `(t, z)`. If the derivatives in `z` of
all orders of `k` are continuous in `(t, z)`, then those of `h` have derivatives in the direction
`e`, which are the derivatives in `z` of `k`. -/
theorem hasLineDerivAt_iteratedFDeriv {O : Set (P × E)} (hO : IsOpen O) {h k : P → E → F} {e : P}
    (hh : ∀ q ∈ O, ContDiffAt ℝ ∞ (h q.1) q.2) (hk : ∀ q ∈ O, ContDiffAt ℝ ∞ (k q.1) q.2)
    (hd : ∀ q ∈ O, HasLineDerivAt ℝ (h · q.2) (k q.1 q.2) q.1 e)
    (hc : ∀ i, ContinuousOn (fun q : P × E ↦ iteratedFDeriv ℝ i (k q.1) q.2) O) (i : ℕ)
    {q : P × E} (hq : q ∈ O) :
    HasLineDerivAt ℝ (fun t ↦ iteratedFDeriv ℝ i (h t) q.2) (iteratedFDeriv ℝ i (k q.1) q.2)
      q.1 e := by
  -- The line `τ ↦ t + τ e` turns this into a statement about a real parameter.
  suffices H : ∀ q ∈ O, HasLineDerivAt ℝ (fun t ↦ iteratedFDeriv ℝ i (h t) q.2)
      (iteratedFDeriv ℝ i (k q.1) q.2) q.1 e from H q hq
  induction i with
  | zero =>
    intro q hq
    have hL := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.hasFDerivAt
      (x := h q.1 q.2)
    have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hL (hd q hq) (by simp)
    exact this
  | succ i ih =>
    rintro ⟨t, z⟩ hq
    let L : (E [×i + 1]→L[ℝ] F) ≃L[ℝ] (E →L[ℝ] E [×i]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ _ F).toContinuousLinearEquiv
    have hφ : Continuous fun p : E × ℝ ↦ (t + p.2 • e, p.1) := by fun_prop
    have hO' : ∀ᶠ p : E × ℝ in 𝓝 z ×ˢ 𝓝 0, (t + p.2 • e, p.1) ∈ O := by
      rw [← nhds_prod_eq]
      exact hφ.continuousAt.eventually_mem (hO.mem_nhds (by simpa using hq))
    have hfd {f : E → F} {y : E} (hf : ContDiffAt ℝ ∞ f y) :
        HasFDerivAt (iteratedFDeriv ℝ i f) (L (iteratedFDeriv ℝ (i + 1) f y)) y := by
      have := (hf.differentiableAt_iteratedFDeriv (m := i) (by exact_mod_cast ENat.natCast_lt_top i)
        ).hasFDerivAt
      rwa [fderiv_iteratedFDeriv] at this
    have hO₀ : ∀ᶠ τ : ℝ in 𝓝 0, (t + τ • e, z) ∈ O :=
      (tendsto_const_nhds.prodMk tendsto_id).eventually hO'
    have key := hasDerivWithinAt_spatialDeriv_of_continuousWithinAt (s := univ) (x := z) (t := 0)
      (u := fun y τ ↦ iteratedFDeriv ℝ i (h (t + τ • e)) y)
      (v := fun τ ↦ L (iteratedFDeriv ℝ (i + 1) (h (t + τ • e)) z))
      (g := fun y τ ↦ iteratedFDeriv ℝ i (k (t + τ • e)) y)
      (w := fun y τ ↦ L (iteratedFDeriv ℝ (i + 1) (k (t + τ • e)) y)) convex_univ (mem_univ _)
      (by rw [nhdsWithin_univ]; exact hO₀.mono fun τ hτ ↦ hfd (hh _ hτ))
      (by rw [nhdsWithin_univ]
          exact hO'.mono fun p hp ↦ (ih _ hp).hasDerivAt_add_smul.hasDerivWithinAt)
      (by rw [nhdsWithin_univ]; exact hO'.mono fun p hp ↦ hfd (hk _ hp))
      (by
        rw [univ_prod_univ, continuousWithinAt_univ]
        have hw := ContinuousAt.comp_of_eq (x := (z, (0 : ℝ)))
          (g := fun q : P × E ↦ iteratedFDeriv ℝ (i + 1) (k q.1) q.2)
          ((hc (i + 1)).continuousAt (hO.mem_nhds hq)) hφ.continuousAt (by simp)
        exact L.continuous.continuousAt.comp hw)
    rw [hasDerivWithinAt_univ] at key
    have := L.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) key
    simpa [Function.comp_def, HasLineDerivAt] using this

/-- **One more order of joint regularity for a family of smooth functions.** Let `h t` be functions
of `z`, depending on a parameter `t`, on an open set of pairs `(t, z)` in finite-dimensional spaces.
Suppose that the `h t` are smooth in `z`, that `h` has derivatives `k e` in the directions `e` of
the parameter space, which are smooth in `z`, and that the derivatives in `z` of all orders of `h`
and of the `k e` are `C^n` in `(t, z)`. Then those of `h` are `C^{n+1}` in `(t, z)`. -/
theorem contDiffOn_succ_iteratedFDeriv_of_hasLineDerivAt [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ P] {O : Set (P × E)} (hO : IsOpen O) {n : ℕ∞} {h : P → E → F}
    {k : P → P → E → F} (hh : ∀ q ∈ O, ContDiffAt ℝ ∞ (h q.1) q.2)
    (hk : ∀ e, ∀ q ∈ O, ContDiffAt ℝ ∞ (k e q.1) q.2)
    (hd : ∀ e, ∀ q ∈ O, HasLineDerivAt ℝ (h · q.2) (k e q.1 q.2) q.1 e)
    (hhn : ∀ i, ContDiffOn ℝ n (fun q : P × E ↦ iteratedFDeriv ℝ i (h q.1) q.2) O)
    (hkn : ∀ e i, ContDiffOn ℝ n (fun q : P × E ↦ iteratedFDeriv ℝ i (k e q.1) q.2) O) (i : ℕ) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) (fun q : P × E ↦ iteratedFDeriv ℝ i (h q.1) q.2) O := by
  let bP := Module.finBasis ℝ P
  let bE := Module.finBasis ℝ E
  let L : (E [×i + 1]→L[ℝ] F) ≃L[ℝ] (E →L[ℝ] E [×i]→L[ℝ] F) :=
    (continuousMultilinearCurryLeftEquiv ℝ _ F).toContinuousLinearEquiv
  refine contDiffOn_succ_of_hasLineDerivAt (bP.prod bE) hO (g := Sum.elim
    (fun a q ↦ iteratedFDeriv ℝ i (k (bP a) q.1) q.2)
    (fun c q ↦ L (iteratedFDeriv ℝ (i + 1) (h q.1) q.2) (bE c))) ?_ ?_
  · rintro q hq (a | c)
    · simpa [HasLineDerivAt] using hasLineDerivAt_iteratedFDeriv hO hh (hk (bP a)) (hd (bP a))
        (fun i ↦ (hkn (bP a) i).continuousOn) i hq
    · have h₁ := ((hh q hq).differentiableAt_iteratedFDeriv (m := i)
        (by exact_mod_cast ENat.natCast_lt_top i)).hasFDerivAt.hasLineDerivAt (bE c)
      rw [fderiv_iteratedFDeriv] at h₁
      have hv : (bP.prod bE) (.inr c) = (0, bE c) := by ext <;> simp
      simp only [HasLineDerivAt, hv, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_zero, add_zero]
      exact h₁
  · rintro (a | c)
    · exact hkn (bP a) i
    · exact ((ContinuousLinearMap.apply ℝ (E [×i]→L[ℝ] F) (bE c)).comp
        (L : (E [×i + 1]→L[ℝ] F) →L[ℝ] _)).contDiff.comp_contDiffOn (hhn (i + 1))

end TauCeti
