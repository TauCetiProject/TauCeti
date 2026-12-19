/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Uncurry
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Joint smoothness from spatial jets and time derivatives

Let `U` be an open subset of a real normed space `E` and let `f j : ℝ → E → F`, `j : ℕ`, be a
sequence of time-dependent maps in which each is the time derivative of the previous one, jet by
jet: for every order `m`, the spatial derivative `D^m (f j t) x` is differentiable in `t` with
derivative `D^m (f (j + 1) t) x`. If moreover all these spatial derivatives are jointly continuous
in `(t, x)` on `ℝ × U`, then `(t, x) ↦ f 0 t x` is jointly smooth on `ℝ × U`
(`contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv`), and the finite-order statement holds with
the hypotheses restricted to the orders `m ≤ n`
(`contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv_of_le`).

This is a converse to the joint continuity of the spatial jets of a jointly smooth family. Its use
is to recognize a curve `t ↦ f t` in a space of smooth maps or sections, differentiable to all
orders for the topology of compact convergence of all derivatives, as a jointly smooth family:
for such a curve the hypotheses are the continuity and the differentiability of the curve, read
through the continuous linear maps `f ↦ D^m f x`.

The proof is by induction on the order. The first derivative of `(t, x) ↦ f 0 t x` is
`(τ, v) ↦ τ • f 1 t x + D (f 0 t) x v`, by the criterion of continuous partial derivatives
(`TauCeti.hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt`). Both of its components again
satisfy the hypotheses: the first is the shifted sequence `j ↦ f (j + 1)`, and the second the
sequence of spatial derivatives `j ↦ D (f j ·)`, whose jets are those of `f j` of one order
higher.
-/

public section

open Set Function Filter Topology
open scoped ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}

/-- The family of spatial derivatives of a family of maps: its jet of order `m` is the jet of order
`m + 1` of the family, curried on the right. -/
private theorem iteratedFDeriv_fderiv_eq (g : E → F) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (fderiv ℝ g) x =
      continuousMultilinearCurryRightEquiv' ℝ m E F (iteratedFDeriv ℝ (m + 1) g x) := by
  rw [iteratedFDeriv_succ_eq_comp_right, comp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- A continuous linear map carries a derivative of a curve to a derivative of its image. This is
`HasFDerivAt.comp_hasDerivAt` with the two normed spaces given explicitly: spaces of continuous
multilinear maps carry two equal but syntactically different module structures, and fixing the
spaces first lets instance synthesis, rather than unification, choose them. -/
private theorem hasDerivAt_clm_apply {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (Λ : G →L[ℝ] G') {φ : ℝ → G} {φ' : G} {t : ℝ}
    (h : HasDerivAt φ φ' t) : HasDerivAt (fun s ↦ Λ (φ s)) (Λ φ') t :=
  Λ.hasFDerivAt.comp_hasDerivAt t h

/-- A family whose jets of order zero are jointly continuous is jointly continuous. -/
private theorem continuousOn_uncurry_of_iteratedFDeriv_zero {g : ℝ → E → F} {s : Set (ℝ × E)}
    (h : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (g p.1) p.2) s) :
    ContinuousOn (uncurry g) s := by
  simp only [iteratedFDeriv_zero_eq_comp] at h
  exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h

/-- A time derivative of the jets of order zero is a time derivative of the values. -/
private theorem hasDerivAt_of_iteratedFDeriv_zero {g : ℝ → E → F} {g₁ : E → F} {t : ℝ} {x : E}
    (h : HasDerivAt (fun s ↦ iteratedFDeriv ℝ 0 (g s) x) (iteratedFDeriv ℝ 0 g₁ x) t) :
    HasDerivAt (fun s ↦ g s x) (g₁ x) t := by
  -- Evaluating a jet of order zero at the empty tuple is the value.
  have h' := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def] using h'

/-- The derivative `(τ, v) ↦ τ • a + L v` on `ℝ × E` with partial derivatives `a` in time and `L`
in space, as a continuous linear function of the pair `(a, L)`. -/
private noncomputable def derivativeOfPartialsL : F × (E →L[ℝ] F) →L[ℝ] (ℝ × E →L[ℝ] F) :=
  (ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
    (ContinuousLinearMap.prodMap
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := F)).toContinuousLinearMap
      (ContinuousLinearMap.id ℝ (E →L[ℝ] F)))

/-- The finite-order statement, for a target in a universe that also contains the spaces of
continuous linear maps out of `E`, so that the induction can pass to spatial derivatives. -/
private theorem contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv_of_le_aux.{u, v}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) (n : ℕ)
    {F : Type max u v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → ℝ → E → F} (hf : ∀ j t, ContDiffOn ℝ n (f j t) U)
    (hcont : ∀ j m, m ≤ n →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ m (f j p.1) p.2) (univ ×ˢ U))
    (hderiv : ∀ j m, m ≤ n → ∀ t, ∀ x ∈ U, HasDerivAt (fun s ↦ iteratedFDeriv ℝ m (f j s) x)
      (iteratedFDeriv ℝ m (f (j + 1) t) x) t) :
    ContDiffOn ℝ n (uncurry (f 0)) (univ ×ˢ U) := by
  induction n generalizing F with
  | zero =>
    exact contDiffOn_zero.2 (continuousOn_uncurry_of_iteratedFDeriv_zero (hcont 0 0 le_rfl))
  | succ n ih =>
    have hUo : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
    -- The spatial derivatives of `f j` again satisfy the hypotheses, one order lower.
    have hD : ContDiffOn ℝ n (uncurry fun t x ↦ fderiv ℝ (f 0 t) x) (univ ×ˢ U) := by
      refine ih (f := fun j t ↦ fderiv ℝ (f j t))
        (fun j t ↦ (hf j t).fderiv_of_isOpen hU (by push_cast; exact le_rfl))
        (fun j m hm ↦ ?_) (fun j m hm t x hx ↦ ?_)
      · simp only [iteratedFDeriv_fderiv_eq]
        exact (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn
          (hcont j (m + 1) (by omega))
      · simp only [iteratedFDeriv_fderiv_eq]
        exact hasDerivAt_clm_apply (G := E [×m + 1]→L[ℝ] F) (G' := E [×m]→L[ℝ] E →L[ℝ] F)
          ((continuousMultilinearCurryRightEquiv' ℝ m E F).toContinuousLinearEquiv : _ →L[ℝ] _)
          (hderiv j (m + 1) (by omega) t x hx)
    -- So does the shifted sequence of time derivatives.
    have hT : ContDiffOn ℝ n (uncurry (f 1)) (univ ×ˢ U) :=
      ih (f := fun j ↦ f (j + 1)) (fun j t ↦ (hf (j + 1) t).of_le (by push_cast; simp))
        (fun j m hm ↦ hcont (j + 1) m (by omega)) (fun j m hm ↦ hderiv (j + 1) m (by omega))
    -- The derivative of `(t, x) ↦ f 0 t x`, assembled from its two partial derivatives.
    have hderiv0 (p : ℝ × E) (hp : p ∈ univ ×ˢ U) : HasFDerivAt (uncurry (f 0))
        (derivativeOfPartialsL (f 1 p.1 p.2, fderiv ℝ (f 0 p.1) p.2)) p := by
      have hev : ∀ᶠ q in 𝓝 p, q ∈ univ ×ˢ U := hUo.mem_nhds hp
      exact (hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt (g := f 1)
        (DU := fun t x ↦ fderiv ℝ (f 0 t) x)
        (hev.mono fun q hq ↦ hasDerivAt_of_iteratedFDeriv_zero
          (hderiv 0 0 (by omega) q.1 q.2 (mem_prod.1 hq).2))
        (hev.mono fun q hq ↦ (((hf 0 q.1).differentiableOn (by simp)).differentiableAt
          (hU.mem_nhds (mem_prod.1 hq).2)).hasFDerivAt)
        ((continuousOn_uncurry_of_iteratedFDeriv_zero (hcont 1 0 (by omega)) p hp).continuousAt
          (hUo.mem_nhds hp))
        ((hD.continuousOn p hp).continuousAt (hUo.mem_nhds hp))).hasFDerivAt
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hUo).2
      ⟨fun p hp ↦ (hderiv0 p hp).differentiableAt.differentiableWithinAt,
        fun h ↦ (WithTop.natCast_ne_top n h).elim, ?_⟩
    refine (derivativeOfPartialsL.contDiff.comp_contDiffOn (hT.prodMk hD)).congr fun p hp ↦ ?_
    exact (hderiv0 p hp).fderiv

/-- **Joint smoothness from spatial jets and time derivatives**, at finite order `n`. Let
`f j : ℝ → E → F` be maps which are `C^n` in space on the open set `U`, whose spatial jets of
order `m ≤ n` are jointly continuous on `ℝ × U`, and such that the jets of order `m ≤ n` of
`f j t` have time derivative the jets of `f (j + 1) t`. Then `(t, x) ↦ f 0 t x` is `C^n` on
`ℝ × U`. -/
theorem contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv_of_le (hU : IsOpen U) (n : ℕ)
    {f : ℕ → ℝ → E → F} (hf : ∀ j t, ContDiffOn ℝ n (f j t) U)
    (hcont : ∀ j m, m ≤ n →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ m (f j p.1) p.2) (univ ×ˢ U))
    (hderiv : ∀ j m, m ≤ n → ∀ t, ∀ x ∈ U, HasDerivAt (fun s ↦ iteratedFDeriv ℝ m (f j s) x)
      (iteratedFDeriv ℝ m (f (j + 1) t) x) t) :
    ContDiffOn ℝ n (uncurry (f 0)) (univ ×ˢ U) := by
  -- Lift the target to a universe containing the spaces of linear maps out of `E`.
  let L : F ≃L[ℝ] ULift.{u_1} F := (ContinuousLinearEquiv.ulift (R₁ := ℝ)).symm
  let Λ (m : ℕ) := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ E) F
    (ULift.{u_1} F) L.toContinuousLinearMap
  have hjet (m : ℕ) (g : E → F) (x : E) :
      iteratedFDeriv ℝ m (L ∘ g) x = Λ m (iteratedFDeriv ℝ m g x) :=
    L.iteratedFDeriv_comp_left
  have h := contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv_of_le_aux.{u_1, u_2} hU n
    (F := ULift.{u_1} F) (f := fun j t ↦ L ∘ f j t)
    (fun j t ↦ L.comp_contDiffOn_iff.2 (hf j t))
    (fun j m hm ↦ by
      simp only [hjet]
      exact (Λ m).continuous.comp_continuousOn (hcont j m hm))
    (fun j m hm t x hx ↦ by
      simp only [hjet]
      exact hasDerivAt_clm_apply (G := E [×m]→L[ℝ] F) (G' := E [×m]→L[ℝ] ULift.{u_1} F) (Λ m)
        (hderiv j m hm t x hx))
  exact L.comp_contDiffOn_iff.1 h

/-- **Joint smoothness from spatial jets and time derivatives.** Let `f j : ℝ → E → F` be maps
which are smooth in space on the open set `U`, whose spatial jets of every order are jointly
continuous on `ℝ × U`, and such that the jets of `f j t` have time derivative the jets of
`f (j + 1) t`. Then `(t, x) ↦ f 0 t x` is smooth on `ℝ × U`. -/
theorem contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv (hU : IsOpen U)
    {f : ℕ → ℝ → E → F} (hf : ∀ j t, ContDiffOn ℝ ∞ (f j t) U)
    (hcont : ∀ j m,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ m (f j p.1) p.2) (univ ×ˢ U))
    (hderiv : ∀ j m t, ∀ x ∈ U, HasDerivAt (fun s ↦ iteratedFDeriv ℝ m (f j s) x)
      (iteratedFDeriv ℝ m (f (j + 1) t) x) t) :
    ContDiffOn ℝ ∞ (uncurry (f 0)) (univ ×ˢ U) :=
  contDiffOn_infty.2 fun n ↦ contDiffOn_uncurry_of_hasDerivAt_iteratedFDeriv_of_le hU n
    (fun j t ↦ (hf j t).of_le (by exact_mod_cast le_top)) (fun j m _ ↦ hcont j m)
    (fun j m _ ↦ hderiv j m)

end TauCeti
