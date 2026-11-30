/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Uniform ellipticity under small perturbations

A coefficient field whose bilinear forms are within `δ` of those of a field that is uniformly
elliptic with constants `λ, Λ`, in operator norm, is uniformly elliptic with the constants
`λ - δ` and `Λ + δ` as soon as `δ < λ`
(`TauCeti.PDE.UniformlyEllipticOn.of_norm_matrixBilinearForm_sub_le`). Coefficients that are only
known to be close to a frozen elliptic matrix, as in perturbative regularity estimates, are thereby
elliptic themselves.

Such coefficients are often only controlled on a set `s`, and are frozen at the matrix `A` off it:
the field `s.piecewise a (fun _ => A)` stays within `δ` of `A` everywhere
(`TauCeti.PDE.norm_matrixBilinearForm_piecewise_sub_le`), and for `δ < λ` it is measurable and
uniformly elliptic on the whole space
(`TauCeti.PDE.exists_eqOn_and_uniformlyEllipticOn_of_norm_sub_le`).
-/

public section

namespace TauCeti

namespace PDE

open Matrix MeasureTheory

variable {X n : Type*} [Fintype n] [DecidableEq n] {Ω : Set X} {a b : X → Matrix n n ℝ}
  {lam Lam : ℝ}

/-- A coefficient field whose bilinear forms are within `δ < λ` of those of a uniformly elliptic
field, in operator norm, is uniformly elliptic with the constants `λ - δ` and `Λ + δ`. -/
lemma UniformlyEllipticOn.of_norm_matrixBilinearForm_sub_le (h : UniformlyEllipticOn Ω a lam Lam)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδlam : δ < lam)
    (hb : ∀ x ∈ Ω, ‖matrixBilinearForm (b x) - matrixBilinearForm (a x)‖ ≤ δ) :
    UniformlyEllipticOn Ω b (lam - δ) (Lam + δ) := by
  refine (h.add_bounded (b := fun x => b x - a x) hδ hδlam fun {x} hx η ξ => ?_).congr
    fun x _ => (add_sub_cancel (a x) (b x)).symm
  have hle := (matrixBilinearForm (b x) - matrixBilinearForm (a x)).le_opNorm₂ η ξ
  rw [← matrixBilinearForm_sub, matrixBilinearForm_apply, Real.norm_eq_abs] at hle
  refine hle.trans ?_
  rw [matrixBilinearForm_sub]
  gcongr
  exact hb x hx

omit [DecidableEq n] in
/-- **A coefficient field frozen off a set.** Replacing a coefficient field `a` by a matrix `A` off
a set `s` keeps its bilinear forms within `δ ≥ 0` of that of `A` everywhere, as soon as they are
within `δ` on `s`. -/
lemma norm_matrixBilinearForm_piecewise_sub_le {s : Set X} [DecidablePred (· ∈ s)]
    {A : Matrix n n ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) (x : X) :
    ‖matrixBilinearForm (s.piecewise a (fun _ => A) x) - matrixBilinearForm A‖ ≤ δ := by
  by_cases hx : x ∈ s
  · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    exact ha x hx
  · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
    refine ContinuousLinearMap.opNorm_le_bound₂ _ hδ fun η ξ => ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, sub_self, zero_apply, norm_zero]
    positivity

/-- **The coefficient frozen off a set.** A coefficient field within `δ < λ` of an elliptic matrix
`A` on a measurable set `s`, replaced by `A` off `s`, is measurable, within `δ` of `A` everywhere,
and uniformly elliptic with the constants `λ - δ` and `Λ + δ`. -/
lemma exists_eqOn_and_uniformlyEllipticOn_of_norm_sub_le [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) (ham : AEStronglyMeasurable a (μ.restrict s))
    {A : Matrix n n ℝ} (hA : UniformlyEllipticOn Set.univ (fun _ : X => A) lam Lam) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδlam : δ < lam)
    (ha : ∀ x ∈ s, ‖matrixBilinearForm (a x) - matrixBilinearForm A‖ ≤ δ) :
    ∃ a' : X → Matrix n n ℝ, AEStronglyMeasurable a' μ ∧
      UniformlyEllipticOn Set.univ a' (lam - δ) (Lam + δ) ∧
      (∀ x, ‖matrixBilinearForm (a' x) - matrixBilinearForm A‖ ≤ δ) ∧ Set.EqOn a' a s := by
  classical
  have ha'A := norm_matrixBilinearForm_piecewise_sub_le hδ ha
  exact ⟨_, ham.piecewise hs.nullMeasurableSet aestronglyMeasurable_const,
    hA.of_norm_matrixBilinearForm_sub_le hδ hδlam fun x _ => ha'A x, ha'A, Set.piecewise_eqOn _ _ _⟩

end PDE

end TauCeti
