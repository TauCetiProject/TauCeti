/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.HyperbolicSet.Toral
import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo.UnitCircle

/-!
# Anosov and non-Anosov toral automorphisms

For every continuous Riemannian metric on the torus:

* Arnold's cat map, the automorphism of the two-torus of `!![2, 1; 1, 1]`, is Anosov
  (`TauCeti.Examples.isAnosov_catMapUnit`), and at every point its unstable subspace is spanned by
  `(1, (√5 - 1) / 2)` (`TauCeti.Examples.unstable_catMapUnit`) and its stable subspace by
  `(1, -(1 + √5) / 2)` (`TauCeti.Examples.stable_catMapUnit`);
* the shear `!![1, 1; 0, 1]`, whose only eigenvalue is `1`, is not Anosov
  (`TauCeti.Examples.not_isAnosov_shear`);
* the rotation `!![0, -1; 1, 0]` of order four, with eigenvalues `± i`, is not Anosov
  (`TauCeti.Examples.not_isAnosov_rotation`);
* no automorphism of the circle is Anosov (`TauCeti.Examples.not_isAnosov_fin_one`), and every
  automorphism of the torus of dimension zero, a point, is
  (`TauCeti.Examples.isAnosov_of_isEmpty`).
-/

public section

noncomputable section

open Bundle Function Set Matrix Real
open scoped Manifold goldenRatio

namespace TauCeti.Examples

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} [Fact (0 < p)]

section FinTwo

variable [RiemannianBundle
    (TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) : (Fin 2 → AddCircle p) → Type _)]
  [IsContinuousRiemannianBundle (Fin 2 → ℝ)
    (TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) : (Fin 2 → AddCircle p) → Type _)]

/-- **The cat map is Anosov.** -/
theorem isAnosov_catMapUnit :
    IsAnosov (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (Diffeomorph.constSmul (M := Fin 2 → AddCircle p)
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 catMapUnit) :=
  isAnosov_constSmul_iff.2 fun _ hz ↦ norm_ne_one_of_mem_aroots_catMap (by simpa using hz)

/-- An automorphism of the two-torus whose matrix `A` satisfies `|tr A| ≤ 1 + det A` is not
Anosov. -/
theorem not_isAnosov_of_abs_trace_le {A : GL (Fin 2) ℤ}
    (hA : |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| ≤ 1 + (A : Matrix (Fin 2) (Fin 2) ℤ).det) :
    ¬ IsAnosov (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (Diffeomorph.constSmul (M := Fin 2 → AddCircle p)
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 A) := by
  have hdet : ((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).det =
      ((A : Matrix (Fin 2) (Fin 2) ℤ).det : ℝ) := (Int.cast_det _).symm
  have htr : ((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).trace =
      ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by simp [Matrix.trace_fin_two]
  have habs : |((A : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)).det| = 1 := by
    rw [hdet, ← Int.cast_abs, Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 A.isUnit),
      Int.cast_one]
  rw [isAnosov_constSmul_iff, forall_mem_aroots_norm_ne_one_iff_fin_two habs, hdet, htr, not_lt]
  exact_mod_cast hA

/-- **The shear is not Anosov**: its only eigenvalue is `1`. -/
theorem not_isAnosov_shear {A : GL (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1]) :
    ¬ IsAnosov (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (Diffeomorph.constSmul (M := Fin 2 → AddCircle p)
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 A) :=
  not_isAnosov_of_abs_trace_le (by simp [hA, trace_fin_two, det_fin_two])

/-- **The rotation of order four is not Anosov**: its eigenvalues are `± i`. -/
theorem not_isAnosov_rotation {A : GL (Fin 2) ℤ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0]) :
    ¬ IsAnosov (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (Diffeomorph.constSmul (M := Fin 2 → AddCircle p)
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 A) :=
  not_isAnosov_of_abs_trace_le (by simp [hA, trace_fin_two, det_fin_two])

/-- The two eigenlines of the cat matrix, for the eigenvalues `φ² = (3 + √5) / 2` and
`ψ² = (3 - √5) / 2`, are its subspaces for the eigenvalues of modulus `> 1` and `< 1`. -/
private theorem spectralSubspace_catMap :
    (toLin' (catMap.map ((↑) : ℤ → ℝ))).spectralSubspace {z | 1 < ‖z‖} =
        Submodule.span ℝ {![1, (√5 - 1) / 2]} ∧
      (toLin' (catMap.map ((↑) : ℤ → ℝ))).spectralSubspace {z | ‖z‖ < 1} =
        Submodule.span ℝ {![1, -(1 + √5) / 2]} := by
  set L := toLin' (catMap.map ((↑) : ℤ → ℝ))
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h2 : 2 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have h3 : √5 < 3 := by rw [Real.sqrt_lt'] <;> norm_num
  have hu : L ![1, (√5 - 1) / 2] = ((3 + √5) / 2) • ![1, (√5 - 1) / 2] := by
    ext i
    fin_cases i <;> simp [L, catMap_def, mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith
  have hs : L ![1, -(1 + √5) / 2] = ((3 - √5) / 2) • ![1, -(1 + √5) / 2] := by
    ext i
    fin_cases i <;> simp [L, catMap_def, mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith
  have hU : Submodule.span ℝ {![1, (√5 - 1) / 2]} ≤ L.spectralSubspace {z | 1 < ‖z‖} := by
    rw [Submodule.span_singleton_le_iff_mem]
    refine L.mem_spectralSubspace_of_apply_eq_smul ?_ hu
    rw [mem_ofPred, Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;> linarith
  have hS : Submodule.span ℝ {![1, -(1 + √5) / 2]} ≤ L.spectralSubspace {z | ‖z‖ < 1} := by
    rw [Submodule.span_singleton_le_iff_mem]
    refine L.mem_spectralSubspace_of_apply_eq_smul ?_ hs
    rw [mem_ofPred, Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;> linarith
  have htop : Submodule.span ℝ {![1, (√5 - 1) / 2]} ⊔ Submodule.span ℝ {![1, -(1 + √5) / 2]} =
      ⊤ := by
    refine Submodule.eq_top_iff'.2 fun w ↦ Submodule.mem_sup.2 ?_
    refine ⟨(((1 + √5) / 2 * w 0 + w 1) / √5) • ![1, (√5 - 1) / 2],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
      (((√5 - 1) / 2 * w 0 - w 1) / √5) • ![1, -(1 + √5) / 2],
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring
  have hdisj : Disjoint (L.spectralSubspace {z | ‖z‖ < 1}) (L.spectralSubspace {z | 1 < ‖z‖}) :=
    L.disjoint_spectralSubspace
      (Set.disjoint_left.2 fun _ h h' ↦ lt_asymm (mem_ofPred.1 h) (mem_ofPred.1 h'))
  constructor
  · exact (eq_of_le_of_inf_le_of_le_sup hU ((hdisj.symm.mono_right hS).le_bot.trans bot_le)
      (htop ▸ le_top)).symm
  · exact (eq_of_le_of_inf_le_of_le_sup hS ((hdisj.mono_right hU).le_bot.trans bot_le)
      (by rw [sup_comm, htop]; exact le_top)).symm

variable (S : HyperbolicSplitting (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
    (Diffeomorph.constSmul (M := Fin 2 → AddCircle p)
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 catMapUnit) univ)
  (x : (univ : Set (Fin 2 → AddCircle p)))

/-- The unstable subspace of the cat map is at every point the line of `(1, (√5 - 1) / 2)`. -/
theorem unstable_catMapUnit : S.unstable x = Submodule.span ℝ {![1, (√5 - 1) / 2]} :=
  (unstable_eq_of_isAnosov_constSmul isAnosov_catMapUnit S x).trans
    (by rw [coe_catMapUnit]; exact spectralSubspace_catMap.1)

/-- The stable subspace of the cat map is at every point the line of `(1, -(1 + √5) / 2)`. -/
theorem stable_catMapUnit : S.stable x = Submodule.span ℝ {![1, -(1 + √5) / 2]} :=
  (stable_eq_of_isAnosov_constSmul isAnosov_catMapUnit S x).trans
    (by rw [coe_catMapUnit]; exact spectralSubspace_catMap.2)

end FinTwo

/-- **No automorphism of the circle is Anosov**: its matrix is `(1)` or `(-1)`. -/
theorem not_isAnosov_fin_one
    [RiemannianBundle
      (TangentSpace (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) : (Fin 1 → AddCircle p) → Type _)]
    [IsContinuousRiemannianBundle (Fin 1 → ℝ)
      (TangentSpace (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) : (Fin 1 → AddCircle p) → Type _)]
    (A : GL (Fin 1) ℤ) :
    ¬ IsAnosov (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
      (Diffeomorph.constSmul (M := Fin 1 → AddCircle p)
        (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) 1 A) := by
  rw [isAnosov_constSmul_iff]
  intro h
  have hA := Int.isUnit_iff_abs_eq.1 ((isUnit_iff_isUnit_det _).1 A.isUnit)
  rw [det_fin_one] at hA
  refine h (((A : Matrix (Fin 1) (Fin 1) ℤ) 0 0 : ℤ) : ℂ) ?_ ?_
  · rw [Polynomial.mem_aroots]
    refine ⟨(charpoly_monic _).ne_zero, ?_⟩
    simp [charpoly, charmatrix]
  · rw [Complex.norm_intCast, ← Int.cast_abs, hA, Int.cast_one]

/-- **The torus of dimension zero.** The empty matrix has no eigenvalues, so the identity of the
point `𝕋⁰` is Anosov. -/
theorem isAnosov_of_isEmpty [IsEmpty ι]
    [RiemannianBundle
      (TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) : (ι → AddCircle p) → Type _)]
    [IsContinuousRiemannianBundle (ι → ℝ)
      (TangentSpace (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) : (ι → AddCircle p) → Type _)]
    (A : GL ι ℤ) :
    IsAnosov (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (Diffeomorph.constSmul (M := ι → AddCircle p)
        (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) 1 A) :=
  isAnosov_constSmul_iff.2 fun z hz ↦ by simp [charpoly, Matrix.det_isEmpty] at hz

end TauCeti.Examples
