/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Interpolation.Lipschitz
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Affine formulas and derivatives along lattice coordinate lines

The multilinear interpolator is affine along each coordinate within a closed cell,
for any dimension and mesh. On the interior its derivative is the difference of the
face values divided by the mesh. In one dimension these faces are lattice points.
The formulas use the existing interpolator, so its continuity, hat-function
representation, and interpolation at lattice points apply directly.
-/

public noncomputable section

open Filter Set Topology

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- In one dimension the interpolant is `(1 − θ) v(j) + θ v(j + 1)`. -/
theorem interp_one (h : ℝ)
    (v : (Fin 1 → ℤ) → E) (x : EuclideanSpace ℝ (Fin 1)) :
    interp h v x = (1 - interpFrac h x 0) • v (interpIndex h x) +
      interpFrac h x 0 • v (interpIndex h x + 1) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hc : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
  have hone : latticeIndicator ({0} : Finset (Fin 1)) = 1 := by
    funext i
    simp [Subsingleton.elim i 0]
  simp [interp_def, huniv, interpWeight_def, hc, hone]

/-- On a closed coordinate cell the interpolant is the line map between its face values.
The normalized coordinate describes either sign of the mesh. -/
theorem interp_update_eq_of_mem_Icc {n : ℕ} (h : ℝ) (v : (Fin n → ℤ) → E)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : ℤ) {t : ℝ}
    (ht : t / h ∈ Icc (k : ℝ) (k + 1)) :
    interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i t)) =
      AffineMap.lineMap
        (interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (h * k))))
        (interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (h * k + h))))
        (t / h - k) := by
  by_cases hh : h = 0
  · simp [hh]
  by_cases he : t / h = (k : ℝ) + 1
  · have ht' : t = h * k + h := by
      have := (div_eq_iff hh).mp he
      linarith
    rw [he]
    simp [ht']
  · have hf : ⌊t / h⌋ = k := Int.floor_eq_iff.mpr ⟨ht.1, lt_of_le_of_ne ht.2 he⟩
    rw [interp_update_eq, AffineMap.lineMap_apply_module, Int.fract, hf]

end Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inside a coordinate cell, the derivative of the interpolant is the difference of
its face values divided by the mesh, in any dimension. No completeness is needed. -/
theorem hasDerivAt_interp_update {n : ℕ} (h : ℝ) (v : (Fin n → ℤ) → E)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : ℤ) {t : ℝ}
    (ht : t / h ∈ Ioo (k : ℝ) (k + 1)) :
    HasDerivAt (fun s : ℝ ↦
      interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i s)))
      (h⁻¹ • (interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (h * k + h))) -
        interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (h * k))))) t := by
  have hd := (AffineMap.hasDerivAt_lineMap
    (a := interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (h * k))))
    (b := interp h v (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (h * k + h))))).scomp t
      (((hasDerivAt_id t).div_const h).sub_const (k : ℝ))
  simp only [one_div] at hd
  apply hd.congr_of_eventuallyEq
  have hn := (continuous_id.div_const h).continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hn] with s hs
  exact interp_update_eq_of_mem_Icc h v x i k ⟨hs.1.le, hs.2.le⟩

/-- Inside a unit cell, the derivative of the interpolant is the forward difference
of its lattice values. No completeness of the value space is needed. -/
theorem hasDerivAt_interp_one (v : (Fin 1 → ℤ) → E) (k : ℤ) {t : ℝ}
    (ht : t ∈ Ioo (k : ℝ) (k + 1)) :
    HasDerivAt (fun s : ℝ ↦ interp 1 v (WithLp.toLp 2 fun _ : Fin 1 ↦ s))
      (v (fun _ ↦ k + 1) - v (fun _ ↦ k)) t := by
  have hd := hasDerivAt_interp_update 1 v (0 : EuclideanSpace ℝ (Fin 1)) 0 k
    (by simpa using ht)
  have hi (j : ℤ) : interp 1 v (WithLp.toLp 2 fun _ : Fin 1 ↦ (j : ℝ)) =
      v (fun _ ↦ j) := by
    simpa only [one_mul] using interp_toLp_mul (by norm_num : (1 : ℝ) ≠ 0) v (fun _ ↦ j)
  have hi' : interp 1 v (WithLp.toLp 2 fun _ : Fin 1 ↦ (k : ℝ) + 1) =
      v (fun _ ↦ k + 1) := by
    simpa only [Int.cast_add, Int.cast_one] using hi (k + 1)
  have hup (s : ℝ) : Function.update (0 : Fin 1 → ℝ) 0 s = fun _ ↦ s :=
    Function.update_eq_const_of_subsingleton ..
  simpa only [WithLp.ofLp_zero, hup, one_mul, inv_one, one_smul, hi, hi'] using hd

end TauCeti.SymmetricHyperbolic.LatticeGrid
