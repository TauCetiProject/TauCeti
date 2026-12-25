/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy
import TauCeti.Analysis.SierpinskiGasket.EdgeDecomposition

/-!
# Renormalisation of the Sierpiński gasket energies

Among the functions `g` that agree with `f` on the vertices `V_m`, the least level-`(m + 1)`
energy is `E_m(f)` (`isLeast_energy_succ`). Hence `E_m(f) ≤ E_(m+1)(f)` for every `f`
(`energy_le_energy_succ`), and `m ↦ E_m(f)` is monotone (`monotone_energy`), so the energy
`E(f) = lim E_m(f)` of the gasket is a supremum.

The proof reduces to one cell. By the iterated self-similar identity,
`E_(m+1)(g) - E_m(g) = (5/3)^m ∑_w (E_1(g ∘ F_w) - E_0(g ∘ F_w))` over the words `w` of length
`m`, and on one cell `E_1(h) ≥ E_0(h)`, with equality exactly when `h` follows the
`(2/5, 2/5, 1/5)` rule at the three side midpoints. So `E_(m+1)(g) = E_m(g)` holds exactly when,
on every cell `F_w` of level `m`, the value of `g` at the image of the midpoint of the side
opposite `pᵢ` is `2/5` of its values at the images of the two ends of that side plus `1/5` of
its value at the image of `pᵢ` (`energy_succ_eq_iff`).

The minimum is attained by the rule extension `ruleExtension m f`: it agrees with `f` on `V_m`
and takes the rule values at the images of the side midpoints under the words of length `m`.
These points are distinct and lie outside `V_m`, so the prescription is consistent.

## Main definitions

* `TauCeti.SierpinskiGasket.ruleExtension`: the extension of `f` from `V_m` to `V_(m+1)` by the
  `(2/5, 2/5, 1/5)` rule.

## Main results

* `TauCeti.SierpinskiGasket.energy_le_energy_succ`: `E_m(f) ≤ E_(m+1)(f)`.
* `TauCeti.SierpinskiGasket.energy_succ_eq_iff`: `E_(m+1)(g) = E_m(g)` exactly when `g` follows
  the `(2/5, 2/5, 1/5)` rule on every cell of level `m`.
* `TauCeti.SierpinskiGasket.energy_succ_ruleExtension`: the rule extension has
  `E_(m+1) = E_m(f)`.
* `TauCeti.SierpinskiGasket.isLeast_energy_succ`: `E_m(f)` is the least level-`(m + 1)` energy
  of an extension of `f` from `V_m`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Corollary 6.14 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eqs. (3)–(5) and the `(2/5, 1/5)` law on p. 1200.
-/

public section

noncomputable section

open Finset

namespace TauCeti.SierpinskiGasket

/-! ### Renormalisation on one cell -/

/-- On one cell the level-`1` energy is at least the level-`0` energy. -/
private theorem energy_zero_le_energy_one (f : Plane → ℝ) : energy 0 f ≤ energy 1 f := by
  have h := energy_succ 0 f
  rw [zero_add] at h
  linarith [mul_energy_zero_le_sum_energy_zero_comp_cellMap f]

/-- On one cell the level-`1` and level-`0` energies agree exactly when `f` follows the
`(2/5, 2/5, 1/5)` rule at the three side midpoints. -/
private theorem energy_one_eq_energy_zero_iff (f : Plane → ℝ) :
    energy 1 f = energy 0 f ↔
      ∀ i, f (midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
        2 / 5 * (f (corner (i + 1)) + f (corner (i + 2))) + 1 / 5 * f (corner i) := by
  have h := energy_succ 0 f
  rw [zero_add] at h
  rw [h, ← sum_energy_zero_comp_cellMap_eq_iff]
  constructor <;> intro h' <;> linarith

/-! ### Renormalisation at every level -/

/-- **The level energies increase.** `E_m(f) ≤ E_(m+1)(f)` for every function `f`. -/
theorem energy_le_energy_succ (m : ℕ) (f : Plane → ℝ) : energy m f ≤ energy (m + 1) f := by
  rw [energy_eq_sum_energy_zero_comp_wordMap m f, energy_add_eq_sum_comp_wordMap m 1]
  gcongr with w
  exact energy_zero_le_energy_one _

/-- The level energies of a function form a monotone sequence. -/
theorem monotone_energy (f : Plane → ℝ) : Monotone fun m ↦ energy m f :=
  monotone_nat_of_le_succ fun m ↦ energy_le_energy_succ m f

/-- **The `(2/5, 2/5, 1/5)` rule.** `E_(m+1)(g) = E_m(g)` holds exactly when, for every word `w`
of length `m` and every corner `pᵢ`, the value of `g` at `F_w(midpoint(pᵢ₊₁, pᵢ₊₂))` is `2/5` of
the values at `F_w pᵢ₊₁` and `F_w pᵢ₊₂` plus `1/5` of the value at `F_w pᵢ`. -/
theorem energy_succ_eq_iff (m : ℕ) (g : Plane → ℝ) :
    energy (m + 1) g = energy m g ↔ ∀ (w : Fin m → Fin 3) (i : Fin 3),
      g (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
        2 / 5 * (g (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
          g (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2)))) +
        1 / 5 * g (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) := by
  rw [energy_eq_sum_energy_zero_comp_wordMap m g, energy_add_eq_sum_comp_wordMap m 1,
    mul_right_inj' (pow_ne_zero _ (by norm_num)), ← sub_eq_zero, ← sum_sub_distrib,
    sum_eq_zero_iff_of_nonneg fun w _ ↦ sub_nonneg.2 (energy_zero_le_energy_one _)]
  simp only [mem_univ, true_implies, sub_eq_zero, energy_one_eq_energy_zero_iff,
    Function.comp_apply]

/-! ### The rule extension -/

/-- The extension of `f` from the vertices `V_m` to `V_(m+1)` by the `(2/5, 2/5, 1/5)` rule. At the
image `F_w(midpoint(pᵢ₊₁, pᵢ₊₂))` of a side midpoint under a word `w` of length `m` it takes the
value `(2/5) (f(F_w pᵢ₊₁) + f(F_w pᵢ₊₂)) + (1/5) f(F_w pᵢ)`; at every other point it agrees
with `f`. These points are distinct for distinct pairs `(w, i)` (`wordMap_midpoint_injective`),
so the value is well defined. -/
def ruleExtension (m : ℕ) (f : Plane → ℝ) : Plane → ℝ :=
  Function.extend
    (fun p : (Fin m → Fin 3) × Fin 3 ↦
      sierpinskiIFS.wordMap (List.ofFn p.1) (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2))))
    (fun p ↦ 2 / 5 * (f (sierpinskiIFS.wordMap (List.ofFn p.1) (corner (p.2 + 1))) +
        f (sierpinskiIFS.wordMap (List.ofFn p.1) (corner (p.2 + 2)))) +
      1 / 5 * f (sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2)))
    f

/-- The rule extension agrees with `f` at every point that is not the image of a side midpoint
under a word of length `m`. -/
theorem ruleExtension_of_forall_ne {m : ℕ} {f : Plane → ℝ} {x : Plane}
    (h : ∀ (w : Fin m → Fin 3) (i : Fin 3),
      sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2))) ≠ x) :
    ruleExtension m f x = f x :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ h p.1 p.2 hp

/-- The rule extension agrees with `f` on the vertices of level `m`. -/
@[simp]
theorem ruleExtension_of_mem_vertices {m : ℕ} {f : Plane → ℝ} {x : Plane} (hx : x ∈ vertices m) :
    ruleExtension m f x = f x :=
  ruleExtension_of_forall_ne fun w i h ↦ wordMap_midpoint_notMem_vertices w i (h ▸ hx)

/-- The value of the rule extension at the image of a side midpoint is given by the
`(2/5, 2/5, 1/5)` rule. -/
@[simp]
theorem ruleExtension_wordMap_midpoint (m : ℕ) (f : Plane → ℝ) (w : Fin m → Fin 3) (i : Fin 3) :
    ruleExtension m f
        (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      2 / 5 * (f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
        f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2)))) +
      1 / 5 * f (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) :=
  (wordMap_midpoint_injective m).extend_apply _ _ (w, i)

/-- **The rule extension keeps the energy.** Its level-`(m + 1)` energy is the level-`m` energy
of `f`. -/
@[simp]
theorem energy_succ_ruleExtension (m : ℕ) (f : Plane → ℝ) :
    energy (m + 1) (ruleExtension m f) = energy m f := by
  have hv (w : Fin m → Fin 3) (j : Fin 3) :
      sierpinskiIFS.wordMap (List.ofFn w) (corner j) ∈ vertices m :=
    mem_vertices.2 ⟨w, j, rfl⟩
  rw [(energy_succ_eq_iff m _).2 fun w i ↦ ?_,
    energy_congr fun _ hx ↦ ruleExtension_of_mem_vertices hx]
  rw [ruleExtension_wordMap_midpoint, ruleExtension_of_mem_vertices (hv w i),
    ruleExtension_of_mem_vertices (hv w (i + 1)), ruleExtension_of_mem_vertices (hv w (i + 2))]

/-- **Renormalisation.** Among the functions `g` equal to `f` on the vertices `V_m`, the least
level-`(m + 1)` energy is `E_m(f)`; it is attained by the rule extension. -/
theorem isLeast_energy_succ (m : ℕ) (f : Plane → ℝ) :
    IsLeast (energy (m + 1) '' {g | Set.EqOn g f (vertices m)}) (energy m f) := by
  refine ⟨⟨ruleExtension m f, fun _ hx ↦ ruleExtension_of_mem_vertices hx,
    energy_succ_ruleExtension m f⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  rw [← energy_congr hg]
  exact energy_le_energy_succ m g

end TauCeti.SierpinskiGasket
