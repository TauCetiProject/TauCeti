/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.EdgeDecomposition
public import TauCeti.Analysis.SierpinskiGasket.Energy.Basic
import TauCeti.Algebra.BigOperators.Fin

/-!
# Renormalisation of the Sierpiński gasket energies and the `(2/5, 2/5, 1/5)` rule

The edges of level `m + 1` are the disjoint images under the three cell maps `Fᵢ` of the edges of
level `m`, so the level energies are self-similar: `E_(m+1)(f) = (5/3) ∑ᵢ E_m(f ∘ Fᵢ)`
(`energy_succ`), and iterating, `E_(m+n)(f) = (5/3)^m ∑_w E_n(f ∘ F_w)` over the words `w` of
length `m` (`energy_add_eq_sum_comp_wordMap`).

Taking `n = 0` and `n = 1`, the difference `E_(m+1)(g) - E_m(g)` is `(5/3)^m` times the sum over the
cells `F_w` of level `m` of `E₁(g ∘ F_w) - E₀(g ∘ F_w)`, and the computation on one cell in
`TauCeti.Analysis.SierpinskiGasket.Energy.Basic` shows that each of these terms is nonnegative and
vanishes exactly when `g ∘ F_w` follows the `(2/5, 2/5, 1/5)` rule at the three midpoints. Hence the
level energies are nondecreasing in the level (`monotone_energy`), and `E_(m+1)(g) = E_m(g)` holds
exactly when `g` follows the rule in every cell of level `m` (`energy_succ_eq_iff`).

The new points `F_w(qᵢ)` of level `m + 1`, where `qᵢ` is the midpoint of the side opposite the
corner `pᵢ` (`sideMidpoint`), are pairwise different and are not vertices of level `m`
(`wordMap_midpoint_injective`, `wordMap_midpoint_notMem_vertices`), because two cells of level `m`
meet at most in a common corner. Each of them has a neighbour in `V_m`
(`exists_mem_vertices_mk_mem_edges_succ`). Together with `V_m` they make up `V_(m+1)`
(`mem_vertices_succ_iff_mem_or_exists_midpoint`). So the values of a function on `V_m` can be
extended to `V_(m+1)` by the rule (`ruleExtension`); this extension has `E_(m+1)` equal to `E_m`,
which makes `E_m(f)` the least level-`(m+1)` energy among the extensions of the values of `f` on
`V_m` (`isLeast_energy_succ`). In terms of the extension, `E_(m+1)(g) = E_m(g)` holds exactly when
`g` agrees with its own rule extension on `V_(m+1)` (`energy_succ_eq_iff_eqOn_ruleExtension`), so
the least energy is attained exactly by the functions that agree with the rule extension of `f` on
`V_(m+1)` (`energy_succ_eq_iff_eqOn_ruleExtension_of_eqOn`).

## Main definitions

* `TauCeti.SierpinskiGasket.sideMidpoint`: the midpoint of the side opposite a corner.
* `TauCeti.SierpinskiGasket.ruleExtension`: the extension of a function from `V_m` to `V_(m+1)`
  by the `(2/5, 2/5, 1/5)` rule.

## Main results

* `TauCeti.SierpinskiGasket.energy_succ`: the self-similar identity
  `E_(m+1)(f) = (5/3) ∑ᵢ E_m(f ∘ Fᵢ)`.
* `TauCeti.SierpinskiGasket.energy_add_eq_sum_comp_wordMap`: its iterate over words.
* `TauCeti.SierpinskiGasket.pow_mul_energy_comp_wordMap_le`: the energy of `f` is at least the
  contribution `(5/3)^|w| E_n(f ∘ F_w)` of one cell.
* `TauCeti.SierpinskiGasket.monotone_energy`: `E_m(f)` is nondecreasing in `m`.
* `TauCeti.SierpinskiGasket.energy_succ_eq_iff`: `E_(m+1)(g) = E_m(g)` exactly when `g` follows the
  `(2/5, 2/5, 1/5)` rule in every cell of level `m`.
* `TauCeti.SierpinskiGasket.isLeast_energy_succ`: among the functions equal to `f` on `V_m`, the
  least level-`(m+1)` energy is `E_m(f)`.
* `TauCeti.SierpinskiGasket.energy_succ_eq_iff_eqOn_ruleExtension_of_eqOn`: this least energy is
  attained exactly by the functions that agree with the rule extension of `f` on `V_(m+1)`.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Lemma 6.13, Corollary 6.14 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eqs. (3)–(5) and the `(2/5, 1/5)` law on p. 1200.
-/

public section

noncomputable section

open Finset

namespace TauCeti.SierpinskiGasket

/-! ### Self-similarity of the level energies -/

/-- **The self-similar identity.** The level-`(m+1)` energy of `f` is `5/3` times the sum of the
level-`m` energies of its restrictions `f ∘ Fᵢ` to the three cells of level `1`. -/
theorem energy_succ (m : ℕ) (f : Plane → ℝ) :
    energy (m + 1) f = 5 / 3 * ∑ i, energy m (f ∘ cellMap i) := by
  simp only [energy_eq_sum_edges, sum_edges_succ, Sym2.lift_map_apply, Function.comp_def,
    ← mul_sum, pow_succ]
  ring

/-- **The self-similar identity over words.** The level-`(m+n)` energy of `f` is `(5/3)^m` times
the sum, over the words `w` of length `m`, of the level-`n` energies of the restrictions
`f ∘ F_w` to the cells of level `m`. -/
theorem energy_add_eq_sum_comp_wordMap (m n : ℕ) (f : Plane → ℝ) :
    energy (m + n) f = (5 / 3 : ℝ) ^ m *
      ∑ w : Fin m → Fin 3, energy n (f ∘ sierpinskiIFS.wordMap (List.ofFn w)) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, energy_succ, Fintype.sum_piFinSucc]
    simp only [ih, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, IFS.wordMap_cons,
      sierpinskiIFS_apply, Function.comp_assoc, ← mul_sum, pow_succ]
    ring

/-- **The energy of one cell.** The cell `F_w` contributes `(5/3)^|w| E_n(f ∘ F_w)` to the
level-`(|w|+n)` energy of `f`, which is therefore at least as large. -/
theorem pow_mul_energy_comp_wordMap_le (w : List (Fin 3)) (n : ℕ) (f : Plane → ℝ) :
    (5 / 3 : ℝ) ^ w.length * energy n (f ∘ sierpinskiIFS.wordMap w) ≤
      energy (w.length + n) f := by
  have h := single_le_sum (s := univ)
    (f := fun u : Fin w.length → Fin 3 ↦ energy n (f ∘ sierpinskiIFS.wordMap (List.ofFn u)))
    (fun u _ ↦ energy_nonneg n _) (mem_univ w.get)
  rw [List.ofFn_get] at h
  rw [energy_add_eq_sum_comp_wordMap]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The defect `E_(m+1)(g) - E_m(g)` is `(5/3)^m` times the sum over the cells of level `m` of the
defects `E₁ - E₀` of the restrictions of `g`. -/
private theorem energy_succ_sub_energy (m : ℕ) (g : Plane → ℝ) :
    energy (m + 1) g - energy m g = (5 / 3 : ℝ) ^ m *
      ∑ w : Fin m → Fin 3, (energy 1 (g ∘ sierpinskiIFS.wordMap (List.ofFn w)) -
        energy 0 (g ∘ sierpinskiIFS.wordMap (List.ofFn w))) := by
  have h₀ := energy_add_eq_sum_comp_wordMap m 0 g
  rw [add_zero] at h₀
  rw [energy_add_eq_sum_comp_wordMap m 1, h₀, sum_sub_distrib, mul_sub]

/-- On one cell, the level-`1` energy is at least the level-`0` energy. -/
private theorem energy_zero_le_energy_one (g : Plane → ℝ) : energy 0 g ≤ energy 1 g := by
  rw [energy_succ]
  linarith [mul_energy_zero_le_sum_energy_zero_comp_cellMap g]

/-- On one cell, the level-`1` and level-`0` energies agree exactly when the function follows the
`(2/5, 2/5, 1/5)` rule at the three midpoints. -/
private theorem energy_one_eq_energy_zero_iff (g : Plane → ℝ) :
    energy 1 g = energy 0 g ↔
      ∀ i, g (midpoint ℝ (corner (i + 1)) (corner (i + 2))) =
        2 / 5 * (g (corner (i + 1)) + g (corner (i + 2))) + 1 / 5 * g (corner i) := by
  rw [energy_succ, ← sum_energy_zero_comp_cellMap_eq_iff]
  constructor <;> intro h <;> linarith

/-- **Monotonicity of the level energies.** `E_m(f) ≤ E_(m+1)(f)`. -/
theorem energy_le_energy_succ (m : ℕ) (f : Plane → ℝ) : energy m f ≤ energy (m + 1) f := by
  rw [← sub_nonneg, energy_succ_sub_energy]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun w _ ↦ sub_nonneg.2 (energy_zero_le_energy_one _))

/-- **Monotonicity of the level energies.** `E_m(f)` is nondecreasing in the level `m`. -/
theorem monotone_energy (f : Plane → ℝ) : Monotone fun m ↦ energy m f :=
  monotone_nat_of_le_succ fun m ↦ energy_le_energy_succ m f

/-- **The `(2/5, 2/5, 1/5)` rule.** `E_(m+1)(g) = E_m(g)` exactly when, in every cell `F_w` of
level `m`, the value of `g` at the image of the midpoint of the side opposite the corner `pᵢ` is
`2/5` of the sum of its values at the images of the two ends of that side plus `1/5` of its value
at `F_w(pᵢ)`. -/
theorem energy_succ_eq_iff (m : ℕ) (g : Plane → ℝ) :
    energy (m + 1) g = energy m g ↔
      ∀ (w : Fin m → Fin 3) (i : Fin 3),
        g (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
          2 / 5 * (g (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
            g (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2)))) +
          1 / 5 * g (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) := by
  rw [← sub_eq_zero, energy_succ_sub_energy, mul_eq_zero, or_iff_right (by positivity),
    sum_eq_zero_iff_of_nonneg fun w _ ↦ sub_nonneg.2 (energy_zero_le_energy_one _)]
  simp only [mem_univ, true_implies, sub_eq_zero, energy_one_eq_energy_zero_iff,
    Function.comp_apply]

/-! ### The new points of level `m + 1` -/

/-- The midpoint `qᵢ` of the side opposite the corner `pᵢ`. -/
abbrev sideMidpoint (i : Fin 3) : Plane := midpoint ℝ (corner (i + 1)) (corner (i + 2))

/-- The first coordinate of the midpoint of the side opposite the corner `pᵢ`. -/
private theorem midpoint_corner_apply_zero (i : Fin 3) :
    midpoint ℝ (corner (i + 1)) (corner (i + 2)) 0 = ![3 / 4, 1 / 4, 1 / 2] i := by
  rw [midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, corner_apply_zero, corner_apply_zero]
  fin_cases i <;> norm_num

/-- The second coordinate of the midpoint of the side opposite the corner `pᵢ`. -/
private theorem midpoint_corner_apply_one (i : Fin 3) :
    midpoint ℝ (corner (i + 1)) (corner (i + 2)) 1 =
      ![Real.sqrt 3 / 4, Real.sqrt 3 / 4, 0] i := by
  rw [midpoint_eq_smul_add, PiLp.smul_apply, PiLp.add_apply, corner_apply_one, corner_apply_one]
  fin_cases i <;> norm_num <;> ring

/-- The midpoint of a side of the triangle is not a corner. -/
private theorem midpoint_corner_ne_corner (i j : Fin 3) :
    midpoint ℝ (corner (i + 1)) (corner (i + 2)) ≠ corner j := by
  intro h
  have h₀ := congrArg (· 0) h
  have h₁ := congrArg (· 1) h
  have hs : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  simp only [midpoint_corner_apply_zero, corner_apply_zero, midpoint_corner_apply_one,
    corner_apply_one] at h₀ h₁
  revert h₀ h₁
  fin_cases i <;> fin_cases j <;> norm_num [hs.ne]

/-- The midpoints of the three sides of the triangle are different. -/
theorem sideMidpoint_injective : Function.Injective sideMidpoint := by
  intro i j h
  have h₀ := congrArg (· 0) h
  simp only [midpoint_corner_apply_zero] at h₀
  revert h₀
  fin_cases i <;> fin_cases j <;> norm_num

/-- The midpoint of a side lies in the solid triangle. -/
private theorem midpoint_corner_mem_convexHull (i : Fin 3) :
    midpoint ℝ (corner (i + 1)) (corner (i + 2)) ∈ convexHull ℝ (Set.range corner) := by
  rw [← cellMap_apply, ← sierpinskiIFS_apply]
  exact mapsTo_sierpinskiIFS_convexHull (i + 1)
    (subset_convexHull ℝ _ (Set.mem_range_self _))

/-- In a cell of level `m`, the image of the midpoint of a side is not the image of a corner under
any word of length `m`: two cells of the same level meet at most in a common corner. -/
private theorem wordMap_midpoint_ne_wordMap_corner {w v : List (Fin 3)}
    (hlen : w.length = v.length) (i j : Fin 3) :
    sierpinskiIFS.wordMap w (midpoint ℝ (corner (i + 1)) (corner (i + 2))) ≠
      sierpinskiIFS.wordMap v (corner j) := by
  intro h
  have hinj := wordMap_injective w
  by_cases hwv : w = v
  · subst hwv
    exact midpoint_corner_ne_corner i j (hinj h)
  · obtain ⟨k, -, hk, -⟩ := exists_common_corner_of_mem_inter hlen hwv
      ⟨Set.mem_image_of_mem _ (midpoint_corner_mem_convexHull i),
        h ▸ Set.mem_image_of_mem _ (subset_convexHull ℝ _ (Set.mem_range_self j))⟩
    exact midpoint_corner_ne_corner i k (hinj hk)

/-- The image `F_w(qᵢ)` of the midpoint of a side under a word of length `m` is not a vertex of
level `m`. -/
theorem wordMap_midpoint_notMem_vertices {m : ℕ} (w : Fin m → Fin 3) (i : Fin 3) :
    sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2))) ∉
      vertices m := by
  rw [mem_vertices]
  rintro ⟨v, j, h⟩
  exact wordMap_midpoint_ne_wordMap_corner (by simp) i j h.symm

/-- The images `F_w(qᵢ)` of the midpoints of the sides under the words of length `m` are pairwise
different. -/
theorem wordMap_midpoint_injective (m : ℕ) :
    Function.Injective fun p : (Fin m → Fin 3) × Fin 3 ↦
      sierpinskiIFS.wordMap (List.ofFn p.1) (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2))) := by
  rintro ⟨w, i⟩ ⟨v, j⟩ h
  simp only at h
  by_cases hwv : List.ofFn w = List.ofFn v
  · rw [hwv] at h
    have hij := sideMidpoint_injective (wordMap_injective _ h)
    rw [List.ofFn_injective hwv, hij]
  · exfalso
    obtain ⟨k, -, hk, -⟩ := exists_common_corner_of_mem_inter (by simp) hwv
      ⟨Set.mem_image_of_mem _ (midpoint_corner_mem_convexHull i),
        h ▸ Set.mem_image_of_mem _ (midpoint_corner_mem_convexHull j)⟩
    exact wordMap_midpoint_ne_wordMap_corner rfl i k hk

/-- The image `F_w(qᵢ)` of the midpoint of a side under a word of length `m` is a vertex of
level `m + 1`. -/
theorem wordMap_midpoint_mem_vertices_succ {m : ℕ} (w : Fin m → Fin 3) (i : Fin 3) :
    sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2))) ∈
      vertices (m + 1) := by
  simpa using wordMap_corner_mem_vertices (List.ofFn w ++ [i + 1]) (i + 2)

/-- The midpoints of the sides are vertices of level `1`. -/
theorem sideMidpoint_mem_vertices (i : Fin 3) : sideMidpoint i ∈ vertices 1 := by
  simpa using wordMap_midpoint_mem_vertices_succ (m := 0) Fin.elim0 i

/-- The midpoints of the sides are not corners. -/
theorem sideMidpoint_notMem_vertices_zero (i : Fin 3) : sideMidpoint i ∉ vertices 0 := by
  simpa using wordMap_midpoint_notMem_vertices (m := 0) Fin.elim0 i

/-- The vertices of level `m + 1` are the vertices of level `m` together with the images `F_w(qᵢ)`
of the midpoints of the sides under the words of length `m`. -/
theorem mem_vertices_succ_iff_mem_or_exists_midpoint {m : ℕ} {x : Plane} :
    x ∈ vertices (m + 1) ↔ x ∈ vertices m ∨ ∃ (w : Fin m → Fin 3) (i : Fin 3),
      sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2))) = x := by
  constructor
  · induction m generalizing x with
    | zero =>
      intro hx
      obtain ⟨i, y, hy, rfl⟩ := mem_vertices_succ.1 hx
      obtain ⟨j, rfl⟩ := mem_vertices_zero.1 hy
      have hij : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
      obtain rfl | rfl | rfl := hij i j
      · exact .inl (by simp)
      · refine .inr ⟨Fin.elim0, i + 2, ?_⟩
        simp [add_assoc]
      · refine .inr ⟨Fin.elim0, i + 1, ?_⟩
        simpa [add_assoc] using midpoint_comm (R := ℝ) (corner (i + 2)) (corner i)
    | succ m ih =>
      intro hx
      obtain ⟨i, y, hy, rfl⟩ := mem_vertices_succ.1 hx
      obtain hy | ⟨w, j, rfl⟩ := ih hy
      · exact .inl (cellMap_mem_vertices_succ i hy)
      · exact .inr ⟨Fin.cons i w, j, by simp [List.ofFn_succ]⟩
  · rintro (hx | ⟨w, i, rfl⟩)
    exacts [vertices_subset_vertices_succ m hx, wordMap_midpoint_mem_vertices_succ w i]

/-- A sum over the vertices of level `m + 1` is the sum over those of level `m` plus the sum over
the images `F_w(qᵢ)` of the midpoints of the sides under the words of length `m`. -/
theorem sum_vertices_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (g : Plane → M) :
    ∑ x ∈ vertices (m + 1), g x = ∑ x ∈ vertices m, g x + ∑ w : Fin m → Fin 3, ∑ i,
      g (sierpinskiIFS.wordMap (List.ofFn w)
        (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) := by
  classical
  have hset : vertices (m + 1) = (vertices m).disjUnion
      (Finset.univ.map ⟨_, wordMap_midpoint_injective m⟩) (by
        rw [Finset.disjoint_left]
        rintro x hx hx'
        obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hx'
        exact wordMap_midpoint_notMem_vertices p.1 p.2 hx) := by
    ext x
    simp [mem_vertices_succ_iff_mem_or_exists_midpoint]
  rw [hset, Finset.sum_disjUnion, Finset.sum_map, ← Fintype.sum_prod_type']
  simp only [Function.Embedding.coeFn_mk]

/-- A new vertex of level `m + 1` has a neighbour in the level-`(m + 1)` graph that is a vertex
of level `m`. -/
theorem exists_mem_vertices_mk_mem_edges_succ {m : ℕ} {x : Plane}
    (hx : x ∈ vertices (m + 1)) (hxm : x ∉ vertices m) :
    ∃ y ∈ vertices m, s(x, y) ∈ edges (m + 1) := by
  obtain h | ⟨w, i, rfl⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hx
  · exact absurd h hxm
  · refine ⟨_, mem_vertices.2 ⟨w, i + 1, rfl⟩, ?_⟩
    rw [Sym2.eq_swap]
    simpa [add_assoc] using mk_wordMap_corner_mem_edges (List.ofFn w ++ [i + 1]) (i + 1)

/-! ### The rule extension and renormalisation -/

/-- The extension of the values of `f` on `V_m` to `V_(m+1)` by the `(2/5, 2/5, 1/5)` rule: at the
image `F_w(qᵢ)` of the midpoint of the side opposite the corner `pᵢ`, under a word `w` of length
`m`, it takes `2/5` of the sum of the values of `f` at `F_w(pᵢ₊₁)` and `F_w(pᵢ₊₂)` plus `1/5` of
the value of `f` at `F_w(pᵢ)`; at every other point it agrees with `f`. -/
def ruleExtension (m : ℕ) (f : Plane → ℝ) : Plane → ℝ :=
  Function.extend
    (fun p : (Fin m → Fin 3) × Fin 3 ↦
      sierpinskiIFS.wordMap (List.ofFn p.1) (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2))))
    (fun p ↦ 2 / 5 * (f (sierpinskiIFS.wordMap (List.ofFn p.1) (corner (p.2 + 1))) +
        f (sierpinskiIFS.wordMap (List.ofFn p.1) (corner (p.2 + 2)))) +
      1 / 5 * f (sierpinskiIFS.wordMap (List.ofFn p.1) (corner p.2)))
    f

/-- The rule extension agrees with `f` at every point that is not the image `F_w(qᵢ)` of the
midpoint of a side under a word `w` of length `m`. -/
theorem ruleExtension_apply_of_forall_ne {m : ℕ} (f : Plane → ℝ) {x : Plane}
    (hx : ∀ (w : Fin m → Fin 3) (i : Fin 3),
      sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2))) ≠ x) :
    ruleExtension m f x = f x :=
  Function.extend_apply' _ _ _ fun ⟨⟨w, i⟩, h⟩ ↦ hx w i h

/-- The rule extension agrees with `f` on the vertices of level `m`. -/
theorem eqOn_ruleExtension (m : ℕ) (f : Plane → ℝ) :
    Set.EqOn (ruleExtension m f) f (vertices m) := fun _ hx ↦
  ruleExtension_apply_of_forall_ne f fun w i h ↦ wordMap_midpoint_notMem_vertices w i (h ▸ hx)

/-- The value of the rule extension at the image `F_w(qᵢ)` of the midpoint of the side opposite
the corner `pᵢ`. -/
@[simp]
theorem ruleExtension_wordMap_midpoint {m : ℕ} (f : Plane → ℝ) (w : Fin m → Fin 3) (i : Fin 3) :
    ruleExtension m f
        (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      2 / 5 * (f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
        f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2)))) +
      1 / 5 * f (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) :=
  (wordMap_midpoint_injective m).extend_apply _ f (w, i)

/-- The rule extension follows the `(2/5, 2/5, 1/5)` rule from level `m` to level `m + 1`: its value
at the image `F_w(qᵢ)` of the midpoint of the side opposite the corner `pᵢ` is `2/5` of the sum of
its own values at the images of the two ends of that side plus `1/5` of its value at `F_w(pᵢ)`. -/
theorem ruleExtension_wordMap_midpoint_eq_ruleExtension {m : ℕ} (f : Plane → ℝ)
    (w : Fin m → Fin 3) (i : Fin 3) :
    ruleExtension m f
        (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      2 / 5 * (ruleExtension m f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 1))) +
        ruleExtension m f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + 2)))) +
      1 / 5 * ruleExtension m f (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) := by
  have hc (j : Fin 3) := eqOn_ruleExtension m f (mem_vertices.2 ⟨w, j, rfl⟩)
  rw [ruleExtension_wordMap_midpoint, hc, hc, hc]

/-- On the vertices of level `m + 1`, the rule extension of `f` depends only on the values of `f`
on the vertices of level `m`. -/
theorem ruleExtension_congr {m : ℕ} {f g : Plane → ℝ} (h : Set.EqOn f g (vertices m)) :
    Set.EqOn (ruleExtension m f) (ruleExtension m g) (vertices (m + 1)) := by
  intro x hx
  obtain hx | ⟨w, i, rfl⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hx
  · rw [eqOn_ruleExtension m f hx, eqOn_ruleExtension m g hx, h hx]
  · have hc (j : Fin 3) : f (sierpinskiIFS.wordMap (List.ofFn w) (corner j)) =
        g (sierpinskiIFS.wordMap (List.ofFn w) (corner j)) :=
      h (mem_vertices.2 ⟨w, j, rfl⟩)
    simp only [ruleExtension_wordMap_midpoint, hc]

/-- The rule has nonnegative weights: the rule extension of a nonnegative function is
nonnegative. -/
theorem ruleExtension_nonneg {m : ℕ} {f : Plane → ℝ} (hf : 0 ≤ f) : 0 ≤ ruleExtension m f := by
  refine Function.extend_nonneg (fun p ↦ ?_) hf
  have h (j : Fin 3) := hf (sierpinskiIFS.wordMap (List.ofFn p.1) (corner j))
  simp only [Pi.zero_apply] at h ⊢
  have := h p.2; have := h (p.2 + 1); have := h (p.2 + 2)
  positivity

/-- The weights of the rule sum to `1`: over the new points `F_w(qᵢ)` of level `m + 1`, the rule
extension of `f` has the same sum as `f` over the corners of the cells of level `m`. -/
theorem sum_ruleExtension_wordMap_midpoint (m : ℕ) (f : Plane → ℝ) :
    ∑ w : Fin m → Fin 3, ∑ i, ruleExtension m f
        (sierpinskiIFS.wordMap (List.ofFn w) (midpoint ℝ (corner (i + 1)) (corner (i + 2)))) =
      ∑ w : Fin m → Fin 3, ∑ i, f (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) := by
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [ruleExtension_wordMap_midpoint, Fin.sum_univ_three, Fin.isValue, zero_add,
    Fin.reduceAdd]
  ring

/-- The rule extension stays in every convex set containing the values of `f` on the vertices of
level `m`, because the weights `2/5`, `2/5`, `1/5` are nonnegative with sum `1`. -/
theorem mapsTo_ruleExtension {m : ℕ} {f : Plane → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : Set.MapsTo f (vertices m) s) :
    Set.MapsTo (ruleExtension m f) (vertices (m + 1)) s := by
  intro x hx
  obtain hx | ⟨w, i, rfl⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hx
  · rw [eqOn_ruleExtension m f hx]
    exact hf hx
  · have hc (j : Fin 3) : f (sierpinskiIFS.wordMap (List.ofFn w) (corner j)) ∈ s :=
      hf (mem_vertices.2 ⟨w, j, rfl⟩)
    have h := hs.sum_mem (t := univ) (w := ![1 / 5, 2 / 5, 2 / 5])
      (z := fun j ↦ f (sierpinskiIFS.wordMap (List.ofFn w) (corner (i + j))))
      (fun j _ ↦ by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_three])
      fun j _ ↦ hc (i + j)
    rw [ruleExtension_wordMap_midpoint]
    convert h using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val, smul_eq_mul, add_zero]
    ring

/-- The rule extension of `f` has level-`(m+1)` energy `E_m(f)`. -/
@[simp]
theorem energy_succ_ruleExtension (m : ℕ) (f : Plane → ℝ) :
    energy (m + 1) (ruleExtension m f) = energy m f := by
  rw [(energy_succ_eq_iff m _).2 (ruleExtension_wordMap_midpoint_eq_ruleExtension f)]
  exact energy_congr (eqOn_ruleExtension m f)

/-- **The `(2/5, 2/5, 1/5)` rule via the rule extension.** `E_(m+1)(g) = E_m(g)` exactly when `g`
agrees with its own rule extension on the vertices of level `m + 1`. -/
theorem energy_succ_eq_iff_eqOn_ruleExtension (m : ℕ) (g : Plane → ℝ) :
    energy (m + 1) g = energy m g ↔ Set.EqOn g (ruleExtension m g) (vertices (m + 1)) := by
  rw [energy_succ_eq_iff]
  constructor
  · intro h x hx
    obtain hx | ⟨w, i, rfl⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hx
    · exact (eqOn_ruleExtension m g hx).symm
    · rw [ruleExtension_wordMap_midpoint]
      exact h w i
  · intro h w i
    rw [h (wordMap_midpoint_mem_vertices_succ w i), ruleExtension_wordMap_midpoint]

/-- **Renormalisation.** Among the functions equal to `f` on the vertices of level `m`, the least
level-`(m+1)` energy is `E_m(f)`; it is attained by the rule extension of `f`. -/
theorem isLeast_energy_succ (m : ℕ) (f : Plane → ℝ) :
    IsLeast (energy (m + 1) '' {g | Set.EqOn g f (vertices m)}) (energy m f) := by
  refine ⟨⟨ruleExtension m f, eqOn_ruleExtension m f, energy_succ_ruleExtension m f⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  rw [← energy_congr hg]
  exact energy_le_energy_succ m g

/-- **Uniqueness of the minimiser.** Among the functions `g` equal to `f` on the vertices of level
`m`, the least level-`(m+1)` energy `E_m(f)` is attained exactly by those that agree with the rule
extension of `f` on the vertices of level `m + 1`. -/
theorem energy_succ_eq_iff_eqOn_ruleExtension_of_eqOn {m : ℕ} {f g : Plane → ℝ}
    (hg : Set.EqOn g f (vertices m)) :
    energy (m + 1) g = energy m f ↔ Set.EqOn g (ruleExtension m f) (vertices (m + 1)) := by
  rw [← energy_congr hg, energy_succ_eq_iff_eqOn_ruleExtension]
  have hfg := ruleExtension_congr hg
  exact ⟨fun h _ hx ↦ (h hx).trans (hfg hx), fun h _ hx ↦ (h hx).trans (hfg hx).symm⟩

end TauCeti.SierpinskiGasket
