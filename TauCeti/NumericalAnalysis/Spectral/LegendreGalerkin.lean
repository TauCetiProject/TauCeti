/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.Zeros
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Measure
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.OrthogonalPolynomials.Jacobi
import TauCeti.Order.Fin.Basic

/-!
# Legendre–Gauss–Lobatto interpolation and the Legendre–Galerkin method

The Legendre–Gauss–Lobatto nodes of degree `N = n + 1` are the `n + 2` points `-1`, the zeros of
the derivative `L_N'` of the Legendre polynomial of degree `N`, and `1`. The derivative `L_N'` is a
multiple of the monic Jacobi polynomial of degree `n` for `α = β = 1`, which is how the interior
nodes are defined here. The Legendre–Gauss–Lobatto interpolant `I_N u` of a function `u` is its
Lagrange interpolant of degree at most `N` at these nodes.

The Legendre–Galerkin method for the problem `-u'' + α u = f` on `(-1, 1)` with `u(±1) = 0` seeks a
polynomial `U` of degree at most `N` with `U(±1) = 0` and
`∫ (U' v' + α U v) = ∫ (I_N f) v` for all polynomials `v` of degree at most `N` with `v(±1) = 0`.
For `α ≥ 0` the form on the left is positive definite on these polynomials, since `∫ U'² = 0`
forces `U` to be constant, hence `0`; so the method has exactly one solution, for every function
`f`. For `N = 1` the trial space is `{0}`, and the solution is `0`.

## Main definitions

* `TauCeti.lglNodes n`: the `n + 2` Legendre–Gauss–Lobatto nodes of degree `n + 1`.
* `TauCeti.lglInterpolant n u`: the interpolant of `u` at these nodes.
* `TauCeti.IsLegendreGalerkinSolution α n f U`: `U` solves the Legendre–Galerkin problem of
  degree `n + 1`.

## Main statements

* `TauCeti.lglNodes_strictMono`: the nodes are increasing.
* `TauCeti.mem_range_lglNodes_iff`: the nodes are `-1`, `1` and the zeros of `L_{n+1}'`.
* `TauCeti.eval_lglInterpolant_lglNodes`, `TauCeti.natDegree_lglInterpolant_le`,
  `TauCeti.eq_lglInterpolant_iff`: the interpolant is the only polynomial of degree at most `n + 1`
  with the values of the function at the nodes.
* `TauCeti.existsUnique_legendreGalerkin`: the Legendre–Galerkin problem has exactly one solution
  for `α ≥ 0`.

## References

* J. Shen, T. Tang and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics 41, Springer, 2011, Theorem 3.44, p. 137, for the
  nodes, and (4.10), p. 143, and (4.18), p. 145, for the method.

The proof of unique solvability is adapted from B. Braams, `lean-NASC`,
`NASC/TimeDependentGalerkin/Spectral.lean` (<https://github.com/bjbraams/lean-NASC>;
`existsUnique_legendreGalerkin`, stated there for arbitrary interpolation nodes).
-/

public section

noncomputable section

open MeasureTheory Polynomial Set
open TauCeti.OrthogonalPolynomials

namespace TauCeti

/-! ### The Legendre–Gauss–Lobatto nodes -/

/-- The `n + 2` Legendre–Gauss–Lobatto nodes of degree `n + 1`: `-1`, the zeros of `L_{n+1}'` in
increasing order, as the zeros of the monic Jacobi polynomial of degree `n` for `α = β = 1`, and
`1`. -/
def lglNodes (n : ℕ) : Fin (n + 2) → ℝ :=
  Fin.cons (-1) (Fin.snoc (α := fun _ ↦ ℝ) (zeros (jacobiMeasure 1 1) n) 1)

/-- The Legendre–Gauss–Lobatto nodes, unfolded. -/
theorem lglNodes_def (n : ℕ) : lglNodes n =
    Fin.cons (-1) (Fin.snoc (α := fun _ ↦ ℝ) (zeros (jacobiMeasure 1 1) n) 1) :=
  (rfl)

/-- The first node is `-1`. -/
@[simp]
theorem lglNodes_zero (n : ℕ) : lglNodes n 0 = -1 := by
  rw [lglNodes_def, Fin.cons_zero]

/-- The last node is `1`. -/
@[simp]
theorem lglNodes_last (n : ℕ) : lglNodes n (Fin.last (n + 1)) = 1 := by
  rw [lglNodes_def, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- The interior nodes are the zeros of the monic Jacobi polynomial of degree `n` for
`α = β = 1`. -/
@[simp]
theorem lglNodes_succ_castSucc (n : ℕ) (i : Fin n) :
    lglNodes n i.castSucc.succ = zeros (jacobiMeasure 1 1) n i := by
  rw [lglNodes_def, Fin.cons_succ, Fin.snoc_castSucc]

/-- The Jacobi measure for `α = β = 1` is an orthogonality measure. -/
private theorem isOrthogonalityMeasure_jacobiMeasure_one_one :
    IsOrthogonalityMeasure (jacobiMeasure 1 1) :=
  isOrthogonalityMeasure_jacobiMeasure (by norm_num) (by norm_num)

/-- The Jacobi measure for `α = β = 0`, Lebesgue measure on `(-1, 1)`, is an orthogonality
measure. -/
private theorem isOrthogonalityMeasure_jacobiMeasure_zero_zero :
    IsOrthogonalityMeasure (jacobiMeasure 0 0) :=
  isOrthogonalityMeasure_jacobiMeasure (by norm_num) (by norm_num)

/-- **The Legendre–Gauss–Lobatto nodes are increasing.** -/
theorem lglNodes_strictMono (n : ℕ) : StrictMono (lglNodes n) := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure_one_one
  have hmem (i : Fin n) : zeros (jacobiMeasure 1 1) n i ∈ Ioo (-1 : ℝ) 1 :=
    hμ.zeros_mem_Ioo ((ae_mem_Ioo_jacobiMeasure 1 1).mono fun _ hx ↦ Ioo_subset_Icc_self hx) n i
  rw [lglNodes_def, Fin.strictMono_cons]
  refine ⟨fun j ↦ ?_, Fin.strictMono_snoc (hμ.zeros_strictMono n) fun i ↦ (hmem i).2⟩
  induction j using Fin.lastCases with
  | last => rw [Fin.snoc_last]; norm_num
  | cast i => rw [Fin.snoc_castSucc]; exact (hmem i).1

/-- The Legendre–Gauss–Lobatto nodes lie in `[-1, 1]`. -/
theorem lglNodes_mem_Icc (n : ℕ) (i : Fin (n + 2)) : lglNodes n i ∈ Icc (-1 : ℝ) 1 :=
  ⟨(lglNodes_zero n).ge.trans ((lglNodes_strictMono n).monotone (Fin.zero_le i)),
    ((lglNodes_strictMono n).monotone (Fin.le_last i)).trans (lglNodes_last n).le⟩

/-- **The Legendre–Gauss–Lobatto nodes are the endpoints and the critical points of the Legendre
polynomial** of degree `n + 1`, here in its monic normalisation, the monic orthogonal polynomial of
Lebesgue measure on `(-1, 1)`. -/
theorem mem_range_lglNodes_iff {n : ℕ} {x : ℝ} :
    x ∈ range (lglNodes n) ↔
      x = -1 ∨ (derivative (monic (jacobiMeasure 0 0) (n + 1))).eval x = 0 ∨ x = 1 := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure_one_one
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [derivative_monic_jacobiMeasure (by norm_num) (by norm_num)]
  simp only [mem_range, Fin.exists_fin_succ (P := fun i ↦ lglNodes n i = x),
    Fin.exists_fin_succ' (P := fun i : Fin (n + 1) ↦ lglNodes n i.succ = x), lglNodes_zero,
    lglNodes_succ_castSucc, Fin.succ_last, lglNodes_last, eq_comm (a := (-1 : ℝ)),
    eq_comm (a := (1 : ℝ))]
  rw [← hμ.mem_roots_monic_iff]
  simp [hn, mem_roots (monic_ne_zero _ n), IsRoot.def]

/-! ### The interpolant -/

/-- The Lagrange interpolant of degree at most `n + 1` at the Legendre–Gauss–Lobatto nodes. -/
def lglInterpolant (n : ℕ) (u : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (lglNodes n) (u ∘ lglNodes n)

/-- The Legendre–Gauss–Lobatto interpolant, unfolded. -/
theorem lglInterpolant_def (n : ℕ) (u : ℝ → ℝ) :
    lglInterpolant n u = Lagrange.interpolate Finset.univ (lglNodes n) (u ∘ lglNodes n) :=
  (rfl)

/-- The interpolant has the values of the function at the nodes. -/
@[simp]
theorem eval_lglInterpolant_lglNodes (n : ℕ) (u : ℝ → ℝ) (i : Fin (n + 2)) :
    (lglInterpolant n u).eval (lglNodes n i) = u (lglNodes n i) :=
  Lagrange.eval_interpolate_at_node _ (lglNodes_strictMono n).injective.injOn (Finset.mem_univ i)

/-- The interpolant has the value of the function at `-1`. -/
@[simp]
theorem eval_neg_one_lglInterpolant (n : ℕ) (u : ℝ → ℝ) :
    (lglInterpolant n u).eval (-1) = u (-1) := by
  simpa only [lglNodes_zero] using eval_lglInterpolant_lglNodes n u 0

/-- The interpolant has the value of the function at `1`. -/
@[simp]
theorem eval_one_lglInterpolant (n : ℕ) (u : ℝ → ℝ) : (lglInterpolant n u).eval 1 = u 1 := by
  simpa only [lglNodes_last] using eval_lglInterpolant_lglNodes n u (Fin.last (n + 1))

/-- The interpolant has degree at most `n + 1`. -/
theorem natDegree_lglInterpolant_le (n : ℕ) (u : ℝ → ℝ) :
    (lglInterpolant n u).natDegree ≤ n + 1 := by
  have h := Lagrange.degree_interpolate_le (s := Finset.univ) (u ∘ lglNodes n)
    (lglNodes_strictMono n).injective.injOn
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact natDegree_le_of_degree_le h

/-- The interpolant is the only polynomial of degree at most `n + 1` with the values of the
function at the nodes. -/
theorem eq_lglInterpolant_iff {n : ℕ} {u : ℝ → ℝ} {p : ℝ[X]} :
    p = lglInterpolant n u ↔
      p.natDegree ≤ n + 1 ∧ ∀ i, p.eval (lglNodes n i) = u (lglNodes n i) := by
  refine ⟨fun h ↦ h ▸ ⟨natDegree_lglInterpolant_le n u, eval_lglInterpolant_lglNodes n u⟩,
    fun ⟨hp, hval⟩ ↦ ?_⟩
  refine Lagrange.eq_interpolate_of_eval_eq _ (lglNodes_strictMono n).injective.injOn ?_
    fun i _ ↦ hval i
  rw [Finset.card_univ, Fintype.card_fin]
  exact (natDegree_le_iff_degree_le.1 hp).trans_lt (by exact_mod_cast Nat.lt_succ_self (n + 1))

/-- A polynomial of degree at most `n + 1` is its own interpolant. -/
theorem lglInterpolant_eval_of_natDegree_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n + 1) :
    lglInterpolant n (fun x ↦ p.eval x) = p :=
  (eq_lglInterpolant_iff.2 ⟨hp, fun _ ↦ rfl⟩).symm

/-! ### The Legendre–Galerkin method -/

/-- `U` solves the Legendre–Galerkin problem of degree `N = n + 1` for `-u'' + α u = f`,
`u(±1) = 0`: it has degree at most `N`, vanishes at `±1`, and satisfies
`∫ (U' v' + α U v) = ∫ (I_N f) v` over `(-1, 1)` for every polynomial `v` of degree at most `N`
that vanishes at `±1`, where `I_N f` is the Legendre–Gauss–Lobatto interpolant of the load. -/
def IsLegendreGalerkinSolution (α : ℝ) (n : ℕ) (f : ℝ → ℝ) (U : ℝ[X]) : Prop :=
  U.natDegree ≤ n + 1 ∧ U.eval (-1) = 0 ∧ U.eval 1 = 0 ∧ ∀ v : ℝ[X], v.natDegree ≤ n + 1 →
    v.eval (-1) = 0 → v.eval 1 = 0 →
      ∫ x in (-1 : ℝ)..1, ((derivative U).eval x * (derivative v).eval x +
          α * U.eval x * v.eval x) =
        ∫ x in (-1 : ℝ)..1, (lglInterpolant n f).eval x * v.eval x

/-- The Legendre–Galerkin problem, unfolded. -/
theorem isLegendreGalerkinSolution_iff {α : ℝ} {n : ℕ} {f : ℝ → ℝ} {U : ℝ[X]} :
    IsLegendreGalerkinSolution α n f U ↔
      U.natDegree ≤ n + 1 ∧ U.eval (-1) = 0 ∧ U.eval 1 = 0 ∧ ∀ v : ℝ[X], v.natDegree ≤ n + 1 →
        v.eval (-1) = 0 → v.eval 1 = 0 →
          ∫ x in (-1 : ℝ)..1, ((derivative U).eval x * (derivative v).eval x +
              α * U.eval x * v.eval x) =
            ∫ x in (-1 : ℝ)..1, (lglInterpolant n f).eval x * v.eval x :=
  Iff.rfl

/-- The form `∫ p q` over `[-1, 1]` on real polynomials, the pairing of the Jacobi measure for
`α = β = 0`. -/
private def legendreForm : LinearMap.BilinForm ℝ ℝ[X] :=
  LinearMap.mk₂ ℝ (pairing (jacobiMeasure 0 0))
    (pairing_add_left isOrthogonalityMeasure_jacobiMeasure_zero_zero.integrable_pow)
    (pairing_smul_left _)
    (pairing_add_right isOrthogonalityMeasure_jacobiMeasure_zero_zero.integrable_pow)
    (pairing_smul_right _)

private theorem legendreForm_apply (p q : ℝ[X]) :
    legendreForm p q = pairing (jacobiMeasure 0 0) p q :=
  rfl

/-- The form `∫ (p' q' + α p q)` over `[-1, 1]` on real polynomials. -/
private def galerkinForm (α : ℝ) : LinearMap.BilinForm ℝ ℝ[X] :=
  legendreForm.comp derivative derivative + α • legendreForm

private theorem galerkinForm_apply (α : ℝ) (p q : ℝ[X]) :
    galerkinForm α p q = pairing (jacobiMeasure 0 0) (derivative p) (derivative q) +
      α * pairing (jacobiMeasure 0 0) p q := by
  simp [galerkinForm, LinearMap.BilinForm.comp_apply, legendreForm_apply]

private theorem integral_eq_galerkinForm (α : ℝ) (p q : ℝ[X]) :
    ∫ x in (-1 : ℝ)..1, ((derivative p).eval x * (derivative q).eval x +
        α * p.eval x * q.eval x) = galerkinForm α p q := by
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, galerkinForm_apply, pairing_jacobiMeasure_zero_zero,
    pairing_jacobiMeasure_zero_zero]

/-- For `α ≥ 0` the form is positive at a nonzero polynomial that vanishes at `-1`. -/
private theorem galerkinForm_self_pos {α : ℝ} (hα : 0 ≤ α) {p : ℝ[X]} (hp : p ≠ 0)
    (h : p.eval (-1) = 0) : 0 < galerkinForm α p p := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure_zero_zero
  have hd : derivative p ≠ 0 := by
    intro hd
    have hC := eq_C_of_derivative_eq_zero hd
    rw [hC, eval_C] at h
    exact hp (by rw [hC, h, C_0])
  rw [galerkinForm_apply]
  exact add_pos_of_pos_of_nonneg (hμ.pairing_self_pos hd)
    (mul_nonneg hα (pairing_self_nonneg _ _))

/-- **The Legendre–Galerkin problem is uniquely solvable**: for `α ≥ 0` and every function `f` it
has exactly one solution of degree at most `n + 1`. -/
theorem existsUnique_legendreGalerkin {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (f : ℝ → ℝ) :
    ∃! U, IsLegendreGalerkinSolution α n f U := by
  -- The trial space of polynomials of degree at most `n + 1` that vanish at `±1`.
  let V : Submodule ℝ ℝ[X] := degreeLE ℝ (n + 1 : ℕ) ⊓ (leval (-1 : ℝ)).ker ⊓ (leval (1 : ℝ)).ker
  have hV (p : ℝ[X]) : p ∈ V ↔ p.natDegree ≤ n + 1 ∧ p.eval (-1) = 0 ∧ p.eval 1 = 0 := by
    simp only [V, Submodule.mem_inf, mem_degreeLE, LinearMap.mem_ker, leval_apply, and_assoc,
      natDegree_le_iff_degree_le]
  have : FiniteDimensional ℝ (degreeLE ℝ (n + 1 : ℕ)) := by
    rw [← degreeLT_succ_eq_degreeLE]
    exact (degreeLTEquiv ℝ _).symm.finiteDimensional
  have : FiniteDimensional ℝ V :=
    Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left)
  -- The form is positive definite on the trial space, hence nondegenerate.
  let B : LinearMap.BilinForm ℝ V := (galerkinForm α).comp V.subtype V.subtype
  have hB : B.Nondegenerate := by
    have hpos (p : V) (hp : p ≠ 0) : 0 < B p p := by
      simp only [B, LinearMap.BilinForm.comp_apply, Submodule.subtype_apply]
      exact galerkinForm_self_pos hα (fun h ↦ hp (Subtype.ext h)) ((hV p).1 p.property).2.1
    constructor <;> intro p hp <;> by_contra h <;> exact (hpos p h).ne' (hp p)
  -- The load is a linear functional on the trial space.
  let L : Module.Dual ℝ V := (legendreForm (lglInterpolant n f)).comp V.subtype
  have hsol (U : V) : IsLegendreGalerkinSolution α n f U ↔ B.toDual hB U = L := by
    obtain ⟨hdeg, hl, hr⟩ := (hV U).1 U.property
    simp only [isLegendreGalerkinSolution_iff, hdeg, hl, hr, true_and, integral_eq_galerkinForm,
      ← pairing_jacobiMeasure_zero_zero, LinearMap.ext_iff, LinearMap.BilinForm.toDual_def,
      B, LinearMap.BilinForm.comp_apply, L, LinearMap.comp_apply, Submodule.subtype_apply,
      legendreForm_apply]
    refine ⟨fun h v ↦ ?_, fun h v hv hvl hvr ↦ ?_⟩
    · obtain ⟨hv, hvl, hvr⟩ := (hV v).1 v.property
      exact h v hv hvl hvr
    · exact h ⟨v, (hV v).2 ⟨hv, hvl, hvr⟩⟩
  refine ⟨(B.toDual hB).symm L, (hsol _).2 ((B.toDual hB).apply_symm_apply L), fun U hU ↦ ?_⟩
  have hUV : U ∈ V := (hV U).2 ⟨hU.1, hU.2.1, hU.2.2.1⟩
  exact congrArg Subtype.val ((B.toDual hB).eq_symm_apply.2 ((hsol ⟨U, hUV⟩).1 hU))

end TauCeti
