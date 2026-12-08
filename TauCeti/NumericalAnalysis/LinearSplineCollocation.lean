/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Normed.Operator.Compact.CollectivelyCompact
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.Normed.Operator.ProjectionMethod
import TauCeti.Order.Fin.Basic

/-!
# Piecewise linear interpolation and collocation with linear splines

Let `a = t₀ < t₁ < ⋯ < t_N = b` be a mesh of `[a, b]`. Piecewise linear interpolation sends a
continuous function `φ` on `[a, b]` to the continuous function that agrees with `φ` at the nodes
`tᵢ` and is affine on every cell `[tᵢ, tᵢ₊₁]`. On `C([a, b], 𝕜)` with the sup norm it is a
projection of norm at most `1`, and the interpolation error is at most the oscillation of `φ`
over a cell. So on meshes whose widths tend to `0` the interpolation operators `Pₙ` converge
pointwise to the identity.

This is what the collocation method for the second-kind equation `φ - A φ = f` needs: it asks
for a piecewise linear `φₙ` satisfying the equation at the nodes, that is
`φₙ - Pₙ A φₙ = Pₙ f`. For a compact operator `A`, pointwise convergence of `Pₙ` gives
`‖A - Pₙ A‖ → 0`, and the projection method then shows that for `1 - A` injective the
collocation equations are eventually uniquely solvable, with uniformly bounded inverses, and that
`‖φₙ - φ‖ ≤ C ‖Pₙ φ - φ‖`: the collocation solution converges as fast as the interpolant of the
exact solution.

## Main definitions

* `TauCeti.IsPiecewiseLinearInterpolation hab t P`: the operator `P` on `C([a, b], 𝕜)` is
  piecewise linear interpolation on the mesh `t`.
* `TauCeti.pwLinearInterpolation 𝕜 hab t`: the piecewise linear interpolation operator.

## Main results

* `TauCeti.isPiecewiseLinearInterpolation_iff_eq_pwLinearInterpolation`: on a mesh of `[a, b]`,
  `pwLinearInterpolation` is the only piecewise linear interpolation operator.
* `TauCeti.IsPiecewiseLinearInterpolation.comp_self`,
  `TauCeti.IsPiecewiseLinearInterpolation.norm_le_one`: it is a projection of norm at most `1`.
* `TauCeti.IsPiecewiseLinearInterpolation.norm_sub_le`: the interpolation error is at most the
  oscillation of `φ` over distances up to the mesh width.
* `TauCeti.tendsto_pwLinearInterpolation`: on meshes whose widths tend to `0` the interpolation
  operators converge pointwise to the identity.
* `TauCeti.pwLinear_collocation_tendsto`: convergence of collocation with linear splines.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Theorem 13.10 and the
  discussion before Theorem 13.14.
* K. E. Atkinson, *The Numerical Solution of Integral Equations of the Second Kind*, Cambridge
  University Press, 1997, Section 3.2.
-/

public section

noncomputable section

open Set Filter Topology Metric

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {a b : ℝ} {N : ℕ}

/-- The operator `P` on `C([a, b], 𝕜)` is **piecewise linear interpolation** on the mesh `t`:
on every cell `[t i.castSucc, t i.succ]`, `P φ` is the affine function that agrees with `φ` at the
two endpoints. Values of `φ` at the nodes are read through `Set.IccExtend`. -/
def IsPiecewiseLinearInterpolation (hab : a ≤ b) (t : Fin (N + 1) → ℝ)
    (P : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)) : Prop :=
  ∀ (φ : C(Icc a b, 𝕜)) (i : Fin N) (s : Icc a b), t i.castSucc ≤ s → (s : ℝ) ≤ t i.succ →
    P φ s = (((t i.succ - s) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) *
        IccExtend hab φ (t i.castSucc) +
      (((s - t i.castSucc) / (t i.succ - t i.castSucc) : ℝ) : 𝕜) * IccExtend hab φ (t i.succ)

/-- A convex combination of two points of a closed ball, with the weights of a point `y` of the
interval `[x, z]`, lies in that ball. -/
private lemma mem_closedBall_of_le_of_le {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z)
    {u v c : 𝕜} {r : ℝ} (hu : u ∈ closedBall c r) (hv : v ∈ closedBall c r) :
    (((z - y) / (z - x) : ℝ) : 𝕜) * u + (((y - x) / (z - x) : ℝ) : 𝕜) * v ∈ closedBall c r := by
  rw [← RCLike.real_smul_eq_coe_mul, ← RCLike.real_smul_eq_coe_mul]
  refine convex_closedBall c r hu hv (div_nonneg (by linarith) (by linarith))
    (div_nonneg (by linarith) (by linarith)) ?_
  field_simp [(sub_pos.2 hxz).ne']
  ring

section Mesh

variable {t : Fin (N + 1) → ℝ} {P Q : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)}

/-- Every point of `[a, b]` lies in a cell of a mesh of `[a, b]`. -/
private lemma exists_cell (hab : a < b) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    (s : Icc a b) : ∃ i : Fin N, t i.castSucc ≤ s ∧ (s : ℝ) ≤ t i.succ := by
  refine Fin.exists_apply_castSucc_le_and_le_apply_succ ?_ t (ht0 ▸ s.property.1)
    (ht1 ▸ s.property.2)
  rintro rfl
  exact hab.ne (ht0.symm.trans ht1)

/-- A piecewise linear interpolant agrees with the function at the nodes of a mesh. -/
theorem IsPiecewiseLinearInterpolation.iccExtend_apply_node (hab : a < b) (ht : StrictMono t)
    (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) (hP : IsPiecewiseLinearInterpolation hab.le t P)
    (φ : C(Icc a b, 𝕜)) (j : Fin (N + 1)) :
    IccExtend hab.le (P φ) (t j) = IccExtend hab.le φ (t j) := by
  have hmem (k : Fin (N + 1)) : t k ∈ Icc a b :=
    ⟨ht0 ▸ ht.monotone (Fin.zero_le k), ht1 ▸ ht.monotone (Fin.le_last k)⟩
  rw [IccExtend_of_mem _ _ (hmem j)]
  -- `t j` is the left end of a cell, or the right end of the last cell
  obtain ⟨i, hj | hj⟩ : ∃ i : Fin N, j = i.castSucc ∨ j = i.succ := by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · exact ⟨i, Or.inl rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero ?_
        rintro rfl
        exact hab.ne (ht0.symm.trans ht1)
      exact ⟨Fin.last m, Or.inr (Fin.succ_last m).symm⟩
  all_goals
    have hne : t i.succ - t i.castSucc ≠ 0 := (sub_pos.2 (ht i.castSucc_lt_succ)).ne'
    subst hj
  · rw [hP φ i ⟨_, hmem _⟩ le_rfl (ht.monotone i.castSucc_le_succ)]
    simp only [sub_self, zero_div, div_self hne, RCLike.ofReal_zero, RCLike.ofReal_one, zero_mul,
      one_mul, add_zero]
  · rw [hP φ i ⟨_, hmem _⟩ (ht.monotone i.castSucc_le_succ) le_rfl]
    simp only [sub_self, zero_div, div_self hne, RCLike.ofReal_zero, RCLike.ofReal_one, zero_mul,
      one_mul, zero_add]

/-- If the values of `φ` at the two ends of each cell lie in a closed ball, so does the value of
its piecewise linear interpolant at any point of that cell. -/
private lemma IsPiecewiseLinearInterpolation.apply_mem_closedBall (hab : a < b)
    (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    (hP : IsPiecewiseLinearInterpolation hab.le t P) (φ : C(Icc a b, 𝕜)) (s : Icc a b) {c : 𝕜}
    {r : ℝ} (h : ∀ i : Fin N, t i.castSucc ≤ s → (s : ℝ) ≤ t i.succ →
      IccExtend hab.le φ (t i.castSucc) ∈ closedBall c r ∧
        IccExtend hab.le φ (t i.succ) ∈ closedBall c r) :
    P φ s ∈ closedBall c r := by
  obtain ⟨i, hi₁, hi₂⟩ := exists_cell hab ht0 ht1 s
  rw [hP φ i s hi₁ hi₂]
  exact mem_closedBall_of_le_of_le hi₁ hi₂ (ht i.castSucc_lt_succ) (h i hi₁ hi₂).1
    (h i hi₁ hi₂).2

/-- Piecewise linear interpolation on a mesh is a projection. -/
theorem IsPiecewiseLinearInterpolation.comp_self (hab : a < b) (ht : StrictMono t)
    (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) (hP : IsPiecewiseLinearInterpolation hab.le t P) :
    P ∘L P = P := by
  ext φ s
  obtain ⟨i, hi₁, hi₂⟩ := exists_cell hab ht0 ht1 s
  rw [ContinuousLinearMap.comp_apply, hP _ i s hi₁ hi₂, hP φ i s hi₁ hi₂,
    hP.iccExtend_apply_node hab ht ht0 ht1, hP.iccExtend_apply_node hab ht ht0 ht1]

/-- Piecewise linear interpolation on a mesh has operator norm at most `1`. -/
theorem IsPiecewiseLinearInterpolation.norm_le_one (hab : a < b) (ht : StrictMono t)
    (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) (hP : IsPiecewiseLinearInterpolation hab.le t P) :
    ‖P‖ ≤ 1 := by
  refine P.opNorm_le_bound zero_le_one fun φ ↦ ?_
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg φ)]
  intro s
  have hnode (x : ℝ) : IccExtend hab.le φ x ∈ closedBall 0 ‖φ‖ := by
    rw [mem_closedBall_zero_iff, IccExtend_apply]
    exact φ.norm_coe_le_norm _
  simpa using hP.apply_mem_closedBall hab ht ht0 ht1 φ s fun _ _ _ ↦ ⟨hnode _, hnode _⟩

/-- **Error of piecewise linear interpolation.** If every cell of the mesh has width at most
`h` and `φ` varies by at most `ε` over distances at most `h`, then the interpolant is within `ε`
of `φ` in the sup norm. -/
theorem IsPiecewiseLinearInterpolation.norm_sub_le (hab : a < b) (ht : StrictMono t)
    (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b) (hP : IsPiecewiseLinearInterpolation hab.le t P)
    {φ : C(Icc a b, 𝕜)} {h ε : ℝ} (hwidth : ∀ i : Fin N, t i.succ - t i.castSucc ≤ h)
    (hφ : ∀ s s' : Icc a b, |(s : ℝ) - s'| ≤ h → ‖φ s - φ s'‖ ≤ ε) :
    ‖P φ - φ‖ ≤ ε := by
  obtain ⟨s₀⟩ : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.2 hab.le⟩⟩
  have hε : 0 ≤ ε := by
    obtain ⟨i, hi₁, hi₂⟩ := exists_cell hab ht0 ht1 s₀
    have h0 : (0 : ℝ) ≤ h := (sub_nonneg.2 (hi₁.trans hi₂)).trans (hwidth i)
    simpa using hφ s₀ s₀ (by simpa using h0)
  have hmem (k : Fin (N + 1)) : t k ∈ Icc a b :=
    ⟨ht0 ▸ ht.monotone (Fin.zero_le k), ht1 ▸ ht.monotone (Fin.le_last k)⟩
  rw [ContinuousMap.norm_le _ hε]
  intro s
  rw [ContinuousMap.sub_apply, ← dist_eq_norm, ← mem_closedBall]
  refine hP.apply_mem_closedBall hab ht ht0 ht1 φ s fun i hi₁ hi₂ ↦ ⟨?_, ?_⟩ <;>
    rw [mem_closedBall, dist_eq_norm, IccExtend_of_mem _ _ (hmem _)] <;>
    refine hφ _ _ (abs_le.2 ⟨?_, ?_⟩) <;> dsimp only <;> linarith [hwidth i]

/-- A piecewise linear interpolation operator on a mesh is determined by the mesh. -/
theorem IsPiecewiseLinearInterpolation.unique (hab : a < b) (ht0 : t 0 = a)
    (ht1 : t (Fin.last N) = b) (hP : IsPiecewiseLinearInterpolation hab.le t P)
    (hQ : IsPiecewiseLinearInterpolation hab.le t Q) : P = Q := by
  ext φ s
  obtain ⟨i, hi₁, hi₂⟩ := exists_cell hab ht0 ht1 s
  rw [hP φ i s hi₁ hi₂, hQ φ i s hi₁ hi₂]

end Mesh

section Construction

/-- The ramp on `[a, b]` rising linearly from `0` at `x` to `1` at `z`, constant outside. -/
private def ramp (x z : ℝ) : C(Icc a b, 𝕜) :=
  ⟨fun s ↦ ((max 0 (min 1 ((s - x) / (z - x))) : ℝ) : 𝕜), by fun_prop⟩

private lemma ramp_apply (x z : ℝ) (s : Icc a b) :
    ramp (𝕜 := 𝕜) x z s = ((max 0 (min 1 ((s - x) / (z - x))) : ℝ) : 𝕜) :=
  rfl

variable (𝕜) in
/-- The **piecewise linear interpolation** operator on the mesh `t` of `[a, b]`,
`φ ↦ φ(t₀) + ∑ᵢ (φ(tᵢ₊₁) - φ(tᵢ)) rᵢ`, where the ramp `rᵢ` rises linearly from `0` at `tᵢ` to
`1` at `tᵢ₊₁` and is constant outside the cell. Nodes are evaluated through `Set.projIcc`. For a
strictly increasing `t` it is piecewise linear interpolation
(`TauCeti.isPiecewiseLinearInterpolation_pwLinearInterpolation`). -/
def pwLinearInterpolation (hab : a ≤ b) (t : Fin (N + 1) → ℝ) :
    C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜) :=
  (ContinuousMap.evalCLM 𝕜 (projIcc a b hab (t 0))).smulRight 1 +
    ∑ i : Fin N, ContinuousLinearMap.smulRight
      (ContinuousMap.evalCLM 𝕜 (projIcc a b hab (t i.succ)) -
        ContinuousMap.evalCLM 𝕜 (projIcc a b hab (t i.castSucc)))
      (ramp (t i.castSucc) (t i.succ))

/-- For a strictly increasing `t`, `pwLinearInterpolation 𝕜 hab t` is piecewise linear
interpolation on `t`. -/
theorem isPiecewiseLinearInterpolation_pwLinearInterpolation (hab : a ≤ b)
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) :
    IsPiecewiseLinearInterpolation hab t (pwLinearInterpolation 𝕜 hab t) := by
  intro φ j s hs₁ hs₂
  -- `Set.IccExtend` is by definition composition with `Set.projIcc`
  have hext (x : ℝ) : IccExtend hab φ x = φ (projIcc a b hab x) := rfl
  set g : Fin (N + 1) → 𝕜 := fun k ↦ φ (projIcc a b hab (t k)) with hg
  set c : Fin N → 𝕜 := fun i ↦ g i.succ - g i.castSucc
  set r : Fin N → 𝕜 := fun i ↦ ramp (t i.castSucc) (t i.succ) s
  have hpos : 0 < t j.succ - t j.castSucc := sub_pos.2 (ht j.castSucc_lt_succ)
  set lam : ℝ := (s - t j.castSucc) / (t j.succ - t j.castSucc) with hlam
  have hlam₀ : 0 ≤ lam := div_nonneg (by linarith) hpos.le
  have hlam₁ : lam ≤ 1 := (div_le_one hpos).2 (by linarith)
  have happly : pwLinearInterpolation 𝕜 hab t φ s = g 0 + ∑ i, c i * r i := by
    simp [pwLinearInterpolation, hg, c, r, ContinuousMap.sum_apply]
  -- the ramps of the cells to the left of `s` are `1`, those to the right are `0`
  have hr : ∀ i, i ≠ j → c i * r i - (if i ∈ Finset.Iic j then c i else 0) = 0 := by
    intro i hij
    rcases hij.lt_or_gt with hij | hij
    · have h1 : t i.succ ≤ t j.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 hij)
      have h2 : 1 ≤ (s - t i.castSucc) / (t i.succ - t i.castSucc) :=
        (one_le_div (sub_pos.2 (ht i.castSucc_lt_succ))).2 (by linarith)
      simp [r, ramp_apply, min_eq_left h2, hij.le]
    · have h1 : t j.succ ≤ t i.castSucc := ht.monotone (Fin.succ_le_castSucc_iff.2 hij)
      have h2 : (s - t i.castSucc) / (t i.succ - t i.castSucc) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 (ht i.castSucc_lt_succ)).le
      simp [r, ramp_apply, min_eq_right (h2.trans zero_le_one), max_eq_left h2, hij.not_ge]
  have hsum : ∑ i, c i * r i = (g j.succ - g 0) + c j * ((lam : 𝕜) - 1) := by
    have hrj : r j = lam := by
      simp only [r, ramp_apply]
      rw [← hlam, min_eq_right hlam₁, max_eq_right hlam₀]
    have key := Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij ↦ hr i hij
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Fin.sum_Iic_sub] at key
    simp only [Finset.mem_Iic, le_refl, ↓reduceIte, hrj] at key
    linear_combination key
  have hweight : (t j.succ - s) / (t j.succ - t j.castSucc) = 1 - lam := by
    rw [hlam, eq_sub_iff_add_eq, ← add_div]
    exact (div_eq_one_iff_eq hpos.ne').2 (by ring)
  rw [happly, hsum, hweight, hext, hext]
  simp only [c, g]
  push_cast
  ring

/-- On a mesh of `[a, b]`, an operator is piecewise linear interpolation exactly when it is
`pwLinearInterpolation 𝕜 hab.le t`. -/
theorem isPiecewiseLinearInterpolation_iff_eq_pwLinearInterpolation (hab : a < b)
    {t : Fin (N + 1) → ℝ} (ht : StrictMono t) (ht0 : t 0 = a) (ht1 : t (Fin.last N) = b)
    {P : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)} :
    IsPiecewiseLinearInterpolation hab.le t P ↔ P = pwLinearInterpolation 𝕜 hab.le t :=
  ⟨fun hP ↦ hP.unique hab ht0 ht1 (isPiecewiseLinearInterpolation_pwLinearInterpolation _ ht),
    fun h ↦ h ▸ isPiecewiseLinearInterpolation_pwLinearInterpolation _ ht⟩

end Construction

/-- **Convergence of piecewise linear interpolation.** On meshes of `[a, b]` whose widths tend to
`0`, the piecewise linear interpolation operators are projections of norm at most `1` and converge
pointwise to the identity on `C([a, b], 𝕜)`. -/
theorem tendsto_pwLinearInterpolation (hab : a < b) {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    {t : (n : ι) → Fin (N n + 1) → ℝ} (ht : ∀ n, StrictMono (t n)) (ht0 : ∀ n, t n 0 = a)
    (ht1 : ∀ n, t n (Fin.last (N n)) = b)
    (hwidth : ∀ ε > 0, ∀ᶠ n in l, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε)
    {P : ι → C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)}
    (hP : ∀ n, IsPiecewiseLinearInterpolation hab.le (t n) (P n)) :
    (∀ n, P n ∘L P n = P n ∧ ‖P n‖ ≤ 1) ∧ ∀ φ, Tendsto (fun n ↦ P n φ) l (𝓝 φ) := by
  refine ⟨fun n ↦ ⟨(hP n).comp_self hab (ht n) (ht0 n) (ht1 n),
    (hP n).norm_le_one hab (ht n) (ht0 n) (ht1 n)⟩, fun φ ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- `φ` is uniformly continuous on the compact interval
  obtain ⟨δ, hδ, hφ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) (ε / 2) (half_pos hε)
  filter_upwards [hwidth (δ / 2) (half_pos hδ)] with n hn
  refine ((hP n).norm_sub_le hab (ht n) (ht0 n) (ht1 n) hn fun s s' hss' ↦ ?_).trans_lt
    (half_lt_self hε) |> (dist_eq_norm _ _).trans_lt
  have hd : dist s s' < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    linarith
  simpa only [dist_eq_norm] using (hφ hd).le

/-- **Collocation with linear splines.** Let `A` be a compact operator on `C([a, b], 𝕜)` with
`1 - A` injective, and let `Pₙ` be piecewise linear interpolation on meshes of `[a, b]` whose
widths tend to `0`. Then for large `n` the collocation equation `φₙ - Pₙ A φₙ = Pₙ f` is uniquely
solvable, the inverses of `1 - Pₙ A` are uniformly bounded, and the collocation solution
`φₙ = (1 - Pₙ A)⁻¹ (Pₙ f)` of `φ - A φ = f` satisfies `‖φₙ - φ‖ ≤ C ‖Pₙ φ - φ‖`. -/
theorem pwLinear_collocation_tendsto (hab : a < b) {N : ℕ → ℕ}
    {t : (n : ℕ) → Fin (N n + 1) → ℝ} (ht : ∀ n, StrictMono (t n)) (ht0 : ∀ n, t n 0 = a)
    (ht1 : ∀ n, t n (Fin.last (N n)) = b)
    (hwidth : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε)
    {P : ℕ → C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)}
    (hP : ∀ n, IsPiecewiseLinearInterpolation hab.le (t n) (P n))
    {A : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)} (hA : IsCompactOperator A)
    (hinj : Function.Injective (1 - A : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜))) :
    ∃ C : ℝ, ∀ᶠ n in atTop, IsUnit (1 - P n ∘L A) ∧ ‖Ring.inverse (1 - P n ∘L A)‖ ≤ C ∧
      ∀ φ f : C(Icc a b, 𝕜), φ - A φ = f →
        ‖Ring.inverse (1 - P n ∘L A) (P n f) - φ‖ ≤ C * ‖P n φ - φ‖ := by
  obtain ⟨hproj, hpt⟩ := tendsto_pwLinearInterpolation hab ht ht0 ht1 hwidth hP
  -- `‖A - Pₙ A‖ → 0` since `A` is compact and `Pₙ → 1` pointwise
  have hconv : Tendsto (fun n ↦ ‖A - P n ∘L A‖) atTop (𝓝 0) := by
    refine (hA.tendsto_norm_sub_comp (L₀ := ContinuousLinearMap.id 𝕜 _) hpt).congr fun n ↦ ?_
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, norm_sub_rev]
  have hunit : IsUnit ((1 : 𝕜) • (1 : C(Icc a b, 𝕜) →L[𝕜] C(Icc a b, 𝕜)) - A) := by
    rw [one_smul]
    exact hA.isUnit_one_sub_iff_injective.2 hinj
  obtain ⟨C, hC⟩ := exists_projection_secondKind_bounds (fun n ↦ (hproj n).1) hconv hunit
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  simp only [one_smul] at hn
  obtain ⟨hu, hbound, hsol⟩ := hn
  refine ⟨hu, hbound, fun φ f hφf ↦ ?_⟩
  obtain ⟨-, -, -, herr⟩ := hsol φ f (by simpa using hφf)
  rw [norm_sub_rev, norm_sub_rev (P n φ)]
  refine herr.trans ?_
  rw [norm_one, one_mul]
  exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

end TauCeti
