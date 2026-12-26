/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Hoffman's error bound for systems of linear inequalities

Let `A` be a real `m × n` matrix. **Hoffman's error bound**
(`TauCeti.exists_infDist_le_mul_norm_posPart`) states that there exists a single constant `L ≥ 0`,
depending only on `A`, such that for every right-hand side `b : m → ℝ` whose polyhedral solution
set `S(b) = {x | A *ᵥ x ≤ b}` is nonempty and for every `x : n → ℝ`,
`Metric.infDist x S(b) ≤ L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖`.

More generally, the same bound holds in any real seminormed space `E` for any finite family of
linear functionals `a : m → Module.Dual ℝ E` (`TauCeti.exists_mem_norm_sub_le_mul_norm_posPart_dual`
and `TauCeti.exists_infDist_le_mul_norm_posPart_dual`), with an explicit feasible witness `u`
attaining the bound, for any norm on the residual space `m → ℝ`, and for mixed systems of linear
inequalities and equations (`TauCeti.exists_infDist_le_mul_norm_posPart_mulVec_eq`). As a
consequence, the polyhedral solution-set map `b ↦ {x | A *ᵥ x ≤ b}` is globally Lipschitz in the
Hausdorff metric on its domain of feasibility (`TauCeti.exists_hausdorffDist_mulVec_le_le`).

The homogeneous case for a polyhedral cone and arbitrary test functionals over a linearly ordered
field is proved in `TauCeti.Geometry.Convex.Cone.ErrorBound` and is not duplicated here.

## Proof outline

The proof follows Dontchev and Rockafellar (Lemma 3C.4):

1. **Conic Carathéodory theorem** (`TauCeti.exists_subset_linearIndependent_nonneg_sum_eq`):
   over any linearly ordered field `K`, any nonnegative linear combination of a finite family of
   vectors can be rewritten as a nonnegative linear combination of a linearly independent subfamily.
2. **Active-row normal cone in a Hilbert space**
   (`TauCeti.exists_linearIndependent_active_nonneg_sum_eq_sub`): at the Euclidean nearest point
   `u` of `S(b) = {z | ∀ i, ⟪a i, z⟫_ℝ ≤ b i}` to `x`, the variational inequality
   `⟪x - u, z - u⟫_ℝ ≤ 0` implies that `⟪x - u, d⟫_ℝ ≤ 0` on the cone of directions `d` satisfying
   `⟪a i, d⟫_ℝ ≤ 0` for all active constraints `i` (where `⟪a i, u⟫_ℝ = b i`). By Farkas' lemma
   (`TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq`) and conic Carathéodory,
   `x - u = ∑ i ∈ J, w i • a i` with `w ≥ 0` on a linearly independent active subfamily `J`.
3. **Uniform constant over linearly independent subfamilies**
   (`TauCeti.exists_mem_norm_sub_le_mul_norm_posPart_inner`): each linearly independent subfamily
   `J` yields an anti-Lipschitz linear combination map `(J → ℝ) →ₗ[ℝ] H`, bounding `∑ i ∈ J, w i`
   by `C_J * ‖x - u‖`. Pairing `x - u` with itself gives
   `‖x - u‖ ^ 2 ≤ C_J * ‖x - u‖ * ‖(⟪a ·, x⟫_ℝ - b)₊‖`; summing `C_J` over the finitely many
   linearly independent subsets `J ⊆ m` yields a constant `L` independent of `b` and `x`.
4. **General seminormed spaces** (`TauCeti.exists_mem_norm_sub_le_mul_norm_posPart_dual`):
   the quotient `E ⧸ ker (LinearMap.pi a)` is finite-dimensional. Applying the Hilbert-space bound
   on `EuclideanSpace ℝ (Fin d)` and lifting back along a finite basis section gives a feasible
   witness `u ∈ E` with `‖x - u‖ ≤ L * ‖(a · x - b)₊‖` without assuming finite-dimensionality,
   completeness, or continuity of the functionals.

## Main declarations

* `TauCeti.exists_subset_linearIndependent_nonneg_sum_eq`: Carathéodory's theorem for finitely
  generated cones over a linearly ordered field.
* `TauCeti.exists_linearIndependent_active_nonneg_sum_eq_sub`: active-row conic representation of
  `x - u` at a nearest point `u` in a real Hilbert space.
* `TauCeti.exists_mem_norm_sub_le_mul_norm_posPart_inner`: Hoffman's error bound in a real Hilbert
  space.
* `TauCeti.exists_mem_norm_sub_le_mul_norm_posPart_dual` and
  `TauCeti.exists_infDist_le_mul_norm_posPart_dual`: Hoffman's error bound in an arbitrary real
  seminormed space for finitely many linear functionals.
* `TauCeti.exists_infDist_le_mul_norm_posPart`: Hoffman's error bound for real matrix inequality
  systems `A *ᵥ x ≤ b`.
* `TauCeti.exists_infDist_le_mul_norm_posPart_mulVec_eq`: Hoffman's error bound for mixed systems
  of linear inequalities and equations `A *ᵥ x ≤ b ∧ B *ᵥ x = c`.
* `TauCeti.exists_hausdorffDist_mulVec_le_le`: global Hausdorff Lipschitz stability of the
  polyhedral solution-set map `b ↦ {x | A *ᵥ x ≤ b}`.

## References

* A. J. Hoffman, *On approximate solutions of systems of linear inequalities*, Journal of Research
  of the National Bureau of Standards 49 (1952), 263–265.
* A. L. Dontchev and R. T. Rockafellar, *Implicit Functions and Solution Mappings*, 2nd ed.,
  Springer, 2014, Lemma 3C.4 (p. 150).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace TauCeti

/-! ### Conic Carathéodory theorem -/

section Caratheodory

variable {ι K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- One reduction step for conic Carathéodory: if a strictly positive linear combination of
`v` on `s` is linearly dependent, it equals a nonnegative combination on a proper subset of `s`. -/
private theorem exists_ssubset_nonneg_sum_eq_of_not_linearIndependent
    {s : Finset ι} {v : ι → V} {w : ι → K} (hw : ∀ i ∈ s, 0 < w i)
    (hdep : ¬ LinearIndependent K (fun i : s ↦ v i.val)) :
    ∃ u ⊂ s, ∃ w' : ι → K, (∀ i ∈ u, 0 ≤ w' i) ∧
      ∑ i ∈ u, w' i • v i = ∑ i ∈ s, w i • v i := by
  classical
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c₀, hsum₀, i₀, hi₀⟩ := hdep
  obtain ⟨c, hsum, i₁, hi₁⟩ :
      ∃ c : s → K, ∑ i : s, c i • v i.val = 0 ∧ ∃ i₁ : s, 0 < c i₁ := by
    rcases lt_or_gt_of_ne hi₀ with hlt | hgt
    · refine ⟨-c₀, ?_, i₀, neg_pos.mpr hlt⟩
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hsum₀, neg_zero]
    · exact ⟨c₀, hsum₀, i₀, hgt⟩
  let P : Finset s := Finset.univ.filter fun i ↦ 0 < c i
  have hP : P.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩⟩
  obtain ⟨iStar, hiStarP, hmin⟩ := Finset.exists_min_image P (fun i ↦ w i.val / c i) hP
  have hcStar : 0 < c iStar := (Finset.mem_filter.mp hiStarP).right
  set θ : K := w iStar.val / c iStar
  have hθ : 0 < θ := div_pos (hw iStar.val iStar.prop) hcStar
  let w' : ι → K := fun i ↦ if hi : i ∈ s then w i - θ * c ⟨i, hi⟩ else 0
  have hw'_nonneg : ∀ i ∈ s, 0 ≤ w' i := by
    intro i hi
    simp only [w', hi, ↓reduceDIte]
    rcases le_or_gt (c ⟨i, hi⟩) 0 with hci | hci
    · have : θ * c ⟨i, hi⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le hci
      linarith [hw i hi]
    · have hle : θ ≤ w i / c ⟨i, hi⟩ :=
        hmin ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
      have hmul : θ * c ⟨i, hi⟩ ≤ w i := (le_div_iff₀ hci).mp hle
      linarith
  have hw'_star : w' iStar.val = 0 := by
    simp only [w', iStar.prop, ↓reduceDIte, θ, div_mul_cancel₀ _ hcStar.ne', sub_self]
  refine ⟨s.erase iStar.val, Finset.erase_ssubset iStar.prop, w',
    fun i hi ↦ hw'_nonneg i (Finset.mem_of_mem_erase hi), ?_⟩
  rw [Finset.sum_erase_eq_sub iStar.prop, hw'_star, zero_smul, sub_zero]
  have hsum_s : ∑ i ∈ s, w' i • v i =
      ∑ i ∈ s, w i • v i - θ • ∑ i : s, c i • v i.val := by
    rw [← Finset.sum_coe_sort s (fun i ↦ w' i • v i),
      ← Finset.sum_coe_sort s (fun i ↦ w i • v i), Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w', i.prop, ↓reduceDIte, sub_smul, smul_smul]
  rw [hsum_s, hsum, smul_zero, sub_zero]

/-- **Carathéodory's theorem for finitely generated cones.** Any nonnegative linear combination of
a finite family of vectors over a linearly ordered field can be rewritten as a nonnegative linear
combination of a linearly independent subfamily. -/
theorem exists_subset_linearIndependent_nonneg_sum_eq {s : Finset ι} {v : ι → V} {w : ι → K}
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t ⊆ s, LinearIndependent K (fun i : t ↦ v i.val) ∧
      ∃ w' : ι → K, (∀ i ∈ t, 0 ≤ w' i) ∧ ∑ i ∈ t, w' i • v i = ∑ i ∈ s, w i • v i := by
  classical
  induction s using Finset.strongInduction generalizing w with
  | H s ih =>
    by_cases hzero : ∃ i ∈ s, w i = 0
    · obtain ⟨i₀, hi₀, hw₀⟩ := hzero
      have hsub : s.erase i₀ ⊂ s := Finset.erase_ssubset hi₀
      obtain ⟨t, ht, hli, w', hw', hsum⟩ :=
        ih (s.erase i₀) hsub (fun i hi ↦ hw i (Finset.mem_of_mem_erase hi))
      refine ⟨t, ht.trans (Finset.erase_subset _ _), hli, w', hw', ?_⟩
      rw [hsum, Finset.sum_erase_eq_sub hi₀, hw₀, zero_smul, sub_zero]
    · push Not at hzero
      have hpos : ∀ i ∈ s, 0 < w i := fun i hi ↦ lt_of_le_of_ne (hw i hi) (Ne.symm (hzero i hi))
      by_cases hli : LinearIndependent K (fun i : s ↦ v i.val)
      · exact ⟨s, Finset.Subset.rfl, hli, w, hw, rfl⟩
      · obtain ⟨u, hu, w₁, hw₁, hsum₁⟩ :=
          exists_ssubset_nonneg_sum_eq_of_not_linearIndependent hpos hli
        obtain ⟨t, ht, hli', w₂, hw₂, hsum₂⟩ := ih u hu hw₁
        exact ⟨t, ht.trans hu.subset, hli', w₂, hw₂, hsum₂.trans hsum₁⟩

end Caratheodory

/-! ### Polyhedral sets and active-row normal cone in Hilbert spaces -/

section HilbertSpace

variable {m H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An intersection of closed half-spaces `{x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}` is closed. -/
theorem isClosed_setOf_forall_inner_le (a : m → H) (b : m → ℝ) :
    IsClosed {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := by
  have h : {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} = ⋂ i : m, {x : H | ⟪a i, x⟫_ℝ ≤ b i} := by
    ext x
    simp
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- An intersection of closed half-spaces `{x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}` is convex. -/
theorem convex_setOf_forall_inner_le (a : m → H) (b : m → ℝ) :
    Convex ℝ {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := by
  have h : {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} = ⋂ i : m, {x : H | ⟪a i, x⟫_ℝ ≤ b i} := by
    ext x
    simp
  rw [h]
  exact convex_iInter fun i ↦ convex_halfSpace_le
    ⟨fun x y ↦ inner_add_right (a i) x y, fun r x ↦ inner_smul_right (a i) x r⟩ (b i)

/-- On a linearly independent subfamily `J`, the `ℓ¹` norm of any coefficient vector is bounded by
a constant multiple of the norm of its linear combination. -/
private theorem exists_sum_abs_le_mul_norm_of_linearIndependent {a : m → H} {J : Finset m}
    (hJ : LinearIndependent ℝ (fun i : J ↦ a i.val)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : m → ℝ, ∑ i ∈ J, |w i| ≤ C * ‖∑ i ∈ J, w i • a i‖ := by
  let T : (J → ℝ) →ₗ[ℝ] H :=
    { toFun := fun μ ↦ ∑ i : J, μ i • a i.val
      map_add' := fun μ ν ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r μ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro μ ν hEq
    have hsub : ∑ i : J, (μ i - ν i) • a i.val = 0 := by
      have : T (μ - ν) = 0 := by rw [map_sub, hEq, sub_self]
      simpa [T] using this
    ext i
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hJ) (μ - ν) hsub i)
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hker
  refine ⟨(J.card : ℝ) * (K : ℝ), by positivity, fun w ↦ ?_⟩
  let μ : J → ℝ := fun i ↦ w i.val
  have hμ : ‖μ‖ ≤ (K : ℝ) * ‖T μ‖ := by
    simpa [dist_zero_right] using hK.le_mul_dist μ 0
  have hT : T μ = ∑ i ∈ J, w i • a i := by
    change ∑ i : J, w i.val • a i.val = ∑ i ∈ J, w i • a i
    exact Finset.sum_coe_sort J fun i ↦ w i • a i
  have hle : ∀ i ∈ J, |w i| ≤ (K : ℝ) * ‖∑ i ∈ J, w i • a i‖ := by
    intro i hi
    calc |w i| = ‖μ ⟨i, hi⟩‖ := rfl
      _ ≤ ‖μ‖ := norm_le_pi_norm μ ⟨i, hi⟩
      _ ≤ (K : ℝ) * ‖T μ‖ := hμ
      _ = (K : ℝ) * ‖∑ i ∈ J, w i • a i‖ := by rw [hT]
  calc ∑ i ∈ J, |w i| ≤ ∑ _i ∈ J, ((K : ℝ) * ‖∑ i ∈ J, w i • a i‖) :=
        Finset.sum_le_sum hle
    _ = (J.card : ℝ) * (K : ℝ) * ‖∑ i ∈ J, w i • a i‖ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- If `u` satisfies the variational inequality for `{z | ∀ i, ⟪a i, z⟫_ℝ ≤ b i}` with respect to
`x`, then `⟪x - u, d⟫_ℝ ≤ 0` for every direction `d` that is nonpositive on all active rows at
`u`. -/
private theorem inner_sub_nonpos_of_forall_active_inner_nonpos [Finite m]
    {a : m → H} {b : m → ℝ} {x u : H} (hu : ∀ i, ⟪a i, u⟫_ℝ ≤ b i)
    (hvar : ∀ z, (∀ i, ⟪a i, z⟫_ℝ ≤ b i) → ⟪x - u, z - u⟫_ℝ ≤ 0)
    {d : H} (hd : ∀ i, ⟪a i, u⟫_ℝ = b i → ⟪a i, d⟫_ℝ ≤ 0) :
    ⟪x - u, d⟫_ℝ ≤ 0 := by
  classical
  have := Fintype.ofFinite m
  let Q : Finset m := Finset.univ.filter fun i ↦ ⟪a i, u⟫_ℝ < b i ∧ 0 < ⟪a i, d⟫_ℝ
  obtain ⟨t, ht_pos, ht_le⟩ :
      ∃ t : ℝ, 0 < t ∧ ∀ i ∈ Q, t ≤ (b i - ⟪a i, u⟫_ℝ) / ⟪a i, d⟫_ℝ := by
    rcases Q.eq_empty_or_nonempty with hQ | hQ
    · exact ⟨1, one_pos, fun i hi ↦ by simp [hQ] at hi⟩
    · obtain ⟨i₀, hi₀Q, hmin⟩ :=
        Finset.exists_min_image Q (fun i ↦ (b i - ⟪a i, u⟫_ℝ) / ⟪a i, d⟫_ℝ) hQ
      have hi₀ := (Finset.mem_filter.mp hi₀Q).right
      exact ⟨(b i₀ - ⟪a i₀, u⟫_ℝ) / ⟪a i₀, d⟫_ℝ,
        div_pos (sub_pos.mpr hi₀.left) hi₀.right, fun i hi ↦ hmin i hi⟩
  have hmem : ∀ i, ⟪a i, u + t • d⟫_ℝ ≤ b i := by
    intro i
    rw [inner_add_right, inner_smul_right]
    rcases (hu i).eq_or_lt with heq | hlt
    · have hdi : ⟪a i, d⟫_ℝ ≤ 0 := hd i heq
      nlinarith
    · rcases le_or_gt ⟪a i, d⟫_ℝ 0 with hdi | hdi
      · nlinarith
      · have hiQ : i ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, hdi⟩
        have hle := (le_div_iff₀ hdi).mp (ht_le i hiQ)
        linarith
  have h := hvar (u + t • d) hmem
  rw [add_sub_cancel_left, inner_smul_right] at h
  exact nonpos_of_mul_nonpos_right h ht_pos

/-- **Active-row conic representation at a nearest point.** If `u` belongs to
`S = {z | ∀ i, ⟪a i, z⟫_ℝ ≤ b i}` and satisfies the normal-cone inequality
`⟪x - u, z - u⟫_ℝ ≤ 0` for all `z ∈ S`, then `x - u` is a nonnegative linear combination of a
linearly independent subfamily of rows `a i` that are active at `u`. -/
theorem exists_linearIndependent_active_nonneg_sum_eq_sub [Finite m]
    {a : m → H} {b : m → ℝ} {x u : H} (hu : ∀ i, ⟪a i, u⟫_ℝ ≤ b i)
    (hvar : ∀ z, (∀ i, ⟪a i, z⟫_ℝ ≤ b i) → ⟪x - u, z - u⟫_ℝ ≤ 0) :
    ∃ J : Finset m, (∀ i ∈ J, ⟪a i, u⟫_ℝ = b i) ∧
      LinearIndependent ℝ (fun i : J ↦ a i.val) ∧
      ∃ w : m → ℝ, (∀ i ∈ J, 0 ≤ w i) ∧ x - u = ∑ i ∈ J, w i • a i := by
  classical
  have := Fintype.ofFinite m
  let I : Finset m := Finset.univ.filter fun i ↦ ⟪a i, u⟫_ℝ = b i
  have hfarkas : ∀ d : H, (∀ i : I, (innerSL ℝ (a i.val) : Module.Dual ℝ H) d ≤ 0) →
      (∀ e : Empty, (Empty.elim : Empty → Module.Dual ℝ H) e d = 0) →
      (innerSL ℝ (x - u) : Module.Dual ℝ H) d ≤ 0 := by
    intro d hd _
    exact inner_sub_nonpos_of_forall_active_inner_nonpos hu hvar fun i hi ↦
      hd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨μ, hμ, _, hsum⟩ :=
    (forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
      (fun i : I ↦ (innerSL ℝ (a i.val) : Module.Dual ℝ H))
      (Empty.elim : Empty → Module.Dual ℝ H)
      (innerSL ℝ (x - u) : Module.Dual ℝ H)).mp hfarkas
  have hvec : x - u = ∑ i ∈ I, (if hi : i ∈ I then μ ⟨i, hi⟩ else 0) • a i := by
    apply ext_inner_right ℝ
    intro d
    have hd := LinearMap.congr_fun hsum d
    simp only [Fintype.sum_empty, add_zero, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hd
    rw [← hd, sum_inner, ← Finset.sum_coe_sort I (fun i ↦
      ⟪(if hi : i ∈ I then μ ⟨i, hi⟩ else 0) • a i, d⟫_ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.prop, ↓reduceDIte, real_inner_smul_left]
  obtain ⟨J, hJI, hli, w, hw, hJsum⟩ := exists_subset_linearIndependent_nonneg_sum_eq
    (s := I) (v := a) (w := fun i ↦ if hi : i ∈ I then μ ⟨i, hi⟩ else 0)
    (fun i hi ↦ by simp only [hi, ↓reduceDIte]; exact hμ ⟨i, hi⟩)
  exact ⟨J, fun i hi ↦ (Finset.mem_filter.mp (hJI hi)).right, hli, w, hw, hvec.trans hJsum.symm⟩

/-- Pairing step in Dontchev–Rockafellar's proof of Hoffman's bound: an active nonnegative
representation `x - u = ∑ i ∈ J, w i • a i` with `∑ i ∈ J, |w i| ≤ L * ‖x - u‖` implies
`‖x - u‖ ≤ L * ‖(⟪a ·, x⟫_ℝ - b)₊‖`. -/
private theorem norm_sub_le_of_active_conic_rep [Fintype m]
    {a : m → H} {b : m → ℝ} {x u : H} {J : Finset m} {w : m → ℝ} {L : ℝ}
    (hL0 : 0 ≤ L) (hJact : ∀ i ∈ J, ⟪a i, u⟫_ℝ = b i) (hw : ∀ i ∈ J, 0 ≤ w i)
    (hrep : x - u = ∑ i ∈ J, w i • a i)
    (hbound : ∑ i ∈ J, |w i| ≤ L * ‖∑ i ∈ J, w i • a i‖) :
    ‖x - u‖ ≤ L * ‖fun i ↦ max (⟪a i, x⟫_ℝ - b i) 0‖ := by
  rcases (norm_nonneg (x - u)).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg hL0 (norm_nonneg _)
  · set r : ℝ := ‖fun i ↦ max (⟪a i, x⟫_ℝ - b i) 0‖
    have hsq : ‖x - u‖ * ‖x - u‖ ≤ (∑ i ∈ J, w i) * r := by
      rw [← real_inner_self_eq_norm_mul_norm]
      calc ⟪x - u, x - u⟫_ℝ = ⟪∑ i ∈ J, w i • a i, x - u⟫_ℝ := by rw [← hrep]
        _ = ∑ i ∈ J, w i * (⟪a i, x⟫_ℝ - b i) := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [real_inner_smul_left, inner_sub_right, hJact i hi]
        _ ≤ ∑ i ∈ J, w i * r := Finset.sum_le_sum fun i hi ↦ by
            have hle : ⟪a i, x⟫_ℝ - b i ≤ r :=
              (le_max_left _ _).trans ((le_abs_self _).trans
                (norm_le_pi_norm (fun j ↦ max (⟪a j, x⟫_ℝ - b j) 0) i))
            exact mul_le_mul_of_nonneg_left hle (hw i hi)
        _ = (∑ i ∈ J, w i) * r := by rw [Finset.sum_mul]
    have hsumw : ∑ i ∈ J, w i ≤ L * ‖x - u‖ := by
      have h1 : ∑ i ∈ J, w i = ∑ i ∈ J, |w i| :=
        Finset.sum_congr rfl fun i hi ↦ (abs_of_nonneg (hw i hi)).symm
      rw [h1, hrep]
      exact hbound
    have hmul : ‖x - u‖ * ‖x - u‖ ≤ (L * r) * ‖x - u‖ := by
      calc ‖x - u‖ * ‖x - u‖ ≤ (∑ i ∈ J, w i) * r := hsq
        _ ≤ (L * ‖x - u‖) * r := mul_le_mul_of_nonneg_right hsumw (norm_nonneg _)
        _ = (L * r) * ‖x - u‖ := by ring
    exact le_of_mul_le_mul_right hmul hpos

/-- **Hoffman's error bound in a real Hilbert space.** For a finite family `a : m → H`, there is a
constant `L ≥ 0` independent of `b` such that for every `b` with `{x | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}`
nonempty and every `x`, the nearest feasible point `u` satisfies
`‖x - u‖ ≤ L * ‖fun i ↦ max (⟪a i, x⟫_ℝ - b i) 0‖`. -/
theorem exists_mem_norm_sub_le_mul_norm_posPart_inner [Fintype m] [CompleteSpace H] (a : m → H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}.Nonempty → ∀ x : H,
      ∃ u ∈ {x' : H | ∀ i, ⟪a i, x'⟫_ℝ ≤ b i},
        ‖x - u‖ ≤ L * ‖fun i ↦ max (⟪a i, x⟫_ℝ - b i) 0‖ := by
  classical
  let indSet : Finset (Finset m) :=
    Finset.univ.filter fun J ↦ LinearIndependent ℝ (fun i : J ↦ a i.val)
  have hC : ∀ J ∈ indSet, ∃ C : ℝ, 0 ≤ C ∧
      ∀ w : m → ℝ, ∑ i ∈ J, |w i| ≤ C * ‖∑ i ∈ J, w i • a i‖ := fun J hJ ↦
    exists_sum_abs_le_mul_norm_of_linearIndependent (Finset.mem_filter.mp hJ).right
  choose C hC0 hCbound using hC
  let L : ℝ := ∑ J ∈ indSet.attach, C J.val J.prop
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun J _ ↦ hC0 J.val J.prop
  refine ⟨L, hL0, fun b hne x ↦ ?_⟩
  let S : Set H := {x' : H | ∀ i, ⟪a i, x'⟫_ℝ ≤ b i}
  have hcl : IsClosed S := isClosed_setOf_forall_inner_le a b
  have hcv : Convex ℝ S := convex_setOf_forall_inner_le a b
  obtain ⟨u, huS, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hcv x
  have hvar : ∀ z ∈ S, ⟪x - u, z - u⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hcv huS).mp hmin
  obtain ⟨J, hJact, hJli, w, hw, hrep⟩ :=
    exists_linearIndependent_active_nonneg_sum_eq_sub huS fun z hz ↦ hvar z hz
  have hJmem : J ∈ indSet := Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJli⟩
  have hCJ_le : C J hJmem ≤ L :=
    Finset.single_le_sum (f := fun K : {K // K ∈ indSet} ↦ C K.val K.prop)
      (fun K _ ↦ hC0 K.val K.prop) (Finset.mem_attach _ ⟨J, hJmem⟩)
  have hbound : ∑ i ∈ J, |w i| ≤ L * ‖∑ i ∈ J, w i • a i‖ :=
    (hCbound J hJmem w).trans (mul_le_mul_of_nonneg_right hCJ_le (norm_nonneg _))
  exact ⟨u, huS, norm_sub_le_of_active_conic_rep hL0 hJact hw hrep hbound⟩

/-- **Hoffman's error bound in a real Hilbert space (`Metric.infDist` form).** -/
theorem exists_infDist_le_mul_norm_posPart_inner [Fintype m] [CompleteSpace H] (a : m → H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}.Nonempty → ∀ x : H,
      Metric.infDist x {x' : H | ∀ i, ⟪a i, x'⟫_ℝ ≤ b i} ≤
        L * ‖fun i ↦ max (⟪a i, x⟫_ℝ - b i) 0‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_mem_norm_sub_le_mul_norm_posPart_inner a
  refine ⟨L, hL0, fun b hne x ↦ ?_⟩
  obtain ⟨u, hu, hdist⟩ := hL b hne x
  exact (Metric.infDist_le_dist_of_mem hu).trans (by rwa [dist_eq_norm])

end HilbertSpace

/-! ### General real seminormed spaces -/

section SeminormedSpace

variable {m E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any finite family of linear functionals `a : m → Module.Dual ℝ E` factors through a
finite-dimensional Euclidean coordinate map `coord : E → EuclideanSpace ℝ (Fin d)` together with
a finite family of lift vectors `v : Fin d → E`. -/
private theorem exists_euclidean_factorization [Finite m] (a : m → Module.Dual ℝ E) :
    ∃ (d : ℕ) (v : Fin d → E) (coord : E → EuclideanSpace ℝ (Fin d)),
      ∀ x i, ⟪WithLp.toLp 2 (fun j ↦ a i (v j)), coord x⟫_ℝ = a i x := by
  classical
  have := Fintype.ofFinite m
  let Φ : E →ₗ[ℝ] (m → ℝ) := LinearMap.pi a
  let K : Submodule ℝ E := LinearMap.ker Φ
  have : FiniteDimensional ℝ (E ⧸ K) :=
    Module.Finite.equiv Φ.quotKerEquivRange.symm
  let B := Module.finBasis ℝ (E ⧸ K)
  choose v hv using fun j ↦ Submodule.Quotient.mk_surjective K (B j)
  refine ⟨Module.finrank ℝ (E ⧸ K), v, fun x ↦ WithLp.toLp 2 (B.repr (K.mkQ x)), fun x i ↦ ?_⟩
  have hmem : x - ∑ j, B.repr (K.mkQ x) j • v j ∈ K := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change K.mkQ (x - ∑ j, B.repr (K.mkQ x) j • v j) = 0
    rw [map_sub, map_sum]
    have hsum : ∑ j, K.mkQ (B.repr (K.mkQ x) j • v j) = K.mkQ x := by
      simp_rw [map_smul]
      have hhv : ∀ j, K.mkQ (v j) = B j := hv
      simp_rw [hhv]
      exact B.sum_repr (K.mkQ x)
    rw [hsum, sub_self]
  have hker : a i (x - ∑ j, B.repr (K.mkQ x) j • v j) = 0 := congrFun hmem i
  rw [map_sub, map_sum, sub_eq_zero] at hker
  rw [PiLp.inner_apply, hker]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- **Hoffman's error bound in an arbitrary real seminormed space (witness form).** For any finite
family of linear functionals `a : m → Module.Dual ℝ E`, there is a constant `L ≥ 0` independent of
`b` such that whenever `{x | ∀ i, a i x ≤ b i}` is nonempty, every `x : E` has a feasible point `u`
with `‖x - u‖ ≤ L * ‖fun i ↦ max (a i x - b i) 0‖`. Neither finite-dimensionality, completeness,
nor continuity of the functionals is required. -/
theorem exists_mem_norm_sub_le_mul_norm_posPart_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : E | ∀ i, a i x ≤ b i}.Nonempty → ∀ x : E,
      ∃ u ∈ {x' : E | ∀ i, a i x' ≤ b i},
        ‖x - u‖ ≤ L * ‖fun i ↦ max (a i x - b i) 0‖ := by
  obtain ⟨d, v, coord, hinner⟩ := exists_euclidean_factorization a
  let r : m → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun j ↦ a i (v j)
  obtain ⟨L₀, hL₀, hHilb⟩ := exists_mem_norm_sub_le_mul_norm_posPart_inner r
  let M : ℝ := ∑ j, ‖v j‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨M * L₀, mul_nonneg hM hL₀, fun b ⟨x₀, hx₀⟩ x ↦ ?_⟩
  have hne : {y : EuclideanSpace ℝ (Fin d) | ∀ i, ⟪r i, y⟫_ℝ ≤ b i}.Nonempty :=
    ⟨coord x₀, fun i ↦ (hinner x₀ i).symm ▸ hx₀ i⟩
  obtain ⟨y', hy', hdist⟩ := hHilb b hne (coord x)
  let u : E := x - ∑ j, (coord x j - y' j) • v j
  refine ⟨u, fun i ↦ ?_, ?_⟩
  · have hstep : a i u = ⟪r i, y'⟫_ℝ := by
      simp only [u, map_sub, map_sum, map_smul, smul_eq_mul, ← hinner x i, PiLp.inner_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [r]
      ring
    rw [hstep]
    exact hy' i
  · have hnorm : ‖x - u‖ ≤ M * ‖coord x - y'‖ := by
      have hdiff : x - u = ∑ j, (coord x j - y' j) • v j := by simp [u]
      rw [hdiff]
      calc ‖∑ j, (coord x j - y' j) • v j‖
          ≤ ∑ j, ‖(coord x j - y' j) • v j‖ := norm_sum_le _ _
        _ = ∑ j, ‖(coord x - y') j‖ * ‖v j‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul]; rfl
        _ ≤ ∑ j, ‖coord x - y'‖ * ‖v j‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (coord x - y') j) (norm_nonneg _)
        _ = M * ‖coord x - y'‖ := by rw [← Finset.mul_sum, mul_comm]
    have hres : (fun i ↦ max (⟪r i, coord x⟫_ℝ - b i) 0) = fun i ↦ max (a i x - b i) 0 := by
      ext i
      exact congrArg (fun t ↦ max (t - b i) 0) (hinner x i)
    rw [hres] at hdist
    calc ‖x - u‖ ≤ M * ‖coord x - y'‖ := hnorm
      _ ≤ M * (L₀ * ‖fun i ↦ max (a i x - b i) 0‖) := mul_le_mul_of_nonneg_left hdist hM
      _ = M * L₀ * ‖fun i ↦ max (a i x - b i) 0‖ := by ring

/-- **Hoffman's error bound in an arbitrary real seminormed space (`Metric.infDist` form).** -/
theorem exists_infDist_le_mul_norm_posPart_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : E | ∀ i, a i x ≤ b i}.Nonempty → ∀ x : E,
      Metric.infDist x {x' : E | ∀ i, a i x' ≤ b i} ≤
        L * ‖fun i ↦ max (a i x - b i) 0‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_mem_norm_sub_le_mul_norm_posPart_dual a
  refine ⟨L, hL0, fun b hne x ↦ ?_⟩
  obtain ⟨u, hu, hdist⟩ := hL b hne x
  exact (Metric.infDist_le_dist_of_mem hu).trans (by rwa [dist_eq_norm])

/-- **Hoffman's error bound in an arbitrary real seminormed space (`Metric.infEDist` form).** -/
theorem exists_infEDist_le_mul_norm_posPart_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : E | ∀ i, a i x ≤ b i}.Nonempty → ∀ x : E,
      Metric.infEDist x {x' : E | ∀ i, a i x' ≤ b i} ≤
        ENNReal.ofReal (L * ‖fun i ↦ max (a i x - b i) 0‖) := by
  obtain ⟨L, hL0, hL⟩ := exists_mem_norm_sub_le_mul_norm_posPart_dual a
  refine ⟨L, hL0, fun b hne x ↦ ?_⟩
  obtain ⟨u, hu, hdist⟩ := hL b hne x
  calc Metric.infEDist x {x' : E | ∀ i, a i x' ≤ b i}
      ≤ edist x u := Metric.infEDist_le_edist_of_mem hu
    _ = ENNReal.ofReal ‖x - u‖ := by rw [edist_dist, dist_eq_norm]
    _ ≤ ENNReal.ofReal (L * ‖fun i ↦ max (a i x - b i) 0‖) := ENNReal.ofReal_le_ofReal hdist

/-- **Hoffman's error bound with an arbitrary norm on the residual space.** Any linear equivalence
`e : (m → ℝ) ≃ₗ[ℝ] F` into a real normed space `F` gives an error bound measured by `‖e ·‖`. -/
theorem exists_infDist_le_mul_norm_equiv_posPart_dual [Finite m] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : (m → ℝ) ≃ₗ[ℝ] F) (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : E | ∀ i, a i x ≤ b i}.Nonempty → ∀ x : E,
      Metric.infDist x {x' : E | ∀ i, a i x' ≤ b i} ≤
        L * ‖e (fun i ↦ max (a i x - b i) 0)‖ := by
  have := Fintype.ofFinite m
  obtain ⟨L₀, hL₀, hL⟩ := exists_infDist_le_mul_norm_posPart_dual a
  obtain ⟨K, -, hK⟩ := e.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr e.injective)
  refine ⟨L₀ * (K : ℝ), mul_nonneg hL₀ K.coe_nonneg, fun b hne x ↦ ?_⟩
  have hnorm : ‖fun i ↦ max (a i x - b i) 0‖ ≤ (K : ℝ) * ‖e (fun i ↦ max (a i x - b i) 0)‖ := by
    simpa [dist_zero_right] using hK.le_mul_dist (fun i ↦ max (a i x - b i) 0) 0
  calc Metric.infDist x {x' : E | ∀ i, a i x' ≤ b i}
      ≤ L₀ * ‖fun i ↦ max (a i x - b i) 0‖ := hL b hne x
    _ ≤ L₀ * ((K : ℝ) * ‖e (fun i ↦ max (a i x - b i) 0)‖) :=
        mul_le_mul_of_nonneg_left hnorm hL₀
    _ = L₀ * (K : ℝ) * ‖e (fun i ↦ max (a i x - b i) 0)‖ := by ring

/-- **Global Hausdorff Lipschitz stability for linear inequality systems** in any real seminormed
space: on the domain of feasibility, the solution-set map `b ↦ {x | ∀ i, a i x ≤ b i}` is globally
Lipschitz with respect to `Metric.hausdorffDist`. -/
theorem exists_hausdorffDist_le_mul_norm_sub_dual [Fintype m] (a : m → Module.Dual ℝ E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b₁ b₂ : m → ℝ,
      {x : E | ∀ i, a i x ≤ b₁ i}.Nonempty → {x : E | ∀ i, a i x ≤ b₂ i}.Nonempty →
      Metric.hausdorffDist {x : E | ∀ i, a i x ≤ b₁ i} {x : E | ∀ i, a i x ≤ b₂ i} ≤
        L * ‖b₁ - b₂‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_mem_norm_sub_le_mul_norm_posPart_dual a
  refine ⟨L, hL0, fun b₁ b₂ h₁ h₂ ↦ ?_⟩
  have hdir : ∀ (c₁ c₂ : m → ℝ), {x : E | ∀ i, a i x ≤ c₂ i}.Nonempty →
      ∀ x₁ ∈ {x : E | ∀ i, a i x ≤ c₁ i},
      ∃ x₂ ∈ {x : E | ∀ i, a i x ≤ c₂ i}, dist x₁ x₂ ≤ L * ‖c₁ - c₂‖ := by
    intro c₁ c₂ hc₂ x₁ hx₁
    obtain ⟨x₂, hx₂, hdist⟩ := hL c₂ hc₂ x₁
    have hres : ‖fun i ↦ max (a i x₁ - c₂ i) 0‖ ≤ ‖c₁ - c₂‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (norm_nonneg _)
      calc a i x₁ - c₂ i ≤ c₁ i - c₂ i := sub_le_sub_right (hx₁ i) (c₂ i)
        _ ≤ |c₁ i - c₂ i| := le_abs_self _
        _ = ‖(c₁ - c₂) i‖ := rfl
        _ ≤ ‖c₁ - c₂‖ := norm_le_pi_norm (c₁ - c₂) i
    refine ⟨x₂, hx₂, ?_⟩
    rw [dist_eq_norm]
    exact hdist.trans (mul_le_mul_of_nonneg_left hres hL0)
  refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg hL0 (norm_nonneg _))
    (hdir b₁ b₂ h₂) (fun x₂ hx₂ ↦ ?_)
  obtain ⟨x₁, hx₁, hd⟩ := hdir b₂ b₁ h₁ x₂ hx₂
  exact ⟨x₁, hx₁, by rwa [norm_sub_rev] at hd⟩

end SeminormedSpace

/-! ### Matrix systems: Hoffman's error bound, mixed systems, and stability -/

section MatrixBasic

variable {m n : Type*} [Fintype n]

/-- The row functionals of `A : Matrix m n ℝ` as elements of `Module.Dual ℝ (n → ℝ)`. -/
private def rowDual (A : Matrix m n ℝ) (i : m) : Module.Dual ℝ (n → ℝ) where
  toFun x := A.mulVec x i
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' r x := by simp [Matrix.mulVec_smul]

/-- The polyhedral solution set `{x : n → ℝ | A.mulVec x ≤ b}` is closed. -/
theorem isClosed_setOf_mulVec_le (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed {x : n → ℝ | A.mulVec x ≤ b} := by
  have h : {x : n → ℝ | A.mulVec x ≤ b} = ⋂ i : m, {x : n → ℝ | A.mulVec x i ≤ b i} := by
    ext x
    simp [Pi.le_def]
  rw [h]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

/-- The polyhedral solution set `{x : n → ℝ | A.mulVec x ≤ b}` is convex. -/
theorem convex_setOf_mulVec_le (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ {x : n → ℝ | A.mulVec x ≤ b} := by
  have h : {x : n → ℝ | A.mulVec x ≤ b} = ⋂ i : m, {x : n → ℝ | rowDual A i x ≤ b i} := by
    ext x
    simp [Pi.le_def, rowDual]
  rw [h]
  exact convex_iInter fun i ↦ convex_halfSpace_le (rowDual A i).isLinear (b i)

/-- Every nonempty polyhedral solution set `{x : n → ℝ | A.mulVec x ≤ b}` attains its distance to
any point `x : n → ℝ`. -/
theorem exists_mem_mulVec_le_infDist_eq_dist (A : Matrix m n ℝ) {b : m → ℝ}
    (hne : {x : n → ℝ | A.mulVec x ≤ b}.Nonempty) (x : n → ℝ) :
    ∃ u ∈ {x' : n → ℝ | A.mulVec x' ≤ b},
      Metric.infDist x {x' : n → ℝ | A.mulVec x' ≤ b} = dist x u :=
  (isClosed_setOf_mulVec_le A b).exists_infDist_eq_dist hne x

end MatrixBasic

section Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Hoffman's error bound for real matrix inequality systems (witness form).** -/
theorem exists_mem_mulVec_le_norm_sub_le (A : Matrix m n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : n → ℝ | A.mulVec x ≤ b}.Nonempty → ∀ x : n → ℝ,
      ∃ u ∈ {x' : n → ℝ | A.mulVec x' ≤ b},
        ‖x - u‖ ≤ L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖ := by
  simpa only [rowDual, LinearMap.coe_mk, AddHom.coe_mk, Pi.le_def] using
    exists_mem_norm_sub_le_mul_norm_posPart_dual (rowDual A)

/-- **Hoffman's error bound.** For a real `m × n` matrix `A`, there is a constant `L ≥ 0`
independent of `b` such that for every right-hand side `b : m → ℝ` for which `A *ᵥ x ≤ b` is
solvable and every `x : n → ℝ`,
`Metric.infDist x {x' | A.mulVec x' ≤ b} ≤ L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖`. -/
theorem exists_infDist_le_mul_norm_posPart (A : Matrix m n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : m → ℝ, {x : n → ℝ | A.mulVec x ≤ b}.Nonempty → ∀ x : n → ℝ,
      Metric.infDist x {x' : n → ℝ | A.mulVec x' ≤ b} ≤
        L * ‖fun i ↦ max (A.mulVec x i - b i) 0‖ := by
  simpa only [rowDual, LinearMap.coe_mk, AddHom.coe_mk, Pi.le_def] using
    exists_infDist_le_mul_norm_posPart_dual (rowDual A)

/-- Positive-part norm bound for the block matrix stacking `A`, `B`, and `-B`. -/
private theorem norm_posPart_block_le {p : Type*} [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix p n ℝ) (b : m → ℝ) (c : p → ℝ) (x : n → ℝ) :
    let M : Matrix (m ⊕ p ⊕ p) n ℝ := Matrix.of fun k j ↦
      Sum.elim (fun i ↦ A i j) (Sum.elim (fun l ↦ B l j) (fun l ↦ -B l j)) k
    let rhs : m ⊕ p ⊕ p → ℝ := Sum.elim b (Sum.elim c (-c))
    ‖fun k ↦ max (M.mulVec x k - rhs k) 0‖ ≤
      max ‖fun i ↦ max (A.mulVec x i - b i) 0‖ ‖B.mulVec x - c‖ := by
  intro M rhs
  have hMmul (k : m ⊕ p ⊕ p) : M.mulVec x k =
      Sum.elim (fun i ↦ A.mulVec x i)
        (Sum.elim (fun l ↦ B.mulVec x l) (fun l ↦ -(B.mulVec x l))) k := by
    rcases k with i | l | l <;> simp [M, Matrix.mulVec, dotProduct]
  refine (pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))).mpr fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  rcases k with i | l | l
  · simp only [hMmul, rhs, Sum.elim_inl]
    have hi : max (A.mulVec x i - b i) 0 ≤ ‖fun i' ↦ max (A.mulVec x i' - b i') 0‖ := by
      have h0 := norm_le_pi_norm (fun i' ↦ max (A.mulVec x i' - b i') 0) i
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (A.mulVec x i - b i) 0)] at h0
      exact h0
    exact hi.trans (le_max_left _ _)
  · simp only [hMmul, rhs, Sum.elim_inr, Sum.elim_inl]
    refine (max_le ((le_abs_self _).trans ?_) (norm_nonneg _)).trans (le_max_right _ _)
    exact norm_le_pi_norm (B.mulVec x - c) l
  · simp only [hMmul, rhs, Sum.elim_inr, Pi.neg_apply]
    refine (max_le ?_ (norm_nonneg _)).trans (le_max_right _ _)
    calc -(B.mulVec x l) - -c l = -(B.mulVec x l - c l) := by ring
      _ ≤ |B.mulVec x l - c l| := neg_le_abs _
      _ ≤ ‖B.mulVec x - c‖ := norm_le_pi_norm (B.mulVec x - c) l

/-- **Hoffman's error bound for mixed systems of linear inequalities and equations.** For real
matrices `A : Matrix m n ℝ` and `B : Matrix p n ℝ`, there is a constant `L ≥ 0` independent of `b`
and `c` bounding the distance to `{x' | A.mulVec x' ≤ b ∧ B.mulVec x' = c}` by `L` times the
maximum of the inequality violation `‖(A *ᵥ x - b)₊‖` and the equality residual `‖B *ᵥ x - c‖`. -/
theorem exists_infDist_le_mul_norm_posPart_mulVec_eq {p : Type*} [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix p n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (b : m → ℝ) (c : p → ℝ),
      {x : n → ℝ | A.mulVec x ≤ b ∧ B.mulVec x = c}.Nonempty → ∀ x : n → ℝ,
        Metric.infDist x {x' : n → ℝ | A.mulVec x' ≤ b ∧ B.mulVec x' = c} ≤
          L * max ‖fun i ↦ max (A.mulVec x i - b i) 0‖ ‖B.mulVec x - c‖ := by
  let M : Matrix (m ⊕ p ⊕ p) n ℝ := Matrix.of fun k j ↦
    Sum.elim (fun i ↦ A i j) (Sum.elim (fun l ↦ B l j) (fun l ↦ -B l j)) k
  obtain ⟨L, hL0, hL⟩ := exists_infDist_le_mul_norm_posPart M
  refine ⟨L, hL0, fun b c hne x ↦ ?_⟩
  let rhs : m ⊕ p ⊕ p → ℝ := Sum.elim b (Sum.elim c (-c))
  have hset : {x' : n → ℝ | M.mulVec x' ≤ rhs} =
      {x' : n → ℝ | A.mulVec x' ≤ b ∧ B.mulVec x' = c} := by
    ext x'
    have hMmul (k : m ⊕ p ⊕ p) : M.mulVec x' k =
        Sum.elim (fun i ↦ A.mulVec x' i)
          (Sum.elim (fun l ↦ B.mulVec x' l) (fun l ↦ -(B.mulVec x' l))) k := by
      rcases k with i | l | l <;> simp [M, Matrix.mulVec, dotProduct]
    simp only [Set.mem_ofPred_eq, Pi.le_def, Sum.forall, hMmul, rhs, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, neg_le_neg_iff]
    constructor
    · rintro ⟨hA, hB1, hB2⟩
      exact ⟨hA, funext fun l ↦ le_antisymm (hB1 l) (hB2 l)⟩
    · rintro ⟨hA, hB⟩
      exact ⟨hA, fun l ↦ (congrFun hB l).le, fun l ↦ (congrFun hB l).ge⟩
  rw [← hset]
  exact (hL rhs (hset ▸ hne) x).trans
    (mul_le_mul_of_nonneg_left (norm_posPart_block_le A B b c x) hL0)

/-- **One-sided Lipschitz stability of polyhedral solution sets.** Any solution `x₁` of
`A *ᵥ x₁ ≤ b₁` lies within `L * ‖(b₁ - b₂)₊‖` of `{x' | A *ᵥ x' ≤ b₂}` whenever the latter is
nonempty. -/
theorem exists_infDist_le_mul_norm_posPart_sub_of_mulVec_le (A : Matrix m n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b₁ b₂ : m → ℝ, {x : n → ℝ | A.mulVec x ≤ b₂}.Nonempty →
      ∀ x₁ : n → ℝ, A.mulVec x₁ ≤ b₁ →
        Metric.infDist x₁ {x' : n → ℝ | A.mulVec x' ≤ b₂} ≤
          L * ‖fun i ↦ max (b₁ i - b₂ i) 0‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_infDist_le_mul_norm_posPart A
  refine ⟨L, hL0, fun b₁ b₂ hne x₁ hx₁ ↦ (hL b₂ hne x₁).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hL0
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  calc max (A.mulVec x₁ i - b₂ i) 0
      ≤ max (b₁ i - b₂ i) 0 := max_le_max_right 0 (sub_le_sub_right (hx₁ i) (b₂ i))
    _ = ‖max (b₁ i - b₂ i) 0‖ := (abs_of_nonneg (le_max_right _ _)).symm
    _ ≤ ‖fun j ↦ max (b₁ j - b₂ j) 0‖ := norm_le_pi_norm (fun j ↦ max (b₁ j - b₂ j) 0) i

/-- **Global Hausdorff Lipschitz stability of the polyhedral solution-set map**
`b ↦ {x : n → ℝ | A.mulVec x ≤ b}` on its domain of feasibility. -/
theorem exists_hausdorffDist_mulVec_le_le (A : Matrix m n ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b₁ b₂ : m → ℝ,
      {x : n → ℝ | A.mulVec x ≤ b₁}.Nonempty → {x : n → ℝ | A.mulVec x ≤ b₂}.Nonempty →
      Metric.hausdorffDist {x : n → ℝ | A.mulVec x ≤ b₁} {x : n → ℝ | A.mulVec x ≤ b₂} ≤
        L * ‖b₁ - b₂‖ := by
  simpa only [rowDual, LinearMap.coe_mk, AddHom.coe_mk, Pi.le_def] using
    exists_hausdorffDist_le_mul_norm_sub_dual (rowDual A)

end Matrix

/-! ### Sharpness checks and negative controls -/

section Examples

/-- Helper computing `dist` on `Fin 1 → ℝ`. -/
private theorem dist_fin_one_eq (x u : Fin 1 → ℝ) : dist x u = |x 0 - u 0| := by
  rw [dist_eq_norm]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_
    fin_cases i
    simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - u) (0 : Fin 1)

/-- The `2 × 1` matrix `(1, -1)ᵀ` cutting out the interval `[-b 1, b 0]`. -/
private def intervalMatrix : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![-1]]

private theorem intervalMatrix_mulVec_zero (x : Fin 1 → ℝ) :
    intervalMatrix.mulVec x 0 = x 0 := by
  simp [intervalMatrix, Matrix.mulVec, dotProduct]

private theorem intervalMatrix_mulVec_one (x : Fin 1 → ℝ) :
    intervalMatrix.mulVec x 1 = -x 0 := by
  simp [intervalMatrix, Matrix.mulVec, dotProduct]

private theorem mem_interval_system_iff (b : Fin 2 → ℝ) (x : Fin 1 → ℝ) :
    intervalMatrix.mulVec x ≤ b ↔ -b 1 ≤ x 0 ∧ x 0 ≤ b 0 := by
  simp only [Pi.le_def, Fin.forall_fin_two, intervalMatrix_mulVec_zero, intervalMatrix_mulVec_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith [h1], h0⟩, fun ⟨h1, h0⟩ ↦ ⟨h0, by linarith [h1]⟩⟩

/-- Exact constant `L = 1` for the interval system `x ≤ b 0`, `-x ≤ b 1` (`A = (1, -1)ᵀ`). -/
private theorem infDist_interval_system_eq (b : Fin 2 → ℝ) (hb : -b 1 ≤ b 0) (x : Fin 1 → ℝ) :
    Metric.infDist x {x' : Fin 1 → ℝ | intervalMatrix.mulVec x' ≤ b} =
      ‖fun i ↦ max (intervalMatrix.mulVec x i - b i) 0‖ := by
  set r : ℝ := ‖fun i ↦ max (intervalMatrix.mulVec x i - b i) 0‖
  have hne : {x' : Fin 1 → ℝ | intervalMatrix.mulVec x' ≤ b}.Nonempty :=
    ⟨fun _ ↦ b 0, (mem_interval_system_iff b _).mpr ⟨hb, le_rfl⟩⟩
  apply le_antisymm
  · let u : Fin 1 → ℝ := fun _ ↦ max (-b 1) (min (x 0) (b 0))
    have hu : u ∈ {x' : Fin 1 → ℝ | intervalMatrix.mulVec x' ≤ b} :=
      (mem_interval_system_iff b u).mpr ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩
    refine (Metric.infDist_le_dist_of_mem hu).trans ?_
    rw [dist_fin_one_eq x u, abs_le]
    have hcoord (i : Fin 2) : intervalMatrix.mulVec x i - b i ≤ r := by
      have h := norm_le_pi_norm (fun j ↦ max (intervalMatrix.mulVec x j - b j) 0) i
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ 0)] at h
      exact (le_max_left _ 0).trans h
    have h0 : x 0 - b 0 ≤ r := intervalMatrix_mulVec_zero x ▸ hcoord 0
    have h1 : -x 0 - b 1 ≤ r := intervalMatrix_mulVec_one x ▸ hcoord 1
    have hr : 0 ≤ r := norm_nonneg _
    constructor
    · rcases le_total (-b 1) (x 0) with hx | hx
      · linarith [show u 0 ≤ x 0 from max_le hx (min_le_left _ _)]
      · linarith [show u 0 = -b 1 from max_eq_left ((min_le_left _ _).trans hx)]
    · rcases le_total (x 0) (b 0) with hx | hx
      · linarith [show x 0 ≤ u 0 by simp only [u, min_eq_left hx]; exact le_max_right _ _]
      · linarith [show u 0 = b 0 by simp only [u, min_eq_right hx, max_eq_right hb]]
  · refine (Metric.le_infDist hne).mpr fun x' hx' ↦ ?_
    rw [dist_fin_one_eq x x']
    obtain ⟨h1, h0⟩ := (mem_interval_system_iff b x').mp hx'
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    fin_cases i
    · change max (intervalMatrix.mulVec x 0 - b 0) 0 ≤ |x 0 - x' 0|
      rw [intervalMatrix_mulVec_zero]
      exact max_le (by linarith [le_abs_self (x 0 - x' 0)]) (abs_nonneg _)
    · change max (intervalMatrix.mulVec x 1 - b 1) 0 ≤ |x 0 - x' 0|
      rw [intervalMatrix_mulVec_one]
      exact max_le (by linarith [neg_le_abs (x 0 - x' 0)]) (abs_nonneg _)

/-- The constant `L = 1` is sharp for `A = (1, -1)ᵀ`: no `L < 1` satisfies Hoffman's bound. -/
example :
    ∀ L : ℝ, (∀ b : Fin 2 → ℝ, {x : Fin 1 → ℝ | intervalMatrix.mulVec x ≤ b}.Nonempty →
      ∀ x : Fin 1 → ℝ, Metric.infDist x {x' : Fin 1 → ℝ | intervalMatrix.mulVec x' ≤ b} ≤
        L * ‖fun i ↦ max (intervalMatrix.mulVec x i - b i) 0‖) → 1 ≤ L := by
  intro L hL
  have hb : -((![0, 0] : Fin 2 → ℝ) 1) ≤ (![0, 0] : Fin 2 → ℝ) 0 := by simp
  have hne : {x : Fin 1 → ℝ | intervalMatrix.mulVec x ≤ ![0, 0]}.Nonempty :=
    ⟨0, (mem_interval_system_iff ![0, 0] 0).mpr ⟨by simp, by simp⟩⟩
  have h := hL ![0, 0] hne ![1]
  rw [infDist_interval_system_eq ![0, 0] hb ![1]] at h
  have hnorm : ‖fun i ↦ max (intervalMatrix.mulVec ![1] i - (![0, 0] : Fin 2 → ℝ) i) 0‖ = 1 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp [intervalMatrix, Matrix.mulVec, dotProduct]
    · have h0 := norm_le_pi_norm
        (fun i ↦ max (intervalMatrix.mulVec ![1] i - (![0, 0] : Fin 2 → ℝ) i) 0) (0 : Fin 2)
      simpa [intervalMatrix_mulVec_zero] using h0
  rw [hnorm] at h
  linarith

/-- Nonlinearity negative control: `{x : ℝ | x ^ 2 ≤ 0} = {0}` admits no linear error bound
`Metric.infDist x {0} ≤ L * max (x ^ 2) 0`. -/
example : ¬ ∃ L : ℝ, ∀ x : ℝ,
    Metric.infDist x {x' : ℝ | x' ^ 2 ≤ 0} ≤ L * max (x ^ 2) 0 := by
  rintro ⟨L, hL⟩
  have hset : {x' : ℝ | x' ^ 2 ≤ 0} = ({0} : Set ℝ) := by
    ext x'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x')), fun h ↦ by simp [h]⟩
  set M : ℝ := max L 0 + 1
  have hM : 0 < M := by positivity
  have hLM : L < M := lt_of_le_of_lt (le_max_left L 0) (lt_add_one _)
  set x : ℝ := M⁻¹
  have hx : 0 < x := inv_pos.mpr hM
  have h := hL x
  rw [hset, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx,
    max_eq_left (sq_nonneg x)] at h
  have hstrict : L * x ^ 2 < M * x ^ 2 := mul_lt_mul_of_pos_right hLM (sq_pos_of_pos hx)
  have hMx : M * x ^ 2 = x := by simp only [x, sq]; field_simp [hM.ne']
  linarith

/-- Nonemptiness hypothesis sharpness: without assuming the solution set is nonempty, the extended
distance `Metric.infEDist` can be `⊤` while the violation residual is finite. -/
example :
    ¬ ∃ L : ℝ, ∀ b : Fin 2 → ℝ, ∀ x : Fin 1 → ℝ,
      Metric.infEDist x {x' : Fin 1 → ℝ | intervalMatrix.mulVec x' ≤ b} ≤
        ENNReal.ofReal (L * ‖fun i ↦ max (intervalMatrix.mulVec x i - b i) 0‖) := by
  rintro ⟨L, hL⟩
  have hempty : {x' : Fin 1 → ℝ | intervalMatrix.mulVec x' ≤ ![-1, -1]} = ∅ := by
    ext x'
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, mem_interval_system_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨h1, h0⟩
    linarith
  have h := hL ![-1, -1] 0
  rw [hempty, Metric.infEDist_empty] at h
  exact ENNReal.ofReal_ne_top (top_unique h)

/-- Finiteness of the constraint index set is necessary: the countable family
`a k x = (k + 1)⁻¹ * x` on `ℝ` admits no uniform Hoffman constant `L`. -/
example :
    ¬ ∃ L : ℝ, ∀ b : ℕ → ℝ, {x : ℝ | ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ * x ≤ b k}.Nonempty →
      ∀ x : ℝ, Metric.infDist x {x' : ℝ | ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ * x' ≤ b k} ≤
        L * ⨆ k : ℕ, max (((k : ℝ) + 1)⁻¹ * x - b k) 0 := by
  rintro ⟨L, hL⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max L 0)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let b : ℕ → ℝ := fun j ↦ if j = k then 0 else 1
  let S : Set ℝ := {x' : ℝ | ∀ j : ℕ, ((j : ℝ) + 1)⁻¹ * x' ≤ b j}
  have hne : S.Nonempty := ⟨0, fun j ↦ by simp [b]; split <;> norm_num⟩
  have hdist : 1 ≤ Metric.infDist (1 : ℝ) S := by
    refine (Metric.le_infDist hne).mpr fun x' hx' ↦ ?_
    have hkx : ((k : ℝ) + 1)⁻¹ * x' ≤ 0 := by simpa [b] using hx' k
    have hx'0 : x' ≤ 0 := nonpos_of_mul_nonpos_right hkx (inv_pos.mpr hkpos)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hterm : ∀ j : ℕ, max (((j : ℝ) + 1)⁻¹ * 1 - b j) 0 ≤ ((k : ℝ) + 1)⁻¹ := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [b, ite_true, mul_one, sub_zero]
      exact max_le le_rfl (inv_nonneg.mpr hkpos.le)
    · simp only [b, ite_false, hjk, mul_one]
      have hj1 : ((j : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
      exact max_le (by linarith [inv_nonneg.mpr hkpos.le]) (inv_nonneg.mpr hkpos.le)
  have hsup_le : (⨆ j : ℕ, max (((j : ℝ) + 1)⁻¹ * 1 - b j) 0) ≤ ((k : ℝ) + 1)⁻¹ :=
    ciSup_le hterm
  have hsup_nonneg : 0 ≤ ⨆ j : ℕ, max (((j : ℝ) + 1)⁻¹ * 1 - b j) 0 :=
    le_ciSup_of_le ⟨((k : ℝ) + 1)⁻¹, by rintro _ ⟨j, rfl⟩; exact hterm j⟩ k (le_max_right _ _)
  have h := hL b hne 1
  have h1 : L * (⨆ j : ℕ, max (((j : ℝ) + 1)⁻¹ * 1 - b j) 0) ≤ max L 0 * ((k : ℝ) + 1)⁻¹ :=
    (mul_le_mul_of_nonneg_right (le_max_left L 0) hsup_nonneg).trans
      (mul_le_mul_of_nonneg_left hsup_le (le_max_right L 0))
  have h2 : max L 0 * ((k : ℝ) + 1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hkpos]
    linarith
  linarith

end Examples

end TauCeti
