/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Mixing.Subgroup
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Determinantal
import TauCeti.Combinatorics.Tiling.Lozenge.Decay
import TauCeti.MeasureTheory.Constructions.Cylinder.FullShift
import TauCeti.Topology.Instances.Matrix.Determinant

/-!
# Mixing of the determinantal lozenge measures

For liquid type weights `w` the determinantal Gibbs measure `μ^w` (`TauCeti.lozengeLiquidMeasure`)
is mixing under the translations `τ_d` of the triangular lattice: for all measurable `A` and `B`,

`μ^w(A ∩ τ_d B) → μ^w(A) μ^w(B)` as `|d| → ∞`

(`TauCeti.tendsto_lozengeLiquidMeasure_real_inter_vadd`,
`TauCeti.addMixingAlong_lozengeLiquidMeasure`). Here `|d| → ∞` means that `d` leaves every finite
subset of `ℤ × ℤ`, that is, the limit is taken along `Filter.cofinite`. Hence `μ^w` is ergodic
under `ℤ × ℤ`, under every infinite subgroup, in particular under `ℤ d₀` for every `d₀ ≠ 0`, and
every single translation `τ_{d₀}` with `d₀ ≠ 0` is an ergodic map.

## Proof

Let `A` be the event that finitely many given edges occur, and `B` another event of this form. For
all but finitely many `d` the edges of `A` and the translated edges of `B` are distinct, and the
probability that they all occur is `∏ w` times the determinant of a block matrix. Its diagonal
blocks belong to `A` and `B`, and its off-diagonal entries are values `G_w(u ± d)` of the inverse
Kasteleyn kernel, which tend to `0` (`TauCeti.tendsto_lozengeKernel_cofinite`). So the determinant
tends to the product of the two determinants (`TauCeti.tendsto_det_sumElim_add_cofinite`). The
events of this form are a π-system generating the product σ-algebra
(`TauCeti.measurableSpace_pi_eq_generateFrom_cylinder_true`), and mixing may be checked on such a
π-system (`TauCeti.MixingAlong.of_isPiSystem`).

## Main statements

* `TauCeti.tendsto_lozengeLiquidMeasure_real_setOf_forall_and_forall_vadd`: decorrelation of two
  finite families of lozenges, one of them moved to infinity.
* `TauCeti.addMixingAlong_lozengeLiquidMeasure`,
  `TauCeti.tendsto_lozengeLiquidMeasure_real_inter_vadd`: `μ^w` is mixing.
* `TauCeti.ergodicVAdd_lozengeLiquidMeasure`,
  `TauCeti.ergodicVAdd_addSubgroup_lozengeLiquidMeasure`,
  `TauCeti.ergodicVAdd_zmultiples_lozengeLiquidMeasure`,
  `TauCeti.ergodic_vadd_lozengeLiquidMeasure`: ergodicity under `ℤ × ℤ`, under infinite subgroups,
  under `ℤ d₀`, and of the translation by `d₀`.

## References

* R. Kenyon, *Local statistics of lattice dimers*, Ann. Inst. H. Poincaré Probab. Statist. 33
  (1997).
* R. Kenyon, A. Okounkov, S. Sheffield, *Dimers and amoebae*, Ann. of Math. 163 (2006),
  the decay after Theorem 4.3.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 6.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set SymbolicDynamics Topology
open scoped Pointwise

namespace TauCeti

variable {w : Fin 3 → ℝ}

/-- For injective families `e` and `f` of edges, all but finitely many translates of `f` are
disjoint from `e`. -/
private theorem eventually_injective_sumElim_vadd {ι κ : Type*} [Finite ι] [Finite κ]
    {e : ι → TriEdge} {f : κ → TriEdge} (he : Function.Injective e) (hf : Function.Injective f) :
    ∀ᶠ d : ℤ × ℤ in cofinite, Function.Injective (Sum.elim e fun j => d +ᵥ f j) := by
  have h : ∀ p : ι × κ, ∀ᶠ d : ℤ × ℤ in cofinite, e p.1 ≠ d +ᵥ f p.2 := fun p => by
    refine eventually_cofinite.2
      ((finite_singleton ((e p.1).v - (f p.2).v)).subset fun d hd => ?_)
    have hd' : e p.1 = d +ᵥ f p.2 := by
      simpa only [mem_ofPred_eq, ne_eq, not_not] using hd
    rw [mem_singleton_iff, hd', TriEdge.vadd_v, add_sub_cancel_right]
  filter_upwards [eventually_all.2 h] with d hd
  exact he.sumElim ((AddAction.injective d).comp hf) fun i j => hd (i, j)

/-- **Distant lozenges decorrelate.** For two finite families `e` and `f` of pairwise distinct
edges, the probability under `μ^w` that all edges of `e` and all translates by `d` of the edges of
`f` occur tends, as `d` leaves every finite set, to the product of the probabilities of the two
families. -/
theorem tendsto_lozengeLiquidMeasure_real_setOf_forall_and_forall_vadd
    (hw : IsLiquidWeights (w 0) (w 1) (w 2)) {ι κ : Type*} [Finite ι] [Finite κ]
    {e : ι → TriEdge} {f : κ → TriEdge} (he : Function.Injective e) (hf : Function.Injective f) :
    Tendsto (fun d : ℤ × ℤ => (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real
        {ω | (∀ i, ω (e i) = true) ∧ ∀ j, ω (d +ᵥ f j) = true}) cofinite
      (𝓝 ((lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real {ω | ∀ i, ω (e i) = true} *
        (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real
          {ω | ∀ j, ω (f j) = true})) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hK : Tendsto (fun d => (lozengeKernel (w 0) (w 1) (w 2) d).re) cofinite (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto _).comp
      (tendsto_lozengeKernel_cofinite (w 0) (w 1) (w 2))
    rwa [Complex.zero_re] at h
  have hdet := (tendsto_det_sumElim_add_cofinite hK (fun i => (e i).blackFace.v)
    (fun i => (e i).whiteFace.v) (fun j => (f j).blackFace.v)
    fun j => (f j).whiteFace.v).const_mul ((∏ i, w (e i).k) * ∏ j, w (f j).k)
  rw [lozengeLiquidMeasure_real_setOf_forall_eq_re hw he,
    lozengeLiquidMeasure_real_setOf_forall_eq_re hw hf, mul_mul_mul_comm]
  refine hdet.congr' ?_
  filter_upwards [eventually_injective_sumElim_vadd he hf] with d hd
  have hset : {ω : TriEdge → Bool | (∀ i, ω (e i) = true) ∧ ∀ j, ω (d +ᵥ f j) = true} =
      {ω | ∀ x, ω (Sum.elim e (fun j => d +ᵥ f j) x) = true} := by
    ext ω
    simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  rw [hset, lozengeLiquidMeasure_real_setOf_forall_eq_re hw hd, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, TriEdge.vadd_k]
  refine congrArg (_ * Matrix.det ·) (Matrix.ext fun i j => ?_)
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, TriEdge.blackFace_vadd,
      TriEdge.whiteFace_vadd, TriFace.vadd_v]

/-- **`μ^w` is mixing** under the translations of the lattice, along the cofinite filter of
`ℤ × ℤ`. -/
theorem addMixingAlong_lozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    AddMixingAlong (ℤ × ℤ) (TriEdge → Bool)
      (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)) cofinite := by
  refine AddMixingAlong.of_isPiSystem measurableSpace_pi_eq_generateFrom_cylinder_true ?_ ?_
  · convert FullShift.isPiSystem_cylinder_fixed fun _ : TriEdge => true using 1
    ext
    simp [eq_comm]
  · rintro _ ⟨F, rfl⟩ _ ⟨E, rfl⟩
    have hset (D : Finset TriEdge) : FullShift.cylinder D (fun _ : TriEdge => true) =
        {ω | ∀ i : D, ω (i : TriEdge) = true} := by
      ext ω
      simp [FullShift.mem_cylinder]
    simp only [hset]
    -- The preimage under `d +ᵥ ·` asks for the translates by `-d` of the edges of `E`.
    refine ((tendsto_lozengeLiquidMeasure_real_setOf_forall_and_forall_vadd hw
      (e := fun i : F => (i : TriEdge)) (f := fun j : E => (j : TriEdge)) Subtype.val_injective
      Subtype.val_injective).comp neg_injective.tendsto_cofinite).congr fun d => ?_
    rw [Function.comp_apply]
    refine congrArg (Measure.real _) (ext fun ω => ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, vadd_config_apply]

/-- **Mixing of `μ^w`, for translated events**: `μ^w(A ∩ τ_d B) → μ^w(A) μ^w(B)` as `d` leaves
every finite subset of `ℤ × ℤ`, for all measurable `A` and `B`. -/
theorem tendsto_lozengeLiquidMeasure_real_inter_vadd (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    {A B : Set (TriEdge → Bool)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun d : ℤ × ℤ =>
        (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real (A ∩ (d +ᵥ B))) cofinite
      (𝓝 ((lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real A *
        (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)).real B)) := by
  refine (((addMixingAlong_lozengeLiquidMeasure hw).tendsto hA hB).comp
    neg_injective.tendsto_cofinite).congr fun d => ?_
  simp only [Function.comp_apply, preimage_vadd_neg]

/-- **`μ^w` is ergodic** under the translations of the lattice. -/
theorem ergodicVAdd_lozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2)) :
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool)
      (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)) :=
  (addMixingAlong_lozengeLiquidMeasure hw).ergodicVAdd

/-- `μ^w` is ergodic under every infinite group of translations. -/
theorem ergodicVAdd_addSubgroup_lozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    (H : AddSubgroup (ℤ × ℤ)) [Infinite H] :
    ErgodicVAdd H (TriEdge → Bool) (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)) :=
  (addMixingAlong_lozengeLiquidMeasure hw).ergodicVAdd_addSubgroup H

/-- For every `d₀ ≠ 0` the translation by `d₀` is ergodic for `μ^w`. -/
theorem ergodic_vadd_lozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    {d₀ : ℤ × ℤ} (hd₀ : d₀ ≠ 0) :
    Ergodic (d₀ +ᵥ · : (TriEdge → Bool) → TriEdge → Bool)
      (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)) :=
  (addMixingAlong_lozengeLiquidMeasure hw).ergodic_vadd
    (not_isOfFinAddOrder_of_isAddTorsionFree hd₀)

/-- **`μ^w` is ergodic under `ℤ d₀`** for every `d₀ ≠ 0`. -/
theorem ergodicVAdd_zmultiples_lozengeLiquidMeasure (hw : IsLiquidWeights (w 0) (w 1) (w 2))
    {d₀ : ℤ × ℤ} (hd₀ : d₀ ≠ 0) :
    ErgodicVAdd (AddSubgroup.zmultiples d₀) (TriEdge → Bool)
      (lozengeLiquidMeasure w hw : Measure (TriEdge → Bool)) :=
  have : Infinite (AddSubgroup.zmultiples d₀) :=
    infinite_zmultiples.2 (not_isOfFinAddOrder_of_isAddTorsionFree hd₀)
  ergodicVAdd_addSubgroup_lozengeLiquidMeasure hw _

end TauCeti
