/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.Index
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Catenation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Linearization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transfer
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Coefficient
import TauCeti.Geometry.Symplectic.Floer.Sobolev.LocalPerturbation
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.UniformSpace.UniformConvergence.Translate

/-!
# Changing the output Hamiltonian of a sphere with moving input ends

A sphere with moving input ends has input ends with centers `c i` and nonzero scales `a i`, and an
output end at `∞`; it is the plane minus the centers, `U = ℂ ∖ {c i}`, with the Hamiltonian
perturbation `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. The members of the
associativity family of the pair-of-pants product are Floer data on such spheres, and the index of
their linearized operator depends only on the end data
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_data`). For the
quadratic model ends it is `0`
(`index_floerConformalSobolevOperator_eq_zero_of_movingEnds_div_two_mul_norm_sq`, in the namespace
`TauCeti.SymplecticForm`).
The index in terms of the Conley–Zehnder indices of the end orbits comes from changing the end
Hamiltonians one end at a time, as for the pair of pants
(`TauCeti.SymplecticForm.exists_isFredholm_and_index_floerConformalSobolevOperator_update_eq`).
This file proves that step at the output end.

Let `F` be a finite-dimensional complex inner product space with `ω = Im ⟪·, ·⟫`
(`TauCeti.imInnerSymplecticForm`). Read in the positive end chart `φ'_∞` of the output end, the
output Hamiltonians `G` and `H'` have the end Hamiltonians `t ↦ -G(-t)` and `t ↦ -H'(-t)`; let `x`
and `y` be nondegenerate one-periodic orbits of these. Let `u` be a map of `U` with `u ∘ φ'_∞ = x`
beyond a height `T`, along which the realization `D_u : W^{1,2}_0 → L²` of the linearized Floer
operator of the datum with output Hamiltonian `G` and the structure `i`, for the weight
`TauCeti.Floer.movingEndsWeight c`, is Fredholm. Then there is a map `w`, equal to `u` below the
height `T` of the output end and to `y` far out on it, along which the operator of the datum with
output Hamiltonian `H'` is Fredholm of index

`ind D_w(H') = ind D_u(G) + CZ(-H'(-·), y) - CZ(-G(-·), x)`

(`exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_inf_eq`, in the
namespace `TauCeti.SymplecticForm`).

**The glued datum.** The map `w` is the pre-glued map `w_R = preglueEnd ∞ x u v R`
(`TauCeti.Floer.preglueEnd`) for the interpolating cylinder `v` from `x` to `y`
(`TauCeti.loopInterpolation`), along whose continuation datum the operator `D_v` is Fredholm of
index `CZ(y) - CZ(x)`
(`exists_bound_and_isFredholm_and_index_floerSobolevOperator_loopInterpolation`, in the namespace
`TauCeti.SymplecticForm`).
The datum along `w_R` keeps the input end data of `H` and puts on the output end the pair-of-pants
datum with a continuation neck at the height `2R` from `G` to `H'`
(`TauCeti.Floer.pairOfPantsContinuationPerturbation`, with vanishing input Hamiltonians). Below the
neck it is the datum with output Hamiltonian `G`, and beyond the neck that with `H'`. Off the input
ends it is the pair-of-pants datum with a continuation neck, so read in the chart of the output end
its coefficient field along `w_R` is, exactly, the rotated coefficient field of `D_v` at
`(s - 2R, t)`, as on the pair of pants
(`floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_comp_transferCoeff`, in the
namespace `TauCeti.SymplecticForm`).
Read in the chart, the coefficient fields do not depend on the weight
(`TauCeti.SymplecticForm.floerConformalJetCoeff_movingEndsWeight_comp_transferCoeff`).

**The index.** These are the hypotheses of the additivity of the index under gluing a cylinder
operator into an end of a sphere with moving input ends
(`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq`), packaged
on the domain from the chart by
`TauCeti.SymplecticForm.memLp_and_ae_floerConformalJetCoeff_preglueEnd_of_chart`. So for a long
neck the operator of the glued datum along `w_R` is Fredholm of index `ind D_u + ind D_v`. The glued
datum agrees with the datum with output Hamiltonian `H'` off the annulus between the heights `1` and
`2R + 1` of the output end, which is compact and misses the centers, so the two operators along
`w_R` differ by a compact operator
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_eqOn`).

The target is a symplectic vector space. The same step at the moving input ends, whose charts
`z ↦ c i + a i φ₀(z)` have nonunit scales, and the assembly of the index formula along the
associativity family are not treated here.

## Main results

* `exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_inf_eq`, in the
  namespace `TauCeti.SymplecticForm`: changing the output Hamiltonian of a sphere with moving input
  ends changes the index by a difference of Conley–Zehnder indices.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing continuation cylinders to the ends of punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Chapter 10, on the index of glued Cauchy–Riemann operators.
-/

public section

noncomputable section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} {ι : Type*} [Fintype ι] {c a : ι → ℂ} {H : ι → ℝ → V → ℝ}
  {G H' : ℝ → V → ℝ}

/-! ### The datum with a continuation neck on the output end -/

/-- The datum of a sphere with moving input ends with a continuation neck at the height `L` of its
output end: the data of the input ends of `H`, and on the output end the pair-of-pants datum with a
continuation neck at `L` from `G` to `H'`, whose input Hamiltonians vanish. -/
private def outputNeckPerturbation (c a : ι → ℂ) (H : ι → ℝ → V → ℝ) (G H' : ℝ → V → ℝ) (L : ℝ)
    (w : ℂ) (x : V) : ℂ →L[ℝ] ℝ :=
  puncturedSpherePerturbation c a H 0 w x +
    pairOfPantsContinuationPerturbation (Pi.single inf G) (Pi.single inf H') (fun _ ↦ L) w x

omit [Fintype ι] in
/-- On the ends other than the output end the Hamiltonians of the output datum vanish. -/
private theorem single_inf_eq_single_inf {p : Puncture} (hp : p ≠ inf) :
    Pi.single (M := fun _ : Puncture ↦ ℝ → V → ℝ) inf G p =
      Pi.single (M := fun _ : Puncture ↦ ℝ → V → ℝ) inf H' p := by
  simp [hp]

/-- **Below the neck the datum is that of `G`.** At a point whose height on the output end is at
most `L`, the datum with a continuation neck is the datum of the sphere with output Hamiltonian
`G`. -/
private theorem outputNeckPerturbation_of_le {L : ℝ} {w : ℂ}
    (hw : inf.endSign * (inf.endCoord w).re ≤ L) (x : V) :
    outputNeckPerturbation c a H G H' L w x = puncturedSpherePerturbation c a H G w x := by
  rw [outputNeckPerturbation,
    pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_forall_ne_eq_of_le (q := inf)
      (fun _ hp ↦ single_inf_eq_single_inf hp) hw,
    pairOfPantsPerturbation_single_inf, puncturedSpherePerturbation_def,
    puncturedSpherePerturbation_def, negativePlanePerturbation_zero, add_zero]

/-- **Beyond the neck the datum is that of `H'`.** At a point whose height on the output end is at
least `2` and at least `L + 1`, the datum with a continuation neck is the datum of the sphere with
output Hamiltonian `H'`. -/
private theorem outputNeckPerturbation_of_add_one_le {L : ℝ} {w : ℂ}
    (h2 : 2 ≤ inf.endSign * (inf.endCoord w).re) (hw : L + 1 ≤ inf.endSign * (inf.endCoord w).re)
    (x : V) :
    outputNeckPerturbation c a H G H' L w x = puncturedSpherePerturbation c a H H' w x := by
  rw [outputNeckPerturbation,
    pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_le (r := inf) h2 hw,
    pairOfPantsPerturbation_single_inf, puncturedSpherePerturbation_def,
    puncturedSpherePerturbation_def, negativePlanePerturbation_zero, add_zero]

/-- **Away from the input ends the datum is that of the pair of pants.** Off the supports of the
input end data, the datum with a continuation neck is the pair-of-pants datum with a continuation
neck on its output end. -/
private theorem outputNeckPerturbation_of_le_norm_sub {L : ℝ} {w : ℂ}
    (hw : ∀ i, ‖a i‖ * Real.exp (-(2 * Real.pi)) / 2 ≤ ‖w - c i‖) (x : V) :
    outputNeckPerturbation c a H G H' L w x =
      pairOfPantsContinuationPerturbation (Pi.single inf G) (Pi.single inf H') (fun _ ↦ L) w x := by
  rw [outputNeckPerturbation, puncturedSpherePerturbation_eq_negativePlanePerturbation hw,
    negativePlanePerturbation_zero, zero_add]

/-- Off the supports of the input end data, the datum of a sphere with moving input ends is the
pair-of-pants datum whose input Hamiltonians vanish. -/
private theorem puncturedSpherePerturbation_eq_pairOfPantsPerturbation_single_inf {w : ℂ}
    (hw : ∀ i, ‖a i‖ * Real.exp (-(2 * Real.pi)) / 2 ≤ ‖w - c i‖) (x : V) :
    puncturedSpherePerturbation c a H G w x = pairOfPantsPerturbation (Pi.single inf G) w x := by
  rw [puncturedSpherePerturbation_eq_negativePlanePerturbation hw,
    pairOfPantsPerturbation_single_inf]

omit [Fintype ι] in
/-- Beyond the height `1` of the output end, a point lies off the supports of the input end data
when the input discs lie in the disc `‖w‖ ≤ 2 exp (2π)`. -/
private theorem le_norm_sub_of_one_lt (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    {z : ℝ × ℝ} (hz : 1 < (positiveEndCoord inf z).1) (i : ι) :
    ‖a i‖ * Real.exp (-(2 * Real.pi)) / 2 ≤ ‖Complex.equivRealProdCLM.symm z - c i‖ := by
  have h8 := eight_lt_norm_of_one_lt_fst_positiveEndCoord_inf hz
  have hw := (lt_fst_positiveEndCoord_inf_iff (norm_pos_iff.1 (by linarith))).1 hz
  rw [mul_one] at hw
  have hexp : Real.exp (-(2 * Real.pi)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [Real.pi_pos])
  have hsub := norm_sub_norm_le (Complex.equivRealProdCLM.symm z) (c i)
  nlinarith [hout i, norm_nonneg (a i)]

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The datum with a continuation neck is smooth off the centers.** For period-one `Cⁿ`
Hamiltonians and a neck at a height `L ≥ 1`, the components of the datum are `Cⁿ` jointly in the
domain point, in real coordinates, and the target point, at every domain point other than the
centers. Near the points `0` and `1`, where the pair-of-pants datum is not defined, the datum is
that of the sphere with output Hamiltonian `G`. -/
private theorem contDiffAt_uncurry_outputNeckPerturbation {n : ℕ∞} (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ n (uncurry (H i))) (hG : Periodic G 1)
    (hGs : ContDiff ℝ n (uncurry G)) (hH' : Periodic H' 1) (hH's : ContDiff ℝ n (uncurry H'))
    (ha : ∀ i, a i ≠ 0) {L : ℝ} (hL : 1 ≤ L) {z : ℝ × ℝ}
    (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠ c i) (y : V) (v : ℂ) :
    ContDiffAt ℝ n
      (uncurry fun z x ↦ outputNeckPerturbation c a H G H' L (Complex.equivRealProdCLM.symm z) x v)
      (z, y) := by
  by_cases hzS : z ∈ thricePuncturedSphereReal
  · have hsingle (K : ℝ → V → ℝ) (hK : Periodic K 1) (hKs : ContDiff ℝ n (uncurry K))
        (q : Puncture) :
        Periodic ((Pi.single inf K : Puncture → ℝ → V → ℝ) q) 1 ∧
          ContDiff ℝ n (uncurry ((Pi.single inf K : Puncture → ℝ → V → ℝ) q)) := by
      rcases eq_or_ne q inf with rfl | hq
      · simpa using ⟨hK, hKs⟩
      · simp only [Pi.single_apply, hq, ↓reduceIte]
        exact ⟨fun _ ↦ rfl, contDiff_const⟩
    have h := (contDiffAt_uncurry_puncturedSpherePerturbation (Hout := (0 : ℝ → V → ℝ)) hH hHs
      (fun _ ↦ rfl) contDiff_const ha hz y v).add
      (contDiffAt_uncurry_pairOfPantsContinuationPerturbation (fun q ↦ (hsingle G hG hGs q).1)
        (fun q ↦ (hsingle H' hH' hH's q).1) (fun q ↦ (hsingle G hG hGs q).2)
        (fun q ↦ (hsingle H' hH' hH's q).2) (fun _ ↦ L) hzS y v)
    exact h.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
  · -- Near `0` and `1` the height on the output end is below the neck.
    have hzS' := mem_thricePuncturedSphereReal_iff.not.1 hzS
    have hsmall : ‖Complex.equivRealProdCLM.symm z‖ < 2 * Real.exp (2 * Real.pi) := by
      have h1 : ‖Complex.equivRealProdCLM.symm z‖ ≤ 1 := by
        rcases not_and_or.1 hzS' with h | h
        · rw [not_not.1 h, norm_zero]; exact zero_le_one
        · rw [not_not.1 h, norm_one]
      have : 1 < 2 * Real.exp (2 * Real.pi) := by
        nlinarith [Real.add_one_le_exp (2 * Real.pi), Real.pi_pos]
      linarith
    have hev : ∀ᶠ p in 𝓝 (z, y), ‖Complex.equivRealProdCLM.symm p.1‖ <
        2 * Real.exp (2 * Real.pi) :=
      ((continuous_norm.comp (Complex.equivRealProdCLM.symm.continuous.comp continuous_fst)).tendsto
        (z, y)).eventually (gt_mem_nhds hsmall)
    refine (contDiffAt_uncurry_puncturedSpherePerturbation (Hout := G) hH hHs hG hGs ha hz y
      v).congr_of_eventuallyEq (hev.mono fun p hp ↦ ?_)
    simp only [Function.uncurry_def]
    rw [outputNeckPerturbation_of_le (by
      rw [endSign_inf, neg_one_mul]
      exact (neg_re_endCoord_inf_le zero_le_one (by rw [mul_one]; exact hp.le)).trans hL)]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The end Hamiltonian of the output end of the pair-of-pants data with output Hamiltonian `G` is
`t ↦ -G(-t)`. -/
private theorem positiveEndHamiltonian_single_inf (G : ℝ → V → ℝ) :
    positiveEndHamiltonian (Pi.single (M := fun _ : Puncture ↦ ℝ → V → ℝ) inf G) inf =
      fun t y ↦ -G (-t) y := by
  funext t y
  simp [positiveEndHamiltonian_apply]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- On the disc `‖w‖ ≤ 2 exp (2π)` the datum of a sphere with moving input ends does not depend on
its output Hamiltonian. -/
private theorem puncturedSpherePerturbation_eq_of_norm_le {w : ℂ}
    (hw : ‖w‖ ≤ 2 * Real.exp (2 * Real.pi)) (x : V) :
    puncturedSpherePerturbation c a H G w x = puncturedSpherePerturbation c a H H' w x := by
  rw [puncturedSpherePerturbation_def, puncturedSpherePerturbation_def,
    negativePlanePerturbation_eq_zero_of_norm_le hw,
    negativePlanePerturbation_eq_zero_of_norm_le hw]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- **The datum with a continuation neck differs from that of `H'` on a compact set.** For `R ≥ 1`,
off the annulus between the heights `1` and `2R + 1` of the output end, which is a compact subset
of the sphere minus the centers, the datum with a continuation neck at `2R` is the datum of the
sphere with output Hamiltonian `H'`. -/
private theorem exists_isCompact_forall_outputNeckPerturbation_eq (ha : ∀ i, a i ≠ 0)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} ∧
      ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} \ K, ∀ k : ℂ,
        (fun y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y k) =
          fun y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y k := by
  refine ⟨Complex.equivRealProdCLM.symm ⁻¹' {w : ℂ | 2 * Real.exp (2 * Real.pi) ≤ ‖w‖ ∧
      ‖w‖ ≤ 2 * Real.exp (2 * Real.pi * (2 * R + 1))},
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      ((isCompact_closedBall (0 : ℂ) _).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
        fun w hw ↦ mem_closedBall_zero_iff.2 hw.2),
    fun z hz i h ↦ ?_, fun z hz k ↦ funext fun y ↦ ?_⟩
  · -- The centers lie inside the disc `‖w‖ < 2 exp (2π)`.
    have hz1 := hz.1
    rw [h] at hz1
    linarith [hout i, norm_pos_iff.2 (ha i)]
  · have hzK := hz.2
    simp only [mem_preimage, mem_ofPred_eq, not_and_or, not_le] at hzK
    rcases hzK with h | h
    · -- Below the height `1` the neck datum is that of `G`, and neither output datum is on.
      rw [outputNeckPerturbation_of_le (by
          rw [endSign_inf, neg_one_mul]
          exact (neg_re_endCoord_inf_le zero_le_one (by rw [mul_one]; exact h.le)).trans
            (by linarith)),
        puncturedSpherePerturbation_eq_of_norm_le h.le]
    · -- Beyond the height `2R + 1` the neck datum is that of `H'`.
      have hσ := (lt_fst_positiveEndCoord_inf_iff (r := 2 * R + 1)
        (norm_pos_iff.1 (lt_of_le_of_lt (by positivity) h))).2 h
      rw [fst_positiveEndCoord] at hσ
      rw [outputNeckPerturbation_of_add_one_le (by linarith) (by linarith)]

/-- The continuation homotopy between the end Hamiltonians `t ↦ -G(-t)` and `t ↦ -H'(-t)` of the
output end is `Cⁿ` when `G` and `H'` are. -/
private theorem contDiff_uncurry_continuationHomotopy_neg_comp_neg {n : ℕ∞}
    (hGs : ContDiff ℝ n (uncurry G)) (hH's : ContDiff ℝ n (uncurry H')) :
    ContDiff ℝ n (uncurry (continuationHomotopy (fun t y ↦ -G (-t) y) fun t y ↦ -H' (-t) y)) := by
  rw [← positiveEndHamiltonian_single_inf G, ← positiveEndHamiltonian_single_inf H']
  exact contDiff_uncurry_continuationHomotopy
    (contDiff_uncurry_positiveEndHamiltonian (by simpa using hGs))
    (contDiff_uncurry_positiveEndHamiltonian (by simpa using hH's))

/-! ### Gluing the continuation cylinder into the output end -/

section Gluing

variable [FiniteDimensional ℝ V] {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Jq : ℝ → AlmostComplexStructure V} {x : ℝ → V} {u v : ℝ × ℝ → V} {T₀ R : ℝ}

omit [FiniteDimensional ℝ V] [Fintype ι] in
/-- **The pre-glued map is smooth.** If `u` is `Cⁿ` on the sphere minus the centers, and `v` is
`Cⁿ`, of period one in `t` and equal to the loop `x` for `s ≤ 0`, then for `R ≥ 1` the map
`preglueEnd ∞ x u v R` pre-glued at the output end is `Cⁿ` on the sphere minus the centers. -/
private theorem contDiffOn_preglueEnd_inf_of_eq [Finite ι] {n : ℕ∞}
    (hu : ContDiffOn ℝ n u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hv : ContDiff ℝ n v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : 1 ≤ R) :
    ContDiffOn ℝ n (preglueEnd inf x u v R)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  have := Fintype.ofFinite ι
  have hxv : x = fun t ↦ v (0, t) := funext fun t ↦ (hvx (0, t) le_rfl).symm
  exact contDiffOn_preglueEnd_inf (hxv ▸ hv.comp (contDiff_prodMk_right 0)) (hxv ▸ hvp 0) hv hvp hR
    (isWeight_movingEndsWeight c).isOpen hu

omit [FiniteDimensional ℝ V] [Fintype ι] in
/-- Beyond the height `1` of the output end, the pre-glued map of `C¹` pieces is differentiable. -/
private theorem differentiableAt_preglueEnd_inf_positiveEndChart [Finite ι]
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : 1 ≤ R) {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) :
    DifferentiableAt ℝ (preglueEnd inf x u v R) (positiveEndChart inf ζ) :=
  have := Fintype.ofFinite ι
  ((contDiffOn_preglueEnd_inf_of_eq hu hv hvp hvx hR).contDiffAt
    ((isWeight_movingEndsWeight c).isOpen.mem_nhds fun i ↦
      equivRealProdCLM_symm_positiveEndChart_inf_ne
        (fun i ↦ by linarith [hout i, norm_nonneg (a i)]) hζ i)).differentiableAt one_ne_zero

/-- **Beyond the height `T₀` the glued operator is the translated continuation cylinder.** Read in
the chart of the output end beyond `T₀`, the coefficient field of the datum with a continuation
neck at `2R` along `w_R = preglueEnd ∞ x u v R`, for the weight of the sphere with moving input
ends, is the rotated coefficient field of the continuation cylinder along `v` at `(s - 2R, t)`. -/
private theorem floerConformalJetCoeff_outputNeckPerturbation_preglueEnd_comp_transferCoeff
    (ω : SymplecticForm V) (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    (hG : Periodic G 1) (hH' : Periodic H' 1) (hGs : ∀ t, ContDiff ℝ 2 (G t))
    (hH's : ∀ t, ContDiff ℝ 2 (H' t)) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart inf ζ) = x ζ.2) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1) :
    (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y
          Complex.I)
        (preglueEnd inf x u v R) (positiveEndChart inf ζ)).comp
          ((positiveEndBandChart inf).transferCoeff (movingEndsWeight c) (fun _ ↦ 1) ζ) =
      (endModelRotation inf Jq (ζ.1 - 2 * R, ζ.2)).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v
          (ζ.1 - 2 * R, ζ.2)) := by
  have hfar := le_norm_sub_of_one_lt hout (z := positiveEndChart inf ζ)
    (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)
  -- Off the input ends the datum is the pair-of-pants datum with a continuation neck, whose
  -- reading in the chart does not depend on the weight.
  rw [ω.floerConformalJetCoeff_movingEndsWeight_comp_transferCoeff,
    ω.floerConformalJetCoeff_congr_data (Ks' := fun z y ↦ pairOfPantsContinuationPerturbation
        (Pi.single inf G) (Pi.single inf H') (fun _ ↦ 2 * R) (Complex.equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ pairOfPantsContinuationPerturbation (Pi.single inf G) (Pi.single inf H')
        (fun _ ↦ 2 * R) (Complex.equivRealProdCLM.symm z) y Complex.I) _ _ rfl
      (funext fun y ↦ by rw [outputNeckPerturbation_of_le_norm_sub hfar])
      (funext fun y ↦ by rw [outputNeckPerturbation_of_le_norm_sub hfar]),
    ← positiveEndHamiltonian_single_inf G, ← positiveEndHamiltonian_single_inf H']
  exact ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_comp_transferCoeff
    (G := Pi.single inf G) (H := Pi.single inf H') (q := inf) (by simpa using hG)
    (by simpa using hH') (by simpa using hGs) (by simpa using hH's) hT₀ hJeq hvp hux hvx hR hζ
    (differentiableAt_preglueEnd_inf_positiveEndChart hout hu hv hvp hvx (by linarith)
      (by linarith))

/-- **On the neck the operator of `u` is the translated continuation cylinder.** Read in the chart
of the output end at heights between `T₀` and `2R`, the coefficient field of the datum with output
Hamiltonian `G` along `u`, for the weight of the sphere with moving input ends, is the rotated
coefficient field of the continuation cylinder along `v` at `(s - 2R, t)`: there `u` and `v` are
both the loop `x`. -/
private theorem floerConformalJetCoeff_puncturedSpherePerturbation_comp_transferCoeff_eq
    (ω : SymplecticForm V) (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    (hG : Periodic G 1) (hH' : Periodic H' 1) (hGs : ∀ t, ContDiff ℝ 2 (G t))
    (hH's : ∀ t, ContDiff ℝ 2 (H' t)) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart inf ζ) = x ζ.2) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1) (hζR : ζ.1 < 2 * R) :
    (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
          Complex.I) u (positiveEndChart inf ζ)).comp
          ((positiveEndBandChart inf).transferCoeff (movingEndsWeight c) (fun _ ↦ 1) ζ) =
      (endModelRotation inf Jq (ζ.1 - 2 * R, ζ.2)).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v
          (ζ.1 - 2 * R, ζ.2)) := by
  have hfar := le_norm_sub_of_one_lt hout (z := positiveEndChart inf ζ)
    (by rw [fst_positiveEndCoord_positiveEndChart]; linarith)
  -- Off the input ends the datum is the pair-of-pants datum of `G`, which below the neck is the
  -- datum with a continuation neck, along the pre-glued map, which is `u` there.
  rw [ω.floerConformalJetCoeff_movingEndsWeight_comp_transferCoeff,
    ω.floerConformalJetCoeff_congr_data (Ks' := fun z y ↦ pairOfPantsPerturbation (Pi.single inf G)
        (Complex.equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ pairOfPantsPerturbation (Pi.single inf G)
        (Complex.equivRealProdCLM.symm z) y Complex.I) _ _ rfl
      (funext fun y ↦ by
        rw [puncturedSpherePerturbation_eq_pairOfPantsPerturbation_single_inf hfar])
      (funext fun y ↦ by
        rw [puncturedSpherePerturbation_eq_pairOfPantsPerturbation_single_inf hfar]),
    ← ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_eq
      (G := Pi.single inf G) (H := Pi.single inf H') (q := inf) (v := v)
      (fun _ hp ↦ single_inf_eq_single_inf hp) (by linarith) hux hvx hR
      (positiveEndChart_mem_thricePuncturedSphereReal (by linarith))
      (by rwa [fst_positiveEndCoord_positiveEndChart]),
    ← positiveEndHamiltonian_single_inf G, ← positiveEndHamiltonian_single_inf H']
  exact ω.floerConformalJetCoeff_pairOfPantsContinuationPerturbation_preglueEnd_comp_transferCoeff
    (G := Pi.single inf G) (H := Pi.single inf H') (q := inf) (by simpa using hG)
    (by simpa using hH') (by simpa using hGs) (by simpa using hH's) hT₀ hJeq hvp hux hvx hR hζ
    (differentiableAt_preglueEnd_inf_positiveEndChart hout hu hv hvp hvx (by linarith)
      (by linarith))

/-- **The ends of the two pieces match.** Let `N` be the coefficient field of the continuation
cylinder from `t ↦ -G(-t)` to `t ↦ -H'(-t)` along `v`, followed by the rotation of the chart of the
output end (`TauCeti.Floer.endModelRotation`). Then `N` is essentially bounded, and the coefficient
field of the datum with output Hamiltonian `G` along `u`, read in the chart as `s → ∞`, and `N` as
`s → -∞` both converge uniformly to the field `N(-T₀ - 2, ·)`. -/
private theorem memLp_and_tendstoUniformlyOn_outputNeck
    (ω : SymplecticForm V) (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi))
    (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G)) (hH' : Periodic H' 1)
    (hH's : ContDiff ℝ 2 (uncurry H'))
    (hJq : ContDiff ℝ 1 fun t ↦ (Jq t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart inf ζ) = x ζ.2) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v ζ‖ ≤
        Bv) :
    MemLp (fun ζ ↦ (endModelRotation inf Jq ζ).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v ζ))
        ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
          Complex.I) u (positiveEndChart inf (s, t))).comp
          ((positiveEndBandChart inf).transferCoeff (movingEndsWeight c) (fun _ ↦ 1) (s, t)))
      (fun t ↦ (endModelRotation inf Jq (-T₀ - 2, t)).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v
          (-T₀ - 2, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦ (endModelRotation inf Jq ζ).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v ζ))
      (fun t ↦ (endModelRotation inf Jq (-T₀ - 2, t)).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v
          (-T₀ - 2, t))) atBot (Icc 0 1) := by
  have hGt (t : ℝ) : ContDiff ℝ 2 (G t) := hGs.comp (contDiff_prodMk_right t)
  have hH't (t : ℝ) : ContDiff ℝ 2 (H' t) := hH's.comp (contDiff_prodMk_right t)
  obtain ⟨hRot, -, hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω inf
    (Jq := fun t _ ↦ Jq t) (contDiff_uncurry_continuationHomotopy_neg_comp_neg hGs hH's)
    (hJq.comp contDiff_fst) hv hvB
  -- Between `T₀` and `2R` the field of `u` read in the chart is `N` translated by `2R`.
  exact ⟨hRot.clm_comp ∞ hFv, tendstoUniformlyOn_of_eq_translate (by linarith)
    (M := fun ζ ↦ (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
          Complex.I) u (positiveEndChart inf ζ)).comp
          ((positiveEndBandChart inf).transferCoeff (movingEndsWeight c) (fun _ ↦ 1) ζ))
    (N := fun ζ ↦ (endModelRotation inf Jq ζ).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v ζ))
    fun R hR ζ hζ hζR ↦ floerConformalJetCoeff_puncturedSpherePerturbation_comp_transferCoeff_eq ω
      hout hG hH' hGt hH't hT₀ hJeq hu hux hv hvp hvx hR hζ hζR⟩

/-- **The linearized operator along the sphere with moving input ends pre-glued at its output end
with a continuation neck is glued.** With `N` as in `memLp_and_tendstoUniformlyOn_outputNeck`, there
is a bound `B` such that for every `δ > 0` and every large `R` the coefficient field of the datum
with a continuation neck at `2R` along `w_R = preglueEnd ∞ x u v R` is essentially bounded by `B`,
within `δ` of that of the datum with output Hamiltonian `G` along `u` below the height `R` of the
output end, and, read in the chart, within `δ` of `N(s - 2R, t)` beyond it. In fact both
differences vanish. -/
private theorem exists_floerConformalJetCoeff_outputNeckPerturbation_preglueEnd_glued
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hH' : Periodic H' 1) (hH's : ContDiff ℝ 2 (uncurry H'))
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart inf ζ) = x ζ.2) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v ζ‖ ≤
        Bv)
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
        Complex.I) u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})) :
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd inf x u v R)) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) ∧
      (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
        ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd inf x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
        (positiveEndCoord inf z).1 < R →
        ‖ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd inf x u v R) z -
          ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
              Complex.I) u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd inf x u v R) (positiveEndChart inf ζ)).comp
              ((positiveEndBandChart inf).transferCoeff (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          (endModelRotation inf Jq (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0)
              (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v
              (ζ.1 - 2 * R, ζ.2))‖ ≤ δ)  := by
  have hGt (t : ℝ) : ContDiff ℝ 2 (G t) := hGs.comp (contDiff_prodMk_right t)
  have hH't (t : ℝ) : ContDiff ℝ 2 (H' t) := hH's.comp (contDiff_prodMk_right t)
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i},
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
          Complex.I) u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  refine ⟨max (BM + 1) (2 * ((1 + Bv) * Bv + 1)), fun δ hδ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (T₀ + 2)] with R hR
  -- Below the height `R` the two data agree, and in the chart beyond `R - 1` both fields are
  -- exactly the translated field of the continuation cylinder.
  have hK' (z : ℝ × ℝ) (hzR : (positiveEndCoord inf z).1 < R) (k : ℂ) :
      (fun y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y k) =
        fun y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y k :=
    funext fun y ↦ by
      rw [outputNeckPerturbation_of_le (by rw [← fst_positiveEndCoord]; linarith)]
  refine memLp_and_ae_floerConformalJetCoeff_preglueEnd_of_chart ω (q := inf)
    (isWeight_movingEndsWeight c) hJ
    (fun z hz y ↦ contDiffAt_uncurry_outputNeckPerturbation hH hHs hG hGs hH' hH's ha
      (by linarith) hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_outputNeckPerturbation hH hHs hG hGs hH' hH's ha
      (by linarith) hz y Complex.I)
    (fun ζ hζ ↦ one_le_positiveEndBandChart_scale_mul_sqrt_movingEndsWeight c (by linarith))
    (fun z _ hzR ↦ ⟨hK' z hzR 1, hK' z hzR Complex.I⟩)
    (contDiffOn_preglueEnd_inf_of_eq hu hv hvp hvx (by linarith))
    (norm_endModelRotation_comp_floerJetCoeff_le ω (Jq := fun t _ ↦ Jq t) hvB) hMae hδ
    fun ζ hζ _ ↦ ⟨fun hζR ↦ ?_, fun hζR ↦ ?_⟩
  · rw [floerConformalJetCoeff_outputNeckPerturbation_preglueEnd_comp_transferCoeff ω hout hG hH'
      hGt hH't hT₀ hJeq hu hux hv hvp hvx (by linarith) (by linarith),
      floerConformalJetCoeff_puncturedSpherePerturbation_comp_transferCoeff_eq ω (R := R) hout hG
      hH' hGt hH't hT₀ hJeq hu hux hv hvp hvx (by linarith) (by linarith) (by linarith), sub_self,
      norm_zero]
    positivity
  · rw [floerConformalJetCoeff_outputNeckPerturbation_preglueEnd_comp_transferCoeff ω hout hG hH'
      hGt hH't hT₀ hJeq hu hux hv hvp hvx (by linarith) (by linarith), sub_self, norm_zero]
    positivity

/-- **Index additivity for a continuation cylinder glued into the output end of a sphere with
moving input ends.** Under the hypotheses of
`memLp_and_tendstoUniformlyOn_outputNeck`, if the operator `D_u` of
the datum with output Hamiltonian `G` along `u` and the operator `D_v` of the continuation cylinder
along `v` are Fredholm, then for every large `R` the operator of the datum with a continuation neck
at `2R` along `w_R = preglueEnd ∞ x u v R` has an essentially bounded coefficient field, is
Fredholm, and has index `ind D_u + ind D_v`. -/
private theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_outputNeck
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hH' : Periodic H' 1) (hH's : ContDiff ℝ 2 (uncurry H'))
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJq : ContDiff ℝ 1 fun t ↦ (Jq t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (positiveEndChart inf ζ) = x ζ.2) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y)) v ζ‖ ≤
        Bv)
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
        Complex.I) u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    (hDu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
        Complex.I) u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y))
        v).IsFredholm) :
    ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd inf x u v R)) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) ∧
      (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)).IsFredholm ∧
      (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)).index =
        (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
            Complex.I) u).index +
        (ω.floerSobolevOperator 2 (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (continuationHomotopy (fun t y ↦ -G (-t) y) (fun t y ↦ -H' (-t) y))
          v).index := by
  obtain ⟨hN, hMG, hNG⟩ := memLp_and_tendstoUniformlyOn_outputNeck ω hout hG hGs hH' hH's hJq hT₀
    hJeq hu hux hv hvp hvx hvB
  obtain ⟨B, hglued⟩ := exists_floerConformalJetCoeff_outputNeckPerturbation_preglueEnd_glued ω ha
    hout hH hHs hG hGs hH' hH's hJ hT₀ hJeq hu hux hv hvp hvx hvB hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω inf
    (Jq := fun t _ ↦ Jq t)
    (contDiff_uncurry_continuationHomotopy_neg_comp_neg hGs hH's)
    (hJq.comp contDiff_fst) hv hvB
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation of the chart is invertible, so the rotated `D_v` is Fredholm of the same index.
  obtain ⟨hDv', hindv⟩ := isFredholm_and_index_jetOperator_endModelRotation_comp inf hRot hRot' hFv
    hDv
  -- The index additivity of the linear gluing at the output end.
  obtain ⟨δ, hδ, R₀, hglue⟩ := exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq
    ha hsep hout none hM hN
    (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hMG) hNG hDu
    hDv' B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B (by simpa only [movingEndCoord_none] using hcore)
    (by simpa only [movingEndChart_none, transferCoeff_movingEndBandChart_none] using hend)
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hM', hF, hind⟩

end Gluing

/-! ### Changing the output Hamiltonian -/

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {H : ι → ℝ → F → ℝ} {G H' : ℝ → F → ℝ}

attribute [local instance] InnerProductSpace.complexToReal

/-- **From the datum with a continuation neck to the datum of `H'`.** Let `w` be `C¹` on the sphere
minus the centers. If the operator of the datum with a continuation neck at `2R`, `R ≥ 1`, along
`w` has an essentially bounded coefficient field and is Fredholm, then so is the operator of the
datum with output Hamiltonian `H'` along `w`, and the two have the same index: the two data agree
off a compact subset of the sphere minus the centers. -/
private theorem memLp_and_isFredholm_and_index_eq_of_outputNeck (ha : ∀ i, a i ≠ 0)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hH' : Periodic H' 1)
    (hH's : ContDiff ℝ 2 (uncurry H')) {R : ℝ} (hR : 1 ≤ R) {w : ℝ × ℝ → F}
    (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    (hM : MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y
        Complex.I) w) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    (hF : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y
        Complex.I) w).IsFredholm) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y
        Complex.I) w) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y
        Complex.I) w).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y
        Complex.I) w).index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ outputNeckPerturbation c a H G H' (2 * R) (Complex.equivRealProdCLM.symm z) y
          Complex.I) w).index := by
  have hΩ := isWeight_movingEndsWeight c
  obtain ⟨K, hK, hKU, hEq⟩ :=
    exists_isCompact_forall_outputNeckPerturbation_eq (H := H) (G := G) (H' := H') ha hout hR
  have hMH := (imInnerSymplecticForm F).memLp_floerConformalJetCoeff_of_eqOn
    hΩ.isOpen.measurableSet hM
    ((imInnerSymplecticForm F).continuousOn_floerConformalJetCoeff hΩ (fun _ _ ↦ contDiffAt_const)
      (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation hH hHs hH' hH's ha hz _ 1)
      (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation hH hHs hH' hH's ha hz _ Complex.I)
      hw) hK hKU (fun z hz ↦ hEq z hz 1) (fun z hz ↦ hEq z hz Complex.I)
  exact ⟨hMH, ((imInnerSymplecticForm F).isFredholm_floerConformalSobolevOperator_iff_of_eqOn hΩ hM
    hMH hK hKU (fun z hz ↦ hEq z hz 1) (fun z hz ↦ hEq z hz Complex.I)).2 hF,
    (imInnerSymplecticForm F).index_floerConformalSobolevOperator_eq_of_eqOn hΩ hM hMH hK hKU
      (fun z hz ↦ hEq z hz 1) (fun z hz ↦ hEq z hz Complex.I) hF⟩

/-- **Changing the output Hamiltonian of a sphere with moving input ends.** Let `F` be a
finite-dimensional complex inner product space with `ω = Im ⟪·, ·⟫`, and let a sphere with moving
input ends have centers `c i` and nonzero scales `a i` whose discs `‖w - c i‖ < ‖a i‖ / 2` are
pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, period-one `C²` input Hamiltonians `H i`,
and period-one `C³` output Hamiltonians `G` and `H'`. Read in the chart of the output end, their
end Hamiltonians are `t ↦ -G(-t)` and `t ↦ -H'(-t)`; let these have globally Lipschitz vector
fields and nondegenerate one-periodic orbits `x` and `y`. Let `u` be `C³` on the sphere minus the
centers, with `u ∘ φ'_∞ = x` beyond a height `T ≥ 2` of the output end, along which the realization
`D_u : W^{1,2}_0 → L²` of the linearized Floer operator of the datum with output Hamiltonian `G`
and the structure `i`, for the weight `TauCeti.Floer.movingEndsWeight c`, is Fredholm with an
essentially bounded coefficient field.

Then there is a map `w`, `C³` on the sphere minus the centers, equal to `u` wherever the height on
the output end is at most `T`, in particular on all the input ends, and equal to `y` beyond some
height of the output end, along which the realization of the linearized Floer operator of the datum
with output Hamiltonian `H'` and the structure `i` has an essentially bounded coefficient field and
is Fredholm, of index

`ind D_w(H') = ind D_u(G) + CZ(-H'(-·), y) - CZ(-G(-·), x)`.

The map `w` glues the interpolating cylinder from `x` to `y` into the output end of `u`, along a
long neck. -/
theorem exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_inf_eq
    (ha : ∀ i, a i ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hG : Periodic G 1) (hGs : ContDiff ℝ 3 (uncurry G))
    (hH' : Periodic H' 1) (hH's : ContDiff ℝ 3 (uncurry H')) {ΛG ΛH : ℝ≥0}
    (hXG : LipschitzWith ΛG
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -G (-t) y))
    (hXH : LipschitzWith ΛH
      ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension fun t y ↦ -H' (-t) y))
    {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -G (-t) y) (x t)) t)
    (hxp : Periodic x 1)
    (hndx : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -G (-t) y) hXG 0 1)
        (x 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y
      ((imInnerSymplecticForm F).hamiltonianVectorField (fun y ↦ -H' (-t) y) (y t)) t)
    (hyp : Periodic y 1)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (fun t y ↦ -H' (-t) y) hXH 0 1)
        (y 0))
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 3 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})
    {T : ℝ} (hT : 2 ≤ T) (hux : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → u (positiveEndChart inf ζ) = x ζ.2)
    (hM : MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
        Complex.I) u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    (hDu : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
        Complex.I) u).IsFredholm) :
    ∃ w : ℝ × ℝ → F,
      ContDiffOn ℝ 3 w {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} ∧
      (∀ z : ℝ × ℝ, (positiveEndCoord inf z).1 ≤ T → w z = u z) ∧ ∃ T' ≥ T,
      (∀ ζ : ℝ × ℝ, T' ≤ ζ.1 → w (positiveEndChart inf ζ) = y ζ.2) ∧
      MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y
          Complex.I) w) ∞
          (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}) ∧
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y
          Complex.I) w).IsFredholm ∧
      (((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H H' (Complex.equivRealProdCLM.symm z) y
          Complex.I) w).index : ℝ) =
        ((imInnerSymplecticForm F).floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)
          (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ puncturedSpherePerturbation c a H G (Complex.equivRealProdCLM.symm z) y
            Complex.I) u).index +
        ((imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -H' (-t) y)
            ((hH's.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) -
          (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := fun t y ↦ -G (-t) y)
            ((hGs.comp (contDiff_fst.neg.prodMk contDiff_snd)).neg.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt))  := by
  have hGr : ContDiff ℝ 3 (uncurry fun t y ↦ -G (-t) y) := by
    simpa only [positiveEndHamiltonian_single_inf] using contDiff_uncurry_positiveEndHamiltonian
      (H := Pi.single inf G) (q := inf) (n := 3) (by simpa using hGs)
  have hH'r : ContDiff ℝ 3 (uncurry fun t y ↦ -H' (-t) y) := by
    simpa only [positiveEndHamiltonian_single_inf] using contDiff_uncurry_positiveEndHamiltonian
      (H := Pi.single inf H') (q := inf) (n := 3) (by simpa using hH's)
  have hGrp : Periodic (fun t y ↦ -G (-t) y) 1 := fun t ↦ by
    simp only [neg_add, ← sub_eq_add_neg, hG.sub_eq]
  have hH'rp : Periodic (fun t y ↦ -H' (-t) y) 1 := fun t ↦ by
    simp only [neg_add, ← sub_eq_add_neg, hH'.sub_eq]
  -- Along the interpolating cylinder `v` from `x` to `y`, `D_v` is Fredholm of index
  -- `CZ(y) - CZ(x)`.
  have hxc : ContDiff ℝ 3 x :=
    (imInnerSymplecticForm F).contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2) hGr hx
  have hyc : ContDiff ℝ 3 y :=
    (imInnerSymplecticForm F).contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2) hH'r hy
  have hv : ContDiff ℝ 3 (loopInterpolation x y) := contDiff_loopInterpolation hxc hyc
  have hvp := periodic_loopInterpolation hxp hyp
  have hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → loopInterpolation x y ζ = x ζ.2 :=
    fun ⟨_, t⟩ hs ↦ loopInterpolation_of_nonpos _ _ hs t
  obtain ⟨⟨Bv, hvB⟩, hDv, hindv⟩ :=
    exists_bound_and_isFredholm_and_index_floerSobolevOperator_loopInterpolation _
      imInnerSymplecticForm_apply hXG hGr hGrp hXH hH'r hH'rp hx hxp hndx hy hyp hndy
  -- Glue `v` into the output end of `u` along a long neck, which adds the indices; far out the
  -- glued map is `y`, and the datum with the neck has the index of the datum of `H'`.
  obtain ⟨R, ⟨hM', hF', hind'⟩, hR⟩ :=
    ((eventually_isFredholm_and_index_floerConformalSobolevOperator_outputNeck
      (imInnerSymplecticForm F) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (Jq := fun _ ↦ AlmostComplexStructure.ofComplexModule F) ha hsep hout hH hHs hG
      (hGs.of_le (by norm_num)) hH' (hH's.of_le (by norm_num)) (fun _ _ _ ↦ contDiffAt_const)
      contDiff_const hT (fun _ _ ↦ rfl) (hu.of_le (by norm_num)) hux (hv.of_le (by norm_num)) hvp
      hvx hvB hM hDu hDv).and (eventually_ge_atTop (T + 1))).exists
  have hwc : ContDiffOn ℝ 3 (preglueEnd inf x u (loopInterpolation x y) R)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
    contDiffOn_preglueEnd_inf hxc hxp hv hvp (by linarith) (isWeight_movingEndsWeight c).isOpen hu
  obtain ⟨hMH, hFH, hindH⟩ := memLp_and_isFredholm_and_index_eq_of_outputNeck ha hout hH hHs hH'
    (hH's.of_le (by norm_num)) (by linarith) (hwc.of_le (by norm_num)) hM' hF'
  refine ⟨_, hwc, fun z hz ↦ preglueEnd_eq_of_fst_positiveEndCoord_le (by linarith) hux hvx hR
      (by linarith), 2 * R + 1, by linarith, fun ζ hζ ↦ ?_, hMH, hFH, ?_⟩
  · rw [preglueEnd_positiveEndChart_of_le hvp (by linarith) hux hvx hR (by linarith),
      loopInterpolation_of_one_le _ _ (by linarith)]
  · rw [hindH, hind', Int.cast_add, hindv]

end Index

end TauCeti.SymplecticForm
