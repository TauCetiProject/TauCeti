/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Catenation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
import TauCeti.Geometry.Symplectic.Floer.Sobolev.LocalPerturbation
import TauCeti.Topology.UniformSpace.UniformConvergence.Translate
import TauCeti.MeasureTheory.Function.Holder

/-!
# Changing an input Hamiltonian of a sphere with moving input ends

A sphere with moving input ends has input ends with centers `c j` and nonzero scales `a j`, and an
output end at `∞`; it is the plane minus the centers, `U = ℂ ∖ {c j}`, with the Hamiltonian
perturbation `TauCeti.Floer.puncturedSpherePerturbation c a H Hout`. The members of the
associativity family of the pair-of-pants product are Floer data on such spheres, and the index of
their linearized operator depends only on the end data
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_data`). The index in
terms of the Conley–Zehnder indices of the end orbits comes from changing the end Hamiltonians one
end at a time, as for the pair of pants
(`TauCeti.SymplecticForm.exists_isFredholm_and_index_floerConformalSobolevOperator_update_eq`).
That step at the output end is
`exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_inf_eq`, in the
namespace `TauCeti.SymplecticForm`; this file proves it at an input end.

Let `F` be a finite-dimensional complex inner product space with `ω = Im ⟪·, ·⟫`
(`TauCeti.imInnerSymplecticForm`). The input end `i` is the end `0` of the pair of pants moved by
`w ↦ c i + a i w`, read in the chart `ψ_i = TauCeti.Floer.movingEndChart c a (some i)`, in which the
datum is `H i(t) dt` far out. Let `x` and `y` be nondegenerate one-periodic orbits of `H i` and of a
second Hamiltonian `H'`, and let `u` be a map of `U` with `u ∘ ψ_i = x` beyond a height `T`, along
which the realization `D_u : W^{1,2}_0 → L²` of the linearized Floer operator of the datum of `H`
and the structure `i`, for the weight `TauCeti.Floer.movingEndsWeight c`, is Fredholm. Then there
is a map `w`, equal to `u` below the height `T` of the input end `i` and to `y` far out on it, along
which the operator of the datum whose input Hamiltonian at `i` is `H'` is Fredholm of index

`ind D_w(update H i H') = ind D_u(H) + CZ(H', y) - CZ(H i, x)`

(`exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_some_eq`, in the
namespace `TauCeti.SymplecticForm`). On an input end the end Hamiltonian is the Hamiltonian of the
end itself, with no reversal of time.

**The glued datum.** The map `w` is the map `w_R = preglueAffineEnd (c i) (a i) 0 x u v R`
pre-glued at the input end `i` (`TauCeti.Floer.preglueAffineEnd`) for the interpolating cylinder
`v` from `x` to `y` (`TauCeti.loopInterpolation`), along whose continuation datum the operator `D_v`
is Fredholm of index `CZ(y) - CZ(x)`
(`exists_bound_and_isFredholm_and_index_floerSobolevOperator_loopInterpolation`, in the namespace
`TauCeti.SymplecticForm`). The datum along `w_R` keeps the data of the other ends and, at a point of
height `σ` on the input end `i`, uses the input end datum of the continuation homotopy from `H i` to
`H'` frozen at `σ - 2R`. Below the neck it is the datum of `H`, beyond the neck that of
`update H i H'`, and it is smooth off the centers: the height is a smooth coordinate there. At a
point of the chart, where the frozen datum is `H_f(t) dt` for a single Hamiltonian `H_f`, the
coefficient field of the glued datum, composed with the jet coefficient of the transfer, is the
rotated coefficient field of the end datum
(`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_sub_le`,
with no error term since the structure does not depend on the target point). Beyond the height `T`
the map `w_R` read in the chart is the translate `v(s - 2R, t)`, so the coefficient field of the
glued datum along `w_R` is, exactly, the rotated coefficient field of `D_v` at `(s - 2R, t)`.

**The index.** These are the hypotheses of the additivity of the index under gluing a cylinder
operator into an end of a sphere with moving input ends
(`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq`), packaged on
the domain from the chart by
`TauCeti.SymplecticForm.memLp_and_ae_floerConformalJetCoeff_preglueAffineEnd_of_movingEndChart`. So
for a long neck the operator of the glued datum along `w_R` is Fredholm of index
`ind D_u + ind D_v`, the rotation of the chart being invertible. The glued datum agrees with the
datum of `update H i H'` off the part of the input end `i` between the heights `1` and `2R + 1`,
which is compact and misses the centers, so the two operators along `w_R` differ by a compact
operator (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_eqOn`).

The target is a symplectic vector space.

## Main results

* `exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_some_eq`, in the
  namespace `TauCeti.SymplecticForm`: changing an input Hamiltonian of a sphere with moving input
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
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] {c a : ι → ℂ}
  {H : ι → ℝ → V → ℝ} {H' Hout : ℝ → V → ℝ} {i : ι}

/-! ### The datum with a continuation neck on an input end -/

/-- The datum of a sphere with moving input ends with a continuation neck at the height `L` of its
input end `i`: at a point `w` of height `σ` on that end, the datum of the sphere whose input
Hamiltonian at `i` is the continuation homotopy from `H i` to `H'` frozen at `σ - L`. -/
private def inputNeckPerturbation (c a : ι → ℂ) (H : ι → ℝ → V → ℝ) (i : ι)
    (H' Hout : ℝ → V → ℝ) (L : ℝ) (w : ℂ) (x : V) : ℂ →L[ℝ] ℝ :=
  puncturedSpherePerturbation c a
    (update H i fun t y ↦
      continuationHomotopy (H i) H' ((zero.endCoord ((w - c i) / a i)).re - L, t) y)
    Hout w x

/-- **Below the neck the datum is that of `H`.** At a point whose height on the input end `i` is
at most `L`, the datum with a continuation neck is the datum of the sphere with input
Hamiltonians `H`. -/
private theorem inputNeckPerturbation_of_le {L : ℝ} {w : ℂ}
    (hw : (zero.endCoord ((w - c i) / a i)).re ≤ L) (x : V) :
    inputNeckPerturbation c a H i H' Hout L w x = puncturedSpherePerturbation c a H Hout w x := by
  have hK : (fun t y ↦ continuationHomotopy (H i) H'
      ((zero.endCoord ((w - c i) / a i)).re - L, t) y) = H i :=
    funext fun t ↦ funext fun y ↦ continuationHomotopy_of_nonpos (by dsimp only; linarith) y
  rw [inputNeckPerturbation, hK, update_eq_self]

/-- **Beyond the neck the datum is that of `H'`.** At a point whose height on the input end `i` is
at least `L + 1`, the datum with a continuation neck is the datum of the sphere whose input
Hamiltonian at `i` is `H'`. -/
private theorem inputNeckPerturbation_of_add_one_le {L : ℝ} {w : ℂ}
    (hw : L + 1 ≤ (zero.endCoord ((w - c i) / a i)).re) (x : V) :
    inputNeckPerturbation c a H i H' Hout L w x =
      puncturedSpherePerturbation c a (update H i H') Hout w x := by
  have hK : (fun t y ↦ continuationHomotopy (H i) H'
      ((zero.endCoord ((w - c i) / a i)).re - L, t) y) = H' :=
    funext fun t ↦ funext fun y ↦ continuationHomotopy_of_one_le (by dsimp only; linarith) y
  rw [inputNeckPerturbation, hK]

omit [DecidableEq ι] in
/-- The input end datum vanishes at points of height at most `1` on its end, whatever its
Hamiltonian. -/
private theorem inputEndPerturbation_eq_zero_of_re_le_one {c a w : ℂ} {K : ℝ → V → ℝ}
    (hw : (zero.endCoord ((w - c) / a)).re ≤ 1) (x : V) :
    inputEndPerturbation c a K w x = 0 := by
  ext v
  simp [inputEndPerturbation_apply, positivePlanePerturbation_def,
    Real.smoothTransition.zero_of_nonpos
      (show (zero.endCoord ((w - c) / a)).re - 1 ≤ 0 by linarith)]

/-- Changing the Hamiltonian of the input end `i` adds the difference of the two input end data. -/
private theorem puncturedSpherePerturbation_update_eq_add (K : ℝ → V → ℝ) (w : ℂ) (x : V) :
    puncturedSpherePerturbation c a (update H i K) Hout w x =
      puncturedSpherePerturbation c a (update H i 0) Hout w x +
        inputEndPerturbation (c i) (a i) K w x := by
  simp only [puncturedSpherePerturbation_def, Fintype.sum_eq_add_sum_compl i, update_self,
    inputEndPerturbation_zero, zero_add]
  have hcompl (K' : ℝ → V → ℝ) : ∑ j ∈ {i}ᶜ, inputEndPerturbation (c j) (a j) (update H i K' j) w x
      = ∑ j ∈ {i}ᶜ, inputEndPerturbation (c j) (a j) (H j) w x :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [update_of_ne (by simpa using hj)]
  rw [hcompl, hcompl]
  abel

/-- **Below the height `1` the datum is that of `H'`.** At a point of height at most `1` on the
input end `i`, the datum with a continuation neck is the datum of the sphere whose input
Hamiltonian at `i` is `H'`: neither input end datum at `i` is switched on there. -/
private theorem inputNeckPerturbation_of_le_one {L : ℝ} {w : ℂ}
    (hw : (zero.endCoord ((w - c i) / a i)).re ≤ 1) (x : V) :
    inputNeckPerturbation c a H i H' Hout L w x =
      puncturedSpherePerturbation c a (update H i H') Hout w x := by
  rw [inputNeckPerturbation, puncturedSpherePerturbation_update_eq_add,
    puncturedSpherePerturbation_update_eq_add (K := H'),
    inputEndPerturbation_eq_zero_of_re_le_one hw, inputEndPerturbation_eq_zero_of_re_le_one hw]

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The datum with a continuation neck is smooth off the centers.** For period-one `Cⁿ`
Hamiltonians and nonzero scales, the components of the datum with a continuation neck on the input
end `i` are `Cⁿ` jointly in the domain point, in real coordinates, and the target point, at every
domain point other than the centers. -/
private theorem contDiffAt_uncurry_inputNeckPerturbation {n : ℕ∞} (hH : ∀ j, Periodic (H j) 1)
    (hHs : ∀ j, ContDiff ℝ n (uncurry (H j))) (hH' : Periodic H' 1)
    (hH's : ContDiff ℝ n (uncurry H')) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ n (uncurry Hout)) (ha : ∀ j, a j ≠ 0) (L : ℝ) {z : ℝ × ℝ}
    (hz : ∀ j, Complex.equivRealProdCLM.symm z ≠ c j) (y : V) (v : ℂ) :
    ContDiffAt ℝ n (uncurry fun z x ↦
      inputNeckPerturbation c a H i H' Hout L (Complex.equivRealProdCLM.symm z) x v) (z, y) := by
  -- The height on the end `i` is carried along as a coordinate of the target point: the frozen
  -- input end datum at `w` is the input end datum of `K t (σ, x) = C(σ - L, t, x)` at `(σ(w), x)`.
  set K : ℝ → ℝ × V → ℝ := fun t p ↦ continuationHomotopy (H i) H' (p.1 - L, t) p.2
  have hK : Periodic K 1 := fun t ↦ funext fun p ↦
    congrFun (continuationHomotopy_add_one (hH i) hH' (p.1 - L) t) p.2
  have hKs : ContDiff ℝ n (uncurry K) :=
    (contDiff_uncurry_continuationHomotopy (hHs i) hH's).comp
      (((contDiff_snd.fst.sub contDiff_const).prodMk contDiff_fst).prodMk contDiff_snd.snd)
  have h0 (j : ι) : Periodic (update H i 0 j) 1 ∧ ContDiff ℝ n (uncurry (update H i 0 j)) := by
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact ⟨fun _ ↦ rfl, contDiff_const⟩
    · rw [update_of_ne hj]
      exact ⟨hH j, hHs j⟩
  have heq (z : ℝ × ℝ) (x : V) :
      inputNeckPerturbation c a H i H' Hout L (Complex.equivRealProdCLM.symm z) x v =
        puncturedSpherePerturbation c a (update H i 0) Hout (Complex.equivRealProdCLM.symm z) x v +
          inputEndPerturbation (c i) (a i) K (Complex.equivRealProdCLM.symm z)
            (movingEndCoord c a (some i) z, x) v := by
    rw [inputNeckPerturbation, puncturedSpherePerturbation_update_eq_add, add_apply,
      movingEndCoord_some]
    simp only [inputEndPerturbation_apply, positivePlanePerturbation_def, K]
  have h1 := contDiffAt_uncurry_puncturedSpherePerturbation (fun j ↦ (h0 j).1)
    (fun j ↦ (h0 j).2) hHout hHouts ha hz y v
  have hg : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × V ↦
      (Complex.equivRealProdCLM.symm q.1, (movingEndCoord c a (some i) q.1, q.2))) (z, y) :=
    (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).contDiffAt.prodMk
      (((contDiffAt_movingEndCoord (fun j _ _ ↦ hz j)
        (fun h ↦ (Option.some_ne_none i h).elim)).comp (z, y) contDiffAt_fst).prodMk
        contDiffAt_snd)
  have h2 := ((contDiffAt_inputEndPerturbation_prod hK hKs (ha i) (hz i)
    (movingEndCoord c a (some i) z, y)).comp (z, y) hg).clm_apply (contDiffAt_const (c := v))
  exact (h1.add h2).congr_of_eventuallyEq (.of_forall fun q ↦ heq q.1 q.2)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- **The datum with a continuation neck differs from that of `H'` on a compact set.** Off the
image of `[1, 2R + 1] × [0, 1]` under the chart of the input end `i`, which is a compact subset of
the sphere minus the centers, the datum with a continuation neck at `2R` is the datum of the sphere
whose input Hamiltonian at `i` is `H'`. -/
private theorem exists_isCompact_forall_inputNeckPerturbation_eq (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (R : ℝ) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} ∧
      ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} \ K, ∀ k : ℂ,
        (fun y ↦ inputNeckPerturbation c a H i H' Hout (2 * R) (Complex.equivRealProdCLM.symm z) y
          k) = fun y ↦ puncturedSpherePerturbation c a (update H i H') Hout
            (Complex.equivRealProdCLM.symm z) y k := by
  refine ⟨movingEndChart c a (some i) '' (Icc 1 (2 * R + 1) ×ˢ Icc 0 1),
    (isCompact_Icc.prod isCompact_Icc).image
      (contDiff_movingEndChart c a (some i) (n := 0)).continuous,
    ?_, fun z hz k ↦ funext fun y ↦ ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩ j
    rw [movingEndChart_some]
    exact equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
      (by linarith [hζ.1.1]) j
  · -- The two data differ only at heights strictly between `1` and `2R + 1` on the end `i`, and
    -- such points lie in the image of the chart.
    have hσ := movingEndCoord_some c a i z
    rcases le_or_gt (movingEndCoord c a (some i) z) 1 with h | h
    · rw [inputNeckPerturbation_of_le_one (by rwa [← hσ])]
    rcases le_or_gt (2 * R + 1) (movingEndCoord c a (some i) z) with h' | h'
    · rw [inputNeckPerturbation_of_add_one_le (by rwa [← hσ])]
    obtain ⟨ζ, hζ1, hζ2, hζz⟩ := exists_mem_Ico_movingEndChart_eq (by linarith : 0 <
      movingEndCoord c a (some i) z)
    exact (hz.2 ⟨ζ, ⟨⟨by linarith, by linarith⟩, Ico_subset_Icc_self hζ2⟩, hζz⟩).elim

/-! ### Gluing the continuation cylinder into the input end -/

section Gluing

variable [FiniteDimensional ℝ V] {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Jq : ℝ → AlmostComplexStructure V} {x : ℝ → V} {u v : ℝ × ℝ → V} {T₀ R : ℝ}

omit [FiniteDimensional ℝ V] [DecidableEq ι] [Fintype ι] in
/-- **Beyond the height `T₀` the pre-glued map is the translated cylinder.** Let `u` be the loop `x`
beyond the height `T₀ > 0` of the input end `i`, read in its chart, and let `v` be `x` for `s ≤ 0`.
For `R ≥ T₀ + 1`, the map `preglueAffineEnd (c i) (a i) 0 x u v R` pre-glued at the input end `i`
is `v(s - 2R, t)` at the point `(s, t)` of the chart with `s ≥ T₀`. -/
private theorem preglueAffineEnd_movingEndChart_of_le (ha : ∀ j, a j ≠ 0)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hT₀ : 0 < T₀)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (movingEndChart c a (some i) ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    preglueAffineEnd (c i) (a i) zero x u v R (movingEndChart c a (some i) ζ) =
      v (ζ.1 - 2 * R, ζ.2) := by
  rw [movingEndChart_some, ← realChart_add_mul_comp_positiveEndChart_zero] at hux ⊢
  rw [preglueAffineEnd_eq_preglueEndChart]
  exact preglueEndChart_chart_of_le (isEndChart_realChart_add_mul_comp_positiveEndChart zero (ha i))
    hvp hT₀ hux hvx hR hζ

omit [FiniteDimensional ℝ V] [DecidableEq ι] [Fintype ι] in
/-- **On the neck the pre-glued map is `u`.** Under the hypotheses of
`preglueAffineEnd_movingEndChart_of_le`, near every point of the sphere minus the centers whose
height on the input end `i` lies strictly between `T₀` and `2R`, the map
`preglueAffineEnd (c i) (a i) 0 x u v R` is `u`: there both are the loop `x`. -/
private theorem preglueAffineEnd_eventuallyEq_of_lt_of_lt (ha : ∀ j, a j ≠ 0)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hT₀ : 0 < T₀)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (movingEndChart c a (some i) ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c i) (hzT : T₀ < movingEndCoord c a (some i) z)
    (hzR : movingEndCoord c a (some i) z < 2 * R) :
    preglueAffineEnd (c i) (a i) zero x u v R =ᶠ[𝓝 z] u := by
  have hc : ContinuousAt (movingEndCoord c a (some i)) z :=
    (contDiffAt_movingEndCoord (n := 0) (fun j hj _ ↦ by cases hj; exact hz)
      (fun h ↦ (Option.some_ne_none i h).elim)).continuousAt
  filter_upwards [hc.eventually_lt continuousAt_const hzR,
    continuousAt_const.eventually_lt hc hzT] with z' h₁ h₂
  obtain ⟨ζ, hζ1, hζz⟩ :=
    exists_movingEndChart_eq (by linarith : 0 < movingEndCoord c a (some i) z')
  rw [← hζz, preglueAffineEnd_movingEndChart_of_le ha hvp hT₀ hux hvx hR (by rw [hζ1]; exact h₂.le),
    hvx _ (by dsimp only; rw [hζ1]; linarith), hux ζ (by rw [hζ1]; exact h₂.le)]

/-- **The datum with a continuation neck read in the chart of the input end.** At a point `ψ_i(ζ)`
of the chart of the input end `i` with `ζ.1 ≥ 2`, where the structures are `J_q(ζ.2)`, the
coefficient field of the datum with a continuation neck at `2R` along a map `f` differentiable
there, composed with the jet coefficient of the transfer, is the coefficient field of the
translated continuation datum `C(s - 2R, t) dt` along `f ∘ ψ_i` followed by the rotation of
`J_q(t)` by the unit tangent of the input end. -/
private theorem floerConformalJetCoeff_inputNeckPerturbation_comp_transferCoeff
    (ω : SymplecticForm V) (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : Periodic (H i) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H i))) (hH' : Periodic H' 1) (hH's : ContDiff ℝ 2 (uncurry H'))
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) (hJ : J (movingEndChart c a (some i) ζ) = fun _ ↦ Jq ζ.2)
    {f : ℝ × ℝ → V} (hf : DifferentiableAt ℝ f (movingEndChart c a (some i) ζ)) :
    (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        f (movingEndChart c a (some i) ζ)).comp
          ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff (movingEndsWeight c)
            (fun _ ↦ 1) ζ) =
      ((Jq ζ.2).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ continuationHomotopy (H i) H' (p.1 - 2 * R, p.2))
          (f ∘ movingEndChart c a (some i)) ζ) := by
  -- At `ψ_i(ζ)` the datum is that of the sphere whose input Hamiltonian at `i` is the continuation
  -- homotopy frozen at the height `ζ.1`.
  set Hf : ℝ → V → ℝ := fun t y ↦ continuationHomotopy (H i) H' (ζ.1 - 2 * R, t) y
  have hHf : Periodic Hf 1 := fun t ↦ funext fun y ↦
    congrFun (continuationHomotopy_add_one hH hH' (ζ.1 - 2 * R) t) y
  have hHfs : ContDiff ℝ 2 (uncurry Hf) :=
    (contDiff_uncurry_continuationHomotopy hHs hH's).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hσ : (zero.endCoord ((Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) - c i) /
      a i)).re = ζ.1 := by
    rw [← movingEndCoord_some, movingEndCoord_movingEndChart (fun j _ ↦ ha j)]
  have hdata (k : ℂ) : (fun y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
      (Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ)) y k) =
      fun y ↦ puncturedSpherePerturbation c a (update H i Hf) Hout
        (Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ)) y k := by
    funext y
    rw [inputNeckPerturbation, hσ]
  -- Through the input end `i`, that datum is `H_f(t) dt` beyond the height `2`.
  have hKH (w : ℂ) (y : V) (hw : 2 ≤ zero.endSign * (zero.endCoord w).re) :
      (puncturedSpherePerturbation c a (update H i Hf) Hout (c i + a i * w) y).comp
          (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        Hf (zero.endCoord w).im y • zero.endAngularForm w :=
    comp_mul_eq_smul_endAngularForm_of_cylindricalEndLift_zero (fun z y k hz ↦ by
      rw [puncturedSpherePerturbation_cylindricalEndLift hsep hout (by rwa [update_self])
        (ha i) hz y k, update_self]) two_pos le_rfl hw y
  -- No error term: `J_q` does not depend on the target point.
  have key := ω.norm_floerConformalJetCoeff_movingEndChart_some_comp_transferCoeff_sub_le ha i
    hKH hHf hHfs (Ji := fun t _ ↦ Jq t) hζ hJ (movingEndsWeight_pos c _) hf
  simp only [fderiv_const_apply, norm_zero, mul_zero, zero_mul] at key
  rw [ω.floerConformalJetCoeff_congr_data _ _
      (Ks' := fun z y ↦ puncturedSpherePerturbation c a (update H i Hf) Hout
        (Complex.equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ puncturedSpherePerturbation c a (update H i Hf) Hout
        (Complex.equivRealProdCLM.symm z) y Complex.I) rfl (hdata 1) (hdata Complex.I),
    sub_eq_zero.1 (norm_le_zero_iff.1 key)]
  exact congrArg _ (ω.floerJetCoeff_congr_data _ rfl rfl rfl)

/-- **Beyond the height `T₀` the glued operator is the translated continuation cylinder.** Read in
the chart of the input end `i` beyond `T₀ ≥ 2`, the coefficient field of the datum with a
continuation neck at `2R` along `w_R = preglueAffineEnd (c i) (a i) 0 x u v R`, for the weight of
the sphere with moving input ends, is the coefficient field of the continuation cylinder from `H i`
to `H'` along `v` at `(s - 2R, t)`, followed by the rotation of `J_q(t)` by the unit tangent of the
input end. No Floer equation is needed: `J_q` does not depend on the target point. -/
private theorem floerConformalJetCoeff_inputNeckPerturbation_preglueAffineEnd_comp_transferCoeff
    (ω : SymplecticForm V) (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : Periodic (H i) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H i))) (hH' : Periodic H' 1) (hH's : ContDiff ℝ 2 (uncurry H'))
    (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (movingEndChart c a (some i) ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1) :
    (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
          ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff (movingEndsWeight c)
            (fun _ ↦ 1) ζ) =
      ((Jq ζ.2).rotation (movingEndsInputUnitTangent (a i) (ζ.1 - 2 * R, ζ.2))).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (H i) H') v (ζ.1 - 2 * R, ζ.2)) := by
  have hmem := movingEndChart_mem_of_one_lt (e := some i) (fun j _ ↦ ha j) hsep hout
    (by linarith : 1 < ζ.1)
  have hxv : x = fun t ↦ v (0, t) := funext fun t ↦ (hvx (0, t) le_rfl).symm
  have hwd : DifferentiableAt ℝ (preglueAffineEnd (c i) (a i) zero x u v R)
      (movingEndChart c a (some i) ζ) :=
    ((contDiffOn_preglueAffineEnd (ha i) (hxv ▸ hv.comp (contDiff_prodMk_right 0)) (hxv ▸ hvp 0)
      hv hvp (by linarith) (isWeight_movingEndsWeight c).isOpen
      (fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) hu).contDiffAt
      ((isWeight_movingEndsWeight c).isOpen.mem_nhds hmem)).differentiableAt one_ne_zero
  rw [floerConformalJetCoeff_inputNeckPerturbation_comp_transferCoeff ω ha hsep hout hH hHs hH'
      hH's (by linarith) (hJeq ζ hζ.le) hwd,
    movingEndsInputUnitTangent_eq_of_snd_eq (a i) (show (ζ.1 - 2 * R, ζ.2).2 = ζ.2 from rfl)]
  congr 1
  -- Beyond `T₀` the map `w_R ∘ ψ_i` is the translate `v(s - 2R, t)`.
  have hev : preglueAffineEnd (c i) (a i) zero x u v R ∘ movingEndChart c a (some i) =ᶠ[𝓝 ζ]
      fun ζ' ↦ v (ζ' - (2 * R, 0)) :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt hζ).mono fun ζ' hζ' ↦
      (preglueAffineEnd_movingEndChart_of_le ha hvp (by linarith) hux hvx hR hζ'.le).trans
        (congrArg v (Prod.ext rfl (sub_zero _).symm))
  rw [ω.floerJetCoeff_congr_of_eventuallyEq _ _ _ hev]
  exact ω.floerJetCoeff_translate_comp_sub (fun t _ ↦ (Jq t).toLinearMap.toContinuousLinearMap)
    (continuationHomotopy (H i) H') v (2 * R) ζ

omit [DecidableEq ι] in
/-- **On the neck the operator of `u` is the translated continuation cylinder.** Read in the chart
of the input end `i` at heights between `T₀` and `2R`, the coefficient field of the datum of `H`
along `u`, for the weight of the sphere with moving input ends, is the rotated coefficient field of
the continuation cylinder along `v` at `(s - 2R, t)`: there `u` and `v` are both the loop `x`. -/
private theorem floerConformalJetCoeff_puncturedSpherePerturbation_comp_transferCoeff_eq
    (ω : SymplecticForm V) (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : Periodic (H i) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H i))) (hH' : Periodic H' 1) (hH's : ContDiff ℝ 2 (uncurry H'))
    (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (movingEndChart c a (some i) ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ < ζ.1)
    (hζR : ζ.1 < 2 * R) :
    (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
          Complex.I) u (movingEndChart c a (some i) ζ)).comp
          ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff (movingEndsWeight c)
            (fun _ ↦ 1) ζ) =
      ((Jq ζ.2).rotation (movingEndsInputUnitTangent (a i) (ζ.1 - 2 * R, ζ.2))).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (H i) H') v (ζ.1 - 2 * R, ζ.2)) := by
  classical
  -- Below the neck the datum with a continuation neck is that of `H`, and the pre-glued map is `u`
  -- near `ψ_i(ζ)`, so this is the field of the datum with a continuation neck along it.
  have hζσ := movingEndCoord_movingEndChart (c := c) (a := a) (e := some i) (fun j _ ↦ ha j) ζ
  have hev := preglueAffineEnd_eventuallyEq_of_lt_of_lt ha hvp (by linarith) hux hvx hR
    (movingEndChart_mem_of_one_lt (e := some i) (fun j _ ↦ ha j) hsep hout (by linarith) i)
    (by rwa [hζσ]) (by rwa [hζσ])
  have hσ : (zero.endCoord ((Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) - c i) /
      a i)).re ≤ 2 * R := by
    rw [← movingEndCoord_some, hζσ]
    exact hζR.le
  rw [← ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _ hev,
    ω.floerConformalJetCoeff_congr_data (Ks' := fun z y ↦ inputNeckPerturbation c a H i H' Hout
        (2 * R) (Complex.equivRealProdCLM.symm z) y 1)
      (Kt' := fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) _ _ rfl
      (funext fun y ↦ by rw [inputNeckPerturbation_of_le hσ])
      (funext fun y ↦ by rw [inputNeckPerturbation_of_le hσ])]
  exact floerConformalJetCoeff_inputNeckPerturbation_preglueAffineEnd_comp_transferCoeff ω ha hsep
    hout hH hHs hH' hH's hT₀ hJeq hu hux hv hvp hvx hR hζ

omit [DecidableEq ι] in
/-- **The ends of the two pieces match.** Let `N` be the coefficient field of the continuation
cylinder from `H i` to `H'` along `v`, followed by the rotation of `J_q(t)` by the unit tangent of
the input end `i`. Then `N` is essentially bounded, and the coefficient field of the datum of `H`
along `u`, read in the chart of the input end `i` as `s → ∞`, and `N` as `s → -∞` both converge
uniformly to the field `N(-T₀ - 2, ·)`. -/
private theorem memLp_and_tendstoUniformlyOn_inputNeck
    (ω : SymplecticForm V) (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : Periodic (H i) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H i))) (hH' : Periodic H' 1) (hH's : ContDiff ℝ 2 (uncurry H'))
    (hJq : ContDiff ℝ 1 fun t ↦ (Jq t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (movingEndChart c a (some i) ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (H i) H') v ζ‖ ≤ Bv) :
    MemLp (fun ζ ↦ ((Jq ζ.2).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
          (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (continuationHomotopy (H i) H') v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
          Complex.I) u (movingEndChart c a (some i) (s, t))).comp
          ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff (movingEndsWeight c)
            (fun _ ↦ 1) (s, t)))
      (fun t ↦ ((Jq t).rotation (movingEndsInputUnitTangent (a i) (-T₀ - 2, t))).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (H i) H') v (-T₀ - 2, t))) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        ((Jq ζ.2).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
          (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (continuationHomotopy (H i) H') v ζ))
      (fun t ↦ ((Jq t).rotation (movingEndsInputUnitTangent (a i) (-T₀ - 2, t))).comp
        (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (continuationHomotopy (H i) H') v (-T₀ - 2, t))) atBot (Icc 0 1) := by
  have hRF := ω.memLp_rotation_and_floerJetCoeff
    (Hv := continuationHomotopy (H i) H') (contDiff_uncurry_continuationHomotopy hHs hH's)
    (Jq := fun t _ ↦ Jq t) (hJq.comp contDiff_fst) hv (continuous_movingEndsInputUnitTangent (a i))
    (fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)) hvB
  -- Between `T₀` and `2R` the field of `u` read in the chart is `N` translated by `2R`.
  exact ⟨hRF.1.clm_comp ∞ hRF.2.2, tendstoUniformlyOn_of_eq_translate (by linarith)
    (M := fun ζ ↦ (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
          Complex.I) u (movingEndChart c a (some i) ζ)).comp
          ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff (movingEndsWeight c)
            (fun _ ↦ 1) ζ))
    (N := fun ζ ↦ ((Jq ζ.2).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
          (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (continuationHomotopy (H i) H') v ζ))
    fun R hR ζ hζ hζR ↦ floerConformalJetCoeff_puncturedSpherePerturbation_comp_transferCoeff_eq ω
      ha hsep hout hH hHs hH' hH's hT₀ hJeq hu hux hv hvp hvx hR hζ hζR⟩

/-- **The linearized operator along the sphere with moving input ends pre-glued at its input end
`i` with a continuation neck is glued.** With `N` as in `memLp_and_tendstoUniformlyOn_inputNeck`,
there is a bound `B` such that for every `δ > 0` and every large `R` the coefficient field of the
datum with a continuation neck at `2R` along `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` is
essentially bounded by `B`, within `δ` of that of the datum of `H` along `u` below the height `R`
of the input end `i`, and, read in the chart, within `δ` of `N(s - 2R, t)` beyond it. -/
private theorem exists_floerConformalJetCoeff_inputNeckPerturbation_preglueAffineEnd_glued
    (ω : SymplecticForm V) (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : ∀ j, Periodic (H j) 1)
    (hHs : ∀ j, ContDiff ℝ 2 (uncurry (H j))) (hH' : Periodic H' 1)
    (hH's : ContDiff ℝ 2 (uncurry H')) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout))
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (movingEndChart c a (some i) ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (H i) H') v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
        Complex.I) u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})) :
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R)) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) ∧
      (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
        ‖ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
        movingEndCoord c a (some i) z < R →
        ‖ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (c i) (a i) zero x u v R) z -
          ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
              Complex.I) u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff (movingEndsWeight c)
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (c i) (a i) zero x u v R) (movingEndChart c a (some i) ζ)).comp
              ((movingEndBandChart c a (some i) fun j _ ↦ ha j).transferCoeff
                (movingEndsWeight c) (fun _ ↦ 1) ζ) -
          (fun ζ ↦ ((Jq ζ.2).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
          (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (continuationHomotopy (H i) H') v ζ)) (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) := by
  obtain ⟨BM, hMae⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j},
      ‖ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y
          Complex.I) u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  refine ⟨max (BM + 1) (2 * ((1 + Bv) * Bv + 1)), fun δ hδ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop (T₀ + 2)] with R hR
  have hxv : x = fun t ↦ v (0, t) := funext fun t ↦ (hvx (0, t) le_rfl).symm
  -- Below the height `R` the two data agree, and in the chart beyond `R - 1` both fields are
  -- exactly the translated field of the continuation cylinder.
  refine memLp_and_ae_floerConformalJetCoeff_preglueAffineEnd_of_movingEndChart ω ha i hJ
    (fun z hz y ↦ contDiffAt_uncurry_inputNeckPerturbation hH hHs hH' hH's hHout hHouts ha _ hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_inputNeckPerturbation hH hHs hH' hH's hHout hHouts ha _ hz y
      Complex.I) (by linarith)
    (fun z hzR ↦ ⟨funext fun y ↦ by
        rw [inputNeckPerturbation_of_le (by rw [← movingEndCoord_some]; linarith)],
      funext fun y ↦ by
        rw [inputNeckPerturbation_of_le (by rw [← movingEndCoord_some]; linarith)]⟩)
    (contDiffOn_preglueAffineEnd (ha i) (hxv ▸ hv.comp (contDiff_prodMk_right 0)) (hxv ▸ hvp 0)
      hv hvp (by linarith) (isWeight_movingEndsWeight c).isOpen
      (fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) hu)
    (N := (fun ζ ↦ ((Jq ζ.2).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
          (ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (continuationHomotopy (H i) H') v ζ)))
    (fun ζ ↦ ω.norm_rotation_comp_floerJetCoeff_le (Jq := fun t _ ↦ Jq t) (hτ ζ) (hvB ζ)) hMae hδ
    fun ζ hζ _ ↦ ⟨fun hζR ↦ ?_, fun hζR ↦ ?_⟩
  · rw [floerConformalJetCoeff_inputNeckPerturbation_preglueAffineEnd_comp_transferCoeff ω ha hsep
      hout (hH i) (hHs i) hH' hH's hT₀ hJeq hu hux hv hvp hvx (by linarith) (by linarith),
      floerConformalJetCoeff_puncturedSpherePerturbation_comp_transferCoeff_eq ω (R := R) ha hsep
      hout (hH i) (hHs i) hH' hH's hT₀ hJeq hu hux hv hvp hvx (by linarith) (by linarith)
      (by linarith), sub_self, norm_zero]
    positivity
  · rw [floerConformalJetCoeff_inputNeckPerturbation_preglueAffineEnd_comp_transferCoeff ω ha hsep
      hout (hH i) (hHs i) hH' hH's hT₀ hJeq hu hux hv hvp hvx (by linarith) (by linarith),
      movingEndsInputUnitTangent_eq_of_snd_eq (a i) (show (ζ.1 - 2 * R, ζ.2).2 = ζ.2 from rfl),
      sub_self, norm_zero]
    positivity

/-- **Index additivity for a continuation cylinder glued into an input end of a sphere with moving
input ends.** Under the hypotheses of
`exists_floerConformalJetCoeff_inputNeckPerturbation_preglueAffineEnd_glued`, if the operator
`D_u` of the datum of `H` along `u` and the operator `D_v` of the continuation cylinder along `v`
are Fredholm, then for every large `R` the operator of the datum with a continuation neck at `2R`
on the input end `i` along `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` has an essentially
bounded coefficient field, is Fredholm, and has index `ind D_u + ind D_v`. -/
private theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_inputNeck
    (ω : SymplecticForm V) (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : ∀ j, Periodic (H j) 1)
    (hHs : ∀ j, ContDiff ℝ 2 (uncurry (H j))) (hH' : Periodic H' 1)
    (hH's : ContDiff ℝ 2 (uncurry H')) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout))
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJq : ContDiff ℝ 1 fun t ↦ (Jq t).toLinearMap.toContinuousLinearMap) (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = fun _ ↦ Jq ζ.2)
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (movingEndChart c a (some i) ζ) = x ζ.2)
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (continuationHomotopy (H i) H') v ζ‖ ≤ Bv)
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}))
    (hDu : (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (continuationHomotopy (H i) H') v).IsFredholm) :
    ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R)) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) ∧
      (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R)).IsFredholm ∧
      (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R)).index =
        (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          u).index +
        (ω.floerSobolevOperator 2 (fun p _ ↦ (Jq p.2).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (continuationHomotopy (H i) H') v).index := by
  obtain ⟨hN, hMG, hNG⟩ := memLp_and_tendstoUniformlyOn_inputNeck ω ha hsep hout (hH i) (hHs i) hH'
    hH's hJq hT₀ hJeq hu hux hv hvp hvx hvB
  obtain ⟨B, hglued⟩ := exists_floerConformalJetCoeff_inputNeckPerturbation_preglueAffineEnd_glued
    ω ha hsep hout hH hHs hH' hH's hHout hHouts hJ hT₀ hJeq hu hux hv hvp hvx hvB hM
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  have hRF := ω.memLp_rotation_and_floerJetCoeff
    (Hv := continuationHomotopy (H i) H') (contDiff_uncurry_continuationHomotopy (hHs i) hH's)
    (Jq := fun t _ ↦ Jq t) (hJq.comp contDiff_fst) hv (continuous_movingEndsInputUnitTangent (a i))
    hτ hvB
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation of the chart is invertible, so the rotated `D_v` is Fredholm of the same index.
  have hrr := Filter.Eventually.of_forall (f := ae StripSobolev.stripMeasure)
    fun ζ ↦ (Jq ζ.2).rotation_comp_rotation_neg (hτ ζ)
  have hrr' := Filter.Eventually.of_forall (f := ae StripSobolev.stripMeasure)
    fun ζ ↦ (Jq ζ.2).rotation_neg_comp_rotation (hτ ζ)
  have hDv' := isFredholm_jetOperator_comp_comp hRF.1 hRF.2.1 hRF.2.2 hrr hrr' hDv
  have hindv := index_jetOperator_comp_comp hRF.1 hRF.2.1 hRF.2.2 hrr hrr'
    (CylinderSobolev.H1 V).subtypeL
  -- The index additivity of the linear gluing at the input end `i`.
  obtain ⟨δ, hδ, R₀, hglue⟩ := exists_forall_ge_isFredholm_and_index_jetOperator_movingEndGluing_eq
    ha hsep hout (some i) hM hN hMG hNG hDu hDv' B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hM'B hcore hend
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hM', hF, hind⟩

end Gluing

/-! ### Changing an input Hamiltonian -/

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {H : ι → ℝ → F → ℝ} {H' Hout : ℝ → F → ℝ}

attribute [local instance] InnerProductSpace.complexToReal

omit [Fintype ι] [FiniteDimensional ℂ F] in
/-- Replacing the Hamiltonian of one input end by a period-one `Cⁿ` Hamiltonian keeps every input
Hamiltonian of period one and of class `Cⁿ`. -/
private theorem periodic_and_contDiff_update {n : ℕ∞}
    (hH : ∀ j, Periodic (H j) 1) (hHs : ∀ j, ContDiff ℝ n (uncurry (H j))) (hH' : Periodic H' 1)
    (hH's : ContDiff ℝ n (uncurry H')) (j : ι) :
    Periodic (update H i H' j) 1 ∧ ContDiff ℝ n (uncurry (update H i H' j)) := by
  rcases eq_or_ne j i with rfl | hj
  · rw [update_self]
    exact ⟨hH', hH's⟩
  · rw [update_of_ne hj]
    exact ⟨hH j, hHs j⟩

/-- **From the datum with a continuation neck to the datum of `H'`.** Let `w` be `C¹` on the sphere
minus the centers. If the operator of the datum with a continuation neck at `2R` on the input end
`i` along `w` has an essentially bounded coefficient field and is Fredholm, then so is the operator
of the datum whose input Hamiltonian at `i` is `H'` along `w`, and the two have the same index:
the two data agree off a compact subset of the sphere minus the centers. -/
private theorem memLp_and_isFredholm_and_index_eq_of_inputNeck (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (hH : ∀ j, Periodic (H j) 1)
    (hHs : ∀ j, ContDiff ℝ 2 (uncurry (H j))) (hH' : Periodic H' 1)
    (hH's : ContDiff ℝ 2 (uncurry H')) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) {R : ℝ} {w : ℝ × ℝ → F}
    (hw : ContDiffOn ℝ 1 w {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    (hM : MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) w) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}))
    (hF : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) w).IsFredholm) :
    MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
        (Complex.equivRealProdCLM.symm z) y Complex.I) w) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
        (Complex.equivRealProdCLM.symm z) y Complex.I) w).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
        (Complex.equivRealProdCLM.symm z) y Complex.I) w).index =
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ inputNeckPerturbation c a H i H' Hout (2 * R)
        (Complex.equivRealProdCLM.symm z) y Complex.I) w).index := by
  have hΩ := isWeight_movingEndsWeight c
  obtain ⟨K, hK, hKU, hEq⟩ := exists_isCompact_forall_inputNeckPerturbation_eq (H := H) (H' := H')
    (Hout := Hout) (i := i) ha hsep R
  have hU := periodic_and_contDiff_update (i := i) hH hHs hH' hH's
  have hMH := (imInnerSymplecticForm F).memLp_floerConformalJetCoeff_of_eqOn
    hΩ.isOpen.measurableSet hM
    ((imInnerSymplecticForm F).continuousOn_floerConformalJetCoeff hΩ (fun _ _ ↦ contDiffAt_const)
      (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation (fun j ↦ (hU j).1)
        (fun j ↦ (hU j).2) hHout hHouts ha hz _ 1)
      (fun z hz ↦ contDiffAt_uncurry_puncturedSpherePerturbation (fun j ↦ (hU j).1)
        (fun j ↦ (hU j).2) hHout hHouts ha hz _ Complex.I)
      hw) hK hKU (fun z hz ↦ hEq z hz 1) (fun z hz ↦ hEq z hz Complex.I)
  exact ⟨hMH, ((imInnerSymplecticForm F).isFredholm_floerConformalSobolevOperator_iff_of_eqOn hΩ hM
    hMH hK hKU (fun z hz ↦ hEq z hz 1) (fun z hz ↦ hEq z hz Complex.I)).2 hF,
    (imInnerSymplecticForm F).index_floerConformalSobolevOperator_eq_of_eqOn hΩ hM hMH hK hKU
      (fun z hz ↦ hEq z hz 1) (fun z hz ↦ hEq z hz Complex.I) hF⟩

/-- **Changing an input Hamiltonian of a sphere with moving input ends.** Let `F` be a
finite-dimensional complex inner product space with `ω = Im ⟪·, ·⟫`, and let a sphere with moving
input ends have centers `c j` and nonzero scales `a j` whose discs `‖w - c j‖ < ‖a j‖ / 2` are
pairwise disjoint and lie in the disc `‖w‖ ≤ 2 exp (2π)`, period-one `C²` Hamiltonians `H j` and
`Hout` on its input and output ends, and let `H'` be a period-one `C³` Hamiltonian. Let the input
Hamiltonian `H i` be `C³`, let `H i` and `H'` have globally Lipschitz vector fields, and let `x` and
`y` be nondegenerate one-periodic orbits of `H i` and of `H'`. Let `u` be `C³` on the sphere minus
the centers, with `u ∘ ψ_i = x` beyond a height `T ≥ 2` of the input end `i`, read in its chart
`ψ_i = TauCeti.Floer.movingEndChart c a (some i)`, along which the realization
`D_u : W^{1,2}_0 → L²` of the linearized Floer operator of the datum of `H` and the structure `i`,
for the weight `TauCeti.Floer.movingEndsWeight c`, is Fredholm with an essentially bounded
coefficient field.

Then there is a map `w`, `C³` on the sphere minus the centers, equal to `u` wherever the height on
the input end `i` is at most `T`, in particular on all the other ends, and with `w ∘ ψ_i = y`
beyond some height of the input end `i`, along which the realization of the linearized Floer
operator of the datum whose input Hamiltonian at `i` is `H'`, with the structure `i`, has an
essentially bounded coefficient field and is Fredholm, of index

`ind D_w(H') = ind D_u(H) + CZ(H', y) - CZ(H i, x)`.

The map `w` glues the interpolating cylinder from `x` to `y` into the input end `i` of `u`, along a
long neck. This is the step at an input end that, with
`exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_inf_eq` at the output
end, changes the end Hamiltonians of a sphere with moving input ends one end at a time. -/
theorem exists_isFredholm_and_index_floerConformalSobolevOperator_movingEnds_update_some_eq
    (ha : ∀ j, a j ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (hH : ∀ j, Periodic (H j) 1)
    (hHs : ∀ j, ContDiff ℝ 2 (uncurry (H j))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (i : ι) (hHi : ContDiff ℝ 3 (uncurry (H i)))
    (hH' : Periodic H' 1) (hH's : ContDiff ℝ 3 (uncurry H')) {ΛG ΛH : ℝ≥0}
    (hXG : LipschitzWith ΛG ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension (H i)))
    (hXH : LipschitzWith ΛH ((imInnerSymplecticForm F).timeDependentHamiltonianSuspension H'))
    {x : ℝ → F}
    (hx : ∀ t, HasDerivAt x ((imInnerSymplecticForm F).hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1)
    (hndx : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow (H i) hXG 0 1) (x 0))
    {y : ℝ → F}
    (hy : ∀ t, HasDerivAt y ((imInnerSymplecticForm F).hamiltonianVectorField (H' t) (y t)) t)
    (hyp : Periodic y 1)
    (hndy : IsNondegenerateFixedPt 𝓘(ℝ, F)
      ((imInnerSymplecticForm F).timeDependentHamiltonianFlow H' hXH 0 1) (y 0))
    {u : ℝ × ℝ → F} (hu : ContDiffOn ℝ 3 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
    {T : ℝ} (hT : 2 ≤ T) (hux : ∀ ζ : ℝ × ℝ, T ≤ ζ.1 → u (movingEndChart c a (some i) ζ) = x ζ.2)
    (hM : MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H Hout
        (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}))
    (hDu : ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ puncturedSpherePerturbation c a H Hout
        (Complex.equivRealProdCLM.symm z) y Complex.I) u).IsFredholm) :
    ∃ w : ℝ × ℝ → F, ContDiffOn ℝ 3 w {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} ∧
      (∀ z : ℝ × ℝ, movingEndCoord c a (some i) z ≤ T → w z = u z) ∧ ∃ T' ≥ T,
      (∀ ζ : ℝ × ℝ, T' ≤ ζ.1 → w (movingEndChart c a (some i) ζ) = y ζ.2) ∧
      MemLp ((imInnerSymplecticForm F).floerConformalJetCoeff (movingEndsWeight c)
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
          (Complex.equivRealProdCLM.symm z) y Complex.I) w) ∞
          (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) ∧
      ((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
          (Complex.equivRealProdCLM.symm z) y Complex.I) w).IsFredholm ∧
      (((imInnerSymplecticForm F).floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ puncturedSpherePerturbation c a (update H i H') Hout
          (Complex.equivRealProdCLM.symm z) y Complex.I) w).index : ℝ) =
        ((imInnerSymplecticForm F).floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
          (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ puncturedSpherePerturbation c a H Hout
            (Complex.equivRealProdCLM.symm z) y Complex.I) u).index +
        ((imInnerSymplecticForm F).orbitConleyZehnderIndex (H := H')
            (hH's.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) -
          (imInnerSymplecticForm F).orbitConleyZehnderIndex (H := H i)
            (hHi.of_le (by norm_num))
            (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt)) := by
  -- Along the interpolating cylinder `v` from `x` to `y`, `D_v` is Fredholm of index
  -- `CZ(y) - CZ(x)`.
  have hxc : ContDiff ℝ 3 x :=
    (imInnerSymplecticForm F).contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2) hHi hx
  have hyc : ContDiff ℝ 3 y :=
    (imInnerSymplecticForm F).contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2) hH's hy
  have hv : ContDiff ℝ 3 (loopInterpolation x y) := contDiff_loopInterpolation hxc hyc
  have hvp := periodic_loopInterpolation hxp hyp
  have hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → loopInterpolation x y ζ = x ζ.2 :=
    fun ⟨_, t⟩ hs ↦ loopInterpolation_of_nonpos _ _ hs t
  obtain ⟨⟨Bv, hvB⟩, hDv, hindv⟩ :=
    exists_bound_and_isFredholm_and_index_floerSobolevOperator_loopInterpolation _
      imInnerSymplecticForm_apply hXG hHi (hH i) hXH hH's hH' hx hxp hndx hy hyp hndy
  -- Glue `v` into the input end `i` of `u` along a long neck, which adds the indices; far out the
  -- glued map is `y`, and the datum with the neck has the index of the datum of `H'`.
  obtain ⟨R, ⟨hM', hF', hind'⟩, hR⟩ :=
    ((eventually_isFredholm_and_index_floerConformalSobolevOperator_inputNeck
      (imInnerSymplecticForm F) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (Jq := fun _ ↦ AlmostComplexStructure.ofComplexModule F) ha hsep hout hH hHs
      hH' (hH's.of_le (by norm_num)) hHout hHouts (fun _ _ _ ↦ contDiffAt_const)
      contDiff_const hT (fun _ _ ↦ rfl) (hu.of_le (by norm_num)) hux (hv.of_le (by norm_num)) hvp
      hvx hvB hM hDu hDv).and (eventually_ge_atTop (T + 1))).exists
  have hwc : ContDiffOn ℝ 3 (preglueAffineEnd (c i) (a i) zero x u (loopInterpolation x y) R)
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} :=
    contDiffOn_preglueAffineEnd (ha i) hxc hxp hv hvp (by linarith)
      (isWeight_movingEndsWeight c).isOpen
      (fun z hz ↦ by rw [endCenter_zero, mul_zero, add_zero]; exact hz i) hu
  obtain ⟨hMH, hFH, hindH⟩ := memLp_and_isFredholm_and_index_eq_of_inputNeck ha hsep hH hHs hH'
    (hH's.of_le (by norm_num)) hHout hHouts (hwc.of_le (by norm_num)) hM' hF'
  refine ⟨_, hwc, fun z hz ↦ preglueAffineEnd_of_le (ha i) (by
      rw [← movingEndCoord_some_eq_fst_positiveEndCoord]; linarith), 2 * R + 1, by linarith,
    fun ζ hζ ↦ ?_, hMH, hFH, ?_⟩
  · rw [preglueAffineEnd_movingEndChart_of_le ha hvp (by linarith) hux hvx hR (by linarith),
      loopInterpolation_of_one_le _ _ (by linarith)]
  · rw [hindH, hind', Int.cast_add, hindv]

end Index

end TauCeti.SymplecticForm
