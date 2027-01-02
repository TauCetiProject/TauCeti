/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Topology.Constructions.SumProd

/-!
# The data on the end of a PSS plane

Let `K` be a perturbation and `J` almost complex structures on the plane which, beyond a height `T₀`
of the end lift `φ(s, t) = exp (2π (s + i t))` of the positive PSS plane, are `H(t) dt` and `J_e(t)`
for a period-one Hamiltonian `H`. This file derives the properties of the end data `(H, J_e)` from
those of `K` and `J`: they are as smooth, `J_e` has period one in `t`, and `J_e` is compatible with
a symplectic form, or tamed by it, where `J` is. Since `J_e` is periodic, `J` is also bounded along
a map of the plane which stays in a compact set on the end.

## Main results

* `TauCeti.Floer.PSSPlane.periodic_endStructure_of_eq`: the end structures have period one.
* `TauCeti.SymplecticForm.compatible_endStructure_of_eq` and
  `TauCeti.SymplecticForm.tames_endStructure_of_eq`: the end structures are compatible with a
  symplectic form, or tamed by it, at the points where the structures on the plane are.
* `TauCeti.Floer.PSSPlane.contDiff_and_periodic_endData`: the regularity and the periodicity of the
  end data.
* `TauCeti.Floer.PSSPlane.apply_realChart_positive_cylindricalEndLift_eq`: a function which is
  `g(t)` on the end of a plane with end sign `ε` is `g(ε t)` on the end of the positive plane.
* `TauCeti.Floer.PSSPlane.apply_realChart_positive_cylindricalEndLift_eq_of_negative`: a function
  which is `g(t)` on the end of the negative plane is `g(-t)` on the end of the positive plane.
* `TauCeti.SymplecticForm.contDiff_and_periodic_and_compatible_endData_negative`: the regularity,
  the periodicity and the compatibility of the data on the end of the negative plane.
* `TauCeti.Floer.PSSPlane.exists_forall_norm_almostComplexStructure_le_of_periodic_end`: structures
  `J(z, x)` which are periodic on the end are bounded along a map with values in a compact set
  there.
* `TauCeti.Floer.PSSPlane.planeFamily_eq_of_exp_lt_norm`: far out on the end, the data of a family
  whose data on the end do not depend on the parameter agree at any two parameters.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  ends of the PSS planes.
-/

public section

open Set Function
open TauCeti.Complex (realChart realChart_mk)

namespace TauCeti

namespace Floer.PSSPlane

/-- **End structures have period one.** If a map `J` of the plane, read in the end lift, is beyond
the height `T₀` a function `J_e(t)` of the end coordinate `t`, then `J_e` has period one. -/
theorem periodic_endStructure_of_eq {X : Type*} {J : ℝ × ℝ → X} {Je : ℝ → X} {T₀ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2) :
    Periodic Je 1 :=
  periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive T₀)
    fun t ↦ hJeq (T₀, t) le_rfl

/-- **The end data are as regular as the data of the plane.** Beyond the height `T₀` of the end of
the positive plane, let the perturbation `K` be `H(t) dt`, for a `1`-periodic `H`, and let the
structures `J` read in the end lift be `J_e(t)`. If `K` is `Cⁿ` and `J` is `Cᵐ`, then `H` is `Cⁿ`
and `J_e` is `Cᵐ`, and `J_e` has period one. -/
theorem contDiff_and_periodic_endData {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K : ℂ → X → ℂ →L[ℝ] ℝ} {H : ℝ → X → ℝ} {T₀ : ℝ}
    {J : ℝ × ℝ → X → AlmostComplexStructure X} {Je : ℝ → X → AlmostComplexStructure X}
    {m n : WithTop ℕ∞}
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ m
      (fun p : (ℝ × ℝ) × X ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)) :
    ContDiff ℝ n (uncurry H) ∧
      ContDiff ℝ m (fun p : ℝ × X ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic Je 1 :=
  ⟨contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
      (by simpa using hKH) hH hKs hKt,
    contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) hJ,
    periodic_endStructure_of_eq hJeq⟩

/-- A function on the plane which is `g(t)` at the image of `(s, t)` under the end lift of the PSS
plane `p` with end sign `ε`, for `ε s ≥ T₀`, is `g(ε t)` at the image of `(s, t)` under that of the
positive plane for `s ≥ T₀`. -/
theorem apply_realChart_positive_cylindricalEndLift_eq (p : PSSPlane) {X : Type*} {f : ℝ × ℝ → X}
    {g : ℝ → X} {T₀ : ℝ}
    (hfg : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → f (realChart p.cylindricalEndLift ζ) = g ζ.2)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    f (realChart positive.cylindricalEndLift ζ) = g (p.endSign * ζ.2) := by
  rw [← hfg (p.endSign * ζ.1, p.endSign * ζ.2) (by rwa [← mul_assoc, endSign_mul_endSign, one_mul])]
  exact congrArg f <|
    (p.realChart_positive_cylindricalEndLift_eq ζ.1 ζ.2).trans (realChart_mk _ _ _).symm

/-- A function on the plane which is `g(t)` at the image of `(s, t)` under the end lift of the
negative plane for `s ≤ -T₀` is `g(-t)` at the image of `(s, t)` under that of the positive plane
for `s ≥ T₀`. -/
theorem apply_realChart_positive_cylindricalEndLift_eq_of_negative {X : Type*} {f : ℝ × ℝ → X}
    {g : ℝ → X} {T₀ : ℝ}
    (hfg : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → f (realChart negative.cylindricalEndLift ζ) = g ζ.2)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) : f (realChart positive.cylindricalEndLift ζ) = g (-ζ.2) := by
  simpa using negative.apply_realChart_positive_cylindricalEndLift_eq
    (fun ζ hζ ↦ hfg ζ (by rw [endSign_negative] at hζ; linarith)) hζ

/-- **`J` is bounded along `u`** when it is continuous along a continuous `u`, and equal on the end
`‖w‖ > r` to a continuous family `J_q(t)` of period one while `u` takes values in a compact set. -/
theorem exists_forall_norm_almostComplexStructure_le_of_periodic_end {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {K : Set V} (hK : IsCompact K)
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : Continuous fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJqper : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V} {r : ℝ}
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContinuousAt
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : Continuous u)
    (hJr : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      J z = Jq (positive.endCoord (Complex.equivRealProdCLM.symm z)).im)
    (huK : ∀ z, r < ‖Complex.equivRealProdCLM.symm z‖ → u z ∈ K) :
    ∃ B, ∀ z, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B := by
  obtain ⟨BK, hBK⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hJq.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ K))
  obtain ⟨B₀, hB₀⟩ := (isCompact_setOf_norm_equivRealProdCLM_symm_le r).exists_bound_of_continuousOn
    (continuous_comp_prodMk_of_continuousAt hJ hu).continuousOn
  refine ⟨max B₀ BK, fun z ↦ ?_⟩
  rcases le_or_gt ‖Complex.equivRealProdCLM.symm z‖ r with hz | hz
  · exact (hB₀ z hz).trans (le_max_left _ _)
  · -- On the end, `J_q(t) = J_q(t - ⌊t⌋)` with `t - ⌊t⌋ ∈ [0, 1]`.
    set t := (positive.endCoord (Complex.equivRealProdCLM.symm z)).im
    rw [hJr z hz, ← hJqper.apply_fract t]
    exact (hBK (Int.fract t, u z) ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      huK z hz⟩).trans (le_max_right _ _)

/-- **Off a disc the data of a family with a fixed end do not depend on the parameter.** For `p ∈ O`
let `K_p` be `H(t) dt` beyond the height `T₀` of the end, and let `J_p`, read in the end lift, be
`J_e(t, x)` there, for the same `H` and `J_e`. At the points of height above `max T₀ 2` the data at
any two parameters in `O` are equal. -/
theorem planeFamily_eq_of_exp_lt_norm {P V X : Type*} {K : P → ℂ → V → ℂ →L[ℝ] ℝ}
    {H : ℝ → V → ℝ} {T₀ : ℝ} {J : P → ℝ × ℝ → X} {Je : ℝ → X} {O : Set P}
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {p p' : P} (hp : p ∈ O) (hp' : p' ∈ O) {z : ℝ × ℝ}
    (hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) :
    J p z = J p' z ∧
      K p (Complex.equivRealProdCLM.symm z) = K p' (Complex.equivRealProdCLM.symm z) := by
  have hz₀ : Complex.equivRealProdCLM.symm z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz)
  obtain ⟨ζ, hζ, -, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
  rw [endSign_positive, one_mul] at hζ
  have hT : T₀ ≤ ζ.1 := (le_max_left _ _).trans hζ.le
  refine ⟨by rw [hJeq p hp ζ hT, hJeq p' hp' ζ hT], funext fun x ↦ ?_⟩
  have hT' := hT.trans_eq (re_endCoord_realChart_cylindricalEndLift positive ζ).symm
  rw [hKH p hp _ x hz₀ hT', hKH p' hp' _ x hz₀ hT']

end Floer.PSSPlane

namespace SymplecticForm

open Floer.PSSPlane

/-- Let `J` be almost complex structures which beyond the height `T₀` of the end lift are a family
`J_e(t)` of the end coordinate. If at the target point `x` they are compatible with `ω`, then so are
the end structures `J_e(t)` at `x`. -/
theorem compatible_endStructure_of_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ω : SymplecticForm W} {J : ℝ × ℝ → W → AlmostComplexStructure W}
    {Je : ℝ → W → AlmostComplexStructure W} {T₀ : ℝ} {x : W}
    (hJc : ∀ z, ω.Compatible (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (t : ℝ) : ω.Compatible (Je t x) := by
  rw [← hJeq (T₀, t) le_rfl]
  exact hJc _

/-- Let `J` be almost complex structures which beyond the height `T₀` of the end lift are a family
`J_e(t)` of the end coordinate. If at the target point `x` they are tamed by `ω`, then so are the
end structures `J_e(t)` at `x`. -/
theorem tames_endStructure_of_eq {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ω : SymplecticForm W} {J : ℝ × ℝ → W → AlmostComplexStructure W}
    {Je : ℝ → W → AlmostComplexStructure W} {T₀ : ℝ} {x : W} (hJt : ∀ z, ω.Tames (J z x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (t : ℝ) : ω.Tames (Je t x) := by
  rw [← hJeq (T₀, t) le_rfl]
  exact hJt _

/-- **The end data of a plane with an output end.** Let the perturbation `K` be `H(t) dt` and the
structures `J` be `J_e(t)` on the end of the negative plane, for a `1`-periodic `H`, and let `J` be
compatible with `ω`. If `K` is `Cⁿ` and `J` is `Cᵐ`, then `H` is `Cⁿ` and `J_e` is `Cᵐ`, and `J_e`
has period one and is compatible with `ω`. -/
theorem contDiff_and_periodic_and_compatible_endData_negative {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V}
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {m n : WithTop ℕ∞}
    (hKH : ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hH : Periodic H 1)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiff ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ n (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ m
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z x, ω.Compatible (J z x)) :
    ContDiff ℝ n (uncurry H) ∧
      ContDiff ℝ m (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      Periodic Je 1 ∧ ∀ t x, ω.Compatible (Je t x) := by
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hJeq' (ζ : ℝ × ℝ) (hζ : T₀ ≤ ζ.1) :
      J (realChart positive.cylindricalEndLift ζ) = Je (-ζ.2) :=
    apply_realChart_positive_cylindricalEndLift_eq_of_negative hJeq hζ
  obtain ⟨hHs, hJe, hJp⟩ := contDiff_and_periodic_endData (Je := fun t ↦ Je (-t))
    (eq_smul_endAngularForm_positive_of_negative hKH) hH' hJeq' hKs hKt hJ
  have hneg {k : WithTop ℕ∞} : ContDiff ℝ k fun p : ℝ × V ↦ (-p.1, p.2) :=
    contDiff_fst.neg.prodMk contDiff_snd
  refine ⟨?_, ?_, fun t ↦ ?_, fun t x ↦ ?_⟩
  · simpa [comp_def, uncurry_def] using (hHs.comp hneg).neg
  · simpa [comp_def] using hJe.comp hneg
  · simpa [add_comm] using hJp.sub_eq (-t)
  · simpa using compatible_endStructure_of_eq (Je := fun t ↦ Je (-t)) (hJc · x) hJeq' (-t)

end SymplecticForm

end TauCeti
