/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product.Basic
import TauCeti.Geometry.Symplectic.Floer.Action
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Rotation
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# The exchange of the inputs of the mod-two pair-of-pants product

Graded commutativity of the pair-of-pants product compares the product of `a` and `b` with the
product of `b` and `a`. The exchange `σ(w) = 1 - w` of the two inputs of `S = ℂ ∖ {0, 1}` moves the
output end: it carries the end chart `φ'_∞`, centred at `0`, to an end chart centred at `1` and
rotated by half a period. So the comparison runs through a family of data whose output end is
centred at a real number `c`, the input-exchange family `TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`.

Let `(V, ω)` be a finite-dimensional symplectic vector space. The mod-two operation `m_c` of a datum
on `S` with values in `V` whose output end is centred at `c` counts the solutions with the ends read
in the charts `TauCeti.Floer.recenteredEndChart c`, which are `φ'_0`, `φ'_1` and `c + φ'_∞`: its
solutions, counts, matrix and bilinear map are `TauCeti.SymplecticForm.floerPairsOfPantsWithEnds`,
`TauCeti.SymplecticForm.pairOfPantsCount`, `TauCeti.SymplecticForm.pairOfPantsMatrix` and
`TauCeti.SymplecticForm.pairOfPantsProduct` for these charts. Centred at `0` the charts are the
positive end charts (`TauCeti.Floer.recenteredEndChart_zero`), so `m_0` is the pair-of-pants
product.

## The exchange

Let data `(K, J)` and `(K', J')` satisfy `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)` for `w ∈ S`, so
that each is the pullback of the other along `σ`. The values of the data at the two punctures, and
those of `J` and `J'` outside the target set `B`, do not matter.

* **Solutions.** `u ↦ u ∘ σ` exchanges the solutions of the two Floer equations. It carries the end
  at `0` to the end at `1` and conversely, and the output end centred at `c` to the output end
  centred at `1 - c`, rotated by half a period (`TauCeti.Floer.const_sub_recenteredEndChart_inf`).
  So if `u` converges to the orbits `x`, `y` and `z` of `H_0`, `H_1` and `H_∞`, then `u ∘ σ`
  converges to the orbits `y`, `x` and `z(· + 1/2)` of the exchanged end data
  `TauCeti.Floer.exchangeEndData H`
  (`TauCeti.SymplecticForm.comp_const_sub_mem_floerPairsOfPantsWithEnds_iff`).
* **Products.** The rotated orbit has the degree of `z`, so `m_c` for `(K, J)` is `m_{1 - c}` for
  `(K', J')` with exchanged inputs, up to the rotation of the output orbits by half a period
  (`TauCeti.SymplecticForm.pairOfPantsProduct_exchange`).
* **The end `c = 1`.** In particular `m_1(a, b)` for `(K, J)` is the pair-of-pants product of `b`
  and `a` for `(K', J')` (`TauCeti.SymplecticForm.pairOfPantsProduct_one`). For the input-exchange
  family this is `TauCeti.SymplecticForm.pairOfPantsProduct_exchangePerturbation_one`.
* **The differentials.** The bijections of orbits `TauCeti.SymplecticForm.exchangeOrbitZero`,
  `TauCeti.SymplecticForm.exchangeOrbitOne` and `TauCeti.SymplecticForm.exchangeOrbitInf` carry the
  matrices of the Floer differentials of the end data to those of the exchanged end data; at the
  output this is `TauCeti.SymplecticForm.floerMatrix_submatrix_exchangeOrbitInf`. That the rotation
  of the output orbits induces the continuation isomorphism on homology is not proved here.
* **Leibniz rule.** Hence `m_c` satisfies the Leibniz rule exactly when `m_{1 - c}` does for the
  exchanged data
  (`TauCeti.SymplecticForm.forall_floerMatrix_mulVec_pairOfPantsProduct_exchange_iff`).

These identities assume only that `H_∞` has period one in time. The solutions are matched one by
one, so neither regularity nor an a priori bound on the solutions is assumed. No chain homotopy
between the two ends of the family is constructed here, so commutativity of the product on homology
is not proved.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, EMS (2008), Section 9, on
  perturbation data on punctured surfaces whose ends are related by automorphisms.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K K' : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {c : ℝ} {B : Set V}

/-! ### The orbits of the exchanged end data -/

section Orbits

variable (ω H B) in
/-- The orbits of the exchanged end data at the input `0` are the orbits of `H_1`. -/
def exchangeOrbitZero :
    ω.periodicOrbitsIn (H one) B ≃ ω.periodicOrbitsIn (exchangeEndData H zero) B :=
  .subtypeEquivProp (by rw [exchangeEndData_zero])

variable (ω H B) in
/-- The orbits of the exchanged end data at the input `1` are the orbits of `H_0`. -/
def exchangeOrbitOne :
    ω.periodicOrbitsIn (H zero) B ≃ ω.periodicOrbitsIn (exchangeEndData H one) B :=
  .subtypeEquivProp (by rw [exchangeEndData_one])

variable (ω H B) in
/-- The orbits of the exchanged end data at the output are the orbits of `H_∞`, rotated by half a
period: `z ↦ z(· + 1/2)`. -/
def exchangeOrbitInf :
    ω.periodicOrbitsIn (H inf) B ≃ ω.periodicOrbitsIn (exchangeEndData H inf) B :=
  (periodicOrbitsIn.rotate (1 / 2)).trans (.subtypeEquivProp (by rw [exchangeEndData_inf]))

/-- An orbit of `H_1` is the same loop as an orbit of the exchanged end data at the input `0`. -/
@[simp]
theorem coe_exchangeOrbitZero (y : ω.periodicOrbitsIn (H one) B) :
    (ω.exchangeOrbitZero H B y).val = y.val :=
  (rfl)

/-- An orbit of `H_0` is the same loop as an orbit of the exchanged end data at the input `1`. -/
@[simp]
theorem coe_exchangeOrbitOne (x : ω.periodicOrbitsIn (H zero) B) :
    (ω.exchangeOrbitOne H B x).val = x.val :=
  (rfl)

/-- The exchange rotates the output orbits by half a period. -/
@[simp]
theorem coe_exchangeOrbitInf (z : ω.periodicOrbitsIn (H inf) B) :
    (ω.exchangeOrbitInf H B z).val = fun t ↦ z.val (t + 1 / 2) :=
  periodicOrbitsIn.coe_rotate (1 / 2) z

/-- An orbit of the exchanged end data at the input `0` is the same loop as an orbit of `H_1`. -/
@[simp]
theorem coe_exchangeOrbitZero_symm (y : ω.periodicOrbitsIn (exchangeEndData H zero) B) :
    ((ω.exchangeOrbitZero H B).symm y).val = y.val :=
  (rfl)

/-- An orbit of the exchanged end data at the input `1` is the same loop as an orbit of `H_0`. -/
@[simp]
theorem coe_exchangeOrbitOne_symm (x : ω.periodicOrbitsIn (exchangeEndData H one) B) :
    ((ω.exchangeOrbitOne H B).symm x).val = x.val :=
  (rfl)

/-- The inverse of the exchange rotates the output orbits back by half a period. -/
@[simp]
theorem coe_exchangeOrbitInf_symm (z : ω.periodicOrbitsIn (exchangeEndData H inf) B) :
    ((ω.exchangeOrbitInf H B).symm z).val = fun t ↦ z.val (t + -(1 / 2)) :=
  periodicOrbitsIn.coe_rotate_symm (1 / 2) _

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}

/-- The orbits of `H_1` keep their degree as orbits at the input `0`. -/
@[simp]
theorem floerDegree_exchangeOrbitZero (y : ω.periodicOrbitsIn (H one) B) :
    floerDegree (contDiff_uncurry_exchangeEndData hH zero) (ω.exchangeOrbitZero H B y) =
      floerDegree (hH one) y :=
  floerDegree_congr _ _ (fun _ ↦ by rw [exchangeEndData_zero H]) (coe_exchangeOrbitZero y)

/-- The orbits of `H_0` keep their degree as orbits at the input `1`. -/
@[simp]
theorem floerDegree_exchangeOrbitOne (x : ω.periodicOrbitsIn (H zero) B) :
    floerDegree (contDiff_uncurry_exchangeEndData hH one) (ω.exchangeOrbitOne H B x) =
      floerDegree (hH zero) x :=
  floerDegree_congr _ _ (fun _ ↦ by rw [exchangeEndData_one H]) (coe_exchangeOrbitOne x)

/-- The rotation by half a period preserves the degree of the output orbits, if `H_∞` has period
one in time. -/
theorem floerDegree_exchangeOrbitInf (hHp : Periodic (H inf) 1) (z : ω.periodicOrbitsIn (H inf) B) :
    floerDegree (contDiff_uncurry_exchangeEndData hH inf) (ω.exchangeOrbitInf H B z) =
      floerDegree (hH inf) z :=
  (floerDegree_congr _ _ (fun _ ↦ by rw [exchangeEndData_inf H])
    ((coe_exchangeOrbitInf z).trans (periodicOrbitsIn.coe_rotate (1 / 2) z).symm)).trans
    (floerDegree_rotate hHp (1 / 2) z)

variable {Je : Puncture → ℝ → V → AlmostComplexStructure V}

/-- The matrix of the mod-two Floer differential of the exchanged end data at the input `0` is that
of the end data at `1`. -/
theorem floerMatrix_submatrix_exchangeOrbitZero :
    (ω.floerMatrix (exchangeEndData Je zero) B
        (contDiff_uncurry_exchangeEndData hH zero)).submatrix
        (ω.exchangeOrbitZero H B) (ω.exchangeOrbitZero H B) =
      ω.floerMatrix (Je one) B (hH one) :=
  Matrix.ext fun y y' ↦ floerMatrix_congr _
    (fun t ↦ by rw [exchangeEndData_zero])
    (fun t _ _ ↦ congrFun₂ (exchangeEndData_zero Je) t _) (coe_exchangeOrbitZero y)
    (coe_exchangeOrbitZero y')

/-- The matrix of the mod-two Floer differential of the exchanged end data at the input `1` is that
of the end data at `0`. -/
theorem floerMatrix_submatrix_exchangeOrbitOne :
    (ω.floerMatrix (exchangeEndData Je one) B
        (contDiff_uncurry_exchangeEndData hH one)).submatrix
        (ω.exchangeOrbitOne H B) (ω.exchangeOrbitOne H B) =
      ω.floerMatrix (Je zero) B (hH zero) :=
  Matrix.ext fun x x' ↦ floerMatrix_congr _
    (fun t ↦ by rw [exchangeEndData_one])
    (fun t _ _ ↦ congrFun₂ (exchangeEndData_one Je) t _) (coe_exchangeOrbitOne x)
    (coe_exchangeOrbitOne x')

/-- **The output complex of the exchanged end data.** For `H_∞` of period one in time, the rotation
of the output orbits by half a period carries the matrix of the mod-two Floer differential of
`(H_∞, J_∞)` to that of the exchanged output data. -/
theorem floerMatrix_submatrix_exchangeOrbitInf (hHp : Periodic (H inf) 1) :
    (ω.floerMatrix (exchangeEndData Je inf) B (contDiff_uncurry_exchangeEndData hH inf)).submatrix
        (ω.exchangeOrbitInf H B) (ω.exchangeOrbitInf H B) =
      ω.floerMatrix (Je inf) B (hH inf) :=
  floerMatrix_submatrix_eq_of_comp_add_right hHp (exchangeEndData_inf H) (exchangeEndData_inf Je) _
    coe_exchangeOrbitInf

end Orbits

/-! ### Solutions with recentred output end -/

/-- The exchange carries every end `r` to an end `r'`, up to a rotation by some `a`; the end
Hamiltonians and the orbits correspond under the same rotation. Only the output end is rotated. -/
private theorem exists_end_comp_exchange {c c' : ℝ} (hc : c + c' = 1)
    {H' : Puncture → ℝ → V → ℝ} (h₀ : H' zero = H one) (h₁ : H' one = H zero)
    (hinf : ∀ t, H' inf t = H inf (t + 1 / 2))
    (hH : Periodic (H inf) 1) {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    {x' : ∀ r, ω.periodicOrbitsIn (H' r) B} (hx₀ : (x' zero).val = (x one).val)
    (hx₁ : (x' one).val = (x zero).val) (hxinf : ∀ t, (x' inf).val t = (x inf).val (t + 1 / 2))
    (r : Puncture) : ∃ r' a, (∀ s t, (1, 0) - recenteredEndChart c' r (s, t) =
        recenteredEndChart c r' (s, t + a)) ∧
      (∀ t, positiveEndHamiltonian H' r t = positiveEndHamiltonian H r' (t + a)) ∧
      (∀ t, (x' r).val (r.endSign * t) = (x r').val (r'.endSign * (t + a))) ∧
      (a = 0 ∨ r' = inf) := by
  cases r
  · refine ⟨one, 0, fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, .inl rfl⟩
    · rw [recenteredEndChart_apply_of_ne_inf (by decide),
        recenteredEndChart_apply_of_ne_inf (by decide), const_sub_positiveEndChart_zero, add_zero]
    · rw [positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero,
        positiveEndHamiltonian_of_endSign_eq_one _ endSign_one, h₀, add_zero]
    · rw [hx₀, endSign_zero, endSign_one, add_zero]
  · refine ⟨zero, 0, fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, .inl rfl⟩
    · rw [recenteredEndChart_apply_of_ne_inf (by decide),
        recenteredEndChart_apply_of_ne_inf (by decide), const_sub_positiveEndChart_one, add_zero]
    · rw [positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero,
        positiveEndHamiltonian_of_endSign_eq_one _ endSign_one, h₁, add_zero]
    · rw [hx₁, endSign_zero, endSign_one, add_zero]
  · refine ⟨inf, 1 / 2, fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, .inr rfl⟩
    · rw [const_sub_recenteredEndChart_inf, ← hc, add_sub_cancel_right]
    · rw [positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf,
        positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf]
      funext y
      simp only [hinf]
      rw [← hH (-(t + 1 / 2)), show -(t + 1 / 2) + 1 = -t + 1 / 2 by ring]
    · rw [hxinf, endSign_inf, ← periodicOrbitsIn.periodic (x inf) (-1 * (t + 1 / 2)),
        show -1 * (t + 1 / 2) + 1 = -1 * t + 1 / 2 by ring]

/-- The exchange carries solutions with output end centred at `c` to solutions of the pulled-back
data with output end centred at `c' = 1 - c`. The end data of the two are symmetric in this
statement, so it also applies to the inverse. -/
private theorem comp_const_sub_mem_floerPairsOfPantsWithEnds {c c' : ℝ} (hc : c + c' = 1)
    {H' : Puncture → ℝ → V → ℝ} (h₀ : H' zero = H one) (h₁ : H' one = H zero)
    (hinf : ∀ t, H' inf t = H inf (t + 1 / 2))
    (hH : Periodic (H inf) 1) (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K' w y = -K (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J' z) (J ((1, 0) - z)) B)
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {x' : ∀ r, ω.periodicOrbitsIn (H' r) B}
    (hx₀ : (x' zero).val = (x one).val)
    (hx₁ : (x' one).val = (x zero).val) (hxinf : ∀ t, (x' inf).val t = (x inf).val (t + 1 / 2))
    {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPantsWithEnds K J (recenteredEndChart c) x) :
    (fun z ↦ u ((1, 0) - z)) ∈ ω.floerPairsOfPantsWithEnds K' J' (recenteredEndChart c') x' := by
  -- The solutions only depend on the data on `S`, so these may be taken to be the pullbacks.
  rw [floerPairsOfPantsWithEnds_congr (K' := fun w y ↦ -K (1 - w) y) (J' := fun z ↦ J ((1, 0) - z))
    (fun w h₀ h₁ ↦ funext (hK w h₀ h₁)) hJ]
  obtain ⟨hu₁, huB, hueq, huE, huend⟩ := mem_floerPairsOfPantsWithEnds.1 hu
  have hS {z : ℝ × ℝ} : (1, 0) - z ∈ thricePuncturedSphereReal ↔ z ∈ thricePuncturedSphereReal :=
    const_sub_mem_thricePuncturedSphereReal_iff z
  have hKv := component_eq_neg_comp_one_sub (P := K) (P' := fun w y ↦ -K (1 - w) y) fun _ _ ↦ rfl
  refine mem_floerPairsOfPantsWithEnds.2 ⟨hu₁.comp (contDiff_const.sub contDiff_id).contDiffOn
    fun z ↦ hS.2, fun z hz ↦ huB (hS.2 hz), fun z hz ↦ ?_, ?_, fun r ↦ ?_⟩
  · exact (ω.isComplexLinearMap_perturbedFDeriv_comp_const_sub_iff u (1, 0) z _
      (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (congrFun (hKv 1) z) (congrFun (hKv Complex.I) z)).2
      (hueq _ (hS.2 hz))
  · have h := ω.setLIntegral_floerEnergyDensity_comp_const_sub u (1, 0) thricePuncturedSphereReal
      (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (.of_forall (congrFun (hKv 1))) (.of_forall (congrFun (hKv Complex.I)))
    rw [show (fun w : ℝ × ℝ ↦ (1, 0) - w) ⁻¹' thricePuncturedSphereReal =
      thricePuncturedSphereReal from Set.ext fun _ ↦ hS] at h
    exact h.trans_ne huE
  · obtain ⟨r', a, hchart, hHr, hxr, ha⟩ :=
      exists_end_comp_exchange hc h₀ h₁ hinf hH hx₀ hx₁ hxinf r
    obtain ⟨hact, hunif⟩ := huend r'
    simp only [Function.comp_apply, hchart, hxr, funext hHr]
    -- The rotation preserves the action: it is trivial on the inputs, and `H_∞` has period one.
    have hrot {y : ℝ → V} (hy : Periodic y 1) :
        ω.hamiltonianAction (fun t ↦ positiveEndHamiltonian H r' (t + a)) (fun t ↦ y (t + a)) =
          ω.hamiltonianAction (positiveEndHamiltonian H r') y := by
      obtain rfl | rfl := ha
      · simp only [add_zero]
      · exact ω.hamiltonianAction_comp_add_right (periodic_positiveEndHamiltonian hH) hy a
    rw [hrot (y := fun t ↦ (x r').val (r'.endSign * t))
      (periodic_comp_endSign_mul (periodicOrbitsIn.periodic (x r')))]
    refine ⟨hact.congr fun s ↦ (hrot (y := fun t ↦ u (recenteredEndChart c r' (s, t)))
      fun t ↦ congrArg u (recenteredEndChart_add_one c r' s t)).symm, ?_⟩
    simpa only [comp_def] using hunif.comp (· + a)

section Counts

/-! ### Counts, matrix and product -/

variable {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

/-- **The exchange of the inputs is a bijection on solutions.** Let `H_∞` have period one, and let
`K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`. Then `u` is a solution for `(K, J)` with inputs `x` and
`y`, output `z` and output end centred at `c` exactly when `w ↦ u(1 - w)` is a solution for
`(K', J')` with inputs `y` and `x`, output `z(· + 1/2)` and output end centred at `1 - c`. The
identities are only needed on `S`, and the one for `J` only at the points of `B`. -/
theorem comp_const_sub_mem_floerPairsOfPantsWithEnds_iff (hH : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) {u : ℝ × ℝ → V} :
    (fun p ↦ u ((1, 0) - p)) ∈ ω.floerPairsOfPantsWithEnds K' J' (recenteredEndChart (1 - c))
        (Puncture.rec (ω.exchangeOrbitZero H B y) (ω.exchangeOrbitOne H B x)
          (ω.exchangeOrbitInf H B z) : ∀ r, ω.periodicOrbitsIn (exchangeEndData H r) B) ↔
      u ∈ ω.floerPairsOfPantsWithEnds K J (recenteredEndChart c)
        (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) := by
  have hK' (w : ℂ) (h₀ : w ≠ 0) (h₁ : w ≠ 1) (y : V) : K' w y = -K (1 - w) y := by
    rw [hK _ (sub_ne_zero.2 h₁.symm) (by simpa using h₀), sub_sub_cancel, neg_neg]
  have hJ' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      EqOn (J' z) (J ((1, 0) - z)) B := fun y hy ↦ by
    rw [hJ _ ((const_sub_mem_thricePuncturedSphereReal_iff z).2 hz) hy, sub_sub_cancel]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := comp_const_sub_mem_floerPairsOfPantsWithEnds (sub_add_cancel 1 c)
      (exchangeEndData_one H).symm (exchangeEndData_zero H).symm (H' := H)
      (fun t ↦ by
        simp only [exchangeEndData_inf]
        rw [add_assoc, add_halves, hH])
      (by simpa only [exchangeEndData_inf] using hH.add_const (1 / 2)) hK hJ
      (x' := (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)) (coe_exchangeOrbitOne x).symm
      (coe_exchangeOrbitZero y).symm (fun t ↦ by
        simp only [coe_exchangeOrbitInf]
        rw [add_assoc, add_halves, periodicOrbitsIn.periodic z]) h
    simpa only [sub_sub_cancel] using h'
  · exact comp_const_sub_mem_floerPairsOfPantsWithEnds (add_sub_cancel c 1) (exchangeEndData_zero H)
      (exchangeEndData_one H) (fun t ↦ by rw [exchangeEndData_inf]) hH hK' hJ'
      (coe_exchangeOrbitZero y) (coe_exchangeOrbitOne x)
      (fun t ↦ congrFun (coe_exchangeOrbitInf z) t) h

/-- **The exchange preserves the counts.** If `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, the number
of solutions for `(K, J)` with inputs `x` and `y`, output `z` and output end centred at `c` is the
number of solutions for `(K', J')` with exchanged inputs, rotated output and output end centred at
`1 - c`. -/
theorem pairOfPantsCount_exchange (hH : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    ω.pairOfPantsCount K' J' (recenteredEndChart (1 - c)) (ω.exchangeOrbitZero H B y)
      (ω.exchangeOrbitOne H B x) (ω.exchangeOrbitInf H B z) =
      ω.pairOfPantsCount K J (recenteredEndChart c) x y z := by
  -- The exchange as an involution of `S`.
  let σ : thricePuncturedSphereReal → thricePuncturedSphereReal := fun p ↦
    ⟨(1, 0) - p.val, (const_sub_mem_thricePuncturedSphereReal_iff p.val).2 p.property⟩
  have hσ : Involutive σ := fun p ↦ Subtype.ext (sub_sub_cancel _ _)
  rw [pairOfPantsCount_def, pairOfPantsCount_def,
    ← ncard_image_of_injective _ hσ.surjective.injective_comp_right, image_image]
  congr 1
  ext f
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun p ↦ u ((1, 0) - p), (comp_const_sub_mem_floerPairsOfPantsWithEnds_iff hH hK hJ).1
      (by simpa only [sub_sub_cancel] using hu), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (comp_const_sub_mem_floerPairsOfPantsWithEnds_iff hH hK hJ).2 hu,
      funext fun p ↦ congrArg u (sub_sub_cancel ((1, 0) : ℝ × ℝ) p.val)⟩

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}

/-- **The exchange of the inputs on matrices.** If `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, the
entry at `(z, (x, y))` for `(K, J)` and `c` is the entry at `(z(· + 1/2), (y, x))` for `(K', J')`
and `1 - c`. -/
theorem pairOfPantsMatrix_exchange (hper : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    ω.pairOfPantsMatrix K' J' (recenteredEndChart (1 - c))
        (contDiff_uncurry_exchangeEndData hH) (ω.exchangeOrbitInf H B z)
        (ω.exchangeOrbitZero H B y, ω.exchangeOrbitOne H B x) =
      ω.pairOfPantsMatrix K J (recenteredEndChart c) hH z (x, y) := by
  rw [pairOfPantsMatrix_apply, pairOfPantsMatrix_apply, pairOfPantsCount_exchange hper hK hJ]
  simp only [floerDegree_exchangeOrbitOne (hH := hH),
    floerDegree_exchangeOrbitZero (hH := hH), floerDegree_exchangeOrbitInf (hH := hH) hper,
    add_comm]

variable [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
  {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
  [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
  [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]

/-- **The exchange of the inputs on products.** If `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, then
`m_c(a, b)` for `(K, J)` is `m_{1 - c}(b, a)` for `(K', J')`, where the chains are carried to the
orbits of the exchanged end data by the bijections `TauCeti.SymplecticForm.exchangeOrbitOne`,
`TauCeti.SymplecticForm.exchangeOrbitZero` and `TauCeti.SymplecticForm.exchangeOrbitInf`. -/
theorem pairOfPantsProduct_exchange (hper : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    ω.pairOfPantsProduct K' J' (recenteredEndChart (1 - c)) B (contDiff_uncurry_exchangeEndData hH)
        (b ∘ (ω.exchangeOrbitZero H B).symm) (a ∘ (ω.exchangeOrbitOne H B).symm) =
      ω.pairOfPantsProduct K J (recenteredEndChart c) B hH a b ∘ (ω.exchangeOrbitInf H B).symm := by
  rw [pairOfPantsProduct_apply, pairOfPantsProduct_apply, ← mulVec_comp_equiv_symm_of_apply_eq
    (M := ω.pairOfPantsMatrix K J (recenteredEndChart c) hH)
    (N := ω.pairOfPantsMatrix K' J' (recenteredEndChart (1 - c))
      (contDiff_uncurry_exchangeEndData hH)) (ω.exchangeOrbitInf H B)
    ((Equiv.prodComm _ _).trans ((ω.exchangeOrbitZero H B).prodCongr (ω.exchangeOrbitOne H B)))
    fun _ _ ↦ pairOfPantsMatrix_exchange hper hK hJ]
  exact congrArg _ (funext fun _ ↦ mul_comm _ _)

/-- **The end of the family is the product with exchanged inputs.** If `K(w) = -K'(1 - w)` and
`J(w) = J'(1 - w)`, then the product `m_1(a, b)` for `(K, J)`, with output end centred at `1`, is
the pair-of-pants product `m'(b, a)` for `(K', J')`, with its output rotated by half a period. -/
theorem pairOfPantsProduct_one (hper : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    ω.pairOfPantsProduct K J (recenteredEndChart 1) B hH a b =
      ω.pairOfPantsProduct K' J' positiveEndChart B (contDiff_uncurry_exchangeEndData hH)
        (b ∘ (ω.exchangeOrbitZero H B).symm) (a ∘ (ω.exchangeOrbitOne H B).symm) ∘
        ω.exchangeOrbitInf H B := by
  have h := pairOfPantsProduct_exchange (c := 1) (hH := hH) (a := a) (b := b)
    hper hK hJ
  rw [sub_self, recenteredEndChart_zero] at h
  exact (((ω.exchangeOrbitInf H B).eq_comp_symm _ _).1 h).symm

variable {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  [Fintype (ω.periodicOrbitsIn (H inf) B)] [Fintype (ω.periodicOrbitsIn (exchangeEndData H inf) B)]

/-- **The Leibniz rule is invariant under the exchange.** If `K(w) = -K'(1 - w)` and
`J(w) = J'(1 - w)`, the product `m_c` for `(K, J)` satisfies the Leibniz rule
`∂ m_c(a, b) = m_c(∂a, b) + m_c(a, ∂b)`, for the mod-two Floer differentials of the end data
`(H_r, J_r)`, exactly when `m_{1 - c}` for `(K', J')` does, for those of the exchanged end data. -/
theorem forall_floerMatrix_mulVec_pairOfPantsProduct_exchange_iff (hper : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    (∀ a b, ω.floerMatrix (Je inf) B (hH inf) *ᵥ
        ω.pairOfPantsProduct K J (recenteredEndChart c) B hH a b =
      ω.pairOfPantsProduct K J (recenteredEndChart c) B hH
          (ω.floerMatrix (Je zero) B (hH zero) *ᵥ a) b +
        ω.pairOfPantsProduct K J (recenteredEndChart c) B hH a
          (ω.floerMatrix (Je one) B (hH one) *ᵥ b)) ↔
    ∀ b a, ω.floerMatrix (exchangeEndData Je inf) B (contDiff_uncurry_exchangeEndData hH inf) *ᵥ
        ω.pairOfPantsProduct K' J' (recenteredEndChart (1 - c)) B
          (contDiff_uncurry_exchangeEndData hH) b a =
      ω.pairOfPantsProduct K' J' (recenteredEndChart (1 - c)) B
          (contDiff_uncurry_exchangeEndData hH)
          (ω.floerMatrix (exchangeEndData Je zero) B
            (contDiff_uncurry_exchangeEndData hH zero) *ᵥ b) a +
        ω.pairOfPantsProduct K' J' (recenteredEndChart (1 - c)) B
          (contDiff_uncurry_exchangeEndData hH) b
          (ω.floerMatrix (exchangeEndData Je one) B
            (contDiff_uncurry_exchangeEndData hH one) *ᵥ a) := by
  have key (a : ω.periodicOrbitsIn (H zero) B → ZMod 2)
      (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :=
    pairOfPantsProduct_exchange (c := c) (hH := hH) (a := a)
    (b := b) hper hK hJ
  have h₀ := mulVec_comp_equiv_symm_of_apply_eq
    (ω.exchangeOrbitOne H B) (ω.exchangeOrbitOne H B)
    fun _ _ ↦ congrFun₂ (floerMatrix_submatrix_exchangeOrbitOne (Je := Je) (hH := hH)) _ _
  have h₁ := mulVec_comp_equiv_symm_of_apply_eq
    (ω.exchangeOrbitZero H B) (ω.exchangeOrbitZero H B)
    fun _ _ ↦ congrFun₂ (floerMatrix_submatrix_exchangeOrbitZero (Je := Je) (hH := hH)) _ _
  have hinf := mulVec_comp_equiv_symm_of_apply_eq
    (ω.exchangeOrbitInf H B) (ω.exchangeOrbitInf H B)
    fun _ _ ↦ congrFun₂ (floerMatrix_submatrix_exchangeOrbitInf (Je := Je) (hH := hH) hper) _ _
  refine ⟨fun h b' a' ↦ ?_, fun h a b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := (ω.exchangeOrbitZero H B).symm.injective.surjective_comp_right b'
    obtain ⟨a, rfl⟩ := (ω.exchangeOrbitOne H B).symm.injective.surjective_comp_right a'
    dsimp only
    rw [h₀, h₁, key, key, key, hinf, h, add_comm, Pi.add_comp]
  · have h' := h (b ∘ (ω.exchangeOrbitZero H B).symm) (a ∘ (ω.exchangeOrbitOne H B).symm)
    rw [h₀, h₁, key, key, key, hinf, add_comm, ← Pi.add_comp] at h'
    exact (ω.exchangeOrbitInf H B).symm.surjective.injective_comp_right h'

end Counts

section Family

/-! ### The end `c = 1` of the input-exchange family -/

variable {J₀ : AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {hJe : ∀ q t x, ω.Tames (Je q t x)}
  {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}
  [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
  [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
  [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]

/-- **The input-exchange family of perturbations at `c = 1`.** Let `H_∞` have period one in time,
and let `J` be the pullback of `J'` along `w ↦ 1 - w` on `S`, at the points of `B`. For the member
`1` of the input-exchange family `TauCeti.Floer.exchangePerturbation H`, with `J`, the product
`m_1(a, b)` is the pair-of-pants product `m'(b, a)` of the perturbation of the exchanged
Hamiltonians `TauCeti.Floer.exchangeEndData H`, with `J'`, and with its output rotated by half a
period. -/
theorem pairOfPantsProduct_exchangePerturbation_one (hper : Periodic (H inf) 1)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B)
    (a : ω.periodicOrbitsIn (H zero) B → ZMod 2) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.pairOfPantsProduct (exchangePerturbation H 1) J (recenteredEndChart 1) B hH a b =
      ω.pairOfPantsProduct (pairOfPantsPerturbation (exchangeEndData H)) J' positiveEndChart B
          (contDiff_uncurry_exchangeEndData hH) (b ∘ (ω.exchangeOrbitZero H B).symm)
          (a ∘ (ω.exchangeOrbitOne H B).symm) ∘ ω.exchangeOrbitInf H B :=
  pairOfPantsProduct_one hper (fun w _ _ ↦ exchangePerturbation_one hper w) hJ

/-- **The input-exchange family at `c = 1`.** For the member `1` of the input-exchange family of
perturbations and almost complex structures, the product `m_1(a, b)` is the product `m'(b, a)` of
the pair-of-pants data of the exchanged end data `TauCeti.Floer.exchangeEndData`, with its output
rotated by half a period. -/
theorem pairOfPantsProduct_exchangePerturbation_exchangeAlmostComplex_one
    (h₀ : ω.Compatible J₀) (hper : Periodic (H inf) 1) (hJper : Periodic (Je inf) 1)
    (hJe' : ∀ q t x, ω.Tames (exchangeEndData Je q t x))
    (a : ω.periodicOrbitsIn (H zero) B → ZMod 2) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.pairOfPantsProduct (exchangePerturbation H 1)
        (fun z ↦ exchangeAlmostComplex h₀ Je hJe 1 (Complex.equivRealProdCLM.symm z))
        (recenteredEndChart 1) B hH a b =
      ω.pairOfPantsProduct (pairOfPantsPerturbation (exchangeEndData H))
        (fun z ↦ pairOfPantsAlmostComplex h₀ (exchangeEndData Je) hJe'
          (Complex.equivRealProdCLM.symm z)) positiveEndChart B
          (contDiff_uncurry_exchangeEndData hH) (b ∘ (ω.exchangeOrbitZero H B).symm)
          (a ∘ (ω.exchangeOrbitOne H B).symm) ∘ ω.exchangeOrbitInf H B :=
  pairOfPantsProduct_exchangePerturbation_one hper (fun z _ x _ ↦ by
    rw [exchangeAlmostComplex_one h₀ hJper hJe', Complex.equivRealProdCLM_symm_prodMk_zero_sub,
      Complex.ofReal_one]) a b

end Family

end TauCeti.SymplecticForm
