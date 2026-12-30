/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Rotation
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# The mod-two product with exchanged inputs

Let `(V, ω)` be a finite-dimensional symplectic vector space. Graded commutativity of the
pair-of-pants product (`TauCeti.SymplecticForm.pairOfPantsProduct`) compares the product `m(a, b)`
with the product `m'(b, a)` of the exchanged inputs. The comparison runs through the input-exchange
family `K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, of data on the pair of pants
`S = ℂ ∖ {0, 1}`, whose output end is the end at `∞` recentred at `c`. The mod-two counts of the
solutions with output end recentred at `c` give the bilinear map `m_c` on chains, which is
`TauCeti.SymplecticForm.pairOfPantsProduct` with the parameter `c`. This file identifies the two
ends of the family:

* `m_0` for the member `0` of the family is the pair-of-pants product of the end data, since the
  data of this member are the pair-of-pants data (`TauCeti.Floer.exchangePerturbation_zero`,
  `TauCeti.Floer.exchangeAlmostComplex_zero`);
* `m_1` is the pair-of-pants product `m'` of the exchanged data, with its two inputs exchanged,
  and its output rotated by half a period
  (`TauCeti.SymplecticForm.pairOfPantsProduct_one`).

## The exchange

The exchange `σ(w) = 1 - w` of the two input punctures is a holomorphic automorphism of `S`. Let
data `(K, J)` and `(K', J')` satisfy `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)` for `w ∈ S`, so that
each is the pullback of the other along `σ`. The values of the data at the two punctures, and those
of `J` and `J'` outside the target set `B`, do not matter. Then `u ↦ u ∘ σ` exchanges the solutions
of their Floer equations. It carries the end at `0` to the end at `1` and conversely, and the output
end recentred at `c` to the output end recentred at `1 - c`, rotated by half a period
(`TauCeti.Floer.const_sub_exchangeEndChart_inf`). So if `u` converges to the orbits `x`, `y` and `z`
of `H_0`, `H_1` and `H_∞`, then `u ∘ σ` converges to the orbits `y`, `x` and `z(· + 1/2)` of the
exchanged end data `TauCeti.Floer.exchangeEndData H`
(`TauCeti.SymplecticForm.comp_const_sub_mem_floerPairsOfPantsWithEnds_iff`). The rotated orbit has
the degree of `z`, so `m_c` for `(K, J)` is `m_{1 - c}` for `(K', J')` with exchanged inputs
(`TauCeti.SymplecticForm.pairOfPantsProduct_exchange`). No regularity or compactness is needed: the
counts are equal because the sets of solutions correspond.

The bijections of orbits `TauCeti.SymplecticForm.exchangeOrbitZero`,
`TauCeti.SymplecticForm.exchangeOrbitOne` and `TauCeti.SymplecticForm.exchangeOrbitInf` identify the
mod-two Floer differentials of the end data and of the exchanged end data
(`TauCeti.SymplecticForm.floerMatrix_exchangeOrbitInf` at the output). Hence `m_c` satisfies the
Leibniz rule exactly when `m_{1 - c}` does for the exchanged data
(`TauCeti.SymplecticForm.forall_floerMatrix_mulVec_pairOfPantsProduct_exchange_iff`).

A chain homotopy between `m_0` and `m_1`, which counts the solutions of the whole family, would give
the commutativity of the product on homology. It is not constructed here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the Floer complex.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K K' : ℂ → V → ℂ →L[ℝ] ℝ} {H H' : Puncture → ℝ → V → ℝ}
  {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {c : ℝ} {B : Set V}

/-! ### Solutions with recentred output end -/

/-- The exchange carries every end `r` to an end `r'`, up to a rotation by some `a`; the end
Hamiltonians and the orbits correspond under the same rotation. Only the output end is rotated. -/
private theorem exists_end_comp_exchange {c c' : ℝ} (hc : c + c' = 1)
    (h₀ : H' zero = H one) (h₁ : H' one = H zero) (hinf : ∀ t, H' inf t = H inf (t + 1 / 2))
    (hH : Periodic (H inf) 1) {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    {x' : ∀ r, ω.periodicOrbitsIn (H' r) B} (hx₀ : (x' zero).val = (x one).val)
    (hx₁ : (x' one).val = (x zero).val) (hxinf : ∀ t, (x' inf).val t = (x inf).val (t + 1 / 2))
    (r : Puncture) : ∃ r' a, (∀ s t, (1, 0) - exchangeEndChart c' r (s, t) =
        exchangeEndChart c r' (s, t + a)) ∧
      (∀ t, positiveEndHamiltonian H' r t = positiveEndHamiltonian H r' (t + a)) ∧
      (∀ t, (x' r).val (r.endSign * t) = (x r').val (r'.endSign * (t + a))) ∧
      (a = 0 ∨ r' = inf) := by
  cases r
  · refine ⟨one, 0, fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, .inl rfl⟩
    · rw [const_sub_exchangeEndChart_zero _ c, add_zero]
    · rw [positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero,
        positiveEndHamiltonian_of_endSign_eq_one _ endSign_one, h₀, add_zero]
    · rw [hx₀, endSign_zero, endSign_one, add_zero]
  · refine ⟨zero, 0, fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, .inl rfl⟩
    · rw [const_sub_exchangeEndChart_one _ c, add_zero]
    · rw [positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero,
        positiveEndHamiltonian_of_endSign_eq_one _ endSign_one, h₁, add_zero]
    · rw [hx₁, endSign_zero, endSign_one, add_zero]
  · refine ⟨inf, 1 / 2, fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, .inr rfl⟩
    · rw [const_sub_exchangeEndChart_inf, ← hc, add_sub_cancel_right]
    · rw [positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf,
        positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf]
      funext y
      simp only [hinf]
      rw [← hH (-(t + 1 / 2)), show -(t + 1 / 2) + 1 = -t + 1 / 2 by ring]
    · rw [hxinf, endSign_inf, ← periodicOrbitsIn.periodic (x inf) (-1 * (t + 1 / 2)),
        show -1 * (t + 1 / 2) + 1 = -1 * t + 1 / 2 by ring]

/-- The exchange carries solutions with output end recentred at `c` to solutions of the pulled-back
data with output end recentred at `c' = 1 - c`. The end data of the two are symmetric in this
statement, so it also applies to the inverse. -/
private theorem comp_const_sub_mem_floerPairsOfPantsWithEnds {c c' : ℝ} (hc : c + c' = 1)
    (h₀ : H' zero = H one) (h₁ : H' one = H zero) (hinf : ∀ t, H' inf t = H inf (t + 1 / 2))
    (hH : Periodic (H inf) 1) (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K' w y = -K (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J' z) (J ((1, 0) - z)) B)
    {x : ∀ r, ω.periodicOrbitsIn (H r) B} {x' : ∀ r, ω.periodicOrbitsIn (H' r) B}
    (hx₀ : (x' zero).val = (x one).val)
    (hx₁ : (x' one).val = (x zero).val) (hxinf : ∀ t, (x' inf).val t = (x inf).val (t + 1 / 2))
    {u : ℝ × ℝ → V} (hu : u ∈ ω.floerPairsOfPantsWithEnds K J c x) :
    (fun z ↦ u ((1, 0) - z)) ∈ ω.floerPairsOfPantsWithEnds K' J' c' x' := by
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
    simp only [hchart, hxr, funext hHr]
    -- The rotation preserves the action: it is trivial on the inputs, and `H_∞` has period one.
    have hrot {y : ℝ → V} (hy : Periodic y 1) :
        ω.hamiltonianAction (fun t ↦ positiveEndHamiltonian H r' (t + a)) (fun t ↦ y (t + a)) =
          ω.hamiltonianAction (positiveEndHamiltonian H r') y := by
      obtain rfl | rfl := ha
      · simp only [add_zero]
      · exact ω.hamiltonianAction_comp_add_right (periodic_positiveEndHamiltonian hH) hy a
    rw [hrot (y := fun t ↦ (x r').val (r'.endSign * t))
      (periodic_comp_endSign_mul (periodicOrbitsIn.periodic (x r')))]
    refine ⟨hact.congr fun s ↦ (hrot (y := fun t ↦ u (exchangeEndChart c r' (s, t)))
      fun t ↦ congrArg u (exchangeEndChart_add_one c r' s t)).symm, ?_⟩
    simpa only [comp_def] using hunif.comp (· + a)

section Orbits

/-! ### The orbits of the exchanged end data -/

variable {H : Puncture → ℝ → V → ℝ}

/-- The one-periodic orbits of `H_0` are those of the exchanged Hamiltonian at the end `1`. -/
def exchangeOrbitZero :
    ω.periodicOrbitsIn (H zero) B ≃ ω.periodicOrbitsIn (exchangeEndData H one) B :=
  Set.equivOfEq (by rw [exchangeEndData_one])

/-- The one-periodic orbits of `H_1` are those of the exchanged Hamiltonian at the end `0`. -/
def exchangeOrbitOne :
    ω.periodicOrbitsIn (H one) B ≃ ω.periodicOrbitsIn (exchangeEndData H zero) B :=
  Set.equivOfEq (by rw [exchangeEndData_zero])

/-- The rotation `z ↦ z(· + 1/2)` by half a period is a bijection from the one-periodic orbits of
`H_∞` to those of the exchanged output Hamiltonian `t ↦ H_∞(t + 1/2)`. -/
def exchangeOrbitInf :
    ω.periodicOrbitsIn (H inf) B ≃ ω.periodicOrbitsIn (exchangeEndData H inf) B :=
  (periodicOrbitsIn.rotate (1 / 2)).trans (Set.equivOfEq (by rw [exchangeEndData_inf]))

/-- The orbit at the exchanged end `1` is the same loop. -/
@[simp]
theorem coe_exchangeOrbitZero (x : ω.periodicOrbitsIn (H zero) B) :
    (exchangeOrbitZero x).val = x.val :=
  (rfl)

/-- The orbit at the exchanged end `0` is the same loop. -/
@[simp]
theorem coe_exchangeOrbitOne (y : ω.periodicOrbitsIn (H one) B) :
    (exchangeOrbitOne y).val = y.val :=
  (rfl)

/-- The orbit at the exchanged output end is the loop rotated by half a period. -/
@[simp]
theorem coe_exchangeOrbitInf (z : ω.periodicOrbitsIn (H inf) B) :
    (exchangeOrbitInf z).val = fun t ↦ z.val (t + 1 / 2) :=
  periodicOrbitsIn.coe_rotate (1 / 2) z

/-- An orbit at the exchanged end `1` is the same loop at the end `0`. -/
@[simp]
theorem coe_exchangeOrbitZero_symm (x : ω.periodicOrbitsIn (exchangeEndData H one) B) :
    (exchangeOrbitZero.symm x).val = x.val :=
  (rfl)

/-- An orbit at the exchanged end `0` is the same loop at the end `1`. -/
@[simp]
theorem coe_exchangeOrbitOne_symm (y : ω.periodicOrbitsIn (exchangeEndData H zero) B) :
    (exchangeOrbitOne.symm y).val = y.val :=
  (rfl)

/-- An orbit at the exchanged output end, rotated back by half a period, is an orbit of `H_∞`. -/
@[simp]
theorem coe_exchangeOrbitInf_symm (z : ω.periodicOrbitsIn (exchangeEndData H inf) B) :
    (exchangeOrbitInf.symm z).val = fun t ↦ z.val (t - 1 / 2) :=
  periodicOrbitsIn.coe_rotate_symm (1 / 2) _

/-- The orbits of `H_0` keep their degree at the exchanged end `1`. -/
theorem floerDegree_exchangeOrbitZero {hH : ContDiff ℝ 2 (uncurry (H zero))}
    {hH' : ContDiff ℝ 2 (uncurry (exchangeEndData H one))} (x : ω.periodicOrbitsIn (H zero) B) :
    floerDegree hH' (exchangeOrbitZero x) = floerDegree hH x :=
  floerDegree_congr _ _ (exchangeEndData_one H) (coe_exchangeOrbitZero x)

/-- The orbits of `H_1` keep their degree at the exchanged end `0`. -/
theorem floerDegree_exchangeOrbitOne {hH : ContDiff ℝ 2 (uncurry (H one))}
    {hH' : ContDiff ℝ 2 (uncurry (exchangeEndData H zero))} (y : ω.periodicOrbitsIn (H one) B) :
    floerDegree hH' (exchangeOrbitOne y) = floerDegree hH y :=
  floerDegree_congr _ _ (exchangeEndData_zero H) (coe_exchangeOrbitOne y)

/-- The rotation of the output orbits by half a period preserves the degree. -/
theorem floerDegree_exchangeOrbitInf {hH : ContDiff ℝ 2 (uncurry (H inf))}
    {hH' : ContDiff ℝ 2 (uncurry (exchangeEndData H inf))} (hper : Periodic (H inf) 1)
    (z : ω.periodicOrbitsIn (H inf) B) :
    floerDegree hH' (exchangeOrbitInf z) = floerDegree hH z :=
  (floerDegree_congr _ _ (exchangeEndData_inf H)
    ((coe_exchangeOrbitInf z).trans (periodicOrbitsIn.coe_rotate (1 / 2) z).symm)).trans
    (floerDegree_rotate hH hper (1 / 2) z)

variable {Je : Puncture → ℝ → V → AlmostComplexStructure V}

/-- The mod-two Floer differential of the exchanged end data at the end `1` is that of the end data
at `0`. -/
theorem floerMatrix_exchangeOrbitZero {hH : ContDiff ℝ 2 (uncurry (H zero))}
    {hH' : ContDiff ℝ 2 (uncurry (exchangeEndData H one))}
    (x x' : ω.periodicOrbitsIn (H zero) B) :
    ω.floerMatrix (exchangeEndData Je one) B hH' (exchangeOrbitZero x)
      (exchangeOrbitZero x') = ω.floerMatrix (Je zero) B hH x x' :=
  floerMatrix_congr _ (exchangeEndData_one H) (fun t _ _ ↦ congrFun₂ (exchangeEndData_one Je) t _)
    (coe_exchangeOrbitZero x) (coe_exchangeOrbitZero x')

/-- The mod-two Floer differential of the exchanged end data at the end `0` is that of the end data
at `1`. -/
theorem floerMatrix_exchangeOrbitOne {hH : ContDiff ℝ 2 (uncurry (H one))}
    {hH' : ContDiff ℝ 2 (uncurry (exchangeEndData H zero))}
    (y y' : ω.periodicOrbitsIn (H one) B) :
    ω.floerMatrix (exchangeEndData Je zero) B hH' (exchangeOrbitOne y)
      (exchangeOrbitOne y') = ω.floerMatrix (Je one) B hH y y' :=
  floerMatrix_congr _ (exchangeEndData_zero H) (fun t _ _ ↦ congrFun₂ (exchangeEndData_zero Je) t _)
    (coe_exchangeOrbitOne y) (coe_exchangeOrbitOne y')

/-- The rotation by half a period identifies the mod-two Floer differential of the exchanged output
data with that of the output data. -/
theorem floerMatrix_exchangeOrbitInf {hH : ContDiff ℝ 2 (uncurry (H inf))}
    {hH' : ContDiff ℝ 2 (uncurry (exchangeEndData H inf))} (hper : Periodic (H inf) 1)
    (z z' : ω.periodicOrbitsIn (H inf) B) :
    ω.floerMatrix (exchangeEndData Je inf) B hH' (exchangeOrbitInf z)
      (exchangeOrbitInf z') = ω.floerMatrix (Je inf) B hH z z' :=
  (floerMatrix_congr (J' := fun t ↦ Je inf (t + 1 / 2)) _ (exchangeEndData_inf H)
    (fun t _ _ ↦ congrFun₂ (exchangeEndData_inf Je) t _)
    ((coe_exchangeOrbitInf z).trans (periodicOrbitsIn.coe_rotate (1 / 2) z).symm)
    ((coe_exchangeOrbitInf z').trans (periodicOrbitsIn.coe_rotate (1 / 2) z').symm)).trans
    (floerMatrix_rotate hH hper (1 / 2) z z')

end Orbits

section Counts

/-! ### Counts, matrix and product -/

variable {H : Puncture → ℝ → V → ℝ}
  {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

/-- **The exchange of the inputs is a bijection on solutions.** Let `H_∞` have period one, and let
`K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`. Then `u` is a solution for `(K, J)` with inputs `x` and
`y`, output `z` and output end recentred at `c` exactly when `w ↦ u(1 - w)` is a solution for
`(K', J')` with inputs `y` and `x`, output `z(· + 1/2)` and output end recentred at `1 - c`. The
identities are only needed on `S`, and the one for `J` only at the points of `B`. -/
theorem comp_const_sub_mem_floerPairsOfPantsWithEnds_iff (hH : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) {u : ℝ × ℝ → V} :
    (fun p ↦ u ((1, 0) - p)) ∈ ω.floerPairsOfPantsWithEnds K' J' (1 - c)
        (Puncture.rec (exchangeOrbitOne y) (exchangeOrbitZero x) (exchangeOrbitInf z) :
          ∀ r, ω.periodicOrbitsIn (exchangeEndData H r) B) ↔
      u ∈ ω.floerPairsOfPantsWithEnds K J c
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
      (x' := (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)) (coe_exchangeOrbitZero x).symm
      (coe_exchangeOrbitOne y).symm (fun t ↦ by
        simp only [coe_exchangeOrbitInf]
        rw [add_assoc, add_halves, periodicOrbitsIn.periodic z]) h
    simpa only [sub_sub_cancel] using h'
  · exact comp_const_sub_mem_floerPairsOfPantsWithEnds (add_sub_cancel c 1) (exchangeEndData_zero H)
      (exchangeEndData_one H) (fun t ↦ by rw [exchangeEndData_inf]) hH hK' hJ'
      (coe_exchangeOrbitOne y) (coe_exchangeOrbitZero x)
      (fun t ↦ congrFun (coe_exchangeOrbitInf z) t) h

/-- **The exchange preserves the counts.** If `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, the number
of solutions for `(K, J)` with inputs `x` and `y`, output `z` and output end recentred at `c` is the
number of solutions for `(K', J')` with exchanged inputs, rotated output and output end recentred at
`1 - c`. -/
theorem pairOfPantsCount_exchange (hH : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    ω.pairOfPantsCount K' J' (1 - c) (exchangeOrbitOne y) (exchangeOrbitZero x)
      (exchangeOrbitInf z) = ω.pairOfPantsCount K J c x y z := by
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
  {hH' : ∀ r, ContDiff ℝ 2 (uncurry (exchangeEndData H r))}

/-- **The exchange of the inputs on matrices.** If `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, the
entry at `(z, (x, y))` for `(K, J)` and `c` is the entry at `(z(· + 1/2), (y, x))` for `(K', J')`
and `1 - c`. -/
theorem pairOfPantsMatrix_exchange (hper : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    ω.pairOfPantsMatrix K' J' (1 - c) hH' (exchangeOrbitInf z)
        (exchangeOrbitOne y, exchangeOrbitZero x) =
      ω.pairOfPantsMatrix K J c hH z (x, y) := by
  rw [pairOfPantsMatrix_apply, pairOfPantsMatrix_apply, pairOfPantsCount_exchange hper hK hJ]
  simp only [floerDegree_exchangeOrbitZero (hH := hH zero),
    floerDegree_exchangeOrbitOne (hH := hH one), floerDegree_exchangeOrbitInf (hH := hH inf) hper,
    add_comm]

variable [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
  {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}
  [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
  [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]

/-- **The exchange of the inputs on products.** If `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, then
`m_c(a, b)` for `(K, J)` is `m_{1 - c}(b, a)` for `(K', J')`, where the chains are carried to the
orbits of the exchanged end data by the bijections `TauCeti.SymplecticForm.exchangeOrbitZero`,
`TauCeti.SymplecticForm.exchangeOrbitOne` and `TauCeti.SymplecticForm.exchangeOrbitInf`. -/
theorem pairOfPantsProduct_exchange (hper : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    ω.pairOfPantsProduct K' J' (1 - c) B hH' (b ∘ exchangeOrbitOne.symm)
        (a ∘ exchangeOrbitZero.symm) =
      ω.pairOfPantsProduct K J c B hH a b ∘ exchangeOrbitInf.symm := by
  rw [pairOfPantsProduct_apply, pairOfPantsProduct_apply, ← mulVec_comp_equiv_symm_of_apply_eq
    (M := ω.pairOfPantsMatrix K J c hH) (N := ω.pairOfPantsMatrix K' J' (1 - c) hH')
    exchangeOrbitInf ((Equiv.prodComm _ _).trans (exchangeOrbitOne.prodCongr exchangeOrbitZero))
    fun _ _ ↦ pairOfPantsMatrix_exchange hper hK hJ]
  exact congrArg _ (funext fun _ ↦ mul_comm _ _)

/-- **The end of the family is the product with exchanged inputs.** If `K(w) = -K'(1 - w)` and
`J(w) = J'(1 - w)`, then the product `m_1(a, b)` for `(K, J)`, with output end recentred at `1`, is
the pair-of-pants product `m'(b, a)` for `(K', J')`, with its output rotated by half a period. -/
theorem pairOfPantsProduct_one (hper : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    ω.pairOfPantsProduct K J 1 B hH a b =
      ω.pairOfPantsProduct K' J' 0 B hH' (b ∘ exchangeOrbitOne.symm) (a ∘ exchangeOrbitZero.symm) ∘
        exchangeOrbitInf := by
  have h := pairOfPantsProduct_exchange (c := 1) (hH := hH) (hH' := hH') (a := a) (b := b)
    hper hK hJ
  rw [sub_self] at h
  exact ((exchangeOrbitInf.eq_comp_symm _ _).1 h).symm

variable {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  [Fintype (ω.periodicOrbitsIn (H inf) B)] [Fintype (ω.periodicOrbitsIn (exchangeEndData H inf) B)]

/-- **The Leibniz rule is invariant under the exchange.** If `K(w) = -K'(1 - w)` and
`J(w) = J'(1 - w)`, the product `m_c` for `(K, J)` satisfies the Leibniz rule
`∂ m_c(a, b) = m_c(∂a, b) + m_c(a, ∂b)`, for the mod-two Floer differentials of the end data
`(H_r, J_r)`, exactly when `m_{1 - c}` for `(K', J')` does, for those of the exchanged end data. -/
theorem forall_floerMatrix_mulVec_pairOfPantsProduct_exchange_iff (hper : Periodic (H inf) 1)
    (hK : ∀ w, w ≠ 0 → w ≠ 1 → ∀ y, K w y = -K' (1 - w) y)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, EqOn (J z) (J' ((1, 0) - z)) B) :
    (∀ a b, ω.floerMatrix (Je inf) B (hH inf) *ᵥ ω.pairOfPantsProduct K J c B hH a b =
      ω.pairOfPantsProduct K J c B hH (ω.floerMatrix (Je zero) B (hH zero) *ᵥ a) b +
        ω.pairOfPantsProduct K J c B hH a (ω.floerMatrix (Je one) B (hH one) *ᵥ b)) ↔
    ∀ b a, ω.floerMatrix (exchangeEndData Je inf) B (hH' inf) *ᵥ
        ω.pairOfPantsProduct K' J' (1 - c) B hH' b a =
      ω.pairOfPantsProduct K' J' (1 - c) B hH'
          (ω.floerMatrix (exchangeEndData Je zero) B (hH' zero) *ᵥ b) a +
        ω.pairOfPantsProduct K' J' (1 - c) B hH' b
          (ω.floerMatrix (exchangeEndData Je one) B (hH' one) *ᵥ a) := by
  have key (a : ω.periodicOrbitsIn (H zero) B → ZMod 2)
      (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :=
    pairOfPantsProduct_exchange (c := c) (hH := hH) (hH' := hH') (a := a)
    (b := b) hper hK hJ
  have h₀ := mulVec_comp_equiv_symm_of_apply_eq
    (exchangeOrbitZero (ω := ω) (H := H) (B := B)) exchangeOrbitZero
    (floerMatrix_exchangeOrbitZero (B := B) (Je := Je) (hH := hH zero) (hH' := hH' one))
  have h₁ := mulVec_comp_equiv_symm_of_apply_eq
    (exchangeOrbitOne (ω := ω) (H := H) (B := B)) exchangeOrbitOne
    (floerMatrix_exchangeOrbitOne (B := B) (Je := Je) (hH := hH one) (hH' := hH' zero))
  have hinf := mulVec_comp_equiv_symm_of_apply_eq
    (exchangeOrbitInf (ω := ω) (H := H) (B := B)) exchangeOrbitInf
    (floerMatrix_exchangeOrbitInf (B := B) (Je := Je) (hH := hH inf) (hH' := hH' inf) hper)
  refine ⟨fun h b' a' ↦ ?_, fun h a b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := exchangeOrbitOne.symm.injective.surjective_comp_right b'
    obtain ⟨a, rfl⟩ := exchangeOrbitZero.symm.injective.surjective_comp_right a'
    dsimp only
    rw [h₀, h₁, key, key, key, hinf, h, add_comm, Pi.add_comp]
  · have h' := h (b ∘ exchangeOrbitOne.symm) (a ∘ exchangeOrbitZero.symm)
    rw [h₀, h₁, key, key, key, hinf, add_comm, ← Pi.add_comp] at h'
    exact exchangeOrbitInf.symm.surjective.injective_comp_right h'

end Counts

section Family

/-! ### The end `c = 1` of the input-exchange family -/

variable {H : Puncture → ℝ → V → ℝ} {J₀ : AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {hJe : ∀ q t x, ω.Tames (Je q t x)}
  {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}
  {hH' : ∀ r, ContDiff ℝ 2 (uncurry (exchangeEndData H r))}
  [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]

/-- **The input-exchange family at `c = 1`.** For the member `1` of the input-exchange family of
perturbations and almost complex structures, the product `m_1(a, b)` is the product `m'(b, a)` of
the pair-of-pants data of the exchanged end data `TauCeti.Floer.exchangeEndData`, with its output
rotated by half a period. -/
theorem pairOfPantsProduct_exchangePerturbation_one
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]
    (h₀ : ω.Compatible J₀) (hper : Periodic (H inf) 1) (hJper : Periodic (Je inf) 1)
    (hJe' : ∀ q t x, ω.Tames (exchangeEndData Je q t x))
    (a : ω.periodicOrbitsIn (H zero) B → ZMod 2) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.pairOfPantsProduct (exchangePerturbation H 1)
        (fun z ↦ exchangeAlmostComplex h₀ Je hJe 1 (Complex.equivRealProdCLM.symm z)) 1 B hH a b =
      ω.pairOfPantsProduct (pairOfPantsPerturbation (exchangeEndData H))
        (fun z ↦ pairOfPantsAlmostComplex h₀ (exchangeEndData Je) hJe'
          (Complex.equivRealProdCLM.symm z)) 0 B hH' (b ∘ exchangeOrbitOne.symm)
          (a ∘ exchangeOrbitZero.symm) ∘ exchangeOrbitInf :=
  pairOfPantsProduct_one hper (fun w _ _ ↦ exchangePerturbation_one hper w) fun z _ x _ ↦ by
    rw [exchangeAlmostComplex_one h₀ hJper hJe', Complex.equivRealProdCLM_symm_prodMk_zero_sub,
      Complex.ofReal_one]

end Family

end TauCeti.SymplecticForm
