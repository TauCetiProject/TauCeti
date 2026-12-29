/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Rotation

/-!
# The mod-two product with exchanged inputs

Let `(V, ω)` be a finite-dimensional symplectic vector space. Graded commutativity of the
pair-of-pants product (`TauCeti.SymplecticForm.pairOfPantsProduct`) compares the product `m(a, b)`
with the product `m'(b, a)` of the exchanged inputs. The comparison runs through the input-exchange
family `K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, of data on the pair of pants
`S = ℂ ∖ {0, 1}`, whose output end is the end at `∞` recentred at `c`. This file defines the
mod-two counts of the solutions with output end recentred at `c`, and the bilinear map `m_c` on
chains which they give, and identifies the two ends of the family:

* `m_0` is the pair-of-pants product (`TauCeti.SymplecticForm.exchangePairOfPantsProduct_zero`);
* `m_1` is the pair-of-pants product `m'` of the exchanged data, with its two inputs exchanged,
  and its output rotated by half a period
  (`TauCeti.SymplecticForm.exchangePairOfPantsProduct_one`).

## The exchange

The exchange `σ(w) = 1 - w` of the two input punctures is a holomorphic automorphism of `S`. Let
data `(K, J)` and `(K', J')` on `S` satisfy `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, so that each
is the pullback of the other along `σ`. Then `u ↦ u ∘ σ` exchanges the solutions of their Floer
equations. It carries the end at `0` to the end at `1` and conversely, and the output end
recentred at `c` to the output end recentred at `1 - c`, rotated by half a period
(`TauCeti.Floer.one_zero_sub_exchangeEndChart_inf`). So if `u` converges to the orbits `x`, `y` and
`z` of `H_0`, `H_1` and `H_∞`, then `u ∘ σ` converges to the orbits `y`, `x` and `z(· + 1/2)` of the
exchanged end data `TauCeti.Floer.exchangeEndData H`
(`TauCeti.SymplecticForm.comp_const_sub_mem_exchangePairsOfPants_iff`). The rotated orbit has the
degree of `z`, so `m_c` for `(K, J)` is `m_{1 - c}` for `(K', J')` with exchanged inputs
(`TauCeti.SymplecticForm.exchangePairOfPantsProduct_exchange`). No regularity or compactness is
needed: the counts are equal because the sets of solutions correspond.

The bijections of orbits `TauCeti.SymplecticForm.exchangeOrbitZero`,
`TauCeti.SymplecticForm.exchangeOrbitOne` and `TauCeti.SymplecticForm.exchangeOrbitInf` identify the
mod-two Floer differentials of the end data and of the exchanged end data
(`TauCeti.SymplecticForm.floerMatrix_exchangeOrbitInf` at the output). Hence `m_c` satisfies the
Leibniz rule exactly when `m_{1 - c}` does for the exchanged data
(`TauCeti.SymplecticForm.forall_floerMatrix_mulVec_exchangePairOfPantsProduct_eq_iff`).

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

namespace TauCeti.Floer

/-! ### The ends of the family -/

/-- **The positive end charts with output end recentred at `c`.** On the input ends this is the
positive end chart `φ'_r` (`TauCeti.Floer.positiveEndChart`), and on the output end it is
`ζ ↦ φ'_∞(ζ) + c`. For `0 ≤ c ≤ 1` these are the ends on which the member `c` of the
input-exchange family `TauCeti.Floer.exchangePerturbation` is cylindrical. -/
def exchangeEndChart (c : ℝ) (r : Puncture) (ζ : ℝ × ℝ) : ℝ × ℝ :=
  positiveEndChart r ζ + if r = inf then (c, 0) else 0

/-- On the output end, the recentred chart is `ζ ↦ φ'_∞(ζ) + c`. -/
theorem exchangeEndChart_inf (c : ℝ) (ζ : ℝ × ℝ) :
    exchangeEndChart c inf ζ = positiveEndChart inf ζ + (c, 0) := by
  rw [exchangeEndChart, ite_eq_left rfl]

/-- On an input end, the recentred chart is the positive end chart. -/
theorem exchangeEndChart_of_ne_inf (c : ℝ) {r : Puncture} (hr : r ≠ inf) (ζ : ℝ × ℝ) :
    exchangeEndChart c r ζ = positiveEndChart r ζ := by
  rw [exchangeEndChart, ite_eq_right hr, add_zero]

/-- Recentring at `0` changes nothing. -/
@[simp]
theorem exchangeEndChart_zero (r : Puncture) : exchangeEndChart 0 r = positiveEndChart r := by
  funext ζ
  rw [exchangeEndChart, Prod.mk_zero_zero, ite_self, add_zero]

/-- The recentred charts have period one in the angular coordinate. -/
theorem exchangeEndChart_add_one (c : ℝ) (r : Puncture) (s t : ℝ) :
    exchangeEndChart c r (s, t + 1) = exchangeEndChart c r (s, t) := by
  rw [exchangeEndChart, exchangeEndChart, positiveEndChart_add_one]

/-- The exchange `w ↦ 1 - w` carries the end at `0` to the end at `1`. -/
theorem one_zero_sub_exchangeEndChart_zero (c c' : ℝ) (ζ : ℝ × ℝ) :
    (1, 0) - exchangeEndChart c zero ζ = exchangeEndChart c' one ζ := by
  rw [exchangeEndChart_of_ne_inf c (by decide), exchangeEndChart_of_ne_inf c' (by decide),
    positiveEndChart_of_endSign_eq_one endSign_zero, positiveEndChart_of_endSign_eq_one endSign_one,
    endChart_apply, endChart_apply, ← one_sub_cylindricalEndLift_zero]
  apply Complex.equivRealProdCLM.symm.injective
  simp

/-- The exchange `w ↦ 1 - w` carries the end at `1` to the end at `0`. -/
theorem one_zero_sub_exchangeEndChart_one (c c' : ℝ) (ζ : ℝ × ℝ) :
    (1, 0) - exchangeEndChart c one ζ = exchangeEndChart c' zero ζ := by
  rw [← one_zero_sub_exchangeEndChart_zero c', sub_sub_cancel]

/-- The exchange `w ↦ 1 - w` carries the output end recentred at `c` to the output end recentred at
`1 - c`, rotated by half a period. -/
theorem one_zero_sub_exchangeEndChart_inf (c s t : ℝ) :
    (1, 0) - exchangeEndChart c inf (s, t) = exchangeEndChart (1 - c) inf (s, t + 1 / 2) := by
  rw [exchangeEndChart_inf, exchangeEndChart_inf, positiveEndChart_inf_add_half]
  ext <;> simp
  ring

end TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K K' : ℂ → V → ℂ →L[ℝ] ℝ} {H H' : Puncture → ℝ → V → ℝ}
  {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {c : ℝ} {B : Set V}

/-! ### Solutions with recentred output end -/

variable (ω K J c) in
/-- **Floer pairs of pants with output end recentred at `c`.** For one-periodic orbits `x_r` in `B`
of the end Hamiltonians `H_r`, this is the set of finite-energy solutions `u` on `S = ℂ ∖ {0, 1}` of
the Floer equation `(du - X_K)^{0,1} = 0`, with values in `B`, which converge to `x_r` along every
end `r`, uniformly and in action. The ends are read in the charts
`TauCeti.Floer.exchangeEndChart c`, whose output end is recentred at `c`. For `c = 0` this is
`TauCeti.SymplecticForm.floerPairsOfPantsWithEnds`
(`TauCeti.SymplecticForm.exchangePairsOfPants_zero`). -/
def exchangePairsOfPants (x : ∀ r, ω.periodicOrbitsIn (H r) B) : Set (ℝ × ℝ → V) :=
  {u | ContDiffOn ℝ 1 u thricePuncturedSphereReal ∧ MapsTo u thricePuncturedSphereReal B ∧
    (∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤ ∧
    ∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
        fun t ↦ u (exchangeEndChart c r (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) fun t ↦ (x r).val (r.endSign * t))) ∧
      TendstoUniformly (fun s t ↦ u (exchangeEndChart c r (s, t)))
        (fun t ↦ (x r).val (r.endSign * t)) atTop}

/-- Membership in the set of Floer pairs of pants with output end recentred at `c`. -/
theorem mem_exchangePairsOfPants {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → V} :
    u ∈ ω.exchangePairsOfPants K J c x ↔
    ContDiffOn ℝ 1 u thricePuncturedSphereReal ∧ MapsTo u thricePuncturedSphereReal B ∧
    (∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤ ∧
    ∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
        fun t ↦ u (exchangeEndChart c r (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) fun t ↦ (x r).val (r.endSign * t))) ∧
      TendstoUniformly (fun s t ↦ u (exchangeEndChart c r (s, t)))
        (fun t ↦ (x r).val (r.endSign * t)) atTop :=
  Iff.rfl

/-- With output end recentred at `0`, the solutions are the Floer pairs of pants with prescribed
ends. -/
@[simp]
theorem exchangePairsOfPants_zero (x : ∀ r, ω.periodicOrbitsIn (H r) B) :
    ω.exchangePairsOfPants K J 0 x = ω.floerPairsOfPantsWithEnds K J x := by
  ext u
  simp only [mem_exchangePairsOfPants, mem_floerPairsOfPantsWithEnds, mem_floerPairsOfPants,
    exchangeEndChart_zero, Function.comp_apply, exists_and_left, exists_and_right, forall_and,
    and_assoc, and_congr_right_iff]
  intro _ _ _
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ⟨_, (ENNReal.ofReal_toReal h).ge⟩, fun ⟨E, hE⟩ ↦ ?_⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE

/-- The exchange carries every end `r` to an end `r'`, up to a rotation by some `a`; the end
Hamiltonians and the orbits correspond under the same rotation. -/
private theorem exists_end_comp_exchange {c c' : ℝ} (hc : c + c' = 1)
    (h₀ : H' zero = H one) (h₁ : H' one = H zero) (hinf : ∀ t, H' inf t = H inf (t + 1 / 2))
    (hH : Periodic (H inf) 1) {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    {x' : ∀ r, ω.periodicOrbitsIn (H' r) B} (hx₀ : (x' zero).val = (x one).val)
    (hx₁ : (x' one).val = (x zero).val) (hxinf : ∀ t, (x' inf).val t = (x inf).val (t + 1 / 2))
    (r : Puncture) : ∃ r' a, (∀ s t, (1, 0) - exchangeEndChart c' r (s, t) =
        exchangeEndChart c r' (s, t + a)) ∧
      (∀ t, positiveEndHamiltonian H' r t = positiveEndHamiltonian H r' (t + a)) ∧
      ∀ t, (x' r).val (r.endSign * t) = (x r').val (r'.endSign * (t + a)) := by
  cases r
  · refine ⟨one, 0, fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [one_zero_sub_exchangeEndChart_zero _ c, add_zero]
    · rw [positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero,
        positiveEndHamiltonian_of_endSign_eq_one _ endSign_one, h₀, add_zero]
    · rw [hx₀, endSign_zero, endSign_one, add_zero]
  · refine ⟨zero, 0, fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [one_zero_sub_exchangeEndChart_one _ c, add_zero]
    · rw [positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero,
        positiveEndHamiltonian_of_endSign_eq_one _ endSign_one, h₁, add_zero]
    · rw [hx₁, endSign_zero, endSign_one, add_zero]
  · refine ⟨inf, 1 / 2, fun s t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [one_zero_sub_exchangeEndChart_inf, ← hc, add_sub_cancel_right]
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
private theorem comp_const_sub_mem_exchangePairsOfPants {c c' : ℝ} (hc : c + c' = 1)
    (h₀ : H' zero = H one) (h₁ : H' one = H zero) (hinf : ∀ t, H' inf t = H inf (t + 1 / 2))
    (hH : ∀ r, Periodic (H r) 1) (hK : ∀ w y, K' w y = -K (1 - w) y)
    (hJ : ∀ z, J' z = J ((1, 0) - z)) {x : ∀ r, ω.periodicOrbitsIn (H r) B}
    {x' : ∀ r, ω.periodicOrbitsIn (H' r) B} (hx₀ : (x' zero).val = (x one).val)
    (hx₁ : (x' one).val = (x zero).val) (hxinf : ∀ t, (x' inf).val t = (x inf).val (t + 1 / 2))
    {u : ℝ × ℝ → V} (hu : u ∈ ω.exchangePairsOfPants K J c x) :
    (fun z ↦ u ((1, 0) - z)) ∈ ω.exchangePairsOfPants K' J' c' x' := by
  obtain ⟨hu₁, huB, hueq, huE, huend⟩ := mem_exchangePairsOfPants.1 hu
  have hS {z : ℝ × ℝ} : (1, 0) - z ∈ thricePuncturedSphereReal ↔ z ∈ thricePuncturedSphereReal :=
    const_sub_mem_thricePuncturedSphereReal_iff z
  have hKv (v : ℂ) (w : ℝ × ℝ) (y : V) : K' (Complex.equivRealProdCLM.symm w) y v =
      -K (Complex.equivRealProdCLM.symm ((1, 0) - w)) y v := by
    rw [hK, Complex.equivRealProdCLM_symm_prodMk_zero_sub, Complex.ofReal_one, neg_apply]
  refine mem_exchangePairsOfPants.2 ⟨hu₁.comp (contDiff_const.sub contDiff_id).contDiffOn
    fun z ↦ hS.2, fun z hz ↦ huB (hS.2 hz), fun z hz ↦ ?_, ?_, fun r ↦ ?_⟩
  · rw [hJ]
    exact (ω.isComplexLinearMap_perturbedFDeriv_comp_const_sub_iff u (1, 0) z _
      (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (hKv 1)
      (hKv Complex.I)).2 (hueq _ (hS.2 hz))
  · have h := ω.setLIntegral_floerEnergyDensity_comp_const_sub u (1, 0) thricePuncturedSphereReal
      (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (hKv 1) (hKv Complex.I)
    rw [show (fun w : ℝ × ℝ ↦ (1, 0) - w) ⁻¹' thricePuncturedSphereReal =
      thricePuncturedSphereReal from Set.ext fun _ ↦ hS] at h
    exact h.trans_ne huE
  · obtain ⟨r', a, hchart, hHr, hxr⟩ := exists_end_comp_exchange hc h₀ h₁ hinf (hH inf) hx₀ hx₁
      hxinf r
    obtain ⟨hact, hunif⟩ := huend r'
    simp only [hchart, hxr, funext hHr]
    have hper := periodic_positiveEndHamiltonian (hH r')
    rw [ω.hamiltonianAction_comp_add_right (x := fun t ↦ (x r').val (r'.endSign * t)) hper
      (periodic_comp_endSign_mul (periodicOrbitsIn.periodic (x r')))]
    refine ⟨hact.congr fun s ↦ (ω.hamiltonianAction_comp_add_right
      (x := fun t ↦ u (exchangeEndChart c r' (s, t))) hper
      (fun t ↦ congrArg u (exchangeEndChart_add_one c r' s t)) a).symm, ?_⟩
    simpa [Function.comp_def] using hunif.comp (· + a)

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

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}
  {hH' : ∀ r, ContDiff ℝ 2 (uncurry (exchangeEndData H r))}

private theorem floerDegree_congr {G G' : ℝ → V → ℝ} (hG : ContDiff ℝ 2 (uncurry G))
    (hG' : ContDiff ℝ 2 (uncurry G')) (h : G = G') {x : ω.periodicOrbitsIn G B}
    {x' : ω.periodicOrbitsIn G' B} (hx : x.val = x'.val) :
    floerDegree hG x = floerDegree hG' x' := by
  subst h
  rw [Subtype.ext hx]

/-- The orbits of `H_0` keep their degree at the exchanged end `1`. -/
theorem floerDegree_exchangeOrbitZero (x : ω.periodicOrbitsIn (H zero) B) :
    floerDegree (hH' one) (exchangeOrbitZero x) = floerDegree (hH zero) x :=
  floerDegree_congr _ _ (exchangeEndData_one H) (coe_exchangeOrbitZero x)

/-- The orbits of `H_1` keep their degree at the exchanged end `0`. -/
theorem floerDegree_exchangeOrbitOne (y : ω.periodicOrbitsIn (H one) B) :
    floerDegree (hH' zero) (exchangeOrbitOne y) = floerDegree (hH one) y :=
  floerDegree_congr _ _ (exchangeEndData_zero H) (coe_exchangeOrbitOne y)

/-- The rotation of the output orbits by half a period preserves the degree. -/
theorem floerDegree_exchangeOrbitInf (hper : Periodic (H inf) 1)
    (z : ω.periodicOrbitsIn (H inf) B) :
    floerDegree (hH' inf) (exchangeOrbitInf z) = floerDegree (hH inf) z :=
  (floerDegree_congr _ _ (exchangeEndData_inf H)
    ((coe_exchangeOrbitInf z).trans (periodicOrbitsIn.coe_rotate (1 / 2) z).symm)).trans
    (floerDegree_rotate (hH inf) hper (1 / 2) z)

variable {Je : Puncture → ℝ → V → AlmostComplexStructure V}

private theorem floerMatrix_congr {G G' : ℝ → V → ℝ} {I I' : ℝ → V → AlmostComplexStructure V}
    (hG : ContDiff ℝ 2 (uncurry G)) (hG' : ContDiff ℝ 2 (uncurry G')) (h : G = G') (hI : I = I')
    {x y : ω.periodicOrbitsIn G B} {x' y' : ω.periodicOrbitsIn G' B} (hx : x.val = x'.val)
    (hy : y.val = y'.val) : ω.floerMatrix I B hG x y = ω.floerMatrix I' B hG' x' y' := by
  subst h hI
  rw [Subtype.ext hx, Subtype.ext hy]

/-- The mod-two Floer differential of the exchanged end data at the end `1` is that of the end data
at `0`. -/
theorem floerMatrix_exchangeOrbitZero (x x' : ω.periodicOrbitsIn (H zero) B) :
    ω.floerMatrix (exchangeEndData Je one) B (hH' one) (exchangeOrbitZero x)
      (exchangeOrbitZero x') = ω.floerMatrix (Je zero) B (hH zero) x x' :=
  floerMatrix_congr _ _ (exchangeEndData_one H) (exchangeEndData_one Je)
    (coe_exchangeOrbitZero x) (coe_exchangeOrbitZero x')

/-- The mod-two Floer differential of the exchanged end data at the end `0` is that of the end data
at `1`. -/
theorem floerMatrix_exchangeOrbitOne (y y' : ω.periodicOrbitsIn (H one) B) :
    ω.floerMatrix (exchangeEndData Je zero) B (hH' zero) (exchangeOrbitOne y)
      (exchangeOrbitOne y') = ω.floerMatrix (Je one) B (hH one) y y' :=
  floerMatrix_congr _ _ (exchangeEndData_zero H) (exchangeEndData_zero Je)
    (coe_exchangeOrbitOne y) (coe_exchangeOrbitOne y')

/-- The rotation by half a period identifies the mod-two Floer differential of the exchanged output
data with that of the output data. -/
theorem floerMatrix_exchangeOrbitInf (hper : Periodic (H inf) 1)
    (z z' : ω.periodicOrbitsIn (H inf) B) :
    ω.floerMatrix (exchangeEndData Je inf) B (hH' inf) (exchangeOrbitInf z)
      (exchangeOrbitInf z') = ω.floerMatrix (Je inf) B (hH inf) z z' :=
  (floerMatrix_congr _ _ (exchangeEndData_inf H) (exchangeEndData_inf Je)
    ((coe_exchangeOrbitInf z).trans (periodicOrbitsIn.coe_rotate (1 / 2) z).symm)
    ((coe_exchangeOrbitInf z').trans (periodicOrbitsIn.coe_rotate (1 / 2) z').symm)).trans
    (floerMatrix_rotate (hH inf) hper (1 / 2) z z')

end Orbits

section Counts

/-! ### Counts, matrix and product -/

variable {H : Puncture → ℝ → V → ℝ}

variable (ω K J c) in
/-- **The number of Floer pairs of pants with output end recentred at `c`**, in `B`, with inputs `x`
and `y` at the punctures `0` and `1` and output `z`. As for
`TauCeti.SymplecticForm.pairOfPantsCount`, they are counted as maps on `S = ℂ ∖ {0, 1}`, and the
number is `Set.ncard`, which is zero for an infinite set. -/
def exchangePairOfPantsCount (x : ω.periodicOrbitsIn (H zero) B) (y : ω.periodicOrbitsIn (H one) B)
    (z : ω.periodicOrbitsIn (H inf) B) : ℕ :=
  (thricePuncturedSphereReal.domRestrict '' ω.exchangePairsOfPants K J c
    (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard

variable {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

/-- The number of solutions with output end recentred at `c`, as the cardinality of the set of their
restrictions to `S`. -/
theorem exchangePairOfPantsCount_def : ω.exchangePairOfPantsCount K J c x y z =
    (thricePuncturedSphereReal.domRestrict '' ω.exchangePairsOfPants K J c
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard :=
  (rfl)

/-- With output end recentred at `0`, the count is that of the pair-of-pants product. -/
@[simp]
theorem exchangePairOfPantsCount_zero :
    ω.exchangePairOfPantsCount K J 0 x y z = ω.pairOfPantsCount K J x y z := by
  rw [exchangePairOfPantsCount_def, exchangePairsOfPants_zero, pairOfPantsCount_def]

/-- **The exchange of the inputs is a bijection on solutions.** Let `H_r` have period one, and let
`K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`. Then `u` is a solution for `(K, J)` with inputs `x` and
`y`, output `z` and output end recentred at `c` exactly when `w ↦ u(1 - w)` is a solution for
`(K', J')` with inputs `y` and `x`, output `z(· + 1/2)` and output end recentred at `1 - c`. -/
theorem comp_const_sub_mem_exchangePairsOfPants_iff (hH : ∀ r, Periodic (H r) 1)
    (hK : ∀ w y, K w y = -K' (1 - w) y) (hJ : ∀ z, J z = J' ((1, 0) - z)) {u : ℝ × ℝ → V} :
    (fun p ↦ u ((1, 0) - p)) ∈ ω.exchangePairsOfPants K' J' (1 - c)
        (Puncture.rec (exchangeOrbitOne y) (exchangeOrbitZero x) (exchangeOrbitInf z) :
          ∀ r, ω.periodicOrbitsIn (exchangeEndData H r) B) ↔
      u ∈ ω.exchangePairsOfPants K J c
        (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) := by
  have hK' (w : ℂ) (y : V) : K' w y = -K (1 - w) y := by rw [hK, sub_sub_cancel, neg_neg]
  have hJ' (z : ℝ × ℝ) : J' z = J ((1, 0) - z) := by rw [hJ, sub_sub_cancel]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := comp_const_sub_mem_exchangePairsOfPants (sub_add_cancel 1 c)
      (exchangeEndData_one H).symm (exchangeEndData_zero H).symm (H' := H)
      (fun t ↦ by
        simp only [exchangeEndData_inf]
        rw [add_assoc, add_halves, hH inf]) (periodic_exchangeEndData hH) hK hJ
      (x' := (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)) (coe_exchangeOrbitZero x).symm
      (coe_exchangeOrbitOne y).symm (fun t ↦ by
        simp only [coe_exchangeOrbitInf]
        rw [add_assoc, add_halves, periodicOrbitsIn.periodic z]) h
    simpa only [sub_sub_cancel] using h'
  · exact comp_const_sub_mem_exchangePairsOfPants (add_sub_cancel c 1) (exchangeEndData_zero H)
      (exchangeEndData_one H) (fun t ↦ by rw [exchangeEndData_inf]) hH hK' hJ'
      (coe_exchangeOrbitOne y) (coe_exchangeOrbitZero x)
      (fun t ↦ congrFun (coe_exchangeOrbitInf z) t) h

/-- **The exchange preserves the counts.** If `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, the number
of solutions for `(K, J)` with inputs `x` and `y`, output `z` and output end recentred at `c` is the
number of solutions for `(K', J')` with exchanged inputs, rotated output and output end recentred at
`1 - c`. -/
theorem exchangePairOfPantsCount_exchange (hH : ∀ r, Periodic (H r) 1)
    (hK : ∀ w y, K w y = -K' (1 - w) y) (hJ : ∀ z, J z = J' ((1, 0) - z)) :
    ω.exchangePairOfPantsCount K' J' (1 - c) (exchangeOrbitOne y) (exchangeOrbitZero x)
      (exchangeOrbitInf z) = ω.exchangePairOfPantsCount K J c x y z := by
  -- The exchange as an involution of `S`.
  let σ : thricePuncturedSphereReal → thricePuncturedSphereReal := fun p ↦
    ⟨(1, 0) - p.val, (const_sub_mem_thricePuncturedSphereReal_iff p.val).2 p.property⟩
  have hσ : Involutive σ := fun p ↦ Subtype.ext (sub_sub_cancel _ _)
  rw [exchangePairOfPantsCount_def, exchangePairOfPantsCount_def,
    ← ncard_image_of_injective _ hσ.surjective.injective_comp_right, image_image]
  congr 1
  ext f
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun p ↦ u ((1, 0) - p), (comp_const_sub_mem_exchangePairsOfPants_iff hH hK hJ).1
      (by simpa only [sub_sub_cancel] using hu), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (comp_const_sub_mem_exchangePairsOfPants_iff hH hK hJ).2 hu,
      funext fun p ↦ congrArg u (sub_sub_cancel ((1, 0) : ℝ × ℝ) p.val)⟩

variable (ω K J c) in
/-- **The matrix of the product with output end recentred at `c`.** The entry at `(z, (x, y))` is
the number modulo two of solutions in `B` with inputs `x` and `y`, output `z` and output end
recentred at `c` if `deg x + deg y = deg z + n`, for `2n` the dimension of `V`, and zero
otherwise. -/
def exchangePairOfPantsMatrix (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))) :
    Matrix (ω.periodicOrbitsIn (H inf) B)
      (ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B) (ZMod 2) :=
  Matrix.of fun z p ↦ if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 =
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) then
    (ω.exchangePairOfPantsCount K J c p.1 p.2 z : ZMod 2) else 0

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}
  {hH' : ∀ r, ContDiff ℝ 2 (uncurry (exchangeEndData H r))}

/-- The entry of the matrix at `(z, (x, y))`, for orbits of any degrees. -/
theorem exchangePairOfPantsMatrix_apply
    {p : ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B} :
    ω.exchangePairOfPantsMatrix K J c hH z p =
      if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 =
        floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) then
      (ω.exchangePairOfPantsCount K J c p.1 p.2 z : ZMod 2) else 0 :=
  (rfl)

/-- With output end recentred at `0`, the matrix is that of the pair-of-pants product. -/
@[simp]
theorem exchangePairOfPantsMatrix_zero :
    (ω.exchangePairOfPantsMatrix K J 0 hH : Matrix (ω.periodicOrbitsIn (H inf) B) _ _) =
      ω.pairOfPantsMatrix K J hH := by
  ext z p
  rw [exchangePairOfPantsMatrix_apply, pairOfPantsMatrix_apply, exchangePairOfPantsCount_zero]

/-- **The exchange of the inputs on matrices.** If `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, the
entry at `(z, (x, y))` for `(K, J)` and `c` is the entry at `(z(· + 1/2), (y, x))` for `(K', J')`
and `1 - c`. -/
theorem exchangePairOfPantsMatrix_exchange (hper : ∀ r, Periodic (H r) 1)
    (hK : ∀ w y, K w y = -K' (1 - w) y) (hJ : ∀ z, J z = J' ((1, 0) - z)) :
    ω.exchangePairOfPantsMatrix K' J' (1 - c) hH' (exchangeOrbitInf z)
        (exchangeOrbitOne y, exchangeOrbitZero x) =
      ω.exchangePairOfPantsMatrix K J c hH z (x, y) := by
  rw [exchangePairOfPantsMatrix_apply, exchangePairOfPantsMatrix_apply,
    exchangePairOfPantsCount_exchange hper hK hJ]
  simp only [floerDegree_exchangeOrbitZero (hH := hH), floerDegree_exchangeOrbitOne (hH := hH),
    floerDegree_exchangeOrbitInf (hH := hH) (hper inf), add_comm]

variable [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]

variable (ω K J c B hH) in
/-- **The mod-two product with output end recentred at `c`**, the bilinear map which takes chains
`a` and `b` on the one-periodic orbits in `B` of `H_0` and `H_1` to a chain on those of `H_∞`, with
the matrix `TauCeti.SymplecticForm.exchangePairOfPantsMatrix`. -/
def exchangePairOfPantsProduct : (ω.periodicOrbitsIn (H zero) B → ZMod 2) →ₗ[ZMod 2]
    (ω.periodicOrbitsIn (H one) B → ZMod 2) →ₗ[ZMod 2] ω.periodicOrbitsIn (H inf) B → ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun a b ↦ ω.exchangePairOfPantsMatrix K J c hH *ᵥ fun p ↦ a p.1 * b p.2)
    (fun a a' b ↦ by simp only [Pi.add_apply, add_mul, ← mulVec_add]; rfl)
    (fun c a b ↦ by simp only [Pi.smul_apply, smul_mul_assoc, ← mulVec_smul]; rfl)
    (fun a b b' ↦ by simp only [Pi.add_apply, mul_add, ← mulVec_add]; rfl)
    (fun c a b ↦ by simp only [Pi.smul_apply, mul_smul_comm, ← mulVec_smul]; rfl)

variable {a : ω.periodicOrbitsIn (H zero) B → ZMod 2} {b : ω.periodicOrbitsIn (H one) B → ZMod 2}

/-- The product of two chains is the matrix applied to their tensor product. -/
theorem exchangePairOfPantsProduct_apply : ω.exchangePairOfPantsProduct K J c B hH a b =
    ω.exchangePairOfPantsMatrix K J c hH *ᵥ fun p ↦ a p.1 * b p.2 :=
  (rfl)

/-- **The start of the family.** With output end recentred at `0`, the product is the pair-of-pants
product. -/
@[simp]
theorem exchangePairOfPantsProduct_zero :
    ω.exchangePairOfPantsProduct K J 0 B hH = ω.pairOfPantsProduct K J B hH := by
  refine LinearMap.ext₂ fun a b ↦ ?_
  rw [exchangePairOfPantsProduct_apply, exchangePairOfPantsMatrix_zero, pairOfPantsProduct_apply]

variable [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
  [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]

/-- **The exchange of the inputs on products.** If `K(w) = -K'(1 - w)` and `J(w) = J'(1 - w)`, then
`m_c(a, b)` for `(K, J)` is `m_{1 - c}(b, a)` for `(K', J')`, where the chains are carried to the
orbits of the exchanged end data by the bijections `TauCeti.SymplecticForm.exchangeOrbitZero`,
`TauCeti.SymplecticForm.exchangeOrbitOne` and `TauCeti.SymplecticForm.exchangeOrbitInf`. -/
theorem exchangePairOfPantsProduct_exchange (hper : ∀ r, Periodic (H r) 1)
    (hK : ∀ w y, K w y = -K' (1 - w) y) (hJ : ∀ z, J z = J' ((1, 0) - z)) :
    ω.exchangePairOfPantsProduct K' J' (1 - c) B hH' (b ∘ exchangeOrbitOne.symm)
        (a ∘ exchangeOrbitZero.symm) =
      ω.exchangePairOfPantsProduct K J c B hH a b ∘ exchangeOrbitInf.symm := by
  funext z'
  obtain ⟨z, rfl⟩ := exchangeOrbitInf.surjective z'
  rw [Function.comp_apply, Equiv.symm_apply_apply, exchangePairOfPantsProduct_apply,
    exchangePairOfPantsProduct_apply, mulVec, mulVec, dotProduct, dotProduct]
  refine (Fintype.sum_equiv ((Equiv.prodComm _ _).trans
    (exchangeOrbitOne.prodCongr exchangeOrbitZero)) _ _ fun p ↦ ?_).symm
  simp only [Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map,
    Prod.fst_swap, Prod.snd_swap, Function.comp_apply, Equiv.symm_apply_apply]
  rw [exchangePairOfPantsMatrix_exchange (hH := hH) hper hK hJ, mul_comm (a p.1)]

/-- **The end of the family is the product with exchanged inputs.** If `K(w) = -K'(1 - w)` and
`J(w) = J'(1 - w)`, then the product `m_1(a, b)` for `(K, J)`, with output end recentred at `1`, is
the pair-of-pants product `m'(b, a)` for `(K', J')`, with its output rotated by half a period. -/
theorem exchangePairOfPantsProduct_one (hper : ∀ r, Periodic (H r) 1)
    (hK : ∀ w y, K w y = -K' (1 - w) y) (hJ : ∀ z, J z = J' ((1, 0) - z)) :
    ω.exchangePairOfPantsProduct K J 1 B hH a b =
      ω.pairOfPantsProduct K' J' B hH' (b ∘ exchangeOrbitOne.symm) (a ∘ exchangeOrbitZero.symm) ∘
        exchangeOrbitInf := by
  have h := exchangePairOfPantsProduct_exchange (c := 1) (hH := hH) (hH' := hH') (a := a) (b := b)
    hper hK hJ
  rw [sub_self, exchangePairOfPantsProduct_zero] at h
  rw [h, comp_assoc, Equiv.symm_comp_self, comp_id]

variable {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  [Fintype (ω.periodicOrbitsIn (H inf) B)] [Fintype (ω.periodicOrbitsIn (exchangeEndData H inf) B)]

private theorem mulVec_comp_symm {m n R : Type*} [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring R] {M : Matrix m m R} {N : Matrix n n R} (e : m ≃ n)
    (h : ∀ i j, N (e i) (e j) = M i j) (v : m → R) : N *ᵥ (v ∘ e.symm) = (M *ᵥ v) ∘ e.symm := by
  rw [show N = M.submatrix e.symm e.symm from Matrix.ext fun i j ↦ by simp [← h],
    submatrix_mulVec_equiv, Equiv.symm_symm, comp_assoc, Equiv.symm_comp_self, comp_id]

/-- **The Leibniz rule is invariant under the exchange.** If `K(w) = -K'(1 - w)` and
`J(w) = J'(1 - w)`, the product `m_c` for `(K, J)` satisfies the Leibniz rule
`∂ m_c(a, b) = m_c(∂a, b) + m_c(a, ∂b)`, for the mod-two Floer differentials of the end data
`(H_r, J_r)`, exactly when `m_{1 - c}` for `(K', J')` does, for those of the exchanged end data. -/
theorem forall_floerMatrix_mulVec_exchangePairOfPantsProduct_eq_iff (hper : ∀ r, Periodic (H r) 1)
    (hK : ∀ w y, K w y = -K' (1 - w) y) (hJ : ∀ z, J z = J' ((1, 0) - z)) :
    (∀ a b, ω.floerMatrix (Je inf) B (hH inf) *ᵥ ω.exchangePairOfPantsProduct K J c B hH a b =
      ω.exchangePairOfPantsProduct K J c B hH (ω.floerMatrix (Je zero) B (hH zero) *ᵥ a) b +
        ω.exchangePairOfPantsProduct K J c B hH a (ω.floerMatrix (Je one) B (hH one) *ᵥ b)) ↔
    ∀ b a, ω.floerMatrix (exchangeEndData Je inf) B (hH' inf) *ᵥ
        ω.exchangePairOfPantsProduct K' J' (1 - c) B hH' b a =
      ω.exchangePairOfPantsProduct K' J' (1 - c) B hH'
          (ω.floerMatrix (exchangeEndData Je zero) B (hH' zero) *ᵥ b) a +
        ω.exchangePairOfPantsProduct K' J' (1 - c) B hH' b
          (ω.floerMatrix (exchangeEndData Je one) B (hH' one) *ᵥ a) := by
  have key (a : ω.periodicOrbitsIn (H zero) B → ZMod 2)
      (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :=
    exchangePairOfPantsProduct_exchange (c := c) (hH := hH) (hH' := hH') (a := a)
    (b := b) hper hK hJ
  have h₀ := mulVec_comp_symm (exchangeOrbitZero (ω := ω) (H := H) (B := B))
    (floerMatrix_exchangeOrbitZero (B := B) (Je := Je) (hH := hH) (hH' := hH'))
  have h₁ := mulVec_comp_symm (exchangeOrbitOne (ω := ω) (H := H) (B := B))
    (floerMatrix_exchangeOrbitOne (B := B) (Je := Je) (hH := hH) (hH' := hH'))
  have hinf := mulVec_comp_symm (exchangeOrbitInf (ω := ω) (H := H) (B := B))
    (floerMatrix_exchangeOrbitInf (B := B) (Je := Je) (hH := hH) (hH' := hH') (hper inf))
  refine ⟨fun h b' a' ↦ ?_, fun h a b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ : ∃ b, b ∘ exchangeOrbitOne.symm = b' :=
      ⟨b' ∘ exchangeOrbitOne, by rw [comp_assoc, Equiv.self_comp_symm, comp_id]⟩
    obtain ⟨a, rfl⟩ : ∃ a, a ∘ exchangeOrbitZero.symm = a' :=
      ⟨a' ∘ exchangeOrbitZero, by rw [comp_assoc, Equiv.self_comp_symm, comp_id]⟩
    rw [h₀, h₁, key, key, key, hinf, h, add_comm, Pi.add_comp]
  · have h' := h (b ∘ exchangeOrbitOne.symm) (a ∘ exchangeOrbitZero.symm)
    rw [h₀, h₁, key, key, key, hinf, add_comm, ← Pi.add_comp] at h'
    exact exchangeOrbitInf.symm.surjective.injective_comp_right h'

end Counts

section Family

/-! ### The ends of the input-exchange family -/

variable {H : Puncture → ℝ → V → ℝ} {J₀ : AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {hJe : ∀ q t x, ω.Tames (Je q t x)}
  {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}
  {hH' : ∀ r, ContDiff ℝ 2 (uncurry (exchangeEndData H r))}
  [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]

/-- **The input-exchange family at `c = 0`.** For the member `0` of the input-exchange family of
perturbations and almost complex structures, the product `m_0` is the pair-of-pants product of the
end data `(H_r, J_r)`. -/
theorem exchangePairOfPantsProduct_exchangePerturbation_zero (h₀ : ω.Compatible J₀) :
    ω.exchangePairOfPantsProduct (exchangePerturbation H 0)
        (fun z ↦ exchangeAlmostComplex h₀ Je hJe 0 (Complex.equivRealProdCLM.symm z)) 0 B hH =
      ω.pairOfPantsProduct (pairOfPantsPerturbation H)
        (fun z ↦ pairOfPantsAlmostComplex h₀ Je hJe (Complex.equivRealProdCLM.symm z)) B hH := by
  rw [exchangePairOfPantsProduct_zero, exchangePerturbation_zero, exchangeAlmostComplex_zero]

/-- **The input-exchange family at `c = 1`.** For the member `1` of the input-exchange family of
perturbations and almost complex structures, the product `m_1(a, b)` is the product `m'(b, a)` of
the pair-of-pants data of the exchanged end data `TauCeti.Floer.exchangeEndData`, with its output
rotated by half a period. -/
theorem exchangePairOfPantsProduct_exchangePerturbation_one
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]
    (h₀ : ω.Compatible J₀) (hper : ∀ r, Periodic (H r) 1) (hJper : Periodic (Je inf) 1)
    (hJe' : ∀ q t x, ω.Tames (exchangeEndData Je q t x))
    (a : ω.periodicOrbitsIn (H zero) B → ZMod 2) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.exchangePairOfPantsProduct (exchangePerturbation H 1)
        (fun z ↦ exchangeAlmostComplex h₀ Je hJe 1 (Complex.equivRealProdCLM.symm z)) 1 B hH a b =
      ω.pairOfPantsProduct (pairOfPantsPerturbation (exchangeEndData H))
        (fun z ↦ pairOfPantsAlmostComplex h₀ (exchangeEndData Je) hJe'
          (Complex.equivRealProdCLM.symm z)) B hH' (b ∘ exchangeOrbitOne.symm)
          (a ∘ exchangeOrbitZero.symm) ∘ exchangeOrbitInf :=
  exchangePairOfPantsProduct_one hper (exchangePerturbation_one (hper inf)) fun z ↦
    funext fun x ↦ by
      rw [exchangeAlmostComplex_one h₀ hJper hJe', Complex.equivRealProdCLM_symm_prodMk_zero_sub,
        Complex.ofReal_one]

end Family

end TauCeti.SymplecticForm
