/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Rotation
import TauCeti.Geometry.Symplectic.Floer.Action
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection

/-!
# The two ends of the input-exchange family are the product and the exchanged product

Graded commutativity of the pair-of-pants product compares the product of `a` and `b` with the
product of `b` and `a`. The exchange `σ(w) = 1 - w` of the two inputs of `S = ℂ ∖ {0, 1}` carries
solutions `u` of the Floer equation for a datum `(K, J)` to solutions `u ∘ σ` for the pulled-back
datum, which is `K^σ(w) = -K(1 - w)` and `J^σ(z) = J(σ(z))`. But `σ` moves the output end: it
carries the end chart `φ'_∞`, centred at `0`, to an end chart centred at `1` and rotated by half a
period.
So the comparison runs through a family of data whose output end is centred at a real number `c`,
the input-exchange family `TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`.

The mod-two operation of a datum on `S` with values in a symplectic vector space `(V, ω)` whose
output end is centred at `c` counts the solutions with the ends read in the charts
`TauCeti.Floer.recenteredEndChart c`, which are `φ'_0`, `φ'_1` and `c + φ'_∞`: its solutions, counts
and matrix are `TauCeti.SymplecticForm.floerPairsOfPantsWithEnds`,
`TauCeti.SymplecticForm.pairOfPantsCount` and `TauCeti.SymplecticForm.pairOfPantsMatrix` for these
charts. This file computes it at `c = 0` and at `c = 1`.

* **The end `c = 0`.** Centred at `0` the charts are the positive end charts
  (`TauCeti.Floer.recenteredEndChart_zero`), so the operation is the pair-of-pants product.
* **The end `c = 1`.** `u ↦ u ∘ σ` is a bijection from the pairs of pants of `(K, J)`, for the end
  Hamiltonians `H_1`, `H_0` and `H_∞(t + 1/2)`, to the solutions of `(K^σ, J^σ)` with output end
  centred at `1`, for the end Hamiltonians `H_0`, `H_1` and `H_∞`
  (`TauCeti.SymplecticForm.comp_one_sub_mem_floerPairsOfPantsWithEnds_recenteredEndChart_one_iff`).
  So the operation of `(K^σ, J^σ)` sends `a ⊗ b` to the product of `b` and `a` for `(K, J)`, up to
  the rotation of the output orbits by half a period
  (`TauCeti.SymplecticForm.pairOfPantsProduct_exchangeEndData_apply`). For the input-exchange family
  this is
  `TauCeti.SymplecticForm.pairOfPantsProduct_pairOfPantsPerturbation_exchangeEndData_apply`.
* **The output complex.** The rotation of the output orbits by half a period carries the matrix of
  the Floer differential of `H_∞` to that of `H_∞(t + 1/2)`
  (`TauCeti.SymplecticForm.floerMatrix_submatrix_exchangeOrbitInf`). So it is an isomorphism of the
  two complexes. That it induces the continuation isomorphism on homology is not proved here.

The identities at `c = 1` assume only that `H_∞` has period one in time. The solutions are matched
one by one, so neither regularity nor an a priori bound on the solutions is assumed. No chain
homotopy between the two ends of the family is constructed here, so commutativity of the product on
homology is not proved.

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
  {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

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
      floerDegree (hH one) y := by
  rw [floerDegree_def, floerDegree_def]
  exact congrArg _ (ω.orbitConleyZehnderIndex_congr _ _ _ _ (exchangeEndData_zero H)
    (coe_exchangeOrbitZero y))

/-- The orbits of `H_0` keep their degree as orbits at the input `1`. -/
@[simp]
theorem floerDegree_exchangeOrbitOne (x : ω.periodicOrbitsIn (H zero) B) :
    floerDegree (contDiff_uncurry_exchangeEndData hH one) (ω.exchangeOrbitOne H B x) =
      floerDegree (hH zero) x := by
  rw [floerDegree_def, floerDegree_def]
  exact congrArg _ (ω.orbitConleyZehnderIndex_congr _ _ _ _ (exchangeEndData_one H)
    (coe_exchangeOrbitOne x))

/-- The rotation by half a period preserves the degree of the output orbits, if `H_∞` has period
one in time. -/
theorem floerDegree_exchangeOrbitInf (hHp : Periodic (H inf) 1) (z : ω.periodicOrbitsIn (H inf) B) :
    floerDegree (contDiff_uncurry_exchangeEndData hH inf) (ω.exchangeOrbitInf H B z) =
      floerDegree (hH inf) z := by
  rw [← floerDegree_rotate (hH := hH inf) hHp (1 / 2) z, floerDegree_def, floerDegree_def]
  exact congrArg _ (ω.orbitConleyZehnderIndex_congr _ _ _ _ (exchangeEndData_inf H)
    ((coe_exchangeOrbitInf z).trans (periodicOrbitsIn.coe_rotate (1 / 2) z).symm))

/-- **The output complex of the exchanged end data.** For `H_∞` of period one in time, the rotation
of the output orbits by half a period carries the matrix of the mod-two Floer differential of
`(H_∞, J_∞)` to that of the exchanged output data. -/
theorem floerMatrix_submatrix_exchangeOrbitInf {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hHp : Periodic (H inf) 1) :
    (ω.floerMatrix (exchangeEndData Je inf) B (contDiff_uncurry_exchangeEndData hH inf)).submatrix
        (ω.exchangeOrbitInf H B) (ω.exchangeOrbitInf H B) =
      ω.floerMatrix (Je inf) B (hH inf) :=
  floerMatrix_submatrix_eq_of_comp_add_right hHp (exchangeEndData_inf H) (exchangeEndData_inf Je) _
    coe_exchangeOrbitInf

end Orbits

/-! ### The end `c = 1` -/

section Exchange

variable (hK : ∀ w x, K' w x = -K (1 - w) x) (hJ : ∀ z, J' z = J ((1, 0) - z))

omit [FiniteDimensional ℝ V] in
/-- At the inputs the exchange matches the convergence conditions of the two problems. -/
private theorem tendsto_input_iff {G G' : Puncture → ℝ → V → ℝ} {q r : Puncture}
    (hq : q.endSign = 1) (hr : r.endSign = 1) (hG : G' q = G r) {φ φ' : ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ ζ, (1, 0) - φ' ζ = φ ζ) (u : ℝ × ℝ → V) {x x' : ℝ → V} (hx' : x' = x) :
    (Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian G' q)
        (fun t ↦ ((fun w ↦ u ((1, 0) - w)) ∘ φ') (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian G' q) fun t ↦ x (q.endSign * t))) ∧
      TendstoUniformly (fun s t ↦ ((fun w ↦ u ((1, 0) - w)) ∘ φ') (s, t))
        (fun t ↦ x (q.endSign * t)) atTop) ↔
      Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian G r)
        (fun t ↦ (u ∘ φ) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian G r) fun t ↦ x' (r.endSign * t))) ∧
      TendstoUniformly (fun s t ↦ (u ∘ φ) (s, t)) (fun t ↦ x' (r.endSign * t)) atTop := by
  subst hx'
  have hH : positiveEndHamiltonian G' q = positiveEndHamiltonian G r := by
    funext t x
    rw [positiveEndHamiltonian_apply, positiveEndHamiltonian_apply, hq, hr, hG]
  simp only [Function.comp_apply, hφ, hH, hq, hr]

omit [FiniteDimensional ℝ V] in
/-- At the output the exchange matches the convergence conditions of the two problems, up to the
rotation by half a period. -/
private theorem tendsto_output_iff (hHp : Periodic (H inf) 1) (u : ℝ × ℝ → V) {x x' : ℝ → V}
    (hx : Periodic x 1) (hx' : x' = fun t ↦ x (t + 1 / 2)) :
    (Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H inf)
        (fun t ↦ ((fun w ↦ u ((1, 0) - w)) ∘ recenteredEndChart 1 inf) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H inf) fun t ↦ x (inf.endSign * t))) ∧
      TendstoUniformly
        (fun s t ↦ ((fun w ↦ u ((1, 0) - w)) ∘ recenteredEndChart 1 inf) (s, t))
        (fun t ↦ x (inf.endSign * t)) atTop) ↔
      Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian (exchangeEndData H) inf)
        (fun t ↦ (u ∘ positiveEndChart inf) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian (exchangeEndData H) inf) fun t ↦
          x' (inf.endSign * t))) ∧
      TendstoUniformly (fun s t ↦ (u ∘ positiveEndChart inf) (s, t))
        (fun t ↦ x' (inf.endSign * t)) atTop := by
  subst hx'
  -- The Hamiltonian and the limit loop are those of the exchanged problem, rotated by `1/2`.
  have hH : positiveEndHamiltonian H inf =
      fun t ↦ positiveEndHamiltonian (exchangeEndData H) inf (t + 1 / 2) := by
    funext t x
    rw [positiveEndHamiltonian_apply, positiveEndHamiltonian_apply, exchangeEndData_inf]
    congr 3
    rw [endSign_inf]
    ring
  have hxe : (fun t ↦ x (inf.endSign * t)) =
      fun t ↦ x (inf.endSign * (t + 1 / 2) + 1 / 2) := by
    funext t
    congr 1
    rw [endSign_inf]
    ring
  have hHp' : Periodic (positiveEndHamiltonian (exchangeEndData H) inf) 1 := fun t ↦ by
    funext x
    simp only [positiveEndHamiltonian_apply, exchangeEndData_inf, endSign_inf]
    rw [← hHp (-1 * (t + 1) + 1 / 2)]
    ring_nf
  have hxp : Periodic (fun t ↦ x (inf.endSign * t + 1 / 2)) 1 := fun t ↦ by
    simp only [endSign_inf]
    rw [← hx]
    congr 1
    ring
  have hup (s : ℝ) : Periodic (fun t ↦ u (positiveEndChart inf (s, t))) 1 := fun t ↦ by
    simp only [positiveEndChart_add_one]
  simp only [Function.comp_apply, const_sub_recenteredEndChart_one_inf, hH, hxe]
  rw [ω.hamiltonianAction_comp_add_right hHp' hxp]
  simp only [ω.hamiltonianAction_comp_add_right hHp' (hup _)]
  -- Uniform convergence in `t` is not affected by the rotation, in either direction.
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.comp (· + 1 / 2)⟩
  simpa only [comp_def, sub_add_cancel] using h.comp (· - 1 / 2)

variable {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

include hK hJ

/-- **The exchange of the inputs is a bijection of the solutions**, for `H_∞` of period one in time.
Let `(K', J')` be the pullback of the datum `(K, J)` along `σ(w) = 1 - w`: `K'(w) = -K(1 - w)`,
since `dσ = -1`, and `J'(z) = J(σ(z))`. Then `u ∘ σ` is a solution for `(K', J')` with inputs `x`
and `y` and output `z`, the output end being centred at `1`, exactly when `u` is a Floer pair of
pants for `(K, J)` with inputs `y` and `x` and output `z(· + 1/2)`, for the exchanged end
Hamiltonians `H_1`, `H_0` and `H_∞(t + 1/2)`. -/
theorem comp_one_sub_mem_floerPairsOfPantsWithEnds_recenteredEndChart_one_iff
    (hHp : Periodic (H inf) 1) {u : ℝ × ℝ → V} :
    (fun w ↦ u ((1, 0) - w)) ∈ ω.floerPairsOfPantsWithEnds K' J' (recenteredEndChart 1)
        (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) ↔
      u ∈ ω.floerPairsOfPantsWithEnds K J positiveEndChart
        (Puncture.rec (ω.exchangeOrbitZero H B y) (ω.exchangeOrbitOne H B x)
          (ω.exchangeOrbitInf H B z) : ∀ r, ω.periodicOrbitsIn (exchangeEndData H r) B) := by
  have hσ : MapsTo (fun w : ℝ × ℝ ↦ (1, 0) - w) thricePuncturedSphereReal
      thricePuncturedSphereReal := fun w ↦ (const_sub_mem_thricePuncturedSphereReal_iff w).2
  have hσd : ContDiff ℝ 1 fun w : ℝ × ℝ ↦ (1, 0) - w := contDiff_const.sub contDiff_id
  have hP (v : ℂ) := component_eq_neg_comp_one_sub hK v
  have hU : (fun w : ℝ × ℝ ↦ (1, 0) - w) ⁻¹' thricePuncturedSphereReal =
      thricePuncturedSphereReal := by
    ext w
    rw [mem_preimage, const_sub_mem_thricePuncturedSphereReal_iff]
  have hE := ω.setLIntegral_floerEnergyDensity_comp_const_sub
    (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u (1, 0)
    thricePuncturedSphereReal (fun w ↦ congrFun (congrFun (hP 1) w))
    fun w ↦ congrFun (congrFun (hP Complex.I) w)
  have hiff (z : ℝ × ℝ) (J₀ : AlmostComplexStructure V) :=
    ω.isComplexLinearMap_perturbedFDeriv_comp_const_sub_iff
      (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u (1, 0) z J₀
      (fun w ↦ congrFun (congrFun (hP 1) w)) fun w ↦ congrFun (congrFun (hP Complex.I) w)
  rw [hU] at hE
  rw [mem_floerPairsOfPantsWithEnds, mem_floerPairsOfPantsWithEnds, hE]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ h.comp hσd.contDiffOn hσ⟩ (and_congr
    ⟨fun h w hw ↦ ?_, fun h ↦ h.comp hσ⟩ (and_congr ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
      (and_congr_right fun _ ↦ ?_)))
  · simpa [comp_def] using h.comp hσd.contDiffOn hσ
  · simpa using h (hσ hw)
  · simpa [hiff, hJ] using h _ (hσ hw)
  · rw [hiff, hJ]
    exact h _ (hσ hw)
  · have hφ₀ (ζ : ℝ × ℝ) : (1, 0) - recenteredEndChart 1 zero ζ = positiveEndChart one ζ := by
      rw [recenteredEndChart_apply_of_ne_inf (by decide), const_sub_positiveEndChart_zero]
    have hφ₁ (ζ : ℝ × ℝ) : (1, 0) - recenteredEndChart 1 one ζ = positiveEndChart zero ζ := by
      rw [recenteredEndChart_apply_of_ne_inf (by decide), const_sub_positiveEndChart_one]
    have h₀ := tendsto_input_iff (ω := ω) (G' := H) (G := exchangeEndData H) endSign_zero
      endSign_one (exchangeEndData_one H).symm hφ₀ u (coe_exchangeOrbitOne x)
    have h₁ := tendsto_input_iff (ω := ω) (G' := H) (G := exchangeEndData H) endSign_one
      endSign_zero (exchangeEndData_zero H).symm hφ₁ u (coe_exchangeOrbitZero y)
    have h₂ := tendsto_output_iff (ω := ω) hHp u (periodicOrbitsIn.periodic z)
      (coe_exchangeOrbitInf z)
    constructor
    · intro h r
      cases r
      · exact h₁.1 (h one)
      · exact h₀.1 (h zero)
      · exact h₂.1 (h inf)
    · intro h r
      cases r
      · exact h₀.2 (h one)
      · exact h₁.2 (h zero)
      · exact h₂.2 (h inf)

/-- **The end `c = 1` counts the pairs of pants with exchanged inputs.** For `H_∞` of period one in
time, the number of solutions for the pulled-back datum `(K', J')`, with inputs `x` and `y`, output
`z` and output end centred at `1`, is the number of Floer pairs of pants for `(K, J)` with inputs
`y` and `x` and output `z(· + 1/2)`. -/
theorem pairOfPantsCount_recenteredEndChart_one (hHp : Periodic (H inf) 1) :
    ω.pairOfPantsCount K' J' (recenteredEndChart 1) x y z =
      ω.pairOfPantsCount K J positiveEndChart (ω.exchangeOrbitZero H B y) (ω.exchangeOrbitOne H B x)
        (ω.exchangeOrbitInf H B z) := by
  rw [pairOfPantsCount_def, pairOfPantsCount_def]
  -- The exchange acts on the maps on `S`.
  let σ : thricePuncturedSphereReal ≃ thricePuncturedSphereReal :=
    (Equiv.subLeft ((1, 0) : ℝ × ℝ)).subtypeEquiv fun w ↦
      (const_sub_mem_thricePuncturedSphereReal_iff w).symm
  have hσv (w : thricePuncturedSphereReal) : (σ w).val = (1, 0) - w.val :=
    congrArg Subtype.val (Equiv.subtypeEquiv_apply _ _ w)
  have hσ (u : ℝ × ℝ → V) : thricePuncturedSphereReal.domRestrict u ∘ σ =
      thricePuncturedSphereReal.domRestrict fun w ↦ u ((1, 0) - w) := by
    ext w
    simp only [Function.comp_apply, domRestrict_apply, hσv]
  rw [← ncard_image_of_injective _ (σ.surjective.injective_comp_right (γ := V))]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨fun w ↦ u ((1, 0) - w), ?_, (hσ u).symm⟩
    rw [← comp_one_sub_mem_floerPairsOfPantsWithEnds_recenteredEndChart_one_iff hK hJ hHp]
    simpa using hu
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨fun w ↦ u ((1, 0) - w),
      (comp_one_sub_mem_floerPairsOfPantsWithEnds_recenteredEndChart_one_iff hK hJ hHp).2 hu,
      rfl⟩, ?_⟩
    simp only [hσ, sub_sub_cancel]

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}

/-- **The matrix of the end `c = 1` is that of the exchanged product.** For `H_∞` of period one in
time, the entry at `(z, (x, y))` of the matrix of the pulled-back datum `(K', J')`, with output end
centred at `1`, is the entry at `(z(· + 1/2), (y, x))` of the matrix of the pair-of-pants product of
`(K, J)`. -/
theorem pairOfPantsMatrix_recenteredEndChart_one_apply (hHp : Periodic (H inf) 1) :
    ω.pairOfPantsMatrix K' J' (recenteredEndChart 1) hH z (x, y) =
      ω.pairOfPantsMatrix K J positiveEndChart (contDiff_uncurry_exchangeEndData hH)
        (ω.exchangeOrbitInf H B z) (ω.exchangeOrbitZero H B y, ω.exchangeOrbitOne H B x) := by
  rw [pairOfPantsMatrix_apply, pairOfPantsMatrix_apply,
    pairOfPantsCount_recenteredEndChart_one hK hJ hHp, floerDegree_exchangeOrbitZero (hH := hH),
    floerDegree_exchangeOrbitOne (hH := hH), floerDegree_exchangeOrbitInf (hH := hH) hHp,
    add_comm (floerDegree (hH one) y)]

/-- **The operation of the end `c = 1` is the product of the exchanged inputs.** Let `H_∞` have
period one in time, and let `(K', J')` be the pullback of the datum `(K, J)` along `w ↦ 1 - w`. The
operation of `(K', J')`, with output end centred at `1`, sends `a ⊗ b` to the pair-of-pants product
of `b` and `a` for `(K, J)`, with the output orbits rotated by half a period. The chains on the
orbits of the exchanged end data are `b` and `a`, read through
`TauCeti.SymplecticForm.exchangeOrbitZero` and `TauCeti.SymplecticForm.exchangeOrbitOne`. -/
theorem pairOfPantsProduct_exchangeEndData_apply (hHp : Periodic (H inf) 1)
    [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]
    (a : ω.periodicOrbitsIn (H zero) B → ZMod 2) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.pairOfPantsProduct K J B (contDiff_uncurry_exchangeEndData hH)
        (b ∘ (ω.exchangeOrbitZero H B).symm) (a ∘ (ω.exchangeOrbitOne H B).symm)
        (ω.exchangeOrbitInf H B z) =
      (ω.pairOfPantsMatrix K' J' (recenteredEndChart 1) hH *ᵥ fun p ↦ a p.1 * b p.2) z := by
  rw [pairOfPantsProduct_apply, mulVec, mulVec, dotProduct, dotProduct]
  refine (Fintype.sum_equiv ((Equiv.prodComm _ _).trans
    ((ω.exchangeOrbitZero H B).prodCongr (ω.exchangeOrbitOne H B))) _ _ fun ⟨x, y⟩ ↦ ?_).symm
  rw [pairOfPantsMatrix_recenteredEndChart_one_apply hK hJ hHp]
  simp [mul_comm (a x)]

omit hK in
/-- **The end `c = 1` of the input-exchange family is the exchanged product.** Let `H_∞` have
period one in time, and let `J'` be the pullback of `J` along `w ↦ 1 - w`. The operation of the
member `c = 1` of the input-exchange family `TauCeti.Floer.exchangePerturbation H`, with `J'`, sends
`a ⊗ b` to the pair-of-pants product of `b` and `a` for the pair-of-pants datum of the exchanged
Hamiltonians `H_1`, `H_0` and `H_∞(t + 1/2)`, with the output orbits rotated by half a period. -/
theorem pairOfPantsProduct_pairOfPantsPerturbation_exchangeEndData_apply (hHp : Periodic (H inf) 1)
    [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]
    (a : ω.periodicOrbitsIn (H zero) B → ZMod 2) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.pairOfPantsProduct (pairOfPantsPerturbation (exchangeEndData H)) J B
        (contDiff_uncurry_exchangeEndData hH)
        (b ∘ (ω.exchangeOrbitZero H B).symm) (a ∘ (ω.exchangeOrbitOne H B).symm)
        (ω.exchangeOrbitInf H B z) =
      (ω.pairOfPantsMatrix (exchangePerturbation H 1) J' (recenteredEndChart 1) hH *ᵥ
        fun p ↦ a p.1 * b p.2) z :=
  pairOfPantsProduct_exchangeEndData_apply (exchangePerturbation_one hHp) hJ hHp a b

end Exchange

end TauCeti.SymplecticForm
