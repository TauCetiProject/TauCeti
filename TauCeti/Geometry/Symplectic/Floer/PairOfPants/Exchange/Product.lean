/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Product
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Rotation
import TauCeti.Geometry.Symplectic.Floer.Action.Rotation
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Reflection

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

This file defines the mod-two operation of a datum on `S` with values in a symplectic vector space
`(V, ω)` whose output end is centred at `c`, and computes it at `c = 0` and at `c = 1`.

* **Solutions.** `TauCeti.SymplecticForm.recenteredFloerPairsOfPants` is the set of finite-energy
  solutions of `(K, J)` in `B ⊆ V` which converge to given orbits, the output end being read in the
  chart `c + φ'_∞`. `TauCeti.SymplecticForm.recenteredPairOfPantsCount` and
  `TauCeti.SymplecticForm.recenteredPairOfPantsMatrix` count them.
* **The end `c = 0`.** These are the solutions, the counts and the matrix of the pair-of-pants
  product (`TauCeti.SymplecticForm.recenteredFloerPairsOfPants_zero`,
  `TauCeti.SymplecticForm.recenteredPairOfPantsMatrix_zero`).
* **The end `c = 1`.** `u ↦ u ∘ σ` is a bijection from the pairs of pants of `(K, J)`, for the end
  Hamiltonians `H_1`, `H_0` and `H_∞(t + 1/2)`, to the solutions of `(K^σ, J^σ)` with output end
  centred at `1`, for the end Hamiltonians `H_0`, `H_1` and `H_∞`
  (`TauCeti.SymplecticForm.comp_one_sub_mem_recenteredFloerPairsOfPants_one_iff`). So the operation
  of `(K^σ, J^σ)` sends `a ⊗ b` to the product of `b` and `a` for `(K, J)`, up to the rotation of
  the output orbits by half a period
  (`TauCeti.SymplecticForm.pairOfPantsProduct_exchange_apply`). For the input-exchange family this
  is `TauCeti.SymplecticForm.pairOfPantsProduct_exchangeEndData_apply`.
* **The output complex.** The rotation by half a period identifies the Floer complexes of
  `H_∞(t + 1/2)` and of `H_∞` (`TauCeti.SymplecticForm.floerMatrix_exchangeEndData_inf`), so it
  does not change the class of a product.

These identities hold for all data: the solutions are matched one by one, so neither regularity nor
an a priori bound on the solutions is assumed. No chain homotopy between the two ends of the family
is constructed here, so commutativity of the product on homology is not proved.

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

namespace TauCeti.Floer

/-! ### End charts with a recentred output end -/

/-- **The positive end charts with the output end centred at `c`**: the positive end charts `φ'_0`
and `φ'_1` at the two inputs, and `c + φ'_∞` at the output. -/
def recenteredEndChart (c : ℝ) : Puncture → ℝ × ℝ → ℝ × ℝ
  | .inf => fun ζ ↦ positiveEndChart inf ζ + (c, 0)
  | q => positiveEndChart q

/-- At the output the recentred end chart is `c + φ'_∞`. -/
theorem recenteredEndChart_inf (c : ℝ) :
    recenteredEndChart c inf = fun ζ ↦ positiveEndChart inf ζ + (c, 0) :=
  (rfl)

/-- At the inputs the recentred end charts are the positive end charts. -/
theorem recenteredEndChart_of_ne_inf {q : Puncture} (hq : q ≠ inf) (c : ℝ) :
    recenteredEndChart c q = positiveEndChart q := by
  cases q
  · rfl
  · rfl
  · exact absurd rfl hq

/-- Centred at `0`, the end charts are the positive end charts. -/
@[simp]
theorem recenteredEndChart_zero : recenteredEndChart 0 = positiveEndChart := by
  funext q
  cases q
  · rfl
  · rfl
  · funext ζ
    simp [recenteredEndChart_inf]

/-- The exchange `w ↦ 1 - w` carries the positive end chart at `0` to the one at `1`. -/
theorem const_sub_positiveEndChart_zero (ζ : ℝ × ℝ) :
    (1, 0) - positiveEndChart zero ζ = positiveEndChart one ζ := by
  refine Complex.equivRealProdCLM.symm.injective ?_
  rw [Complex.equivRealProdCLM_symm_prodMk_zero_sub,
    positiveEndChart_of_endSign_eq_one endSign_zero, positiveEndChart_of_endSign_eq_one endSign_one,
    equivRealProdCLM_symm_endChart, equivRealProdCLM_symm_endChart, Complex.ofReal_one,
    one_sub_cylindricalEndLift_zero]

/-- The exchange `w ↦ 1 - w` carries the positive end chart at `1` to the one at `0`. -/
theorem const_sub_positiveEndChart_one (ζ : ℝ × ℝ) :
    (1, 0) - positiveEndChart one ζ = positiveEndChart zero ζ := by
  rw [← const_sub_positiveEndChart_zero, sub_sub_cancel]

/-- The exchange `w ↦ 1 - w` carries the output end chart centred at `1` to the positive end chart
at `∞`, rotated by half a period. -/
theorem const_sub_recenteredEndChart_one_inf (s t : ℝ) :
    (1, 0) - recenteredEndChart 1 inf (s, t) = positiveEndChart inf (s, t + 1 / 2) := by
  have h : positiveEndChart inf (s, t + 1 / 2) = -positiveEndChart inf (s, t) := by
    refine Complex.equivRealProdCLM.symm.injective ?_
    have hz : Complex.equivRealProdCLM.symm (-s, -t) =
        Complex.equivRealProdCLM.symm (-s, -(t + 1 / 2)) + Complex.I / 2 := by
      apply Complex.ext <;> simp
    rw [map_neg, positiveEndChart_inf, positiveEndChart_inf, equivRealProdCLM_symm_endChart,
      equivRealProdCLM_symm_endChart, hz, cylindricalEndLift_inf_add_I_div_two, neg_neg]
  rw [recenteredEndChart_inf, h, sub_add_cancel_right]

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K K' : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ}
  {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V} {c : ℝ}

/-! ### Solutions and counts -/

section Defs

variable (ω K J c) in
/-- **Floer pairs of pants with the output end centred at `c`.** For one-periodic orbits `x_r` in
`B` of the end Hamiltonians `H_r`, this is the set of finite-energy solutions `u` of class `C¹` on
`S = ℂ ∖ {0, 1}` of the Floer equation `(du - X_K)^{0,1} = 0`, with values in `B`, which converge to
`x_r` along every end `r`, uniformly and in action. The ends are read in the positive end charts
`φ'_0` and `φ'_1` at the inputs and `c + φ'_∞` at the output
(`TauCeti.Floer.recenteredEndChart`). For `c = 0` these are the Floer pairs of pants
`TauCeti.SymplecticForm.floerPairsOfPantsWithEnds`. -/
def recenteredFloerPairsOfPants (x : ∀ r, ω.periodicOrbitsIn (H r) B) : Set (ℝ × ℝ → V) :=
  {u | ContDiffOn ℝ 1 u thricePuncturedSphereReal ∧ MapsTo u thricePuncturedSphereReal B ∧
    (∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤ ∧
    ∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
        (fun t ↦ (u ∘ recenteredEndChart c r) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) fun t ↦ (x r).val (r.endSign * t))) ∧
      TendstoUniformly (fun s t ↦ (u ∘ recenteredEndChart c r) (s, t))
        (fun t ↦ (x r).val (r.endSign * t)) atTop}

/-- Membership in the set of Floer pairs of pants with the output end centred at `c`. -/
theorem mem_recenteredFloerPairsOfPants {x : ∀ r, ω.periodicOrbitsIn (H r) B} {u : ℝ × ℝ → V} :
    u ∈ ω.recenteredFloerPairsOfPants K J c x ↔
      ContDiffOn ℝ 1 u thricePuncturedSphereReal ∧ MapsTo u thricePuncturedSphereReal B ∧
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤ ∧
      ∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
          (fun t ↦ (u ∘ recenteredEndChart c r) (s, t))) atTop
          (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian H r) fun t ↦
            (x r).val (r.endSign * t))) ∧
        TendstoUniformly (fun s t ↦ (u ∘ recenteredEndChart c r) (s, t))
          (fun t ↦ (x r).val (r.endSign * t)) atTop :=
  Iff.rfl

/-- **The end `c = 0`.** With the output end centred at `0`, the solutions are the Floer pairs of
pants with the same ends. -/
@[simp]
theorem recenteredFloerPairsOfPants_zero (x : ∀ r, ω.periodicOrbitsIn (H r) B) :
    ω.recenteredFloerPairsOfPants K J 0 x = ω.floerPairsOfPantsWithEnds K J x := by
  ext u
  simp only [mem_recenteredFloerPairsOfPants, mem_floerPairsOfPantsWithEnds, mem_floerPairsOfPants,
    recenteredEndChart_zero, forall_and]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨⟨_, h₁, h₂, h₃, (ENNReal.ofReal_toReal h₄).ge, h₅⟩, h₆⟩
  · rintro ⟨⟨E, h₁, h₂, h₃, h₄, h₅⟩, h₆⟩
    exact ⟨h₁, h₂, h₃, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₄, h₅, h₆⟩

variable (ω K J c) in
/-- **The number of Floer pairs of pants with the output end centred at `c`**, in `B`, with inputs
`x` and `y` at the punctures `0` and `1` and output `z` at `∞`. They are counted as maps on
`S = ℂ ∖ {0, 1}`. The number is `Set.ncard`, which is zero for an infinite set. -/
def recenteredPairOfPantsCount (x : ω.periodicOrbitsIn (H zero) B)
    (y : ω.periodicOrbitsIn (H one) B) (z : ω.periodicOrbitsIn (H inf) B) : ℕ :=
  (thricePuncturedSphereReal.domRestrict '' ω.recenteredFloerPairsOfPants K J c
    (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard

variable {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

/-- The number of Floer pairs of pants with the output end centred at `c`, as a cardinality. -/
theorem recenteredPairOfPantsCount_def : ω.recenteredPairOfPantsCount K J c x y z =
    (thricePuncturedSphereReal.domRestrict '' ω.recenteredFloerPairsOfPants K J c
      (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B)).ncard :=
  (rfl)

/-- With the output end centred at `0` one counts the Floer pairs of pants. -/
@[simp]
theorem recenteredPairOfPantsCount_zero :
    ω.recenteredPairOfPantsCount K J 0 x y z = ω.pairOfPantsCount K J x y z := by
  rw [recenteredPairOfPantsCount_def, recenteredFloerPairsOfPants_zero, pairOfPantsCount_def]

variable (ω K J c) in
/-- **The matrix of the mod-two operation of a datum with the output end centred at `c`.** The entry
at `(z, (x, y))` is the number modulo two of solutions with inputs `x` and `y` and output `z` if
`deg x + deg y = deg z + n`, for `2n` the dimension of `V`, and zero otherwise. As for
`TauCeti.SymplecticForm.pairOfPantsMatrix`, solutions which leave `B` are not counted. -/
def recenteredPairOfPantsMatrix (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))) :
    Matrix (ω.periodicOrbitsIn (H inf) B)
      (ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B) (ZMod 2) :=
  Matrix.of fun z p ↦ if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 =
      floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) then
    (ω.recenteredPairOfPantsCount K J c p.1 p.2 z : ZMod 2) else 0

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}

/-- The entry of the matrix at `(z, (x, y))`, for orbits of any degrees. -/
theorem recenteredPairOfPantsMatrix_apply
    {p : ω.periodicOrbitsIn (H zero) B × ω.periodicOrbitsIn (H one) B} :
    ω.recenteredPairOfPantsMatrix K J c hH z p =
      if floerDegree (hH zero) p.1 + floerDegree (hH one) p.2 =
        floerDegree (hH inf) z + (Module.finrank ℝ V / 2 : ℕ) then
      (ω.recenteredPairOfPantsCount K J c p.1 p.2 z : ZMod 2) else 0 :=
  (rfl)

/-- **The end `c = 0` is the product.** With the output end centred at `0`, the matrix is that of
the pair-of-pants product. -/
@[simp]
theorem recenteredPairOfPantsMatrix_zero :
    ω.recenteredPairOfPantsMatrix (B := B) K J 0 hH = ω.pairOfPantsMatrix K J hH := by
  ext z p
  rw [recenteredPairOfPantsMatrix_apply, pairOfPantsMatrix_apply, recenteredPairOfPantsCount_zero]

end Defs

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

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}

/-- The orbits of `H_1` keep their degree as orbits at the input `0`. -/
@[simp]
theorem floerDegree_exchangeOrbitZero (y : ω.periodicOrbitsIn (H one) B) :
    floerDegree (contDiff_uncurry_exchangeEndData hH zero) (ω.exchangeOrbitZero H B y) =
      floerDegree (hH one) y := by
  rw [floerDegree_def, floerDegree_def]
  exact congrArg _ (ω.orbitConleyZehnderIndex_congr _ _ _ _ (exchangeEndData_zero H) rfl)

/-- The orbits of `H_0` keep their degree as orbits at the input `1`. -/
@[simp]
theorem floerDegree_exchangeOrbitOne (x : ω.periodicOrbitsIn (H zero) B) :
    floerDegree (contDiff_uncurry_exchangeEndData hH one) (ω.exchangeOrbitOne H B x) =
      floerDegree (hH zero) x := by
  rw [floerDegree_def, floerDegree_def]
  exact congrArg _ (ω.orbitConleyZehnderIndex_congr _ _ _ _ (exchangeEndData_one H) rfl)

/-- The rotation by half a period preserves the degree of the output orbits, if `H_∞` has period
one in time. -/
theorem floerDegree_exchangeOrbitInf (hHp : Periodic (H inf) 1) (z : ω.periodicOrbitsIn (H inf) B) :
    floerDegree (contDiff_uncurry_exchangeEndData hH inf) (ω.exchangeOrbitInf H B z) =
      floerDegree (hH inf) z := by
  rw [← floerDegree_rotate (hH := hH inf) hHp (1 / 2) z, floerDegree_def, floerDegree_def]
  exact congrArg _ (ω.orbitConleyZehnderIndex_congr _ _ _ _ (exchangeEndData_inf H) rfl)

/-- **The output complex of the exchanged end data.** For data `(H_∞, J_∞)` of period one in time,
the rotation of the output orbits by half a period carries the matrix of the mod-two Floer
differential of `(H_∞, J_∞)` to that of the exchanged output data. -/
theorem floerMatrix_exchangeEndData_inf {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hHp : Periodic (H inf) 1) :
    (ω.floerMatrix (exchangeEndData Je inf) B (contDiff_uncurry_exchangeEndData hH inf)).submatrix
        (ω.exchangeOrbitInf H B) (ω.exchangeOrbitInf H B) =
      ω.floerMatrix (Je inf) B (hH inf) := by
  ext z z'
  rw [Matrix.submatrix_apply, floerMatrix_apply, floerMatrix_apply,
    floerDegree_exchangeOrbitInf hHp, floerDegree_exchangeOrbitInf hHp, coe_exchangeOrbitInf,
    coe_exchangeOrbitInf,
    exchangeEndData_inf, exchangeEndData_inf, natCard_connectingModuliSpace_comp_add_right hHp]

end Orbits

/-! ### The end `c = 1` -/

section Exchange

variable (hK : ∀ w x, K' w x = -K (1 - w) x) (hJ : ∀ z, J' z = J ((1, 0) - z))

include hK in
/-- The exchange preserves the solutions of the Floer equation. -/
private theorem isComplexLinearMap_comp_one_sub_iff (u : ℝ × ℝ → V) (z : ℝ × ℝ)
    (I : AlmostComplexStructure V) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) I
        (ω.perturbedFDeriv (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
          (fun w ↦ u ((1, 0) - w)) z : ℝ × ℝ →ₗ[ℝ] V) ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) I
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u ((1, 0) - z) :
            ℝ × ℝ →ₗ[ℝ] V) := by
  -- The exchange is the reflection `w ↦ -w` followed by the translation by `(1, 0)`.
  simp only [component_eq_neg_comp_one_sub hK, sub_eq_neg_add ((1, 0) : ℝ × ℝ)]
  rw [← ω.perturbedFDeriv_comp_add_right]
  exact ω.isComplexLinearMap_perturbedFDeriv_comp_neg_iff (fun w ↦ u (w + (1, 0))) z I
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

include hK in
/-- The exchange preserves the energy. -/
private theorem setLIntegral_floerEnergyDensity_comp_one_sub (u : ℝ × ℝ → V) :
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K' (Complex.equivRealProdCLM.symm z) x Complex.I)
        (fun w ↦ u ((1, 0) - w)) z) =
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) := by
  have hpre : (fun w : ℝ × ℝ ↦ -w) ⁻¹' ((· + ((1, 0) : ℝ × ℝ)) ⁻¹' thricePuncturedSphereReal) =
      thricePuncturedSphereReal := by
    ext z
    simp only [mem_preimage, ← sub_eq_neg_add, const_sub_mem_thricePuncturedSphereReal_iff]
  have h₁ := ω.constSmooth.lintegral_floerEnergyDensity_comp_neg
    (Ks' := fun z ↦ -fun x ↦ K (Complex.equivRealProdCLM.symm (-z + (1, 0))) x 1)
    (Kt' := fun z ↦ -fun x ↦ K (Complex.equivRealProdCLM.symm (-z + (1, 0))) x Complex.I)
    (Ks := fun z x ↦ K (Complex.equivRealProdCLM.symm (z + (1, 0))) x 1)
    (Kt := fun z x ↦ K (Complex.equivRealProdCLM.symm (z + (1, 0))) x Complex.I)
    (fun w ↦ u (w + (1, 0)))
    ((· + ((1, 0) : ℝ × ℝ)) ⁻¹' thricePuncturedSphereReal)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have h₂ := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u (1, 0) thricePuncturedSphereReal
  rw [hpre] at h₁
  simp only [floerEnergyDensity_constSmooth] at h₁ h₂
  simp only [component_eq_neg_comp_one_sub hK, sub_eq_neg_add ((1, 0) : ℝ × ℝ)]
  exact h₁.trans h₂

omit [FiniteDimensional ℝ V] in
/-- At the inputs the exchange matches the convergence conditions of the two problems. -/
private theorem tendsto_input_iff {G G' : Puncture → ℝ → V → ℝ} {q r : Puncture}
    (hq : q.endSign = 1) (hr : r.endSign = 1) (hG : G' q = G r) {φ φ' : ℝ × ℝ → ℝ × ℝ}
    (hφ : ∀ ζ, (1, 0) - φ' ζ = φ ζ) (u : ℝ × ℝ → V) (x : ℝ → V) :
    (Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian G' q)
        (fun t ↦ ((fun w ↦ u ((1, 0) - w)) ∘ φ') (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian G' q) fun t ↦ x (q.endSign * t))) ∧
      TendstoUniformly (fun s t ↦ ((fun w ↦ u ((1, 0) - w)) ∘ φ') (s, t))
        (fun t ↦ x (q.endSign * t)) atTop) ↔
      Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian G r)
        (fun t ↦ (u ∘ φ) (s, t))) atTop
        (𝓝 (ω.hamiltonianAction (positiveEndHamiltonian G r) fun t ↦ x (r.endSign * t))) ∧
      TendstoUniformly (fun s t ↦ (u ∘ φ) (s, t)) (fun t ↦ x (r.endSign * t)) atTop := by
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
  exact and_congr_right fun _ ↦ forall₂_congr fun U _ ↦ eventually_congr <| .of_forall fun s ↦
    (Equiv.addRight (1 / 2 : ℝ)).forall_congr fun _ ↦ .rfl

variable {x : ω.periodicOrbitsIn (H zero) B} {y : ω.periodicOrbitsIn (H one) B}
  {z : ω.periodicOrbitsIn (H inf) B}

include hK hJ

/-- **The exchange of the inputs is a bijection of the solutions.** Let `(K', J')` be the pullback
of the datum `(K, J)` along `σ(w) = 1 - w`: `K'(w) = -K(1 - w)`, since `dσ = -1`, and
`J'(z) = J(σ(z))`. Then `u ∘ σ` is a solution for `(K', J')` with inputs `x` and `y` and output `z`,
the output end being centred at `1`, exactly when `u` is a Floer pair of pants for `(K, J)` with
inputs `y` and `x` and output `z(· + 1/2)`, for the exchanged end Hamiltonians `H_1`, `H_0` and
`H_∞(t + 1/2)`. -/
theorem comp_one_sub_mem_recenteredFloerPairsOfPants_one_iff (hHp : Periodic (H inf) 1)
    {u : ℝ × ℝ → V} :
    (fun w ↦ u ((1, 0) - w)) ∈ ω.recenteredFloerPairsOfPants K' J' 1
        (Puncture.rec x y z : ∀ r, ω.periodicOrbitsIn (H r) B) ↔
      u ∈ ω.floerPairsOfPantsWithEnds K J
        (Puncture.rec (ω.exchangeOrbitZero H B y) (ω.exchangeOrbitOne H B x)
          (ω.exchangeOrbitInf H B z) : ∀ r, ω.periodicOrbitsIn (exchangeEndData H r) B) := by
  have hσ : MapsTo (fun w : ℝ × ℝ ↦ (1, 0) - w) thricePuncturedSphereReal
      thricePuncturedSphereReal := fun w ↦ (const_sub_mem_thricePuncturedSphereReal_iff w).2
  have hσd : ContDiff ℝ 1 fun w : ℝ × ℝ ↦ (1, 0) - w := contDiff_const.sub contDiff_id
  rw [← recenteredFloerPairsOfPants_zero, mem_recenteredFloerPairsOfPants,
    mem_recenteredFloerPairsOfPants, setLIntegral_floerEnergyDensity_comp_one_sub hK]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ h.comp hσd.contDiffOn hσ⟩ (and_congr
    ⟨fun h w hw ↦ ?_, fun h ↦ h.comp hσ⟩ (and_congr ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
      (and_congr_right fun _ ↦ ?_)))
  · simpa [comp_def] using h.comp hσd.contDiffOn hσ
  · simpa using h (hσ hw)
  · simpa [isComplexLinearMap_comp_one_sub_iff hK, hJ] using h _ (hσ hw)
  · rw [isComplexLinearMap_comp_one_sub_iff hK, hJ]
    exact h _ (hσ hw)
  · have h₀ := tendsto_input_iff (ω := ω) (G' := H) (G := exchangeEndData H) endSign_zero
      endSign_one (exchangeEndData_one H).symm const_sub_positiveEndChart_zero u x.val
    have h₁ := tendsto_input_iff (ω := ω) (G' := H) (G := exchangeEndData H) endSign_one
      endSign_zero (exchangeEndData_zero H).symm const_sub_positiveEndChart_one u y.val
    have h₂ := tendsto_output_iff (ω := ω) hHp u (periodicOrbitsIn.periodic z)
      (coe_exchangeOrbitInf z)
    rw [recenteredEndChart_zero]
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

/-- **The end `c = 1` counts the pairs of pants with exchanged inputs.** The number of solutions for
the pulled-back datum `(K', J')`, with inputs `x` and `y`, output `z` and output end centred at `1`,
is the number of Floer pairs of pants for `(K, J)` with inputs `y` and `x` and output
`z(· + 1/2)`. -/
theorem recenteredPairOfPantsCount_one_eq (hHp : Periodic (H inf) 1) :
    ω.recenteredPairOfPantsCount K' J' 1 x y z =
      ω.pairOfPantsCount K J (ω.exchangeOrbitZero H B y) (ω.exchangeOrbitOne H B x)
        (ω.exchangeOrbitInf H B z) := by
  rw [recenteredPairOfPantsCount_def, pairOfPantsCount_def]
  -- The exchange acts on the maps on `S`.
  let σ : thricePuncturedSphereReal ≃ thricePuncturedSphereReal :=
    (Equiv.subLeft ((1, 0) : ℝ × ℝ)).subtypeEquiv fun w ↦
      (const_sub_mem_thricePuncturedSphereReal_iff w).symm
  rw [← ncard_image_of_injective _ (σ.surjective.injective_comp_right (γ := V))]
  congr 1
  ext v
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨fun w ↦ u ((1, 0) - w), ?_, rfl⟩
    rw [← comp_one_sub_mem_recenteredFloerPairsOfPants_one_iff hK hJ hHp]
    simpa using hu
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨fun w ↦ u ((1, 0) - w),
      (comp_one_sub_mem_recenteredFloerPairsOfPants_one_iff hK hJ hHp).2 hu, rfl⟩, ?_⟩
    ext w
    exact congrArg u (sub_sub_cancel _ _)

variable {hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))}

/-- **The matrix of the end `c = 1` is that of the exchanged product.** The entry at `(z, (x, y))`
of the matrix of the pulled-back datum `(K', J')`, with output end centred at `1`, is the entry at
`(z(· + 1/2), (y, x))` of the matrix of the pair-of-pants product of `(K, J)`. -/
theorem recenteredPairOfPantsMatrix_one_apply (hHp : Periodic (H inf) 1) :
    ω.recenteredPairOfPantsMatrix K' J' 1 hH z (x, y) =
      ω.pairOfPantsMatrix K J (contDiff_uncurry_exchangeEndData hH) (ω.exchangeOrbitInf H B z)
        (ω.exchangeOrbitZero H B y, ω.exchangeOrbitOne H B x) := by
  rw [recenteredPairOfPantsMatrix_apply, pairOfPantsMatrix_apply,
    recenteredPairOfPantsCount_one_eq hK hJ hHp, floerDegree_exchangeOrbitZero (hH := hH),
    floerDegree_exchangeOrbitOne (hH := hH), floerDegree_exchangeOrbitInf (hH := hH) hHp,
    add_comm (floerDegree (hH one) y)]

/-- **The operation of the end `c = 1` is the product of the exchanged inputs.** Let `(K', J')` be
the pullback of the datum `(K, J)` along `w ↦ 1 - w`. The operation of `(K', J')`, with output end
centred at `1`, sends `a ⊗ b` to the pair-of-pants product of `b` and `a` for `(K, J)`, with the
output orbits rotated by half a period. The chains on the orbits of the exchanged end data are
`b` and `a`, read through `TauCeti.SymplecticForm.exchangeOrbitZero` and
`TauCeti.SymplecticForm.exchangeOrbitOne`. -/
theorem pairOfPantsProduct_exchange_apply (hHp : Periodic (H inf) 1)
    [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]
    (a : ω.periodicOrbitsIn (H zero) B → ZMod 2) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.pairOfPantsProduct K J B (contDiff_uncurry_exchangeEndData hH)
        (b ∘ (ω.exchangeOrbitZero H B).symm) (a ∘ (ω.exchangeOrbitOne H B).symm)
        (ω.exchangeOrbitInf H B z) =
      (ω.recenteredPairOfPantsMatrix K' J' 1 hH *ᵥ fun p ↦ a p.1 * b p.2) z := by
  rw [pairOfPantsProduct_apply, mulVec, mulVec, dotProduct, dotProduct]
  refine (Fintype.sum_equiv ((Equiv.prodComm _ _).trans
    ((ω.exchangeOrbitZero H B).prodCongr (ω.exchangeOrbitOne H B))) _ _ fun ⟨x, y⟩ ↦ ?_).symm
  rw [recenteredPairOfPantsMatrix_one_apply hK hJ hHp]
  simp [mul_comm (a x)]

omit hK in
/-- **The end `c = 1` of the input-exchange family is the exchanged product.** Let `H_∞` have
period one in time, and let `J'` be the pullback of `J` along `w ↦ 1 - w`. The operation of the
member `c = 1` of the input-exchange family `TauCeti.Floer.exchangePerturbation H`, with `J'`, sends
`a ⊗ b` to the pair-of-pants product of `b` and `a` for the pair-of-pants datum of the exchanged
Hamiltonians `H_1`, `H_0` and `H_∞(t + 1/2)`, with the output orbits rotated by half a period. -/
theorem pairOfPantsProduct_exchangeEndData_apply (hHp : Periodic (H inf) 1)
    [Fintype (ω.periodicOrbitsIn (H zero) B)] [Fintype (ω.periodicOrbitsIn (H one) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H zero) B)]
    [Fintype (ω.periodicOrbitsIn (exchangeEndData H one) B)]
    (a : ω.periodicOrbitsIn (H zero) B → ZMod 2) (b : ω.periodicOrbitsIn (H one) B → ZMod 2) :
    ω.pairOfPantsProduct (pairOfPantsPerturbation (exchangeEndData H)) J B
        (contDiff_uncurry_exchangeEndData hH)
        (b ∘ (ω.exchangeOrbitZero H B).symm) (a ∘ (ω.exchangeOrbitOne H B).symm)
        (ω.exchangeOrbitInf H B z) =
      (ω.recenteredPairOfPantsMatrix (exchangePerturbation H 1) J' 1 hH *ᵥ
        fun p ↦ a p.1 * b p.2) z :=
  pairOfPantsProduct_exchange_apply (exchangePerturbation_one hHp) hJ hHp a b

end Exchange

end TauCeti.SymplecticForm
