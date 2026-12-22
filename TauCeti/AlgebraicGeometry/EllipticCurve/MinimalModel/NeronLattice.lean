/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Reduced
public import TauCeti.AlgebraicGeometry.EllipticCurve.RealPeriod.ComponentCount
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Discriminant
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GlobalExistence
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Integral

/-!
# The Néron lattice of an elliptic curve over `ℚ`

The period lattice `Λ(W) ⊆ ℂ` of a Weierstrass equation `W` (`WeierstrassCurve.periodLattice`) is
a property of the equation, not of the curve: a change of variables with scaling factor `u`
multiplies it by `u` (`WeierstrassCurve.periodLattice_map_variableChange`). For an elliptic curve
`E` over `ℚ`, the **Néron lattice** `Λ_E` is the period lattice of a **global minimal equation** of
`E`, the lattice of periods of the Néron differential. It is well defined: between two globally
minimal equations every change of variables is defined over `ℤ`, so `u = ±1`, and `-Λ = Λ`.

Here `WeierstrassCurve.neronLattice E` is the period lattice of the reduced minimal model
`WeierstrassCurve.reducedMinimalModel E` over `ℂ`, and the results below show that it is the period
lattice of *every* global minimal equation of `E`, so the choice of the reduced one is only a
normalisation. For an arbitrary equation `E` with `C • E` globally minimal, `Λ_E = u Λ(E)`, and
its covolume, the area of `E(ℂ) ≅ ℂ / Λ_E` for the Néron differential, is `u² covol Λ(E)`. When `E`
has integer coefficients `u` is an integer, so the period lattice of `E` contains the Néron lattice,
with equality exactly when `E` is globally minimal. For instance, `y² = x³ + 16` is an integral
equation of the curve `27a3` (`y² + y = x³`) with `u = 2`, and its period lattice is
`Λ_{27a3} / 2`.

Since `E` is defined over `ℝ`, `Λ_E` is stable under complex conjugation, and it has a positive
least positive real period. With `x` that period and some `y > 0`, it is rectangular,
`Λ_E = ℤ x ⊕ ℤ y i`, when the discriminant of `E` is positive, and rhombic,
`Λ_E = ℤ x ⊕ ℤ (x / 2 + y i)`, when it is negative; the sign of the discriminant is the same for
every equation of `E`.

The discriminant of a global minimal equation has absolute value `|Δ_min(E)|`, the norm of the
minimal discriminant ideal. Since `‖Δ‖ covol⁶` is a homothety invariant of period lattices, for any
`τ` in the upper half-plane with `j(τ) = j(E)` this gives
`|Δ_min(E)| covol(Λ_E)⁶ = (2 π)¹² ‖Δ(τ)‖ (Im τ)⁶`, with `Δ(τ) = η(τ)²⁴`. The area `covol(Λ_E)` is
the Faltings squared norm of the Néron differential, so in logarithms this identity is the period
formula `12 h(E) = log |Δ_min(E)| - log (‖Δ(τ)‖ (Im τ)⁶) - 12 log (2 π)` for the Faltings height
`h(E) = -½ log covol(Λ_E)` of `E`.

## Main definitions

* `WeierstrassCurve.neronLattice E`: the period lattice of the reduced minimal model of an elliptic
  curve `E` over `ℚ`.

## Main results

* `WeierstrassCurve.VariableChange.neronLattice_smul`: the Néron lattice depends only on the
  `ℚ`-isomorphism class of `E`.
* `WeierstrassCurve.neronLattice_eq_map_of_isGlobalMinimal_smul`: if `C • E` is globally minimal,
  the Néron lattice is `u Λ(E)`, with `u` the scaling factor of `C`.
* `WeierstrassCurve.IsGlobalMinimal.neronLattice_eq`: every global minimal equation computes the
  Néron lattice.
* `WeierstrassCurve.covolume_neronLattice_eq`: if `C • E` is globally minimal, the covolume of the
  Néron lattice is `u² covol Λ(E)`.
* `WeierstrassCurve.neronLattice_le_periodLattice` and
  `WeierstrassCurve.periodLattice_eq_neronLattice_iff`: the period lattice of an integral equation
  contains the Néron lattice, with equality exactly when the equation is globally minimal.
* `WeierstrassCurve.neronLattice_eq_periodLattice_map_map`: the Néron lattice is the period lattice
  of the reduced minimal model of `E` over `ℝ`, base changed to `ℂ`.
* `WeierstrassCurve.minimalRealPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod`: the
  real period `Ω_E` of a global minimal equation is the number of real components of `E` times the
  least positive real period of the Néron lattice.
* `WeierstrassCurve.conj_mem_neronLattice_iff`, `WeierstrassCurve.neronLattice_rectangular_of_pos`,
  `WeierstrassCurve.neronLattice_rhombic_of_neg`: the Néron lattice is stable under complex
  conjugation, rectangular for positive discriminant and rhombic for negative discriminant.
* `WeierstrassCurve.absNorm_minimalDiscriminantIdeal_mul_covolume_neronLattice_pow`:
  `|Δ_min(E)| covol(Λ_E)⁶ = (2 π)¹² ‖Δ(τ)‖ (Im τ)⁶` whenever `j(τ) = j(E)`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VI.3–5, VII.1 and VIII.8.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2.
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press,
  1997: the period lattice of a curve over `ℚ`, computed from a minimal equation, and the real
  period as the number of real components times the least positive real period.
* P. Deligne, *Preuve des conjectures de Tate et de Shafarevitch (d'après G. Faltings)*,
  Séminaire Bourbaki 616 (1983/84), Exemple 1.4.
-/

public noncomputable section

open Complex
open scoped ComplexConjugate

namespace WeierstrassCurve

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **The Néron lattice of an elliptic curve over `ℚ`**: the period lattice over `ℂ` of its reduced
minimal model, the lattice of periods of the Néron differential. Every global minimal equation of
`E` has this period lattice (`WeierstrassCurve.IsGlobalMinimal.neronLattice_eq`), and it depends
only on the `ℚ`-isomorphism class of `E` (`WeierstrassCurve.VariableChange.neronLattice_smul`). -/
def neronLattice : Submodule ℤ ℂ :=
  ((reducedMinimalModel E).map (algebraMap ℚ ℂ)).periodLattice

/-- The Néron lattice of `E` is the period lattice of its reduced minimal model. -/
theorem neronLattice_def :
    E.neronLattice = ((reducedMinimalModel E).map (algebraMap ℚ ℂ)).periodLattice :=
  (rfl)

/-- A complex number lies in the Néron lattice of `E` exactly when it is a period of the reduced
minimal model of `E`. -/
theorem mem_neronLattice_iff {z : ℂ} :
    z ∈ E.neronLattice ↔ z ∈ ((reducedMinimalModel E).map (algebraMap ℚ ℂ)).periodLattice :=
  Iff.rfl

/-- The Néron lattice is discrete. -/
instance : DiscreteTopology E.neronLattice :=
  inferInstanceAs (DiscreteTopology ((reducedMinimalModel E).map (algebraMap ℚ ℂ)).periodLattice)

/-- The Néron lattice spans `ℂ` over `ℝ`. -/
instance : IsZLattice ℝ E.neronLattice :=
  inferInstanceAs (IsZLattice ℝ ((reducedMinimalModel E).map (algebraMap ℚ ℂ)).periodLattice)

namespace VariableChange

/-- **The Néron lattice is an isomorphism invariant**: it is unchanged by a change of variables. -/
@[simp]
theorem neronLattice_smul (C : VariableChange ℚ) (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (C • E).neronLattice = E.neronLattice := by
  simp only [neronLattice_def, reducedMinimalModel_smul]

end VariableChange

/-- **The Néron lattice from any global minimal equation**: if a change of variables `C` carries
`E` to a globally minimal equation, the Néron lattice of `E` is `u Λ(E)`, with `u` the scaling
factor of `C` and `Λ(E)` the period lattice of the equation `E` over `ℂ`. -/
theorem neronLattice_eq_map_of_isGlobalMinimal_smul {C : VariableChange ℚ}
    (hC : IsGlobalMinimal ℤ (C • E)) :
    E.neronLattice =
      (E.map (algebraMap ℚ ℂ)).periodLattice.map (LinearMap.mulLeft ℤ ((C.u : ℚ) : ℂ)) := by
  obtain ⟨D, hD⟩ := exists_smul_eq_reducedMinimalModel E
  have hu := abs_u_eq_of_isGlobalMinimal_smul E (D := D) hC
    (by simpa only [hD] using (isReducedMinimal_reducedMinimalModel E).isGlobalMinimal)
  have hΛ : E.neronLattice =
      (E.map (algebraMap ℚ ℂ)).periodLattice.map (LinearMap.mulLeft ℤ ((D.u : ℚ) : ℂ)) := by
    rw [← eq_ratCast (algebraMap ℚ ℂ), ← periodLattice_map_variableChange, neronLattice_def]
    -- `rw [hD]` is not possible here: `periodLattice` also depends on the `IsElliptic` instance.
    congr 2
    exact hD.symm
  rcases abs_eq_abs.mp hu with h' | h'
  · rw [hΛ, h']
  · -- Multiplication by `-u` and by `u` have the same image, since `-Λ(E) = Λ(E)`.
    rw [hΛ, h', Rat.cast_neg, ← Submodule.map_neg (f := LinearMap.mulLeft ℤ ((C.u : ℚ) : ℂ))]
    congr 1
    exact LinearMap.ext fun _ ↦ neg_mul _ _

/-- **Every global minimal equation computes the Néron lattice** of an elliptic curve over `ℚ`. -/
theorem IsGlobalMinimal.neronLattice_eq {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h : IsGlobalMinimal ℤ E) : E.neronLattice = (E.map (algebraMap ℚ ℂ)).periodLattice := by
  have h1 : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E) := by
    simpa only [one_smul] using h
  rw [E.neronLattice_eq_map_of_isGlobalMinimal_smul h1, VariableChange.one_def]
  simp [LinearMap.mulLeft_one]

/-- **The covolume of the Néron lattice from any global minimal equation**: if a change of
variables `C` carries `E` to a globally minimal equation, the covolume of the Néron lattice of `E`
is `u² covol Λ(E)`, with `u` the scaling factor of `C` and `Λ(E)` the period lattice of the
equation `E` over `ℂ`. -/
theorem covolume_neronLattice_eq {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E)) :
    ZLattice.covolume E.neronLattice =
      ((C.u : ℚ) : ℝ) ^ 2 * ZLattice.covolume (E.map (algebraMap ℚ ℂ)).periodLattice := by
  have h := covolume_variableChange_periodLattice (E := E.map (algebraMap ℚ ℂ))
    (C.map (algebraMap ℚ ℂ))
  simp only [map_variableChange, VariableChange.map_u, Units.coe_map, MonoidHom.coe_ofClass,
    eq_ratCast, norm_ratCast, sq_abs] at h
  rw [← h, ← hC.neronLattice_eq]
  -- The covolumes of the two sides are those of the lattices identified by
  -- `VariableChange.neronLattice_smul`; the instance arguments of `ZLattice.covolume` are
  -- propositions.
  congr 1
  exact (VariableChange.neronLattice_smul C E).symm

/-! ### Integral equations -/

/-- **The period lattice of an integral equation contains the Néron lattice**: if `E` has integer
coefficients and `C • E` is globally minimal, the scaling factor `u` of `C` is an integer and
`Λ_E = u Λ(E) ⊆ Λ(E)`. -/
theorem neronLattice_le_periodLattice [IsIntegral ℤ E] :
    E.neronLattice ≤ (E.map (algebraMap ℚ ℂ)).periodLattice := by
  obtain ⟨C, hC⟩ := exists_isGlobalMinimal_smul ℤ E
  obtain ⟨n, hn⟩ := exists_intCast_eq_u_of_isGlobalMinimal_smul E hC
  rw [E.neronLattice_eq_map_of_isGlobalMinimal_smul hC, ← hn]
  rintro _ ⟨z, hz, rfl⟩
  simpa [zsmul_eq_mul] using zsmul_mem hz n

/-- **Among integral equations, the global minimal ones are those whose period lattice is the Néron
lattice**: an equation of `E` with integer coefficients has the Néron lattice as its period lattice
exactly when it is globally minimal. -/
theorem periodLattice_eq_neronLattice_iff [IsIntegral ℤ E] :
    (E.map (algebraMap ℚ ℂ)).periodLattice = E.neronLattice ↔ IsGlobalMinimal ℤ E := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.neronLattice_eq.symm⟩
  obtain ⟨C, hC⟩ := exists_isGlobalMinimal_smul ℤ E
  -- Equal lattices have equal covolumes, so `u² = 1` for the scaling factor `u` of `C`.
  have hcov := E.covolume_neronLattice_eq hC
  have hpos := ZLattice.covolume_pos (E.map (algebraMap ℚ ℂ)).periodLattice
  have heq : ZLattice.covolume E.neronLattice =
      ZLattice.covolume (E.map (algebraMap ℚ ℂ)).periodLattice := by
    congr 1
    exact h.symm
  rw [heq, eq_comm, mul_eq_right₀ hpos.ne', ← sq_abs,
    pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero] at hcov
  rw [← abs_u_eq_one_iff_isGlobalMinimal E hC]
  exact_mod_cast hcov

/-! ### The real structure of the Néron lattice -/

/-- **The Néron lattice is the period lattice of a real equation**: it is the period lattice of the
base change to `ℂ` of the reduced minimal model of `E` over `ℝ`, which is how the theory of real
elliptic curves applies to it. -/
theorem neronLattice_eq_periodLattice_map_map :
    E.neronLattice =
      (((reducedMinimalModel E).map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ)).periodLattice := by
  -- `rw [map_map]` is not possible here: `periodLattice` also depends on the `IsElliptic`
  -- instance.
  simp only [neronLattice_def, map_map,
    Subsingleton.elim ((algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ)) (algebraMap ℚ ℂ)]

/-- **The Néron lattice is stable under complex conjugation.** -/
@[simp]
theorem conj_mem_neronLattice_iff {z : ℂ} : conj z ∈ E.neronLattice ↔ z ∈ E.neronLattice := by
  rw [neronLattice_eq_periodLattice_map_map]
  exact conj_mem_periodLattice_map_algebraMap_iff _

/-- **The least positive real period of the Néron lattice is positive.** -/
theorem leastPositiveRealPeriod_neronLattice_pos : 0 < E.neronLattice.leastPositiveRealPeriod := by
  rw [neronLattice_eq_periodLattice_map_map]
  exact leastPositiveRealPeriod_pos _

/-- **The real period of an elliptic curve over `ℚ` from its Néron lattice**: `Ω_E` is the number
of real components of `E` (`2` if `Δ_E > 0` and `1` otherwise) times the least positive real
period of the Néron lattice `Λ_E`. -/
theorem minimalRealPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod :
    E.minimalRealPeriod =
      (E.baseChange ℝ).realComponentCount * E.neronLattice.leastPositiveRealPeriod := by
  obtain ⟨D, hD⟩ := exists_smul_eq_reducedMinimalModel E
  -- The reduced minimal model is `D • E`, and a change of variables does not change the sign of
  -- the discriminant.
  have hcount : ((reducedMinimalModel E).baseChange ℝ).realComponentCount =
      (E.baseChange ℝ).realComponentCount := by
    rw [← hD, baseChange, baseChange, ← map_variableChange, realComponentCount_variableChange]
  rw [minimalRealPeriod_def, realPeriod_eq_realComponentCount_mul_leastPositiveRealPeriod, hcount,
    neronLattice_eq_periodLattice_map_map]
  -- `rw [baseChange]` is not possible here: `periodLattice` also depends on the `IsElliptic`
  -- instance.
  simp only [baseChange]

/-- **The Néron lattice of a curve of positive discriminant is rectangular**: if `0 < Δ(E)`, then
with `x` the least positive real period of `Λ_E`, there is `y > 0` with `Λ_E = ℤ x ⊕ ℤ y i`. -/
theorem neronLattice_rectangular_of_pos (h : 0 < E.Δ) :
    ∃ y : ℝ, 0 < y ∧ E.neronLattice =
      Submodule.span ℤ {(E.neronLattice.leastPositiveRealPeriod : ℂ), (y : ℂ) * I} := by
  obtain ⟨c, hc, hΔ⟩ := exists_pos_Δ_reducedMinimalModel_eq_mul E
  rw [neronLattice_eq_periodLattice_map_map]
  refine periodLattice_rectangular_of_pos _ ?_
  rw [map_Δ, hΔ, eq_ratCast]
  exact_mod_cast mul_pos hc h

/-- **The Néron lattice of a curve of negative discriminant is rhombic**: if `Δ(E) < 0`, then with
`x` the least positive real period of `Λ_E`, there is `y > 0` with `Λ_E = ℤ x ⊕ ℤ (x / 2 + y i)`. -/
theorem neronLattice_rhombic_of_neg (h : E.Δ < 0) :
    ∃ y : ℝ, 0 < y ∧ E.neronLattice =
      Submodule.span ℤ {(E.neronLattice.leastPositiveRealPeriod : ℂ),
        ((E.neronLattice.leastPositiveRealPeriod / 2 : ℝ) : ℂ) + (y : ℂ) * I} := by
  obtain ⟨c, hc, hΔ⟩ := exists_pos_Δ_reducedMinimalModel_eq_mul E
  rw [neronLattice_eq_periodLattice_map_map]
  refine periodLattice_rhombic_of_neg _ ?_
  rw [map_Δ, hΔ, eq_ratCast]
  exact_mod_cast mul_neg_of_pos_of_neg hc h

/-! ### The minimal discriminant and the covolume -/

open scoped Real UpperHalfPlane in
/-- **The minimal discriminant and the covolume of the Néron lattice**: for an elliptic curve `E`
over `ℚ` and any `τ` in the upper half-plane with `j(τ) = j(E)`,
`|Δ_min(E)| covol(Λ_E)⁶ = (2 π)¹² ‖Δ(τ)‖ (Im τ)⁶`. Here `|Δ_min(E)|` is the norm of the minimal
discriminant ideal of `E` over `ℤ` and `Δ(τ)` is Mathlib's normalized discriminant `η(τ)²⁴`.
Taking logarithms, `-6 log covol(Λ_E) = log |Δ_min(E)| - log φ(τ) - 12 log (2 π)` with
`φ(τ) = ‖Δ(τ)‖ (Im τ)⁶`. -/
theorem absNorm_minimalDiscriminantIdeal_mul_covolume_neronLattice_pow {τ : ℍ}
    (h : (E.j : ℂ) = TauCeti.ModularForm.j τ) :
    (Ideal.absNorm (minimalDiscriminantIdeal ℤ E) : ℝ) * ZLattice.covolume E.neronLattice ^ 6 =
      (2 * π) ^ 12 * τ.discriminantPeterssonMetric := by
  have hj : ((reducedMinimalModel E).map (algebraMap ℚ ℂ)).j = TauCeti.ModularForm.j τ := by
    obtain ⟨C, hC⟩ := exists_smul_eq_reducedMinimalModel E
    -- `rw [← hC]` is not possible here: `j` also depends on the `IsElliptic` instance.
    simp only [map_j, ← hC, variableChange_j, eq_ratCast, h]
  have hΔ : (Ideal.absNorm (minimalDiscriminantIdeal ℤ E) : ℝ) =
      ‖((reducedMinimalModel E).map (algebraMap ℚ ℂ)).Δ‖ := by
    rw [map_Δ, eq_ratCast, norm_ratCast]
    exact_mod_cast absNorm_minimalDiscriminantIdeal E
  rw [hΔ, neronLattice_def]
  exact norm_Δ_mul_covolume_periodLattice_pow_of_j_eq _ hj

end WeierstrassCurve
