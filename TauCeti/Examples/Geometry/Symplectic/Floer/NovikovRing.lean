/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix.BaseChange
public import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange
public import TauCeti.Geometry.Symplectic.Floer.Examples.ComplexProjectiveSpace.FubiniStudy
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
public import TauCeti.RingTheory.NovikovSeries.Flat
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing

/-!
# Checks for the Floer Novikov ring

The flatness and homology readout checks are the integral ones. The integral Floer Novikov ring
`Λ_ℤ` is flat over `ℤ` (`TauCeti.NovikovSeries.flat`), so singular homology with coefficients in
`Λ_ℤ` is `Λ_ℤ ⊗[ℤ] Hₙ(X; ℤ)`. This is the readout
`H_{i+n}(X; Λ_ℤ) ≅ H_{i+n}(X; ℤ) ⊗ Λ_ℤ` of the completed `c₁`-zero PSS comparison of
Barraud–Damian–Humilière–Oancea over the integers. For the same reason the homology of an integral
complex of graded matrices, such as a Morse complex, with its entries read in `Λ_ℤ`, is
`Λ_ℤ ⊗[ℤ]` its integral homology, which is the readout
`TauCeti.Floer.homologyFloerComplexIsoTensorOfChernEqZero` of Floer homology over `ℤ`.

The Floer Novikov ring is completed in the direction of the valuation `ν = -ω`: a series may have
infinitely many terms only as `ν` tends to `+∞`. On `CPⁿ⁺¹` with its Fubini–Study form, the class
`ℓ` of a line has area `1`, so the monomial `t = e^ℓ` has `ν(t) = -1` and `t⁻¹ = e^(-ℓ)` has
`ν(t⁻¹) = 1`. The geometric series `∑ₖ t⁻ᵏ` converges, while over nontrivial coefficients
`∑ₖ tᵏ` does not (`TauCeti.NovikovSeries.summable_single_nsmul_pow_iff`). So
`(1 - t⁻¹)⁻¹ = ∑ₖ t⁻ᵏ`, and `1 - t = -(1 - t⁻¹) t` is a unit as well, with inverse `-∑ₖ t⁻⁽ᵏ⁺¹⁾`
(`TauCeti.NovikovSeries.ringInverse_one_sub_single_of_neg`). The completion in the opposite
direction, `ν = ω`, inverts `1 - t` through `∑ₖ tᵏ` instead: the convergent expansion, not the
unit itself, pins the direction of completion.

The period filtration `F^a` of the Floer Novikov ring, by support in `ν ≥ a`, is separated
(`TauCeti.NovikovSeries.iInf_periodFiltration`). For a trivial period group it is the trivial
filtration: `F^a` is the whole ring for `a ≤ 0` and `0` for `a > 0`.
-/

public section

noncomputable section

open AlgebraicTopology TensorProduct

namespace TauCeti.Examples.FloerNovikovRing

open NovikovSeries

/-- The integral Floer Novikov ring is flat over `ℤ`. -/
example {S : Type*} [AddGroup S] (ω : S →+ ℝ) (c : S →+ ℤ) :
    Module.Flat ℤ (Floer.NovikovRing ℤ ω c) :=
  inferInstance

/-- Singular homology with coefficients in the integral Floer Novikov ring `Λ_ℤ` is the extension
of scalars of integral singular homology: `Λ_ℤ ⊗[ℤ] Hₙ(X; ℤ) ≅ Hₙ(X; Λ_ℤ)`. -/
example {S : Type} [AddCommGroup S] (ω : S →+ ℝ) (c : S →+ ℤ) (X : TopCat.{0}) (n : ℕ) :
    ModuleCat.of (Floer.NovikovRing ℤ ω c)
        (Floer.NovikovRing ℤ ω c ⊗[ℤ] ((singularChains ℤ).obj X).homology n) ≅
      ((singularChains (Floer.NovikovRing ℤ ω c)).obj X).homology n :=
  singularHomologyTensorIso ℤ (Floer.NovikovRing ℤ ω c) X n

/-- The homology of an integral complex of graded matrices with its entries read in the integral
Floer Novikov ring `Λ_ℤ` is `Λ_ℤ ⊗[ℤ]` its integral homology: no hypothesis is needed over `ℤ`. -/
example {S : Type} [AddCommGroup S] (ω : S →+ ℝ) (c : S →+ ℤ) {ι : Type} [Fintype ι]
    (e : ι → ℤ) (M : Matrix ι ι ℤ) (hM : ∀ i k, M i k ≠ 0 → e k = e i + 1) (hMM : M * M = 0)
    (a : ℤ) :
    ModuleCat.of (Floer.NovikovRing ℤ ω c)
        (Floer.NovikovRing ℤ ω c ⊗[ℤ] (gradedMatrixComplex e M hM hMM).homology a) ≅
      (gradedMatrixComplex e (M.map (algebraMap ℤ (Floer.NovikovRing ℤ ω c)))
        (gradedMatrix_degree_map hM (map_zero _))
        (gradedMatrix_map_mul_map_eq_zero hMM _)).homology a :=
  gradedMatrixComplexHomologyTensorIso _ e M hM hMM a

/-! ### The direction of completion

Let `γ` be a class of area `1` in the period group, such as the class of a line in `CPⁿ⁺¹` with
its Fubini–Study form
(`TauCeti.Floer.SphericalPeriodGroup.area_projectiveSpaceGenerator_fubiniStudyForm`), and
`t = e^γ`. -/

section Direction

variable {S R : Type*} [AddGroup S] [Ring R] {ω : S →+ ℝ} {c : S →+ ℤ}
  {γ : Floer.PeriodGroup ω c}

/-- The monomial `t⁻¹ = e^(-γ)` has valuation `ν(t⁻¹) = 1`. -/
example (hγ : Floer.PeriodGroup.area ω c γ = 1) : (-Floer.PeriodGroup.area ω c) (-γ) = 1 := by
  simp [hγ]

/-- The geometric series `∑ₖ t⁻ᵏ` converges in the Floer Novikov ring. -/
example (hγ : Floer.PeriodGroup.area ω c γ = 1) :
    Summable fun k : ℕ => (single (k • -γ) (1 : R) : Floer.NovikovRing R ω c) := by
  simpa using summable_single_nsmul_pow (N := -Floer.PeriodGroup.area ω c) (g := -γ)
    (by simp [hγ]) (1 : R)

/-- The geometric series `∑ₖ tᵏ` does not converge in the Floer Novikov ring. -/
example [Nontrivial R] (hγ : Floer.PeriodGroup.area ω c γ = 1) :
    ¬ Summable fun k : ℕ => (single (k • γ) (1 : R) : Floer.NovikovRing R ω c) := by
  simpa using (summable_single_nsmul_pow_iff (N := -Floer.PeriodGroup.area ω c) (g := γ)
    (r := (1 : R))).not.2 (by simp [hγ, not_isNilpotent_one])

/-- `(1 - t⁻¹)⁻¹ = ∑ₖ t⁻ᵏ` in the Floer Novikov ring. -/
example (hγ : Floer.PeriodGroup.area ω c γ = 1) :
    Ring.inverse (1 - single (-γ) 1 : Floer.NovikovRing R ω c) = ∑' k : ℕ, single (k • -γ) 1 := by
  simpa using ringInverse_one_sub_single (N := -Floer.PeriodGroup.area ω c) (g := -γ)
    (by simp [hγ]) (1 : R)

/-- `1 - t` is a unit of the Floer Novikov ring, with inverse `-∑ₖ t⁻⁽ᵏ⁺¹⁾`, although over
nontrivial coefficients the geometric series `∑ₖ tᵏ` diverges. -/
example (hγ : Floer.PeriodGroup.area ω c γ = 1) :
    Ring.inverse (1 - single γ 1 : Floer.NovikovRing R ω c) =
      -∑' k : ℕ, single ((k + 1) • -γ) 1 := by
  simpa using ringInverse_one_sub_single_of_neg (N := -Floer.PeriodGroup.area ω c) (g := γ)
    (by simp [hγ]) (1 : Rˣ)

/-- The completion in the opposite direction, with valuation `ν = ω`, inverts `1 - t` through the
other geometric series, `(1 - t)⁻¹ = ∑ₖ tᵏ`. -/
example (hγ : Floer.PeriodGroup.area ω c γ = 1) :
    Ring.inverse (1 - single γ 1 : NovikovSeries R (Floer.PeriodGroup ω c)
      (Floer.PeriodGroup.area ω c)) = ∑' k : ℕ, single (k • γ) 1 := by
  simpa using ringInverse_one_sub_single (N := Floer.PeriodGroup.area ω c) (g := γ)
    (by simp [hγ]) (1 : R)

/-- The period filtration of the Floer Novikov ring is separated. -/
example : ⨅ C, periodFiltration R (-Floer.PeriodGroup.area ω c) C = ⊥ :=
  iInf_periodFiltration R _

end Direction

/-- On `CPⁿ⁺¹` with its Fubini–Study form, for `t = e^ℓ` the monomial of the class `ℓ` of a line,
`1 - t` is a unit of the Floer Novikov ring with inverse `-∑ₖ t⁻⁽ᵏ⁺¹⁾`. -/
example {n : ℕ} {R : Type*} [Ring R] :
    Ring.inverse (1 - single (Floer.SphericalPeriodGroup.projectiveSpaceGenerator
        (homologySphereIntegralHom (ComplexProjectiveSpace.isSmoothForm_fubiniStudyForm (n + 1))
          (ComplexProjectiveSpace.mextDeriv_fubiniStudyForm (n + 1)))
        (SmoothTwoForm.IsNondegenerate.homologyFirstChernHom
          (ComplexProjectiveSpace.isSymplectic_fubiniStudyForm (n := n + 1)).isNondegenerate)
        (ComplexProjectiveSpace.affineUnitVector 1 0) n.add_one_ne_zero) (1 : R) :
          Floer.NovikovRing R _ _) =
      -∑' k : ℕ, single ((k + 1) • -Floer.SphericalPeriodGroup.projectiveSpaceGenerator
        (homologySphereIntegralHom (ComplexProjectiveSpace.isSmoothForm_fubiniStudyForm (n + 1))
          (ComplexProjectiveSpace.mextDeriv_fubiniStudyForm (n + 1)))
        (SmoothTwoForm.IsNondegenerate.homologyFirstChernHom
          (ComplexProjectiveSpace.isSymplectic_fubiniStudyForm (n := n + 1)).isNondegenerate)
        (ComplexProjectiveSpace.affineUnitVector 1 0) n.add_one_ne_zero) 1 := by
  simpa using ringInverse_one_sub_single_of_neg (by simp) (1 : Rˣ)

/-! ### The period filtration for a trivial period group -/

/-- For a trivial period group the period filtration `F^a` of the Floer Novikov ring is the whole
ring for `a ≤ 0`. -/
example {S R : Type*} [AddGroup S] [Ring R] (ω : S →+ ℝ) (c : S →+ ℤ)
    [Subsingleton (Floer.PeriodGroup ω c)] {C : ℝ} (hC : C ≤ 0) :
    periodFiltration R (-Floer.PeriodGroup.area ω c) C = ⊤ :=
  periodFiltration_eq_top_of_forall_le fun h => by simpa [Subsingleton.elim h 0] using hC

/-- For a trivial period group the period filtration `F^a` of the Floer Novikov ring is `0` for
`a > 0`. -/
example {S R : Type*} [AddGroup S] [Ring R] (ω : S →+ ℝ) (c : S →+ ℤ)
    [Subsingleton (Floer.PeriodGroup ω c)] {C : ℝ} (hC : 0 < C) :
    periodFiltration R (-Floer.PeriodGroup.area ω c) C = ⊥ :=
  periodFiltration_eq_bot_of_forall_lt fun h => by simpa [Subsingleton.elim h 0] using hC

end TauCeti.Examples.FloerNovikovRing
