/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix.BaseChange
public import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange
public import TauCeti.Geometry.Symplectic.Floer.NovikovRing
public import TauCeti.RingTheory.NovikovSeries.Flat

/-!
# Checks for the integral Floer Novikov ring

The integral Floer Novikov ring `Λ_ℤ` is flat over `ℤ` (`TauCeti.NovikovSeries.flat`), so singular
homology with coefficients in `Λ_ℤ` is `Λ_ℤ ⊗[ℤ] Hₙ(X; ℤ)`. This is the readout
`H_{i+n}(X; Λ_ℤ) ≅ H_{i+n}(X; ℤ) ⊗ Λ_ℤ` of the completed `c₁`-zero PSS comparison of
Barraud–Damian–Humilière–Oancea over the integers. For the same reason the homology of an integral
complex of graded matrices, such as a Morse complex, with its entries read in `Λ_ℤ`, is
`Λ_ℤ ⊗[ℤ]` its integral homology, which is the readout
`TauCeti.Floer.homologyFloerComplexIsoTensorOfChernEqZero` of Floer homology over `ℤ`.
-/

public section

noncomputable section

open AlgebraicTopology TensorProduct

namespace TauCeti.Examples.FloerNovikovRing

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

end TauCeti.Examples.FloerNovikovRing
