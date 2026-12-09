/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.OreLocalization
public import TauCeti.Algebra.Cluster.ExchangeData.DegreePrincipalExtension
public import TauCeti.Algebra.Cluster.Seed.CentralFrozenExtension

/-!
# Central principal extensions of seeds

Adding one central frozen coordinate per mutable direction produces a seed in the skew
fraction ring of its quantum torus whose columns are nonzero (hence admissible) and whose
exchange data and form make it a central frozen extension of the original seed.
-/

public section

open nonZeroDivisors

namespace TauCeti.Seed

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing R] [IsDomain R]
  [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

local notation "π" => Finsupp.lcomapDomain (R := ℤ) Sum.inl Sum.inl_injective

/-- The central principal extension in the skew fraction ring of its based torus.
It uses the original polynomials and compatibility weights and extends the form
by zero in each new frozen direction. -/
noncomputable def centralPrincipalExtension (s : Seed c row u B) :
    let T := QuantumTorus R (I ⊕ K →₀ ℤ) u (s.form.comp π π)
    Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ K)) u (OreLocalization T⁰ T) where
  state := s.state.degreePrincipalExtension
  isNormalized := by simpa [ExchangeData.isNormalized_iff] using s.isNormalized
  form := s.form.comp π π
  isAlt a := by rw [LinearMap.BilinForm.comp_apply]; exact s.isAlt _
  weights := s.weights
  compatibility := by
    apply Matrix.isColumnCompatible_iff.mpr
    intro k i
    rw [LinearMap.BilinForm.toMatrix_comp_lcomapDomain_inl, Fintype.sum_sum_type]
    cases i with
    | inl i =>
      simpa [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁] using
        Matrix.isColumnCompatible_iff.mp s.compatibility k i
    | inr j => simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
  chart := BasedChart.oreLocalization u _

/-- The canonical extension has the prescribed enlarged exchange data. -/
@[simp]
theorem centralPrincipalExtension_state (s : Seed c row u B) :
    s.centralPrincipalExtension.state = s.state.degreePrincipalExtension :=
  (rfl)

/-- The canonical extension pulls back the original form along the original coordinates. -/
@[simp]
theorem centralPrincipalExtension_form (s : Seed c row u B) :
    s.centralPrincipalExtension.form = s.form.comp π π :=
  (rfl)

/-- The canonical extension keeps the compatibility weights of the original seed. -/
@[simp]
theorem centralPrincipalExtension_weights (s : Seed c row u B) :
    s.centralPrincipalExtension.weights = s.weights :=
  (rfl)

/-- Each normalized monomial of the canonical extension is the Ore numerator of the
corresponding quantum-torus monomial. -/
@[simp]
theorem val_centralPrincipalExtension_monomial (s : Seed c row u B) (a : I ⊕ K →₀ ℤ) :
    (s.centralPrincipalExtension.chart.monomial a :
      OreLocalization (QuantumTorus R (I ⊕ K →₀ ℤ) u (s.form.comp π π))⁰
        (QuantumTorus R (I ⊕ K →₀ ℤ) u (s.form.comp π π))) =
      OreLocalization.numeratorHom (QuantumTorus.monomial u (s.form.comp π π) a) := by
  dsimp only [centralPrincipalExtension]
  exact BasedChart.val_oreLocalization_monomial a

/-- The canonical central principal extension is a central frozen extension. -/
theorem isCentralFrozenExtension_centralPrincipalExtension (s : Seed c row u B) :
    s.centralPrincipalExtension.IsCentralFrozenExtension s :=
  ⟨s.state.restrictRows_degreePrincipalExtension, rfl⟩

/-- The exchange columns of the central principal extension are linearly independent over
the rationals. -/
theorem linearIndependent_centralPrincipalExtension (s : Seed c row u B) :
    LinearIndependent ℚ
      (s.centralPrincipalExtension.state.exchange.matrix.map (Int.castRingHom ℚ)).col := by
  rw [centralPrincipalExtension_state]
  exact s.state.linearIndependent_degreePrincipalExtension

/-- The frozen diagonal rules out zero columns in the canonical extension. -/
theorem admissible_centralPrincipalExtension (s : Seed c row u B) :
    s.centralPrincipalExtension.Admissible := by
  rw [admissible_iff]
  intro k hk
  exact False.elim (s.state.degree_ne_zero_int k (by simpa using hk (Sum.inr k)))

end TauCeti.Seed
