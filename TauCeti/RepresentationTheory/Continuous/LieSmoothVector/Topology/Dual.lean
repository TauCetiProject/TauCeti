/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Topology
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Real continuous functionals on the smooth-vector topology

A continuous real functional on the word-seminorm space factors through one finite
derived-word jet (`ContRepresentation.LieSmoothSpace.exists_comp_wordJet_eq`). The factor is a
continuous real functional on the whole finite product `BoundedWord ι k → V` of copies of the
ambient normed space, not only on the range of the jet. So a property of maps into `V` that is
preserved by finite products and continuous linear maps, such as smoothness of an orbit, passes
from the coordinates of the jet to the original functional.

First `Seminorm.bound_of_continuous` controls the functional by finitely many
word seminorms. Hahn–Banach then extends its factor on the range of the jet
with `LinearMap.exists_comp_eq_of_norm_le`. Compare van Dijk, Neeb, Salmasian,
and Zellner, [Lemma 1.9](https://jolt.centre-mersenne.org/item/10.5802/jolt.913.pdf)
for the unitary Hilbert-space case.
-/

open scoped ContDiff Manifold

namespace ContRepresentation.LieSmoothSpace

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 V] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι : Type*} [Fintype ι]
  {X : ι → LeftInvariantDerivation I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- A continuous real-linear functional on the word-seminorm space factors through a single
finite word jet. -/
public theorem exists_comp_wordJet_eq (ℓ : StrongDual ℝ (LieSmoothSpace I π X)) :
    ∃ k : ℕ, ∃ L : StrongDual ℝ (BoundedWord ι k → V),
      L.toLinearMap.comp ((wordJet (I := I) (π := π) (X := X) k).restrictScalars ℝ) =
        ℓ.toLinearMap := by
  classical
  let q : SeminormFamily ℝ (LieSmoothSpace I π X) ℕ :=
    fun k ↦ (seminormFamily I π X k).restrictScalars ℝ
  have hq : WithSeminorms q := (withSeminorms I π X).restrictScalars ℝ
  let p := (normSeminorm ℝ ℝ).comp ℓ.toLinearMap
  have hp : Continuous p := by
    have he (z : LieSmoothSpace I π X) : p z = ‖ℓ z‖ := by
      simp only [p, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe]
    exact ℓ.continuous.norm.congr he
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hq p hp
  let k := s.sup id
  let J := (wordJet (I := I) (π := π) (X := X) k).restrictScalars ℝ
  have hsup (z : LieSmoothSpace I π X) : (s.sup q) z ≤ q k z := by
    refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i hi ↦ ?_
    simp only [q, Seminorm.coe_restrictScalars, seminormFamily_apply]
    exact wordSeminorm_mono X (Finset.le_sup (f := id) hi) _
  let D := (C : ℝ) * (Fintype.card (BoundedWord ι k) : ℝ)
  have hbound (z : LieSmoothSpace I π X) : ‖ℓ.toLinearMap z‖ ≤ D * ‖J z‖ :=
    calc
      ‖ℓ.toLinearMap z‖ ≤ (C : ℝ) * (s.sup q) z := by
        simpa only [p, Seminorm.comp_apply, coe_normSeminorm, _root_.smul_apply,
          NNReal.smul_def, smul_eq_mul] using hC z
      _ ≤ (C : ℝ) * q k z := mul_le_mul_of_nonneg_left (hsup z) C.coe_nonneg
      _ ≤ (C : ℝ) * ((Fintype.card (BoundedWord ι k) : ℝ) * ‖J z‖) := by
        have hj : q k z ≤ (Fintype.card (BoundedWord ι k) : ℝ) * ‖J z‖ := by
          simpa only [q, J, Seminorm.coe_restrictScalars, LinearMap.restrictScalars_apply] using
            seminormFamily_le_card_mul_norm_wordJet k z
        exact mul_le_mul_of_nonneg_left hj C.coe_nonneg
      _ = D * ‖J z‖ := (mul_assoc _ _ _).symm
  obtain ⟨L, hL, -⟩ := ℓ.toLinearMap.exists_comp_eq_of_norm_le J (by positivity) hbound
  exact ⟨k, L, hL⟩

end ContRepresentation.LieSmoothSpace
