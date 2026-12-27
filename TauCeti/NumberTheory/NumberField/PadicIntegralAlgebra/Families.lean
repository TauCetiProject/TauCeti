/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Analytic
public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.Transition

/-!
# Common analytic levels for families of weights

To find a common analytic level it suffices to control the values of the weights on
any topologically generating family of principal units. The finite Frattini quotient
lets us select a finite generating subfamily. We use the depth convention
of Andreatta–Iovita–Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Proposition 2.8.

* `exists_forall_principalCharacterRadius_lt_amiceRadius` gives a single level on a compact
  parameter space. Only the distances from one at the chosen generators need vary continuously.
* `exists_forall_eval_transitionLE_eq_apply_padicPowProdHomeomorph` gives norm-one expansions
  at that level in every deep principal unit chart, compatible with refinement of the level.
  The expansions are pointwise in the parameter. No rigid structure on the parameter is assumed.
-/

public section

namespace TauCeti.NumberField.PadicIntegralAlgebra

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {ι : Type*} {u : ι → principalUnits K p (principalCharacterDepth p)}

/-- A compact family with continuous generator distances strictly below one has a common
Amice bound. Neither completeness nor power multiplicativity is needed for this estimate. -/
theorem exists_forall_principalCharacterRadius_lt_amiceRadius
    {R : Type*} [SeminormedRing R] [IsUltrametricDist R]
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (κ : X → (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (hc : ∀ i, Continuous fun x ↦ ‖(κ x (u i) : R) - 1‖)
    (hlt : ∀ i x, ‖(κ x (u i) : R) - 1‖ < 1) :
    ∃ h, ∀ x, principalCharacterRadius (κ x) < amiceRadius p h := by
  have hU := isUniform_principalUnits (K := K)
    (one_lt_sub_one_mul_of_principalCharacterDepth_le (p := p) Fact.out le_rfl)
  let := hU.isTopologicallyFinitelyGenerated.finite_quotient_proPFrattini p
  let q := QuotientGroup.mk' (proPFrattini p (principalUnits K p (principalCharacterDepth p)))
  obtain ⟨s, hs, hfin, he⟩ := (Set.toFinite (q '' Set.range u)).exists_subset_finite_image_eq
    (f := q) (s := Set.range u) (Set.Subset.refl _)
  let := hfin.to_subtype
  have hgen : (Subgroup.closure (Set.range (Subtype.val : s → _))).topologicalClosure = ⊤ := by
    rw [Subtype.range_coe, topologicallyGenerates_iff_frattiniQuotient hU.isProP, he]
    exact (topologicallyGenerates_iff_frattiniQuotient hU.isProP _).mp hu
  obtain ⟨h, hh⟩ := exists_forall_norm_sub_one_lt_amiceRadius_of_generators
    (p := p) hgen _ (fun x ↦ (κ x).continuous_unitsVal_comp_subtype)
    (fun ⟨v, hv⟩ ↦ by obtain ⟨i, rfl⟩ := hs hv; exact hc i)
    (fun ⟨v, hv⟩ ↦ by obtain ⟨i, rfl⟩ := hs hv; exact hlt i)
  refine ⟨h, fun x ↦ ?_⟩
  obtain ⟨v, hv, he⟩ := exists_norm_sub_one_eq_principalCharacterRadius (κ x)
  rw [← he]
  exact hh x ⟨v, hv⟩

open MvAnalyticStage

/-- A compact family satisfying the generator test admits a common analytic level
in every principal unit chart of depth at least `principalCharacterDepth p`.
Each expansion restricts to finer levels with norm exactly one and unchanged values. -/
theorem exists_forall_eval_transitionLE_eq_apply_padicPowProdHomeomorph
    {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
    [Module ℚ_[p] R] [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
    [NormOneClass R]
    (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]
    (hu : (Subgroup.closure (Set.range u)).topologicalClosure = ⊤)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (κ : X → (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ)
    (hc : ∀ i, Continuous fun x ↦ ‖(κ x (u i) : R) - 1‖)
    (hlt : ∀ i x, ‖(κ x (u i) : R) - 1‖ < 1) :
    ∃ h, ∀ x, ∀ {s : ℕ} (hs : principalCharacterDepth p ≤ s)
      {v : Fin (Module.finrank ℚ K) → principalUnits K p s}
      (hv : (Subgroup.closure (Set.range v)).topologicalClosure = ⊤),
      let hs' := one_lt_sub_one_mul_of_principalCharacterDepth_le Fact.out hs
      ∃ f : MvAnalyticStage p (Fin (Module.finrank ℚ K)) h R, ∀ k (hk : h ≤ k),
        ‖transitionLE S hk f‖ = 1 ∧ ⇑(eval S (transitionLE S hk f)) =
          fun z ↦ ((κ x ((isUniform_principalUnits hs').padicPowProdHomeomorph hv
            (topologicalGeneratorRankNat_principalUnits hs').symm z) : Rˣ) : R) := by
  obtain ⟨h, hh⟩ := exists_forall_principalCharacterRadius_lt_amiceRadius hu κ hc hlt
  refine ⟨h, fun x s hs v hv ↦ ?_⟩
  obtain ⟨f, hf, he⟩ :=
    exists_eval_eq_apply_padicPowProdHomeomorph_of_principalCharacterRadius_lt S (κ x) (hh x) hs hv
  refine ⟨f, fun k hk ↦ ?_⟩
  rw [eval_transitionLE]
  have hzero : eval S f 0 = 1 := by simpa using congrFun he 0
  refine ⟨(norm_transitionLE_eq_of_norm_le_norm_eval S hk (c := f) (z := 0) ?_).trans hf, he⟩
  rw [hf, hzero, norm_one]

end TauCeti.NumberField.PadicIntegralAlgebra
