/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Principal
public import TauCeti.Algebra.Cluster.Laurent.FrozenOrder
public import TauCeti.Algebra.Cluster.Laurent.Specialization
public import TauCeti.Algebra.Cluster.Seed.Laurent.Classical
public import TauCeti.Algebra.Cluster.Seed.Regular
public import TauCeti.Algebra.Cluster.YSeed.Principal.Point
public import TauCeti.Algebra.MvPolynomial.Laurent.Sum

import Mathlib.Data.Rat.Cast.CharZero
import TauCeti.Algebra.Cluster.ExchangeMatrix.Compatibility
import TauCeti.Algebra.Group.Units.Basic

/-!
# Classical seeds at unit parameter and principal Laurent expansions

At unit parameter `u = 1`, the alternating form and compatibility weights of a seed do not
affect its Laurent chart, exchange elements, mutation paths, or generated algebras. Replacing
the form by zero (`Seed.withZeroForm`) yields an isomorphic mutation tree and identifies the
cluster variables, cluster algebras, upper cluster algebras, and upper bounds of any two seeds
sharing the same exchange data and Laurent chart.

The classical Laurent expansion `Seed.classicalLaurentExpansion` of reachable coordinates, with
nonnegative frozen exponents, is imported from `TauCeti.Algebra.Cluster.Seed.Laurent.Classical`;
this file applies it to the binary and principal seeds. For a geometric binary seed over `ℤ` in
the polynomial fraction field (`Seed.classicalBinary`), the reachable mutable coordinates agree with
the subtraction-free geometric coordinates of `YSeed.subtractionFreeCoordinate`. Specializing to
the principal extension gives `Seed.classicalPrincipal` and the unique integral Laurent
representatives `ExchangeMatrix.principalLaurent`, which are nonzero, satisfy the integral
exchange recurrence (`ExchangeMatrix.principalLaurent_append_singleton_mul`), are polynomial in
the principal coefficient variables, and regroup cleanly over `ℤ[u_i]`.

For a coefficient semifield `P` and a matrix without frozen rows, specializing the principal
coefficient variables of `principalLaurent` to `y : K → P` and dividing by the realized
F-polynomial value gives the formal normalized representative
`ExchangeMatrix.normalizedLaurent B y w j` over `ℤ[P]`, compatible with coefficient-semifield
homomorphisms (`ExchangeMatrix.mapRingHom_normalizedLaurent`).

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  Theorem 3.1.
* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double Bruhat
  cells*, Duke Math. J. 126 (2005), Theorem 1.5 and Corollary 1.12.
* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math.
  154 (2003), Proposition 11.2.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §2, Proposition 3.6 and Theorem 3.7.
-/

public section

noncomputable section

namespace TauCeti

namespace Seed

section FormIndependence

variable {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Fintype I]
  [DecidableEq I] {c : CoefficientSystem 𝕂 R} {row : K ↪ I} [Semiring B] [Algebra R B]

/-- Replace the compatible form and weights of a seed at unit parameter `1` by zero, retaining
the exchange data and Laurent chart. -/
def withZeroForm (s : Seed c row 1 B) : Seed c row 1 B :=
  ofLaurentChart s.state s.isNormalized s.laurentChart s.laurentChart_injective

@[simp]
theorem withZeroForm_state (s : Seed c row 1 B) : s.withZeroForm.state = s.state :=
  ofLaurentChart_state _ _ _ _

@[simp]
theorem withZeroForm_form (s : Seed c row 1 B) : s.withZeroForm.form = 0 :=
  ofLaurentChart_form _ _ _ _

@[simp]
theorem withZeroForm_weights (s : Seed c row 1 B) : s.withZeroForm.weights = 0 :=
  ofLaurentChart_weights _ _ _ _

@[simp]
theorem laurentChart_withZeroForm (s : Seed c row 1 B) :
    s.withZeroForm.laurentChart = s.laurentChart :=
  laurentChart_ofLaurentChart _ _ _ _

/-- Seeds at unit parameter `1` with the same Laurent chart share all normalized monomials. -/
theorem monomial_eq_of_laurentChart_eq {s₁ s₂ : Seed c row 1 B}
    (hchart : s₁.laurentChart = s₂.laurentChart) (a : I →₀ ℤ) :
    s₁.chart.monomial a = s₂.chart.monomial a := by
  apply Units.ext
  have h := congrArg (fun f : LaurentRing R I →ₐ[R] B ↦ f (AddMonoidAlgebra.single a 1)) hchart
  simpa only [laurentChart_single, one_smul] using h

/-- Zeroing the form preserves every normalized chart monomial. -/
@[simp]
theorem withZeroForm_monomial (s : Seed c row 1 B) (a : I →₀ ℤ) :
    s.withZeroForm.chart.monomial a = s.chart.monomial a :=
  monomial_eq_of_laurentChart_eq s.laurentChart_withZeroForm a

/-- Zeroing the form preserves every exchange element. -/
@[simp]
theorem exchangeElement_withZeroForm (s : Seed c row 1 B) (k : K) :
    s.withZeroForm.exchangeElement k = s.exchangeElement k := by
  simp [exchangeElement_def]

/-- Two seeds at unit parameter `1` with the same state and Laurent chart become equal once
their forms are zeroed. -/
theorem withZeroForm_eq_of_state_eq_of_laurentChart_eq {s₁ s₂ : Seed c row 1 B}
    (hstate : s₁.state = s₂.state) (hchart : s₁.laurentChart = s₂.laurentChart) :
    s₁.withZeroForm = s₂.withZeroForm := by
  refine Seed.ext (by simp [hstate]) (by simp) fun a ↦ ?_
  simpa only [withZeroForm_monomial] using monomial_eq_of_laurentChart_eq hchart a

/-- Seeds at unit parameter `1` with the same state and Laurent chart have the same exchange
elements. -/
theorem exchangeElement_eq_of_state_eq_of_laurentChart_eq {s₁ s₂ : Seed c row 1 B}
    (hstate : s₁.state = s₂.state) (hchart : s₁.laurentChart = s₂.laurentChart) (k : K) :
    s₁.exchangeElement k = s₂.exchangeElement k := by
  simp [exchangeElement_def, hstate, monomial_eq_of_laurentChart_eq hchart]

/-- Seeds at unit parameter `1` with the same Laurent chart generate the same chart algebras. -/
theorem chartAlgebra_eq_of_laurentChart_eq {s₁ s₂ : Seed c row 1 B}
    (hchart : s₁.laurentChart = s₂.laurentChart) (S : Set {i : I // i ∉ Set.range row}) :
    s₁.chartAlgebra S = s₂.chartAlgebra S := by
  simp [chartAlgebra_def, monomial_eq_of_laurentChart_eq hchart]

variable [DecidableEq K]

/-- Zeroing the form commutes with one-step mutation. -/
theorem IsMutation.withZeroForm {s t : Seed c row 1 B} {k : K} (h : s.IsMutation k t) :
    s.withZeroForm.IsMutation k t.withZeroForm where
  state_eq := by simp [h.state_eq]
  formMatrix_eq := by
    simp only [formMatrix_def, withZeroForm_form, map_zero, formMutation_zero]
  coordinate_eq := by simpa only [withZeroForm_monomial, exchangeElement_withZeroForm] using
    h.coordinate_eq
  coordinate_eq_of_ne i hi := by simp only [withZeroForm_monomial, h.coordinate_eq_of_ne i hi]

/-- A mutation of `s.withZeroForm` lifts uniquely to a mutation of `s`. -/
theorem IsMutation.existsUnique_of_withZeroForm {s u : Seed c row 1 B} {k : K}
    (h : s.withZeroForm.IsMutation k u) : ∃! t, s.IsMutation k t ∧ t.withZeroForm = u := by
  have hu : IsUnit (s.exchangeElement k) := by
    simpa only [exchangeElement_withZeroForm] using h.isUnit_exchangeElement
  let t := s.mutation k hu
  have ht : s.IsMutation k t := s.isMutation_mutation k hu
  refine ⟨t, ⟨ht, (ht.withZeroForm.eq h)⟩, fun t' ⟨ht', _⟩ ↦ ht'.eq ht⟩

/-- Zeroing the form commutes with admitted mutation words. -/
theorem IsMutationWord.withZeroForm {s t : Seed c row 1 B} {w : List K}
    (h : s.IsMutationWord w t) : s.withZeroForm.IsMutationWord w t.withZeroForm := by
  induction h with
  | nil => exact .nil _
  | cons hk _ ih => exact .cons hk.withZeroForm ih

/-- An admitted mutation word from `s.withZeroForm` lifts to `s`. -/
theorem IsMutationWord.exists_of_withZeroForm {s u : Seed c row 1 B} {w : List K}
    (h : s.withZeroForm.IsMutationWord w u) : ∃ t, s.IsMutationWord w t ∧ t.withZeroForm = u := by
  generalize hs0 : s.withZeroForm = s₀ at h
  induction h generalizing s with
  | nil => exact ⟨s, .nil s, hs0⟩
  | @cons _ b u k w hkb _ ih =>
    subst hs0
    obtain ⟨t₁, ht₁, heq₁⟩ := hkb.existsUnique_of_withZeroForm.exists
    obtain ⟨t₂, ht₂, heq₂⟩ := ih heq₁
    exact ⟨t₂, .cons ht₁ ht₂, heq₂⟩

/-- Zeroing the form commutes with seed reachability. -/
theorem Reachable.withZeroForm {s t : Seed c row 1 B} (h : s.Reachable t) :
    s.withZeroForm.Reachable t.withZeroForm := by
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp h
  exact hw.withZeroForm.reachable

/-- Any seed reachable from `s.withZeroForm` lifts to a seed reachable from `s`. -/
theorem Reachable.exists_of_withZeroForm {s u : Seed c row 1 B} (h : s.withZeroForm.Reachable u) :
    ∃ t, s.Reachable t ∧ t.withZeroForm = u := by
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp h
  obtain ⟨t, ht, htu⟩ := hw.exists_of_withZeroForm
  exact ⟨t, ht.reachable, htu⟩

/-- Admitted mutation words transport between seeds at unit parameter `1` with the same state
and Laurent chart, preserving the target state and Laurent chart. -/
theorem IsMutationWord.exists_of_state_eq_of_laurentChart_eq {s₁ s₂ t₁ : Seed c row 1 B}
    {w : List K} (h : s₁.IsMutationWord w t₁) (hstate : s₁.state = s₂.state)
    (hchart : s₁.laurentChart = s₂.laurentChart) :
    ∃ t₂, s₂.IsMutationWord w t₂ ∧ t₁.state = t₂.state ∧ t₁.laurentChart = t₂.laurentChart := by
  have hw := h.withZeroForm
  rw [withZeroForm_eq_of_state_eq_of_laurentChart_eq hstate hchart] at hw
  obtain ⟨t₂, ht₂, heq⟩ := hw.exists_of_withZeroForm
  refine ⟨t₂, ht₂, ?_, ?_⟩
  · simpa only [withZeroForm_state] using congrArg Seed.state heq.symm
  · simpa only [laurentChart_withZeroForm] using congrArg Seed.laurentChart heq.symm

/-- Zeroing the form preserves the set of cluster variables. -/
@[simp]
theorem clusterVariables_withZeroForm (s : Seed c row 1 B) :
    s.withZeroForm.clusterVariables = s.clusterVariables := by
  ext v
  simp only [mem_clusterVariables_iff]
  constructor
  · rintro ⟨u, hu, k, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hu.exists_of_withZeroForm
    exact ⟨t, ht, k, by simp⟩
  · rintro ⟨t, ht, k, rfl⟩
    exact ⟨t.withZeroForm, ht.withZeroForm, k, by simp⟩

/-- Seeds at unit parameter `1` with the same state and Laurent chart have the same cluster
variables. -/
theorem clusterVariables_eq_of_state_eq_of_laurentChart_eq {s₁ s₂ : Seed c row 1 B}
    (hstate : s₁.state = s₂.state) (hchart : s₁.laurentChart = s₂.laurentChart) :
    s₁.clusterVariables = s₂.clusterVariables := by
  rw [← s₁.clusterVariables_withZeroForm, ← s₂.clusterVariables_withZeroForm,
    withZeroForm_eq_of_state_eq_of_laurentChart_eq hstate hchart]

/-- Zeroing the form preserves the cluster algebra. -/
@[simp]
theorem clusterAlgebra_withZeroForm (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.withZeroForm.clusterAlgebra S = s.clusterAlgebra S := by
  rw [clusterAlgebra_eq_sup_frozenAlgebra, clusterAlgebra_eq_sup_frozenAlgebra,
    clusterVariables_withZeroForm, frozenAlgebra_def, frozenAlgebra_def]
  simp only [withZeroForm_monomial]

/-- Seeds at unit parameter `1` with the same state and Laurent chart have the same cluster
algebra. -/
theorem clusterAlgebra_eq_of_state_eq_of_laurentChart_eq {s₁ s₂ : Seed c row 1 B}
    (hstate : s₁.state = s₂.state) (hchart : s₁.laurentChart = s₂.laurentChart)
    (S : Set {i : I // i ∉ Set.range row}) :
    s₁.clusterAlgebra S = s₂.clusterAlgebra S := by
  rw [← s₁.clusterAlgebra_withZeroForm S, ← s₂.clusterAlgebra_withZeroForm S,
    withZeroForm_eq_of_state_eq_of_laurentChart_eq hstate hchart]

/-- Zeroing the form preserves the upper cluster algebra. -/
@[simp]
theorem upperClusterAlgebra_withZeroForm (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.withZeroForm.upperClusterAlgebra S = s.upperClusterAlgebra S := by
  ext x
  simp only [mem_upperClusterAlgebra]
  refine ⟨fun h t ht ↦ ?_, fun h u hu ↦ ?_⟩
  · simpa only [chartAlgebra_eq_of_laurentChart_eq (laurentChart_withZeroForm t)] using
      h t.withZeroForm ht.withZeroForm
  · obtain ⟨t, ht, rfl⟩ := hu.exists_of_withZeroForm
    simpa only [chartAlgebra_eq_of_laurentChart_eq (laurentChart_withZeroForm t)] using h t ht

/-- Seeds at unit parameter `1` with the same state and Laurent chart have the same upper
cluster algebra. -/
theorem upperClusterAlgebra_eq_of_state_eq_of_laurentChart_eq {s₁ s₂ : Seed c row 1 B}
    (hstate : s₁.state = s₂.state) (hchart : s₁.laurentChart = s₂.laurentChart)
    (S : Set {i : I // i ∉ Set.range row}) :
    s₁.upperClusterAlgebra S = s₂.upperClusterAlgebra S := by
  rw [← s₁.upperClusterAlgebra_withZeroForm S, ← s₂.upperClusterAlgebra_withZeroForm S,
    withZeroForm_eq_of_state_eq_of_laurentChart_eq hstate hchart]

/-- Zeroing the form preserves the one-step upper bound. -/
@[simp]
theorem upperBound_withZeroForm (s : Seed c row 1 B)
    (S : Set {i : I // i ∉ Set.range row}) :
    s.withZeroForm.upperBound S = s.upperBound S := by
  ext x
  simp only [mem_upperBound, chartAlgebra_eq_of_laurentChart_eq (laurentChart_withZeroForm s)]
  refine and_congr_right fun _ ↦ ⟨fun h k t ht ↦ ?_, fun h k u hu ↦ ?_⟩
  · simpa only [chartAlgebra_eq_of_laurentChart_eq (laurentChart_withZeroForm t)] using
      h k t.withZeroForm ht.withZeroForm
  · obtain ⟨t, ht, rfl⟩ := hu.existsUnique_of_withZeroForm.exists
    simpa only [chartAlgebra_eq_of_laurentChart_eq (laurentChart_withZeroForm t)] using h k t ht

/-- Seeds at unit parameter `1` with the same state and Laurent chart have the same one-step
upper bound. -/
theorem upperBound_eq_of_state_eq_of_laurentChart_eq {s₁ s₂ : Seed c row 1 B}
    (hstate : s₁.state = s₂.state) (hchart : s₁.laurentChart = s₂.laurentChart)
    (S : Set {i : I // i ∉ Set.range row}) :
    s₁.upperBound S = s₂.upperBound S := by
  rw [← s₁.upperBound_withZeroForm S, ← s₂.upperBound_withZeroForm S,
    withZeroForm_eq_of_state_eq_of_laurentChart_eq hstate hchart]

end FormIndependence

section ClassicalBinary

variable {K J : Type*} [Fintype K] [Fintype J] [DecidableEq K] [DecidableEq J]

/-- The canonical geometric binary seed over `ℤ` in the polynomial fraction field. -/
def classicalBinary (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) :
    Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1
      (FractionRing (MvPolynomial (K ⊕ J) ℤ)) :=
  ofLaurentChart (ExchangeData.binary B) (ExchangeData.isNormalized_trivial _)
    LaurentRing.toPolynomialFractionRing LaurentRing.toPolynomialFractionRing_injective

@[simp]
theorem classicalBinary_state (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) :
    (classicalBinary B).state = ExchangeData.binary B :=
  ofLaurentChart_state _ _ _ _

@[simp]
theorem classicalBinary_form (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) :
    (classicalBinary B).form = 0 :=
  ofLaurentChart_form _ _ _ _

@[simp]
theorem classicalBinary_weights (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) :
    (classicalBinary B).weights = 0 :=
  ofLaurentChart_weights _ _ _ _

@[simp]
theorem laurentChart_classicalBinary (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) :
    (classicalBinary B).laurentChart = LaurentRing.toPolynomialFractionRing :=
  laurentChart_ofLaurentChart _ _ _ _

@[simp]
theorem val_classicalBinary_coordinate (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J))
    (i : K ⊕ J) :
    ((classicalBinary B).chart.monomial (Finsupp.single i 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) =
      algebraMap (MvPolynomial (K ⊕ J) ℤ) _ (MvPolynomial.X i) := by
  have h := congrArg (fun f : LaurentRing ℤ (K ⊕ J) →ₐ[ℤ] FractionRing (MvPolynomial (K ⊕ J) ℤ) ↦
    f (LaurentRing.X i)) (laurentChart_classicalBinary B)
  simpa only [laurentChart_X, LaurentRing.toPolynomialFractionRing_X] using h

/-- The canonical binary seed generates the polynomial fraction field. -/
theorem isGenerating_classicalBinary (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) :
    (classicalBinary B).IsGenerating := by
  let _ : Algebra (LaurentRing ℤ (K ⊕ J)) (FractionRing (MvPolynomial (K ⊕ J) ℤ)) :=
    LaurentRing.toPolynomialFractionRing.toRingHom.toAlgebra
  have _ : IsFractionRing (LaurentRing ℤ (K ⊕ J)) (FractionRing (MvPolynomial (K ⊕ J) ℤ)) :=
    LaurentRing.isFractionRing_toPolynomialFractionRing
  let e0 : TotalQuotient (LaurentRing ℤ (K ⊕ J)) ≃ₐ[LaurentRing ℤ (K ⊕ J)]
      FractionRing (MvPolynomial (K ⊕ J) ℤ) :=
    IsLocalization.algEquiv (nonZeroDivisors (LaurentRing ℤ (K ⊕ J))) _ _
  refine (isGenerating_iff _).mpr ⟨AlgEquiv.ofCommutes e0.toRingEquiv fun n ↦ ?_, fun p ↦ ?_⟩
  · have halg : algebraMap ℤ (TotalQuotient (LaurentRing ℤ (K ⊕ J))) n =
        algebraMap (LaurentRing ℤ (K ⊕ J)) _ (algebraMap ℤ _ n) :=
      IsScalarTower.algebraMap_apply ℤ (LaurentRing ℤ (K ⊕ J)) _ n
    rw [AlgEquiv.coe_toRingEquiv, halg, e0.commutes]
    exact LaurentRing.toPolynomialFractionRing.commutes n
  · rw [laurentChart_classicalBinary, AlgEquiv.ofCommutes_apply, AlgEquiv.coe_toRingEquiv,
      e0.commutes]
    rw [RingHom.algebraMap_toAlgebra]
    exact congrFun (AlgHom.coe_toRingHom LaurentRing.toPolynomialFractionRing) p

/-- The canonical binary seed in the polynomial fraction field is admissible. -/
@[simp]
theorem admissible_classicalBinary (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) :
    (classicalBinary B).Admissible := by
  refine admissible_of_isBinary (classicalBinary B)
    (by rw [classicalBinary_state]; exact ExchangeData.isBinary_binary B) ?_
  refine IsUnit.mk0 (algebraMap ℤ (FractionRing (MvPolynomial (K ⊕ J) ℤ)) 2) ?_
  rw [IsScalarTower.algebraMap_apply ℤ (MvPolynomial (K ⊕ J) ℤ), MvPolynomial.algebraMap_eq]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (K ⊕ J) ℤ)
    (FractionRing (MvPolynomial (K ⊕ J) ℤ)))).mpr
    (MvPolynomial.C_ne_zero.mpr (by decide : (2 : ℤ) ≠ 0))

/-- Every finite mutation word acts uniquely on the canonical binary seed. -/
theorem existsUnique_isMutationWord_classicalBinary
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (w : List K) :
    ∃! t, (classicalBinary B).IsMutationWord w t :=
  let s₀ : {s : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1
      (FractionRing (MvPolynomial (K ⊕ J) ℤ)) | s.Admissible} :=
    ⟨classicalBinary B, admissible_classicalBinary B⟩
  ⟨(isTotal_admissible.mutationWord s₀ w).val,
    isTotal_admissible.isMutationWord_mutationWord s₀ w,
    fun _ ht ↦ ((isTotal_admissible.isMutationWord_iff s₀ _ w).mp ht).symm⟩

private theorem isMutationWord_classicalBinary_state
    {B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)} {w : List K}
    {t : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1
      (FractionRing (MvPolynomial (K ⊕ J) ℤ))}
    (h : (classicalBinary B).IsMutationWord w t) :
    t.state = ExchangeData.binary (B.mutationWord w) := by
  rw [h.state_eq, classicalBinary_state,
    ExchangeData.mutationWord_binary (CoefficientSystem.isNormalized_trivial _) B w]

private theorem prod_classicalBinary_pow_toNat
    {B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)} {w : List K}
    {t₁ : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1
      (FractionRing (MvPolynomial (K ⊕ J) ℤ))}
    (h₁ : (classicalBinary B).IsMutationWord w t₁) (k : K) (ε : ℤ)
    (ih : ∀ j, (t₁.chart.monomial (Finsupp.single (Sum.inl j) 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) =
      QsfZero.toFractionRing (K ⊕ J)
        ((B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
          w j))
    [instF : Fintype {i : K ⊕ J // i ≠ (Function.Embedding.inl : K ↪ K ⊕ J) k}] :
    (∏ i : {i : K ⊕ J // i ≠ (Function.Embedding.inl : K ↪ K ⊕ J) k},
      (t₁.chart.monomial (Finsupp.single i.val 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) ^
          (ε * (B.mutationWord w).matrix i.val k)⁺.toNat) =
      QsfZero.toFractionRing (K ⊕ J)
        ((∏ i : K ⊕ J, Sum.elim (fun j ↦
          (B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
            w j) (fun f ↦ Qsf.X (Sum.inr f)) i ^
            (ε * ((B.toTropicalYSeed
              B.hasFiniteFrozenColumnSupport_of_finite).mutationWord w).toExtendedMatrix.matrix
                i k)⁺ : Qsf (K ⊕ J)) : QsfZero (K ⊕ J)) := by
  let sY := B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite
  have hmat : (sY.mutationWord w).toExtendedMatrix = B.mutationWord w := by
    rw [YSeed.toExtendedMatrix_mutationWord, ExchangeMatrix.toExtendedMatrix_toTropicalYSeed]
  let factor (i : K ⊕ J) :=
    (t₁.chart.monomial (Finsupp.single i 1) : FractionRing (MvPolynomial (K ⊕ J) ℤ)) ^
      (ε * (B.mutationWord w).matrix i k)⁺.toNat
  have hpivot : factor ((Function.Embedding.inl : K ↪ K ⊕ J) k) = 1 := by
    dsimp only [factor]
    rw [ExchangeMatrix.matrix_row_self, mul_zero, posPart_zero, Int.toNat_zero, pow_zero]
  -- Match prod_subtype using the named factor and the given subtype enumeration.
  change (∏ i : {i : K ⊕ J // i ≠ (Function.Embedding.inl : K ↪ K ⊕ J) k}, factor i) = _
  rw [← Finset.prod_subtype (F := instF)
    (Finset.univ.erase ((Function.Embedding.inl : K ↪ K ⊕ J) k)) (by simp) factor,
    Finset.prod_erase Finset.univ hpivot]
  rw [Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [factor]
  have hrw (u : Qsf (K ⊕ J)) (m : ℤ) :
      QsfZero.toFractionRing (K ⊕ J) ((u ^ m⁺ : Qsf (K ⊕ J)) : QsfZero (K ⊕ J)) =
        (QsfZero.toFractionRing (K ⊕ J) (u : QsfZero (K ⊕ J))) ^ m⁺.toNat := by
    rw [Units.val_zpow_eq_pow_toNat u (posPart_nonneg m), map_pow]
  cases i with
  | inl i =>
    rw [hrw, ih i, hmat]
    simp only [Sum.elim_inl]
  | inr f =>
    have hf : t₁.chart.monomial (Finsupp.single (Sum.inr f) 1) =
        (classicalBinary B).chart.monomial (Finsupp.single (Sum.inr f) 1) :=
      h₁.reachable.frozen_coordinate_eq (by simp)
    rw [hrw, hf, hmat, val_classicalBinary_coordinate]
    simp

private theorem aeval_classicalBinary_exchangeNumerator
    {B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)} {w : List K}
    {t₁ : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1
      (FractionRing (MvPolynomial (K ⊕ J) ℤ))}
    (h₁ : (classicalBinary B).IsMutationWord w t₁) (k : K)
    (ih : ∀ j, (t₁.chart.monomial (Finsupp.single (Sum.inl j) 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) =
      QsfZero.toFractionRing (K ⊕ J)
        ((B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
          w j)) :
    (LaurentRing.aeval fun i ↦ t₁.chart.monomial (Finsupp.single i.val 1))
        (ExchangeData.exchangeNumerator (CoefficientSystem.trivial ℤ) t₁.state k) =
      QsfZero.toFractionRing (K ⊕ J)
        (((∏ i : K ⊕ J, Sum.elim (fun j ↦
          (B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
            w j) (fun f ↦ Qsf.X (Sum.inr f)) i ^
            (-(((B.toTropicalYSeed
              B.hasFiniteFrozenColumnSupport_of_finite).mutationWord w).toExtendedMatrix.matrix
                i k))⁺ : Qsf (K ⊕ J)) : QsfZero (K ⊕ J))) +
      QsfZero.toFractionRing (K ⊕ J)
        (((∏ i : K ⊕ J, Sum.elim (fun j ↦
          (B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
            w j) (fun f ↦ Qsf.X (Sum.inr f)) i ^
            ((((B.toTropicalYSeed
              B.hasFiniteFrozenColumnSupport_of_finite).mutationWord w).toExtendedMatrix.matrix
                i k))⁺ : Qsf (K ⊕ J)) : QsfZero (K ⊕ J))) := by
  rw [isMutationWord_classicalBinary_state h₁,
    ExchangeData.exchangeNumerator_of_binary _ _
      ((ExchangeData.isBinary_binary (B.mutationWord w)).apply k),
    map_add, ExchangeData.negMonomial_def, ExchangeData.posMonomial_def,
    LaurentRing.aeval_single, LaurentRing.aeval_single]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ zpow_zero _)]
  simp only [Algebra.smul_def, map_one, one_mul, ExchangeData.negExponent_apply,
    ExchangeData.posExponent_apply, ExchangeData.dividedColumn_binary, Units.coe_prod,
    ← posPart_neg,
    Units.val_zpow_eq_pow_toNat (M := FractionRing (MvPolynomial (K ⊕ J) ℤ)) _ (posPart_nonneg _)]
  have hneg := prod_classicalBinary_pow_toNat h₁ k (-1) ih
  have hpos := prod_classicalBinary_pow_toNat h₁ k 1 ih
  simp only [neg_one_mul, one_mul] at hneg hpos
  rw [hneg, hpos]
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val]

private theorem coordinate_classicalBinary_step
    {B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)} {w : List K}
    {t₁ t : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1
      (FractionRing (MvPolynomial (K ⊕ J) ℤ))}
    (h₁ : (classicalBinary B).IsMutationWord w t₁) (hstep : t₁.IsMutation k t)
    (ih : ∀ j, (t₁.chart.monomial (Finsupp.single (Sum.inl j) 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) =
      QsfZero.toFractionRing (K ⊕ J)
        ((B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
          w j)) :
    (t.chart.monomial (Finsupp.single (Sum.inl k) 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) =
      QsfZero.toFractionRing (K ⊕ J)
        ((B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
          (w ++ [k]) k) := by
  let sY := B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite
  let z : J → Qsf (K ⊕ J) := fun j ↦ Qsf.X (Sum.inr j)
  let x_w : K → Qsf (K ⊕ J) := fun j ↦ sY.subtractionFreeCoordinate w j
  have hsub : sY.subtractionFreeCoordinate (w ++ [k]) k =
      ((sY.mutationWord w).pointMutation (Trop.eval z) k x_w) k := by
    rw [YSeed.subtractionFreeCoordinate_append_singleton]
  have hgeom := (sY.mutationWord w).pointMutation_self_geometric z x_w k
  have hcoord : (t.chart.monomial (Finsupp.single (Sum.inl k) 1) :
      FractionRing (MvPolynomial (K ⊕ J) ℤ)) = t₁.exchangeElement k := by
    simpa only [Function.Embedding.inl_apply] using hstep.coordinate_eq
  have hex := t₁.exchangeElement_mul_coordinate k
  simp only [Function.Embedding.inl_apply] at hex
  have hmul : (t.chart.monomial (Finsupp.single (Sum.inl k) 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) *
      (t₁.chart.monomial (Finsupp.single (Sum.inl k) 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) =
      QsfZero.toFractionRing (K ⊕ J) ((sY.subtractionFreeCoordinate (w ++ [k]) k : Qsf (K ⊕ J)) :
        QsfZero (K ⊕ J)) *
      (t₁.chart.monomial (Finsupp.single (Sum.inl k) 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) := by
    rw [hcoord, hex, aeval_classicalBinary_exchangeNumerator h₁ k ih, hsub, hgeom]
    simp only [Units.val_div_eq_div_val, map_div₀, Units.val_add_of_subsingleton_addUnits, map_add]
    have hx : QsfZero.toFractionRing (K ⊕ J) (x_w k : QsfZero (K ⊕ J)) =
        (t₁.chart.monomial (Finsupp.single (Sum.inl k) 1) :
          FractionRing (MvPolynomial (K ⊕ J) ℤ)) := (ih k).symm
    rw [hx, div_mul_cancel₀ _ (Units.ne_zero _), add_comm]
  exact mul_right_cancel₀ (t₁.chart.monomial (Finsupp.single (Sum.inl k) 1)).isUnit.ne_zero hmul

/-- Every mutable coordinate reached from the canonical geometric binary seed equals the
polynomial fraction-field image of its subtraction-free coordinate. -/
theorem IsMutationWord.coordinate_classicalBinary_eq_toFractionRing
    {B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)} {w : List K}
    {t : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ J) 1
      (FractionRing (MvPolynomial (K ⊕ J) ℤ))}
    (h : (classicalBinary B).IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single (Sum.inl j) 1) :
        FractionRing (MvPolynomial (K ⊕ J) ℤ)) =
      QsfZero.toFractionRing (K ⊕ J)
        ((B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
          w j) := by
  induction w using List.reverseRecOn generalizing t j with
  | nil =>
    obtain rfl := isMutationWord_nil_iff.mp h
    simp
  | append_singleton w k ih =>
    obtain ⟨t₁, h₁, hstep⟩ := isMutationWord_append_iff.mp h
    rw [isMutationWord_singleton_iff] at hstep
    obtain rfl | hjk := eq_or_ne j k
    · exact coordinate_classicalBinary_step h₁ hstep (ih h₁)
    · rw [hstep.coordinate_eq_of_ne (Sum.inl j) (by simp [hjk]), ih h₁ j,
        YSeed.subtractionFreeCoordinate_append_singleton, YSeed.pointMutation_of_ne _ _ hjk]

/-- Every geometric subtraction-free mutable coordinate has a unique integral Laurent
representative, and its frozen exponents are nonnegative. -/
theorem existsUnique_laurent_eq_subtractionFreeCoordinate {J : Type*} [Finite J]
    (B : ExchangeMatrix (Function.Embedding.inl : K ↪ K ⊕ J)) (w : List K) (j : K) :
    ∃! p : LaurentRing ℤ (K ⊕ J),
      LaurentRing.toPolynomialFractionRing p =
        QsfZero.toFractionRing (K ⊕ J)
          ((B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
            w j) ∧
      p ∈ LaurentRing.partiallyLaurent ℤ (Set.range Sum.inl) := by
  classical
  have : Fintype J := Fintype.ofFinite J
  obtain ⟨t, ht, _⟩ := existsUnique_isMutationWord_classicalBinary B w
  let p := (classicalBinary B).classicalLaurentExpansion ht.reachable (Sum.inl j)
  have hp : LaurentRing.toPolynomialFractionRing p =
      QsfZero.toFractionRing (K ⊕ J)
        ((B.toTropicalYSeed B.hasFiniteFrozenColumnSupport_of_finite).subtractionFreeCoordinate
          w j) := by
    rw [← laurentChart_classicalBinary B,
      (classicalBinary B).laurentChart_classicalLaurentExpansion ht.reachable (Sum.inl j),
      ht.coordinate_classicalBinary_eq_toFractionRing j]
  exact ⟨p, ⟨hp, (classicalBinary B).classicalLaurentExpansion_mem_partiallyLaurent ht.reachable
    (Sum.inl j)⟩, fun q ⟨hq, _⟩ ↦
    LaurentRing.toPolynomialFractionRing_injective (hq.trans hp.symm)⟩

end ClassicalBinary

section Principal

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The canonical classical principal binary seed over `ℤ` in
`FractionRing (MvPolynomial (K ⊕ K) ℤ)`. -/
def classicalPrincipal (B : ExchangeMatrix (Function.Embedding.refl K)) :
    Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ K) 1
      (FractionRing (MvPolynomial (K ⊕ K) ℤ)) :=
  classicalBinary B.principalExtension

theorem classicalPrincipal_def (B : ExchangeMatrix (Function.Embedding.refl K)) :
    classicalPrincipal B = classicalBinary B.principalExtension :=
  (rfl)

@[simp]
theorem classicalPrincipal_state (B : ExchangeMatrix (Function.Embedding.refl K)) :
    (classicalPrincipal B).state = ExchangeData.binary B.principalExtension :=
  classicalBinary_state B.principalExtension

@[simp]
theorem classicalPrincipal_form (B : ExchangeMatrix (Function.Embedding.refl K)) :
    (classicalPrincipal B).form = 0 :=
  classicalBinary_form B.principalExtension

@[simp]
theorem classicalPrincipal_weights (B : ExchangeMatrix (Function.Embedding.refl K)) :
    (classicalPrincipal B).weights = 0 :=
  classicalBinary_weights B.principalExtension

@[simp]
theorem laurentChart_classicalPrincipal (B : ExchangeMatrix (Function.Embedding.refl K)) :
    (classicalPrincipal B).laurentChart = LaurentRing.toPolynomialFractionRing :=
  laurentChart_classicalBinary B.principalExtension

theorem isGenerating_classicalPrincipal (B : ExchangeMatrix (Function.Embedding.refl K)) :
    (classicalPrincipal B).IsGenerating :=
  isGenerating_classicalBinary B.principalExtension

@[simp]
theorem admissible_classicalPrincipal (B : ExchangeMatrix (Function.Embedding.refl K)) :
    (classicalPrincipal B).Admissible :=
  admissible_classicalBinary B.principalExtension

/-- The canonical classical principal seed has rationally independent columns. -/
theorem linearIndependent_col_classicalPrincipal (B : ExchangeMatrix (Function.Embedding.refl K)) :
    LinearIndependent ℚ
      ((classicalPrincipal B).state.exchange.matrix.map (Int.castRingHom ℚ)).col := by
  simpa only [classicalPrincipal_state, ExchangeData.binary_exchange, Int.coe_castRingHom] using
    B.linearIndependent_principalExtension

/-- For the classical principal seed, the upper cluster algebra with all frozen coordinates
inverted equals the one-step upper bound. -/
theorem upperClusterAlgebra_classicalPrincipal_eq_upperBound
    (B : ExchangeMatrix (Function.Embedding.refl K)) :
    (classicalPrincipal B).upperClusterAlgebra Set.univ =
      (classicalPrincipal B).upperBound Set.univ :=
  (classicalPrincipal B).upperClusterAlgebra_eq_upperBound
    (linearIndependent_col_classicalPrincipal B)

end Principal

end Seed

namespace ExchangeMatrix

variable {K : Type*} [DecidableEq K]

variable [Fintype K]

/-- **Classical principal Laurentness**: the unique integral Laurent polynomial representing
the subtraction-free principal coordinate after a finite mutation word. -/
def principalLaurent (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    LaurentRing ℤ (K ⊕ K) :=
  let t := (Seed.existsUnique_isMutationWord_classicalBinary B.principalExtension w).choose
  let ht : (Seed.classicalPrincipal B).IsMutationWord w t :=
    (Seed.existsUnique_isMutationWord_classicalBinary B.principalExtension w).choose_spec.1
  (Seed.classicalPrincipal B).classicalLaurentExpansion ht.reachable (Sum.inl j)

/-- Evaluating `principalLaurent` in the polynomial fraction field gives the subtraction-free
principal coordinate. -/
@[simp]
theorem toPolynomialFractionRing_principalLaurent
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) :
    LaurentRing.toPolynomialFractionRing (B.principalLaurent w j) =
      QsfZero.toFractionRing (K ⊕ K) (B.principalPoint w j) := by
  let ht : (Seed.classicalPrincipal B).IsMutationWord w _ :=
    (Seed.existsUnique_isMutationWord_classicalBinary B.principalExtension w).choose_spec.1
  have hcoord := ht.coordinate_classicalBinary_eq_toFractionRing j
  rw [B.toTropicalYSeed_principalExtension, principalYSeed_subtractionFreeCoordinate] at hcoord
  rw [principalLaurent, ← Seed.laurentChart_classicalPrincipal B,
    (Seed.classicalPrincipal B).laurentChart_classicalLaurentExpansion ht.reachable (Sum.inl j),
    hcoord]

/-- `principalLaurent` is the unique Laurent polynomial representing the subtraction-free
principal coordinate in the polynomial fraction field. -/
theorem principalLaurent_unique (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) {p : LaurentRing ℤ (K ⊕ K)}
    (hp : LaurentRing.toPolynomialFractionRing p =
      QsfZero.toFractionRing (K ⊕ K) (B.principalPoint w j)) :
    p = B.principalLaurent w j :=
  LaurentRing.toPolynomialFractionRing_injective
    (hp.trans (B.toPolynomialFractionRing_principalLaurent w j).symm)

/-- In the Laurent fraction field, `principalLaurent` agrees with the subtraction-free
principal coordinate. -/
theorem algebraMap_principalLaurent (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) :
    algebraMap (LaurentRing ℤ (K ⊕ K)) (FractionRing (LaurentRing ℤ (K ⊕ K)))
        (B.principalLaurent w j) =
      QsfZero.toLaurentFractionRing (B.principalPoint w j : QsfZero (K ⊕ K)) :=
  QsfZero.algebraMap_eq_toLaurentFractionRing_of_toPolynomialFractionRing_eq
    (B.toPolynomialFractionRing_principalLaurent w j)

/-- Every `principalLaurent` has nonnegative exponents in the principal coefficient variables. -/
theorem principalLaurent_mem_partiallyLaurent (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) :
    B.principalLaurent w j ∈ LaurentRing.partiallyLaurent ℤ (Set.range Sum.inl) :=
  (Seed.classicalPrincipal B).classicalLaurentExpansion_mem_partiallyLaurent _ (Sum.inl j)

/-- Before any mutations, `principalLaurent` is the initial mutable variable. -/
@[simp]
theorem principalLaurent_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (j : K) :
    B.principalLaurent [] j = LaurentRing.X (Sum.inl j) := by
  symm
  exact B.principalLaurent_unique [] j (by simp)

/-- Appending a mutation leaves each nonpivot `principalLaurent` unchanged. -/
@[simp]
theorem principalLaurent_append_singleton_of_ne
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) {j k : K} (h : j ≠ k) :
    B.principalLaurent (w ++ [k]) j = B.principalLaurent w j := by
  symm
  apply B.principalLaurent_unique (w ++ [k]) j
  rw [principalPoint_append_singleton_of_ne B w h, B.toPolynomialFractionRing_principalLaurent]

/-- Every integral principal Laurent coordinate is nonzero. -/
theorem principalLaurent_ne_zero (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (j : K) : B.principalLaurent w j ≠ 0 := by
  intro h0
  have h := B.toPolynomialFractionRing_principalLaurent w j
  rw [h0, map_zero] at h
  exact ((B.principalPoint w j).isUnit.map (QsfZero.toFractionRing (K ⊕ K))).ne_zero h.symm

private theorem toPolynomialFractionRing_prod_principal_pow
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (k : K) (ε : ℤ) :
    LaurentRing.toPolynomialFractionRing
        ((∏ j : K, LaurentRing.X (Sum.inr j) ^ (ε * B.cMatrix w j k)⁺.toNat) *
          ∏ i : K, B.principalLaurent w i ^ (ε * (B.mutationWord w).matrix i k)⁺.toNat) =
      QsfZero.toFractionRing (K ⊕ K)
        ((∏ i : K ⊕ K, Sum.elim (B.principalPoint w) (fun j ↦ Qsf.X (Sum.inr j)) i ^
          (ε * (B.principalExtension.mutationWord w).matrix i k)⁺ : Qsf (K ⊕ K)) :
          QsfZero (K ⊕ K)) := by
  have hrw (u : Qsf (K ⊕ K)) (m : ℤ) :
      QsfZero.toFractionRing (K ⊕ K) ((u ^ m⁺ : Qsf (K ⊕ K)) : QsfZero (K ⊕ K)) =
        (QsfZero.toFractionRing (K ⊕ K) (u : QsfZero (K ⊕ K))) ^ m⁺.toNat := by
    rw [Units.val_zpow_eq_pow_toNat u (posPart_nonneg m), map_pow]
  rw [map_mul, map_prod, map_prod, Units.coe_prod, map_prod, Fintype.prod_sum_type, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, B.toPolynomialFractionRing_principalLaurent, hrw,
      B.principalExtension_mutationWord_matrix_eq_fromRows]
    simp
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, LaurentRing.toPolynomialFractionRing_X, hrw]
    simp [cMatrix_apply]

/-- The integral exchange recurrence satisfied by `principalLaurent`. -/
theorem principalLaurent_append_singleton_mul (B : ExchangeMatrix (Function.Embedding.refl K))
    (w : List K) (k : K) :
    B.principalLaurent (w ++ [k]) k * B.principalLaurent w k =
      (∏ j : K, LaurentRing.X (Sum.inr j) ^ (B.cMatrix w j k)⁺.toNat) *
          (∏ i : K, B.principalLaurent w i ^ ((B.mutationWord w).matrix i k)⁺.toNat) +
        (∏ j : K, LaurentRing.X (Sum.inr j) ^ (B.cMatrix w j k)⁻.toNat) *
          (∏ i : K, B.principalLaurent w i ^ ((B.mutationWord w).matrix i k)⁻.toNat) := by
  apply LaurentRing.toPolynomialFractionRing_injective
  have hpos := toPolynomialFractionRing_prod_principal_pow B w k 1
  have hneg := toPolynomialFractionRing_prod_principal_pow B w k (-1)
  simp only [one_mul, neg_one_mul] at hpos hneg
  simp_rw [← posPart_neg]
  rw [map_mul, map_add, hpos, hneg]
  have hsub : B.principalPoint (w ++ [k]) k =
      ((B.principalYSeed.mutationWord w).pointMutation (Trop.eval (Qsf.X ∘ Sum.inr)) k
        (B.principalPoint w)) k := by
    have h1 := congrFun (B.principalYSeed.subtractionFreeCoordinate_append_singleton w k) k
    have h2 : B.principalYSeed.subtractionFreeCoordinate w = B.principalPoint w :=
      funext (B.principalYSeed_subtractionFreeCoordinate w)
    rw [B.principalYSeed_subtractionFreeCoordinate (w ++ [k]) k, h2] at h1
    exact h1
  have hex := (B.principalYSeed.mutationWord w).pointMutation_self_geometric
    (Qsf.X ∘ Sum.inr) (B.principalPoint w) k
  rw [← hsub, YSeed.toExtendedMatrix_mutationWord, B.toExtendedMatrix_principalYSeed] at hex
  have hmul : B.principalPoint (w ++ [k]) k * B.principalPoint w k =
      (∏ i : K ⊕ K, Sum.elim (B.principalPoint w) (Qsf.X ∘ Sum.inr) i ^
          ((B.principalExtension.mutationWord w).matrix i k)⁺) +
        ∏ i : K ⊕ K, Sum.elim (B.principalPoint w) (Qsf.X ∘ Sum.inr) i ^
          (-((B.principalExtension.mutationWord w).matrix i k))⁺ := by
    rw [hex, div_mul_cancel]
  have hval := congrArg (fun u : Qsf (K ⊕ K) ↦ QsfZero.toFractionRing (K ⊕ K) (u : QsfZero _)) hmul
  simp only [Units.val_mul, Units.val_add_of_subsingleton_addUnits, map_mul, map_add] at hval
  simpa only [toPolynomialFractionRing_principalLaurent, Function.comp_def] using hval

/-- After regrouping the principal coefficient variables into the base ring, every coefficient
of `principalLaurent` is an ordinary polynomial in `ℤ[u_i]`. -/
theorem sumAlgEquiv_principalLaurent_coeff_mem_partiallyLaurent
    (B : ExchangeMatrix (Function.Embedding.refl K)) (w : List K) (j : K) (a : K →₀ ℤ) :
    (LaurentRing.sumAlgEquiv ℤ K K (B.principalLaurent w j)).coeff a ∈
      LaurentRing.partiallyLaurent ℤ (∅ : Set K) := by
  have hmem : B.principalLaurent w j ∈
      LaurentRing.partiallyLaurent ℤ (Set.range Sum.inl ∪ Sum.inr '' (∅ : Set K)) := by
    simpa only [Set.image_empty, Set.union_empty] using
      B.principalLaurent_mem_partiallyLaurent w j
  exact LaurentRing.mem_partiallyLaurent_sum_iff.mp hmem a

section NormalizedLaurent

open CoefficientSemifield

variable {P : Type*} [CoefficientSemifield P]

/-- The formal integral Laurent representative over `ℤ[P]` of the `j`-th cluster variable
reached along `w` from initial coefficients `y`, for a seed without frozen variables
(`row = Embedding.refl K`): specialize the principal coefficient variables of
`principalLaurent` to `y` and divide by the realized F-polynomial value. -/
def normalizedLaurent (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P)
    (w : List K) (j : K) : LaurentRing (MonoidAlgebra ℤ P) K :=
  MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹ •
    LaurentRing.aeval (R := ℤ)
      (Sum.elim LaurentRing.unitX fun k ↦
        Units.map (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
          ((MonoidAlgebra.of ℤ P).toHomUnits (y k)))
      (B.principalLaurent w j)

/-- Unfolds `normalizedLaurent`. -/
theorem normalizedLaurent_def (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P)
    (w : List K) (j : K) :
    B.normalizedLaurent y w j =
      MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹ •
        LaurentRing.aeval (R := ℤ)
          (Sum.elim LaurentRing.unitX fun k ↦
            Units.map
              (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
              ((MonoidAlgebra.of ℤ P).toHomUnits (y k)))
          (B.principalLaurent w j) :=
  (rfl)

/-- Before any mutations, the formal Laurent representative is the initial variable `X j`. -/
@[simp]
theorem normalizedLaurent_nil (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P)
    (j : K) :
    B.normalizedLaurent y [] j = LaurentRing.X j := by
  rw [normalizedLaurent_def, B.principalFPolynomial_nil, map_one, inv_one, map_one, one_smul,
    B.principalLaurent_nil, LaurentRing.aeval_X]
  simp

/-- Appending a mutation leaves every nonpivot formal Laurent representative unchanged. -/
@[simp]
theorem normalizedLaurent_append_singleton_of_ne
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) (w : List K) {j k : K}
    (h : j ≠ k) :
    B.normalizedLaurent y (w ++ [k]) j = B.normalizedLaurent y w j := by
  simp [normalizedLaurent_def, h]

omit [Fintype K] [DecidableEq K] in
/-- Changing coefficients along a coefficient-semifield homomorphism commutes with evaluating
principal Laurent polynomials at `x_i ↦ x_i`, `u_i ↦ y_i`. -/
private theorem mapRingHom_aeval_eq {Q : Type*} [CoefficientSemifield Q]
    (φ : CoefficientSemifieldHom P Q) (y : K → P) (p : LaurentRing ℤ (K ⊕ K)) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (LaurentRing.aeval (R := ℤ) (Sum.elim LaurentRing.unitX fun k ↦
          Units.map
            (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
            ((MonoidAlgebra.of ℤ P).toHomUnits (y k))) p) =
      LaurentRing.aeval (R := ℤ) (Sum.elim LaurentRing.unitX fun k ↦
        Units.map
          (algebraMap (MonoidAlgebra ℤ Q) (LaurentRing (MonoidAlgebra ℤ Q) K)).toMonoidHom
          ((MonoidAlgebra.of ℤ Q).toHomUnits (φ (y k)))) p := by
  let F := (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
    (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)).toIntAlgHom
  -- The coefficient calculation, on underlying ring values: `F` sends the scalar `y k` over
  -- `ℤ[P]` to the scalar `φ (y k)` over `ℤ[Q]`.
  have hcoeff (k : K) :
      F (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)
          (MonoidAlgebra.of ℤ P (y k))) =
        algebraMap (MonoidAlgebra ℤ Q) (LaurentRing (MonoidAlgebra ℤ Q) K)
          (MonoidAlgebra.of ℤ Q (φ (y k))) := by
    rw [RingHom.toIntAlgHom_apply, ← RingHom.comp_apply,
      AddMonoidAlgebra.mapRingHom_comp_algebraMap, RingHom.comp_apply]
    simp [MonoidAlgebra.of_apply]
  refine (AlgHom.congr_fun (LaurentRing.comp_aeval F _) p).trans
    (congrArg (LaurentRing.aeval · p) (funext fun i ↦ Units.ext ?_))
  cases i with
  | inl k => simp [F]
  | inr k => simpa using hcoeff k

/-- Coefficient-semifield homomorphisms commute with forming the formal Laurent
representatives over `ℤ[P]`. -/
@[simp]
theorem mapRingHom_normalizedLaurent {Q : Type*} [CoefficientSemifield Q]
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P)
    (φ : CoefficientSemifieldHom P Q) (w : List K) (j : K) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (B.normalizedLaurent y w j) =
      B.normalizedLaurent (φ ∘ y) w j := by
  rw [normalizedLaurent_def, normalizedLaurent_def, AddMonoidAlgebra.mapRingHom_smul,
    mapRingHom_aeval_eq, ← Qsf.map_eval φ y (B.principalFPolynomial w j)]
  simp [MonoidAlgebra.of_apply]

end NormalizedLaurent

end ExchangeMatrix

namespace Seed

/-- Every mutable coordinate reached along a mutation word in `classicalPrincipal` is the
fraction-field image of `principalLaurent`. -/
theorem IsMutationWord.coordinate_classicalPrincipal_eq {K : Type*} [Fintype K] [DecidableEq K]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {w : List K}
    {t : Seed (CoefficientSystem.trivial ℤ) (Function.Embedding.inl : K ↪ K ⊕ K) 1
      (FractionRing (MvPolynomial (K ⊕ K) ℤ))}
    (h : (classicalPrincipal B).IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single (Sum.inl j) 1) :
        FractionRing (MvPolynomial (K ⊕ K) ℤ)) =
      LaurentRing.toPolynomialFractionRing (B.principalLaurent w j) := by
  have ht : t = (existsUnique_isMutationWord_classicalBinary B.principalExtension w).choose :=
    (existsUnique_isMutationWord_classicalBinary B.principalExtension w).choose_spec.2 t h
  subst ht
  rw [ExchangeMatrix.toPolynomialFractionRing_principalLaurent,
    h.coordinate_classicalBinary_eq_toFractionRing j,
    B.toTropicalYSeed_principalExtension, ExchangeMatrix.principalYSeed_subtractionFreeCoordinate]

end Seed

section RankOneCheck

/-- For every rank-one exchange matrix, the first mutated principal coordinate has integral
Laurent representative `(1 + u) / x`. -/
theorem ExchangeMatrix.principalLaurent_unit_singleton
    (B : ExchangeMatrix (Function.Embedding.refl Unit)) :
    B.principalLaurent [()] () =
      (1 + LaurentRing.X (Sum.inr ())) *
        (((LaurentRing.unitX (Sum.inl ()) : (LaurentRing ℤ (Unit ⊕ Unit))ˣ)⁻¹ :
            (LaurentRing ℤ (Unit ⊕ Unit))ˣ) :
          LaurentRing ℤ (Unit ⊕ Unit)) := by
  symm
  apply B.principalLaurent_unique [()] ()
  have hB : B.matrix () () = 0 := B.matrix_row_self ()
  rw [← ExchangeMatrix.principalYSeed_subtractionFreeCoordinate,
    YSeed.subtractionFreeCoordinate_def]
  simp only [YSeed.pointMutationWordEquiv_cons, Equiv.trans_apply, YSeed.pointMutationWordEquiv_nil,
    Equiv.refl_apply, YSeed.pointMutationEquiv_apply, YSeed.pointMutation_self,
    YSeed.pointExchange_def, ExchangeMatrix.principalYSeed_coefficient,
    ExchangeMatrix.principalYSeed_exchangeMatrix, hB]
  simp only [neg_zero, posPart_zero, zpow_zero, Finset.prod_const_one, mul_one,
    Trop.generator_add_one, Trop.eval_generator, map_one, div_one]
  simp only [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
    Units.val_add_of_subsingleton_addUnits, map_add, Units.val_one, map_one, Qsf.val_X,
    QsfZero.toFractionRing_X, map_units_inv, LaurentRing.val_unitX,
    LaurentRing.toPolynomialFractionRing_X]
  ring

end RankOneCheck

end TauCeti
