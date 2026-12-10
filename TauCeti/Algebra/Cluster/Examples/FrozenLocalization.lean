/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.FrozenLocalization
public import TauCeti.Algebra.Cluster.Seed.Principal

/-!
# Examples of frozen Ore localization

* `TauCeti.Seed.rankZeroOneFrozenSeed` is an ordinary quantum seed with one frozen coordinate
  and no mutable coordinates, as recorded by `isOrdinaryQuantum_rankZeroOneFrozenSeed`.
  The equivalences `rankZeroOneFrozenClusterAlgebraEmptyEquiv`,
  `rankZeroOneFrozenClusterAlgebraUnivEquiv` and `rankZeroOneFrozenOreLocalizationEquiv`
  identify its cluster algebras before and after localization with polynomial and Laurent
  polynomial rings over `LaurentPolynomial ℤ`.
* `TauCeti.Seed.zeroRankOneExchangeMatrix` defines the mutable exchange matrix of the rank-one
  principal quantum example. The theorem `principalQuantum_zeroRankOne_quasiCommutation`
  computes frozen quasi-commutation before and after mutation, and
  `principalQuantumZeroRankOneOreLocalizationEquiv` exhibits its frozen Ore localization.

-/

public section

namespace TauCeti.Seed

open scoped OreLocalization

open LaurentPolynomial

private noncomputable def rankZeroOneEquiv :
    AddMonoidAlgebra (LaurentPolynomial ℤ) (Unit →₀ ℤ) ≃ₐ[LaurentPolynomial ℤ]
      LaurentPolynomial (LaurentPolynomial ℤ) :=
  AddMonoidAlgebra.domCongr (LaurentPolynomial ℤ) (LaurentPolynomial ℤ)
    (Finsupp.uniqueAddEquiv () : (Unit →₀ ℤ) ≃+ ℤ)

private theorem rankZeroOne_untwisted (a b : Unit →₀ ℤ) :
    LaurentPolynomial.genericUnit ℤ ^ (0 : LinearMap.BilinForm ℤ (Unit →₀ ℤ)) a b = 1 := by
  simp only [LinearMap.zero_apply, zpow_zero]

/-- The rank-zero ordinary quantum seed with one frozen coordinate `T 1` in
`LaurentPolynomial (LaurentPolynomial ℤ)`. -/
noncomputable def rankZeroOneFrozenSeed :
    Seed (CoefficientSystem.trivial (LaurentPolynomial ℤ))
      (Function.Embedding.ofIsEmpty : Empty ↪ Unit) (LaurentPolynomial.genericUnit ℤ)
      (LaurentPolynomial (LaurentPolynomial ℤ)) :=
  { state := ExchangeData.binary
      { matrix := fun _ ↦ Empty.elim
        symmetrizer := Empty.elim
        isSkewSymmetrizer := ⟨fun k ↦ Empty.elim k, fun i ↦ Empty.elim i⟩ }
    isNormalized := ExchangeData.isNormalized_trivial _
    form := 0
    isAlt := LinearMap.BilinForm.isAlt_zero
    weights := Empty.elim
    compatibility := by
      rw [Matrix.isColumnCompatible_iff]
      intro k
      exact Empty.elim k
    chart := (BasedChart.untwistedEquiv rankZeroOne_untwisted).symm
      ⟨rankZeroOneEquiv.toAlgHom, rankZeroOneEquiv.injective⟩ }

/-- The rank-zero one-frozen seed is ordinary quantum. -/
theorem isOrdinaryQuantum_rankZeroOneFrozenSeed :
    rankZeroOneFrozenSeed.IsOrdinaryQuantum := by
  rw [isOrdinaryQuantum_iff]
  refine ⟨ExchangeData.isBinary_binary _, ?_⟩
  ext k
  exact Empty.elim k

/-- The frozen coordinate of the rank-zero seed is the Laurent generator. -/
@[simp]
theorem rankZeroOneFrozenSeed_coordinate :
    (rankZeroOneFrozenSeed.chart.monomial (Finsupp.single () 1) :
        LaurentPolynomial (LaurentPolynomial ℤ)) = LaurentPolynomial.T 1 := by
  simp only [rankZeroOneFrozenSeed]
  rw [BasedChart.val_untwistedEquiv_symm_monomial]
  simp only [AlgEquiv.coe_toAlgHom, rankZeroOneEquiv, AddMonoidAlgebra.domCongr_single]
  have h1 : (Finsupp.uniqueAddEquiv ()) (Finsupp.single () (1 : ℤ)) = 1 := by simp
  rw [h1]
  exact (LaurentPolynomial.single_eq_C_mul_T (R := LaurentPolynomial ℤ) 1 1).trans (by simp)

/-- With no mutable coordinates and one frozen coordinate `T 1`, the cluster algebra without
frozen inverses is the polynomial ring over `LaurentPolynomial ℤ`. -/
noncomputable def rankZeroOneFrozenClusterAlgebraEmptyEquiv :
    rankZeroOneFrozenSeed.clusterAlgebra ∅ ≃ₐ[LaurentPolynomial ℤ]
      Polynomial (LaurentPolynomial ℤ) :=
  let ι : Polynomial (LaurentPolynomial ℤ) →ₐ[LaurentPolynomial ℤ]
      LaurentPolynomial (LaurentPolynomial ℤ) := Polynomial.toLaurentAlg
  have hι : Function.Injective ι := Polynomial.toLaurent_injective
  have hrange : rankZeroOneFrozenSeed.clusterAlgebra ∅ = ι.range := by
    have hX : ι.range = Algebra.adjoin (LaurentPolynomial ℤ)
        {LaurentPolynomial.T (1 : ℤ)} := by
      have htop : (⊤ : Subalgebra (LaurentPolynomial ℤ) (Polynomial (LaurentPolynomial ℤ))) =
          Algebra.adjoin _ {Polynomial.X} := (Polynomial.adjoin_X).symm
      rw [← Algebra.map_top ι, htop, AlgHom.map_adjoin_singleton]
      simp [ι]
    rw [hX, clusterAlgebra_eq_frozenAlgebra_of_isEmpty, frozenAlgebra_def]
    simp only [Set.image_empty, Set.union_empty]
    have hset : Set.range (fun j : {i : Unit // i ∉ Set.range
        (Function.Embedding.ofIsEmpty : Empty ↪ Unit)} ↦
          (rankZeroOneFrozenSeed.chart.monomial (Finsupp.single j.val 1) :
            LaurentPolynomial (LaurentPolynomial ℤ))) =
        {LaurentPolynomial.T (1 : ℤ)} := by
      let _ := uniqueOfSubsingleton
        (⟨(), by simp⟩ : {i : Unit // i ∉ Set.range (Function.Embedding.ofIsEmpty : Empty ↪ Unit)})
      rw [Set.range_unique]
      exact congrArg singleton rankZeroOneFrozenSeed_coordinate
    rw [hset]
  (Subalgebra.equivOfEq _ _ hrange).trans (AlgEquiv.ofInjective ι hι).symm

/-- With no mutable coordinates and one frozen coordinate `T 1`, the cluster algebra with
that coordinate inverted is the Laurent polynomial ring over `LaurentPolynomial ℤ`. -/
noncomputable def rankZeroOneFrozenClusterAlgebraUnivEquiv :
    rankZeroOneFrozenSeed.clusterAlgebra Set.univ ≃ₐ[LaurentPolynomial ℤ]
      LaurentPolynomial (LaurentPolynomial ℤ) :=
  have htop : rankZeroOneFrozenSeed.clusterAlgebra Set.univ = ⊤ := by
    rw [clusterAlgebra_eq_frozenAlgebra_of_isEmpty, ← chartAlgebra_eq_frozenAlgebra_of_isEmpty,
      chartAlgebra_univ_eq_range]
    have heval : rankZeroOneFrozenSeed.chart.eval =
        rankZeroOneEquiv.toAlgHom.comp (QuantumTorus.untwistedEquiv
          (LaurentPolynomial.genericUnit ℤ) (0 : LinearMap.BilinForm ℤ (Unit →₀ ℤ))
          rankZeroOne_untwisted).toAlgHom := by
      dsimp only [rankZeroOneFrozenSeed]
      exact BasedChart.eval_untwistedEquiv_symm (u := LaurentPolynomial.genericUnit ℤ)
        (Λ := (0 : LinearMap.BilinForm ℤ (Unit →₀ ℤ)))
        (B := LaurentPolynomial (LaurentPolynomial ℤ))
        rankZeroOne_untwisted
        ⟨rankZeroOneEquiv.toAlgHom, rankZeroOneEquiv.injective⟩
    rw [heval]
    exact (AlgHom.range_eq_top _).mpr (rankZeroOneEquiv.surjective.comp
      (QuantumTorus.untwistedEquiv (LaurentPolynomial.genericUnit ℤ)
        (0 : LinearMap.BilinForm ℤ (Unit →₀ ℤ))
        rankZeroOne_untwisted).surjective)
  (Subalgebra.equivOfEq _ _ htop).trans Subalgebra.topEquiv

/-- For the rank-zero seed with one frozen coordinate, localizing the cluster algebra at the
submonoid generated by `T 1` yields the Laurent polynomial ring over `LaurentPolynomial ℤ`. -/
noncomputable def rankZeroOneFrozenOreLocalizationEquiv :
    letI := rankZeroOneFrozenSeed.frozenSubmonoidOreSet ∅ Set.univ
    OreLocalization (rankZeroOneFrozenSeed.frozenSubmonoid ∅ Set.univ)
        (rankZeroOneFrozenSeed.clusterAlgebra ∅) ≃ₐ[LaurentPolynomial ℤ]
      LaurentPolynomial (LaurentPolynomial ℤ) :=
  letI := rankZeroOneFrozenSeed.frozenSubmonoidOreSet ∅ Set.univ
  (rankZeroOneFrozenSeed.frozenOreLocalizationEquiv (Set.empty_subset _) Set.sdiff_subset
    le_rfl).trans
    rankZeroOneFrozenClusterAlgebraUnivEquiv

/-- The zero rank-one exchange matrix with unit symmetrizer. -/
def zeroRankOneExchangeMatrix :
    ExchangeMatrix (Function.Embedding.refl Unit) where
  matrix := 0
  symmetrizer := fun _ ↦ 1
  isSkewSymmetrizer := ⟨fun _ ↦ one_pos, fun _ _ ↦ by simp⟩

/-- In the noncommutative rank-one principal quantum seed, the frozen coordinate `X_2`
quasi-commutes with the initial mutable coordinate `X_1` via `X_2 * X_1 = v ^ 2 • (X_1 * X_2)`,
and after mutation at `()` via `X_2 * X_1' = v ^ (-2) • (X_1' * X_2)`. -/
theorem principalQuantum_zeroRankOne_quasiCommutation :
    let s := principalQuantum zeroRankOneExchangeMatrix
    let X₂ := (s.chart.monomial (Finsupp.single (Sum.inr ()) 1)).val
    let X₁ := (s.chart.monomial (Finsupp.single (Sum.inl ()) 1)).val
    X₂ * X₁ = ((LaurentPolynomial.genericUnit ℤ ^ (2 : ℤ) : (LaurentPolynomial ℤ)ˣ) :
        LaurentPolynomial ℤ) • (X₁ * X₂) ∧
      ∃ t, s.IsMutation () t ∧
        X₂ * (t.chart.monomial (Finsupp.single (Sum.inl ()) 1)).val =
          ((LaurentPolynomial.genericUnit ℤ ^ (-2 : ℤ) : (LaurentPolynomial ℤ)ˣ) :
              LaurentPolynomial ℤ) •
            ((t.chart.monomial (Finsupp.single (Sum.inl ()) 1)).val * X₂) := by
  let s := principalQuantum zeroRankOneExchangeMatrix
  have hj : (Sum.inr () : Unit ⊕ Unit) ∉
      Set.range (Function.Embedding.inl : Unit ↪ Unit ⊕ Unit) := by
    simp
  have hinit := (Reachable.refl s).frozen_coordinate_mul_coordinate_eq_smul_mul hj (Sum.inl ())
  have hform0 : s.formMatrix (Sum.inr ()) (Sum.inl ()) = 1 := by
    rw [principalQuantum_formMatrix, ExchangeMatrix.principalForm_inr_inl]
    simp [zeroRankOneExchangeMatrix]
  rw [hform0, mul_one] at hinit
  have hadm : s.Admissible := (isOrdinaryQuantum_principalQuantum _).admissible
  obtain ⟨t, ht, _⟩ :=
    existsUnique_isMutation s () ((admissible_iff_isUnit_exchangeElement s).mp hadm ())
  have hmut := ht.step.reachable.frozen_coordinate_mul_coordinate_eq_smul_mul hj (Sum.inl ())
  have hform1 : t.formMatrix (Sum.inr ()) (Sum.inl ()) = -1 := by
    rw [ht.formMatrix_eq, formMutation_apply, principalQuantum_formMatrix, principalQuantum_state]
    simp [ExchangeData.binary_exchange, ExchangeMatrix.principalExtension_matrix,
      matrixMutationLeft_apply, zeroRankOneExchangeMatrix,
      ExchangeMatrix.principalForm_inr_inl]
  rw [hform1, mul_neg, mul_one] at hmut
  exact ⟨hinit, t, ht, hmut⟩

/-- Noncommutative rank-one witness of the frozen Ore-localization equivalence. -/
noncomputable def principalQuantumZeroRankOneOreLocalizationEquiv :
    let s := principalQuantum zeroRankOneExchangeMatrix
    letI := s.frozenSubmonoidOreSet ∅ Set.univ
    OreLocalization (s.frozenSubmonoid ∅ Set.univ) (s.clusterAlgebra ∅) ≃ₐ[LaurentPolynomial ℤ]
      s.clusterAlgebra Set.univ :=
  let s := principalQuantum zeroRankOneExchangeMatrix
  letI := s.frozenSubmonoidOreSet ∅ Set.univ
  s.frozenOreLocalizationEquiv (Set.empty_subset _) Set.sdiff_subset le_rfl

end TauCeti.Seed
