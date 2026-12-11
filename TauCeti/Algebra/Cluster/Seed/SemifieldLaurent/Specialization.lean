/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.SemifieldLaurent.Basic

/-!
# Semifield functoriality and ring specialization of cluster algebras

Using the normalized Laurent expansion homomorphism `Seed.clusterLaurentExpansion` over the group
ring `ℤ[P]`, this module constructs:

1. Coefficient-semifield functoriality (`Seed.clusterAlgebraHomOfSemifieldHom`): any
   `CoefficientSemifieldHom P Q` induces a canonical ring homomorphism between the corresponding
   cluster algebras over `ℤ[P]` and `ℤ[Q]`, intertwining `clusterLaurentExpansion` via
   `AddMonoidAlgebra.mapRingHom`.
2. Ring specialization (`Seed.IsMutationWord.laurentChart_mapRingHom_normalizedLaurent` and
   `Seed.clusterAlgebraHomOfRealization`): any realization `φ : P →* Cˣ` into the units of a
   commutative ring `C` transports normalized Laurent expansions along every mutation word when `s`
   has no frozen variables, and induces a canonical specialization map `sP.clusterAlgebra S →+*
   sC.clusterAlgebra S` whenever the target seed `sC` is generating and admissible.
-/

public section

namespace TauCeti.Seed

open CoefficientSemifield ExchangeMatrix

section Totality

/-- Over a commutative coefficient ring, admissible generating seeds at unit parameter `1` form a
total class. -/
theorem isTotal_isGenerating_admissible
    {𝕂 C I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing C]
    [Fintype I] [DecidableEq I] [DecidableEq K]
    [Semiring B] [Algebra C B] {cC : CoefficientSystem 𝕂 C} {row : K ↪ I} :
    IsTotal {s : Seed cC row 1 B | s.IsGenerating ∧ s.Admissible} where
  isUnit_exchangeElement {_} hs k := hs.1.isUnit_exchangeElement hs.2 k
  mem_of_isMutation {_ _ _} hs h := ⟨h.isGenerating hs.1, h.admissible_iff.mpr hs.2⟩

/-- In a commutative ambient ring, any mutation word starting at an admissible generating seed
terminates at a unique reachable seed. -/
theorem IsGenerating.existsUnique_isMutationWord_of_admissible
    {𝕂 C I K B : Type*} [CommMonoidWithZero 𝕂] [CommRing C]
    [Fintype I] [DecidableEq I] [DecidableEq K]
    [Semiring B] [Algebra C B] {cC : CoefficientSystem 𝕂 C} {row : K ↪ I}
    {s : Seed cC row 1 B} (hs : s.IsGenerating) (ha : s.Admissible) (w : List K) :
    ∃! t, s.IsMutationWord w t :=
  ⟨(isTotal_isGenerating_admissible.mutationWord ⟨s, hs, ha⟩ w).val,
    isTotal_isGenerating_admissible.isMutationWord_mutationWord ⟨s, hs, ha⟩ w,
    fun t ht ↦ ((isTotal_isGenerating_admissible.isMutationWord_iff ⟨s, hs, ha⟩ t w).mp ht).symm⟩

/-- Without frozen variables, a generating normalized binomial seed over `ℤ[P]` has its cluster
algebra contained in the universal Laurent chart algebra. -/
theorem clusterAlgebra_le_chartAlgebra_univ_of_ofNormalizedBinomials
    {P K F : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
    [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.clusterAlgebra S ≤ s.chartAlgebra Set.univ := by
  refine (clusterAlgebra_le_upperClusterAlgebra_of_ofNormalizedBinomials hs hstate S).trans ?_
  rw [← chartAlgebra_eq_chartAlgebra_univ_of_refl s S, upperClusterAlgebra_def]
  exact iInf₂_le s (Reachable.refl s)

end Totality

section Helpers

private theorem addMonoidAlgebra_mapRingHom_smul
    {R S M : Type*} [CommSemiring R] [CommSemiring S] [AddMonoid M] (ψ : R →+* S) (r : R)
    (p : AddMonoidAlgebra R M) :
    AddMonoidAlgebra.mapRingHom M ψ (r • p) = ψ r • AddMonoidAlgebra.mapRingHom M ψ p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
  | single m a =>
    rw [AddMonoidAlgebra.smul_single, AddMonoidAlgebra.mapRingHom_single,
      AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul,
      map_mul]

private theorem laurentChart_mapRingHom_algebraMap
    {𝕂 R S I A : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [CommSemiring S]
    [Fintype I] [DecidableEq I] {cS : CoefficientSystem 𝕂 S}
    {K : Type*} {row : K ↪ I} [Semiring A] [Algebra S A]
    (sS : Seed cS row 1 A) (ψ : R →+* S) (r : R) :
    sS.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ (algebraMap R (LaurentRing R I) r)) =
      algebraMap S A (ψ r) := by
  rw [Algebra.algebraMap_eq_smul_one, addMonoidAlgebra_mapRingHom_smul, map_one, map_smul,
    map_one, Algebra.algebraMap_eq_smul_one]

private theorem clusterLaurentExpansion_inv_frozen
    {𝕂 R I K B : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
    [Fintype I] [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
    [CommSemiring B] [Algebra R B]
    (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra Set.univ)
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    s.clusterLaurentExpansion S hle
        ⟨((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ),
          s.inv_frozen_mem_clusterAlgebra S hj⟩ =
      AddMonoidAlgebra.single (-Finsupp.single j.val (1 : ℤ)) (1 : R) := by
  apply s.laurentChart_injective
  rw [laurentChart_clusterLaurentExpansion, laurentChart_single, one_smul,
    ← s.chart.monomial_inv s.isAlt]

private theorem eq_of_clusterAlgebra_generators
    {𝕂 R I K B A : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
    [Fintype I] [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
    [CommSemiring B] [Algebra R B] [Semiring A]
    (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row})
    {f g : s.clusterAlgebra S →+* A}
    (halg : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hvar : ∀ (t : Seed c row 1 B) (ht : s.Reachable t) (k : K),
      f ⟨t.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra ht S k⟩ =
        g ⟨t.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra ht S k⟩)
    (hfr : ∀ j : {i : I // i ∉ Set.range row},
      f ⟨s.chart.monomial (Finsupp.single j.val 1),
          s.frozen_coordinate_mem_clusterAlgebra S j⟩ =
        g ⟨s.chart.monomial (Finsupp.single j.val 1),
          s.frozen_coordinate_mem_clusterAlgebra S j⟩) :
    f = g := by
  let E : Subalgebra R B :=
    { carrier := {y : B | ∃ hy : y ∈ s.clusterAlgebra S, f ⟨y, hy⟩ = g ⟨y, hy⟩}
      mul_mem' := fun ⟨hx, hfx⟩ ⟨hy, hfy⟩ ↦ ⟨Subalgebra.mul_mem _ hx hy, by
        rw [show (⟨_, Subalgebra.mul_mem _ hx hy⟩ : s.clusterAlgebra S) = ⟨_, hx⟩ * ⟨_, hy⟩
          from rfl, map_mul, hfx, hfy, map_mul]⟩
      one_mem' := ⟨Subalgebra.one_mem _, by
        rw [show (⟨1, Subalgebra.one_mem _⟩ : s.clusterAlgebra S) = 1 from rfl, map_one, map_one]⟩
      add_mem' := fun ⟨hx, hfx⟩ ⟨hy, hfy⟩ ↦ ⟨Subalgebra.add_mem _ hx hy, by
        rw [show (⟨_, Subalgebra.add_mem _ hx hy⟩ : s.clusterAlgebra S) = ⟨_, hx⟩ + ⟨_, hy⟩
          from rfl, map_add, hfx, hfy, map_add]⟩
      zero_mem' := ⟨Subalgebra.zero_mem _, by
        rw [show (⟨0, Subalgebra.zero_mem _⟩ : s.clusterAlgebra S) = 0 from rfl, map_zero,
          map_zero]⟩
      algebraMap_mem' := fun r ↦ ⟨Subalgebra.algebraMap_mem _ r, halg r⟩ }
  have hle : s.clusterAlgebra S ≤ E := by
    rw [s.clusterAlgebra_le_iff S E]
    refine ⟨fun t ht k ↦ ⟨mutable_coordinate_mem_clusterAlgebra ht S k, hvar t ht k⟩,
      fun j ↦ ⟨s.frozen_coordinate_mem_clusterAlgebra S j, hfr j⟩,
      fun j hj ↦ ⟨s.inv_frozen_mem_clusterAlgebra S hj, ?_⟩⟩
    let u : s.clusterAlgebra S :=
      ⟨s.chart.monomial (Finsupp.single j.val 1), s.frozen_coordinate_mem_clusterAlgebra S j⟩
    let v : s.clusterAlgebra S :=
      ⟨((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ),
        s.inv_frozen_mem_clusterAlgebra S hj⟩
    have huv : u * v = 1 := Subtype.ext (Units.mul_inv _)
    have hvu : v * u = 1 := Subtype.ext (Units.inv_mul _)
    calc
      f v = (g v * g u) * f v := by rw [← map_mul, hvu, map_one, one_mul]
      _ = (g v * f u) * f v := by rw [← hfr j]
      _ = g v * (f u * f v) := mul_assoc _ _ _
      _ = g v := by rw [← map_mul, huv, map_one, mul_one]
  exact RingHom.ext fun x ↦ (hle x.property).2

private theorem ringHom_mem_subsemiring_of_generators
    {𝕂 R I K B A S' : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
    [Fintype I] [DecidableEq I] [DecidableEq K] {c : CoefficientSystem 𝕂 R} {row : K ↪ I}
    [CommSemiring B] [Algebra R B] [Semiring A] [SetLike S' A] [SubsemiringClass S' A]
    (s : Seed c row 1 B) (S : Set {i : I // i ∉ Set.range row})
    (T : S') (f : s.clusterAlgebra S →+* A)
    (halg : ∀ r : R, f (algebraMap R _ r) ∈ T)
    (hvar : ∀ (t : Seed c row 1 B) (ht : s.Reachable t) (k : K),
      f ⟨t.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra ht S k⟩ ∈ T)
    (hfr : ∀ j : {i : I // i ∉ Set.range row},
      f ⟨s.chart.monomial (Finsupp.single j.val 1),
          s.frozen_coordinate_mem_clusterAlgebra S j⟩ ∈ T)
    (hinv : ∀ j (hj : j ∈ S),
      f ⟨((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ),
          s.inv_frozen_mem_clusterAlgebra S hj⟩ ∈ T)
    (x : s.clusterAlgebra S) : f x ∈ T := by
  let E : Subalgebra R B :=
    { carrier := {y : B | ∃ hy : y ∈ s.clusterAlgebra S, f ⟨y, hy⟩ ∈ T}
      mul_mem' := fun ⟨hx, hfx⟩ ⟨hy, hfy⟩ ↦ ⟨Subalgebra.mul_mem _ hx hy, by
        rw [show (⟨_, Subalgebra.mul_mem _ hx hy⟩ : s.clusterAlgebra S) = ⟨_, hx⟩ * ⟨_, hy⟩
          from rfl, map_mul]
        exact mul_mem hfx hfy⟩
      one_mem' := ⟨Subalgebra.one_mem _, by
        rw [show (⟨1, Subalgebra.one_mem _⟩ : s.clusterAlgebra S) = 1 from rfl, map_one]
        exact one_mem T⟩
      add_mem' := fun ⟨hx, hfx⟩ ⟨hy, hfy⟩ ↦ ⟨Subalgebra.add_mem _ hx hy, by
        rw [show (⟨_, Subalgebra.add_mem _ hx hy⟩ : s.clusterAlgebra S) = ⟨_, hx⟩ + ⟨_, hy⟩
          from rfl, map_add]
        exact add_mem hfx hfy⟩
      zero_mem' := ⟨Subalgebra.zero_mem _, by
        rw [show (⟨0, Subalgebra.zero_mem _⟩ : s.clusterAlgebra S) = 0 from rfl, map_zero]
        exact zero_mem T⟩
      algebraMap_mem' := fun r ↦ ⟨Subalgebra.algebraMap_mem _ r, by
        rw [show (⟨algebraMap R B r, Subalgebra.algebraMap_mem _ r⟩ : s.clusterAlgebra S) =
          algebraMap R _ r from rfl]
        exact halg r⟩ }
  have hle : s.clusterAlgebra S ≤ E :=
    (s.clusterAlgebra_le_iff S E).mpr
      ⟨fun t ht k ↦ ⟨_, hvar t ht k⟩, fun j ↦ ⟨_, hfr j⟩, fun j hj ↦ ⟨_, hinv j hj⟩⟩
  exact (hle x.property).2

private theorem isMutationWord_ySeed_coefficient_comp
    {P Q K : Type*} [CoefficientSemifield P] [CoefficientSemifield Q] [DecidableEq K]
    (φ : CoefficientSemifieldHom P Q) (B : ExchangeMatrix (Function.Embedding.refl K))
    (y : K → P) (w : List K) :
    ((YSeed.mk (φ ∘ y) B).mutationWord w).coefficient =
      φ ∘ ((YSeed.mk y B).mutationWord w).coefficient := by
  have hmap : (YSeed.mk y B).map φ = YSeed.mk (φ ∘ y) B :=
    YSeed.ext (funext fun _ ↦ YSeed.map_coefficient _ _ _) (YSeed.map_exchangeMatrix _ _)
  rw [← hmap, ← YSeed.map_mutationWord]
  funext a
  exact YSeed.map_coefficient _ _ a

private theorem coordinate_mul_eq_in_clusterAlgebra_ofNormalizedBinomials
    {P I K F : Type*} [CoefficientSemifield P] [Fintype I] [DecidableEq I] [DecidableEq K]
    {row : K ↪ I} [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
    {B : ExchangeMatrix row} {y : K → P}
    {sP tP₁ tP₂ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    {w : List K} {k : K} (hwP : sP.IsMutationWord w tP₁) (hstepP : tP₁.IsMutation k tP₂) :
    (⟨(tP₂.chart.monomial (Finsupp.single (row k) 1) : F) *
        tP₁.chart.monomial (Finsupp.single (row k) 1),
        Subalgebra.mul_mem _
          (coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S (row k))
          (coordinate_mem_clusterAlgebra hwP.reachable S (row k))⟩ : sP.clusterAlgebra S) =
      MonoidAlgebra.of ℤ P
          (((YSeed.mk y B.principal).mutationWord w).coefficient k + 1)⁻¹ •
        (MonoidAlgebra.of ℤ P (((YSeed.mk y B.principal).mutationWord w).coefficient k) •
            ∏ i : {i : I // i ≠ row k},
              ⟨tP₁.chart.monomial (Finsupp.single i.val 1),
                coordinate_mem_clusterAlgebra hwP.reachable S i.val⟩ ^
                ((B.mutationWord w).matrix i.val k)⁺.toNat +
          ∏ i : {i : I // i ≠ row k},
            ⟨tP₁.chart.monomial (Finsupp.single i.val 1),
              coordinate_mem_clusterAlgebra hwP.reachable S i.val⟩ ^
              ((B.mutationWord w).matrix i.val k)⁻.toNat) := by
  have hwP_state : tP₁.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      ((YSeed.mk y B.principal).mutationWord w).coefficient := by
    rw [hwP.state_eq, hstateP, ExchangeData.mutationWord_ofNormalizedBinomials]
  have hexP := tP₁.exchangeElement_mul_coordinate_ofNormalizedBinomials hwP_state k
  rw [← hstepP.coordinate_eq, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits] at hexP
  apply Subtype.ext
  simpa using hexP

private theorem laurentChart_mapRingHom_clusterLaurentExpansion_step_aux
    {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
    [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
    [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
    [CommRing C'] [CommRing G] [Algebra C' G]
    (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
    (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP₁ tP₂ : Seed _ row 1 F} {tG₁ tG₂ : Seed _ row 1 G} {k : K}
    (hwP : sP.IsMutationWord w tP₁) (hstepP : tP₁.IsMutation k tP₂)
    (hwG : sG.IsMutationWord w tG₁) (hstepG : tG₁.IsMutation k tG₂)
    (ih : ∀ j : I,
      sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
          (sP.clusterLaurentExpansion S hleP
            ⟨tP₁.chart.monomial (Finsupp.single j 1),
              coordinate_mem_clusterAlgebra hwP.reachable S j⟩)) =
        (tG₁.chart.monomial (Finsupp.single j 1) : G)) :
    ∀ j : I,
      sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
          (sP.clusterLaurentExpansion S hleP
            ⟨tP₂.chart.monomial (Finsupp.single j 1),
              coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S j⟩)) =
        (tG₂.chart.monomial (Finsupp.single j 1) : G) := by
  intro j
  obtain rfl | hj := eq_or_ne j (row k)
  · apply (tG₁.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_right_cancel
    let F_hom : sP.clusterAlgebra S →+* G :=
      (sG.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ)).comp
        (sP.clusterLaurentExpansion S hleP).toRingHom
    have hF_alg (r : MonoidAlgebra ℤ P) :
        F_hom (algebraMap (MonoidAlgebra ℤ P) _ r) = algebraMap C' G (ψ r) := by
      simpa only [F_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.commutes] using laurentChart_mapRingHom_algebraMap sG ψ r
    have hwG_state : tG₁.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
        ((YSeed.mk (σ ∘ y) B.principal).mutationWord w).coefficient := by
      rw [hwG.state_eq, hstateG, ExchangeData.mutationWord_ofNormalizedBinomials]
    have hexG := tG₁.exchangeElement_mul_coordinate_ofNormalizedBinomials hwG_state k
    rw [← hstepG.coordinate_eq] at hexG
    have hih (j' : I) :
        F_hom ⟨tP₁.chart.monomial (Finsupp.single j' 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j'⟩ =
          (tG₁.chart.monomial (Finsupp.single j' 1) : G) := ih j'
    have hcoeff : ((YSeed.mk (σ ∘ y) B.principal).mutationWord w).coefficient =
        σ ∘ ((YSeed.mk y B.principal).mutationWord w).coefficient :=
      isMutationWord_ySeed_coefficient_comp σ B.principal y w
    have hmul : F_hom ⟨tP₂.chart.monomial (Finsupp.single (row k) 1),
          coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S (row k)⟩ *
        (tG₁.chart.monomial (Finsupp.single (row k) 1) : G) =
        F_hom ⟨(tP₂.chart.monomial (Finsupp.single (row k) 1) : F) *
            tP₁.chart.monomial (Finsupp.single (row k) 1),
          Subalgebra.mul_mem _
            (coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S (row k))
            (coordinate_mem_clusterAlgebra hwP.reachable S (row k))⟩ := by
      rw [← hih (row k), ← map_mul]; rfl
    change F_hom ⟨tP₂.chart.monomial (Finsupp.single (row k) 1),
          coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S (row k)⟩ *
        (tG₁.chart.monomial (Finsupp.single (row k) 1) : G) = _
    rw [hmul, coordinate_mul_eq_in_clusterAlgebra_ofNormalizedBinomials hstateP S hwP hstepP,
      Algebra.smul_def, Algebra.smul_def, map_mul, map_add, map_mul, map_prod, map_prod]
    simp only [map_pow, hF_alg, hih]
    rw [hexG, hcoeff, Algebra.smul_def, Algebra.smul_def]
    simp only [Function.comp_apply, hψ, map_inv, map_add, map_one]
  · have hP :
        (⟨(tP₂.chart.monomial (Finsupp.single j 1) : F),
          coordinate_mem_clusterAlgebra (hwP.reachable.trans hstepP.step.reachable) S j⟩ :
          sP.clusterAlgebra S) =
          ⟨tP₁.chart.monomial (Finsupp.single j 1),
            coordinate_mem_clusterAlgebra hwP.reachable S j⟩ :=
      Subtype.ext (congrArg Units.val (hstepP.coordinate_eq_of_ne j hj))
    rw [hP, hstepG.coordinate_eq_of_ne j hj]
    exact ih j

private theorem laurentChart_mapRingHom_clusterLaurentExpansion_word_aux
    {P Q' I K F C' G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q']
    [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
    [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
    [CommRing C'] [CommRing G] [Algebra C' G]
    (σ : CoefficientSemifieldHom P Q') (φ' : Q' →* C'ˣ) (ψ : MonoidAlgebra ℤ P →+* C')
    (hψ : ∀ p : P, ψ (MonoidAlgebra.of ℤ P p) = (φ' (σ p) : C'))
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sG : Seed (CoefficientSystem.ofCoefficientSemifield φ') row 1 G}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateG : sG.state = ExchangeData.ofNormalizedBinomials B (σ ∘ y))
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tG : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwG : sG.IsMutationWord w tG) (j : I) :
    sG.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ
        (sP.clusterLaurentExpansion S hleP
          ⟨tP.chart.monomial (Finsupp.single j 1),
            coordinate_mem_clusterAlgebra hwP.reachable S j⟩)) =
      (tG.chart.monomial (Finsupp.single j 1) : G) := by
  induction w using List.reverseRecOn generalizing tP tG j with
  | nil =>
    obtain rfl := isMutationWord_nil_iff.mp hwP
    obtain rfl := isMutationWord_nil_iff.mp hwG
    have hX : sP.clusterLaurentExpansion S hleP
        ⟨sP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra (Reachable.refl sP) S j⟩ = LaurentRing.X j := by
      apply sP.laurentChart_injective
      rw [laurentChart_clusterLaurentExpansion, laurentChart_X]
    rw [hX, LaurentRing.mapRingHom_X, laurentChart_X]
  | append_singleton w k ih =>
    obtain ⟨tP₁, hwP₁, hstepP₁⟩ := isMutationWord_append_iff.mp hwP
    obtain ⟨tG₁, hwG₁, hstepG₁⟩ := isMutationWord_append_iff.mp hwG
    exact laurentChart_mapRingHom_clusterLaurentExpansion_step_aux σ φ' ψ hψ hstateP hstateG S
      hleP hwP₁ (isMutationWord_singleton_iff.mp hstepP₁) hwG₁
      (isMutationWord_singleton_iff.mp hstepG₁) (fun j' ↦ ih hwP₁ hwG₁ j') j

end Helpers

section SemifieldHom

variable {P Q I K F G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommRing G] [Algebra (MonoidAlgebra ℤ Q) G]

private theorem laurentChart_mapRingHom_clusterLaurentExpansion_word
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G}
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tQ : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwQ : sQ.IsMutationWord w tQ) (j : I) :
    sQ.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (sP.clusterLaurentExpansion S hleP
          ⟨tP.chart.monomial (Finsupp.single j 1),
            coordinate_mem_clusterAlgebra hwP.reachable S j⟩)) =
      (tQ.chart.monomial (Finsupp.single j 1) : G) :=
  laurentChart_mapRingHom_clusterLaurentExpansion_word_aux φ
    (MonoidAlgebra.of ℤ Q).toHomUnits (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
    (fun p ↦ by simp [MonoidAlgebra.of_apply]) hstateP hstateQ S hleP hwP hwQ j

private theorem clusterAlgebra_hom_mem_target_of_semifieldHom
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G}
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    sQ.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (sP.clusterLaurentExpansion S hleP x)) ∈
      sQ.clusterAlgebra S := by
  let ψ := MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom
  let G_hom : sP.clusterAlgebra S →+* G :=
    (sQ.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ)).comp
      (sP.clusterLaurentExpansion S hleP).toRingHom
  refine ringHom_mem_subsemiring_of_generators sP S (sQ.clusterAlgebra S) G_hom
    (fun r ↦ ?_) (fun tP htP k ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ ?_) x
  · simpa only [G_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, laurentChart_mapRingHom_algebraMap] using
      (sQ.clusterAlgebra S).algebraMap_mem (ψ r)
  · obtain ⟨w, hwP⟩ := reachable_iff_exists_isMutationWord.mp htP
    let htot := isTotal_isGenerating_ofCoefficientSemifield (P := Q) (row := row) (F := G)
    let tQ := htot.mutationWord ⟨sQ, hsQ⟩ w
    have hwQ : sQ.IsMutationWord w tQ.val := htot.isMutationWord_mutationWord ⟨sQ, hsQ⟩ w
    have hval := laurentChart_mapRingHom_clusterLaurentExpansion_word φ hstateP hstateQ S
      hleP hwP hwQ (row k)
    change G_hom ⟨tP.chart.monomial (Finsupp.single (row k) 1), _⟩ ∈ sQ.clusterAlgebra S
    simpa only [G_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, hval]
      using mutable_coordinate_mem_clusterAlgebra hwQ.reachable S k
  · have hval := laurentChart_mapRingHom_clusterLaurentExpansion_word φ hstateP hstateQ S
      hleP (IsMutationWord.nil sP) (IsMutationWord.nil sQ) j.val
    change G_hom ⟨sP.chart.monomial (Finsupp.single j.val 1), _⟩ ∈ sQ.clusterAlgebra S
    simpa only [G_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, hval]
      using sQ.frozen_coordinate_mem_clusterAlgebra S j
  · dsimp only [G_hom]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      clusterLaurentExpansion_inv_frozen _ _ _ hj, AddMonoidAlgebra.mapRingHom_single, map_one,
      laurentChart_single, one_smul, ← sQ.chart.monomial_inv sQ.isAlt]
    exact sQ.inv_frozen_mem_clusterAlgebra S hj

/-- A coefficient-semifield homomorphism `φ : CoefficientSemifieldHom P Q` induces a canonical
ring homomorphism `sP.clusterAlgebra S →+* sQ.clusterAlgebra S` intertwining the normalized
Laurent expansions whenever `sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ` and `sQ` is
generating. -/
noncomputable def clusterAlgebraHomOfSemifieldHom
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) :
    sP.clusterAlgebra S →+* sQ.clusterAlgebra S :=
  RingHom.codRestrict
    ((sQ.laurentChart.toRingHom.comp
        (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
          (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom))).comp
      (sP.clusterLaurentExpansion S hleP).toRingHom)
    (sQ.clusterAlgebra S)
    (clusterAlgebra_hom_mem_target_of_semifieldHom φ hstateP hsQ hstateQ S hleP)

/-- Unfolding the ambient value of `clusterAlgebraHomOfSemifieldHom`. -/
theorem val_clusterAlgebraHomOfSemifieldHom
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP x :
        sQ.clusterAlgebra S) : G) =
      sQ.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (sP.clusterLaurentExpansion S hleP x)) := by
  simp [clusterAlgebraHomOfSemifieldHom]

/-- `clusterAlgebraHomOfSemifieldHom` acts on ground scalars via
`MonoidAlgebra.mapDomainRingHom`. -/
@[simp]
theorem clusterAlgebraHomOfSemifieldHom_algebraMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (r : MonoidAlgebra ℤ P) :
    clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP
        (algebraMap (MonoidAlgebra ℤ P) _ r) =
      algebraMap (MonoidAlgebra ℤ Q) _ (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom r) := by
  apply Subtype.ext
  rw [val_clusterAlgebraHomOfSemifieldHom, AlgHom.commutes, laurentChart_mapRingHom_algebraMap]
  rfl

/-- Along matching mutation words, `clusterAlgebraHomOfSemifieldHom` maps each seed coordinate to
the corresponding coordinate over `Q`. -/
theorem val_clusterAlgebraHomOfSemifieldHom_coordinate
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tQ : Seed _ row 1 G}
    (hwP : sP.IsMutationWord w tP) (hwQ : sQ.IsMutationWord w tQ) (j : I) :
    ((clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ : sQ.clusterAlgebra S) : G) =
      (tQ.chart.monomial (Finsupp.single j 1) : G) := by
  rw [val_clusterAlgebraHomOfSemifieldHom]
  exact laurentChart_mapRingHom_clusterLaurentExpansion_word φ hstateP hstateQ S hleP hwP hwQ j

/-- `clusterAlgebraHomOfSemifieldHom` is uniquely characterized by its action on `ℤ[P]`, reachable
mutable coordinates along words, and initial frozen coordinates. -/
theorem clusterAlgebraHomOfSemifieldHom_unique
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (f : sP.clusterAlgebra S →+* sQ.clusterAlgebra S)
    (halg : ∀ r : MonoidAlgebra ℤ P,
      f (algebraMap (MonoidAlgebra ℤ P) _ r) =
        algebraMap (MonoidAlgebra ℤ Q) _ (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom r))
    (hvar : ∀ (w : List K) (tP : Seed _ row 1 F) (tQ : Seed _ row 1 G)
      (hwP : sP.IsMutationWord w tP) (_hwQ : sQ.IsMutationWord w tQ) (k : K),
      (f ⟨tP.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩ : G) =
        tQ.chart.monomial (Finsupp.single (row k) 1))
    (hfr : ∀ j : {i : I // i ∉ Set.range row},
      (f ⟨sP.chart.monomial (Finsupp.single j.val 1),
          sP.frozen_coordinate_mem_clusterAlgebra S j⟩ : G) =
        sQ.chart.monomial (Finsupp.single j.val 1)) :
    f = clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP := by
  refine eq_of_clusterAlgebra_generators sP S
    (fun r ↦ (halg r).trans
      (clusterAlgebraHomOfSemifieldHom_algebraMap sP sQ φ hstateP hsQ hstateQ S hleP r).symm)
    (fun tP htP k ↦ Subtype.ext ?_) (fun j ↦ Subtype.ext ?_)
  · obtain ⟨w, hwP⟩ := reachable_iff_exists_isMutationWord.mp htP
    let htot := isTotal_isGenerating_ofCoefficientSemifield (P := Q) (row := row) (F := G)
    let tQ := htot.mutationWord ⟨sQ, hsQ⟩ w
    have hwQ : sQ.IsMutationWord w tQ.val := htot.isMutationWord_mutationWord ⟨sQ, hsQ⟩ w
    exact (hvar w tP tQ.val hwP hwQ k).trans
      (val_clusterAlgebraHomOfSemifieldHom_coordinate sP sQ φ hstateP hsQ hstateQ S hleP
        hwP hwQ (row k)).symm
  · exact (hfr j).trans
      (val_clusterAlgebraHomOfSemifieldHom_coordinate sP sQ φ hstateP hsQ hstateQ S hleP
        (IsMutationWord.nil sP) (IsMutationWord.nil sQ) j.val).symm

/-- `clusterAlgebraHomOfSemifieldHom` commutes with `clusterLaurentExpansion` via
`AddMonoidAlgebra.mapRingHom`. -/
theorem clusterLaurentExpansion_clusterAlgebraHomOfSemifieldHom
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleQ : sQ.clusterAlgebra S ≤ sQ.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    sQ.clusterLaurentExpansion S hleQ
        (clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP x) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (sP.clusterLaurentExpansion S hleP x) := by
  apply sQ.laurentChart_injective
  rw [laurentChart_clusterLaurentExpansion, ← val_clusterAlgebraHomOfSemifieldHom]

/-- `clusterAlgebraHomOfSemifieldHom` for `CoefficientSemifieldHom.id` is the identity map. -/
theorem clusterAlgebraHomOfSemifieldHom_id
    {B : ExchangeMatrix row} {y : K → Q}
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleQ : sQ.clusterAlgebra S ≤ sQ.chartAlgebra Set.univ) :
    clusterAlgebraHomOfSemifieldHom sQ sQ (CoefficientSemifieldHom.id Q) hstateQ hsQ
        (by simpa using hstateQ) S hleQ =
      RingHom.id (sQ.clusterAlgebra S) := by
  symm
  refine clusterAlgebraHomOfSemifieldHom_unique sQ sQ (CoefficientSemifieldHom.id Q) hstateQ hsQ
    (by simpa using hstateQ) S hleQ (RingHom.id _) ?_ ?_ (fun _ ↦ rfl)
  · intro r
    rw [RingHom.id_apply,
      show (CoefficientSemifieldHom.id Q).toMonoidHom = MonoidHom.id Q by ext x; simp,
      MonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply]
  · intro w tQ tQ' hwQ hwQ' k
    obtain rfl := hwQ.eq hwQ'
    rfl

/-- `clusterAlgebraHomOfSemifieldHom` is functorial under composition of coefficient-semifield
homomorphisms. -/
theorem clusterAlgebraHomOfSemifieldHom_comp
    {R' H' : Type*} [CoefficientSemifield R'] [CommRing H'] [Algebra (MonoidAlgebra ℤ R') H']
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (sR : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ R').toHomUnits)
      row 1 H')
    (φ : CoefficientSemifieldHom P Q) (χ : CoefficientSemifieldHom Q R')
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (hsR : sR.IsGenerating) (hstateR : sR.state = ExchangeData.ofNormalizedBinomials B (χ ∘ φ ∘ y))
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleQ : sQ.clusterAlgebra S ≤ sQ.chartAlgebra Set.univ) :
    (clusterAlgebraHomOfSemifieldHom sQ sR χ hstateQ hsR hstateR S hleQ).comp
        (clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP) =
      clusterAlgebraHomOfSemifieldHom sP sR (χ.comp φ) hstateP hsR
        (by simpa [Function.comp_def] using hstateR) S hleP := by
  refine clusterAlgebraHomOfSemifieldHom_unique sP sR (χ.comp φ) hstateP hsR
    (by simpa [Function.comp_def] using hstateR) S hleP _ ?_ ?_ ?_
  · intro r
    rw [RingHom.comp_apply, clusterAlgebraHomOfSemifieldHom_algebraMap,
      clusterAlgebraHomOfSemifieldHom_algebraMap,
      ← RingHom.comp_apply (MonoidAlgebra.mapDomainRingHom ℤ χ.toMonoidHom),
      ← MonoidAlgebra.mapDomainRingHom_comp]
    rw [show MonoidHom.comp χ.toMonoidHom φ.toMonoidHom = (χ.comp φ).toMonoidHom by
      ext x; simp]
  · intro w tP tR hwP hwR k
    let htot := isTotal_isGenerating_ofCoefficientSemifield (P := Q) (row := row) (F := G)
    let tQ := htot.mutationWord ⟨sQ, hsQ⟩ w
    have hwQ : sQ.IsMutationWord w tQ.val := htot.isMutationWord_mutationWord ⟨sQ, hsQ⟩ w
    rw [RingHom.comp_apply]
    have h1 : clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP
          ⟨tP.chart.monomial (Finsupp.single (row k) 1),
            mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩ =
        ⟨tQ.val.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra hwQ.reachable S k⟩ :=
      Subtype.ext (val_clusterAlgebraHomOfSemifieldHom_coordinate sP sQ φ hstateP hsQ hstateQ S
        hleP hwP hwQ (row k))
    rw [h1]
    exact val_clusterAlgebraHomOfSemifieldHom_coordinate sQ sR χ hstateQ hsR hstateR S hleQ
      hwQ hwR (row k)
  · intro j
    rw [RingHom.comp_apply]
    have h1 : clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP
          ⟨sP.chart.monomial (Finsupp.single j.val 1),
            sP.frozen_coordinate_mem_clusterAlgebra S j⟩ =
        ⟨sQ.chart.monomial (Finsupp.single j.val 1),
          sQ.frozen_coordinate_mem_clusterAlgebra S j⟩ :=
      Subtype.ext (val_clusterAlgebraHomOfSemifieldHom_coordinate sP sQ φ hstateP hsQ hstateQ S
        hleP (IsMutationWord.nil sP) (IsMutationWord.nil sQ) j.val)
    rw [h1]
    exact val_clusterAlgebraHomOfSemifieldHom_coordinate sQ sR χ hstateQ hsR hstateR S hleQ
      (IsMutationWord.nil sQ) (IsMutationWord.nil sR) j.val

private theorem isMutationWord_state_eq_ofNormalizedBinomials_comp
    {P Q I K G : Type*} [CoefficientSemifield P] [CoefficientSemifield Q]
    [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
    [CommRing G] [Algebra (MonoidAlgebra ℤ Q) G]
    {B : ExchangeMatrix row} {y : K → P} (φ : CoefficientSemifieldHom P Q)
    {sQ tQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G}
    (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    {w : List K} (hwQ : sQ.IsMutationWord w tQ) :
    tQ.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      (φ ∘ ((YSeed.mk y B.principal).mutationWord w).coefficient) := by
  rw [hwQ.state_eq, hstateQ, ExchangeData.mutationWord_ofNormalizedBinomials,
    isMutationWord_ySeed_coefficient_comp]

/-- Re-rooting `sP` and `sQ` along matching mutation words commutes with
`clusterAlgebraHomOfSemifieldHom`. -/
theorem clusterAlgebraHomOfSemifieldHom_reroot
    {B : ExchangeMatrix row} {y : K → P}
    {sP tP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sQ tQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G}
    (φ : CoefficientSemifieldHom P Q)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    {w : List K} (hwP : sP.IsMutationWord w tP) (hwQ : sQ.IsMutationWord w tQ)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hletP : tP.clusterAlgebra S ≤ tP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfSemifieldHom tP tQ φ
        (B := B.mutationWord w) (y := ((YSeed.mk y B.principal).mutationWord w).coefficient)
        (by rw [hwP.state_eq, hstateP, ExchangeData.mutationWord_ofNormalizedBinomials])
        (hwQ.isGenerating hsQ)
        (by
          have hy : (YSeed.mk y B.principal).map φ = YSeed.mk (φ ∘ y) B.principal :=
            YSeed.ext (funext fun _ ↦ YSeed.map_coefficient _ _ _)
              (YSeed.map_exchangeMatrix _ _)
          rw [hwQ.state_eq, hstateQ, ExchangeData.mutationWord_ofNormalizedBinomials, ← hy,
            ← YSeed.map_mutationWord]
          congr 1
          funext a
          exact YSeed.map_coefficient _ _ a)
        S hletP
        ⟨(x : F), by rw [hwP.reachable.clusterAlgebra_eq S]; exact x.property⟩ :
        tQ.clusterAlgebra S) : G) =
      (clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP x :
        sQ.clusterAlgebra S) := by
  let eP := Subalgebra.inclusion (le_of_eq (hwP.reachable.clusterAlgebra_eq S).symm)
  let eQ := Subalgebra.inclusion (le_of_eq (hwQ.reachable.clusterAlgebra_eq S))
  let htstateP : tP.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      ((YSeed.mk y B.principal).mutationWord w).coefficient := by
    rw [hwP.state_eq, hstateP, ExchangeData.mutationWord_ofNormalizedBinomials]
  let htstateQ := isMutationWord_state_eq_ofNormalizedBinomials_comp φ hstateQ hwQ
  let hom := clusterAlgebraHomOfSemifieldHom tP tQ φ htstateP (hwQ.isGenerating hsQ) htstateQ
    S hletP
  let f : sP.clusterAlgebra S →+* sQ.clusterAlgebra S :=
    eQ.toRingHom.comp (hom.comp eP.toRingHom)
  suffices h : f = clusterAlgebraHomOfSemifieldHom sP sQ φ hstateP hsQ hstateQ S hleP from
    Subtype.ext_iff.mp (RingHom.congr_fun h x)
  refine clusterAlgebraHomOfSemifieldHom_unique sP sQ φ hstateP hsQ hstateQ S hleP f
    (fun r ↦ by
      change eQ (hom (eP (algebraMap (MonoidAlgebra ℤ P) _ r))) = _
      rw [eP.commutes, clusterAlgebraHomOfSemifieldHom_algebraMap, eQ.commutes])
    (fun w' uP uQ hwuP hwuQ k ↦ ?_) (fun j ↦ ?_)
  · have htuP : tP.IsMutationWord (w.reverse ++ w') uP := hwP.reverse.append hwuP
    have htuQ : tQ.IsMutationWord (w.reverse ++ w') uQ := hwQ.reverse.append hwuQ
    have h := val_clusterAlgebraHomOfSemifieldHom_coordinate tP tQ φ htstateP (hwQ.isGenerating hsQ)
      htstateQ S hletP htuP htuQ (row k)
    change ((eQ (hom (eP ⟨(uP.chart.monomial (Finsupp.single (row k) 1) : F),
        mutable_coordinate_mem_clusterAlgebra (hwP.reachable.trans htuP.reachable) S k⟩)) :
        sQ.clusterAlgebra S) : G) = _
    rw [Subalgebra.coe_inclusion]
    exact h
  · have hfrP := hwP.reachable.frozen_coordinate_eq j.property
    have h1 := val_clusterAlgebraHomOfSemifieldHom_coordinate tP tQ φ htstateP
      (hwQ.isGenerating hsQ) htstateQ S hletP (IsMutationWord.nil tP) (IsMutationWord.nil tQ)
      j.val
    change ((eQ (hom (eP ⟨(sP.chart.monomial (Finsupp.single j.val 1) : F),
        sP.frozen_coordinate_mem_clusterAlgebra S j⟩)) : sQ.clusterAlgebra S) : G) = _
    rw [Subalgebra.coe_inclusion, show eP ⟨(sP.chart.monomial (Finsupp.single j.val 1) : F),
        sP.frozen_coordinate_mem_clusterAlgebra S j⟩ =
      ⟨tP.chart.monomial (Finsupp.single j.val 1),
        tP.frozen_coordinate_mem_clusterAlgebra S j⟩ from
      Subtype.ext (congrArg Units.val hfrP.symm), h1, hwQ.reachable.frozen_coordinate_eq j.property]

end SemifieldHom

section Realization

section NoFrozen

variable {P K C E : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing C] [CommRing E] [Algebra C E] (φ : P →* Cˣ)

private theorem laurentChart_mapRingHom_normalizedLaurent_step
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t₁ t₂ : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} {k : K} (hw₁ : s.IsMutationWord w t₁) (hstep : t₁.IsMutation k t₂)
    (ih : ∀ j : K,
      s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
          (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
          (B.normalizedLaurent y w j)) =
        (t₁.chart.monomial (Finsupp.single j 1) : E)) :
    ∀ j : K,
      s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
          (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
          (B.normalizedLaurent y (w ++ [k]) j)) =
        (t₂.chart.monomial (Finsupp.single j 1) : E) := by
  intro j
  obtain rfl | hj := eq_or_ne k j
  · apply (t₁.chart.monomial (Finsupp.single k 1)).isUnit.mul_right_cancel
    let ψ : MonoidAlgebra ℤ P →+* C :=
      (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
    let F_hom : LaurentRing (MonoidAlgebra ℤ P) K →+* E :=
      s.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (K →₀ ℤ) ψ)
    have hF_smul (r : MonoidAlgebra ℤ P) (p : LaurentRing (MonoidAlgebra ℤ P) K) :
        F_hom (r • p) = ψ r • F_hom p := by
      dsimp only [F_hom]
      rw [RingHom.comp_apply, addMonoidAlgebra_mapRingHom_smul, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_smul]
      rfl
    have hF_ih (j' : K) :
        F_hom (B.normalizedLaurent y w j') = (t₁.chart.monomial (Finsupp.single j' 1) : E) :=
      ih j'
    have hmul :
        F_hom (B.normalizedLaurent y (w ++ [k]) k) *
            (t₁.chart.monomial (Finsupp.single k 1) : E) =
          F_hom (B.normalizedLaurent y (w ++ [k]) k * B.normalizedLaurent y w k) := by
      rw [← hF_ih k, ← map_mul]
    have hw₁_state : t₁.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
        ((YSeed.mk y B).mutationWord w).coefficient := by
      rw [hw₁.state_eq, hstate, ExchangeData.mutationWord_ofNormalizedBinomials,
        B.principal_eq_self]
    have hex := t₁.exchangeElement_mul_coordinate_ofNormalizedBinomials hw₁_state k
    rw [← hstep.coordinate_eq] at hex
    simp only [Function.Embedding.refl_apply] at hex
    change F_hom (B.normalizedLaurent y (w ++ [k]) k) *
        (t₁.chart.monomial (Finsupp.single k 1) : E) = _
    rw [hmul, ExchangeMatrix.normalizedLaurent_append_singleton_mul, hF_smul, map_add, hF_smul,
      map_prod, map_prod]
    simp only [map_pow, hF_ih, ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_of,
      MonoidHom.comp_apply, Units.coeHom_apply]
    convert hex.symm <;> rfl
  · rw [normalizedLaurent_append_singleton_of_ne B y w hj.symm, ih j,
      hstep.coordinate_eq_of_ne j (fun h ↦ hj (by simpa using h.symm))]

/-- For a realized normalized binomial seed without frozen variables, applying the specialization
ring map `ℤ[P] →+* C` to the formal normalized Laurent representative recovers every reachable
cluster coordinate in the ambient ring `E`. -/
theorem IsMutationWord.laurentChart_mapRingHom_normalizedLaurent
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y w j)) =
      (t.chart.monomial (Finsupp.single j 1) : E) := by
  induction w using List.reverseRecOn generalizing t j with
  | nil =>
    obtain rfl := isMutationWord_nil_iff.mp h
    rw [normalizedLaurent_nil, LaurentRing.mapRingHom_X, laurentChart_X]
  | append_singleton w k ih =>
    obtain ⟨t₁, hw₁, hstep⟩ := isMutationWord_append_iff.mp h
    exact laurentChart_mapRingHom_normalizedLaurent_step φ hstate hw₁
      (isMutationWord_singleton_iff.mp hstep) (fun j' ↦ ih hw₁ j') j

/-- Every coordinate reached from a realized normalized binomial seed without frozen variables lies
in the initial chart algebra `s.chartAlgebra S`. -/
theorem Reachable.coordinate_mem_chartAlgebra_of_ofNormalizedBinomials_realization
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y) (ht : s.Reachable t)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (j : K) :
    (t.chart.monomial (Finsupp.single j 1) : E) ∈ s.chartAlgebra S := by
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
  rw [← hw.laurentChart_mapRingHom_normalizedLaurent φ hstate j,
    chartAlgebra_eq_chartAlgebra_univ_of_refl, laurentChart_mem_chartAlgebra_iff,
    show Set.range (Function.Embedding.refl K) = Set.univ from Set.range_id,
    Set.univ_union, LaurentRing.partiallyLaurent_univ]
  exact Algebra.mem_top

/-- For any realized normalized binomial seed without frozen variables over a commutative ring `C`,
every cluster algebra `s.clusterAlgebra S` is contained in the upper cluster algebra
`s.upperClusterAlgebra S`. -/
theorem clusterAlgebra_le_upperClusterAlgebra_of_ofNormalizedBinomials_realization
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra S := by
  rw [s.clusterAlgebra_le_upperClusterAlgebra_iff S]
  intro t ht _ hx
  obtain ⟨v, hv, k, rfl⟩ := mem_clusterVariables_iff.mp hx
  obtain ⟨w, hw⟩ := reachable_iff_exists_isMutationWord.mp ht
  have ht_state : t.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      ((YSeed.mk y B).mutationWord w).coefficient := by
    rw [hw.state_eq, hstate, ExchangeData.mutationWord_ofNormalizedBinomials, B.principal_eq_self]
  exact Reachable.coordinate_mem_chartAlgebra_of_ofNormalizedBinomials_realization φ ht_state
    (ht.symm.trans hv) S k

/-- Without frozen variables, a realized normalized binomial seed has its cluster algebra contained
in the universal Laurent chart algebra. -/
theorem clusterAlgebra_le_chartAlgebra_univ_of_ofNormalizedBinomials_realization
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.clusterAlgebra S ≤ s.chartAlgebra Set.univ := by
  refine (clusterAlgebra_le_upperClusterAlgebra_of_ofNormalizedBinomials_realization
    φ hstate S).trans ?_
  rw [← chartAlgebra_eq_chartAlgebra_univ_of_refl s S, upperClusterAlgebra_def]
  exact iInf₂_le s (Reachable.refl s)

/-- On every mutable coordinate reached by a mutation word `w`, `s.clusterLaurentExpansion` for a
realized normalized binomial seed without frozen variables evaluates the specialized formal
representative `B.normalizedLaurent y w j`. -/
theorem IsMutationWord.clusterLaurentExpansion_coordinate_of_realization
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 E}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h : s.IsMutationWord w t)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra Set.univ) (j : K) :
    s.clusterLaurentExpansion S hle
        ⟨(t.chart.monomial (Finsupp.single j 1) : E),
          mutable_coordinate_mem_clusterVariables h.reachable j |>
            s.clusterVariables_subset_clusterAlgebra S⟩ =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y w j) := by
  apply s.laurentChart_injective
  rw [laurentChart_clusterLaurentExpansion, h.laurentChart_mapRingHom_normalizedLaurent φ hstate j]

end NoFrozen

section GeneralRealization

variable {P I K F C E : Type*} [CoefficientSemifield P]
  [Fintype I] [DecidableEq I] [DecidableEq K] {row : K ↪ I}
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommRing C] [CommRing E] [Algebra C E] (φ : P →* Cˣ)

private theorem laurentChart_mapRingHom_clusterLaurentExpansion_word_realization
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tC : Seed _ row 1 E}
    (hwP : sP.IsMutationWord w tP) (hwC : sC.IsMutationWord w tC) (j : I) :
    sC.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.clusterLaurentExpansion S hleP
          ⟨tP.chart.monomial (Finsupp.single j 1),
            coordinate_mem_clusterAlgebra hwP.reachable S j⟩)) =
      (tC.chart.monomial (Finsupp.single j 1) : E) :=
  laurentChart_mapRingHom_clusterLaurentExpansion_word_aux (CoefficientSemifieldHom.id P) φ
    (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
    (fun p ↦ by simp) hstateP
    (by
      rw [show CoefficientSemifieldHom.id P ∘ y = y from funext fun _ ↦
        CoefficientSemifieldHom.id_apply _]
      exact hstateC)
    S hleP hwP hwC j

private theorem clusterAlgebra_hom_mem_target_of_realization
    {B : ExchangeMatrix row} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F}
    {sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E}
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row}) (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    sC.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.clusterLaurentExpansion S hleP x)) ∈
      sC.clusterAlgebra S := by
  let ψ : MonoidAlgebra ℤ P →+* C :=
    (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
  let G_hom : sP.clusterAlgebra S →+* E :=
    (sC.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) ψ)).comp
      (sP.clusterLaurentExpansion S hleP).toRingHom
  refine ringHom_mem_subsemiring_of_generators sP S (sC.clusterAlgebra S) G_hom
    (fun r ↦ ?_) (fun tP htP k ↦ ?_) (fun j ↦ ?_) (fun j hj ↦ ?_) x
  · simpa only [G_hom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes, laurentChart_mapRingHom_algebraMap] using
      (sC.clusterAlgebra S).algebraMap_mem (ψ r)
  · obtain ⟨w, hwP⟩ := reachable_iff_exists_isMutationWord.mp htP
    let htot := isTotal_isGenerating_admissible (cC := CoefficientSystem.ofCoefficientSemifield φ)
      (row := row) (B := E)
    let tC := htot.mutationWord ⟨sC, hsC, haC⟩ w
    have hwC : sC.IsMutationWord w tC.val := htot.isMutationWord_mutationWord ⟨sC, hsC, haC⟩ w
    have hval := laurentChart_mapRingHom_clusterLaurentExpansion_word_realization φ hstateP hstateC
      S hleP hwP hwC (row k)
    change sC.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.clusterLaurentExpansion S hleP
          ⟨tP.chart.monomial (Finsupp.single (row k) 1), _⟩)) ∈ sC.clusterAlgebra S
    rw [hval]
    exact mutable_coordinate_mem_clusterAlgebra hwC.reachable S k
  · have hval := laurentChart_mapRingHom_clusterLaurentExpansion_word_realization φ hstateP hstateC
      S hleP (IsMutationWord.nil sP) (IsMutationWord.nil sC) j.val
    change sC.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.clusterLaurentExpansion S hleP
          ⟨sP.chart.monomial (Finsupp.single j.val 1), _⟩)) ∈ sC.clusterAlgebra S
    rw [hval]
    exact sC.frozen_coordinate_mem_clusterAlgebra S j
  · dsimp only [G_hom]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      clusterLaurentExpansion_inv_frozen _ _ _ hj, AddMonoidAlgebra.mapRingHom_single, map_one,
      laurentChart_single, one_smul, ← sC.chart.monomial_inv sC.isAlt]
    exact sC.inv_frozen_mem_clusterAlgebra S hj

/-- Any unit realization `φ : P →* Cˣ` induces a canonical specialization ring homomorphism
`sP.clusterAlgebra S →+* sC.clusterAlgebra S` from the universal `ℤ[P]` cluster algebra
to any admissible generating realized seed `sC`. -/
noncomputable def clusterAlgebraHomOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ) :
    sP.clusterAlgebra S →+* sC.clusterAlgebra S :=
  RingHom.codRestrict
    ((sC.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom)).comp
      (sP.clusterLaurentExpansion S hleP).toRingHom)
    (sC.clusterAlgebra S)
    (clusterAlgebra_hom_mem_target_of_realization φ hstateP hsC haC hstateC S hleP)

/-- Unfolding the ambient value of `clusterAlgebraHomOfRealization`. -/
theorem val_clusterAlgebraHomOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP x :
        sC.clusterAlgebra S) : E) =
      sC.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.clusterLaurentExpansion S hleP x)) := by
  simp [clusterAlgebraHomOfRealization]

/-- `clusterAlgebraHomOfRealization` acts on ground scalars `ℤ[P]` via `MonoidAlgebra.lift`. -/
@[simp]
theorem clusterAlgebraHomOfRealization_algebraMap
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (r : MonoidAlgebra ℤ P) :
    clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP
        (algebraMap (MonoidAlgebra ℤ P) _ r) =
      algebraMap C (sC.clusterAlgebra S)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ) r) := by
  apply Subtype.ext
  rw [val_clusterAlgebraHomOfRealization, AlgHom.commutes, laurentChart_mapRingHom_algebraMap]
  rfl

/-- Along matching mutation words, `clusterAlgebraHomOfRealization` maps each coordinate over
`ℤ[P]` to the specialized coordinate in `E`. -/
theorem val_clusterAlgebraHomOfRealization_coordinate
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    {w : List K} {tP : Seed _ row 1 F} {tC : Seed _ row 1 E}
    (hwP : sP.IsMutationWord w tP) (hwC : sC.IsMutationWord w tC) (j : I) :
    ((clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP
        ⟨tP.chart.monomial (Finsupp.single j 1),
          coordinate_mem_clusterAlgebra hwP.reachable S j⟩ : sC.clusterAlgebra S) : E) =
      (tC.chart.monomial (Finsupp.single j 1) : E) := by
  rw [val_clusterAlgebraHomOfRealization]
  exact laurentChart_mapRingHom_clusterLaurentExpansion_word_realization φ hstateP hstateC S hleP
    hwP hwC j

/-- `clusterAlgebraHomOfRealization` is uniquely characterized by its action on `ℤ[P]`, reachable
mutable coordinates along words, and initial frozen coordinates. -/
theorem clusterAlgebraHomOfRealization_unique
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (f : sP.clusterAlgebra S →+* sC.clusterAlgebra S)
    (halg : ∀ r : MonoidAlgebra ℤ P,
      f (algebraMap (MonoidAlgebra ℤ P) _ r) =
        algebraMap C (sC.clusterAlgebra S)
          (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ) r))
    (hvar : ∀ (w : List K) (tP : Seed _ row 1 F) (tC : Seed _ row 1 E)
      (hwP : sP.IsMutationWord w tP) (_hwC : sC.IsMutationWord w tC) (k : K),
      (f ⟨tP.chart.monomial (Finsupp.single (row k) 1),
          mutable_coordinate_mem_clusterAlgebra hwP.reachable S k⟩ : E) =
        tC.chart.monomial (Finsupp.single (row k) 1))
    (hfr : ∀ j : {i : I // i ∉ Set.range row},
      (f ⟨sP.chart.monomial (Finsupp.single j.val 1),
          sP.frozen_coordinate_mem_clusterAlgebra S j⟩ : E) =
        sC.chart.monomial (Finsupp.single j.val 1)) :
    f = clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP := by
  refine eq_of_clusterAlgebra_generators sP S
    (fun r ↦ (halg r).trans
      (clusterAlgebraHomOfRealization_algebraMap φ sP sC hstateP hsC haC hstateC S hleP r).symm)
    (fun tP htP k ↦ Subtype.ext ?_) (fun j ↦ Subtype.ext ?_)
  · obtain ⟨w, hwP⟩ := reachable_iff_exists_isMutationWord.mp htP
    let htot := isTotal_isGenerating_admissible (cC := CoefficientSystem.ofCoefficientSemifield φ)
      (row := row) (B := E)
    let tC := htot.mutationWord ⟨sC, hsC, haC⟩ w
    have hwC : sC.IsMutationWord w tC.val := htot.isMutationWord_mutationWord ⟨sC, hsC, haC⟩ w
    exact (hvar w tP tC.val hwP hwC k).trans
      (val_clusterAlgebraHomOfRealization_coordinate φ sP sC hstateP hsC haC hstateC S hleP
        hwP hwC (row k)).symm
  · exact (hfr j).trans
      (val_clusterAlgebraHomOfRealization_coordinate φ sP sC hstateP hsC haC hstateC S hleP
        (IsMutationWord.nil sP) (IsMutationWord.nil sC) j.val).symm

/-- `clusterAlgebraHomOfRealization` intertwines `clusterLaurentExpansion` via
`AddMonoidAlgebra.mapRingHom`. -/
theorem clusterLaurentExpansion_clusterAlgebraHomOfRealization
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sC : Seed (CoefficientSystem.ofCoefficientSemifield φ) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsC : sC.IsGenerating) (haC : sC.Admissible)
    (hstateC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleC : sC.clusterAlgebra S ≤ sC.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    sC.clusterLaurentExpansion S hleC
        (clusterAlgebraHomOfRealization φ sP sC hstateP hsC haC hstateC S hleP x) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (sP.clusterLaurentExpansion S hleP x) := by
  apply sC.laurentChart_injective
  rw [laurentChart_clusterLaurentExpansion, ← val_clusterAlgebraHomOfRealization]

/-- Factoring a realization `φQ.comp ψ.toMonoidHom` through `clusterAlgebraHomOfSemifieldHom`. -/
theorem clusterAlgebraHomOfRealization_comp_homOfSemifieldHom
    {Q G : Type*} [CoefficientSemifield Q] [CommRing G] [Algebra (MonoidAlgebra ℤ Q) G]
    {B : ExchangeMatrix row} {y : K → P}
    (sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      row 1 F)
    (sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      row 1 G)
    (ψ : CoefficientSemifieldHom P Q) (φQ : Q →* Cˣ)
    (sCQ : Seed (CoefficientSystem.ofCoefficientSemifield φQ) row 1 E)
    (sCP : Seed (CoefficientSystem.ofCoefficientSemifield (φQ.comp ψ.toMonoidHom)) row 1 E)
    (hstateP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (hsQ : sQ.IsGenerating) (hstateQ : sQ.state = ExchangeData.ofNormalizedBinomials B (ψ ∘ y))
    (hsCQ : sCQ.IsGenerating) (haCQ : sCQ.Admissible)
    (hstateCQ : sCQ.state = ExchangeData.ofNormalizedBinomials B (ψ ∘ y))
    (hsCP : sCP.IsGenerating) (haCP : sCP.Admissible)
    (hstateCP : sCP.state = ExchangeData.ofNormalizedBinomials B y)
    (hchart : sCQ.laurentChart = sCP.laurentChart)
    (S : Set {i : I // i ∉ Set.range row})
    (hleP : sP.clusterAlgebra S ≤ sP.chartAlgebra Set.univ)
    (hleQ : sQ.clusterAlgebra S ≤ sQ.chartAlgebra Set.univ)
    (x : sP.clusterAlgebra S) :
    ((clusterAlgebraHomOfRealization φQ sQ sCQ hstateQ hsCQ haCQ hstateCQ S hleQ
        (clusterAlgebraHomOfSemifieldHom sP sQ ψ hstateP hsQ hstateQ S hleP x) :
        sCQ.clusterAlgebra S) : E) =
      (clusterAlgebraHomOfRealization (φQ.comp ψ.toMonoidHom) sP sCP hstateP hsCP haCP hstateCP
        S hleP x : sCP.clusterAlgebra S) := by
  rw [val_clusterAlgebraHomOfRealization, val_clusterAlgebraHomOfRealization,
    clusterLaurentExpansion_clusterAlgebraHomOfSemifieldHom sP sQ ψ hstateP hsQ hstateQ S hleP hleQ]
  rw [← RingHom.comp_apply (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) _),
    ← AddMonoidAlgebra.mapRingHom_comp, hchart]
  congr 3
  refine MonoidAlgebra.ringHom_ext' (Subsingleton.elim (α := ℤ →+* C) _ _)
    (MonoidHom.ext fun p ↦ ?_)
  rw [MonoidHom.coe_comp, MonoidHom.coe_comp, Function.comp_apply, Function.comp_apply]
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.lift_single]

end GeneralRealization

end Realization

end TauCeti.Seed
