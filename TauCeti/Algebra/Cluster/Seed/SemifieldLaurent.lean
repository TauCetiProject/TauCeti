/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Cluster.Seed.AlgebraExpansion
public import TauCeti.Algebra.Cluster.Seed.Classical
public import TauCeti.Algebra.Cluster.Seed.Separation

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.Cluster.Seed.Normalized

/-!
# Classical Laurent expansions over arbitrary coefficient semifields

For any coefficient semifield `P` and normalized binomial seed over `ℤ[P]`, the separation
formula and principal Laurentness give explicit integral Laurent representatives
`ExchangeMatrix.normalizedLaurent B y w j` in `LaurentRing (MonoidAlgebra ℤ P) K`. These
representatives satisfy the normalized exchange identities directly in the Laurent ring, so they
specialize along any multiplicative map `φ : P →* Cˣ` into any commutative ring `C`, proving the
Laurent phenomenon `s.clusterAlgebra S ≤ s.upperClusterAlgebra S` for every normalized binomial
seed over `C`.

On cluster algebras over `ℤ[P]`, these expansions induce functorial ring homomorphisms
`Seed.mapCoefficientSemifieldClusterAlgebra` along coefficient-semifield homomorphisms `P → Q`,
independently of the reachable chart used to construct them, as well as base-change surjections
`C ⊗[MonoidAlgebra ℤ P] A_P →ₐ[C] A_C` onto admitted ring realizations over `C`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002),
  Theorem 3.1.
* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §§2–3 (Theorem 3.7).
-/

public section

noncomputable section

namespace TauCeti

open CoefficientSemifield

private theorem mapRingHom_algebraMap {R S K : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (r : R) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) f (algebraMap R (LaurentRing R K) r) =
      algebraMap S (LaurentRing S K) (f r) :=
  RingHom.congr_fun (AddMonoidAlgebra.mapRingHom_comp_algebraMap f) r

private theorem clusterAlgebra_refl_induction {𝕂 R K A : Type*} [CommMonoidWithZero 𝕂]
    [CommSemiring R] [Fintype K] [DecidableEq K] {c : CoefficientSystem 𝕂 R}
    [Semiring A] [Algebra R A]
    (s : Seed c (Function.Embedding.refl K) 1 A)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    {M : s.clusterAlgebra S → Prop}
    (hcoord : ∀ t : Seed c (Function.Embedding.refl K) 1 A, ∀ ht : s.Reachable t, ∀ j : K,
      M ⟨(t.chart.monomial (Finsupp.single j 1) : A),
        Seed.mutable_coordinate_mem_clusterAlgebra ht S j⟩)
    (halg : ∀ r : R, M (algebraMap R (s.clusterAlgebra S) r))
    (hadd : ∀ x y, M x → M y → M (x + y))
    (hmul : ∀ x y, M x → M y → M (x * y))
    (x : s.clusterAlgebra S) : M x := by
  have hx : x ∈ Algebra.adjoin R (Set.range (s.clusterGen S)) := by
    rw [s.adjoin_clusterGen_eq_top S]
    trivial
  refine Algebra.adjoin_induction ?_ halg (fun a b _ _ ha hb ↦ hadd a b ha hb)
    (fun a b _ _ ha hb ↦ hmul a b ha hb) hx
  rintro _ ⟨gen, rfl⟩
  cases gen with
  | mutable hw k =>
    have hEq : s.clusterGen S (.mutable hw k) =
        ⟨_, Seed.mutable_coordinate_mem_clusterAlgebra hw.reachable S k⟩ :=
      Subtype.ext (s.coe_clusterGen_mutable S hw k)
    rw [hEq]
    exact hcoord _ hw.reachable k
  | frozen j => exact (j.property (Set.mem_range_self _)).elim
  | frozenInv j => exact (j.val.property (Set.mem_range_self _)).elim

section NormalizedLaurent

variable {P K : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]

/-- The explicit Laurent polynomial over `ℤ[P]` representing the `j`-th cluster coordinate
after mutation word `w` from a normalized binomial seed with initial state `(B, y)`. -/
def ExchangeMatrix.normalizedLaurent (B : ExchangeMatrix (Function.Embedding.refl K))
    (y : K → P) (w : List K) (j : K) : LaurentRing (MonoidAlgebra ℤ P) K :=
  (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹) •
    LaurentRing.aeval (R := ℤ)
      (Sum.elim LaurentRing.unitX fun k ↦
        Units.map (algebraMap (MonoidAlgebra ℤ P)
          (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
          ((MonoidAlgebra.of ℤ P).toHomUnits (y k)))
      (B.principalLaurent w j)

/-- Before any mutations, `normalizedLaurent` is the initial Laurent variable. -/
@[simp]
theorem ExchangeMatrix.normalizedLaurent_nil (B : ExchangeMatrix (Function.Embedding.refl K))
    (y : K → P) (j : K) :
    B.normalizedLaurent y [] j = LaurentRing.X j := by
  simp [ExchangeMatrix.normalizedLaurent, ← MonoidAlgebra.one_def]

/-- Appending a mutation leaves each nonpivot `normalizedLaurent` unchanged. -/
@[simp]
theorem ExchangeMatrix.normalizedLaurent_append_singleton_of_ne
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) (w : List K) {j k : K}
    (h : j ≠ k) :
    B.normalizedLaurent y (w ++ [k]) j = B.normalizedLaurent y w j := by
  simp [ExchangeMatrix.normalizedLaurent, h]

/-- Coefficient-semifield homomorphisms commute coefficientwise with `normalizedLaurent`. -/
theorem ExchangeMatrix.mapRingHom_normalizedLaurent {Q : Type*} [CoefficientSemifield Q]
    (φ : CoefficientSemifieldHom P Q) (B : ExchangeMatrix (Function.Embedding.refl K))
    (y : K → P) (w : List K) (j : K) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (B.normalizedLaurent y w j) =
      B.normalizedLaurent (φ ∘ y) w j := by
  let f : MonoidAlgebra ℤ P →+* MonoidAlgebra ℤ Q :=
    MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom
  let g : LaurentRing (MonoidAlgebra ℤ P) K →+* LaurentRing (MonoidAlgebra ℤ Q) K :=
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) f
  have hcomp : g.toIntAlgHom.comp (LaurentRing.aeval (R := ℤ)
      (Sum.elim LaurentRing.unitX fun k ↦
        Units.map (algebraMap (MonoidAlgebra ℤ P)
          (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
          ((MonoidAlgebra.of ℤ P).toHomUnits (y k)))) =
      LaurentRing.aeval (R := ℤ)
        (Sum.elim LaurentRing.unitX fun k ↦
          Units.map (algebraMap (MonoidAlgebra ℤ Q)
            (LaurentRing (MonoidAlgebra ℤ Q) K)).toMonoidHom
            ((MonoidAlgebra.of ℤ Q).toHomUnits (φ (y k)))) := by
    rw [LaurentRing.comp_aeval]
    congr 1
    funext i
    cases i with
    | inl k =>
      apply Units.ext
      simp [g, LaurentRing.val_unitX]
    | inr k =>
      apply Units.ext
      change g (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)
            (MonoidAlgebra.of ℤ P (y k))) =
          algebraMap (MonoidAlgebra ℤ Q) (LaurentRing (MonoidAlgebra ℤ Q) K)
            (MonoidAlgebra.of ℤ Q (φ (y k)))
      rw [mapRingHom_algebraMap]
      simp [f]
  have hscalar : f (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))⁻¹) =
      MonoidAlgebra.of ℤ Q (Qsf.eval (φ ∘ y) (B.principalFPolynomial w j))⁻¹ := by
    rw [← Qsf.map_eval φ y (B.principalFPolynomial w j), ← map_inv]
    simp [f]
  have hcomp_apply : g (LaurentRing.aeval _ (B.principalLaurent w j)) =
      LaurentRing.aeval _ (B.principalLaurent w j) :=
    AlgHom.congr_fun hcomp (B.principalLaurent w j)
  unfold ExchangeMatrix.normalizedLaurent
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change g (algebraMap _ _ _) * g (LaurentRing.aeval _ (B.principalLaurent w j)) = _
  rw [mapRingHom_algebraMap f, hscalar, hcomp_apply]
  rfl

end NormalizedLaurent

section NormalizedSpecialization

open Seed

variable {P K : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]

/-- In a generating normalized binomial seed over `ℤ[P]`, `s.laurentChart` sends
`B.normalizedLaurent y w j` to the `j`-th mutable coordinate after word `w`. -/
theorem Seed.IsMutationWord.laurentChart_normalizedLaurent {F : Type*} [CommRing F]
    [Algebra (MonoidAlgebra ℤ P) F]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.IsGenerating) {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    (hstate : s.state = ExchangeData.ofNormalizedBinomials B y) {w : List K}
    (h : s.IsMutationWord w t) (j : K) :
    s.laurentChart (B.normalizedLaurent y w j) =
      (t.chart.monomial (Finsupp.single j 1) : F) := by
  rw [ExchangeMatrix.normalizedLaurent, map_smul,
    h.laurentChart_aeval_eq_coordinate_mul_principalFPolynomial hs hstate
      (B.toPolynomialFractionRing_principalLaurent w j),
    Algebra.smul_def, mul_left_comm, ← map_mul, ← map_mul (MonoidAlgebra.of ℤ P),
    inv_mul_cancel, map_one, map_one, mul_one]

/-- The normalized Laurent representatives satisfy the exact normalized exchange relation directly
in `LaurentRing (MonoidAlgebra ℤ P) K`. -/
theorem ExchangeMatrix.normalizedLaurent_mul_append_singleton
    (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) (w : List K) (k : K) :
    B.normalizedLaurent y (w ++ [k]) k * B.normalizedLaurent y w k =
      (MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k + 1)⁻¹) •
        ((MonoidAlgebra.of ℤ P (((YSeed.mk y B).mutationWord w).coefficient k)) •
          (∏ i : {i : K // i ≠ k},
            B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁺.toNat) +
          ∏ i : {i : K // i ≠ k},
            B.normalizedLaurent y w i.val ^ ((B.mutationWord w).matrix i.val k)⁻.toNat) := by
  let L := LaurentRing (MonoidAlgebra ℤ P) K
  let F := FractionRing L
  let d := ExchangeData.ofNormalizedBinomials B y
  let cP := CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits
  let s₀ := Seed.ofLaurentChart (c := cP) d (ExchangeData.isNormalized_ofNormalizedBinomials _ B y)
    (Algebra.algHom (MonoidAlgebra ℤ P) L F)
    (fun _ _ h ↦ IsFractionRing.injective L F h)
  have hs₀ : s₀.IsGenerating := by
    let e0 : F ≃ₐ[L] TotalQuotient L := FractionRing.algEquiv L (TotalQuotient L)
    refine (Seed.isGenerating_iff _).mpr ⟨AlgEquiv.ofCommutes e0.symm.toRingEquiv fun r ↦ ?_,
      fun p ↦ ?_⟩
    · rw [AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_eq,
        IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) L (TotalQuotient L),
        IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) L F]
      exact (AlgEquiv.commutes (R := L) (A₁ := FractionRing L) (A₂ := TotalQuotient L) e0 _).symm
    · simp only [s₀, Seed.laurentChart_ofLaurentChart, Algebra.algHom, AlgEquiv.ofCommutes_apply,
        AlgEquiv.coe_toRingEquiv, AlgEquiv.symm_apply_eq]
      exact (AlgEquiv.commutes (R := L) (A₁ := FractionRing L) (A₂ := TotalQuotient L) e0 p).symm
  have htot : IsTotal {s : Seed cP (Function.Embedding.refl K) 1 F | s.IsGenerating} :=
    Seed.isTotal_isGenerating_ofCoefficientSemifield
  let t₁ := (htot.mutationWord ⟨s₀, hs₀⟩ w).val
  have hw₁ : s₀.IsMutationWord w t₁ := htot.isMutationWord_mutationWord ⟨s₀, hs₀⟩ w
  let t₂ := (htot.mutationWord ⟨s₀, hs₀⟩ (w ++ [k])).val
  have hw₂ : s₀.IsMutationWord (w ++ [k]) t₂ :=
    htot.isMutationWord_mutationWord ⟨s₀, hs₀⟩ (w ++ [k])
  obtain ⟨t₁', hw₁', hstep⟩ := Seed.isMutationWord_append_iff.mp hw₂
  obtain rfl : t₁' = t₁ := hw₁'.eq hw₁
  rw [Seed.isMutationWord_singleton_iff] at hstep
  apply s₀.laurentChart_injective
  have hstate₀ : s₀.state = d := Seed.ofLaurentChart_state d _ _ _
  simp only [map_mul, map_smul, map_add, map_prod, map_pow,
    hw₁.laurentChart_normalizedLaurent hs₀ hstate₀,
    hw₂.laurentChart_normalizedLaurent hs₀ hstate₀,
    show (t₂.chart.monomial (Finsupp.single k 1) : F) = t₁.exchangeElement k from
      hstep.coordinate_eq]
  have hex := t₁.exchangeElement_mul_coordinate_ofNormalizedBinomials
    (hw₁.state_eq_ofNormalizedBinomials hstate₀) k
  simp only [Function.Embedding.refl_apply] at hex
  exact hex

private theorem laurentChart_mapRingHom_normalizedLaurent_step
    {C A : Type*} [CommRing C] {φ : P →* Cˣ} [CommSemiring A] [Algebra C A]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t₁ t₂ : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 A}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h₁ : s.IsMutationWord w t₁) (hstep : t₁.IsMutation k t₂)
    (ih : ∀ j, s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y w j)) = (t₁.chart.monomial (Finsupp.single j 1) : A)) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y (w ++ [k]) k)) =
      (t₂.chart.monomial (Finsupp.single k 1) : A) := by
  let ψ : MonoidAlgebra ℤ P →+* C :=
    (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
  let g : LaurentRing (MonoidAlgebra ℤ P) K →+* A :=
    s.laurentChart.toRingHom.comp (AddMonoidAlgebra.mapRingHom (K →₀ ℤ) ψ)
  have hmul := congrArg g (B.normalizedLaurent_mul_append_singleton y w k)
  have hsmul (p : P) (x : LaurentRing (MonoidAlgebra ℤ P) K) :
      g ((MonoidAlgebra.of ℤ P p) • x) = (φ p : C) • g x := by
    have hp : ψ (MonoidAlgebra.of ℤ P p) = (φ p : C) := by simp [ψ]
    rw [Algebra.smul_def, map_mul]
    change s.laurentChart ((AddMonoidAlgebra.mapRingHom (K →₀ ℤ) ψ)
        (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)
          (MonoidAlgebra.of ℤ P p))) * g x = (φ p : C) • g x
    rw [mapRingHom_algebraMap ψ, hp, AlgHom.commutes, Algebra.smul_def]
  simp only [map_mul, hsmul, map_add, map_prod, map_pow] at hmul
  -- Rewrite the `g`-images via `ih` so the LHS factors out `t₁.chart.monomial k`.
  have hmul' :
      g (B.normalizedLaurent y (w ++ [k]) k) * (t₁.chart.monomial (Finsupp.single k 1) : A) =
      (φ (((YSeed.mk y B).mutationWord w).coefficient k + 1)⁻¹ : C) •
        ((φ (((YSeed.mk y B).mutationWord w).coefficient k) : C) •
            (∏ i : {i : K // i ≠ k},
              (t₁.chart.monomial (Finsupp.single i.val 1) : A) ^
                ((B.mutationWord w).matrix i.val k)⁺.toNat) +
          ∏ i : {i : K // i ≠ k},
            (t₁.chart.monomial (Finsupp.single i.val 1) : A) ^
              ((B.mutationWord w).matrix i.val k)⁻.toNat) := by
    have ih' (j : K) : s.laurentChart.toRingHom ((AddMonoidAlgebra.mapRingHom (K →₀ ℤ) ψ)
        (B.normalizedLaurent y w j)) = (t₁.chart.monomial (Finsupp.single j 1) : A) := ih j
    simpa only [g, RingHom.comp_apply, ih'] using hmul
  have hex := t₁.exchangeElement_mul_coordinate_ofNormalizedBinomials
    (h₁.state_eq_ofNormalizedBinomials hs) k
  simp only [Function.Embedding.refl_apply, ← hstep.coordinate_eq] at hex
  exact (t₁.chart.monomial (Finsupp.single k 1)).isUnit.mul_right_cancel (hmul'.trans hex.symm)

/-- For any commutative ring `C`, multiplicative map `φ : P →* Cˣ`, and normalized binomial
seed over `C`, the specialization of `B.normalizedLaurent y w j` evaluates to the `j`-th
mutable coordinate after mutation word `w`. -/
theorem Seed.IsMutationWord.laurentChart_mapRingHom_normalizedLaurent
    {C A : Type*} [CommRing C] {φ : P →* Cˣ} [CommSemiring A] [Algebra C A]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 A}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h : s.IsMutationWord w t) (j : K) :
    s.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y w j)) =
      (t.chart.monomial (Finsupp.single j 1) : A) := by
  induction w using List.reverseRecOn generalizing t j with
  | nil =>
    obtain rfl := Seed.isMutationWord_nil_iff.mp h
    simp
  | append_singleton w k ih =>
    obtain ⟨t₁, h₁, hstep⟩ := Seed.isMutationWord_append_iff.mp h
    rw [Seed.isMutationWord_singleton_iff] at hstep
    obtain rfl | hjk := eq_or_ne j k
    · exact laurentChart_mapRingHom_normalizedLaurent_step hs h₁ hstep (ih h₁)
    · rw [B.normalizedLaurent_append_singleton_of_ne y w hjk, ih h₁ j,
        hstep.coordinate_eq_of_ne j (fun hjk' ↦ hjk hjk')]

/-- The Laurent phenomenon for normalized binomial seeds over any commutative
ring `C`: every reachable mutable coordinate lies in every reachable chart algebra. -/
theorem Seed.Reachable.coordinate_mem_chartAlgebra_ofNormalizedBinomials
    {C A : Type*} [CommRing C] {φ : P →* Cˣ} [CommSemiring A] [Algebra C A]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 A}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    (ht : s.Reachable t) (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (j : K) :
    (t.chart.monomial (Finsupp.single j 1) : A) ∈ s.chartAlgebra S := by
  have hS : S = Set.univ := Set.eq_univ_of_forall fun i ↦ (i.property (Set.mem_range_self _)).elim
  rw [hS, ← s.laurentChart_range_eq_chartAlgebra_univ, AlgHom.mem_range]
  obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht
  exact ⟨_, hw.laurentChart_mapRingHom_normalizedLaurent hs j⟩

/-- Every normalized binomial seed over any commutative ring `C` satisfies `A_C ≤ U_C`. -/
theorem Seed.clusterAlgebra_le_upperClusterAlgebra_ofNormalizedBinomials
    {C A : Type*} [CommRing C] {φ : P →* Cˣ} [CommSemiring A] [Algebra C A]
    (s : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 A)
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.clusterAlgebra S ≤ s.upperClusterAlgebra S := by
  rw [s.clusterAlgebra_le_upperClusterAlgebra_iff S]
  intro t ht x hx
  obtain ⟨u, hu, j, rfl⟩ := Seed.mem_clusterVariables_iff.mp hx
  obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht
  exact (ht.symm.trans hu).coordinate_mem_chartAlgebra_ofNormalizedBinomials
    (hw.state_eq_ofNormalizedBinomials hs) S j

/-- Every normalized binomial seed over any commutative ring `C` embeds its cluster algebra
into every reachable chart algebra. -/
theorem Seed.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials
    {C A : Type*} [CommRing C] {φ : P →* Cˣ} [CommSemiring A] [Algebra C A]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 A}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y) (ht : s.Reachable t)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.clusterAlgebra S ≤ t.chartAlgebra S :=
  (s.clusterAlgebra_le_upperClusterAlgebra_ofNormalizedBinomials hs S).trans
    (s.upperClusterAlgebra_le_chartAlgebra ht S)

/-- For a normalized binomial seed over `C`, `s.clusterExpansion` sends each mutated coordinate
to the specialized `normalizedLaurent` polynomial. -/
theorem Seed.IsMutationWord.clusterExpansion_coordinate_ofNormalizedBinomials
    {C A : Type*} [CommRing C] {φ : P →* Cˣ} [CommSemiring A] [Algebra C A]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 A}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h : s.IsMutationWord w t)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) (j : K) :
    s.clusterExpansion S hle
        ⟨(t.chart.monomial (Finsupp.single j 1) : A),
          Seed.mutable_coordinate_mem_clusterAlgebra h.reachable S j⟩ =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        (B.normalizedLaurent y w j) := by
  rw [Seed.clusterExpansion_eq_iff]
  exact h.laurentChart_mapRingHom_normalizedLaurent hs j

omit [Fintype K] [DecidableEq K] in
private theorem mapRingHom_lift_self (p : LaurentRing (MonoidAlgebra ℤ P) K) :
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ P) P
          ((Units.coeHom (MonoidAlgebra ℤ P)).comp (MonoidAlgebra.of ℤ P).toHomUnits)).toRingHom
        p =
      p := by
  have hid_hom : MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ P) P
      ((Units.coeHom (MonoidAlgebra ℤ P)).comp (MonoidAlgebra.of ℤ P).toHomUnits) =
      AlgHom.id ℤ (MonoidAlgebra ℤ P) := by
    ext q
    simp
  ext a : 2
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  exact AlgHom.congr_fun hid_hom (p.coeff a)

private theorem clusterExpansion_reroot_ofNormalizedBinomials
    {C A : Type*} [CommRing C] {φ : P →* Cˣ} [CommSemiring A] [Algebra C A]
    {s t u : Seed (CoefficientSystem.ofCoefficientSemifield φ) (Function.Embedding.refl K) 1 A}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w v : List K} (ht : s.IsMutationWord w t) (hv : t.IsMutationWord v u)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (j : K) :
    s.clusterExpansion S (s.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hs ht.reachable S)
        ⟨(u.chart.monomial (Finsupp.single j 1) : A),
          Seed.mutable_coordinate_mem_clusterAlgebra (ht.append hv).reachable S j⟩ =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom
        ((B.mutationWord w).normalizedLaurent ((YSeed.mk y B).mutationWord w).coefficient v j) := by
  have ht_state := ht.state_eq_ofNormalizedBinomials hs
  let hle_t := t.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials ht_state (.refl t) S
  exact (t.clusterExpansion_reroot ht.reachable.symm S hle_t
    (s.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hs ht.reachable S)
    ⟨(u.chart.monomial (Finsupp.single j 1) : A),
      Seed.mutable_coordinate_mem_clusterAlgebra hv.reachable S j⟩).trans
    (hv.clusterExpansion_coordinate_ofNormalizedBinomials ht_state S hle_t j)

private theorem clusterExpansion_reroot_ofCoefficientSemifield
    {A : Type*} [CommSemiring A] [Algebra (MonoidAlgebra ℤ P) A]
    {s t u : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 A}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w v : List K} (ht : s.IsMutationWord w t) (hv : t.IsMutationWord v u)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (j : K) :
    s.clusterExpansion S (s.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hs ht.reachable S)
        ⟨(u.chart.monomial (Finsupp.single j 1) : A),
          Seed.mutable_coordinate_mem_clusterAlgebra (ht.append hv).reachable S j⟩ =
      (B.mutationWord w).normalizedLaurent ((YSeed.mk y B).mutationWord w).coefficient v j :=
  (clusterExpansion_reroot_ofNormalizedBinomials hs ht hv S j).trans (mapRingHom_lift_self _)

/-- Over `ℤ[P]`, `s.clusterExpansion` sends each mutated coordinate directly to
`B.normalizedLaurent y w j`. -/
theorem Seed.IsMutationWord.clusterExpansion_coordinate_ofCoefficientSemifield
    {A : Type*} [CommSemiring A] [Algebra (MonoidAlgebra ℤ P) A]
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 A}
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {w : List K} (h : s.IsMutationWord w t)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    (hle : s.clusterAlgebra S ≤ s.chartAlgebra S) (j : K) :
    s.clusterExpansion S hle
        ⟨(t.chart.monomial (Finsupp.single j 1) : A),
          Seed.mutable_coordinate_mem_clusterAlgebra h.reachable S j⟩ =
      B.normalizedLaurent y w j :=
  (h.clusterExpansion_coordinate_ofNormalizedBinomials hs S hle j).trans
    (mapRingHom_lift_self _)

end NormalizedSpecialization

section SemifieldHom

open Seed

variable {P Q R' K F FQ FR : Type*} [CoefficientSemifield P] [CoefficientSemifield Q]
  [CoefficientSemifield R'] [Fintype K] [DecidableEq K]
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommSemiring FQ] [Algebra (MonoidAlgebra ℤ Q) FQ]
  [CommSemiring FR] [Algebra (MonoidAlgebra ℤ R') FR]

private theorem isMutationWord_of_append {𝕂' R'' I' K' B' : Type*}
    [CommMonoidWithZero 𝕂'] [CommSemiring R''] [Fintype I'] [DecidableEq I'] [DecidableEq K']
    {c' : CoefficientSystem 𝕂' R''} {row' : K' ↪ I'} {u' : R''ˣ} [Semiring B'] [Algebra R'' B']
    {s₀ t₀ : Seed c' row' u' B'} {w : List K'} (htot : ∀ v : List K', ∃ u, s₀.IsMutationWord v u)
    (hw : s₀.IsMutationWord w t₀) (v : List K') : ∃ u, t₀.IsMutationWord v u := by
  obtain ⟨u, hu⟩ := htot (w ++ v)
  obtain ⟨t₁, ht₁, htv⟩ := Seed.isMutationWord_append_iff.mp hu
  exact ⟨u, ht₁.eq hw ▸ htv⟩

/-- A coefficient-semifield homomorphism `φ : P → Q` induces a canonical ring homomorphism
`A_P →+* A_Q` between cluster algebras of normalized binomial seeds over `ℤ[P]` and `ℤ[Q]`. -/
def Seed.mapCoefficientSemifieldClusterAlgebra (φ : CoefficientSemifieldHom P Q)
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      (Function.Embedding.refl K) 1 FQ}
    (hsQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (htotQ : ∀ w : List K, ∃ tQ, sQ.IsMutationWord w tQ)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.clusterAlgebra S →+* sQ.clusterAlgebra S :=
  let hle := s.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hs (.refl s) S
  let ψ : LaurentRing (MonoidAlgebra ℤ P) K →+* LaurentRing (MonoidAlgebra ℤ Q) K :=
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
  let g : s.clusterAlgebra S →+* FQ :=
    sQ.laurentChart.toRingHom.comp (ψ.comp (s.clusterExpansion S hle).toRingHom)
  have hg : ∀ x : s.clusterAlgebra S, g x ∈ sQ.clusterAlgebra S := by
    refine clusterAlgebra_refl_induction s S (fun t ht j ↦ ?_) (fun r ↦ ?_)
      (fun _ _ ha hb ↦ by simpa only [map_add] using Subalgebra.add_mem _ ha hb)
      (fun _ _ ha hb ↦ by simpa only [map_mul] using Subalgebra.mul_mem _ ha hb)
    · obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht
      obtain ⟨tQ, htQ⟩ := htotQ w
      have hcoord : g ⟨(t.chart.monomial (Finsupp.single j 1) : F),
            Seed.mutable_coordinate_mem_clusterAlgebra ht S j⟩ =
          (tQ.chart.monomial (Finsupp.single j 1) : FQ) := by
        simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          hw.clusterExpansion_coordinate_ofCoefficientSemifield hs S hle j,
          ψ, B.mapRingHom_normalizedLaurent φ y w j,
          ← htQ.clusterExpansion_coordinate_ofCoefficientSemifield hsQ S
            (sQ.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsQ (.refl sQ) S) j,
          laurentChart_clusterExpansion]
      rw [hcoord]
      exact Seed.mutable_coordinate_mem_clusterAlgebra htQ.reachable S j
    · have hr : g (algebraMap (MonoidAlgebra ℤ P) (s.clusterAlgebra S) r) =
          algebraMap (MonoidAlgebra ℤ Q) FQ
            (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom r) := by
        simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.commutes, ψ, mapRingHom_algebraMap]
      rw [hr]
      exact Subalgebra.algebraMap_mem _ _
  g.codRestrict (sQ.clusterAlgebra S) hg

/-- Underlying value of `mapCoefficientSemifieldClusterAlgebra` in the target ambient ring. -/
theorem Seed.val_mapCoefficientSemifieldClusterAlgebra (φ : CoefficientSemifieldHom P Q)
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      (Function.Embedding.refl K) 1 FQ}
    (hsQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (htotQ : ∀ w : List K, ∃ tQ, sQ.IsMutationWord w tQ)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (x : s.clusterAlgebra S) :
    ((s.mapCoefficientSemifieldClusterAlgebra φ hs hsQ htotQ S x : sQ.clusterAlgebra S) : FQ) =
      sQ.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
        (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (s.clusterExpansion S
          (s.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hs (.refl s) S) x)) := by
  exact RingHom.codRestrict_apply _ _ _ x

/-- `mapCoefficientSemifieldClusterAlgebra` extends the induced map of group rings
`ℤ[P] →+* ℤ[Q]`. -/
@[simp]
theorem Seed.mapCoefficientSemifieldClusterAlgebra_algebraMap (φ : CoefficientSemifieldHom P Q)
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      (Function.Embedding.refl K) 1 FQ}
    (hsQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (htotQ : ∀ w : List K, ∃ tQ, sQ.IsMutationWord w tQ)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (r : MonoidAlgebra ℤ P) :
    s.mapCoefficientSemifieldClusterAlgebra φ hs hsQ htotQ S
        (algebraMap (MonoidAlgebra ℤ P) (s.clusterAlgebra S) r) =
      algebraMap (MonoidAlgebra ℤ Q) (sQ.clusterAlgebra S)
        (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom r) := by
  ext
  rw [val_mapCoefficientSemifieldClusterAlgebra, AlgHom.commutes, mapRingHom_algebraMap,
    AlgHom.commutes]
  rfl

/-- `mapCoefficientSemifieldClusterAlgebra` sends each mutated cluster variable of `s` to the
corresponding mutated cluster variable of `sQ`. -/
theorem Seed.mapCoefficientSemifieldClusterAlgebra_coordinate (φ : CoefficientSemifieldHom P Q)
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {sQ tQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      (Function.Embedding.refl K) 1 FQ}
    (hsQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (htotQ : ∀ w : List K, ∃ tQ, sQ.IsMutationWord w tQ)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    {w : List K} (ht : s.IsMutationWord w t) (htQ : sQ.IsMutationWord w tQ) (j : K) :
    s.mapCoefficientSemifieldClusterAlgebra φ hs hsQ htotQ S
        ⟨(t.chart.monomial (Finsupp.single j 1) : F),
          Seed.mutable_coordinate_mem_clusterAlgebra ht.reachable S j⟩ =
      ⟨(tQ.chart.monomial (Finsupp.single j 1) : FQ),
        Seed.mutable_coordinate_mem_clusterAlgebra htQ.reachable S j⟩ := by
  ext
  rw [val_mapCoefficientSemifieldClusterAlgebra,
    ht.clusterExpansion_coordinate_ofCoefficientSemifield hs S _ j,
    B.mapRingHom_normalizedLaurent φ y w j,
    ← htQ.clusterExpansion_coordinate_ofCoefficientSemifield hsQ S
      (sQ.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsQ (.refl sQ) S) j,
    laurentChart_clusterExpansion]

/-- `mapCoefficientSemifieldClusterAlgebra` commutes with `clusterExpansion` in every pair of
reachable charts reached along the same mutation word. -/
theorem Seed.clusterExpansion_mapCoefficientSemifieldClusterAlgebra
    (φ : CoefficientSemifieldHom P Q)
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {sQ tQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      (Function.Embedding.refl K) 1 FQ}
    (hsQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (htotQ : ∀ w : List K, ∃ tQ, sQ.IsMutationWord w tQ)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    {w : List K} (ht : s.IsMutationWord w t) (htQ : sQ.IsMutationWord w tQ)
    (x : s.clusterAlgebra S) :
    sQ.clusterExpansion S
        (sQ.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsQ htQ.reachable S)
        (s.mapCoefficientSemifieldClusterAlgebra φ hs hsQ htotQ S x) =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (s.clusterExpansion S
          (s.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hs ht.reachable S) x) := by
  let M : s.clusterAlgebra S → Prop := fun z ↦
    sQ.clusterExpansion S
        (sQ.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsQ htQ.reachable S)
        (s.mapCoefficientSemifieldClusterAlgebra φ hs hsQ htotQ S z) =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom)
        (s.clusterExpansion S
          (s.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hs ht.reachable S) z)
  refine clusterAlgebra_refl_induction s S (M := M) (fun u hu j ↦ ?_) (fun r ↦ ?_)
    (fun _ _ ha hb ↦ by dsimp only [M] at ha hb ⊢; simp only [map_add, ha, hb])
    (fun _ _ ha hb ↦ by dsimp only [M] at ha hb ⊢; simp only [map_mul, ha, hb]) x
  · dsimp only [M]
    obtain ⟨v, hv⟩ := Seed.reachable_iff_exists_isMutationWord.mp (ht.reachable.symm.trans hu)
    obtain ⟨uQ, huQ⟩ := isMutationWord_of_append htotQ htQ v
    rw [s.mapCoefficientSemifieldClusterAlgebra_coordinate φ hs hsQ htotQ S
        (ht.append hv) (htQ.append huQ) j,
      clusterExpansion_reroot_ofCoefficientSemifield hs ht hv S j,
      clusterExpansion_reroot_ofCoefficientSemifield hsQ htQ huQ S j]
    have hmap : YSeed.mk (φ ∘ y) B = (YSeed.mk y B).map φ := by ext <;> simp
    have hcoeff : ((YSeed.mk (φ ∘ y) B).mutationWord w).coefficient =
        φ ∘ ((YSeed.mk y B).mutationWord w).coefficient := by
      rw [hmap, ← (YSeed.mk y B).map_mutationWord φ w]
      funext i
      exact YSeed.map_coefficient _ φ i
    rw [hcoeff, (B.mutationWord w).mapRingHom_normalizedLaurent]
  · simp only [M, mapCoefficientSemifieldClusterAlgebra_algebraMap, AlgHom.commutes,
      mapRingHom_algebraMap]

/-- The identity coefficient-semifield homomorphism induces the identity ring homomorphism on
cluster algebras. -/
@[simp]
theorem Seed.mapCoefficientSemifieldClusterAlgebra_id
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    (htot : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    s.mapCoefficientSemifieldClusterAlgebra (CoefficientSemifieldHom.id P) hs
        (by simpa using hs) htot S =
      RingHom.id (s.clusterAlgebra S) := by
  ext x
  rw [val_mapCoefficientSemifieldClusterAlgebra]
  have hid : MonoidAlgebra.mapDomainAlgHom ℤ ℤ (CoefficientSemifieldHom.id P).toMonoidHom =
      AlgHom.id ℤ (MonoidAlgebra ℤ P) := by
    ext p
    simp
  rw [show MonoidAlgebra.mapDomainRingHom ℤ (CoefficientSemifieldHom.id P).toMonoidHom =
      RingHom.id (MonoidAlgebra ℤ P) from by
    change (MonoidAlgebra.mapDomainAlgHom ℤ ℤ
        (CoefficientSemifieldHom.id P).toMonoidHom).toRingHom =
      (AlgHom.id ℤ (MonoidAlgebra ℤ P)).toRingHom
    exact congrArg AlgHom.toRingHom hid]
  simp

/-- `mapCoefficientSemifieldClusterAlgebra` respects composition of coefficient-semifield
homomorphisms. -/
theorem Seed.mapCoefficientSemifieldClusterAlgebra_comp
    (φ : CoefficientSemifieldHom P Q) (χ : CoefficientSemifieldHom Q R')
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {sQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      (Function.Embedding.refl K) 1 FQ}
    (hsQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (htotQ : ∀ w : List K, ∃ tQ, sQ.IsMutationWord w tQ)
    {sR : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ R').toHomUnits)
      (Function.Embedding.refl K) 1 FR}
    (hsR : sR.state = ExchangeData.ofNormalizedBinomials B ((χ.comp φ) ∘ y))
    (htotR : ∀ w : List K, ∃ tR, sR.IsMutationWord w tR)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    (sQ.mapCoefficientSemifieldClusterAlgebra χ hsQ
          (by simpa [Function.comp_def] using hsR) htotR S).comp
        (s.mapCoefficientSemifieldClusterAlgebra φ hs hsQ htotQ S) =
      s.mapCoefficientSemifieldClusterAlgebra (χ.comp φ) hs hsR htotR S := by
  ext x
  simp only [RingHom.comp_apply, val_mapCoefficientSemifieldClusterAlgebra]
  rw [s.clusterExpansion_mapCoefficientSemifieldClusterAlgebra φ hs hsQ htotQ S
      (Seed.IsMutationWord.nil s) (Seed.IsMutationWord.nil sQ)]
  change sR.laurentChart (((AddMonoidAlgebra.mapRingHom (K →₀ ℤ)
      (MonoidAlgebra.mapDomainRingHom ℤ χ.toMonoidHom)).comp
      (AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom))) _) =
    _
  rw [← AddMonoidAlgebra.mapRingHom_comp]
  have hcomp : (MonoidAlgebra.mapDomainAlgHom ℤ ℤ χ.toMonoidHom).comp
      (MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ.toMonoidHom) =
      MonoidAlgebra.mapDomainAlgHom ℤ ℤ (χ.comp φ).toMonoidHom := by
    ext p
    simp
  rw [show (MonoidAlgebra.mapDomainRingHom ℤ χ.toMonoidHom).comp
      (MonoidAlgebra.mapDomainRingHom ℤ φ.toMonoidHom) =
      MonoidAlgebra.mapDomainRingHom ℤ (χ.comp φ).toMonoidHom from
    congrArg AlgHom.toRingHom hcomp]

private theorem state_eq_ofNormalizedBinomials_map
    (φ : CoefficientSemifieldHom P Q) {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sQ tQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      (Function.Embedding.refl K) 1 FQ}
    (hsQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    {w : List K} (htQ : sQ.IsMutationWord w tQ) :
    tQ.state = ExchangeData.ofNormalizedBinomials (B.mutationWord w)
      (φ ∘ ((YSeed.mk y B).mutationWord w).coefficient) := by
  have hmap : YSeed.mk (φ ∘ y) B = (YSeed.mk y B).map φ := by ext <;> simp
  rw [htQ.state_eq_ofNormalizedBinomials hsQ, hmap, ← (YSeed.mk y B).map_mutationWord φ w]
  congr 1
  funext i
  exact YSeed.map_coefficient _ φ i

/-- Constructing `mapCoefficientSemifieldClusterAlgebra` at any reachable chart pair `(t, tQ)`
yields the same ring homomorphism as constructing it at `(s, sQ)`. -/
theorem Seed.mapCoefficientSemifieldClusterAlgebra_eq_of_isMutationWord
    (φ : CoefficientSemifieldHom P Q)
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hs : s.state = ExchangeData.ofNormalizedBinomials B y)
    {sQ tQ : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ Q).toHomUnits)
      (Function.Embedding.refl K) 1 FQ}
    (hsQ : sQ.state = ExchangeData.ofNormalizedBinomials B (φ ∘ y))
    (htotQ : ∀ w : List K, ∃ tQ, sQ.IsMutationWord w tQ)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    {w : List K} (ht : s.IsMutationWord w t) (htQ : sQ.IsMutationWord w tQ)
    (x : s.clusterAlgebra S) :
    ((t.mapCoefficientSemifieldClusterAlgebra φ
          (ht.state_eq_ofNormalizedBinomials hs)
          (by
            have hmap : YSeed.mk (φ ∘ y) B = (YSeed.mk y B).map φ := by ext <;> simp
            rw [htQ.state_eq_ofNormalizedBinomials hsQ, hmap,
              ← (YSeed.mk y B).map_mutationWord φ w]
            congr 1
            funext i
            exact YSeed.map_coefficient _ φ i)
          (fun v ↦
            let ⟨u, hu⟩ := htotQ (w ++ v)
            let ⟨_, h₁, h₂⟩ := Seed.isMutationWord_append_iff.mp hu
            ⟨u, h₁.eq htQ ▸ h₂⟩) S
          ⟨x.val, by rw [ht.reachable.clusterAlgebra_eq]; exact x.property⟩ : tQ.clusterAlgebra S) :
        FQ) =
      s.mapCoefficientSemifieldClusterAlgebra φ hs hsQ htotQ S x := by
  have htotQ_t : ∀ v : List K, ∃ u, tQ.IsMutationWord v u :=
    fun v ↦ isMutationWord_of_append htotQ htQ v
  let cast (z : s.clusterAlgebra S) : t.clusterAlgebra S :=
    ⟨z.val, by rw [ht.reachable.clusterAlgebra_eq]; exact z.property⟩
  let M : s.clusterAlgebra S → Prop := fun z ↦
    ((t.mapCoefficientSemifieldClusterAlgebra φ (ht.state_eq_ofNormalizedBinomials hs)
      (state_eq_ofNormalizedBinomials_map φ hsQ htQ) htotQ_t S (cast z) :
        tQ.clusterAlgebra S) : FQ) =
      s.mapCoefficientSemifieldClusterAlgebra φ hs hsQ htotQ S z
  refine clusterAlgebra_refl_induction s S (M := M) (fun u hu j ↦ ?_) (fun r ↦ ?_)
    (fun a b ha hb ↦ by
      dsimp only [M] at ha hb ⊢
      rw [show cast (a + b) = cast a + cast b from rfl, map_add, map_add, Subalgebra.coe_add,
        Subalgebra.coe_add, ha, hb])
    (fun a b ha hb ↦ by
      dsimp only [M] at ha hb ⊢
      rw [show cast (a * b) = cast a * cast b from rfl, map_mul, map_mul, Subalgebra.coe_mul,
        Subalgebra.coe_mul, ha, hb]) x
  · dsimp only [M, cast]
    obtain ⟨v, hv⟩ := Seed.reachable_iff_exists_isMutationWord.mp (ht.reachable.symm.trans hu)
    obtain ⟨uQ, huQ⟩ := isMutationWord_of_append htotQ htQ v
    have hlhs := t.mapCoefficientSemifieldClusterAlgebra_coordinate φ
      (ht.state_eq_ofNormalizedBinomials hs) (state_eq_ofNormalizedBinomials_map φ hsQ htQ)
      htotQ_t S hv huQ j
    have hrhs := s.mapCoefficientSemifieldClusterAlgebra_coordinate φ hs hsQ htotQ S
      (ht.append hv) (htQ.append huQ) j
    simpa only [Subalgebra.coe_mk] using
      (congrArg Subtype.val hlhs).trans (congrArg Subtype.val hrhs).symm
  · dsimp only [M, cast]
    rw [show (⟨(algebraMap (MonoidAlgebra ℤ P) (s.clusterAlgebra S) r).val, _⟩ :
        t.clusterAlgebra S) = algebraMap (MonoidAlgebra ℤ P) (t.clusterAlgebra S) r from rfl,
      mapCoefficientSemifieldClusterAlgebra_algebraMap,
      mapCoefficientSemifieldClusterAlgebra_algebraMap]
    rfl

end SemifieldHom

section RingRealization

open Seed TensorProduct

variable {P C K F FC : Type*} [CoefficientSemifield P] [CommRing C]
  [Fintype K] [DecidableEq K]
  [CommSemiring F] [Algebra (MonoidAlgebra ℤ P) F]
  [CommSemiring FC] [Algebra C FC]

private theorem algebraMap_monoidAlgebra_eq_lift {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C)) :
    algebraMap (MonoidAlgebra ℤ P) C =
      (MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ)).toRingHom := by
  have h : (Algebra.ofId (MonoidAlgebra ℤ P) C).restrictScalars ℤ =
      MonoidAlgebra.lift ℤ C P ((Units.coeHom C).comp φ) := by
    ext p
    rw [AlgHom.coe_restrictScalars', Algebra.ofId_apply, ← MonoidAlgebra.of_apply, hφ,
      MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, MonoidHom.comp_apply,
      Units.coeHom_apply]
    simp
  exact congrArg AlgHom.toRingHom h

/-- Realize the cluster algebra over `ℤ[P]` inside an admitted normalized binomial seed over a
commutative ring `C`, sending each `ℤ[P]`-cluster variable to its `C`-realization. -/
def Seed.realizeNormalizedClusterAlgebra {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    {sC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    sP.clusterAlgebra S →ₐ[MonoidAlgebra ℤ P] sC.clusterAlgebra S :=
  let hle := sP.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsP (.refl sP) S
  let ψ : LaurentRing (MonoidAlgebra ℤ P) K →+* LaurentRing C K :=
    AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (algebraMap (MonoidAlgebra ℤ P) C)
  let g : sP.clusterAlgebra S →+* FC :=
    sC.laurentChart.toRingHom.comp (ψ.comp (sP.clusterExpansion S hle).toRingHom)
  have hg : ∀ x : sP.clusterAlgebra S, g x ∈ sC.clusterAlgebra S := by
    refine clusterAlgebra_refl_induction sP S (fun tP htP j ↦ ?_) (fun r ↦ ?_)
      (fun _ _ ha hb ↦ by simpa only [map_add] using Subalgebra.add_mem _ ha hb)
      (fun _ _ ha hb ↦ by simpa only [map_mul] using Subalgebra.mul_mem _ ha hb)
    · obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp htP
      obtain ⟨tC, htC⟩ := htotC w
      have hcoord : g ⟨(tP.chart.monomial (Finsupp.single j 1) : F),
            Seed.mutable_coordinate_mem_clusterAlgebra htP S j⟩ =
          (tC.chart.monomial (Finsupp.single j 1) : FC) := by
        dsimp only [g, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        rw [hw.clusterExpansion_coordinate_ofCoefficientSemifield hsP S hle j,
          algebraMap_monoidAlgebra_eq_lift hφ]
        exact htC.laurentChart_mapRingHom_normalizedLaurent hsC j
      rw [hcoord]
      exact Seed.mutable_coordinate_mem_clusterAlgebra htC.reachable S j
    · have hr : g (algebraMap (MonoidAlgebra ℤ P) (sP.clusterAlgebra S) r) =
          algebraMap C FC (algebraMap (MonoidAlgebra ℤ P) C r) := by
        simp only [g, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.commutes, ψ, mapRingHom_algebraMap]
      rw [hr]
      exact Subalgebra.algebraMap_mem _ _
  { g.codRestrict (sC.clusterAlgebra S) hg with
    commutes' := fun r ↦ by
      ext
      change ((g.codRestrict (sC.clusterAlgebra S) hg)
          (algebraMap (MonoidAlgebra ℤ P) (sP.clusterAlgebra S) r) : FC) =
        ((algebraMap (MonoidAlgebra ℤ P) (sC.clusterAlgebra S) r : sC.clusterAlgebra S) : FC)
      rw [RingHom.codRestrict_apply]
      dsimp only [g, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [AlgHom.commutes, mapRingHom_algebraMap, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) C FC r]
      rfl }

/-- Underlying value of `realizeNormalizedClusterAlgebra` in `FC`. -/
theorem Seed.val_realizeNormalizedClusterAlgebra {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    {sC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) (x : sP.clusterAlgebra S) :
    ((sP.realizeNormalizedClusterAlgebra hφ hsP hsC htotC S x : sC.clusterAlgebra S) : FC) =
      sC.laurentChart (AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (algebraMap (MonoidAlgebra ℤ P) C)
        (sP.clusterExpansion S
          (sP.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsP (.refl sP) S) x)) := by
  exact RingHom.codRestrict_apply _ _ _ x

/-- `realizeNormalizedClusterAlgebra` maps each mutated cluster variable of `sP` to the
corresponding mutated cluster variable of `sC`. -/
theorem Seed.realizeNormalizedClusterAlgebra_coordinate
    {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP tP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    {sC tC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    {w : List K} (htP : sP.IsMutationWord w tP) (htC : sC.IsMutationWord w tC) (j : K) :
    sP.realizeNormalizedClusterAlgebra hφ hsP hsC htotC S
        ⟨(tP.chart.monomial (Finsupp.single j 1) : F),
          Seed.mutable_coordinate_mem_clusterAlgebra htP.reachable S j⟩ =
      ⟨(tC.chart.monomial (Finsupp.single j 1) : FC),
        Seed.mutable_coordinate_mem_clusterAlgebra htC.reachable S j⟩ := by
  ext
  rw [val_realizeNormalizedClusterAlgebra,
    htP.clusterExpansion_coordinate_ofCoefficientSemifield hsP S _ j,
    algebraMap_monoidAlgebra_eq_lift hφ,
    htC.laurentChart_mapRingHom_normalizedLaurent hsC j]

/-- `realizeNormalizedClusterAlgebra` commutes with `clusterExpansion` in every pair of
reachable charts reached along the same mutation word. -/
theorem Seed.clusterExpansion_realizeNormalizedClusterAlgebra
    {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP tP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    {sC tC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    {w : List K} (htP : sP.IsMutationWord w tP) (htC : sC.IsMutationWord w tC)
    (x : sP.clusterAlgebra S) :
    sC.clusterExpansion S
        (sC.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsC htC.reachable S)
        (sP.realizeNormalizedClusterAlgebra hφ hsP hsC htotC S x) =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (algebraMap (MonoidAlgebra ℤ P) C)
        (sP.clusterExpansion S
          (sP.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsP htP.reachable S) x) := by
  let M : sP.clusterAlgebra S → Prop := fun z ↦
    sC.clusterExpansion S
        (sC.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsC htC.reachable S)
        (sP.realizeNormalizedClusterAlgebra hφ hsP hsC htotC S z) =
      AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (algebraMap (MonoidAlgebra ℤ P) C)
        (sP.clusterExpansion S
          (sP.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsP htP.reachable S) z)
  refine clusterAlgebra_refl_induction sP S (M := M) (fun uP huP j ↦ ?_) (fun r ↦ ?_)
    (fun _ _ ha hb ↦ by dsimp only [M] at ha hb ⊢; simp only [map_add, ha, hb])
    (fun _ _ ha hb ↦ by dsimp only [M] at ha hb ⊢; simp only [map_mul, ha, hb]) x
  · dsimp only [M]
    obtain ⟨v, hv⟩ := Seed.reachable_iff_exists_isMutationWord.mp (htP.reachable.symm.trans huP)
    obtain ⟨uC, huC⟩ := isMutationWord_of_append htotC htC v
    rw [sP.realizeNormalizedClusterAlgebra_coordinate hφ hsP hsC htotC S
        (htP.append hv) (htC.append huC) j,
      clusterExpansion_reroot_ofCoefficientSemifield hsP htP hv S j,
      clusterExpansion_reroot_ofNormalizedBinomials hsC htC huC S j,
      algebraMap_monoidAlgebra_eq_lift hφ]
  · simp only [M, AlgHom.commutes, mapRingHom_algebraMap]
    rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) C (sC.clusterAlgebra S) r,
      AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

/-- The canonical `C`-algebra map `C ⊗[MonoidAlgebra ℤ P] A_P →ₐ[C] A_C` onto the cluster
algebra of an admitted normalized binomial seed over `C`. -/
def Seed.baseChangeNormalizedClusterAlgebra {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    {sC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    (C ⊗[MonoidAlgebra ℤ P] sP.clusterAlgebra S) →ₐ[C] sC.clusterAlgebra S :=
  Algebra.TensorProduct.lift (Algebra.ofId C (sC.clusterAlgebra S))
    (sP.realizeNormalizedClusterAlgebra hφ hsP hsC htotC S) (fun _ _ ↦ Commute.all _ _)

/-- Action of `baseChangeNormalizedClusterAlgebra` on pure tensors. -/
@[simp]
theorem Seed.baseChangeNormalizedClusterAlgebra_tmul {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    {sC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    (r : C) (x : sP.clusterAlgebra S) :
    sP.baseChangeNormalizedClusterAlgebra hφ hsP hsC htotC S (r ⊗ₜ x) =
      r • sP.realizeNormalizedClusterAlgebra hφ hsP hsC htotC S x := by
  simp [baseChangeNormalizedClusterAlgebra, Algebra.smul_def]

/-- `baseChangeNormalizedClusterAlgebra` sends `1 ⊗ₜ x_{j;w}` to the realized coordinate. -/
theorem Seed.baseChangeNormalizedClusterAlgebra_one_tmul_coordinate
    {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP tP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    {sC tC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    {w : List K} (htP : sP.IsMutationWord w tP) (htC : sC.IsMutationWord w tC) (j : K) :
    sP.baseChangeNormalizedClusterAlgebra hφ hsP hsC htotC S
        (1 ⊗ₜ ⟨(tP.chart.monomial (Finsupp.single j 1) : F),
          Seed.mutable_coordinate_mem_clusterAlgebra htP.reachable S j⟩) =
      ⟨(tC.chart.monomial (Finsupp.single j 1) : FC),
        Seed.mutable_coordinate_mem_clusterAlgebra htC.reachable S j⟩ := by
  rw [show sP.baseChangeNormalizedClusterAlgebra hφ hsP hsC htotC S (1 ⊗ₜ _) =
      (1 : C) • sP.realizeNormalizedClusterAlgebra hφ hsP hsC htotC S _ from
        sP.baseChangeNormalizedClusterAlgebra_tmul hφ hsP hsC htotC S 1 _,
    one_smul]
  exact sP.realizeNormalizedClusterAlgebra_coordinate hφ hsP hsC htotC S htP htC j

/-- Expansion law for `baseChangeNormalizedClusterAlgebra` on pure tensors in every pair of
reachable charts reached along the same mutation word. -/
theorem Seed.clusterExpansion_baseChangeNormalizedClusterAlgebra_tmul
    {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP tP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    {sC tC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    {w : List K} (htP : sP.IsMutationWord w tP) (htC : sC.IsMutationWord w tC)
    (r : C) (x : sP.clusterAlgebra S) :
    sC.clusterExpansion S
        (sC.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsC htC.reachable S)
        (sP.baseChangeNormalizedClusterAlgebra hφ hsP hsC htotC S (r ⊗ₜ x)) =
      r • AddMonoidAlgebra.mapRingHom (K →₀ ℤ) (algebraMap (MonoidAlgebra ℤ P) C)
        (sP.clusterExpansion S
          (sP.clusterAlgebra_le_chartAlgebra_ofNormalizedBinomials hsP htP.reachable S) x) := by
  rw [baseChangeNormalizedClusterAlgebra_tmul, map_smul,
    sP.clusterExpansion_realizeNormalizedClusterAlgebra hφ hsP hsC htotC S htP htC x]

/-- When every finite mutation word is defined on the universal seed `sP`, the base-change
homomorphism `C ⊗[MonoidAlgebra ℤ P] A_P →ₐ[C] A_C` is surjective. -/
theorem Seed.baseChangeNormalizedClusterAlgebra_surjective
    {φ : P →* Cˣ} [Algebra (MonoidAlgebra ℤ P) C]
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    (htotP : ∀ w : List K, ∃ tP, sP.IsMutationWord w tP)
    {sC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)}) :
    Function.Surjective (sP.baseChangeNormalizedClusterAlgebra hφ hsP hsC htotC S) := by
  intro y
  have hy : y ∈ (⊤ : Subalgebra C (sC.clusterAlgebra S)) := trivial
  rw [← sC.adjoin_clusterGen_eq_top S] at hy
  refine Algebra.adjoin_induction ?_ (fun r ↦ ⟨r ⊗ₜ 1, by simp [Algebra.smul_def]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]⟩)
    (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by simp [ha, hb]⟩) hy
  rintro _ ⟨gen, rfl⟩
  cases gen with
  | mutable hwC k =>
    obtain ⟨tP, hwP⟩ := htotP _
    have hgen : sC.clusterGen S (.mutable hwC k) =
        ⟨_, Seed.mutable_coordinate_mem_clusterAlgebra hwC.reachable S k⟩ :=
      Subtype.ext (sC.coe_clusterGen_mutable S hwC k)
    rw [hgen]
    exact ⟨1 ⊗ₜ _, sP.baseChangeNormalizedClusterAlgebra_one_tmul_coordinate
      hφ hsP hsC htotC S hwP hwC k⟩
  | frozen j => exact (j.property (Set.mem_range_self _)).elim
  | frozenInv j => exact (j.val.property (Set.mem_range_self _)).elim

/-- Base change commutes with `MonoidAlgebra ℤ P`-algebra homomorphisms of the target
coefficient ring. -/
theorem Seed.baseChangeNormalizedClusterAlgebra_comp
    {C' FC' : Type*} [CommRing C'] [CommSemiring FC'] [Algebra C' FC']
    {φ : P →* Cˣ} {φ' : P →* C'ˣ} [Algebra (MonoidAlgebra ℤ P) C] [Algebra (MonoidAlgebra ℤ P) C']
    (hφ : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C (MonoidAlgebra.of ℤ P p) = (φ p : C))
    (hφ' : ∀ p : P, algebraMap (MonoidAlgebra ℤ P) C' (MonoidAlgebra.of ℤ P p) = (φ' p : C'))
    (g : C →ₐ[MonoidAlgebra ℤ P] C')
    [Algebra (MonoidAlgebra ℤ P) FC] [IsScalarTower (MonoidAlgebra ℤ P) C FC]
    [Algebra (MonoidAlgebra ℤ P) FC'] [IsScalarTower (MonoidAlgebra ℤ P) C' FC']
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {sP : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)
      (Function.Embedding.refl K) 1 F}
    (hsP : sP.state = ExchangeData.ofNormalizedBinomials B y)
    {sC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
      (Function.Embedding.refl K) 1 FC}
    (hsC : sC.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC : ∀ w : List K, ∃ tC, sC.IsMutationWord w tC)
    {sC' : Seed (CoefficientSystem.ofCoefficientSemifield φ')
      (Function.Embedding.refl K) 1 FC'}
    (hsC' : sC'.state = ExchangeData.ofNormalizedBinomials B y)
    (htotC' : ∀ w : List K, ∃ tC', sC'.IsMutationWord w tC')
    (S : Set {i : K // i ∉ Set.range (Function.Embedding.refl K)})
    (f : sC.clusterAlgebra S →+* sC'.clusterAlgebra S)
    (hf_alg : ∀ r : C, f (algebraMap C (sC.clusterAlgebra S) r) =
      algebraMap C' (sC'.clusterAlgebra S) (g r))
    (hf_coord : ∀ {w : List K} {tC : Seed (CoefficientSystem.ofCoefficientSemifield φ)
        (Function.Embedding.refl K) 1 FC}
        {tC' : Seed (CoefficientSystem.ofCoefficientSemifield φ')
        (Function.Embedding.refl K) 1 FC'}
        (htC : sC.IsMutationWord w tC) (htC' : sC'.IsMutationWord w tC') (j : K),
      f ⟨(tC.chart.monomial (Finsupp.single j 1) : FC),
          Seed.mutable_coordinate_mem_clusterAlgebra htC.reachable S j⟩ =
        ⟨(tC'.chart.monomial (Finsupp.single j 1) : FC'),
          Seed.mutable_coordinate_mem_clusterAlgebra htC'.reachable S j⟩)
    (z : C ⊗[MonoidAlgebra ℤ P] sP.clusterAlgebra S) :
    f (sP.baseChangeNormalizedClusterAlgebra hφ hsP hsC htotC S z) =
      sP.baseChangeNormalizedClusterAlgebra hφ' hsP hsC' htotC' S
        (Algebra.TensorProduct.map g (AlgHom.id (MonoidAlgebra ℤ P) (sP.clusterAlgebra S)) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      baseChangeNormalizedClusterAlgebra_tmul, Algebra.smul_def, map_mul, hf_alg]
    congr 1
    let M : sP.clusterAlgebra S → Prop := fun y ↦
      f (sP.realizeNormalizedClusterAlgebra hφ hsP hsC htotC S y) =
        sP.realizeNormalizedClusterAlgebra hφ' hsP hsC' htotC' S y
    refine clusterAlgebra_refl_induction sP S (M := M) (fun tP htP j ↦ ?_) (fun a ↦ ?_)
      (fun _ _ ha hb ↦ by dsimp only [M] at ha hb ⊢; simp only [map_add, ha, hb])
      (fun _ _ ha hb ↦ by dsimp only [M] at ha hb ⊢; simp only [map_mul, ha, hb]) x
    · dsimp only [M]
      obtain ⟨w, hwP⟩ := Seed.reachable_iff_exists_isMutationWord.mp htP
      obtain ⟨tC, hwC⟩ := htotC w
      obtain ⟨tC', hwC'⟩ := htotC' w
      rw [sP.realizeNormalizedClusterAlgebra_coordinate hφ hsP hsC htotC S hwP hwC j,
        sP.realizeNormalizedClusterAlgebra_coordinate hφ' hsP hsC' htotC' S hwP hwC' j]
      exact hf_coord hwC hwC' j
    · dsimp only [M]
      rw [AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) C (sC.clusterAlgebra S) a,
        hf_alg, g.commutes, ← IsScalarTower.algebraMap_apply]
  | add x y hx hy => simp [hx, hy]

end RingRealization

end TauCeti
