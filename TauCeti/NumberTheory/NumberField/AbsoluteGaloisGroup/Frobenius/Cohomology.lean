/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.IntegralClosure
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Evaluation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic

import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cocycle
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction
import TauCeti.RepresentationTheory.Homological.ContCohomology.Procyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified

/-!
# Continuous first cohomology on inertia and decomposition groups

Let `E` be a field, `G_E = Field.absoluteGaloisGroup E`, `O = integralClosure (𝓞 E) E^alg`, and
`Q` a prime ideal of `O` with decomposition group `D_Q = decompositionGroup E Q` and inertia group
`I_Q = inertiaGroup E Q`.

This file establishes the class-level continuous `H¹` criteria for `I_Q` and `D_Q`:

* `TauCeti.GaloisRep.explicitRes1_inertiaGroup_eq_zero_iff_of_under_eq` and
  `TauCeti.GaloisRep.explicitRes1_decompositionGroup_eq_zero_iff_of_under_eq`: for a perfect field
  `E`, vanishing of the restriction of `x ∈ H¹(G_E, M)` to `I_Q` or `D_Q` depends only on the
  underlying prime `Q.under (𝓞 E)`.
* `TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.algAutCongr`: an arithmetic Frobenius at `Q`
  transports along a ring automorphism `c` of `E^alg` restricting to `τ : E ≃+* E` to an arithmetic
  Frobenius at `Q.map c.integralClosureRingEquiv.toRingHom`.
* `TauCeti.GaloisRep.dense_zpowers_quotientMk_of_isArithFrobAtIntegralPrime`: the image of an
  arithmetic Frobenius `φ` at `Q` topologically generates the quotient `D_Q ⧸ I_Q`.
* `TauCeti.GaloisRep.existsUnique_explicitInfl1_eq_explicitRes1_decompositionGroup`: for any `T1`
  `G_E`-module `M` and any class `x ∈ H¹(G_E, M)` unramified at `Q`, the restriction of `x` to
  `D_Q` descends uniquely along inflation to a class `y ∈ H¹(D_Q ⧸ I_Q, M^{I_Q})`, and vanishes
  on `D_Q` if and only if `H1.evalCoinvariants [φ] y = 0` in `M^{I_Q} ⧸ ([φ] - 1)M^{I_Q}`.
* `TauCeti.GaloisRep.explicitRes1_decompositionGroup_eq_zero_iff_evalCoinvariants_eq_zero`: when
  `I_Q` acts trivially on a `T1` module `M` and `x` is unramified at `Q`, `x` restricts to `0` on
  `D_Q` if and only if `H1.evalCoinvariants φ x = 0` in `M ⧸ (φ - 1)M`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §§5–6.
-/

public section

noncomputable section

open NumberField TauCeti TauCeti.ContCohomology groupCohomology
open scoped Pointwise

namespace TauCeti.GaloisRep

section Independence

variable {E : Type*} [Field E] [PerfectField E] {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (Field.absoluteGaloisGroup E) M]
  [ContinuousSMul (Field.absoluteGaloisGroup E) M]

/-- **Independence of the prime above `v` for unramified classes.** For primes `Q₁` and `Q₂` of
`integralClosure (𝓞 E) E^alg` lying over the same prime of `𝓞 E`, a class `x ∈ H¹(G_E, M)` is
unramified at `Q₁` if and only if it is unramified at `Q₂`. -/
theorem explicitRes1_inertiaGroup_eq_zero_iff_of_under_eq
    {Q₁ Q₂ : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q₁.IsPrime] [Q₂.IsPrime]
    (hQ : Q₁.under (𝓞 E) = Q₂.under (𝓞 E)) (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q₁) x = 0 ↔
      explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q₂) x = 0 := by
  obtain ⟨σ, hσ⟩ := exists_inertiaGroup_eq_map_conj Q₁ Q₂ hQ
  exact explicitRes1_eq_zero_iff_of_eq_map_conj hσ x

/-- **Independence of the prime above `v` for vanishing on decomposition groups.** For primes `Q₁`
and `Q₂` of `integralClosure (𝓞 E) E^alg` lying over the same prime of `𝓞 E`, a class
`x ∈ H¹(G_E, M)` restricts to `0` on `D_{Q₁}` if and only if it restricts to `0` on `D_{Q₂}`. -/
theorem explicitRes1_decompositionGroup_eq_zero_iff_of_under_eq
    {Q₁ Q₂ : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q₁.IsPrime] [Q₂.IsPrime]
    (hQ : Q₁.under (𝓞 E) = Q₂.under (𝓞 E)) (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q₁) x = 0 ↔
      explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q₂) x = 0 := by
  obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq Q₁ Q₂ hQ
  exact explicitRes1_eq_zero_iff_of_eq_map_conj
    (MulAction.stabilizer_smul_eq_stabilizer_map_conj σ Q₁) x

end Independence

section FrobeniusCriteria

variable {E : Type*} [Field E]

/-- **Arithmetic Frobenius transports along a ring automorphism.** Let `c` be a ring automorphism of
`E^alg` restricting to `τ : E ≃+* E`, `Q` an ideal of `integralClosure (𝓞 E) E^alg`, and `Q'` the
image of `Q` under `c`. Then `τ.algAutCongr c hc φ` is an arithmetic Frobenius at `Q'` whenever
`φ` is an arithmetic Frobenius at `Q`. -/
theorem IsArithFrobAtIntegralPrime.algAutCongr
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E} {τ : E ≃+* E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))}
    {φ : Field.absoluteGaloisGroup E} (hφ : IsArithFrobAtIntegralPrime φ Q) :
    IsArithFrobAtIntegralPrime (τ.algAutCongr c hc φ)
      (Q.map c.integralClosureRingEquiv.toRingHom) := by
  set cO := c.integralClosureRingEquiv
  set Q' := Q.map cO.toRingHom
  have hcard : Nat.card (𝓞 E ⧸ Q'.under (𝓞 E)) = Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) := by
    rw [RingEquiv.under_map_integralClosureRingEquiv hc Q]
    exact Nat.card_congr
      (Ideal.quotientEquiv (Q.under (𝓞 E)) _ (RingOfIntegers.mapRingEquiv τ) rfl).symm.toEquiv
  let φe : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := φ
  intro y
  obtain ⟨x, rfl⟩ := cO.surjective y
  have hsmul : MulSemiringAction.toAlgHom (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
      (τ.algAutCongr c hc φe) (cO x) = cO (MulSemiringAction.toAlgHom (𝓞 E)
        (integralClosure (𝓞 E) (AlgebraicClosure E)) φe x) := by
    apply Subtype.ext
    simp only [cO, MulSemiringAction.toAlgHom_apply, integralClosure.coe_smul, AlgEquiv.smul_def,
      RingEquiv.coe_integralClosureRingEquiv]
    exact (τ.semiconj_algAutCongr c hc φe x.val).symm
  rw [hcard]
  have hmem : cO (MulSemiringAction.toAlgHom (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
      φe x - x ^ Nat.card (𝓞 E ⧸ Q.under (𝓞 E))) ∈ Q' :=
    Ideal.mem_map_of_mem cO.toRingHom (hφ x)
  rw [map_sub, map_pow, ← hsmul] at hmem
  exact hmem

/-- **The image of an arithmetic Frobenius topologically generates `D_Q ⧸ I_Q`.** -/
theorem dense_zpowers_quotientMk_of_isArithFrobAtIntegralPrime
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime]
    {φ : Field.absoluteGaloisGroup E} (hφ : IsArithFrobAtIntegralPrime φ Q) :
    Dense (Subgroup.zpowers
      (QuotientGroup.mk (s := (inertiaGroup E Q).subgroupOf (decompositionGroup E Q))
        ⟨φ, hφ.mem_stabilizer⟩) :
      Set (decompositionGroup E Q ⧸ (inertiaGroup E Q).subgroupOf (decompositionGroup E Q))) := by
  set D := decompositionGroup E Q
  set I := (inertiaGroup E Q).subgroupOf D
  set φD : D := ⟨φ, hφ.mem_stabilizer⟩
  intro q
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective q
  have hd : (d : Field.absoluteGaloisGroup E) ∈
      ((Subgroup.zpowers φ).topologicalClosure : Set (Field.absoluteGaloisGroup E)) *
        (inertiaGroup E Q : Set (Field.absoluteGaloisGroup E)) := by
    rw [topologicalClosure_zpowers_mul_inertiaGroup_eq_decompositionGroup hφ]
    exact d.property
  obtain ⟨s, hs, i, hi, hsi⟩ := hd
  have hiD : i ∈ D := Ideal.inertia_le_stabilizer Q hi
  have hsD : s ∈ D := by
    have : s = (d : Field.absoluteGaloisGroup E) * i⁻¹ := by rw [← hsi, mul_inv_cancel_right]
    rw [this]
    exact mul_mem d.property (inv_mem hiD)
  have hs_cl : (⟨s, hsD⟩ : D) ∈ closure (Subgroup.zpowers φD : Set D) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    refine closure_mono ?_ (Subgroup.topologicalClosure_coe (s := Subgroup.zpowers φ) ▸ hs)
    rintro _ ⟨n, rfl⟩
    exact ⟨φD ^ n, ⟨n, rfl⟩, rfl⟩
  have hmk : QuotientGroup.mk (s := I) ⟨s, hsD⟩ = QuotientGroup.mk (s := I) d := by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← hsi,
      inv_mul_cancel_left]
    exact hi
  have himg_mk : QuotientGroup.mk (s := I) '' (Subgroup.zpowers φD : Set D) ⊆
      (Subgroup.zpowers (QuotientGroup.mk (s := I) φD) : Set (D ⧸ I)) := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by rw [QuotientGroup.mk_zpow]⟩
  rw [← hmk]
  exact closure_mono himg_mk
    (image_closure_subset_closure_image QuotientGroup.continuous_mk ⟨⟨s, hsD⟩, hs_cl, rfl⟩)

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
  [DistribMulAction (Field.absoluteGaloisGroup E) M]
  [ContinuousSMul (Field.absoluteGaloisGroup E) M]

/-- **Inflation-restriction Frobenius criterion for vanishing on `D_Q`.** Let `M` be a `T1`
`G_E`-module, `φ` an arithmetic Frobenius at a prime `Q`, and `x ∈ H¹(G_E, M)` unramified at `Q`.
Then `explicitRes1 _ M (decompositionGroup E Q) x` is inflated from a unique class
`y ∈ H¹(D_Q ⧸ I_Q, M^{I_Q})`, and vanishes if and only if `H1.evalCoinvariants [φ] y = 0` in
`M^{I_Q} ⧸ ([φ] - 1)M^{I_Q}`. -/
theorem existsUnique_explicitInfl1_eq_explicitRes1_decompositionGroup
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime]
    [ContinuousSMul
      (decompositionGroup E Q ⧸ (inertiaGroup E Q).subgroupOf (decompositionGroup E Q))
      (FixedPoints.addSubgroup ((inertiaGroup E Q).subgroupOf (decompositionGroup E Q)) M)]
    {φ : Field.absoluteGaloisGroup E} (hφ : IsArithFrobAtIntegralPrime φ Q)
    {x : H1 (Field.absoluteGaloisGroup E) M}
    (hunram : explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0) :
    ∃! y : H1 (decompositionGroup E Q ⧸ (inertiaGroup E Q).subgroupOf (decompositionGroup E Q))
        (FixedPoints.addSubgroup ((inertiaGroup E Q).subgroupOf (decompositionGroup E Q)) M),
      explicitInfl1 (decompositionGroup E Q) M
          ((inertiaGroup E Q).subgroupOf (decompositionGroup E Q)) y =
        explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x ∧
      (explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x = 0 ↔
        H1.evalCoinvariants
          (QuotientGroup.mk (s := (inertiaGroup E Q).subgroupOf (decompositionGroup E Q))
            ⟨φ, hφ.mem_stabilizer⟩) y = 0) := by
  set D := decompositionGroup E Q
  set I := (inertiaGroup E Q).subgroupOf D
  have hresI : explicitRes1 D M I (explicitRes1 (Field.absoluteGaloisGroup E) M D x) = 0 := by
    rw [Subgroup.explicitRes1_explicitRes1_eq_zero_iff D I x,
      Subgroup.map_subgroupOf_eq_of_le (Ideal.inertia_le_stabilizer Q)]
    exact hunram
  obtain ⟨y, hy⟩ := (explicitInfRes_exact D M I).ge (AddMonoidHom.mem_ker.mpr hresI)
  have hdense := dense_zpowers_quotientMk_of_isArithFrobAtIntegralPrime hφ
  have hy_iff : y = 0 ↔ H1.evalCoinvariants (QuotientGroup.mk (s := I) ⟨φ, hφ.mem_stabilizer⟩) y =
      0 := by
    refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
    induction y using QuotientAddGroup.induction_on with
    | H c =>
      obtain ⟨m, hm⟩ := (H1.evalCoinvariants_mk_eq_zero_iff _ c).mp h
      exact H1_mk_eq_zero_of_dense_zpowers hdense c m hm
  have hiff : explicitRes1 (Field.absoluteGaloisGroup E) M D x = 0 ↔
      H1.evalCoinvariants (QuotientGroup.mk (s := I) ⟨φ, hφ.mem_stabilizer⟩) y = 0 := by
    rw [← hy, ← hy_iff]
    exact ⟨fun h ↦ explicitInfl1_injective D M I (h.trans (map_zero _).symm),
      fun h ↦ by rw [h, map_zero]⟩
  exact ⟨y, ⟨hy, hiff⟩, fun y' hy' ↦ explicitInfl1_injective D M I (hy'.1.trans hy.symm)⟩

/-- **Frobenius coinvariant criterion for vanishing on `D_Q` under trivial inertia.** Let `M` be a
`T1` `G_E`-module on which `I_Q` acts trivially, `φ` an arithmetic Frobenius at `Q`, and
`x ∈ H¹(G_E, M)` an unramified class at `Q`. Then `x` restricts to `0` on `D_Q` if and only if
`H1.evalCoinvariants φ x = 0`. -/
theorem explicitRes1_decompositionGroup_eq_zero_iff_evalCoinvariants_eq_zero
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime]
    (htriv : ∀ i ∈ inertiaGroup E Q, ∀ x : M, i • x = x)
    {φ : Field.absoluteGaloisGroup E} (hφ : IsArithFrobAtIntegralPrime φ Q)
    {x : H1 (Field.absoluteGaloisGroup E) M}
    (hunram : explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x = 0 ↔
      H1.evalCoinvariants φ x = 0 := by
  refine (decompositionGroup E Q).explicitRes1_eq_zero_iff_evalCoinvariants_eq_zero
    hφ.mem_stabilizer fun z hz hzφ g hg ↦ ?_
  have hzI : ∀ i ∈ inertiaGroup E Q, (z : Field.absoluteGaloisGroup E → M) i = 0 := fun i hi ↦
    ((inertiaGroup E Q).explicitRes1_mk_eq_zero_iff_of_smul_eq_self
      (fun u m ↦ htriv u u.property m) z).mp (hz.symm ▸ hunram) ⟨i, hi⟩
  have hzprop := mem_Z1_iff.mp z.property
  exact hzprop.2.apply_eq_zero_of_mem_decompositionGroup hzprop.1 hφ hzI hzφ hg

end FrobeniusCriteria

end TauCeti.GaloisRep
