/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Above
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.RelationValue
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator.Basic

import TauCeti.Algebra.CharP.Quotient
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Transport
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Cocycle
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Continuous `H¹` detection at tamely ramified places

Let `E` be a number field, `E^alg = AlgebraicClosure E`, `G_E = Field.absoluteGaloisGroup E`,
`O = integralClosure (𝓞 E) E^alg`, `P` a finite place of `E`, and `Q` a prime ideal of `O` lying
over `P` with associated valuation subring `A_Q = Q.valuationSubringAtPrime E^alg`.

This file establishes continuous first cohomology (`TauCeti.ContCohomology.H1`) detection criteria
on inertia and decomposition groups at tamely ramified places:

* `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt` and
  `TauCeti.GaloisRep.explicitRes1_inertiaGroup_eq_zero_iff_evalCoinvariants_eq_zero`: when `M` is
  discrete and `p`-torsion-free (`p = ringChar (𝓞 E ⧸ P)`) and the `I_Q`-action is killed on
  `m`-th powers (`m ∉ P`), a class `x ∈ H¹(G_E, M)` is unramified at `Q` if and only if
  `H1.evalCoinvariants γ x = 0` at a tame generator `γ` at `A_Q` above `P` (and
  `H1.valueAt γ _ x = 0` when `I_Q` acts trivially on `M`, by
  `TauCeti.GaloisRep.explicitRes1_inertiaGroup_eq_zero_iff_valueAt_eq_zero`).
* `TauCeti.GaloisRep.evalCoinvariants_eq_zero_iff_explicitRes1_eq_zero_at_place`: when `I_Q` acts
  trivially on a discrete `p`-torsion-free `G_E`-module `M`, `H1.evalCoinvariants γ x = 0` detects
  unramifiedness at every prime above `P`, and for classes unramified above `P`,
  `H1.evalCoinvariants φ x = 0` at an arithmetic Frobenius `φ` at `Q` detects vanishing on `D_Q`.
* `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt`: for `G_E` acting on
  `V` through a homomorphism `ρ`, with the inertia above `P` acting trivially and `V` killed by an
  integer prime to `P`, a locally constant cocycle vanishing at one tame generator above `P`
  vanishes on the inertia above `P` (`TauCeti.GaloisRep.inertiaAbove`).
* `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_equivOfRingEquiv_of_isTameGeneratorAt`: let
  `c` be a ring automorphism of `E^alg` restricting to an automorphism `τ` of `E`. The same holds
  on the inertia above `τ(P)` for a cocycle vanishing at `(c γ c⁻¹)⁻¹`, where `γ` is a tame
  generator above `P`.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2 (tame inertia).
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5 and
  Chapter VII, §5.

## Provenance

Adapted from [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean`
(`New.Selmer.cocycle_eq_zero_on_inertia_of_tameGenerator`,
`New.Selmer.eq_zero_on_inertiaGroup_of_tameGenerator`,
`New.Selmer.eq_zero_on_inertiaAbove`, `New.Selmer.eq_zero_on_decompGroup`). The statements are
adapted to `TauCeti.ContCohomology.H1` with new proofs.
`TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt` and
`TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_equivOfRingEquiv_of_isTameGeneratorAt` are the
steps at one place and at its conjugate of
`New.Selmer.IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero`, in the folder `grh` of
leanprover-community/riemann-hypothesis at bc0e48a9c6, file
`src/New/Congruences/FirstOrder/EvenClasses.lean` (Apache 2.0, descended from grh-lean), stated
here for cocycles with values in a module on which `G_E` acts through a homomorphism, and the
second for any automorphism of `E` in place of complex conjugation.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti TauCeti.ContCohomology
open groupCohomology ValuationSubring
open scoped Topology

namespace TauCeti.GaloisRep

section TameH1

variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver P.asIdeal]

/-- **Tame generator detection on inertia for locally constant cocycles.** Let `Q` lie over `P`,
`p = ringChar (𝓞 E ⧸ P)`, and `M` be a `p`-torsion-free `G_E`-module whose `I_Q`-action has open
point stabilizers and is killed on `m`-th powers (`m ∉ P`). Every locally constant `1`-cocycle
`c : G_E → M` vanishing at a tame generator `γ` at `A_Q` above `P` vanishes on `I_Q`. -/
theorem apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt {M : Type*} [AddCommGroup M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    (hM : ∀ x : M, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    {m : ℕ} (hm : (m : 𝓞 E) ∉ P.asIdeal)
    (hexp : ∀ i ∈ inertiaGroup E Q, ∀ x : M, i ^ m • x = x)
    (hopen : ∀ x : M, ∀ᶠ g : Field.absoluteGaloisGroup E in 𝓝 1, g ∈ inertiaGroup E Q → g • x = x)
    {c : Field.absoluteGaloisGroup E → M} (hc : IsCocycle₁ c) (hlc : IsLocallyConstant c)
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (hcγ : c γ = 0) {g : Field.absoluteGaloisGroup E} (hg : g ∈ inertiaGroup E Q) : c g = 0 := by
  have : Fact (ringChar (𝓞 E ⧸ P.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  obtain ⟨e, he, hve⟩ := ValuationSubring.exists_padicEmbedding_of_liesOver P Q
  set A := (PadicAlgCl.integerValuationSubring (ringChar (𝓞 E ⧸ P.asIdeal))).comap e
  let sub : A.decompositionSubgroup E →* Field.absoluteGaloisGroup E :=
    (A.decompositionSubgroup E).subtype
  let : DistribMulAction (A.decompositionSubgroup E) M := DistribMulAction.compHom M sub
  have hI_eq : ∀ u : A.decompositionSubgroup E,
      u ∈ A.inertiaSubgroup E ↔ u.val ∈ inertiaGroup E Q := by
    intro u
    rw [inertiaGroup_eq_map_inertiaSubgroup Q, ← he]
    exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨w, hw, hwu⟩ ↦ (Subtype.ext hwu : w = u) ▸ hw⟩
  have hcoc : IsCocycle₁ (c ∘ (A.decompositionSubgroup E).subtype) := fun u w ↦ hc (sub u) (sub w)
  have hlc' : IsLocallyConstant (c ∘ (A.decompositionSubgroup E).subtype) :=
    hlc.comp_continuous continuous_subtypeVal
  have hexp' : ∀ i ∈ A.inertiaSubgroup E, ∀ x : M, i ^ m • x = x := fun i hi x ↦ by
    rw [MulAction.compHom_smul_def, map_pow]
    exact hexp (sub i) ((hI_eq i).mp hi) x
  have hopen' : ∀ x : M, ∀ᶠ u : A.decompositionSubgroup E in 𝓝 1,
      u ∈ A.inertiaSubgroup E → u • x = x := fun x ↦ by
    have hpull := (continuous_subtypeVal.tendsto (1 : A.decompositionSubgroup E)).eventually
      (hopen x)
    filter_upwards [hpull] with u hu hi
    rw [MulAction.compHom_smul_def]
    exact hu ((hI_eq u).mp hi)
  obtain ⟨γd, -, hγeq⟩ : γ ∈ (A.inertiaSubgroup E).map (A.decompositionSubgroup E).subtype := by
    rw [he]; exact hgen.mem_inertia
  obtain ⟨gd, hgI, hgeq⟩ : g ∈ (A.inertiaSubgroup E).map (A.decompositionSubgroup E).subtype := by
    rwa [inertiaGroup_eq_map_inertiaSubgroup Q, ← he] at hg
  have hgen' : A.IsTameGeneratorAt
      ((e.comp (algebraMap E (AlgebraicClosure E))).padicPrime (ringChar (𝓞 E ⧸ P.asIdeal)))
      γd.val := by
    have hγd_eq : (γd : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) = γ := hγeq
    rw [hγd_eq, he, hve]
    exact hgen
  have hcγ' : (c ∘ (A.decompositionSubgroup E).subtype) γd = 0 := (congrArg c hγeq).trans hcγ
  have hres := TauCeti.PadicAlgCl.apply_eq_zero_of_mem_inertiaSubgroup_of_isTameGeneratorAt E e
    hM ((Ideal.ringChar_quotient_dvd_iff m).not.mpr hm) hexp' hopen' hcoc hlc' hgen' hcγ' hgI
  rw [← hgeq]
  exact hres

/-- **Tame unramifiedness criterion in `H¹(G_E, M)`.** Under the tame hypotheses at `Q` over `P`
with discrete `p`-torsion-free coefficients `M`, a class `x ∈ H¹(G_E, M)` is unramified at `Q`
(`explicitRes1 _ M (inertiaGroup E Q) x = 0`) if and only if its evaluation in coinvariants
`H1.evalCoinvariants γ x` vanishes at a tame generator `γ` at `A_Q` above `P`. -/
theorem explicitRes1_inertiaGroup_eq_zero_iff_evalCoinvariants_eq_zero {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    (hM : ∀ x : M, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    {m : ℕ} (hm : (m : 𝓞 E) ∉ P.asIdeal)
    (hexp : ∀ i ∈ inertiaGroup E Q, ∀ x : M, i ^ m • x = x)
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0 ↔
      H1.evalCoinvariants γ x = 0 := by
  have hγI : γ ∈ inertiaGroup E Q := by
    rw [inertiaGroup_eq_map_inertiaSubgroup Q]
    exact hgen.mem_inertia
  have hopen : ∀ y : M, ∀ᶠ g : Field.absoluteGaloisGroup E in 𝓝 1,
      g ∈ inertiaGroup E Q → g • y = y := fun y ↦
    Filter.Eventually.mono ((stabilizer_isOpen (Field.absoluteGaloisGroup E) y).mem_nhds
      (MulAction.stabilizer _ y).one_mem) fun _ hg _ ↦ hg
  refine (inertiaGroup E Q).explicitRes1_eq_zero_iff_evalCoinvariants_eq_zero hγI
    fun z _ hzγ g hg ↦ ?_
  have hzprop := mem_Z1_iff.mp z.property
  exact apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt hM hm hexp hopen hzprop.2
    (fun s ↦ hzprop.1.isOpen_preimage s (isOpen_discrete s)) hgen hzγ hg

/-- **Unramifiedness criterion in `H¹(G_E, M)` when inertia acts trivially.** When `I_Q` acts
trivially on a discrete `p`-torsion-free `G_E`-module `M`, a class `x ∈ H¹(G_E, M)` is unramified
at `Q` if and only if `H1.valueAt γ _ x = 0` at a tame generator `γ` at `A_Q` above `P`. -/
theorem explicitRes1_inertiaGroup_eq_zero_iff_valueAt_eq_zero {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DiscreteTopology M] [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    [SMulCommClass (Field.absoluteGaloisGroup E) R M] [ContinuousConstSMul R M]
    (hM : ∀ x : M, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    (htriv : ∀ i ∈ inertiaGroup E Q, ∀ x : M, i • x = x)
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0 ↔
      H1.valueAt (R := R) γ
        (htriv γ (by rw [inertiaGroup_eq_map_inertiaSubgroup Q]; exact hgen.mem_inertia))
        x = 0 := by
  have h1 : ((1 : ℕ) : 𝓞 E) ∉ P.asIdeal := Nat.cast_one (R := 𝓞 E) ▸ P.isPrime.one_notMem
  rw [explicitRes1_inertiaGroup_eq_zero_iff_evalCoinvariants_eq_zero hM h1
    (fun i hi y ↦ by simpa using htriv i hi y) hgen x,
    H1.evalCoinvariants_eq_zero_iff_valueAt_eq_zero (R := R)]

/-- **One-place tame unramifiedness and decomposition-group detection in `H¹(G_E, M)`.**
Let `Q` lie over a finite place `P` of `E`, let `γ` be a tame generator at `A_Q` above `P`, and let
`M` be a discrete `p`-torsion-free `G_E`-module (`p = ringChar (𝓞 E ⧸ P)`) on which `I_Q` acts
trivially. For every `x ∈ H¹(G_E, M)`:
1. `H1.evalCoinvariants γ x = 0` if and only if `x` is unramified at every prime `Q''` above `P`;
2. if `H1.evalCoinvariants γ x = 0`, then for every arithmetic Frobenius `φ` at `Q`,
   `explicitRes1 _ M (decompositionGroup E Q) x = 0` if and only if
   `H1.evalCoinvariants φ x = 0`. -/
theorem evalCoinvariants_eq_zero_iff_explicitRes1_eq_zero_at_place {M : Type*}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    (hM : ∀ x : M, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    (hI : ∀ g ∈ inertiaGroup E Q, ∀ x : M, g • x = x)
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (x : H1 (Field.absoluteGaloisGroup E) M) :
    (H1.evalCoinvariants γ x = 0 ↔
      ∀ (Q'' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
        [Q''.IsPrime] [Q''.LiesOver P.asIdeal],
        explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q'') x = 0) ∧
    (H1.evalCoinvariants γ x = 0 →
      ∀ φ : Field.absoluteGaloisGroup E, IsArithFrobAtIntegralPrime φ Q →
        (explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x = 0 ↔
          H1.evalCoinvariants φ x = 0)) := by
  have hiff : explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0 ↔
      H1.evalCoinvariants γ x = 0 :=
    (explicitRes1_inertiaGroup_eq_zero_iff_valueAt_eq_zero (R := ℤ) hM hI hgen x).trans
      (H1.evalCoinvariants_eq_zero_iff_valueAt_eq_zero (R := ℤ) _ x).symm
  refine ⟨⟨fun hγ0 Q'' _ _ ↦ ?_, fun hall ↦ hiff.mp (hall Q)⟩, fun hγ0 φ hφ ↦
    explicitRes1_decompositionGroup_eq_zero_iff_evalCoinvariants_eq_zero hI hφ (hiff.mpr hγ0)⟩
  have hQQ'' : Q.under (𝓞 E) = Q''.under (𝓞 E) := by
    rw [← Ideal.over_def Q P.asIdeal, ← Ideal.over_def Q'' P.asIdeal]
  exact (explicitRes1_inertiaGroup_eq_zero_iff_of_under_eq hQQ'' x).mp (hiff.mpr hγ0)

end TameH1

section TameAbove

variable {E : Type} [Field E] [NumberField E] {Λ V : Type*} [Monoid Λ] [AddCommGroup V]
  [DistribMulAction Λ V] {ρ : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →* Λ}
  {z : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) → V}

/-- **Killing a tame generator removes the ramification at a place.** Let `v` be a finite place of
the number field `E`, `A` a place of `E^alg` above `v` and `γ` a tame generator of inertia at `A`.
Let `G_E` act on `V` through `ρ`, with every element of the inertia above `v` acting trivially, and
let `V` be killed by an integer `N` prime to `v`. A locally constant cocycle `z` with `z γ = 0`
vanishes on the inertia groups of all places of `E^alg` above `v`. -/
theorem apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt {v : HeightOneSpectrum (𝓞 E)}
    {N : ℕ} (hN : (N : 𝓞 E) ∉ v.asIdeal) (hV : ∀ x : V, N • x = 0)
    (hρ : ∀ g ∈ inertiaAbove E (AlgebraicClosure E) {v}, ∀ x : V, ρ g • x = x)
    (hlc : IsLocallyConstant z) (hz : ∀ g h, z (g * h) = z g + ρ g • z h)
    {A : ValuationSubring (AlgebraicClosure E)} (hA : A.IsCenteredAt v.asIdeal)
    {γ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E} (hγ : A.IsTameGeneratorAt v γ)
    (hzγ : z γ = 0) {g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hg : g ∈ inertiaAbove E (AlgebraicClosure E) {v}) : z g = 0 := by
  -- the action through `ρ`, for which `z` is a cocycle
  let : DistribMulAction (Field.absoluteGaloisGroup E) V := DistribMulAction.compHom V ρ
  -- `DistribMulAction.compHom` lets `g` act as `ρ g`, by definition
  have hsmul (g : Field.absoluteGaloisGroup E) (x : V) : g • x = ρ g • x := (rfl)
  have hcoc : IsCocycle₁ (G := Field.absoluteGaloisGroup E) z := fun g h ↦ by
    rw [hsmul]
    exact (hz g h).trans (add_comm _ _)
  -- the inertia group of a prime of the integral closure centring a place above `v`
  have hinertia {B : ValuationSubring (AlgebraicClosure E)} (hB : B.IsCenteredAt v.asIdeal)
      {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] (hBQ : B.IsCenteredAt Q)
      {i : Field.absoluteGaloisGroup E} (hi : i ∈ inertiaGroup E Q) :
      i ∈ inertiaAbove E (AlgebraicClosure E) {v} := by
    rw [inertiaGroup_eq_map_inertiaSubgroup Q, ← hBQ.eq_valuationSubringAtPrime] at hi
    exact map_inertiaSubgroup_subset_inertiaAbove (Set.mem_singleton v) hB hi
  -- `A` is the localization of the integral closure at its centre `Q`, a prime over `v`
  set Q := A.valuation.centerIdeal (integralClosure (𝓞 E) (AlgebraicClosure E))
    A.valuation_algebraMap_integralClosure_le_one
  have hAQ : A.IsCenteredAt Q := A.isCenteredAt_centerIdeal _
  have : Q.IsPrime := hAQ.isPrime
  have : Q.LiesOver v.asIdeal := ⟨(hAQ.under.unique hA).symm⟩
  have hexp : ∀ i ∈ inertiaGroup E Q, ∀ x : V, i ^ 1 • x = x := fun i hi x ↦ by
    rw [pow_one, hsmul]
    exact hρ i (hinertia hA hAQ hi) x
  have hM : ∀ x : V, ringChar (𝓞 E ⧸ v.asIdeal) • x = 0 → x = 0 := fun x hx ↦
    Ideal.eq_zero_of_pow_smul_eq_zero_of_ringChar_smul_eq_zero (r := 1) hN
      (by rw [pow_one]; exact hV x) hx
  have h1 : ((1 : ℕ) : 𝓞 E) ∉ v.asIdeal := by
    rw [Nat.cast_one]
    exact v.isPrime.one_notMem
  -- `z` vanishes on the inertia group of `Q`
  have hzQ : ∀ i ∈ inertiaGroup E Q, z i = 0 := fun i hi ↦
    apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt hM h1 hexp
      (fun x ↦ Filter.Eventually.of_forall fun i hi ↦ by simpa using hexp i hi x)
      hcoc hlc (by rw [← hAQ.eq_valuationSubringAtPrime]; exact hγ) hzγ hi
  -- the place of `g` is centred at a prime `Q'` over `v`, to which the vanishing passes
  obtain ⟨w, hw, A', hA', hgA'⟩ := mem_inertiaAbove_iff.mp hg
  rw [Set.mem_singleton_iff] at hw
  subst hw
  set Q' := A'.valuation.centerIdeal (integralClosure (𝓞 E) (AlgebraicClosure E))
    A'.valuation_algebraMap_integralClosure_le_one
  have hA'Q' : A'.IsCenteredAt Q' := A'.isCenteredAt_centerIdeal _
  have : Q'.IsPrime := hA'Q'.isPrime
  have hg' : g ∈ inertiaGroup E Q' := by
    rw [inertiaGroup_eq_map_inertiaSubgroup Q', ← hA'Q'.eq_valuationSubringAtPrime]
    exact hgA'
  exact hcoc.apply_eq_zero_of_mem_inertiaGroup_of_under_eq
    ((hAQ.under.unique hA).trans (hA'Q'.under.unique hA').symm) hzQ
    (fun i hi x ↦ by rw [hsmul]; exact hρ i (hinertia hA' hA'Q' hi) x) hg'

/-- **Killing a transported tame generator removes the ramification at the transported place.** Let
`c` be a ring automorphism of `E^alg` restricting to an automorphism `τ` of the number field `E`,
`A` a place of `E^alg` above a finite place `v` and `γ` a tame generator of inertia at `A`. Then
`c γ c⁻¹` and its inverse are tame generators at the place `c • A` above `τ(v)`. So if `G_E` acts
on `V` through `ρ`, with every element of the inertia above `τ(v)` acting trivially, and `V` is
killed by an integer `N` prime to `v`, a locally constant cocycle `z` with `z ((c γ c⁻¹)⁻¹) = 0`
vanishes on the inertia groups of all places of `E^alg` above `τ(v)`. -/
theorem apply_eq_zero_of_mem_inertiaAbove_equivOfRingEquiv_of_isTameGeneratorAt {τ : E ≃+* E}
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) = algebraMap E (AlgebraicClosure E) (τ x))
    {v : HeightOneSpectrum (𝓞 E)} {N : ℕ} (hN : (N : 𝓞 E) ∉ v.asIdeal) (hV : ∀ x : V, N • x = 0)
    (hρ : ∀ g ∈ inertiaAbove E (AlgebraicClosure E)
      {HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) v},
      ∀ x : V, ρ g • x = x)
    (hlc : IsLocallyConstant z) (hz : ∀ g h, z (g * h) = z g + ρ g • z h)
    {A : ValuationSubring (AlgebraicClosure E)} (hA : A.IsCenteredAt v.asIdeal)
    {γ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E} (hγ : A.IsTameGeneratorAt v γ)
    (hzγ : z (τ.algAutCongr c hc γ)⁻¹ = 0) {g : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E}
    (hg : g ∈ inertiaAbove E (AlgebraicClosure E)
      {HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv τ) v}) : z g = 0 :=
  apply_eq_zero_of_mem_inertiaAbove_of_isTameGeneratorAt
    ((HeightOneSpectrum.natCast_mem_asIdeal_equivOfRingEquiv_iff _ v N).not.mpr hN) hV hρ hlc hz
    (hA.ringEquiv_smul_equivOfRingEquiv hc)
    (hγ.algAutCongr hc).inv hzγ hg

end TameAbove

end TauCeti.GaloisRep
