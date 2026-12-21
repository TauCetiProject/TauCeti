/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.RelationValue
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator.Basic

import TauCeti.Algebra.CharP.Quotient
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cohomology
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame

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

end TauCeti.GaloisRep
