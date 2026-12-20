/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.RelationValue
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator

import TauCeti.Algebra.CharP.Quotient
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cocycle
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity
import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction
import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Continuous `H¹` at tamely ramified places and CM one-sided detection

Let `E` be a number field, `E^alg = AlgebraicClosure E`, `G_E = Field.absoluteGaloisGroup E`,
`O = integralClosure (𝓞 E) E^alg`, `P` a finite place of `E`, and `Q` a prime ideal of `O` lying
over `P` with associated valuation subring `A_Q = Q.valuationSubringAtPrime E^alg`.

This file establishes the continuous first cohomology (`TauCeti.ContCohomology.H1`) criteria at
tamely ramified places:

* `TauCeti.ContCohomology.H1.evalCoinvariants`: evaluates a class `x ∈ H¹(G, M)` at `g : G` in the
  coinvariants `M ⧸ (g - 1)M`, with `H1.evalCoinvariants_inv_eq_zero_iff` showing vanishing at `g⁻¹`
  equals vanishing at `g`.
* `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt` and
  `TauCeti.GaloisRep.explicitRes1_inertiaGroup_eq_zero_iff_evalCoinvariants_eq_zero`: when `M` is
  discrete and `p`-torsion-free (`p = ringChar (𝓞 E ⧸ P)`) and the inertia action is locally
  trivial near `1` and killed on `m`-th powers (`m ∉ P`), a class `x ∈ H¹(G_E, M)` is unramified at
  `Q` if and only if `H1.evalCoinvariants γ x = 0` at a tame generator `γ` at `A_Q` above `P`
  (and `H1.valueAt γ _ x = 0` when `I_Q` acts trivially on `M`).
* `TauCeti.GaloisRep.explicitRes1_inertiaGroup_eq_zero_iff_of_under_eq` and
  `TauCeti.GaloisRep.explicitRes1_decompositionGroup_eq_zero_iff_of_under_eq`: vanishing of the
  restriction of `x ∈ H¹(G_E, M)` to `I_Q` or `D_Q` depends only on the prime `Q.under (𝓞 E)`.
* `TauCeti.GaloisRep.explicitRes1_decompositionGroup_eq_zero_iff_evalCoinvariants_eq_zero`: when
  `I_Q` acts trivially on a `T1` module `M` and `x ∈ H¹(G_E, M)` is unramified at `Q`, `x` restricts
  to `0` on `D_Q` if and only if `H1.evalCoinvariants φ x = 0` at an arithmetic Frobenius `φ` at
  `Q`.
* `TauCeti.GaloisRep.exists_conj_side_detects_H1`: for a CM field `E`, a ring automorphism `c` of
  `E^alg` restricting to `complexConj E`, a place `v ∈ {P, P.conjPlace}` above which inertia acts
  trivially on a discrete `p`-torsion-free module `M`, and a prime `Q` over `P` with tame generator
  `γ`, there exist `b : Bool` and a prime `Q'` over `v` such that vanishing at `idOrConjInv b γ`
  detects unramifiedness at every prime above `v`, and vanishing of `H1.evalCoinvariants` at
  `idOrConjInv b φ` for an arithmetic Frobenius `φ` at `Q` detects vanishing on `D_{Q'}`.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2 (tame inertia).
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5 and
  Chapter VII, §5.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField TauCeti TauCeti.ContCohomology
open groupCohomology ValuationSubring
open scoped Pointwise Topology

namespace TauCeti.ContCohomology

section EvalCoinvariants

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Evaluation of a cohomology class in coinvariants.** Sends the class of a continuous
`1`-cocycle `z : Z1 G M` to the image of `z g` in `M ⧸ (g - 1)M`. -/
def H1.evalCoinvariants (g : G) :
    H1 G M →+ M ⧸ (DistribSMul.toAddMonoidHom M g - AddMonoidHom.id M).range :=
  QuotientAddGroup.lift ((B1 G M).addSubgroupOf (Z1 G M))
    ((QuotientAddGroup.mk' _).comp ((Pi.evalAddMonoidHom (fun _ : G ↦ M) g).comp
      (Z1 G M).subtype)) <| by
    rintro ⟨c, hc⟩ hb
    obtain ⟨m, hm⟩ := mem_B1_iff.mp hb
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      AddSubgroup.coe_subtype, Pi.evalAddMonoidHom_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    exact ⟨m, hm g⟩

/-- Evaluating the class of a continuous cocycle `z` in coinvariants at `g` gives `[z g]`. -/
@[simp]
theorem H1.evalCoinvariants_mk (g : G) (z : Z1 G M) :
    H1.evalCoinvariants g (z : H1 G M) = QuotientAddGroup.mk ((z : G → M) g) := by
  simp [H1.evalCoinvariants]

/-- `H1.evalCoinvariants g x = 0` for the class of `z` iff `z g = g • m - m` for some `m`. -/
theorem H1.evalCoinvariants_mk_eq_zero_iff (g : G) (z : Z1 G M) :
    H1.evalCoinvariants g (z : H1 G M) = 0 ↔ ∃ m : M, g • m - m = (z : G → M) g := by
  rw [H1.evalCoinvariants_mk, QuotientAddGroup.eq_zero_iff]
  rfl

/-- When `g` acts trivially on `M`, `H1.evalCoinvariants g x = 0` iff `H1.valueAt g hg x = 0`. -/
theorem H1.evalCoinvariants_eq_zero_iff_valueAt_eq_zero {g : G} (hg : ∀ m : M, g • m = m)
    (x : H1 G M) :
    H1.evalCoinvariants g x = 0 ↔ H1.valueAt (R := ℤ) g hg x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [H1.evalCoinvariants_mk_eq_zero_iff, H1.valueAt_mk]
    simp [hg, eq_comm]

/-- Evaluating a class in coinvariants vanishes at `g⁻¹` if and only if it vanishes at `g`. -/
theorem H1.evalCoinvariants_inv_eq_zero_iff (g : G) (x : H1 G M) :
    H1.evalCoinvariants g⁻¹ x = 0 ↔ H1.evalCoinvariants g x = 0 := by
  have hdir (a : G) (z : Z1 G M) (h : ∃ m : M, a • m - m = (z : G → M) a) :
      ∃ m : M, a⁻¹ • m - m = (z : G → M) a⁻¹ := by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    have hcoc := (mem_Z1_iff.mp z.property).2
    have h1 : (z : G → M) 1 = 0 := by simpa using hcoc 1 1
    have hinv : (z : G → M) a⁻¹ = -(a⁻¹ • (z : G → M) a) := by
      have hmul := hcoc a⁻¹ a
      rw [inv_mul_cancel, h1] at hmul
      exact eq_neg_of_add_eq_zero_right hmul.symm
    rw [hinv, ← hm, smul_sub, inv_smul_smul, neg_sub]
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [H1.evalCoinvariants_mk_eq_zero_iff, H1.evalCoinvariants_mk_eq_zero_iff]
    exact ⟨fun h ↦ by simpa using hdir g⁻¹ z h, hdir g z⟩

end EvalCoinvariants

end TauCeti.ContCohomology

namespace TauCeti.GaloisRep

section TameH1

variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver P.asIdeal]

omit [NumberField E] in
private theorem not_ringChar_dvd_of_notMem {m : ℕ} (hm : (m : 𝓞 E) ∉ P.asIdeal) :
    ¬ ringChar (𝓞 E ⧸ P.asIdeal) ∣ m := fun hdvd ↦
  hm (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact (ringChar.spec _ _).mpr hdvd))

/-- If `k : ℕ` is not in `P` and `k ^ r • x = 0` in `M`, then `ringChar (𝓞 E ⧸ P) • x = 0` implies
`x = 0`. -/
theorem eq_zero_of_ringChar_smul_eq_zero_of_pow_smul_eq_zero {M : Type*} [AddCommGroup M]
    {k r : ℕ} (hk : (k : 𝓞 E) ∉ P.asIdeal) {x : M} (hx : k ^ r • x = 0)
    (hpx : ringChar (𝓞 E ⧸ P.asIdeal) • x = 0) : x = 0 := by
  have hcop : Nat.Coprime (k ^ r) (ringChar (𝓞 E ⧸ P.asIdeal)) :=
    ((CharP.prime_ringChar (𝓞 E ⧸ P.asIdeal)).coprime_iff_not_dvd.mpr
      (not_ringChar_dvd_of_notMem hk)).symm.pow_left r
  simpa [hcop.gcd_eq_one] using gcd_nsmul_eq_zero.mpr ⟨hx, hpx⟩

/-- Construct a `p`-adic embedding `e : AlgebraicClosure E →+* PadicAlgCl p` inducing `A_Q` and
`P`, where `p = ringChar (𝓞 E ⧸ P)`. -/
private theorem exists_padicEmbedding_of_liesOver (P : HeightOneSpectrum (𝓞 E))
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver P.asIdeal] :
    letI : Fact (ringChar (𝓞 E ⧸ P.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
    ∃ e : AlgebraicClosure E →+* PadicAlgCl (ringChar (𝓞 E ⧸ P.asIdeal)),
      (PadicAlgCl.integerValuationSubring (ringChar (𝓞 E ⧸ P.asIdeal))).comap e =
        Q.valuationSubringAtPrime (AlgebraicClosure E) ∧
      (e.comp (algebraMap E (AlgebraicClosure E))).padicPrime (ringChar (𝓞 E ⧸ P.asIdeal)) = P := by
  have : Fact (ringChar (𝓞 E ⧸ P.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  have hL : (Q.valuationSubringAtPrime (AlgebraicClosure E)).LiesOver P := by
    rw [ValuationSubring.LiesOver, Ideal.over_def Q P.asIdeal]
    exact Ideal.isCenteredAt_valuationSubringAtPrime.under
  have hpP : ((ringChar (𝓞 E ⧸ P.asIdeal) : ℕ) : 𝓞 E) ∈ P.asIdeal :=
    Ideal.natCast_mem_of_charP_quotient (ringChar (𝓞 E ⧸ P.asIdeal)) P.asIdeal
  obtain ⟨e, he⟩ := hL.exists_comap_integerValuationSubring_eq (ringChar (𝓞 E ⧸ P.asIdeal)) hpP
  have hL' : ((PadicAlgCl.integerValuationSubring (ringChar (𝓞 E ⧸ P.asIdeal))).comap e).LiesOver
      ((e.comp (algebraMap E (AlgebraicClosure E))).padicPrime (ringChar (𝓞 E ⧸ P.asIdeal))) :=
    ValuationSubring.liesOver_comap_integerValuationSubring _ e rfl
  exact ⟨e, he, ValuationSubring.LiesOver.unique _ (he ▸ hL') hL⟩

/-- **Tame generator detection on inertia for locally constant cocycles.** Let `Q` lie over `P`,
`p = ringChar (𝓞 E ⧸ P)`, and `M` be a `p`-torsion-free `G_E`-module whose action on `I_Q` is
locally trivial near `1` and killed on `m`-th powers (`m ∉ P`). Every locally constant `1`-cocycle
`c : G_E → M` vanishing at a tame generator `γ` at `A_Q` above `P` vanishes on `I_Q`. -/
theorem apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt {M : Type*} [AddCommGroup M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    (hM : ∀ x : M, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    {m : ℕ} (hm : (m : 𝓞 E) ∉ P.asIdeal)
    (hexp : ∀ i ∈ inertiaGroup E Q, ∀ x : M, i ^ m • x = x)
    (hopen : ∀ᶠ g : Field.absoluteGaloisGroup E in 𝓝 1,
      g ∈ inertiaGroup E Q → ∀ x : M, g • x = x)
    {c : Field.absoluteGaloisGroup E → M} (hc : IsCocycle₁ c) (hlc : IsLocallyConstant c)
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (hcγ : c γ = 0) {g : Field.absoluteGaloisGroup E} (hg : g ∈ inertiaGroup E Q) : c g = 0 := by
  have : Fact (ringChar (𝓞 E ⧸ P.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  obtain ⟨e, he, hve⟩ := exists_padicEmbedding_of_liesOver P Q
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
    have hact : i ^ m • x = (sub i) ^ m • x := by rw [← map_pow]; rfl
    rw [hact]
    exact hexp (sub i) ((hI_eq i).mp hi) x
  have hopen' : ∀ᶠ u : A.decompositionSubgroup E in 𝓝 1,
      u ∈ A.inertiaSubgroup E → ∀ x : M, u • x = x := by
    have hpull := (continuous_subtypeVal.tendsto (1 : A.decompositionSubgroup E)).eventually hopen
    filter_upwards [hpull] with u hu hi x
    exact hu ((hI_eq u).mp hi) x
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
    hM (not_ringChar_dvd_of_notMem hm) hexp' hopen' hcoc hlc' hgen' hcγ' hgI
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
    (hopen : ∀ᶠ g : Field.absoluteGaloisGroup E in 𝓝 1,
      g ∈ inertiaGroup E Q → ∀ x : M, g • x = x)
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0 ↔
      H1.evalCoinvariants γ x = 0 := by
  have hγI : γ ∈ inertiaGroup E Q := by
    rw [inertiaGroup_eq_map_inertiaSubgroup Q]
    exact hgen.mem_inertia
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff, H1.evalCoinvariants_mk_eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa [cocyclesMap1_apply] using ha ⟨γ, hγI⟩⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, fun g ↦ ?_⟩
      let z' : Z1 (Field.absoluteGaloisGroup E) M :=
        z - ⟨d0 (Field.absoluteGaloisGroup E) M a, B1_le_Z1 _ _ (d0_mem_B1 a)⟩
      have hz'prop := mem_Z1_iff.mp z'.property
      have hz'apply (u : Field.absoluteGaloisGroup E) :
          (z' : Field.absoluteGaloisGroup E → M) u =
            (z : Field.absoluteGaloisGroup E → M) u - (u • a - a) := by
        simp [z', d0_apply]
      have hz'γ : (z' : Field.absoluteGaloisGroup E → M) γ = 0 := by
        rw [hz'apply, ha, sub_self]
      have hz'g := apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt hM hm hexp hopen
        hz'prop.2 (fun s ↦ hz'prop.1.isOpen_preimage s (isOpen_discrete s)) hgen hz'γ g.property
      rw [hz'apply, sub_eq_zero] at hz'g
      simpa [cocyclesMap1_apply, Subgroup.smul_def] using hz'g.symm

/-- **Unramifiedness criterion in `H¹(G_E, M)` when inertia acts trivially.** When `I_Q` acts
trivially on a discrete `p`-torsion-free `G_E`-module `M`, a class `x ∈ H¹(G_E, M)` is unramified
at `Q` if and only if `H1.valueAt γ _ x = 0` at a tame generator `γ` at `A_Q` above `P`. -/
theorem explicitRes1_inertiaGroup_eq_zero_iff_valueAt_eq_zero {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    (hM : ∀ x : M, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    (htriv : ∀ i ∈ inertiaGroup E Q, ∀ x : M, i • x = x)
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0 ↔
      H1.valueAt (R := ℤ) γ
        (htriv γ (by rw [inertiaGroup_eq_map_inertiaSubgroup Q]; exact hgen.mem_inertia))
        x = 0 := by
  have h1 : ((1 : ℕ) : 𝓞 E) ∉ P.asIdeal := fun h ↦
    P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal (Nat.cast_one (R := 𝓞 E) ▸ h) isUnit_one)
  rw [explicitRes1_inertiaGroup_eq_zero_iff_evalCoinvariants_eq_zero hM h1
    (fun i hi y ↦ by simpa using htriv i hi y) (.of_forall htriv) hgen x,
    H1.evalCoinvariants_eq_zero_iff_valueAt_eq_zero]

/-- Conjugate subgroups have the same kernel under `explicitRes1`. -/
private theorem explicitRes1_eq_zero_of_eq_map_conj {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {U V : Subgroup G} {σ : G}
    (hUV : V = U.map (MulAut.conj σ)) {x : H1 G M} (hx : explicitRes1 G M U x = 0) :
    explicitRes1 G M V x = 0 := by
  have hmem (v : V) : σ⁻¹ * (v : G) * σ ∈ U := by
    have hv : (v : G) ∈ U.map (MulAut.conj σ) := hUV ▸ v.property
    obtain ⟨u, hu, huv⟩ := hv
    have hu' : σ⁻¹ * (v : G) * σ = u := by
      rw [← huv]
      change σ⁻¹ * (σ * u * σ⁻¹) * σ = u
      group
    rwa [hu']
  let κ : V →ₜ* U :=
    { toFun v := ⟨σ⁻¹ * (v : G) * σ, hmem v⟩
      map_one' := Subtype.ext (by simp)
      map_mul' a b := Subtype.ext (by simp [mul_assoc])
      continuous_toFun :=
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _ }
  have hconj := explicitMap1_explicitRes1_of_conj G M U V σ κ (fun _ ↦ rfl)
    (DistribSMul.toAddMonoidHom M σ) (fun _ ↦ rfl) x
  rw [← hconj, hx, map_zero]

/-- **Independence of the prime above `v` for unramified classes.** For primes `Q` and `Q'` of
`integralClosure (𝓞 E) E^alg` lying over the same prime of `𝓞 E`, a class `x ∈ H¹(G_E, M)` is
unramified at `Q` if and only if it is unramified at `Q'`. -/
theorem explicitRes1_inertiaGroup_eq_zero_iff_of_under_eq {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    {Q₁ Q₂ : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q₁.IsPrime] [Q₂.IsPrime]
    (hQ : Q₁.under (𝓞 E) = Q₂.under (𝓞 E)) (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q₁) x = 0 ↔
      explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q₂) x = 0 := by
  constructor
  · obtain ⟨σ, hσ⟩ := exists_inertiaGroup_eq_map_conj Q₁ Q₂ hQ
    exact explicitRes1_eq_zero_of_eq_map_conj hσ
  · obtain ⟨σ, hσ⟩ := exists_inertiaGroup_eq_map_conj Q₂ Q₁ hQ.symm
    exact explicitRes1_eq_zero_of_eq_map_conj hσ

/-- **Independence of the prime above `v` for vanishing on decomposition groups.** For primes `Q₁`
and `Q₂` of `integralClosure (𝓞 E) E^alg` lying over the same prime of `𝓞 E`, a class
`x ∈ H¹(G_E, M)` restricts to `0` on `D_{Q₁}` if and only if it restricts to `0` on `D_{Q₂}`. -/
theorem explicitRes1_decompositionGroup_eq_zero_iff_of_under_eq {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    {Q₁ Q₂ : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q₁.IsPrime] [Q₂.IsPrime]
    (hQ : Q₁.under (𝓞 E) = Q₂.under (𝓞 E)) (x : H1 (Field.absoluteGaloisGroup E) M) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q₁) x = 0 ↔
      explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q₂) x = 0 := by
  constructor
  · obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq Q₁ Q₂ hQ
    exact explicitRes1_eq_zero_of_eq_map_conj
      (MulAction.stabilizer_smul_eq_stabilizer_map_conj σ Q₁)
  · obtain ⟨σ, rfl⟩ := exists_smul_eq_of_under_eq Q₂ Q₁ hQ.symm
    exact explicitRes1_eq_zero_of_eq_map_conj
      (MulAction.stabilizer_smul_eq_stabilizer_map_conj σ Q₂)

omit [NumberField E] in
/-- **Frobenius coinvariant criterion for vanishing on `D_Q`.** Let `M` be a `T1` `G_E`-module on
which `I_Q` acts trivially, `φ` an arithmetic Frobenius at `Q`, and `x ∈ H¹(G_E, M)` an unramified
class at `Q`. Then `x` restricts to `0` on `D_Q` if and only if `H1.evalCoinvariants φ x = 0`. -/
theorem explicitRes1_decompositionGroup_eq_zero_iff_evalCoinvariants_eq_zero {M : Type*}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T1Space M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    (htriv : ∀ i ∈ inertiaGroup E Q, ∀ x : M, i • x = x)
    {φ : Field.absoluteGaloisGroup E} (hφ : IsArithFrobAtIntegralPrime φ Q)
    {x : H1 (Field.absoluteGaloisGroup E) M}
    (hunram : explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q) x = 0) :
    explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q) x = 0 ↔
      H1.evalCoinvariants φ x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    have hzI : ∀ g ∈ inertiaGroup E Q, (z : Field.absoluteGaloisGroup E → M) g = 0 := fun g hg ↦
      ((inertiaGroup E Q).explicitRes1_mk_eq_zero_iff_of_smul_eq_self
        (fun i m ↦ htriv i i.property m) z).mp hunram ⟨g, hg⟩
    rw [explicitRes1_mk, H1pi_eq_zero_iff, mem_B1_iff, H1.evalCoinvariants_mk_eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa [cocyclesMap1_apply] using ha ⟨φ, hφ.mem_stabilizer⟩⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, fun g ↦ ?_⟩
      let z' : Z1 (Field.absoluteGaloisGroup E) M :=
        z - ⟨d0 (Field.absoluteGaloisGroup E) M a, B1_le_Z1 _ _ (d0_mem_B1 a)⟩
      have hz'prop := mem_Z1_iff.mp z'.property
      have hz'apply (u : Field.absoluteGaloisGroup E) :
          (z' : Field.absoluteGaloisGroup E → M) u =
            (z : Field.absoluteGaloisGroup E → M) u - (u • a - a) := by
        simp [z', d0_apply]
      have hz'I : ∀ i ∈ inertiaGroup E Q, (z' : Field.absoluteGaloisGroup E → M) i = 0 := by
        intro i hi
        rw [hz'apply, hzI i hi, htriv i hi a, sub_self, sub_self]
      have hz'φ : (z' : Field.absoluteGaloisGroup E → M) φ = 0 := by
        rw [hz'apply, ha, sub_self]
      have hz'g := hz'prop.2.apply_eq_zero_of_mem_decompositionGroup hz'prop.1 hφ hz'I hz'φ
        g.property
      rw [hz'apply, sub_eq_zero] at hz'g
      simpa [cocyclesMap1_apply, Subgroup.smul_def] using hz'g.symm

end TameH1

section Conjugation

variable {E : Type} [Field E]

/-- A ring automorphism `c` of `E^alg` restricts to a ring automorphism of the integral closure of
`𝓞 E` in `E^alg`. -/
def integralClosureRingEquiv (c : AlgebraicClosure E ≃+* AlgebraicClosure E) :
    integralClosure (𝓞 E) (AlgebraicClosure E) ≃+*
      integralClosure (𝓞 E) (AlgebraicClosure E) :=
  c.restrict (integralClosure (𝓞 E) (AlgebraicClosure E))
    (integralClosure (𝓞 E) (AlgebraicClosure E)) fun x ↦
    ⟨fun hx ↦ ((isIntegral_trans (R := ℤ) _ (show IsIntegral (𝓞 E) x from hx)).map
        c.toRingHom.toIntAlgHom).tower_top,
      fun hx ↦ show IsIntegral (𝓞 E) x from by
        have h : IsIntegral (𝓞 E) (c.symm (c x)) :=
          ((isIntegral_trans (R := ℤ) _ (show IsIntegral (𝓞 E) (c x) from hx)).map
            c.symm.toRingHom.toIntAlgHom).tower_top
        rwa [RingEquiv.symm_apply_apply] at h⟩

@[simp]
private theorem coe_integralClosureRingEquiv (c : AlgebraicClosure E ≃+* AlgebraicClosure E)
    (x : integralClosure (𝓞 E) (AlgebraicClosure E)) :
    ((integralClosureRingEquiv c x : integralClosure (𝓞 E) (AlgebraicClosure E)) :
      AlgebraicClosure E) = c x :=
  RingEquiv.restrict_apply_coe c _ _ _ x

/-- Pulling back `Q.map (integralClosureRingEquiv c)` to `𝓞 E` gives the image of `Q.under (𝓞 E)`
under `RingOfIntegers.mapRingEquiv τ`. -/
private theorem under_map_integralClosureRingEquiv
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E} {τ : E ≃+* E}
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) :
    (Q.map (integralClosureRingEquiv c).toRingHom).under (𝓞 E) =
      (Q.under (𝓞 E)).map (RingOfIntegers.mapRingEquiv τ : 𝓞 E →+* 𝓞 E) := by
  set cO := integralClosureRingEquiv c
  have hc_int (b : 𝓞 E) :
      cO (algebraMap (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E)) b) =
        algebraMap (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
          (RingOfIntegers.mapRingEquiv τ b) := by
    apply Subtype.ext
    rw [coe_integralClosureRingEquiv]
    change c (algebraMap E (AlgebraicClosure E) (b : E)) =
      algebraMap E (AlgebraicClosure E) ((RingOfIntegers.mapRingEquiv τ b : 𝓞 E) : E)
    rw [hc]
    simp
  ext y
  obtain ⟨x, rfl⟩ := (RingOfIntegers.mapRingEquiv τ).surjective y
  rw [Ideal.apply_mem_of_equiv_iff, Ideal.mem_under, Ideal.mem_under, ← hc_int,
    RingEquiv.toRingHom_eq_coe, Ideal.apply_mem_of_equiv_iff]

/-- **Arithmetic Frobenius transports along a ring automorphism.** Let `c` be a ring automorphism of
`E^alg` restricting to `τ : E ≃+* E`, `Q` an ideal of `integralClosure (𝓞 E) E^alg`, and `Q'` the
image of `Q` under `c`. Then `τ.algAutCongr c hc φ` is an arithmetic Frobenius at `Q'` whenever
`φ` is an arithmetic Frobenius at `Q`. -/
theorem IsArithFrobAtIntegralPrime.algAutCongr {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    {τ : E ≃+* E} (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (τ x))
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))}
    {φ : Field.absoluteGaloisGroup E} (hφ : IsArithFrobAtIntegralPrime φ Q) :
    IsArithFrobAtIntegralPrime (τ.algAutCongr c hc φ)
      (Q.map (integralClosureRingEquiv c).toRingHom) := by
  set cO := integralClosureRingEquiv c
  set Q' := Q.map cO.toRingHom
  have hcard : Nat.card (𝓞 E ⧸ Q'.under (𝓞 E)) = Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) := by
    rw [under_map_integralClosureRingEquiv hc Q]
    exact Nat.card_congr
      (Ideal.quotientEquiv (Q.under (𝓞 E)) _ (RingOfIntegers.mapRingEquiv τ) rfl).symm.toEquiv
  let φe : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := φ
  intro y
  obtain ⟨x, rfl⟩ := cO.surjective y
  have hsmul : MulSemiringAction.toAlgHom (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
      (τ.algAutCongr c hc φe) (cO x) = cO (MulSemiringAction.toAlgHom (𝓞 E)
        (integralClosure (𝓞 E) (AlgebraicClosure E)) φe x) := by
    apply Subtype.ext
    rw [coe_integralClosureRingEquiv]
    change (τ.algAutCongr c hc φe) (cO x : AlgebraicClosure E) = c (φe x.val)
    rw [coe_integralClosureRingEquiv]
    exact (τ.semiconj_algAutCongr c hc φe x.val).symm
  rw [hcard]
  have hmem : cO (MulSemiringAction.toAlgHom (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
      φe x - x ^ Nat.card (𝓞 E ⧸ Q.under (𝓞 E))) ∈ Q' :=
    Ideal.mem_map_of_mem cO.toRingHom (hφ x)
  rw [map_sub, map_pow, ← hsmul] at hmem
  exact hmem

/-- One-place detection in `H¹(G_E, M)` for a discrete `p`-torsion-free module with trivial inertia
action at `Q'`. -/
private theorem detects_at_place_H1 [NumberField E] {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    {w : HeightOneSpectrum (𝓞 E)}
    {Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q'.IsPrime] [Q'.LiesOver w.asIdeal]
    {γ' : Field.absoluteGaloisGroup E}
    (hgen' : (Q'.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt w γ')
    (hMw : ∀ x : M, ringChar (𝓞 E ⧸ w.asIdeal) • x = 0 → x = 0)
    (hIw : ∀ g ∈ inertiaGroup E Q', ∀ x : M, g • x = x) (x : H1 (Field.absoluteGaloisGroup E) M) :
    (H1.evalCoinvariants γ' x = 0 ↔
      ∀ (Q'' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
        [Q''.IsPrime] [Q''.LiesOver w.asIdeal],
        explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q'') x = 0) ∧
    (H1.evalCoinvariants γ' x = 0 →
      ∀ φ' : Field.absoluteGaloisGroup E, IsArithFrobAtIntegralPrime φ' Q' →
        (explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q') x = 0 ↔
          H1.evalCoinvariants φ' x = 0)) := by
  have h1 : ((1 : ℕ) : 𝓞 E) ∉ w.asIdeal := fun h ↦
    w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal (Nat.cast_one (R := 𝓞 E) ▸ h) isUnit_one)
  have hiff : explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q') x = 0 ↔
      H1.evalCoinvariants γ' x = 0 :=
    explicitRes1_inertiaGroup_eq_zero_iff_evalCoinvariants_eq_zero hMw h1
      (fun i hi y ↦ by simpa using hIw i hi y) (.of_forall hIw) hgen' x
  refine ⟨⟨fun hγ0 Q'' _ _ ↦ ?_, fun hall ↦ hiff.mp (hall Q')⟩, fun hγ0 φ' hφ' ↦
    explicitRes1_decompositionGroup_eq_zero_iff_evalCoinvariants_eq_zero hIw hφ' (hiff.mpr hγ0)⟩
  have hQQ'' : Q'.under (𝓞 E) = Q''.under (𝓞 E) := by
    rw [← Ideal.over_def Q' w.asIdeal, ← Ideal.over_def Q'' w.asIdeal]
  exact (explicitRes1_inertiaGroup_eq_zero_iff_of_under_eq hQQ'' x).mp (hiff.mpr hγ0)

/-- **One-sided CM conjugation detection in `H¹(G_E, M)`.** Let `E` be a CM field, `c` a ring
automorphism of `E^alg` restricting to `complexConj E`, `P` a finite place of `E`, `Q` a prime over
`P` with tame generator `γ` at `A_Q` above `P`, and `v ∈ {P, P.conjPlace}`. Let `M` be a discrete
`p`-torsion-free `G_E`-module (`p = ringChar (𝓞 E ⧸ P)`) on which every inertia group above `v`
acts trivially. Write `idOrConjInv b g` for `g` (when `b = true`) or `(g^c)⁻¹` (when `b = false`),
where `g^c = (complexConj E).toRingEquiv.algAutCongr c hc g`.

Then there exist a side `b : Bool` and a prime `Q'` over `v` such that for every `x ∈ H¹(G_E, M)`:
1. `H1.evalCoinvariants (idOrConjInv b γ) x = 0` if and only if `x` is unramified at every prime
   `Q''` above `v`;
2. if `x` is unramified above `v`, then for every arithmetic Frobenius `φ` at `Q`,
   `explicitRes1 _ M (decompositionGroup E Q') x = 0 ↔ H1.evalCoinvariants (idOrConjInv b φ) x = 0`.
-/
theorem exists_conj_side_detects_H1 [NumberField E] [IsCMField E] {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
    [DistribMulAction (Field.absoluteGaloisGroup E) M]
    [ContinuousSMul (Field.absoluteGaloisGroup E) M]
    (c : AlgebraicClosure E ≃+* AlgebraicClosure E)
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    {P v : HeightOneSpectrum (𝓞 E)}
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver P.asIdeal]
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (hM : ∀ x : M, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    (hI : ∀ (Q'' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
      [Q''.IsPrime] [Q''.LiesOver v.asIdeal], ∀ g ∈ inertiaGroup E Q'', ∀ x : M, g • x = x)
    (hv : v = P ∨ v = P.conjPlace) :
    ∃ (b : Bool) (Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
      (_ : Q'.IsPrime), Q'.LiesOver v.asIdeal ∧
      ∀ x : H1 (Field.absoluteGaloisGroup E) M,
        (H1.evalCoinvariants
            (if b then γ else ((complexConj E).toRingEquiv.algAutCongr c hc γ)⁻¹) x = 0 ↔
          ∀ (Q'' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
            [Q''.IsPrime] [Q''.LiesOver v.asIdeal],
            explicitRes1 (Field.absoluteGaloisGroup E) M (inertiaGroup E Q'') x = 0) ∧
        (H1.evalCoinvariants
            (if b then γ else ((complexConj E).toRingEquiv.algAutCongr c hc γ)⁻¹) x = 0 →
          ∀ φ : Field.absoluteGaloisGroup E, IsArithFrobAtIntegralPrime φ Q →
            (explicitRes1 (Field.absoluteGaloisGroup E) M (decompositionGroup E Q') x = 0 ↔
              H1.evalCoinvariants
                (if b then φ else ((complexConj E).toRingEquiv.algAutCongr c hc φ)⁻¹) x = 0)) := by
  rcases hv with rfl | rfl
  · exact ⟨true, Q, inferInstance, inferInstance, fun x ↦ detects_at_place_H1 hgen hM (hI Q) x⟩
  · set cO := integralClosureRingEquiv c
    set Q' := Q.map cO.toRingHom
    have hQ'prime : Q'.IsPrime := Ideal.map_isPrime_of_equiv cO
    have hQ'over : Q'.LiesOver P.conjPlace.asIdeal := by
      refine (Ideal.liesOver_iff Q' P.conjPlace.asIdeal).mpr ?_
      rw [under_map_integralClosureRingEquiv (τ := (complexConj E).toRingEquiv) hc Q,
        ← Ideal.over_def Q P.asIdeal, ← HeightOneSpectrum.asIdeal_equivOfRingEquiv,
        HeightOneSpectrum.coe_equivOfRingEquiv_complexConj]
    have hAQ' : Q'.valuationSubringAtPrime (AlgebraicClosure E) =
        c • Q.valuationSubringAtPrime (AlgebraicClosure E) :=
      (Ideal.isCenteredAt_valuationSubringAtPrime.ringEquiv_smul (c := c) (τ := cO)
        (fun x ↦ (coe_integralClosureRingEquiv c x).symm)).eq_valuationSubringAtPrime.symm
    have hgen' : (Q'.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P.conjPlace
        ((complexConj E).toRingEquiv.algAutCongr c hc γ) := by
      rw [hAQ']
      exact hgen.of_semiconj (τ := (complexConj E).toRingEquiv) hc
        (fun x ↦ P.valuation_conjPlace x)
        (fun n ↦ P.natCast_mem_asIdeal_conjPlace_iff n)
        ((complexConj E).toRingEquiv.semiconj_algAutCongr c hc γ)
    have hrc : ringChar (𝓞 E ⧸ P.conjPlace.asIdeal) = ringChar (𝓞 E ⧸ P.asIdeal) := by
      have heq : 𝓞 E ⧸ P.asIdeal ≃+* 𝓞 E ⧸ P.conjPlace.asIdeal :=
        Ideal.quotientEquiv P.asIdeal P.conjPlace.asIdeal
          (RingOfIntegers.mapRingEquiv (complexConj E).toRingEquiv)
          (by rw [← HeightOneSpectrum.asIdeal_equivOfRingEquiv,
            HeightOneSpectrum.coe_equivOfRingEquiv_complexConj])
      have : CharP (𝓞 E ⧸ P.conjPlace.asIdeal) (ringChar (𝓞 E ⧸ P.asIdeal)) :=
        charP_of_injective_ringHom (f := heq.toRingHom) heq.injective (ringChar (𝓞 E ⧸ P.asIdeal))
      exact ringChar.eq _ _
    have hM' : ∀ x : M, ringChar (𝓞 E ⧸ P.conjPlace.asIdeal) • x = 0 → x = 0 := by
      rwa [hrc]
    refine ⟨false, Q', hQ'prime, hQ'over, fun x ↦ ?_⟩
    obtain ⟨h1', h2'⟩ := detects_at_place_H1 hgen' hM' (hI Q') x
    let γc : Field.absoluteGaloisGroup E := (complexConj E).toRingEquiv.algAutCongr c hc γ
    have hγinv : H1.evalCoinvariants γc⁻¹ x = 0 ↔ H1.evalCoinvariants γc x = 0 :=
      H1.evalCoinvariants_inv_eq_zero_iff γc x
    refine ⟨hγinv.trans h1', fun hγ0 φ hφ ↦ ?_⟩
    let φc : Field.absoluteGaloisGroup E := (complexConj E).toRingEquiv.algAutCongr c hc φ
    exact (h2' (hγinv.mp hγ0) φc (hφ.algAutCongr (τ := (complexConj E).toRingEquiv) hc)).trans
      (H1.evalCoinvariants_inv_eq_zero_iff φc x).symm

end Conjugation

end TauCeti.GaloisRep
