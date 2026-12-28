/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.UnramifiedProductFormula
public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter.CyclotomicPow
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenOddCocycles
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.CyclotomicInertia
import TauCeti.NumberTheory.Cyclotomic.Place.Decomposition
import TauCeti.NumberTheory.Cyclotomic.Place.Frobenius
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Ramification.Basic
import TauCeti.RingTheory.Valuation.InfiniteGalois
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup

/-!
# Reciprocity at auxiliary primes for the odd components

Let `l` be a prime, `O` a `ℤ_l`-algebra, `ψ` an `O`-valued Dirichlet character mod `N` and
`Υ = cycᵉ ψ` (`TauCeti.GaloisRep.cyclotomicPowDirichlet`), with `cyc` the `l`-adic cyclotomic
character of `G_ℚ = Gal(Ω/ℚ)`, `Ω` the algebraic closure of `ℚ`. Let `Z : G_ℚ → V` be a locally
constant cocycle for `Υ⁻¹` with values in an `O`-module, vanishing on the inertia groups over
`ℚ(μ_N)` at the places away from `l`, and on the elements of the decomposition groups above `l`
with trivial cyclotomic character that fix `μ_N`.

Let `Z` be killed by `m`, let `q ≡ 1 mod N m` be a prime, `φ` an arithmetic Frobenius at a place
`𝔅` above `q`, `a ≡ 1 mod N` prime to `l`, and `y ∈ Ωˣ` fixed by `Gal(Ω/ℚ(μ_{N m}))`, a unit away
from `l` and `q` at every place where `Z` does not vanish on the decomposition group. The
reciprocity law (`TauCeti.GaloisRep.sum_mul_smul_apply_eq_zero`) says that

`(∑_u k_u uᵉ ψ(u)) · 2 (aᵉ - 1) · Z(φ) = 0`,

the sum running over the units `u` mod `N m`, with `k_u = ord_𝔅 (s_u y)` for an element `s_u`
acting on `μ_{N m}` by `u`.

The proof applies the product formula on valuations
(`TauCeti.GaloisRep.unramifiedProductFormula`) over `L = ℚ(μ_{N m})`, in which `q` splits
completely, to the character `2 (aᵉ - 1) Z` of `Gal(Ω/L)`. The places of `L` above `q` are the
places below `s_u⁻¹ 𝔅`, with Frobenius elements `s_u⁻¹ φ s_u`, at which `Z` takes the value
`Υ(s_u) Z(φ) = uᵉ ψ(u) Z(φ)`. At the places above `l` the factor `aᵉ - 1` kills the local
symbols: for an element `τ` of inertia with `cyc(τ) = a`, the commutators `[τ, g]` lie in the
local set above `l`, which gives `(aᵉ - 1) Z(g) = 0` on the decomposition group. The factor `2`
kills the real places when `N m ≤ 2`, and otherwise `L` is totally imaginary.

## Main results

* `TauCeti.GaloisRep.sum_mul_smul_apply_eq_zero`: the reciprocity law at the auxiliary prime `q`.

## References

* J. Coates and W. Sinnott, *An analogue of Stickelberger's theorem for the higher K-groups*,
  Invent. Math. 24 (1974), 149–161.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press, 2000,
  Chapter III, §4.

## Provenance

The counterpart of the main theorem is `New.OddPart.artin_reciprocity_of_mem_component` in
`src/Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds.lean` of
https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, Copyright 2026 Anthropic,
PBC). No code was adapted: the proof here goes through the product formula on finite ideles.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise commutatorElement ComplexConjugate

namespace TauCeti.GaloisRep

local notation "Ω" => AlgebraicClosure ℚ

/-- `χ M` is the cyclotomic character mod `M` on `Gal(Ω/ℚ)`. -/
local notation "χ" => localModularCyclotomicCharacter ℚ

section Places

/-- A valuation subring of `Ω` above the prime `p` lies over the place of `ℚ` at `p`, and gives
valuation `1` exactly to the natural numbers prime to `p`. -/
private theorem exists_liesOver_and_valuation_natCast_eq_one_iff {B : ValuationSubring Ω} {p : ℕ}
    (hp : p.Prime) (hpB : B.valuation (p : Ω) < 1) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), B.LiesOver v ∧ (p : 𝓞 ℚ) ∈ v.asIdeal ∧
      ∀ n : ℕ, B.valuation (n : Ω) = 1 ↔ ¬ p ∣ n := by
  obtain ⟨v, hv⟩ := B.exists_liesOver (K := ℚ)
    ⟨p, Nat.cast_ne_zero.mpr hp.ne_zero, by rwa [map_natCast]⟩
  have hpv : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [← (B.liesOver_iff.mp hv p), ValuationSubring.mem_nonunits_iff, map_natCast]
    exact hpB
  have hnorm := Rat.HeightOneSpectrum.absNorm_asIdeal_eq_of_natCast_mem hp hpv
  refine ⟨v, hv, hpv, fun n ↦ ?_⟩
  rw [hv.valuation_natCast_eq_one_iff, Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd,
    hnorm]

variable {O V : Type*} [CommRing O] {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] [AddCommGroup V]
  [Module O V] {N e : ℕ} [NeZero N] {ψ : DirichletCharacter O N}

/-- An element of the inertia group of a place `B` above `l` whose `l`-adic cyclotomic character
is an integer `a ≡ 1 mod N` fixes the `N`-th roots of unity. -/
private theorem localModularCyclotomicCharacter_eq_one_of_mem_inertiaGroup
    {B : ValuationSubring Ω} (hB : B.valuation (l : Ω) < 1) {τ : Gal(Ω/ℚ)}
    (hτ : τ ∈ B.inertiaGroup Gal(Ω/ℚ)) {a : ℕ} (ha : a ≡ 1 [MOD N])
    (hτa : (localCyclotomicCharacter l ℚ τ : ℤ_[l]) = a) : χ N τ = 1 := by
  obtain ⟨-, -, -, hval⟩ := exists_liesOver_and_valuation_natCast_eq_one_iff
    (Fact.out : l.Prime) hB
  set j := N.factorization l
  set N' := N / l ^ j
  have hN : l ^ j * N' = N := Nat.ordProj_mul_ordCompl_eq_self N l
  have : NeZero N' := ⟨fun h ↦ NeZero.ne N (by rw [← hN, h, mul_zero])⟩
  have : NeZero (l ^ j) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  set c := (χ N τ : ZMod N).val
  have hc : (χ N τ : ZMod N) = c := (ZMod.natCast_zmod_val _).symm
  -- `τ` fixes the roots of unity of order prime to `l`
  have h' : c ≡ 1 [MOD N'] := by
    have h1 : χ N' τ = 1 := (localModularCyclotomicCharacter_apply ℚ N' τ).trans
      (ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_inertiaGroup
        hτ (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N') ((hval N').mpr
          ((Nat.Prime.coprime_iff_not_dvd Fact.out).mp
            (Nat.coprime_ordCompl Fact.out (NeZero.ne N)))))
    have h2 := coe_localModularCyclotomicCharacter_eq_of_dvd (Dvd.intro_left _ hN) hc
    rw [h1, Units.val_one] at h2
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp (h2.symm.trans Nat.cast_one.symm))
  -- and acts on the `l ^ j`-th roots of unity by `a ≡ 1`
  have hl : c ≡ 1 [MOD l ^ j] := by
    have h1 := toZModPow_localCyclotomicCharacter (p := l) (k := j) (K := ℚ) τ
    rw [hτa, map_natCast] at h1
    have h2 := coe_localModularCyclotomicCharacter_eq_of_dvd (Dvd.intro _ hN) hc
    rw [← h1] at h2
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h2.symm).trans
      (ha.of_dvd (Dvd.intro _ hN))
  have hcN : c ≡ 1 [MOD N] := hN ▸ (Nat.modEq_and_modEq_iff_modEq_mul
    (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Fact.out (NeZero.ne N)))).mp ⟨hl, h'⟩
  exact Units.ext (hc.trans (by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hcN, Nat.cast_one, Units.val_one]))

/-- **The local symbols above `l`.** Let `Z` be a cocycle for `Υ⁻¹`, `Υ = cycᵉ ψ`, with values in
`lⁿ`-torsion, vanishing on the elements of the decomposition groups above `l` with trivial
`l`-adic cyclotomic character that fix the `N`-th roots of unity. For `a ≡ 1 mod N` prime to `l`,
`aᵉ - 1` kills the values of `Z` on the elements of a decomposition group above `l` fixing the
`N lⁿ`-th roots of unity. -/
private theorem pow_sub_one_smul_apply_eq_zero {X : Set Gal(Ω/ℚ)} {R : Set (Gal(Ω/ℚ) →₀ O)}
    {Z : Gal(Ω/ℚ) → V} {n : ℕ}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O)) X R)
    (hT : ∀ g, l ^ n • Z g = 0) (hX : ∀ g ∈ cyclotomicKerAbove l ℚ Ω, χ N g = 1 → Z g = 0)
    {B : ValuationSubring Ω} (hB : B.valuation (l : Ω) < 1) {a : ℕ} (ha : a ≡ 1 [MOD N])
    (hal : ¬ l ∣ a) {g : Gal(Ω/ℚ)} (hgB : g ∈ B.decompositionGroup Gal(Ω/ℚ))
    (hg : χ (N * l ^ n) g = 1) :
    ((a : O) ^ e - 1) • Z g = 0 := by
  obtain ⟨v, hv, hlv, -⟩ := exists_liesOver_and_valuation_natCast_eq_one_iff
    (Fact.out : l.Prime) hB
  -- an element `τ` of inertia at `B` with `cyc(τ) = a`; it fixes the `N`-th roots of unity
  obtain ⟨τ, hτI, hτc⟩ :=
    ValuationSubring.exists_mem_inertiaSubgroup_coe_cyclotomicCharacter_eq_intCast hB
      (a := a) (by exact_mod_cast hal)
  rw [← ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hτI
  have hτa : (localCyclotomicCharacter l ℚ τ : ℤ_[l]) = a :=
    ((congrArg Units.val (localCyclotomicCharacter_apply l ℚ τ)).trans hτc).trans
      (Int.cast_natCast a)
  have hτN := localModularCyclotomicCharacter_eq_one_of_mem_inertiaGroup hB hτI ha hτa
  have hτD := B.inertiaGroup_le_decompositionGroup Gal(Ω/ℚ) hτI
  -- the commutator `⁅τ, g⁆` lies in the local set above `l` and fixes the `N`-th roots of unity
  have hcD : ⁅τ, g⁆ ∈ B.decompositionGroup Gal(Ω/ℚ) := by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hτD hgB) (inv_mem hτD)) (inv_mem hgB)
  have hker : ⁅τ, g⁆ ∈ cyclotomicKerAbove l ℚ Ω :=
    mem_cyclotomicKerAbove_iff.mpr ⟨decompositionSubgroup_subset_decompositionAbove
      (T := {v | (l : 𝓞 ℚ) ∈ v.asIdeal}) hlv hv ((B.mem_decompositionGroup_iff _).mp hcD),
      (localCyclotomicCharacter_apply l ℚ _).symm.trans
        ((map_commutatorElement (localCyclotomicCharacter l ℚ) τ g).trans
          (commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)))⟩
  have hNc : χ N (⁅τ, g⁆ : Gal(Ω/ℚ)) = 1 := (map_commutatorElement (χ N) τ g).trans
    (commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _))
  -- `Z ⁅τ, g⁆ = Υ⁻¹(τ) Z(g) - Z(g)`, and it vanishes
  have hgs : ∀ x, ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O) • Z x = Z x :=
    fun x ↦ inv_cyclotomicPowDirichlet_smul_eq_self hg (hT x)
  have hcs : ∀ x, ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ (τ * g * τ⁻¹) : O) • Z x = Z x :=
    fun x ↦ inv_cyclotomicPowDirichlet_smul_eq_self
      ((localModularCyclotomicCharacter_conj ℚ _ g τ).trans hg) (hT x)
  have hcomm : ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ τ : O) • Z g = Z g := by
    have h := hX _ hker hNc
    rw [commutatorElement_def, apply_mul_of_mem_cocycleSelmerModule hZ, hcs,
      apply_conj_of_mem_cocycleSelmerModule hZ hgs,
      apply_inv_eq_neg_of_mem_cocycleSelmerModule hZ hgs, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  -- so `Υ(τ) = aᵉ` acts trivially on `Z g`
  have hΥ : (cyclotomicPowDirichlet ℚ l e ψ τ : O) = (a : O) ^ e :=
    (coe_cyclotomicPowDirichlet_apply (K := ℚ) (l := l) (e := e) (ψ := ψ) τ).trans (by
      rw [hτa, hτN, map_natCast]
      simp)
  have hinv : ∀ (f : Field.absoluteGaloisGroup ℚ →* Oˣ) (x : Field.absoluteGaloisGroup ℚ),
      (f x : O) * (f⁻¹ x : O) = 1 := fun f x ↦ by rw [inv_apply, Units.mul_inv]
  calc ((a : O) ^ e - 1) • Z g
      = (cyclotomicPowDirichlet ℚ l e ψ τ : O) • ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ τ : O) • Z g
        - Z g := by rw [hcomm, sub_smul, one_smul, hΥ]
    _ = (1 : O) • Z g - Z g := by rw [smul_smul, hinv _ τ]
    _ = 0 := by rw [one_smul, sub_self]

end Places

section Restriction

open _root_.IntermediateField

variable {M : ℕ} [NeZero M] {μ : Ω} (hμ : IsPrimitiveRoot μ M)
include hμ

/-- An element of `Gal(Ω/ℚ)` fixes the `M`-th roots of unity exactly when it fixes `ℚ(μ)`. -/
private theorem localModularCyclotomicCharacter_eq_one_iff_mem_fixingSubgroup (g : Gal(Ω/ℚ)) :
    χ M g = 1 ↔ g ∈ ℚ⟮μ⟯.fixingSubgroup :=
  MonoidHom.mem_ker.symm.trans
    (SetLike.ext_iff.mp (ker_localModularCyclotomicCharacter_eq_fixingSubgroup ℚ hμ) g)

/-- An automorphism of `Ω` over `ℚ(μ)` fixes the `M`-th roots of unity. -/
private theorem localModularCyclotomicCharacter_restrictScalars_eq_one (g : Ω ≃ₐ[ℚ⟮μ⟯] Ω) :
    χ M (g.restrictScalars ℚ) = 1 :=
  (localModularCyclotomicCharacter_eq_one_iff_mem_fixingSubgroup hμ _).mpr
    ((mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ g.commutes ⟨x, hx⟩)

/-- An element of `Gal(Ω/ℚ)` fixing the `M`-th roots of unity is an automorphism over
`ℚ(μ)`. -/
private theorem exists_restrictScalars_eq {g : Gal(Ω/ℚ)} (hg : χ M g = 1) :
    ∃ g' : Ω ≃ₐ[ℚ⟮μ⟯] Ω, g'.restrictScalars ℚ = g :=
  -- `fixingSubgroupEquiv` keeps the underlying map, so the restriction is `g` itself
  ⟨fixingSubgroupEquiv ℚ⟮μ⟯
    ⟨g, (localModularCyclotomicCharacter_eq_one_iff_mem_fixingSubgroup hμ g).mp hg⟩,
    AlgEquiv.ext fun _ ↦ rfl⟩

/-- An element of `Ω` fixed by the automorphisms fixing the `M`-th roots of unity lies in
`ℚ(μ)`. -/
private theorem mem_adjoin_of_forall_apply_eq {y : Ω}
    (hy : ∀ g : Gal(Ω/ℚ), χ M g = 1 → g y = y) : y ∈ ℚ⟮μ⟯ := by
  rw [← fixedField_fixingSubgroup ℚ⟮μ⟯, mem_fixedField_iff]
  exact fun g hg ↦
    hy g ((localModularCyclotomicCharacter_eq_one_iff_mem_fixingSubgroup hμ g).mpr hg)

end Restriction

section Split

/-- At a place `w` of `L = ℚ(μ_M)` above a prime `q ≡ 1 mod M`, `q` is a uniformiser and the
residue field has `q` elements. -/
private theorem valuation_natCast_eq_and_natCard_eq {M : ℕ} [NeZero M] {L : Type*} [Field L]
    [NumberField L] [IsCyclotomicExtension {M} ℚ L] {q : ℕ} [Fact q.Prime] (hq : q ≡ 1 [MOD M])
    {w : HeightOneSpectrum (𝓞 L)} (hw : (q : 𝓞 L) ∈ w.asIdeal) :
    w.valuation L (q : L) = WithZero.exp (-1) ∧ Nat.card (𝓞 L ⧸ w.asIdeal) = q := by
  have hqp : q.Prime := Fact.out
  have : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    (NumberField.liesOver_span_natCast_iff w.isPrime.ne_top).mpr hw
  have hqM : ¬ q ∣ M := fun h ↦ hqp.not_dvd_one (by
    simpa [Nat.sub_sub_self hqp.one_le] using
      Nat.dvd_sub (dvd_refl q) (h.trans ((Nat.modEq_iff_dvd' hqp.one_le).mp hq.symm)))
  have hq1 : (q : ZMod M) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hq
  refine ⟨?_, ?_⟩
  · rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap,
      w.intValuation_natCast_eq_exp_neg_ramificationIdx (Nat.cast_ne_zero.mpr hqp.ne_zero),
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd q L w.asIdeal hqM]
    rfl
  · rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.natAbs_pow_inertiaDeg (q : ℤ),
      IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd q L w.asIdeal hqM, hq1, orderOf_one,
      pow_one, Int.natAbs_natCast]

/-- Two places of `Ω` above the same rational prime are conjugate. -/
private theorem exists_smul_eq_of_valuation_natCast_lt_one {p : ℕ} (hp : p.Prime)
    {B B' : ValuationSubring Ω} (hB : B.valuation (p : Ω) < 1) (hB' : B'.valuation (p : Ω) < 1) :
    ∃ g : Gal(Ω/ℚ), g • B = B' := by
  obtain ⟨v, hv, hpv, -⟩ := exists_liesOver_and_valuation_natCast_eq_one_iff hp hB
  obtain ⟨v', hv', hpv', -⟩ := exists_liesOver_and_valuation_natCast_eq_one_iff hp hB'
  obtain rfl : v = v' := Rat.HeightOneSpectrum.absNorm_asIdeal_injective
    ((Rat.HeightOneSpectrum.absNorm_asIdeal_eq_of_natCast_mem hp hpv).trans
      (Rat.HeightOneSpectrum.absNorm_asIdeal_eq_of_natCast_mem hp hpv').symm)
  exact ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq_of_isGalois
    (hv.comap_eq.trans hv'.comap_eq.symm)

/-- Translating a place of `Ω` by `Gal(Ω/ℚ)` does not change whether a natural number lies in
its maximal ideal. -/
private theorem valuation_natCast_smul_lt_one_iff (g : Gal(Ω/ℚ)) (B : ValuationSubring Ω)
    (n : ℕ) : (g • B).valuation (n : Ω) < 1 ↔ B.valuation (n : Ω) < 1 := by
  have h : g • (n : Ω) = n := by rw [AlgEquiv.smul_def, map_natCast]
  simpa only [ValuationSubring.mem_nonunits_iff, h] using
    ValuationSubring.smul_mem_nonunits_pointwise_smul_iff (g := g) (A := B) (x := (n : Ω))

end Split

section Reciprocity

open _root_.IntermediateField

/-- A cocycle vanishing on the inertia elements fixing `μ_N` at the places not above `l` vanishes
on those of the inertia group of any place `B ≠ Ω` at which `l` is a unit. -/
private theorem apply_eq_zero_of_mem_inertiaGroup {V : Type*} [AddCommGroup V] {l N : ℕ}
    [NeZero N] {Z : Gal(Ω/ℚ) → V}
    (hX : ∀ g ∈ inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal}, χ N g = 1 → Z g = 0)
    {B : ValuationSubring Ω} (hB : B.valuation (l : Ω) = 1) (hBt : B ≠ ⊤) {g : Gal(Ω/ℚ)}
    (hg : g ∈ B.inertiaGroup Gal(Ω/ℚ)) (hgN : χ N g = 1) : Z g = 0 := by
  obtain ⟨v, hv⟩ := B.exists_liesOver_of_ne_top (K := ℚ) hBt
  have hlv : (l : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [← (B.liesOver_iff.mp hv l), ValuationSubring.mem_nonunits_iff, map_natCast, hB]
    exact lt_irrefl 1
  rw [ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hg
  exact hX g (map_inertiaSubgroup_subset_inertiaAbove (T := {v | (l : 𝓞 ℚ) ∉ v.asIdeal}) hlv hv hg)
    hgN

/-- The order at `w` of `x ∈ L` is `k` when, at a place `A` of `Ω` over `w`, `x` has the valuation
of `π ^ k` for a uniformiser `π` at `w`. -/
private theorem ord_eq_of_valuation_eq_zpow {L : Type*} [Field L] [NumberField L] [Algebra L Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 L)} (hA : A.LiesOver w) {x π : L}
    (hx : x ≠ 0) (hπ : w.valuation L π = WithZero.exp (-1)) {k : ℤ}
    (h : A.valuation (algebraMap L Ω x) = A.valuation (algebraMap L Ω π) ^ k) :
    (w.valuation L).ord x = k := by
  have hkL : w.valuation L x = w.valuation L (π ^ k) :=
    (hA.isEquiv.eq_iff (r := x) (s := π ^ k)).mp
      (by rw [Valuation.comap_apply, Valuation.comap_apply, map_zpow₀, map_zpow₀, h])
  rw [Valuation.ord_eq_iff_valuation_eq_exp_neg _ ((Valuation.ne_zero_iff _).mpr hx), hkL,
    map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one]

section Translates

open _root_.IntermediateField

variable {M : ℕ} [NeZero M] {μ : Ω} (hμ : IsPrimitiveRoot μ M) {q : ℕ} (hq : q.Prime)
  {𝔅 : ValuationSubring Ω} (h𝔅 : 𝔅.valuation (q : Ω) < 1) {s : (ZMod M)ˣ → Gal(Ω/ℚ)}
  (hs : ∀ u, χ M (s u) = u) {w : (ZMod M)ˣ → HeightOneSpectrum (𝓞 ℚ⟮μ⟯)}
  (hw : ∀ u, ((s u)⁻¹ • 𝔅).LiesOver (w u))
include hμ hq h𝔅 hs hw

/-- For `q ≡ 1 mod M`, the places of `ℚ(μ)` below the translates `(s u)⁻¹ • 𝔅`, with `s u` acting
on `μ_M` by `u`, are distinct. -/
private theorem injective_of_liesOver_inv_smul (hqM : M ∣ q - 1) : Function.Injective w := by
  have : IsCyclotomicExtension {M} ℚ ℚ⟮μ⟯ := hμ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.numberField {M} ℚ ℚ⟮μ⟯
  intro u u' huu
  -- an automorphism `g'` over `ℚ(μ)` carries `(s u)⁻¹ • 𝔅` to `(s u')⁻¹ • 𝔅`
  obtain ⟨g', hg'⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq_of_isGalois
    ((hw u).comap_eq.trans (by rw [huu]; exact (hw u').comap_eq.symm))
  have hD : s u' * g'.restrictScalars ℚ * (s u)⁻¹ ∈ 𝔅.decompositionGroup Gal(Ω/ℚ) :=
    (𝔅.mem_decompositionGroup_iff _).mpr ((mul_smul (s u' * g'.restrictScalars ℚ) (s u)⁻¹ 𝔅).trans
      ((mul_smul (s u') (g'.restrictScalars ℚ) ((s u)⁻¹ • 𝔅)).trans
        ((congrArg (s u' • ·) ((ValuationSubring.restrictScalars_smul g' _).trans hg')).trans
          (smul_inv_smul (s u') 𝔅))))
  have h1 : χ M (s u' * g'.restrictScalars ℚ * (s u)⁻¹) = 1 :=
    (localModularCyclotomicCharacter_apply ℚ _ _).trans
      (ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_decompositionGroup hq h𝔅 hqM _ hD)
  have h2 : χ M (s u' * g'.restrictScalars ℚ * (s u)⁻¹) = u' * u⁻¹ :=
    (map_mul (χ M) (s u' * g'.restrictScalars ℚ) (s u)⁻¹).trans (congrArg₂ (· * ·)
      ((map_mul (χ M) (s u') (g'.restrictScalars ℚ)).trans ((congrArg₂ (· * ·) (hs u')
        (localModularCyclotomicCharacter_restrictScalars_eq_one hμ g')).trans (mul_one _)))
      ((map_inv (χ M) (s u)).trans (congrArg _ (hs u))))
  exact (mul_inv_eq_one.mp (h2.symm.trans h1)).symm

/-- Every place of `ℚ(μ)` above `q` lies below one of the translates `(s u)⁻¹ • 𝔅`, with `s u`
acting on `μ_M` by `u`. -/
private theorem mem_range_of_liesOver {v : HeightOneSpectrum (𝓞 ℚ⟮μ⟯)} {B : ValuationSubring Ω}
    (hB : B.LiesOver v) (hqB : B.valuation (q : Ω) < 1) : v ∈ Set.range w := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_valuation_natCast_lt_one hq h𝔅 hqB
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, χ M g * u₀ = 1 := ⟨_, mul_inv_cancel _⟩
  -- `g * s u₀` fixes `μ`, and carries `(s u₀)⁻¹ • 𝔅` to `B`
  obtain ⟨g', hg'⟩ := exists_restrictScalars_eq hμ (g := g * s u₀)
    ((map_mul (χ M) g (s u₀)).trans ((congrArg _ (hs u₀)).trans hu₀))
  have hB' : g' • (s u₀)⁻¹ • 𝔅 = B :=
    ((ValuationSubring.restrictScalars_smul (R := ℚ) g' _).symm.trans
      (congrArg (· • (s u₀)⁻¹ • 𝔅) hg')).trans ((mul_smul g (s u₀) ((s u₀)⁻¹ • 𝔅)).trans
        ((congrArg (g • ·) (smul_inv_smul (s u₀) 𝔅)).trans hg))
  exact ⟨u₀, ValuationSubring.LiesOver.unique B
    (hB' ▸ ValuationSubring.LiesOver.smul_algEquiv _ (hw u₀) g') hB⟩

omit hw in
/-- **The product formula over `ℚ(μ_M)` at a split prime.** Let `q ≡ 1 mod M` be a prime, `φ` an
arithmetic Frobenius element at a place `𝔅` of `Ω` above `q`, and `φ' u` automorphisms over
`ℚ(μ)` restricting to `(s u)⁻¹ φ (s u)`, with `s u` acting on `μ_M` by `u`. Let `χ'` be a locally
constant character of `Gal(Ω/ℚ(μ))`, trivial at complex conjugations and on the inertia groups
above `q`, and at every other place of `Ω` trivial on the decomposition group or on the inertia
group with `y` a unit there. If `k u` is the order of `s u y` at `𝔅`, then
`∑_u k u • χ'(φ' u) = 0`. -/
private theorem sum_zsmul_toAdd_eq_zero (hqM : q ≡ 1 [MOD M]) {φ : Gal(Ω/ℚ)}
    (hφ : 𝔅.IsFrob Gal(Ω/ℚ) q φ) {V : Type*} [AddCommGroup V]
    (χ' : (Ω ≃ₐ[ℚ⟮μ⟯] Ω) →* Multiplicative V) (hχ : IsLocallyConstant χ')
    (hreal : ∀ g : Ω ≃ₐ[ℚ⟮μ⟯] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) → χ' g = 1)
    (hI : ∀ B : ValuationSubring Ω, B.valuation (q : Ω) < 1 →
      ∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1)
    {y : ℚ⟮μ⟯} (hy : y ≠ 0)
    (hoff : ∀ B : ValuationSubring Ω, B ≠ ⊤ → B.valuation (q : Ω) = 1 →
      (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1) ∧ B.valuation (y : Ω) = 1))
    (k : (ZMod M)ˣ → ℤ) (hk : ∀ u, 𝔅.valuation (s u y) = 𝔅.valuation (q : Ω) ^ k u)
    (φ' : (ZMod M)ˣ → Ω ≃ₐ[ℚ⟮μ⟯] Ω)
    (hφ' : ∀ u, (φ' u).restrictScalars ℚ = (s u)⁻¹ * φ * (s u)⁻¹⁻¹) :
    ∑ u, k u • (χ' (φ' u)).toAdd = 0 := by
  classical
  have : IsCyclotomicExtension {M} ℚ ℚ⟮μ⟯ := hμ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField ℚ⟮μ⟯ := IsCyclotomicExtension.numberField {M} ℚ _
  have : Fact q.Prime := ⟨hq⟩
  -- the places `w u` of `ℚ(μ)` below `(s u)⁻¹ • 𝔅`, with residue fields of `q` elements
  have hAq : ∀ u, ((s u)⁻¹ • 𝔅).valuation (q : Ω) < 1 :=
    fun u ↦ (valuation_natCast_smul_lt_one_iff _ _ _).mpr h𝔅
  choose w hw using fun u ↦ ((s u)⁻¹ • 𝔅).exists_liesOver (K := ℚ⟮μ⟯)
    ⟨q, Nat.cast_ne_zero.mpr hq.ne_zero, by rw [map_natCast]; exact hAq u⟩
  have hsplit := fun u ↦ valuation_natCast_eq_and_natCard_eq (L := ℚ⟮μ⟯) hqM (by
    rw [← ((s u)⁻¹ • 𝔅).liesOver_iff.mp (hw u), ValuationSubring.mem_nonunits_iff, map_natCast]
    exact hAq u)
  have hinjO : Function.Injective (algebraMap (𝓞 ℚ⟮μ⟯) Ω) := FaithfulSMul.algebraMap_injective _ _
  have key := unramifiedProductFormula w (fun u ↦ (s u)⁻¹ • 𝔅) φ' χ' hy hχ
    (fun g σ hσ _ ↦ hreal g σ hσ)
    (injective_of_liesOver_inv_smul hμ hq h𝔅 hs hw ((Nat.modEq_iff_dvd' hq.one_le).mp hqM.symm))
    hw (fun u ↦ hI _ (hAq u)) (fun u ↦ ?_) (fun v hv B hB ↦ ?_)
  rotate_left
  · -- the Frobenius elements
    rw [(hsplit u).2]
    have h := (ValuationSubring.IsFrob.conj _ _ hφ (s u)⁻¹).comap (f := RingHom.id Ω)
      (σ := φ' u) fun x ↦ by rw [← hφ' u]; rfl
    rwa [ValuationSubring.comap_id] at h
  · -- the places above `q` are the `w u`
    rcases ((B.valuation_le_one_iff _).mpr (natCast_mem B q)).lt_or_eq with hqB | hqB
    · exact absurd (mem_range_of_liesOver hμ hq h𝔅 hs hw hB hqB) hv
    exact (hoff B (hB.ne_top_of_ne_bot hinjO v.ne_bot) hqB).imp_right fun h ↦
      ⟨h.1, (ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff B hB y).mp h.2⟩
  -- the orders of `y` at the places `w u`
  refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) key
  rw [ord_eq_of_valuation_eq_zpow (hw u) hy (hsplit u).1]
  have h := (ValuationSubring.valuation_pointwise_smul_smul_eq_iff 𝔅 (s u)⁻¹
    (a := s u • (y : Ω)) (b := (q : Ω) ^ k u)).mpr (by rw [AlgEquiv.smul_def, hk, map_zpow₀])
  rwa [inv_smul_smul, AlgEquiv.smul_def, map_zpow₀, map_natCast, map_zpow₀,
    ← map_natCast (algebraMap ℚ⟮μ⟯ Ω)] at h

end Translates

variable {O V : Type*} [CommRing O] {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] [AddCommGroup V]
  [Module O V] {N e m : ℕ} [NeZero N] [NeZero m] {ψ : DirichletCharacter O N}

/-- At the conjugate of `φ ∈ Gal(Ω/ℚ(μ_{N m}))` by `s⁻¹`, for `s` acting on `μ_{N m}` by `u`, a
cocycle `Z` for `Υ⁻¹` with values in `lⁿ`-torsion takes the value `uᵉ ψ(u) Z(φ)`. -/
private theorem apply_inv_mul_mul_inv_inv_eq_smul {X : Set Gal(Ω/ℚ)} {R : Set (Gal(Ω/ℚ) →₀ O)}
    {Z : Gal(Ω/ℚ) → V} {n : ℕ}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O)) X R)
    (hT : ∀ g, l ^ n • Z g = 0) (hNM : N * l ^ n ∣ N * m) {φ : Gal(Ω/ℚ)} (hφ : χ (N * m) φ = 1)
    {s : Gal(Ω/ℚ)} {u : (ZMod (N * m))ˣ} (hs : χ (N * m) s = u) :
    Z (s⁻¹ * φ * s⁻¹⁻¹) =
      (((u : ZMod (N * m)).val ^ e : ℕ) * ψ (u : ZMod (N * m)).val : O) • Z φ := by
  have hρ : ∀ x : Field.absoluteGaloisGroup ℚ,
      (cyclotomicPowDirichlet ℚ l e ψ)⁻¹ x⁻¹ = cyclotomicPowDirichlet ℚ l e ψ x :=
    fun x ↦ by rw [inv_apply, map_inv, inv_inv]
  have h1 : Z (s⁻¹ * φ * s⁻¹⁻¹) = ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ s⁻¹ : O) • Z φ :=
    apply_conj_of_mem_cocycleSelmerModule hZ (fun h ↦ inv_cyclotomicPowDirichlet_smul_eq_self
      (localModularCyclotomicCharacter_eq_one_of_dvd hNM hφ) (hT h)) s⁻¹
  rw [h1, congrArg Units.val (hρ s), cyclotomicPowDirichlet_smul (g := s)
    (a := (u : ZMod (N * m)).val) (coe_localModularCyclotomicCharacter_eq_of_dvd hNM
      (by rw [hs]; exact (ZMod.natCast_zmod_val _).symm)) (hT φ)]

/-- **The local conditions away from `q`.** At a place `B ≠ Ω` of `Ω` at which `q` is a unit,
`2 (aᵉ - 1) Z` vanishes on the elements of the decomposition group fixing `μ_{N m}`, or `y` is a
unit at `B` and `2 (aᵉ - 1) Z` vanishes on those of the inertia group: above `l` the factor
`aᵉ - 1` kills the local values of `Z`, and prime to `l q` this is the hypothesis on `Z` and `y`. -/
private theorem forall_mem_decompositionGroup_smul_apply_eq_zero_or {R : Set (Gal(Ω/ℚ) →₀ O)}
    {Z : Gal(Ω/ℚ) → V} {n : ℕ}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O))
      ((inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal} ∪ cyclotomicKerAbove l ℚ Ω) ∩
        {g | χ N g = 1}) R)
    (hT : ∀ g, l ^ n • Z g = 0) (hNM : N * l ^ n ∣ N * m) {a : ℕ} (ha : a ≡ 1 [MOD N])
    (hal : ¬ l ∣ a) {q : ℕ} {y : Ω}
    (hoff : ∀ B : ValuationSubring Ω, B.valuation (l : Ω) = 1 → B.valuation (q : Ω) = 1 →
      (∀ g ∈ B.decompositionGroup Gal(Ω/ℚ), Z g = 0) ∨ B.valuation y = 1)
    {B : ValuationSubring Ω} (hBt : B ≠ ⊤) (hqB : B.valuation (q : Ω) = 1) :
    (∀ g ∈ B.decompositionGroup Gal(Ω/ℚ), χ (N * m) g = 1 →
        (2 * ((a : O) ^ e - 1)) • Z g = 0) ∨
      ((∀ g ∈ B.inertiaGroup Gal(Ω/ℚ), χ (N * m) g = 1 → (2 * ((a : O) ^ e - 1)) • Z g = 0) ∧
        B.valuation y = 1) := by
  obtain ⟨-, -, hX, -⟩ := mem_cocycleSelmerModule_iff.mp hZ
  rcases ((B.valuation_le_one_iff _).mpr (natCast_mem B l)).lt_or_eq with hl | hl
  · exact Or.inl fun g hg hgM ↦ by
      rw [mul_smul, pow_sub_one_smul_apply_eq_zero hZ hT (fun g h1 h2 ↦ hX g ⟨Or.inr h1, h2⟩) hl
        ha hal hg (localModularCyclotomicCharacter_eq_one_of_dvd hNM hgM), smul_zero]
  refine (hoff B hl hqB).imp (fun hD g hg _ ↦ by rw [hD g hg, smul_zero])
    fun hy1 ↦ ⟨fun g hg hgM ↦ ?_, hy1⟩
  rw [apply_eq_zero_of_mem_inertiaGroup (fun g h1 h2 ↦ hX g ⟨Or.inl h1, h2⟩) hl hBt hg
    (localModularCyclotomicCharacter_eq_one_of_dvd (dvd_mul_right N m) hgM), smul_zero]

/-- **Reciprocity at an auxiliary prime.** Let `Z` be a locally constant cocycle of `Gal(Ω/ℚ)`
for `Υ⁻¹`, `Υ = cycᵉ ψ` (`TauCeti.GaloisRep.cyclotomicPowDirichlet`), vanishing on the elements
fixing `μ_N` of the inertia groups at the places not above `l` and of the local sets
`TauCeti.GaloisRep.cyclotomicKerAbove` above `l`, and killed by `m`. Let `q ≡ 1 mod N m` be a
prime, `φ` an arithmetic Frobenius element at a place `𝔅` of `Ω` above `q`, `a ≡ 1 mod N` prime
to `l`, and `y ∈ Ωˣ` fixed by `Gal(Ω/ℚ(μ_{N m}))` such that at every place `B` of `Ω` prime to
`l q`, either `Z` vanishes on the decomposition group or `y` is a unit. For elements `s u` acting
on `μ_{N m}` by the units `u` mod `N m` and `k u = ord_𝔅 (s u y)`,
`(∑_u k_u uᵉ ψ(u)) · 2 (aᵉ - 1) · Z(φ) = 0`. -/
theorem sum_mul_smul_apply_eq_zero {R : Set (Gal(Ω/ℚ) →₀ O)} {Z : Gal(Ω/ℚ) → V}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O))
      ((inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal} ∪ cyclotomicKerAbove l ℚ Ω) ∩
        {g | χ N g = 1}) R)
    (hm : ∀ g, m • Z g = 0) {q : ℕ} (hq : q.Prime) (hqm : q ≡ 1 [MOD N * m])
    {𝔅 : ValuationSubring Ω} (h𝔅 : 𝔅.valuation (q : Ω) < 1) {φ : Gal(Ω/ℚ)}
    (hφ : 𝔅.IsFrob Gal(Ω/ℚ) q φ) {a : ℕ} (ha : a ≡ 1 [MOD N]) (hal : ¬ l ∣ a) {y : Ω}
    (hy0 : y ≠ 0) (hy : ∀ g : Gal(Ω/ℚ), χ (N * m) g = 1 → g y = y)
    (hoff : ∀ B : ValuationSubring Ω, B.valuation (l : Ω) = 1 → B.valuation (q : Ω) = 1 →
      (∀ g ∈ B.decompositionGroup Gal(Ω/ℚ), Z g = 0) ∨ B.valuation y = 1)
    (s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)) (hs : ∀ u, χ (N * m) (s u) = u) (k : (ZMod (N * m))ˣ → ℤ)
    (hk : ∀ u, 𝔅.valuation (s u y) = 𝔅.valuation (q : Ω) ^ k u) :
    ((∑ u : (ZMod (N * m))ˣ,
      (k u : O) * (((u : ZMod (N * m)).val ^ e : ℕ) * ψ (u : ZMod (N * m)).val)) *
        (2 * ((a : O) ^ e - 1))) • Z φ = 0 := by
  classical
  -- The proof applies the product formula over `L = ℚ(μ_{N m})` to the character
  -- `g ↦ 2 (aᵉ - 1) Z(g)` of `Gal(Ω/L)`, at the places `w u` below `(s u)⁻¹ • 𝔅`.
  obtain ⟨hloc, -, hX, -⟩ := mem_cocycleSelmerModule_iff.mp hZ
  have hXI : ∀ g ∈ inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal}, χ N g = 1 → Z g = 0 :=
    fun g h1 h2 ↦ hX g ⟨Or.inl h1, h2⟩
  -- `Z` takes values in `lⁿ`-torsion, `n = v_l(m)`; for `n = 0` it vanishes
  set n := m.factorization l
  have hT : ∀ g, l ^ n • Z g = 0 :=
    fun g ↦ PadicInt.pow_factorization_smul_eq_zero O (NeZero.ne m) (hm g)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [show Z φ = 0 by simpa [hn] using hT φ, smul_zero]
  have hqM : N * m ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_le).mp hqm.symm
  have hlq : ¬ q ∣ l := fun h ↦ by
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Fact.out).mp h
    have h1 := Nat.dvd_sub (dvd_refl q)
      ((Nat.dvd_of_factorization_pos hn.ne').trans ((dvd_mul_left m N).trans hqM))
    exact hq.not_dvd_one (by rwa [Nat.sub_sub_self hq.one_le] at h1)
  have hNM : N * l ^ n ∣ N * m := Nat.mul_dvd_mul_left N (Nat.ordProj_dvd m l)
  have hfix : ∀ g : Gal(Ω/ℚ), χ (N * m) g = 1 →
      ∀ x, ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O) • Z x = Z x :=
    fun g hg x ↦ inv_cyclotomicPowDirichlet_smul_eq_self
      (localModularCyclotomicCharacter_eq_one_of_dvd hNM hg) (hT x)
  have hadd : ∀ g h : Gal(Ω/ℚ), χ (N * m) g = 1 → Z (g * h) = Z g + Z h :=
    fun g h hg ↦ (apply_mul_of_mem_cocycleSelmerModule hZ g h).trans
      (congrArg (Z g + ·) (hfix g hg h))
  -- the field `L = ℚ(μ)` and the character `χ' = 2 (aᵉ - 1) Z` of `Gal(Ω/L)`
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (N * m)
  set r : (Ω ≃ₐ[ℚ⟮μ⟯] Ω) →* Gal(Ω/ℚ) := AlgEquiv.restrictScalarsHom ℚ
  have hr : ∀ g', χ (N * m) (r g') = 1 :=
    fun g' ↦ localModularCyclotomicCharacter_restrictScalars_eq_one hμ g'
  have hrN : ∀ g', χ N (r g') = 1 :=
    fun g' ↦ localModularCyclotomicCharacter_eq_one_of_dvd (dvd_mul_right N m) (hr g')
  set c : O := 2 * ((a : O) ^ e - 1) with hc
  let χ' : (Ω ≃ₐ[ℚ⟮μ⟯] Ω) →* Multiplicative V :=
    { toFun := fun g' ↦ Multiplicative.ofAdd (c • Z (r g'))
      map_one' := by
        rw [map_one, apply_one_eq_zero_of_mem_cocycleSelmerModule hZ (hfix _ (hr 1)), smul_zero,
          ofAdd_zero]
      map_mul' := fun g h ↦ by rw [map_mul, hadd _ _ (hr g), smul_add, ofAdd_add] }
  have hχ' : ∀ g', χ' g' = 1 ↔ c • Z (r g') = 0 := fun g' ↦ ofAdd_eq_one
  have hφM : χ (N * m) φ = 1 := (localModularCyclotomicCharacter_apply ℚ _ φ).trans
    (ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_decompositionGroup hq h𝔅 hqM _
      hφ.mem_decompositionGroup)
  choose φ' hφ' using fun u ↦ exists_restrictScalars_eq hμ
    ((localModularCyclotomicCharacter_conj ℚ (N * m) φ (s u)⁻¹).trans hφM)
  have hy' : y ∈ ℚ⟮μ⟯ := mem_adjoin_of_forall_apply_eq hμ hy
  have key := sum_zsmul_toAdd_eq_zero hμ hq h𝔅 hs hqm hφ χ'
    ((hloc.comp_continuous (AlgEquiv.continuous_restrictScalarsHom ℚ ℚ⟮μ⟯ Ω)).comp
      fun z ↦ Multiplicative.ofAdd (c • z))
    (fun g σ hσ ↦ (hχ' g).mpr ?_) (fun B hqB g hg ↦ (hχ' g).mpr ?_)
    (y := ⟨y, hy'⟩) (fun h ↦ hy0 (congrArg Subtype.val h)) (fun B hBt hqB ↦ ?_) k hk φ' hφ'
  rotate_left
  · -- complex conjugations have order `2`, and `2` kills `Z` at elements of order `2`
    have hinv : r g * r g = 1 := AlgEquiv.ext fun x ↦ σ.injective <| by
      rw [AlgEquiv.mul_apply, AlgEquiv.one_apply]
      exact (hσ _).trans ((congrArg _ (hσ x)).trans (Complex.conj_conj _))
    rw [hc, mul_comm, mul_smul, two_smul, ← hadd _ _ (hr g), hinv,
      apply_one_eq_zero_of_mem_cocycleSelmerModule hZ (hfix _ (hr g)), smul_zero]
  · -- `χ'` is unramified above `q`, which is prime to `l`
    obtain ⟨v, hv, -, hval⟩ := exists_liesOver_and_valuation_natCast_eq_one_iff hq hqB
    rw [apply_eq_zero_of_mem_inertiaGroup (g := r g) hXI ((hval l).mpr hlq)
      (hv.ne_top_of_ne_bot (FaithfulSMul.algebraMap_injective _ _) v.ne_bot)
      (ValuationSubring.restrictScalars_mem_inertiaGroup hg) (hrN g), smul_zero]
  · -- the other places, through the restriction to `Gal(Ω/ℚ)`
    exact (forall_mem_decompositionGroup_smul_apply_eq_zero_or hZ hT hNM ha hal hoff hBt hqB).imp
      (fun h g hg ↦ (hχ' g).mpr
        (h _ (ValuationSubring.restrictScalars_mem_decompositionGroup hg) (hr g)))
      fun h ↦ ⟨fun g hg ↦ (hχ' g).mpr
        (h.1 _ (ValuationSubring.restrictScalars_mem_inertiaGroup hg) (hr g)), h.2⟩
  -- evaluate: `χ'(φ' u) = c Υ(s u) Z(φ) = c uᵉ ψ(u) Z(φ)`
  have hval : ∀ u, (χ' (φ' u)).toAdd =
      c • ((((u : ZMod (N * m)).val ^ e : ℕ) * ψ (u : ZMod (N * m)).val : O) • Z φ) := fun u ↦ by
    -- `χ'` is by definition `g' ↦ ofAdd (c • Z (r g'))`
    change c • Z ((φ' u).restrictScalars ℚ) = _
    rw [hφ' u, apply_inv_mul_mul_inv_inv_eq_smul hZ hT hNM hφM (hs u)]
  simp only [hval] at key
  rw [Finset.sum_mul, Finset.sum_smul, ← key]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul O, smul_smul, smul_smul]
  congr 1
  ring

end Reciprocity

end TauCeti.GaloisRep
