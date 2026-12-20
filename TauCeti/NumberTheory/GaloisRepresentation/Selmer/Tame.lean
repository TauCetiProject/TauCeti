/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Module
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator

import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cocycle
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Cocycle
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Tame local cocycle length bounds and CM one-sided detection for Selmer modules

Let `E` be a number field, `E^alg = AlgebraicClosure E`, `G_E = Field.absoluteGaloisGroup E`,
`O = integralClosure (𝓞 E) E^alg`, `P` a finite place of `E`, and `Q` a prime ideal of `O` lying
over `P` with associated valuation subring `A_Q = Q.valuationSubringAtPrime E^alg`.

Let `ρ : G_E →* Λ` act on an `O_coeff`-module `V` (with `O_coeff` acting centrally through `Λ`),
where `V` has no `p`-torsion for the residue characteristic `p = ringChar (𝓞 E ⧸ P.asIdeal)` of
`P`. Suppose that on the inertia group `I_Q`, `ρ` is locally trivial near `1` and killed on `m`-th
powers for some `m` prime to `P`. Transporting `D_Q` to the absolute Galois group of the completion
`E_P` via `TauCeti.PadicAlgCl.apply_eq_zero_of_mem_inertiaSubgroup_of_isTameGeneratorAt` and
`TauCeti.PadicAlgCl.length_le_add_length_ker_sub_id`, we obtain:

* `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt`: every locally
  constant `ρ`-cocycle vanishing at a tame generator `γ` at `A_Q` above `P` vanishes on all of
  `I_Q`.
* `TauCeti.GaloisRep.length_map_funLeft_decompositionGroup_le`: the restriction of any
  `O_coeff`-submodule of locally constant `ρ`-cocycles—in particular of
  `TauCeti.cocycleSelmerModule O_coeff V ρ X L`
  (`TauCeti.GaloisRep.length_cocycleSelmerModule_map_funLeft_decompositionGroup_le`)—to the
  decomposition group `D_Q` has length at most
  `Module.length O_coeff V + Module.length O_coeff (LinearMap.ker (ρ γ - 1))` for every `γ ∈ I_Q`.
* `TauCeti.GaloisRep.apply_eq_zero_of_mem_inertiaAbove_singleton`: when `ρ` acts trivially on all
  inertia groups above `v`, vanishing on `I_Q` implies vanishing on `inertiaAbove E E^alg {v}`.
* `TauCeti.GaloisRep.exists_conj_side_detects_cocycleSelmerModule`: for a CM field `E`, a ring
  automorphism `c` of `E^alg` restricting to `complexConj E`, a place `v ∈ {P, P.conjPlace}` where
  `ρ` is unramified, and a prime `Q` over `P` with tame generator `γ`, there are a side `b : Bool`
  and a prime `Q'` over `v` such that vanishing at `idOrConjInv b γ` detects unramifiedness at `v`,
  and further vanishing at `idOrConjInv b φ` for an arithmetic Frobenius `φ` at `Q` detects
  vanishing on `D_{Q'}`.

## Provenance

Adapted from `New.Selmer.cocycle_eq_zero_on_inertia_of_tameGenerator`,
`New.Selmer.length_localCocycles_le`, `New.Selmer.eq_zero_on_inertiaAbove`, and
`New.Selmer.exists_conj_side_detects` in
`src/Lib/ClassField/GaloisCohomology/TameSelmerCocycles.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized here to arbitrary `TauCeti.cocycleSelmerModule`,
arbitrary coefficient modules `V` without `p`-torsion, arbitrary ring automorphisms `c` restricting
to `complexConj E` (without assuming `c` is an involution), and intrinsic tame generators
`ValuationSubring.IsTameGeneratorAt`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField TauCeti groupCohomology
open scoped Topology Pointwise

namespace TauCeti.GaloisRep

section TameLocal

variable {E : Type} [Field E] [NumberField E]
  {Λ V : Type*} [Ring Λ] [AddCommGroup V] [Module Λ V]
  {P : HeightOneSpectrum (𝓞 E)}
  {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver P.asIdeal]

omit [NumberField E] [Ring Λ] [Module Λ V] in
/-- A module killed by `ℓ ^ M` with `(ℓ : 𝓞 E) ∉ P.asIdeal` has no `p`-torsion for
`p = ringChar (𝓞 E ⧸ P.asIdeal)`. -/
theorem eq_zero_of_ringChar_smul_eq_zero_of_pow_smul_eq_zero [Finite (𝓞 E ⧸ P.asIdeal)]
    {ℓ M : ℕ} (hP : (ℓ : 𝓞 E) ∉ P.asIdeal) (hV : ∀ x : V, ℓ ^ M • x = 0) {x : V}
    (hx : ringChar (𝓞 E ⧸ P.asIdeal) • x = 0) : x = 0 := by
  set p := ringChar (𝓞 E ⧸ P.asIdeal)
  have hp : p.Prime := CharP.prime_ringChar (𝓞 E ⧸ P.asIdeal)
  have hndvd : ¬ p ∣ ℓ := fun hdvd ↦ hP <| by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact (ringChar.spec (𝓞 E ⧸ P.asIdeal) ℓ).mpr hdvd
  have hcop : Nat.Coprime p (ℓ ^ M) := (hp.coprime_iff_not_dvd.mpr hndvd).pow_right M
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p (ℓ ^ M) +
      ((ℓ ^ M : ℕ) : ℤ) * Nat.gcdB p (ℓ ^ M) := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  calc x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = ((p : ℤ) * Nat.gcdA p (ℓ ^ M)) • x + (((ℓ ^ M : ℕ) : ℤ) * Nat.gcdB p (ℓ ^ M)) • x := by
          rw [hbez, add_zsmul]
    _ = Nat.gcdA p (ℓ ^ M) • (p • x) + Nat.gcdB p (ℓ ^ M) • (ℓ ^ M • x) := by
          rw [mul_comm (p : ℤ), mul_comm ((ℓ ^ M : ℕ) : ℤ), mul_zsmul, mul_zsmul,
            natCast_zsmul, natCast_zsmul]
    _ = 0 := by rw [hx, hV x, smul_zero, smul_zero, add_zero]

/-- The valuation subring `Q.valuationSubringAtPrime (AlgebraicClosure E)` is centred at
`P.asIdeal` on `𝓞 E` whenever `Q` lies over `P.asIdeal`. -/
private theorem isCenteredAt_valuationSubringAtPrime_of_liesOver (P : HeightOneSpectrum (𝓞 E))
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver P.asIdeal] :
    (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsCenteredAt P.asIdeal where
  algebraMap_mem a := algebraMap_mem_valuationSubring E _
    ⟨algebraMap (𝓞 E) (AlgebraicClosure E) a, isIntegral_algebraMap⟩
  algebraMap_mem_nonunits_iff a := by
    have hQP : Q.under (𝓞 E) = P.asIdeal :=
      ((Ideal.liesOver_iff Q P.asIdeal).mp inferInstance).symm
    have hc : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsCenteredAt Q :=
      Ideal.isCenteredAt_valuationSubringAtPrime
    rw [IsScalarTower.algebraMap_apply (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
      (AlgebraicClosure E), hc.algebraMap_mem_nonunits_iff, ← hQP]
    rfl

/-- The valuation subring `Q.valuationSubringAtPrime (AlgebraicClosure E)` lies over `P` whenever
`Q` lies over `P.asIdeal`. -/
private theorem liesOver_valuationSubringAtPrime (P : HeightOneSpectrum (𝓞 E))
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver P.asIdeal] :
    (Q.valuationSubringAtPrime (AlgebraicClosure E)).LiesOver P :=
  (ValuationSubring.liesOver_iff _).mpr
    (isCenteredAt_valuationSubringAtPrime_of_liesOver P Q).algebraMap_mem_nonunits_iff

/-- An embedding `e : AlgebraicClosure E →+* PadicAlgCl p` whose pullback is `A_Q` and whose
induced prime is `P`, for `p = ringChar (𝓞 E ⧸ P.asIdeal)`. -/
private theorem exists_padicEmbedding_of_liesOver (P : HeightOneSpectrum (𝓞 E))
    (Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver P.asIdeal] :
    letI : Fact (ringChar (𝓞 E ⧸ P.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
    ∃ e : AlgebraicClosure E →+* PadicAlgCl (ringChar (𝓞 E ⧸ P.asIdeal)),
      (PadicAlgCl.integerValuationSubring (ringChar (𝓞 E ⧸ P.asIdeal))).comap e =
        Q.valuationSubringAtPrime (AlgebraicClosure E) ∧
      (e.comp (algebraMap E (AlgebraicClosure E))).padicPrime (ringChar (𝓞 E ⧸ P.asIdeal)) =
        P := by
  have : Fact (ringChar (𝓞 E ⧸ P.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  have hp_mem : (ringChar (𝓞 E ⧸ P.asIdeal) : 𝓞 E) ∈ P.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hL : (Q.valuationSubringAtPrime (AlgebraicClosure E)).LiesOver P :=
    liesOver_valuationSubringAtPrime P Q
  obtain ⟨e, he⟩ := ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq
    (ringChar (𝓞 E ⧸ P.asIdeal)) hp_mem hL
  refine ⟨e, he, ?_⟩
  have hL' : ((PadicAlgCl.integerValuationSubring (ringChar (𝓞 E ⧸ P.asIdeal))).comap e).LiesOver
      ((e.comp (algebraMap E (AlgebraicClosure E))).padicPrime (ringChar (𝓞 E ⧸ P.asIdeal))) :=
    ValuationSubring.liesOver_comap_integerValuationSubring _ e rfl
  rw [he] at hL'
  exact HeightOneSpectrum.ext (Ideal.ext fun a ↦ by
    rw [← (ValuationSubring.liesOver_iff _).mp hL' a, (ValuationSubring.liesOver_iff _).mp hL a])

omit [NumberField E] in
private theorem not_ringChar_dvd_of_notMem {m : ℕ} (hm : (m : 𝓞 E) ∉ P.asIdeal) :
    ¬ ringChar (𝓞 E ⧸ P.asIdeal) ∣ m := fun hdvd ↦
  hm (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact (ringChar.spec _ m).mpr hdvd)

/-- **Global tame generator detection on inertia.** Let `Q` lie over `P`, `p = ringChar (𝓞 E ⧸ P)`,
and let `V` be a `p`-torsion-free `Λ`-module. Assume `ρ : G_E →* Λ` is locally trivial on `I_Q`
near `1` and killed on `m`-th powers of `I_Q` for some `m` prime to `P`. If a locally constant
`ρ`-cocycle `z : G_E → V` vanishes at a tame generator `γ` at `A_Q` above `P`, then `z` vanishes on
all of `I_Q`. -/
theorem apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt
    {ρ : Field.absoluteGaloisGroup E →* Λ}
    (hV : ∀ x : V, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    {m : ℕ} (hm : (m : 𝓞 E) ∉ P.asIdeal)
    (hexp : ∀ i ∈ inertiaGroup E Q, ∀ x : V, ρ (i ^ m) • x = x)
    (hopen : ∀ᶠ g : Field.absoluteGaloisGroup E in 𝓝 1,
      g ∈ inertiaGroup E Q → ∀ x : V, ρ g • x = x)
    {z : Field.absoluteGaloisGroup E → V}
    (hz : ∀ g h, z (g * h) = z g + ρ g • z h) (hlc : IsLocallyConstant z)
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (hzγ : z γ = 0) {g : Field.absoluteGaloisGroup E} (hg : g ∈ inertiaGroup E Q) : z g = 0 := by
  have : Fact (ringChar (𝓞 E ⧸ P.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  obtain ⟨e, he, hve⟩ := exists_padicEmbedding_of_liesOver P Q
  set A := (PadicAlgCl.integerValuationSubring (ringChar (𝓞 E ⧸ P.asIdeal))).comap e
  let : DistribMulAction (A.decompositionSubgroup E) V :=
    DistribMulAction.compHom V (ρ.comp (A.decompositionSubgroup E).subtype)
  have hI_eq : ∀ u : A.decompositionSubgroup E,
      u ∈ A.inertiaSubgroup E ↔ u.val ∈ inertiaGroup E Q := by
    intro u
    rw [inertiaGroup_eq_map_inertiaSubgroup Q, ← he]
    exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨w, hw, hwu⟩ ↦ (Subtype.ext hwu : w = u) ▸ hw⟩
  have hcoc : IsCocycle₁ (z ∘ (A.decompositionSubgroup E).subtype) := fun u w ↦
    (hz u.val w.val).trans (add_comm _ _)
  have hlc' : IsLocallyConstant (z ∘ (A.decompositionSubgroup E).subtype) :=
    hlc.comp_continuous continuous_subtypeVal
  have hexp' : ∀ i ∈ A.inertiaSubgroup E, ∀ x : V, i ^ m • x = x := fun i hi x ↦
    hexp i.val ((hI_eq i).mp hi) x
  have hopen' : ∀ᶠ u : A.decompositionSubgroup E in 𝓝 1,
      u ∈ A.inertiaSubgroup E → ∀ x : V, u • x = x := by
    have hpull := (continuous_subtypeVal.tendsto (1 : A.decompositionSubgroup E)).eventually hopen
    filter_upwards [hpull] with u hu hi x
    exact hu ((hI_eq u).mp hi) x
  have hγ_mem : γ ∈ (A.inertiaSubgroup E).map (A.decompositionSubgroup E).subtype := by
    rw [he]; exact hgen.mem_inertia
  obtain ⟨γd, -, hγeq⟩ := hγ_mem
  obtain ⟨gd, hgI, hgeq⟩ : g ∈ (A.inertiaSubgroup E).map (A.decompositionSubgroup E).subtype := by
    rwa [inertiaGroup_eq_map_inertiaSubgroup Q, ← he] at hg
  have hgen' : A.IsTameGeneratorAt
      ((e.comp (algebraMap E (AlgebraicClosure E))).padicPrime (ringChar (𝓞 E ⧸ P.asIdeal)))
      γd.val := by
    have hγd_eq : (γd : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) = γ := hγeq
    rw [hγd_eq, he, hve]
    exact hgen
  have hzγ' : (z ∘ (A.decompositionSubgroup E).subtype) γd = 0 :=
    (congrArg z hγeq).trans hzγ
  have hres := TauCeti.PadicAlgCl.apply_eq_zero_of_mem_inertiaSubgroup_of_isTameGeneratorAt E e
    hV (not_ringChar_dvd_of_notMem hm) hexp' hopen' hcoc hlc' hgen' hzγ' hgI
  rw [← hgeq]
  exact hres

private theorem length_map_funLeft_subtype_eq {O G V : Type*} [CommRing O] [Group G]
    [AddCommGroup V] [Module O V] {Z : Submodule O (G → V)} {H₁ H₂ : Subgroup G} (h : H₁ = H₂) :
    Module.length O (Z.map (LinearMap.funLeft O V H₁.subtype)) =
      Module.length O (Z.map (LinearMap.funLeft O V H₂.subtype)) := by
  subst h; rfl

/-- **Tame local cocycle length bound.** Let `Q` lie over `P`, `p = ringChar (𝓞 E ⧸ P)`, and let
`O` act centrally on `V` via `Λ`, with `V` `p`-torsion-free. Assume `ρ : G_E →* Λ` is locally
trivial on `I_Q` near `1` and killed on `m`-th powers of `I_Q` for some `m` prime to `P`. Then for
any `O`-submodule `Z ≤ (G_E → V)` of locally constant `ρ`-cocycles and any `γ ∈ I_Q`, the
restriction of `Z` to `D_Q` has length at most
`Module.length O V + Module.length O (LinearMap.ker (ρ γ - 1))`. -/
theorem length_map_funLeft_decompositionGroup_le {O : Type*} [CommRing O] [Algebra O Λ]
    [Module O V] [IsScalarTower O Λ V] {ρ : Field.absoluteGaloisGroup E →* Λ}
    (hV : ∀ x : V, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    {m : ℕ} (hm : (m : 𝓞 E) ∉ P.asIdeal)
    (hexp : ∀ i ∈ inertiaGroup E Q, ∀ x : V, ρ (i ^ m) • x = x)
    (hopen : ∀ᶠ g : Field.absoluteGaloisGroup E in 𝓝 1,
      g ∈ inertiaGroup E Q → ∀ x : V, ρ g • x = x)
    {Z : Submodule O (Field.absoluteGaloisGroup E → V)}
    (hZ : ∀ z ∈ Z, (∀ g h, z (g * h) = z g + ρ g • z h) ∧ IsLocallyConstant z)
    {γ : Field.absoluteGaloisGroup E} (hγ : γ ∈ inertiaGroup E Q) :
    Module.length O (Z.map (LinearMap.funLeft O V (decompositionGroup E Q).subtype)) ≤
      Module.length O V +
        Module.length O (LinearMap.ker (DistribSMul.toLinearMap O V (ρ γ) - LinearMap.id)) := by
  have : Fact (ringChar (𝓞 E ⧸ P.asIdeal)).Prime := ⟨CharP.prime_ringChar _⟩
  obtain ⟨e, he, -⟩ := exists_padicEmbedding_of_liesOver P Q
  set A := (PadicAlgCl.integerValuationSubring (ringChar (𝓞 E ⧸ P.asIdeal))).comap e
  have hD : decompositionGroup E Q = A.decompositionSubgroup E := by
    rw [decompositionGroup_eq_decompositionSubgroup Q, he]
  let : DistribMulAction (A.decompositionSubgroup E) V :=
    DistribMulAction.compHom V (ρ.comp (A.decompositionSubgroup E).subtype)
  have : SMulCommClass (A.decompositionSubgroup E) O V :=
    ⟨fun u r x ↦ by
      have h1 : u • (r • x) = ρ u.val • (r • x) := rfl
      have h2 : r • (u • x) = r • (ρ u.val • x) := rfl
      rw [h1, h2, ← algebraMap_smul Λ r x, ← algebraMap_smul Λ r (ρ u.val • x),
        smul_smul, smul_smul, Algebra.commutes]⟩
  have hI_eq : ∀ u : A.decompositionSubgroup E,
      u ∈ A.inertiaSubgroup E ↔ u.val ∈ inertiaGroup E Q := by
    intro u
    rw [inertiaGroup_eq_map_inertiaSubgroup Q, ← he]
    exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨w, hw, hwu⟩ ↦ (Subtype.ext hwu : w = u) ▸ hw⟩
  have hexp' : ∀ i ∈ A.inertiaSubgroup E, ∀ x : V, i ^ m • x = x := fun i hi x ↦
    hexp i.val ((hI_eq i).mp hi) x
  have hopen' : ∀ᶠ u : A.decompositionSubgroup E in 𝓝 1,
      u ∈ A.inertiaSubgroup E → ∀ x : V, u • x = x := by
    have hpull := (continuous_subtypeVal.tendsto (1 : A.decompositionSubgroup E)).eventually hopen
    filter_upwards [hpull] with u hu hi x
    exact hu ((hI_eq u).mp hi) x
  obtain ⟨γd, hγI, hγeq⟩ : γ ∈ (A.inertiaSubgroup E).map (A.decompositionSubgroup E).subtype := by
    rwa [inertiaGroup_eq_map_inertiaSubgroup Q, ← he] at hγ
  let Z' : Submodule O (A.decompositionSubgroup E → V) :=
    Z.map (LinearMap.funLeft O V (A.decompositionSubgroup E).subtype)
  have hZ' : ∀ c ∈ Z', IsCocycle₁ c ∧ IsLocallyConstant c := by
    rintro _ ⟨z, hzZ, rfl⟩
    obtain ⟨hcoc, hlc⟩ := hZ z hzZ
    exact ⟨fun u w ↦ (hcoc u.val w.val).trans (add_comm _ _),
      hlc.comp_continuous continuous_subtypeVal⟩
  have hker : LinearMap.ker (DistribSMul.toLinearMap O V γd - LinearMap.id) =
      LinearMap.ker (DistribSMul.toLinearMap O V (ρ γ) - LinearMap.id) := by
    have hρeq : (DistribSMul.toLinearMap O V γd : V →ₗ[O] V) =
        DistribSMul.toLinearMap O V (ρ γ) := by
      ext x
      exact congrArg (fun g ↦ ρ g • x) hγeq
    rw [hρeq]
  rw [length_map_funLeft_subtype_eq hD, ← hker]
  exact TauCeti.PadicAlgCl.length_le_add_length_ker_sub_id E e hV
    (not_ringChar_dvd_of_notMem hm) hexp' hopen' hZ' hγI

/-- **Tame local length bound for a cocycle Selmer module.** The restriction of
`cocycleSelmerModule O V ρ X L` to `D_Q` has length at most
`Module.length O V + Module.length O (LinearMap.ker (ρ γ - 1))` for every `γ ∈ I_Q`. -/
theorem length_cocycleSelmerModule_map_funLeft_decompositionGroup_le {O : Type*} [CommRing O]
    [Algebra O Λ] [Module O V] [IsScalarTower O Λ V] {ρ : Field.absoluteGaloisGroup E →* Λ}
    {X : Set (Field.absoluteGaloisGroup E)} {L : Set (Field.absoluteGaloisGroup E →₀ Λ)}
    (hV : ∀ x : V, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    {m : ℕ} (hm : (m : 𝓞 E) ∉ P.asIdeal)
    (hexp : ∀ i ∈ inertiaGroup E Q, ∀ x : V, ρ (i ^ m) • x = x)
    (hopen : ∀ᶠ g : Field.absoluteGaloisGroup E in 𝓝 1,
      g ∈ inertiaGroup E Q → ∀ x : V, ρ g • x = x)
    {γ : Field.absoluteGaloisGroup E} (hγ : γ ∈ inertiaGroup E Q) :
    Module.length O ((cocycleSelmerModule O V ρ X L).map
        (LinearMap.funLeft O V (decompositionGroup E Q).subtype)) ≤
      Module.length O V +
        Module.length O (LinearMap.ker (DistribSMul.toLinearMap O V (ρ γ) - LinearMap.id)) :=
  length_map_funLeft_decompositionGroup_le hV hm hexp hopen
    (fun _ hz ↦ ⟨apply_mul_of_mem_cocycleSelmerModule hz,
      isLocallyConstant_of_mem_cocycleSelmerModule hz⟩) hγ

/-- **Vanishing on one inertia group above `P` implies vanishing on `inertiaAbove {P}`.** If `Q`
lies over `P` and `ρ` acts trivially on all inertia groups above `P`, then every `ρ`-cocycle
vanishing on `I_Q` vanishes on `inertiaAbove E (AlgebraicClosure E) {P}`. -/
theorem apply_eq_zero_of_mem_inertiaAbove_singleton
    {ρ : Field.absoluteGaloisGroup E →* Λ}
    (hρ : ∀ g ∈ inertiaAbove E (AlgebraicClosure E) {P}, ∀ x : V, ρ g • x = x)
    {z : Field.absoluteGaloisGroup E → V} (hz : ∀ g h, z (g * h) = z g + ρ g • z h)
    (hzI : ∀ g ∈ inertiaGroup E Q, z g = 0)
    {g : Field.absoluteGaloisGroup E} (hg : g ∈ inertiaAbove E (AlgebraicClosure E) {P}) :
    z g = 0 := by
  obtain ⟨v, hv, A, hA, hgA⟩ := mem_inertiaAbove_iff.mp hg
  rw [Set.mem_singleton_iff] at hv
  subst hv
  let Q' := (valuationSubringEquivPrimeSpectrum E A).asIdeal
  have hQ'prime : Q'.IsPrime := (valuationSubringEquivPrimeSpectrum E A).isPrime
  have hAQ' : A = Q'.valuationSubringAtPrime (AlgebraicClosure E) := by
    have hsym := ((valuationSubringEquivPrimeSpectrum E).symm_apply_apply A).symm
    rwa [valuationSubringEquivPrimeSpectrum_symm_apply] at hsym
  have hQ'under : Q'.under (𝓞 E) = v.asIdeal := by
    ext a
    change algebraMap (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E)) a ∈ Q' ↔ a ∈ v.asIdeal
    rw [← (Ideal.isCenteredAt_valuationSubringAtPrime (L := AlgebraicClosure E) (P := Q')
      ).algebraMap_mem_nonunits_iff, ← hAQ', ← IsScalarTower.algebraMap_apply (𝓞 E)
        (integralClosure (𝓞 E) (AlgebraicClosure E)) (AlgebraicClosure E),
      hA.algebraMap_mem_nonunits_iff]
  have hQQ' : Q.under (𝓞 E) = Q'.under (𝓞 E) :=
    ((Ideal.liesOver_iff Q v.asIdeal).mp inferInstance).symm.trans hQ'under.symm
  have hgQ' : g ∈ inertiaGroup E Q' := by
    rwa [inertiaGroup_eq_map_inertiaSubgroup Q', ← hAQ']
  let : MulAction (Field.absoluteGaloisGroup E) V := MulAction.compHom V ρ
  have hcoc : IsCocycle₁ z := fun a b ↦ by rw [hz, add_comm]; rfl
  have htriv : ∀ u ∈ inertiaGroup E Q', ∀ x : V, u • x = x := fun u hu x ↦ by
    rw [inertiaGroup_eq_map_inertiaSubgroup Q', ← hAQ'] at hu
    exact hρ u (map_inertiaSubgroup_subset_inertiaAbove rfl hA hu) x
  exact hcoc.apply_eq_zero_of_mem_inertiaGroup_of_under_eq hQQ' hzI htriv hgQ'

end TameLocal

section Conjugation

variable {E : Type} [Field E] [NumberField E]

/-- A ring automorphism `c` of `E^alg` restricts to a ring automorphism of the integral closure of
`𝓞 E` in `E^alg`. -/
def integralClosureRingEquiv (c : AlgebraicClosure E ≃+* AlgebraicClosure E) :
    integralClosure (𝓞 E) (AlgebraicClosure E) ≃+*
      integralClosure (𝓞 E) (AlgebraicClosure E) :=
  { toFun x :=
      ⟨c x.val, ((isIntegral_trans (R := ℤ) _ x.property).map c.toRingHom.toIntAlgHom).tower_top⟩
    invFun x :=
      ⟨c.symm x.val,
        ((isIntegral_trans (R := ℤ) _ x.property).map c.symm.toRingHom.toIntAlgHom).tower_top⟩
    left_inv x := Subtype.ext (c.symm_apply_apply x.val)
    right_inv x := Subtype.ext (c.apply_symm_apply x.val)
    map_mul' _ _ := Subtype.ext (map_mul c _ _)
    map_add' _ _ := Subtype.ext (map_add c _ _) }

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
    change c (algebraMap E (AlgebraicClosure E) (b : E)) =
      algebraMap E (AlgebraicClosure E) ((RingOfIntegers.mapRingEquiv τ b : 𝓞 E) : E)
    rw [hc]
    simp
  ext a
  rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective cO.toRingHom cO.surjective,
    Ideal.mem_map_iff_of_surjective (RingOfIntegers.mapRingEquiv τ : 𝓞 E →+* 𝓞 E)
      (RingOfIntegers.mapRingEquiv τ).surjective]
  constructor
  · rintro ⟨x, hxQ, hxa⟩
    refine ⟨(RingOfIntegers.mapRingEquiv τ).symm a, ?_,
      (RingOfIntegers.mapRingEquiv τ).apply_symm_apply a⟩
    have hxeq : x = algebraMap (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
        ((RingOfIntegers.mapRingEquiv τ).symm a) :=
      cO.injective (by rw [hc_int, RingEquiv.apply_symm_apply]; exact hxa)
    rw [Ideal.mem_comap, ← hxeq]
    exact hxQ
  · rintro ⟨b, hbP, rfl⟩
    exact ⟨algebraMap (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E)) b, hbP, hc_int b⟩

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
    exact (τ.semiconj_algAutCongr c hc φe x.val).symm
  rw [hcard]
  have hmem : cO (MulSemiringAction.toAlgHom (𝓞 E) (integralClosure (𝓞 E) (AlgebraicClosure E))
      φe x - x ^ Nat.card (𝓞 E ⧸ Q.under (𝓞 E))) ∈ Q' :=
    Ideal.mem_map_of_mem cO.toRingHom (hφ x)
  rw [map_sub, map_pow, ← hsmul] at hmem
  exact hmem

/-- Detection at a single place `w`: vanishing on a tame generator `γ'` kills all of
`inertiaAbove {w}`, and vanishing on an arithmetic Frobenius `φ'` then kills
`decompositionGroup`. -/
private theorem detects_at_place {Λ V : Type*} [Ring Λ] [AddCommGroup V] [Module Λ V]
    {w : HeightOneSpectrum (𝓞 E)}
    {Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q'.IsPrime] [Q'.LiesOver w.asIdeal]
    {γ' : Field.absoluteGaloisGroup E}
    (hgen' : (Q'.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt w γ')
    (hVw : ∀ x : V, ringChar (𝓞 E ⧸ w.asIdeal) • x = 0 → x = 0)
    {ρ : Field.absoluteGaloisGroup E →* Λ}
    (hρw : ∀ g ∈ inertiaAbove E (AlgebraicClosure E) {w}, ∀ x : V, ρ g • x = x)
    {z : Field.absoluteGaloisGroup E → V} (hlc : IsLocallyConstant z)
    (hcoc : ∀ g h, z (g * h) = z g + ρ g • z h) (hγ'0 : z γ' = 0) :
    (∀ g ∈ inertiaAbove E (AlgebraicClosure E) {w}, z g = 0) ∧
    ∀ φ' : Field.absoluteGaloisGroup E, IsArithFrobAtIntegralPrime φ' Q' → z φ' = 0 →
      ∀ g ∈ decompositionGroup E Q', z g = 0 := by
  have h1 : ((1 : ℕ) : 𝓞 E) ∉ w.asIdeal := fun h ↦
    w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal (Nat.cast_one (R := 𝓞 E) ▸ h) isUnit_one)
  have htriv : ∀ g ∈ inertiaGroup E Q', ∀ x : V, ρ g • x = x := fun g hg x ↦ by
    rw [inertiaGroup_eq_map_inertiaSubgroup Q'] at hg
    exact hρw g (map_inertiaSubgroup_subset_inertiaAbove rfl
      (isCenteredAt_valuationSubringAtPrime_of_liesOver w Q') hg) x
  have hI : ∀ g ∈ inertiaGroup E Q', z g = 0 := fun g hg ↦
    apply_eq_zero_of_mem_inertiaGroup_of_isTameGeneratorAt hVw h1
      (fun i hi x ↦ by simpa using htriv i hi x) (.of_forall htriv) hcoc hlc hgen' hγ'0 hg
  refine ⟨fun g hg ↦ apply_eq_zero_of_mem_inertiaAbove_singleton hρw hcoc hI hg,
    fun φ' hφ' hφ'0 g hg ↦ ?_⟩
  let : MulAction (Field.absoluteGaloisGroup E) V := MulAction.compHom V ρ
  have hcoc' : IsCocycle₁ z := fun a b ↦ by rw [hcoc, add_comm]; rfl
  exact hcoc'.apply_eq_zero_of_mem_decompositionGroup_of_isLocallyConstant hlc hφ' hI hφ'0 hg

/-- **One-sided CM conjugation detection for cocycle Selmer modules.** Let `E` be a CM field, `c` a
ring automorphism of `E^alg` restricting to `complexConj E`, `P` a finite place of `E`, `Q` a prime
over `P` with tame generator `γ` at `A_Q` above `P`, and `v ∈ {P, P.conjPlace}`. Let `V` be a
`ringChar (𝓞 E ⧸ P.asIdeal)`-torsion-free `Λ`-module and `ρ : G_E →* Λ` trivial on all inertia
groups above `v`. Write `idOrConjInv b g` for `g` (when `b = true`) or `(g^c)⁻¹` (when `b = false`),
where `g^c = (complexConj E).toRingEquiv.algAutCongr c hc g`.

Then there exist a side `b : Bool` and a prime `Q'` over `v` such that every cocycle `z` in
`cocycleSelmerModule O V ρ (inertiaAbove E E^alg Sᶜ) L` vanishing at `idOrConjInv b γ` vanishes on
all of `inertiaAbove E E^alg {v}`, and if moreover `z (idOrConjInv b φ) = 0` for an arithmetic
Frobenius `φ` at `Q`, then `z` vanishes on `decompositionGroup E Q'`. -/
theorem exists_conj_side_detects_cocycleSelmerModule [IsCMField E]
    {O Λ V : Type*} [CommRing O] [Ring Λ] [Algebra O Λ] [AddCommGroup V] [Module Λ V]
    [Module O V] [IsScalarTower O Λ V]
    (c : AlgebraicClosure E ≃+* AlgebraicClosure E)
    (hc : ∀ x, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    {P v : HeightOneSpectrum (𝓞 E)}
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver P.asIdeal]
    {γ : Field.absoluteGaloisGroup E}
    (hgen : (Q.valuationSubringAtPrime (AlgebraicClosure E)).IsTameGeneratorAt P γ)
    (hV : ∀ x : V, ringChar (𝓞 E ⧸ P.asIdeal) • x = 0 → x = 0)
    {ρ : Field.absoluteGaloisGroup E →* Λ}
    (hρ : ∀ g ∈ inertiaAbove E (AlgebraicClosure E) {v}, ∀ x : V, ρ g • x = x)
    (hv : v = P ∨ v = P.conjPlace) :
    ∃ (b : Bool) (Q' : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)))
      (_ : Q'.IsPrime), Q'.LiesOver v.asIdeal ∧
      ∀ {S : Set (HeightOneSpectrum (𝓞 E))} {L : Set (Field.absoluteGaloisGroup E →₀ Λ)}
        {z : Field.absoluteGaloisGroup E → V},
        z ∈ cocycleSelmerModule O V ρ (inertiaAbove E (AlgebraicClosure E) Sᶜ) L →
        z (if b then γ else ((complexConj E).toRingEquiv.algAutCongr c hc γ)⁻¹) = 0 →
        (∀ g ∈ inertiaAbove E (AlgebraicClosure E) {v}, z g = 0) ∧
        ∀ φ : Field.absoluteGaloisGroup E, IsArithFrobAtIntegralPrime φ Q →
          z (if b then φ else ((complexConj E).toRingEquiv.algAutCongr c hc φ)⁻¹) = 0 →
          ∀ g ∈ decompositionGroup E Q', z g = 0 := by
  have hinv_zero {z : Field.absoluteGaloisGroup E → V}
      (hz : ∀ g h, z (g * h) = z g + ρ g • z h) {g : Field.absoluteGaloisGroup E}
      (hg : z g⁻¹ = 0) : z g = 0 := by
    have h1 : z 1 = 0 := by simpa using hz 1 1
    have hmul := hz g g⁻¹
    rw [mul_inv_cancel, h1, hg, smul_zero, add_zero] at hmul
    exact hmul.symm
  rcases hv with rfl | rfl
  · refine ⟨true, Q, inferInstance, inferInstance, fun {S L z} hz hγ0 ↦ ?_⟩
    obtain ⟨hlc, hcoc, -, -⟩ := mem_cocycleSelmerModule_iff.mp hz
    exact detects_at_place hgen hV hρ hlc hcoc hγ0
  · set cO := integralClosureRingEquiv c
    set Q' := Q.map cO.toRingHom
    have hQ'prime : Q'.IsPrime := Ideal.map_isPrime_of_equiv cO
    have hQ'under : Q'.under (𝓞 E) = P.conjPlace.asIdeal := by
      have hQP : Q.under (𝓞 E) = P.asIdeal :=
        ((Ideal.liesOver_iff Q P.asIdeal).mp inferInstance).symm
      rw [under_map_integralClosureRingEquiv (τ := (complexConj E).toRingEquiv) hc Q, hQP,
        ← HeightOneSpectrum.asIdeal_equivOfRingEquiv,
        HeightOneSpectrum.coe_equivOfRingEquiv_complexConj]
    have hQ'over : Q'.LiesOver P.conjPlace.asIdeal :=
      (Ideal.liesOver_iff Q' P.conjPlace.asIdeal).mpr hQ'under.symm
    have hAQ' : Q'.valuationSubringAtPrime (AlgebraicClosure E) =
        c • Q.valuationSubringAtPrime (AlgebraicClosure E) :=
      (Ideal.isCenteredAt_valuationSubringAtPrime.ringEquiv_smul (c := c) (τ := cO)
        (fun _ ↦ rfl)).eq_valuationSubringAtPrime.symm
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
    have hV' : ∀ x : V, ringChar (𝓞 E ⧸ P.conjPlace.asIdeal) • x = 0 → x = 0 := by
      rw [hrc]; exact hV
    refine ⟨false, Q', hQ'prime, hQ'over, fun {S L z} hz hγ0 ↦ ?_⟩
    obtain ⟨hlc, hcoc, -, -⟩ := mem_cocycleSelmerModule_iff.mp hz
    have ⟨hI, hD⟩ := detects_at_place hgen' hV' hρ hlc hcoc (hinv_zero hcoc hγ0)
    exact ⟨hI, fun φ hφ hφ0 g hg ↦ hD _ (hφ.algAutCongr hc) (hinv_zero hcoc hφ0) g hg⟩

end Conjugation

end TauCeti.GaloisRep
