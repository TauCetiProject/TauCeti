/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Cohomology
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.AdicCompletion
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Frobenius
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator.Basic

import TauCeti.Algebra.Group.Pow
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.NumberTheory.LocalField.Teichmuller
import TauCeti.NumberTheory.LocalField.WildInertia.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.ResidueField
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.RootsOfUnity.TateModule
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Tame inertia and tame generators at `p`-adic places of `Ω`

Let `K` be a number field, `Ω` a normal algebraically closed extension of `K`,
`e : Ω →+* PadicAlgCl p` an embedding, `v` the finite place of `K` induced by `e`,
`K_v = v.adicCompletion K`, and `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` the place of `Ω` induced by `e`. The
topological group isomorphism
`j = TauCeti.PadicAlgCl.absoluteGaloisGroupEquivDecompositionSubgroup K e : G_{K_v} ≃ₜ* D_A`
identifies the absolute Galois group of `K_v` with the decomposition group `D_A ≤ Gal(Ω/K)`.

This file shows that `j` matches the local inertia subgroup `inertiaSubgroup K_v` with the global
inertia subgroup `A.inertiaSubgroup K`
(`TauCeti.PadicAlgCl.mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem`)
giving the isomorphism `TauCeti.PadicAlgCl.inertiaSubgroupEquiv K e : I_{K_v} ≃* I_A`,
computes the Kummer character of `K_v` at the image of an element of `K` as `s(z)/z` in `Ω`
(`TauCeti.PadicAlgCl.algebraicClosureEquiv_coe_inertiaKummerCharacter_apply`), reads the tame
character of `K_v` in `Ω` through roots of a uniformiser of `K`
(`TauCeti.PadicAlgCl.algebraicClosureEquiv_coe_proj_inertiaTameCharacter_apply`,
`TauCeti.PadicAlgCl.isPrimitiveRoot_proj_inertiaTameCharacter_iff`), and transports
any global tame generator `γ` (`ValuationSubring.IsTameGeneratorAt A v γ`) to an element of
`inertiaSubgroup K_v` whose tame character topologically generates `ℤ̂^{(p')}(1)` via
`exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top_of_isTameGeneratorAt`.

Combining this with `TauCeti.TameCohomology` yields
`TauCeti.PadicAlgCl.apply_eq_zero_of_mem_inertiaSubgroup_of_isTameGeneratorAt`: a locally constant
`1`-cocycle on `D_A` with `p`-torsion-free coefficients whose inertia action has open point
stabilizers and is killed on `m`-th powers (`m` prime to `p`) vanishes on `I_A` once it vanishes
at a tame generator.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §2 (tame and wild inertia).
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, (7.5.2)–(7.5.3).
-/

public section

noncomputable section

open IsDedekindDomain NumberField PadicAlgCl TauCeti TauCeti.ContCohomology
open groupCohomology ValuationSubring
open scoped Topology ValuativeRel

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

section Polymorphic

variable {p : ℕ} [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- **Inertia compatibility between `G_{K_v}` and `D_A`.** An element `τ ∈ G_{K_v}` lies in the
local inertia subgroup `inertiaSubgroup K_v` if and only if its image under
`absoluteGaloisGroupEquivDecompositionSubgroup K e` lies in `A.inertiaSubgroup K`. -/
theorem mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem
    (τ : Field.absoluteGaloisGroup Kᵥ) :
    τ ∈ inertiaSubgroup Kᵥ ↔
      absoluteGaloisGroupEquivDecompositionSubgroup K e τ ∈
        ((integerValuationSubring p).comap e).inertiaSubgroup K := by
  have := (algebraicClosureEquiv K e).symm.isAlgebraic
  have : Algebra.IsAlgebraic ℚ_[p] Kᵥ := .tower_bot ℚ_[p] Kᵥ (AlgebraicClosure Kᵥ)
  have := TauCeti.charP_residueField Kᵥ p
  rw [← decompositionSubgroupEquiv_mem_inertiaGroup_iff K e,
    coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup]
  set ι : AlgebraicClosure Kᵥ ≃ₐ[ℚ_[p]] PadicAlgCl p := algebraicClosureEquiv K e
  let τe : AlgebraicClosure Kᵥ ≃ₐ[Kᵥ] AlgebraicClosure Kᵥ := τ
  have hσ_apply (x : AlgebraicClosure Kᵥ) :
      ((ι.restrictScalarsAutCongr Kᵥ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (ι x) =
        ι (τe x) := by
    simpa [ι, τe] using AlgEquiv.restrictScalarsAutCongr_apply_apply Kᵥ ι τ (ι x)
  have hq : Nat.card 𝓀[Kᵥ] = p ^ inertiaDegree ℚ_[p] Kᵥ :=
    natCard_residueField_eq_pow_inertiaDegree p Kᵥ
  have hf0 : inertiaDegree ℚ_[p] Kᵥ ≠ 0 := (inertiaDegree_pos (K := ℚ_[p]) (L := Kᵥ)).ne'
  rw [ValuationSubring.mem_inertiaGroup_iff]
  constructor
  · intro hτ
    refine isFrob_of_smul_rootOfUnity hf0 one_ne_zero fun m ζ hm hζ ↦ ?_
    have hpow : (ι.symm ζ) ^ Nat.card 𝓀[Kᵥ] ^ m = ι.symm ζ :=
      hq ▸ TauCeti.pow_eq_self_of_pow_sub_one_eq_one
        (pow_ne_zero _ (pow_ne_zero _ hp.out.ne_zero)) (by rw [← map_pow, hζ, map_one])
    have hfix : τe (ι.symm ζ) = ι.symm ζ :=
      (mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hτ) (ι.symm ζ) m hm hpow
    have hσζ : ((ι.restrictScalarsAutCongr Kᵥ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ζ = ζ := by
      simpa [hfix] using hσ_apply (ι.symm ζ)
    simpa [AlgEquiv.smul_def, pow_one] using hσζ
  · intro hσ
    rw [PadicAlgCl.isFrob_iff] at hσ
    rw [mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]
    intro x f hf hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact map_zero τe
    · set n := Nat.card 𝓀[Kᵥ] ^ f - 1
      have hpos : 1 ≤ Nat.card 𝓀[Kᵥ] ^ f := Nat.one_le_pow _ _ Nat.card_pos
      have hxn : x ^ n = 1 :=
        mul_right_cancel₀ hx0 (by rw [one_mul, ← pow_succ, Nat.sub_add_cancel hpos, hx])
      have hζn : (ι x) ^ n = 1 := by rw [← map_pow, hxn, map_one]
      have hηn : (ι (τe x)) ^ n = 1 := by rw [← map_pow, ← map_pow, hxn, map_one, map_one]
      have hndvd : ¬ p ∣ n := by
        simpa [n, ringChar.eq 𝓀[Kᵥ] p] using
          IsLocalRing.isUnit_natCast_iff_not_dvd.mp
            (TauCeti.isUnit_natCast_natCard_pow_sub_one Kᵥ hf)
      have hn0 : n ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero p)
      have hζ_norm : ‖ι x‖ ≤ 1 :=
        ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).mp (by rw [← norm_pow, hζn, norm_one])).le
      have hsub : ‖ι (τe x) - ι x‖ < 1 := by
        simpa [AlgEquiv.smul_def, pow_one, hσ_apply] using hσ (ι x) hζ_norm
      exact ι.injective (eq_of_pow_eq_one_of_norm_sub_lt_one hndvd hηn hζn hsub)

/-- **Inertia of `K_v` is inertia at `A`.** The isomorphism
`absoluteGaloisGroupEquivDecompositionSubgroup K e : G_{K_v} ≃* D_A` restricts to an isomorphism
`I_{K_v} ≃* I_A` between the inertia subgroup of `K_v` and the inertia group of `A`. -/
def inertiaSubgroupEquiv :
    inertiaSubgroup Kᵥ ≃* ((integerValuationSubring p).comap e).inertiaSubgroup K where
  toEquiv := (absoluteGaloisGroupEquivDecompositionSubgroup K e).toEquiv.subtypeEquiv
    (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e)
  map_mul' _ _ := Subtype.ext (map_mul (absoluteGaloisGroupEquivDecompositionSubgroup K e) _ _)

/-- `inertiaSubgroupEquiv K e` acts as `absoluteGaloisGroupEquivDecompositionSubgroup K e`. -/
@[simp]
theorem coe_inertiaSubgroupEquiv_apply (τ : inertiaSubgroup Kᵥ) :
    (inertiaSubgroupEquiv K e τ : ((integerValuationSubring p).comap e).decompositionSubgroup K) =
      absoluteGaloisGroupEquivDecompositionSubgroup K e τ :=
  (rfl)

/-- The inverse of `inertiaSubgroupEquiv K e` is the inverse of
`absoluteGaloisGroupEquivDecompositionSubgroup K e` on elements. -/
@[simp]
theorem coe_inertiaSubgroupEquiv_symm_apply
    (s : ((integerValuationSubring p).comap e).inertiaSubgroup K) :
    ((inertiaSubgroupEquiv K e).symm s : Field.absoluteGaloisGroup Kᵥ) =
      (absoluteGaloisGroupEquivDecompositionSubgroup K e).symm s :=
  (rfl)

/-- **The local Kummer character in terms of `Ω`.** Let `a ∈ K_vˣ` be the image of `b ∈ K`, and
`z ∈ Ω` with `z ^ m = b`. For `τ` in the inertia group of `K_v`, the isomorphism
`algebraicClosureEquiv K e` carries the value at `τ` of the Kummer character of `a` to `e (s(z)/z)`,
where `s ∈ D_A` is the image of `τ`. -/
theorem algebraicClosureEquiv_coe_inertiaKummerCharacter_apply {m : ℕ}
    (hm : m.Coprime (ringChar 𝓀[Kᵥ])) {a : (Kᵥ)ˣ} {b : K} (hab : (a : Kᵥ) = algebraMap K Kᵥ b)
    {z : Ω} (hz : z ^ m = algebraMap K Ω b) {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : τ ∈ inertiaSubgroup Kᵥ) :
    algebraicClosureEquiv K e ((inertiaKummerCharacter Kᵥ m hm a ⟨τ, hτ⟩ :
        (AlgebraicClosure Kᵥ)ˣ) : AlgebraicClosure Kᵥ) =
      e ((absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) z / z) := by
  have hα : ((algebraicClosureEquiv K e).symm (e z)) ^ m =
      algebraMap Kᵥ (AlgebraicClosure Kᵥ) a := by
    apply (algebraicClosureEquiv K e).injective
    rw [map_pow, AlgEquiv.apply_symm_apply, ← map_pow, hz, hab, algebraicClosureEquiv_algebraMap]
    exact ((e.comp (algebraMap K Ω)).adicCompletionAlgHom_algebraMap p b).symm
  -- `Field.absoluteGaloisGroup Kᵥ` is a `def`, so `τ` acts on `AlgebraicClosure Kᵥ` only once it is
  -- seen as an element of `Gal(AlgebraicClosure Kᵥ/Kᵥ)`, the type the lemmas below are stated for.
  let τ' : Gal(AlgebraicClosure Kᵥ/Kᵥ) := τ
  rw [coe_inertiaKummerCharacter_apply (σ := τ') hτ hα, map_div₀, AlgEquiv.apply_symm_apply,
    map_div₀]
  exact congrArg (· / e z) (apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τ' z).symm

/-- **The tame character of `K_v` in terms of `Ω`.** Let `ϖ ∈ K` be a uniformiser at `v` and `y ∈ Ω`
with `y ^ m = ϖ`, for `m` prime to the residue characteristic. For `τ` in the inertia group of
`K_v`, the isomorphism `algebraicClosureEquiv K e` carries the level-`m` component of the tame
character of `τ` to `e (s(y)/y)`, where `s ∈ D_A` is the image of `τ`. -/
theorem algebraicClosureEquiv_coe_proj_inertiaTameCharacter_apply
    (m : {m : ℕ // m ≠ 0 ∧ m.Coprime (ringChar 𝓀[Kᵥ])}) {ϖ : K}
    (hϖ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K ϖ = WithZero.exp (-1))
    {y : Ω} (hy : y ^ (m : ℕ) = algebraMap K Ω ϖ) {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : τ ∈ inertiaSubgroup Kᵥ) :
    algebraicClosureEquiv K e ((PrimeToPTateModule.proj m (inertiaTameCharacter Kᵥ ⟨τ, hτ⟩) :
        (AlgebraicClosure Kᵥ)ˣ) : AlgebraicClosure Kᵥ) =
      e ((absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) y / y) := by
  obtain ⟨πu, hπu_eq, hπu⟩ :=
    ((e.comp (algebraMap K Ω)).padicPrime p).exists_isUniformizer_coe_eq_algebraMap hϖ
  rw [inertiaTameCharacter_eq_tameKummerCharacter hπu, proj_tameKummerCharacter_apply,
    algebraicClosureEquiv_coe_inertiaKummerCharacter_apply K e m.property.2 hπu_eq hy hτ]

/-- For `ϖ`, `y`, `m` and `τ` as in `algebraicClosureEquiv_coe_proj_inertiaTameCharacter_apply`, the
level-`m` component of the tame character of `τ` is a primitive `m`-th root of unity if and only if
`s(y)/y` is, where `s ∈ D_A` is the image of `τ`. -/
theorem isPrimitiveRoot_proj_inertiaTameCharacter_iff
    (m : {m : ℕ // m ≠ 0 ∧ m.Coprime (ringChar 𝓀[Kᵥ])}) {ϖ : K}
    (hϖ : ((e.comp (algebraMap K Ω)).padicPrime p).valuation K ϖ = WithZero.exp (-1))
    {y : Ω} (hy : y ^ (m : ℕ) = algebraMap K Ω ϖ) {τ : Field.absoluteGaloisGroup Kᵥ}
    (hτ : τ ∈ inertiaSubgroup Kᵥ) :
    IsPrimitiveRoot (PrimeToPTateModule.proj m (inertiaTameCharacter Kᵥ ⟨τ, hτ⟩) :
        (AlgebraicClosure Kᵥ)ˣ) m ↔
      IsPrimitiveRoot
        ((absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) y / y) m := by
  rw [← IsPrimitiveRoot.map_iff_of_injective e.injective,
    ← algebraicClosureEquiv_coe_proj_inertiaTameCharacter_apply K e m hϖ hy hτ,
    IsPrimitiveRoot.map_iff_of_injective (algebraicClosureEquiv K e).injective]
  exact IsPrimitiveRoot.coe_units_iff.symm

/-- **Global tame generators become local tame generators.** If `τ ∈ G_{K_v}` maps under
`absoluteGaloisGroupEquivDecompositionSubgroup K e` to a global tame generator at `A` above `v`,
then `τ ∈ inertiaSubgroup K_v` and its tame character topologically generates `ℤ̂^{(p')}(1)`. -/
theorem exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top_of_isTameGeneratorAt
    {τ : Field.absoluteGaloisGroup Kᵥ}
    (hgen : ((integerValuationSubring p).comap e).IsTameGeneratorAt
      ((e.comp (algebraMap K Ω)).padicPrime p)
      (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω)) :
    ∃ hτ : τ ∈ inertiaSubgroup Kᵥ,
      (Subgroup.zpowers (inertiaTameCharacter Kᵥ ⟨τ, hτ⟩)).topologicalClosure = ⊤ := by
  have hτ : τ ∈ inertiaSubgroup Kᵥ := by
    rw [mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem]
    obtain ⟨g, hg, hgeq⟩ := hgen.mem_inertia
    exact (Subtype.ext hgeq : g = _) ▸ hg
  refine ⟨hτ, PrimeToPTateModule.topologicalClosure_zpowers_eq_top fun m ↦ ?_⟩
  have hmn : ((m : ℕ) : 𝓞 K) ∉ ((e.comp (algebraMap K Ω)).padicPrime p).asIdeal := by
    rw [← ((e.comp (algebraMap K Ω)).padicPrime p).ringChar_residueField_adicCompletion_dvd_iff
      (K := K)]
    exact (CharP.prime_ringChar 𝓀[Kᵥ]).coprime_iff_not_dvd.mp m.property.2.symm
  obtain ⟨π, hπ, y, hy, hprim⟩ := hgen.exists_root m.val hmn
  exact (isPrimitiveRoot_proj_inertiaTameCharacter_iff K e m hπ hy hτ).2 hprim

/-- Transport the wild-inertia triviality hypothesis from `D_A` to `G_{K_v}`. -/
private theorem wildInertiaSubgroup_compHom_smul_eq_self {M : Type*}
    [MulAction (((integerValuationSubring p).comap e).decompositionSubgroup K) M]
    {m : ℕ} (hm : ¬ p ∣ m)
    (hexp : ∀ i ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K, ∀ x : M, i ^ m • x = x)
    (hopen : ∀ x : M, ∀ᶠ g : ((integerValuationSubring p).comap e).decompositionSubgroup K in 𝓝 1,
      g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K → g • x = x) :
    letI : MulAction (Field.absoluteGaloisGroup Kᵥ) M :=
      MulAction.compHom M (absoluteGaloisGroupEquivDecompositionSubgroup K e).toMonoidHom
    ∀ u ∈ wildInertiaSubgroup Kᵥ, ∀ x : M, u • x = x := by
  have := TauCeti.charP_residueField Kᵥ p
  let j := absoluteGaloisGroupEquivDecompositionSubgroup K e
  let : MulAction (Field.absoluteGaloisGroup Kᵥ) M := MulAction.compHom M j.toMonoidHom
  intro u hu x
  refine TauCeti.wildInertiaSubgroup_smul_eq_self (K := Kᵥ) (by rwa [ringChar.eq 𝓀[Kᵥ] p])
    (fun i hi ↦ ?_) ?_ hu
  · have hi' :=
      (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e i).mp hi
    rw [MulAction.compHom_smul_def, map_pow]
    exact hexp (j i) hi' x
  · have hj1 : j 1 = 1 := map_one j
    have hpull : ∀ᶠ w : Field.absoluteGaloisGroup Kᵥ in 𝓝 1,
        j w ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K → j w • x = x :=
      (j.continuous.tendsto 1).eventually (hj1.symm ▸ hopen x)
    filter_upwards [hpull] with w hw hi
    rw [MulAction.compHom_smul_def]
    exact hw
      ((mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e w).mp hi)

end Polymorphic

section Cohomology

variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- **Global tame generator detection on inertia at a `p`-adic place.** Let `M` be a
`p`-torsion-free `D_A`-module whose inertia action has open point stabilizers and is killed on
`m`-th powers (`p ∤ m`). Every locally constant `1`-cocycle `c : D_A → M` vanishing at a tame
generator `γ` at `A` above `v` vanishes on `A.inertiaSubgroup K`. -/
theorem apply_eq_zero_of_mem_inertiaSubgroup_of_isTameGeneratorAt {M : Type*} [AddCommGroup M]
    [DistribMulAction (((integerValuationSubring p).comap e).decompositionSubgroup K) M]
    (hM : ∀ x : M, p • x = 0 → x = 0) {m : ℕ} (hm : ¬ p ∣ m)
    (hexp : ∀ i ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K, ∀ x : M, i ^ m • x = x)
    (hopen : ∀ x : M, ∀ᶠ g : ((integerValuationSubring p).comap e).decompositionSubgroup K in 𝓝 1,
      g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K → g • x = x)
    {c : ((integerValuationSubring p).comap e).decompositionSubgroup K → M}
    (hc : IsCocycle₁ c) (hlc : IsLocallyConstant c)
    {γ : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hgen : ((integerValuationSubring p).comap e).IsTameGeneratorAt
      ((e.comp (algebraMap K Ω)).padicPrime p) (γ : Ω ≃ₐ[K] Ω))
    (hcγ : c γ = 0) {g : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hg : g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K) : c g = 0 := by
  have := TauCeti.charP_residueField Kᵥ p
  let j := absoluteGaloisGroupEquivDecompositionSubgroup K e
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  let : DistribMulAction (Field.absoluteGaloisGroup Kᵥ) M :=
    DistribMulAction.compHom M j.toMonoidHom
  have hP := wildInertiaSubgroup_compHom_smul_eq_self K e hm hexp hopen
  have hM' : ∀ x : M, ringChar 𝓀[Kᵥ] • x = 0 → x = 0 := by
    rwa [ringChar.eq 𝓀[Kᵥ] p]
  have hc' : c ∘ j ∈ Z1 (Field.absoluteGaloisGroup Kᵥ) M :=
    mem_Z1_iff.mpr ⟨(hlc.comp_continuous j.continuous).continuous, fun u w ↦ by
      simp only [Function.comp_apply, map_mul]
      exact hc (j u) (j w)⟩
  obtain ⟨hτI, hτgen⟩ :=
    exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top_of_isTameGeneratorAt K e
      (τ := j.symm γ) (by simpa [j] using hgen)
  have hct : (c ∘ j) (j.symm γ) = 0 := by simpa [j] using hcγ
  have hgI : j.symm g ∈ inertiaSubgroup Kᵥ :=
    (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e (j.symm g)).mpr
      (by simpa [j] using hg)
  have hres := TameCohomology.apply_eq_zero_of_mem_inertiaSubgroup_of_tameGenerator hP hM'
    ⟨c ∘ j, hc'⟩ ⟨j.symm γ, hτI⟩ hτgen hct hgI
  simpa [j] using hres

end Cohomology

end TauCeti.PadicAlgCl
