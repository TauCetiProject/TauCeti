/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.Cohomology
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Frobenius
public import TauCeti.RingTheory.Valuation.Ramification.TameGenerator

import TauCeti.Algebra.CharP.LocalRing
import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import TauCeti.NumberTheory.LocalField.WildInertia.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.RootsOfUnity.LocalRing
import TauCeti.RingTheory.RootsOfUnity.TateModule
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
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
and transports any global tame generator `γ` (`ValuationSubring.IsTameGeneratorAt A v γ`) to an
element of `inertiaSubgroup K_v` whose tame character topologically generates `ℤ̂^{(p')}(1)`
(`TauCeti.PadicAlgCl.topologicalClosure_zpowers_inertiaTameCharacter_eq_top_of_isTameGeneratorAt`).

Combining this with `TauCeti.TameCohomology` yields
`TauCeti.PadicAlgCl.apply_eq_zero_of_mem_inertiaSubgroup_of_isTameGeneratorAt`: a locally constant
`1`-cocycle on `D_A` with `p`-torsion-free coefficients whose inertia action is locally trivial near
`1` and killed on `m`-th powers (`m` prime to `p`) vanishes on `I_A` once it vanishes at a tame
generator.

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

private theorem ringChar_residueField_padicAlgCl (p : ℕ) [hp : Fact p.Prime] :
    ringChar (IsLocalRing.ResidueField (Valued.integer (PadicAlgCl p))) = p := by
  have hp0 : (p : IsLocalRing.ResidueField (Valued.integer (PadicAlgCl p))) = 0 := by
    simpa [map_zero, sub_zero] using
      (Valued.integer.residue_eq_residue_iff_norm_sub_lt_one
        (x := (p : Valued.integer (PadicAlgCl p))) (y := 0)).mpr
        (by simpa using PadicAlgCl.norm_p_lt_one p)
  exact (Nat.prime_dvd_prime_iff_eq
    ((CharP.char_is_prime_or_zero (IsLocalRing.ResidueField (Valued.integer (PadicAlgCl p)))
      _).resolve_right
      (ne_zero_of_dvd_ne_zero hp.out.ne_zero (ringChar.dvd hp0))) hp.out).mp (ringChar.dvd hp0)

variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

private theorem mem_inertiaSubgroup_of_mem_inertiaGroup {τ : Field.absoluteGaloisGroup Kᵥ}
    (hσ : (decompositionSubgroupEquiv K e (absoluteGaloisGroupEquivDecompositionSubgroup K e τ) :
        PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ∈
      (integerValuationSubring p).inertiaGroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) :
    τ ∈ inertiaSubgroup Kᵥ := by
  have := (algebraicClosureEquiv K e).symm.isAlgebraic
  rw [coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup] at hσ
  set ι : AlgebraicClosure Kᵥ ≃ₐ[ℚ_[p]] PadicAlgCl p := algebraicClosureEquiv K e
  let τe : AlgebraicClosure Kᵥ ≃ₐ[Kᵥ] AlgebraicClosure Kᵥ := τ
  have hσ_apply (x : AlgebraicClosure Kᵥ) :
      ((ι.restrictScalarsAutCongr Kᵥ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) (ι x) =
        ι (τe x) := by
    simpa [ι, τe] using AlgEquiv.restrictScalarsAutCongr_apply_apply Kᵥ ι τ (ι x)
  have hq : Nat.card 𝓀[Kᵥ] = p ^ inertiaDegree ℚ_[p] Kᵥ :=
    natCard_residueField_eq_pow_inertiaDegree p Kᵥ
  have hf0 : inertiaDegree ℚ_[p] Kᵥ ≠ 0 := (inertiaDegree_pos (K := ℚ_[p]) (L := Kᵥ)).ne'
  rw [ValuationSubring.mem_inertiaGroup_iff, PadicAlgCl.isFrob_iff] at hσ
  rw [mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self]
  intro x f hf hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact map_zero τe
  · set n := Nat.card 𝓀[Kᵥ] ^ f - 1
    have hpos : 1 ≤ Nat.card 𝓀[Kᵥ] ^ f := Nat.one_le_pow _ _ (hq ▸ pow_pos hp.out.pos _)
    have hxn : x ^ n = 1 :=
      mul_right_cancel₀ hx0 (by rw [one_mul, ← pow_succ, Nat.sub_add_cancel hpos, hx])
    have hζn : (ι x) ^ n = 1 := by rw [← map_pow, hxn, map_one]
    have hηn : (ι (τe x)) ^ n = 1 := by rw [← map_pow, ← map_pow, hxn, map_one, map_one]
    have hndvd : ¬ p ∣ n := by
      have hpdvd : p ∣ Nat.card 𝓀[Kᵥ] ^ f := by
        rw [hq, ← pow_mul]; exact dvd_pow_self p (mul_ne_zero hf0 hf)
      intro hdiv
      have h1 : p ∣ Nat.card 𝓀[Kᵥ] ^ f - n := Nat.dvd_sub hpdvd hdiv
      rw [Nat.sub_sub_self hpos] at h1
      exact hp.out.not_dvd_one h1
    have hn0 : n ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero p)
    have hζ_norm : ‖ι x‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).mp (by rw [← norm_pow, hζn, norm_one])
    have hη_norm : ‖ι (τe x)‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).mp (by rw [← norm_pow, hηn, norm_one])
    let ζ : Valued.integer (PadicAlgCl p) :=
      ⟨ι x, Valued.integer.mem_iff_norm_le_one.mpr hζ_norm.le⟩
    let η : Valued.integer (PadicAlgCl p) :=
      ⟨ι (τe x), Valued.integer.mem_iff_norm_le_one.mpr hη_norm.le⟩
    have hnu : IsUnit (n : Valued.integer (PadicAlgCl p)) :=
      IsLocalRing.isUnit_natCast_iff_not_dvd.mpr
        (by rwa [ringChar_residueField_padicAlgCl p])
    have hres : IsLocalRing.residue _ η = IsLocalRing.residue _ ζ :=
      Valued.integer.residue_eq_residue_iff_norm_sub_lt_one.mpr
        (by simpa [AlgEquiv.smul_def, pow_one, hσ_apply, η, ζ] using hσ (ι x) hζ_norm.le)
    exact ι.injective (congrArg Subtype.val
      (TauCeti.eq_of_residue_eq_of_pow_eq_one hnu (Subtype.ext hηn) (Subtype.ext hζn) hres))

/-- **Inertia compatibility between `G_{K_v}` and `D_A`.** An element `τ ∈ G_{K_v}` lies in the
local inertia subgroup `inertiaSubgroup K_v` if and only if its image under
`absoluteGaloisGroupEquivDecompositionSubgroup K e` lies in `A.inertiaSubgroup K`. -/
theorem mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem
    (τ : Field.absoluteGaloisGroup Kᵥ) :
    τ ∈ inertiaSubgroup Kᵥ ↔
      absoluteGaloisGroupEquivDecompositionSubgroup K e τ ∈
        ((integerValuationSubring p).comap e).inertiaSubgroup K := by
  have := (algebraicClosureEquiv K e).symm.isAlgebraic
  rw [← decompositionSubgroupEquiv_mem_inertiaGroup_iff K e]
  refine ⟨fun hτ ↦ ?_, mem_inertiaSubgroup_of_mem_inertiaGroup K e⟩
  rw [coe_decompositionSubgroupEquiv_absoluteGaloisGroupEquivDecompositionSubgroup]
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
  refine isFrob_of_smul_rootOfUnity hf0 one_ne_zero fun m ζ hm hζ ↦ ?_
  have hpow : (ι.symm ζ) ^ Nat.card 𝓀[Kᵥ] ^ m = ι.symm ζ := by
    have h1 : (ι.symm ζ) ^ ((p ^ inertiaDegree ℚ_[p] Kᵥ) ^ m - 1) = 1 := by
      rw [← map_pow, hζ, map_one]
    have hpos : 1 ≤ (p ^ inertiaDegree ℚ_[p] Kᵥ) ^ m := Nat.one_le_pow _ _ (pow_pos hp.out.pos _)
    rw [hq, ← Nat.sub_add_cancel hpos, pow_add, pow_one, h1, one_mul]
  have hfix : τe (ι.symm ζ) = ι.symm ζ :=
    (mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.mp hτ) (ι.symm ζ) m hm hpow
  have hσζ : ((ι.restrictScalarsAutCongr Kᵥ τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ζ = ζ := by
    simpa [hfix] using hσ_apply (ι.symm ζ)
  simpa [AlgEquiv.smul_def, pow_one] using hσζ

/-- **Global tame generators become local tame generators.** If `τ ∈ G_{K_v}` maps under
`absoluteGaloisGroupEquivDecompositionSubgroup K e` to a global tame generator at `A` above `v`,
then `τ ∈ inertiaSubgroup K_v` and its tame character topologically generates `ℤ̂^{(p')}(1)`. -/
theorem topologicalClosure_zpowers_inertiaTameCharacter_eq_top_of_isTameGeneratorAt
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
  have hπ_val : Valued.v (algebraMap K Kᵥ π) = WithZero.exp (-1) :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
      ((e.comp (algebraMap K Ω)).padicPrime p) π).trans hπ
  have hπ0 : (algebraMap K Kᵥ π) ≠ 0 := fun h0 ↦
    WithZero.exp_ne_zero (hπ_val.symm.trans (by rw [h0, map_zero]))
  let πu : (Kᵥ)ˣ := Units.mk0 (algebraMap K Kᵥ π) hπ0
  have hπu : TauCeti.IsUniformizer Kᵥ πu := by
    rw [((e.comp (algebraMap K Ω)).padicPrime p).isUniformizer_iff_valued_eq_exp_neg_one]
    exact hπ_val
  let ι : AlgebraicClosure Kᵥ ≃ₐ[ℚ_[p]] PadicAlgCl p := algebraicClosureEquiv K e
  let α : AlgebraicClosure Kᵥ := ι.symm (e y)
  have hα : α ^ (m : ℕ) = algebraMap Kᵥ (AlgebraicClosure Kᵥ) πu := by
    apply ι.injective
    have h1 : ι (α ^ (m : ℕ)) = e (y ^ (m : ℕ)) := by
      rw [map_pow, AlgEquiv.apply_symm_apply, map_pow]
    have h2 : ι (algebraMap Kᵥ (AlgebraicClosure Kᵥ) πu) = e (algebraMap K Ω π) := by
      rw [algebraicClosureEquiv_algebraMap]
      exact (e.comp (algebraMap K Ω)).adicCompletionAlgHom_algebraMap p π
    rw [h1, h2, hy]
  let τe : Gal(AlgebraicClosure Kᵥ/Kᵥ) := τ
  have hproj : ((PrimeToPTateModule.proj m (inertiaTameCharacter Kᵥ ⟨τ, hτ⟩) :
      (AlgebraicClosure Kᵥ)ˣ) : AlgebraicClosure Kᵥ) = ι.symm (e (
        (absoluteGaloisGroupEquivDecompositionSubgroup K e τ : Ω ≃ₐ[K] Ω) y / y)) := by
    rw [coe_proj_inertiaTameCharacter_apply hτ hπu m hα, map_div₀, map_div₀]
    congr 1
    apply ι.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τe y).symm
  have hprim' : IsPrimitiveRoot (((PrimeToPTateModule.proj m
      (inertiaTameCharacter Kᵥ ⟨τ, hτ⟩) : (AlgebraicClosure Kᵥ)ˣ) : AlgebraicClosure Kᵥ)) m := by
    rw [hproj]
    exact (hprim.map_of_injective e.injective).map_of_injective ι.symm.injective
  exact IsPrimitiveRoot.coe_units_iff.mp hprim'

omit [Normal K Ω] [IsAlgClosed Ω] in
/-- If an action of `G_{K_v}` on `M` is locally trivial on inertia near `1` and killed on `m`-th
powers of inertia with `m` prime to `p`, then `wildInertiaSubgroup K_v` acts trivially on `M`. -/
private theorem wildInertiaSubgroup_smul_eq_self {M : Type*}
    [MulAction (Field.absoluteGaloisGroup Kᵥ) M] {m : ℕ} (hm : ¬ p ∣ m)
    (hexp : ∀ i ∈ inertiaSubgroup Kᵥ, ∀ x : M, i ^ m • x = x)
    (hopen : ∀ᶠ g : Field.absoluteGaloisGroup Kᵥ in 𝓝 1,
      g ∈ inertiaSubgroup Kᵥ → ∀ x : M, g • x = x)
    {g : Field.absoluteGaloisGroup Kᵥ} (hg : g ∈ wildInertiaSubgroup Kᵥ) (x : M) : g • x = x := by
  have := TauCeti.charP_residueField Kᵥ p
  let f : wildInertiaSubgroup Kᵥ →* Equiv.Perm M :=
    (MulAction.toPermHom (Field.absoluteGaloisGroup Kᵥ) M).comp (wildInertiaSubgroup Kᵥ).subtype
  have hker_open : IsOpen (f.ker : Set (wildInertiaSubgroup Kᵥ)) := by
    refine Subgroup.isOpen_of_mem_nhds (H := f.ker) (g := 1) ?_
    have hmem : ∀ᶠ g : wildInertiaSubgroup Kᵥ in 𝓝 1,
        (g : Field.absoluteGaloisGroup Kᵥ) ∈ inertiaSubgroup Kᵥ →
          ∀ y : M, (g : Field.absoluteGaloisGroup Kᵥ) • y = y :=
      (continuous_subtypeVal.tendsto (1 : wildInertiaSubgroup Kᵥ)).eventually hopen
    filter_upwards [hmem] with g hg'
    ext y
    exact hg' (wildInertiaSubgroup_le_inertiaSubgroup Kᵥ g.property) y
  have hp_grp : IsPGroup p f.range :=
    (isProP_wildInertiaSubgroup Kᵥ p).isPGroup_range f hker_open
  obtain ⟨k, hk⟩ := hp_grp ⟨f ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩
  have h1 : f ⟨g, hg⟩ ^ (p ^ k) = 1 := congrArg Subtype.val hk
  have h2 : f ⟨g, hg⟩ ^ m = 1 := by
    rw [← map_pow]
    ext y
    exact hexp g (wildInertiaSubgroup_le_inertiaSubgroup Kᵥ hg) y
  have hcop : Nat.Coprime (p ^ k) m := (hp.out.coprime_iff_not_dvd.mpr hm).pow_left k
  have hf1 : f ⟨g, hg⟩ = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2))
  exact congrArg (fun u : Equiv.Perm M ↦ u x) hf1

/-- Transport the wild-inertia triviality hypothesis from `D_A` to `G_{K_v}`. -/
private theorem wildInertiaSubgroup_compHom_smul_eq_self {M : Type*}
    [MulAction (((integerValuationSubring p).comap e).decompositionSubgroup K) M]
    {m : ℕ} (hm : ¬ p ∣ m)
    (hexp : ∀ i ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K, ∀ x : M, i ^ m • x = x)
    (hopen : ∀ᶠ g : ((integerValuationSubring p).comap e).decompositionSubgroup K in 𝓝 1,
      g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K → ∀ x : M, g • x = x) :
    letI : MulAction (Field.absoluteGaloisGroup Kᵥ) M :=
      MulAction.compHom M (absoluteGaloisGroupEquivDecompositionSubgroup K e).toMonoidHom
    ∀ u ∈ wildInertiaSubgroup Kᵥ, ∀ x : M, u • x = x := by
  let j := absoluteGaloisGroupEquivDecompositionSubgroup K e
  let : MulAction (Field.absoluteGaloisGroup Kᵥ) M := MulAction.compHom M j.toMonoidHom
  intro u hu x
  refine wildInertiaSubgroup_smul_eq_self K e hm (fun i hi y ↦ ?_) ?_ hu x
  · have hi' :=
      (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e i).mp hi
    have hact : i ^ m • y = j (i ^ m) • y := rfl
    rw [hact, map_pow]
    exact hexp (j i) hi' y
  · have hj1 : j 1 = 1 := map_one j
    have hpull : ∀ᶠ w : Field.absoluteGaloisGroup Kᵥ in 𝓝 1,
        j w ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K → ∀ y : M, j w • y = y :=
      (j.continuous.tendsto 1).eventually (hj1.symm ▸ hopen)
    filter_upwards [hpull] with w hw hi y
    exact hw
      ((mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e w).mp hi) y

/-- **Global tame generator detection on inertia at a `p`-adic place.** Let `M` be a
`p`-torsion-free `D_A`-module whose inertia action is locally trivial near `1` and killed on `m`-th
powers (`p ∤ m`). Every locally constant `1`-cocycle `c : D_A → M` vanishing at a tame generator `γ`
at `A` above `v` vanishes on `A.inertiaSubgroup K`. -/
theorem apply_eq_zero_of_mem_inertiaSubgroup_of_isTameGeneratorAt {M : Type*} [AddCommGroup M]
    [DistribMulAction (((integerValuationSubring p).comap e).decompositionSubgroup K) M]
    (hM : ∀ x : M, p • x = 0 → x = 0) {m : ℕ} (hm : ¬ p ∣ m)
    (hexp : ∀ i ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K, ∀ x : M, i ^ m • x = x)
    (hopen : ∀ᶠ g : ((integerValuationSubring p).comap e).decompositionSubgroup K in 𝓝 1,
      g ∈ ((integerValuationSubring p).comap e).inertiaSubgroup K → ∀ x : M, g • x = x)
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
    topologicalClosure_zpowers_inertiaTameCharacter_eq_top_of_isTameGeneratorAt K e
      (τ := j.symm γ) (by simpa [j] using hgen)
  have hct : (c ∘ j) (j.symm γ) = 0 := by simpa [j] using hcγ
  have hgI : j.symm g ∈ inertiaSubgroup Kᵥ :=
    (mem_inertiaSubgroup_iff_absoluteGaloisGroupEquivDecompositionSubgroup_mem K e (j.symm g)).mpr
      (by simpa [j] using hg)
  have hres := TameCohomology.apply_eq_zero_of_mem_inertiaSubgroup_of_tameGenerator hP hM'
    ⟨c ∘ j, hc'⟩ ⟨j.symm γ, hτI⟩ hτgen hct hgI
  simpa [j] using hres

end TauCeti.PadicAlgCl
