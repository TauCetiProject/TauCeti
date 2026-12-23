/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.PadicCharacter
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic

/-!
# Inertia images of prime exponent

Away from the residue characteristic, a nontrivial discrete inertia image of prime exponent
`p` is cyclic of order `p`. Its kernel on inertia is exactly that of the Kummer character of
a uniformizer at level `p`. Consequently restriction to a finite extension kills the image
exactly when `p` divides the ramification index, even for a non-Galois extension.

This gives the ramification criterion for residual representations with nontrivial unipotent
inertia. The argument uses the tame character and wild inertia description in
`TauCeti.NumberTheory.LocalField.Tame.Quotient`.
-/

public section

open ValuativeRel

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {H : Type*} [Group H] {f : Field.absoluteGaloisGroup K →* H} {p : ℕ}

/-- An inertia image of exponent dividing an integer prime to the residue characteristic
kills wild inertia. -/
theorem wildInertiaSubgroup_le_ker_of_pow_eq_one (hf : IsLocallyConstant f)
    (hp : p.Coprime (ringChar 𝓀[K])) (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1) :
    wildInertiaSubgroup K ≤ f.ker := by
  let : MulAction (Field.absoluteGaloisGroup K) H := MulAction.compHom H f
  intro σ hσ
  have h : σ • (1 : H) = 1 := by
    refine wildInertiaSubgroup_smul_eq_self
      ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.mp hp.symm) (fun i hi ↦ ?_) ?_ hσ
    · rw [MulAction.compHom_smul_def, map_pow, hexp i hi, one_smul]
    · filter_upwards [hf.eventually_eq 1] with g hg _
      rw [MulAction.compHom_smul_def, hg, map_one, one_smul]
  simpa only [MonoidHom.mem_ker, MulAction.compHom_smul_def, smul_eq_mul, mul_one] using h

/-- A tame generator maps to an element of order `p` if the inertia image is nontrivial
and has exponent dividing the prime `p`. -/
theorem orderOf_eq_of_pow_eq_one_on_inertiaSubgroup [Fact p.Prime] (hf : IsLocallyConstant f)
    (hp : p.Coprime (ringChar 𝓀[K])) (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1)
    (hne : ¬ inertiaSubgroup K ≤ f.ker) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) :
    orderOf (f τ) = p := by
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  refine orderOf_eq_prime (hexp τ τ.property) fun h ↦ hne ?_
  rw [← Subgroup.map_eq_bot_iff, map_inertiaSubgroup_eq_zpowers_of_discrete hf.continuous
    (wildInertiaSubgroup_le_ker_of_pow_eq_one hf hp hexp) hτ, h, Subgroup.zpowers_one_eq_bot]

/-- The finite Kummer character of `a` is trivial precisely when its level divides the
normalized valuation of `a`. -/
theorem inertiaKummerCharacter_eq_one_iff_dvd (hp : p.Coprime (ringChar 𝓀[K])) (a : Kˣ) :
    inertiaKummerCharacter K p hp a = 1 ↔ (p : ℤ) ∣ (normalizedValuation K a).toAdd := by
  have : NeZero p := ⟨ne_zero_of_coprime_ringChar hp⟩
  let := hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K hp
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) p
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := proj_inertiaTameCharacter_surjective K
      ⟨p, ne_zero_of_coprime_ringChar hp, hp⟩ hζ.toRootsOfUnity
    have ho : orderOf hζ.toRootsOfUnity = p := by
      refine Eq.trans ?_ hζ.eq_orderOf.symm
      conv_rhs => rw [← hζ.val_toRootsOfUnity_coe, orderOf_units, Subgroup.orderOf_coe]
    dsimp only at hσ
    have he := inertiaKummerCharacter_apply_eq_proj_zpow hp a σ
    rw [h, one_apply, hσ, eq_comm, ← orderOf_dvd_iff_zpow_eq_one, ho] at he
    exact he
  · rintro ⟨n, hn⟩
    ext σ : 1
    rw [inertiaKummerCharacter_apply_eq_proj_zpow, hn, zpow_mul, zpow_natCast,
      rootsOfUnity.pow_eq_one, one_zpow, one_apply]

/-- The values of a discrete tame representation and of a Kummer character at an
inertia element are attained simultaneously at an integral power of any tame generator. -/
theorem exists_zpow_eq_inertiaKummerCharacter (hf : IsLocallyConstant f)
    (hw : wildInertiaSubgroup K ≤ f.ker) (hp : p.Coprime (ringChar 𝓀[K]))
    (π : Kˣ) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (σ : inertiaSubgroup K) :
    ∃ n : ℤ, f τ ^ n = f σ ∧
      inertiaKummerCharacter K p hp π τ ^ n = inertiaKummerCharacter K p hp π σ := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  -- Lift the tame character of σ to the closure of the powers inside inertia.
  have htop : (Subgroup.zpowers τ).topologicalClosure.map
      (inertiaTameCharacter K).toMonoidHom = ⊤ := by
    rw [MonoidHom.map_topologicalClosure _ (inertiaTameCharacter K).continuous _
      (Subgroup.zpowers τ).isClosed_topologicalClosure.isCompact, MonoidHom.map_zpowers]
    exact hτ
  obtain ⟨c, hc, he⟩ : inertiaTameCharacter K σ ∈
      (Subgroup.zpowers τ).topologicalClosure.map (inertiaTameCharacter K).toMonoidHom :=
    htop ▸ Subgroup.mem_top _
  have he' : inertiaTameCharacter K c = inertiaTameCharacter K σ := he
  have hwc : (c⁻¹ * σ : inertiaSubgroup K) ∈
      (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) := by
    rw [← ker_inertiaTameCharacter, MonoidHom.mem_ker, map_mul, map_inv]
    exact inv_mul_eq_one.2 he
  have hfc := MonoidHom.mem_ker.mp (hw (Subgroup.mem_subgroupOf.mp hwc))
  rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, inv_mul_eq_one] at hfc
  have hχ : inertiaKummerCharacter K p hp π c = inertiaKummerCharacter K p hp π σ := by
    rw [inertiaKummerCharacter_apply_eq_proj_zpow, inertiaKummerCharacter_apply_eq_proj_zpow,
      he']
  have hopen := ((hf.comp_continuous continuous_subtypeVal).isOpen_fiber (f σ)).inter
    ((isLocallyConstant_inertiaKummerCharacter p hp π).isOpen_fiber
      (inertiaKummerCharacter K p hp π σ))
  obtain ⟨x, ⟨hx, hx'⟩, n, rfl⟩ := mem_closure_iff.1 hc _ hopen ⟨hfc, hχ⟩
  exact ⟨n,
    by simpa only [Set.mem_ofPred_eq, Function.comp_apply, Subgroup.coe_zpow, map_zpow] using hx,
    by simpa only [Set.mem_ofPred_eq, map_zpow] using hx'⟩

/-- A nontrivial inertia action of prime exponent has the same kernel on inertia as the
action on a `p`th root of a uniformizer. -/
theorem eq_one_iff_inertiaKummerCharacter_eq_one [Fact p.Prime] (hf : IsLocallyConstant f)
    (hp : p.Coprime (ringChar 𝓀[K])) (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1)
    (hne : ¬ inertiaSubgroup K ≤ f.ker) {π : Kˣ} (hπ : IsUniformizer K π)
    (σ : inertiaSubgroup K) :
    f σ = 1 ↔ inertiaKummerCharacter K p hp π σ = 1 := by
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  have hw := wildInertiaSubgroup_le_ker_of_pow_eq_one hf hp hexp
  have joint := exists_zpow_eq_inertiaKummerCharacter hf hw hp π hτ
  have ho : orderOf (inertiaKummerCharacter K p hp π τ) = p := by
    refine orderOf_eq_prime (rootsOfUnity.pow_eq_one _) fun he ↦ ?_
    have ht : inertiaKummerCharacter K p hp π = 1 := by
      ext x : 1
      obtain ⟨n, -, hn⟩ := joint x
      rw [← hn, he, one_zpow, one_apply]
    rw [inertiaKummerCharacter_eq_one_iff_dvd, (isUniformizer_def π).mp hπ,
      toAdd_ofAdd, ← Int.natCast_one, Int.natCast_dvd_natCast] at ht
    exact (Fact.out : p.Prime).not_dvd_one ht
  obtain ⟨n, hn, hn'⟩ := joint σ
  rw [← hn, ← hn', ← orderOf_dvd_iff_zpow_eq_one, ← orderOf_dvd_iff_zpow_eq_one,
    orderOf_eq_of_pow_eq_one_on_inertiaSubgroup hf hp hexp hne hτ, ho]

/-- The restriction to inertia factors through the `p`-adic tame character. -/
theorem ker_inertiaPadicTameCharacter_le_ker_of_pow_eq_one [Fact p.Prime]
    (hf : IsLocallyConstant f) (hp : p.Coprime (ringChar 𝓀[K]))
    (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1) :
    (inertiaPadicTameCharacter K hp).toMonoidHom.ker ≤ (f.domRestrict (inertiaSubgroup K)).ker := by
  rintro ⟨σ, hσ⟩ h
  by_cases ht : inertiaSubgroup K ≤ f.ker
  · exact ht hσ
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) π)
    (Nat.pos_of_ne_zero (ne_zero_of_coprime_ringChar hp))
  exact (eq_one_iff_inertiaKummerCharacter_eq_one hf hp hexp ht hπ ⟨σ, hσ⟩).2
    ((inertiaKummerCharacter_apply_eq_one_iff hσ hα).2
      ((inertiaPadicTameCharacter_eq_one_iff (hℓ := hp) hσ hπ).1 h 1 α (by simpa using hα)))

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- A uniformizer character of level `p` becomes trivial on the inertia of `L` exactly
when `p` divides the ramification index. -/
theorem inertiaKummerCharacter_absoluteGaloisGroupExtend_eq_one_iff
    (hp : p.Coprime (ringChar 𝓀[K])) {π : Kˣ} (hπ : IsUniformizer K π) :
    (∀ σ : inertiaSubgroup L, inertiaKummerCharacter K p hp π
      ⟨absoluteGaloisGroupExtend K L ι σ,
        (absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι).2 σ.property⟩ = 1) ↔
      p ∣ ramificationIndex K L := by
  let a := Units.map (algebraMap K L : K →* L) π
  have hpL : p.Coprime (ringChar 𝓀[L]) := by rwa [← Algebra.ringChar_eq 𝓀[K] 𝓀[L]]
  have hu : IsUnit (p : L) := isUnit_iff_ne_zero.2 (natCast_ne_zero_of_isUnit
    (IsLocalRing.isUnit_natCast_iff_not_dvd.2
      ((CharP.prime_ringChar 𝓀[L]).coprime_iff_not_dvd.1 hpL.symm)))
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map hu a
  let e := separableClosureRingEquiv K L ι
  have hpow : (α : SeparableClosure L) ^ p = algebraMap L (SeparableClosure L) a := by
    simpa using congrArg Units.val hα
  have hL : ((α : SeparableClosure L) : AlgebraicClosure L) ^ p =
      algebraMap L (AlgebraicClosure L) a := by
    rw [← SubmonoidClass.coe_pow, hpow]
    rfl
  have hK : (e α : AlgebraicClosure K) ^ p = algebraMap K (AlgebraicClosure K) π := by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hpow]
    simp [a, e, separableClosureRingEquiv_algebraMap]
  have hd := inertiaKummerCharacter_eq_one_iff_dvd hpL a
  rw [inertiaKummerCharacter_eq_one_iff hL, toAdd_normalizedValuation_algebraMap,
    (isUniformizer_def π).mp hπ, toAdd_ofAdd, mul_one, Int.natCast_dvd_natCast] at hd
  rw [← hd, Subtype.forall]
  refine forall_congr' fun σ ↦ forall_congr' fun hσ ↦ ?_
  refine (inertiaKummerCharacter_apply_eq_one_iff (hm := hp)
    ((absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι).2 hσ) hK).trans ?_
  -- Compare the two actions on the same root using the chosen embedding of L.
  have act := absoluteGaloisGroupExtend_apply_separableClosureRingEquiv K L ι σ α
  have key := (coe_absoluteGaloisGroupRestrictEquiv_apply K
    (absoluteGaloisGroupExtend K L ι σ) (e α)).symm.trans (congrArg Subtype.val act)
  have key' := coe_absoluteGaloisGroupRestrictEquiv_apply L σ α
  exact ⟨fun h ↦ key'.symm.trans (congrArg Subtype.val (e.injective
    (Subtype.ext (key.symm.trans h)))), fun h ↦ key.trans (congrArg Subtype.val
      (congrArg e (Subtype.ext (key'.trans h))))⟩

/-- Restriction kills a nontrivial inertia image of prime exponent `p` exactly when the
ramification index is divisible by `p`. -/
theorem inertiaSubgroup_le_ker_comp_absoluteGaloisGroupExtend_iff_dvd [Fact p.Prime]
    (hf : IsLocallyConstant f) (hp : p.Coprime (ringChar 𝓀[K]))
    (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1) (hne : ¬ inertiaSubgroup K ≤ f.ker) :
    inertiaSubgroup L ≤ (f.comp (absoluteGaloisGroupExtend K L ι)).ker ↔
      p ∣ ramificationIndex K L := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  rw [← inertiaKummerCharacter_absoluteGaloisGroupExtend_eq_one_iff ι hp hπ, Subtype.forall]
  exact forall_congr' fun σ ↦ forall_congr' fun hσ ↦ eq_one_iff_inertiaKummerCharacter_eq_one
    hf hp hexp hne hπ ⟨_, (absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι).2 hσ⟩

/-- An inertia action of exponent dividing `p` descends to a discrete action of `ℤ_p(1)`. -/
theorem exists_comp_inertiaPadicTameCharacter_of_pow_eq_one [Fact p.Prime]
    (hf : IsLocallyConstant f) (hp : p.Coprime (ringChar 𝓀[K]))
    (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1) :
    ∃ χ : Multiplicative (PadicTateTwist p (AlgebraicClosure K)) →* H,
      IsLocallyConstant χ ∧ ∀ σ : inertiaSubgroup K,
        χ (inertiaPadicTameCharacter K hp σ) = f σ := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  let t := inertiaPadicTameCharacter K hp
  have hs := inertiaPadicTameCharacter_surjective K hp
  have hk := ker_inertiaPadicTameCharacter_le_ker_of_pow_eq_one hf hp hexp
  let χ := t.toMonoidHom.liftOfSurjective hs ⟨f.domRestrict (inertiaSubgroup K), hk⟩
  have he (σ : inertiaSubgroup K) : χ (t σ) = f σ := by
    exact t.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs)
      ⟨f.domRestrict (inertiaSubgroup K), hk⟩ σ
  refine ⟨χ, ?_, he⟩
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  rw [IsLocallyConstant.iff_continuous,
    (t.continuous.isClosedMap.isQuotientMap t.continuous hs).continuous_iff]
  exact (hf.continuous.comp (continuous_subtypeVal (p := (· ∈ inertiaSubgroup K)))).congr
    fun x ↦ (he x).symm

/-- Every tame generator projects to a topological generator of the `p`-adic tame twist. -/
theorem topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top
    (hp : p.Coprime (ringChar 𝓀[K])) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) :
    (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤ := by
  have : NeZero p := ⟨ne_zero_of_coprime_ringChar hp⟩
  let t := PrimeToPTateModule.toPadicTateTwist (E := AlgebraicClosure K) p hp
  have ht := t.toMonoidHom.map_topologicalClosure_le t.continuous
    (Subgroup.zpowers (inertiaTameCharacter K τ))
  rw [MonoidHom.map_zpowers, hτ] at ht
  refine top_unique fun x _ ↦ ?_
  obtain ⟨σ, rfl⟩ := inertiaPadicTameCharacter_surjective K hp x
  rw [inertiaPadicTameCharacter_apply, inertiaPadicTameCharacter_apply]
  exact ht ⟨inertiaTameCharacter K σ, Subgroup.mem_top _, rfl⟩

/-- A generator of the `p`-adic tame quotient generates every discrete inertia image of
exponent dividing `p`. -/
theorem map_inertiaSubgroup_eq_zpowers_of_pow_eq_one [Fact p.Prime]
    (hf : IsLocallyConstant f) (hp : p.Coprime (ringChar 𝓀[K]))
    (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤) :
    (inertiaSubgroup K).map f = Subgroup.zpowers (f τ) := by
  obtain ⟨χ, hc, he⟩ := exists_comp_inertiaPadicTameCharacter_of_pow_eq_one hf hp hexp
  refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨_, τ.property, rfl⟩)
  rintro _ ⟨σ, hσ, rfl⟩
  have hmem : inertiaPadicTameCharacter K hp ⟨σ, hσ⟩ ∈
      (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure := by
    rw [hτ]
    trivial
  obtain ⟨_, hx, n, rfl⟩ := mem_closure_iff.1 hmem _ (hc.isOpen_fiber (f σ)) (he ⟨σ, hσ⟩)
  exact ⟨n, by simpa only [Set.mem_ofPred_eq, map_zpow, he] using hx⟩

end TauCeti
