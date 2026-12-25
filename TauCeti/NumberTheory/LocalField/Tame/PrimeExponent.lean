/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.KummerValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic

/-!
# Inertia images of prime exponent

Away from the residue characteristic, a nontrivial discrete inertia image of prime exponent
`p` is cyclic of order `p`. Its kernel on inertia is exactly that of the Kummer character of
a uniformizer at level `p`. Consequently restriction to a finite extension kills the image
exactly when `p` divides the ramification index, even for a non-Galois extension.

This gives the ramification criterion for residual representations with nontrivial unipotent
inertia. More generally, a locally constant homomorphism whose inertia image has exponent
dividing a power of `p` factors on inertia through the `p`-adic tame character.
-/

public section

open ValuativeRel

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {H : Type*} [Group H] {f : Field.absoluteGaloisGroup K →* H} {p : ℕ}

/-- A power of the tame generator represents `f σ` and its exponent detects whether `σ`
acts trivially on a level-`p` root of the uniformizer. -/
private theorem exists_zpow_eq_and_inertiaKummerCharacter_eq_one_iff_dvd (hf : IsLocallyConstant f)
    (hw : wildInertiaSubgroup K ≤ f.ker) (hp : p.Coprime (ringChar 𝓀[K]))
    {π : Kˣ} (hπ : IsUniformizer K π) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (σ : inertiaSubgroup K) :
    ∃ n : ℤ, f τ ^ n = f σ ∧
      (inertiaKummerCharacter K p hp π σ = 1 ↔ (p : ℤ) ∣ n) := by
  obtain ⟨c, hc, he, hwc⟩ :=
    exists_mem_topologicalClosure_zpowers_tame_eq_and_inv_mul_mem_wildInertiaSubgroup hτ σ
  have hfc := MonoidHom.mem_ker.mp (hw (Subgroup.mem_subgroupOf.mp hwc))
  rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, inv_mul_eq_one] at hfc
  have hχ : inertiaKummerCharacter K p hp π c = inertiaKummerCharacter K p hp π σ := by
    rw [inertiaKummerCharacter_apply_eq_proj_zpow, inertiaKummerCharacter_apply_eq_proj_zpow,
      he]
  have hopen := ((hf.comp_continuous continuous_subtypeVal).isOpen_fiber (f σ)).inter
    ((isLocallyConstant_inertiaKummerCharacter p hp π).isOpen_fiber
      (inertiaKummerCharacter K p hp π σ))
  obtain ⟨x, ⟨hx, hx'⟩, n, rfl⟩ := mem_closure_iff.1 hc _ hopen ⟨hfc, hχ⟩
  refine ⟨n, ?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, Function.comp_apply, Subgroup.coe_zpow, map_zpow] using hx
  have hroot := PrimeToPTateModule.isPrimitiveRoot_proj_of_topologicalClosure_zpowers_eq_top
    (fun m ↦ by
      let := hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K m.property.2
      exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) m)
    hτ ⟨p, ne_zero_of_coprime_ringChar hp, hp⟩
  rw [Set.mem_ofPred_eq] at hx'
  rw [← hx', map_zpow, inertiaKummerCharacter_apply_eq_proj_zpow,
    (isUniformizer_def π).mp hπ, toAdd_ofAdd, zpow_one, ← orderOf_dvd_iff_zpow_eq_one,
    ← Subgroup.orderOf_coe, ← hroot.eq_orderOf]

/-- If the inertia image of a locally constant `f` has exponent dividing `p ^ r`, with `p`
prime to the residue characteristic, then `f` kills the kernel of the `p`-adic tame character. -/
theorem ker_inertiaPadicTameCharacter_le_ker_of_pow_eq_one
    (hf : IsLocallyConstant f) (hp : p.Coprime (ringChar 𝓀[K])) (r : ℕ)
    (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p ^ r = 1) :
    (inertiaPadicTameCharacter K hp).toMonoidHom.ker ≤ (f.domRestrict (inertiaSubgroup K)).ker := by
  intro σ h
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  have hw := wildInertiaSubgroup_le_ker_of_pow_eq_one hf (hp.pow_left r) hexp
  obtain ⟨n, hn, hd⟩ :=
    exists_zpow_eq_and_inertiaKummerCharacter_eq_one_iff_dvd hf hw (hp.pow_left r) hπ hτ σ
  have he := proj_inertiaPadicKummerCharacter_apply hp π σ r
  rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass] at h
  rw [inertiaPadicKummerCharacter_of_isUniformizer hp hπ, h, toAdd_one, map_zero] at he
  obtain ⟨m, hm⟩ := hd.mp (congrArg Additive.toMul he.symm)
  rw [MonoidHom.mem_ker, MonoidHom.domRestrict_apply, ← hn, hm, zpow_mul, zpow_natCast,
    hexp τ τ.property, one_zpow]

/-- A locally constant inertia action of exponent dividing `p ^ r` descends to a discrete
action of `ℤ_p(1)` for `p` prime to the residue characteristic. -/
theorem exists_comp_inertiaPadicTameCharacter_of_pow_eq_one
    (hf : IsLocallyConstant f) (hp : p.Coprime (ringChar 𝓀[K])) (r : ℕ)
    (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p ^ r = 1) :
    ∃ χ : Multiplicative (PadicTateTwist p (AlgebraicClosure K)) →* H,
      IsLocallyConstant χ ∧ ∀ σ : inertiaSubgroup K,
        χ (inertiaPadicTameCharacter K hp σ) = f σ := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  let t := inertiaPadicTameCharacter K hp
  have hs := inertiaPadicTameCharacter_surjective K hp
  have hk := ker_inertiaPadicTameCharacter_le_ker_of_pow_eq_one hf hp r hexp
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

/-- A generator of the `p`-adic tame quotient generates every discrete inertia image of
exponent dividing `p ^ r`. -/
theorem map_inertiaSubgroup_eq_zpowers_of_pow_eq_one
    (hf : IsLocallyConstant f) (hp : p.Coprime (ringChar 𝓀[K])) (r : ℕ)
    (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p ^ r = 1) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤) :
    (inertiaSubgroup K).map f = Subgroup.zpowers (f τ) := by
  obtain ⟨χ, hc, he⟩ := exists_comp_inertiaPadicTameCharacter_of_pow_eq_one hf hp r hexp
  refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨_, τ.property, rfl⟩)
  rintro _ ⟨σ, hσ, rfl⟩
  have hmem : inertiaPadicTameCharacter K hp ⟨σ, hσ⟩ ∈
      (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure := by
    rw [hτ]
    trivial
  obtain ⟨_, hx, n, rfl⟩ := mem_closure_iff.1 hmem _ (hc.isOpen_fiber (f σ)) (he ⟨σ, hσ⟩)
  exact ⟨n, by simpa only [Set.mem_ofPred_eq, map_zpow, he] using hx⟩

/-- Under a locally constant homomorphism, a `p`-adic tame generator maps to an element of order
`p` if the inertia image is nontrivial of exponent dividing the prime `p` distinct from the
residue characteristic. -/
theorem orderOf_eq_of_pow_eq_one_on_inertiaSubgroup [Fact p.Prime] (hf : IsLocallyConstant f)
    (hp : p.Coprime (ringChar 𝓀[K])) (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1)
    (hne : ¬ inertiaSubgroup K ≤ f.ker) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤) :
    orderOf (f τ) = p := by
  refine orderOf_eq_prime (hexp τ τ.property) fun h ↦ hne ?_
  rw [← Subgroup.map_eq_bot_iff, map_inertiaSubgroup_eq_zpowers_of_pow_eq_one hf hp 1
    (by simpa only [pow_one] using hexp) hτ, h, Subgroup.zpowers_one_eq_bot]

/-- A locally constant homomorphism with nontrivial inertia image of exponent dividing
a prime `p` distinct from the residue characteristic has inertia image of order `p`. -/
theorem natCard_map_inertiaSubgroup_of_pow_eq_one [Fact p.Prime] (hf : IsLocallyConstant f)
    (hp : p.Coprime (ringChar 𝓀[K])) (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1)
    (hne : ¬ inertiaSubgroup K ≤ f.ker) : Nat.card ((inertiaSubgroup K).map f) = p := by
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  have ht := topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top hp hτ
  rw [map_inertiaSubgroup_eq_zpowers_of_pow_eq_one hf hp 1 (by simpa only [pow_one] using hexp) ht,
    Nat.card_zpowers, orderOf_eq_of_pow_eq_one_on_inertiaSubgroup hf hp hexp hne ht]

/-- For a locally constant homomorphism with nontrivial inertia image of prime exponent
`p` away from the residue characteristic, the kernel on inertia is the stabilizer of a
`p`th root of a uniformizer. -/
theorem eq_one_iff_inertiaKummerCharacter_eq_one [Fact p.Prime] (hf : IsLocallyConstant f)
    (hp : p.Coprime (ringChar 𝓀[K])) (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1)
    (hne : ¬ inertiaSubgroup K ≤ f.ker) {π : Kˣ} (hπ : IsUniformizer K π)
    (σ : inertiaSubgroup K) :
    f σ = 1 ↔ inertiaKummerCharacter K p hp π σ = 1 := by
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  have hw := wildInertiaSubgroup_le_ker_of_pow_eq_one hf hp hexp
  obtain ⟨n, hn, hd⟩ :=
    exists_zpow_eq_and_inertiaKummerCharacter_eq_one_iff_dvd hf hw hp hπ hτ σ
  rw [hd, ← hn, ← orderOf_dvd_iff_zpow_eq_one,
    orderOf_eq_of_pow_eq_one_on_inertiaSubgroup hf hp hexp hne
      (topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top hp hτ)]

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- For `p` prime to the residue characteristic, the level-`p` Kummer character of `a` is
trivial on the inertia of `L` exactly when `p` divides the product of the ramification
index and the normalized valuation of `a`. -/
theorem inertiaKummerCharacter_absoluteGaloisGroupExtend_eq_one_iff
    (hp : p.Coprime (ringChar 𝓀[K])) (a : Kˣ) :
    (∀ σ : inertiaSubgroup L, inertiaKummerCharacter K p hp a
      ⟨absoluteGaloisGroupExtend K L ι σ,
        (absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι).2 σ.property⟩ = 1) ↔
      (p : ℤ) ∣ ramificationIndex K L * (normalizedValuation K a).toAdd := by
  let b := Units.map (algebraMap K L : K →* L) a
  have hpL : p.Coprime (ringChar 𝓀[L]) := by rwa [← Algebra.ringChar_eq 𝓀[K] 𝓀[L]]
  have hu : IsUnit (p : L) := (natCast_ne_zero_of_coprime_ringChar hpL).isUnit
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map hu b
  let e := separableClosureRingEquiv K L ι
  have hpow : (α : SeparableClosure L) ^ p = algebraMap L (SeparableClosure L) b := by
    simpa using congrArg Units.val hα
  have hL : ((α : SeparableClosure L) : AlgebraicClosure L) ^ p =
      algebraMap L (AlgebraicClosure L) b := by
    rw [← SubmonoidClass.coe_pow, hpow]
    exact (IsScalarTower.algebraMap_apply L (SeparableClosure L) (AlgebraicClosure L) _).symm
  have hK : (e α : AlgebraicClosure K) ^ p = algebraMap K (AlgebraicClosure K) a := by
    rw [← SubmonoidClass.coe_pow, ← map_pow, hpow]
    simp [b, e, separableClosureRingEquiv_algebraMap]
  have hd := inertiaKummerCharacter_eq_one_iff_dvd hpL b
  rw [inertiaKummerCharacter_eq_one_iff hL, toAdd_normalizedValuation_algebraMap] at hd
  rw [← hd, Subtype.forall]
  refine forall_congr' fun σ ↦ forall_congr' fun hσ ↦ ?_
  refine (inertiaKummerCharacter_apply_eq_one_iff (hm := hp)
    ((absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι).2 hσ) hK).trans ?_
  -- Compare the two actions on the same root using the chosen embedding of L.
  rw [absoluteGaloisGroupExtend_apply_coe_separableClosureRingEquiv, Subtype.coe_inj,
    e.injective.eq_iff, ← Subtype.coe_inj, coe_absoluteGaloisGroupRestrictEquiv_apply L σ α]

/-- For a locally constant homomorphism with nontrivial inertia image of prime exponent
`p` away from the residue characteristic, restriction kills the inertia image exactly when
`p` divides the ramification index. -/
theorem inertiaSubgroup_le_ker_comp_absoluteGaloisGroupExtend_iff_dvd [Fact p.Prime]
    (hf : IsLocallyConstant f) (hp : p.Coprime (ringChar 𝓀[K]))
    (hexp : ∀ σ ∈ inertiaSubgroup K, f σ ^ p = 1) (hne : ¬ inertiaSubgroup K ≤ f.ker) :
    inertiaSubgroup L ≤ (f.comp (absoluteGaloisGroupExtend K L ι)).ker ↔
      p ∣ ramificationIndex K L := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer (K := K)
  have he := inertiaKummerCharacter_absoluteGaloisGroupExtend_eq_one_iff ι hp π
  rw [(isUniformizer_def π).mp hπ, toAdd_ofAdd, mul_one, Int.natCast_dvd_natCast] at he
  rw [← he, Subtype.forall]
  exact forall_congr' fun σ ↦ forall_congr' fun hσ ↦ eq_one_iff_inertiaKummerCharacter_eq_one
    hf hp hexp hne hπ ⟨_, (absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι).2 hσ⟩

end TauCeti
