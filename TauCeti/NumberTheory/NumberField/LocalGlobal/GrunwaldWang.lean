/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.Algebra.Group.PowerClassGroup.Reduction
public import TauCeti.NumberTheory.Cyclotomic.Exceptional
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
import TauCeti.FieldTheory.PowerDescent
import TauCeti.NumberTheory.Chebotarev.Density.LocalPowers
import TauCeti.NumberTheory.Cyclotomic.PowerDescent
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Powers
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The Grunwald–Wang alternative

Let `K` be a number field, `n ≥ 1`, and `T` a finite set of places of `K`, finite or infinite.
Write `Sha¹_T(K, μ_n)` (`NumberField.powerKernel n T`) for the group of classes in `Kˣ ⧸ (Kˣ)ⁿ`
that are `n`-th powers in `K_vˣ` for every place `v ∉ T`, that is, the intersection over `v ∉ T`
of the kernels of the maps `Kˣ ⧸ (Kˣ)ⁿ → K_vˣ ⧸ (K_vˣ)ⁿ`. The Grunwald–Wang theorem says that this
group has one or two elements, and only one unless `8 ∣ n` and `K` is exceptional, which requires
`-1` not to be a square in `K`. For `T = ∅` it is the everywhere-local kernel `Sha¹(K, μ_n)`.

Both alternatives occur. Over `ℚ` with `T = {2}` and `n = 8`, the class of `16` is nontrivial:
one of `2`, `-2` and `-1` is a square in `ℚ_p` for every odd prime `p`, which makes `16` an eighth
power there, `16 = (√2) ^ 8` in `ℝ`, while `16` is not an eighth power in `ℚ`.

## Proof

Only the finite places outside `T` are used: `Sha¹_T(K, μ_n)` lies in the group cut out by them.
The odd part of `n` contributes nothing, by the local-global principle for odd exponents
(`NumberField.Chebotarev.exists_pow_eq_of_forall_adicCompletion`), so it suffices to treat
`n = 2 ^ r` over an exceptional `K`.

1. Let `E = K(μ₄)`. A class of `Sha¹_T(K, μ_{2 ^ r})` becomes a `2 ^ r`-th power in `E(μ_{2 ^ r})`
   (`NumberField.map_mem_range_powMonoidHom_of_isPrimitiveRoot`), and as `E` contains a square
   root of `-1` it descends to a `2 ^ r`-th power in `E`
   (`TauCeti.exists_pow_eq_of_isCyclotomicExtension`). So `Sha¹_T(K, μ_n)` lies in the kernel of
   `Kˣ ⧸ (Kˣ)ⁿ → Eˣ ⧸ (Eˣ)ⁿ` for every `n`.
2. As `K` is exceptional, the nontrivial automorphism of `E / K` inverts the two-power roots of
   unity of `E` (`TauCeti.IsExceptional.exists_apply_eq_inv_and_mem_range_of_apply_eq`), and so the
   kernel of `Kˣ ⧸ (Kˣ)^{2 ^ r} → Eˣ ⧸ (Eˣ)^{2 ^ r}` has at most two elements
   (`TauCeti.natCard_ker_powerClassMap_eq_one_or_eq_two`).

## Main definitions

* `NumberField.powerKernel n T`: the group `Sha¹_T(K, μ_n)` of classes of `Kˣ ⧸ (Kˣ)ⁿ` that are
  trivial in `K_vˣ ⧸ (K_vˣ)ⁿ` at every place `v ∉ T`.

## Main results

All are in the namespace `NumberField`.

* `map_mem_range_powMonoidHom_of_sq_eq_neg_one`: an element of `Kˣ` that is an `n`-th power in
  `K_v` at all finite places `v` outside a finite set is an `n`-th power in every extension of
  number fields containing a square root of `-1`, such as `K(μ₄)`.
* `powerClassHom_mem_powerKernel_iff`: the class of `x ∈ Kˣ` lies in `Sha¹_T(K, μ_n)` iff `x` is an
  `n`-th power in `K_v` for every place `v ∉ T`.
* `powerKernel_mono`, `powerClassReduce_mem_powerKernel`: `Sha¹_T(K, μ_n)` grows with `T`, and
  reduction of the exponent maps it to `Sha¹_T(K, μ_m)` for `m ∣ n`.
* `powerKernel_eq_bot`: `Sha¹_T(K, μ_n)` is trivial if `8 ∤ n` or `K` is not exceptional.
* `natCard_powerKernel_eq_one_or_eq_two`: the Grunwald–Wang alternative, `Sha¹_T(K, μ_n)` has one
  or two elements.

## References

* E. Artin and J. Tate, *Class Field Theory* (1968), Chapter X, §1, Theorem 1.
* Y. Harpaz and O. Wittenberg, *The Massey vanishing conjecture for number fields*,
  arXiv:1904.06512v2, §7, Lemma 7.6 and the argument following it.
-/

public section

open IsDedekindDomain TauCeti
open scoped NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The case `n = 2 ^ r` of `map_mem_range_powMonoidHom_of_sq_eq_neg_one`: the root found in
`E(μ_{2 ^ r})` descends to `E`, which contains a square root of `-1`. -/
private theorem map_mem_range_powMonoidHom_two_pow (r : ℕ) {E : Type*} [Field E] [NumberField E]
    [Algebra K E] (hi : ∃ i : E, i ^ 2 = -1) {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    {x : Kˣ}
    (hx : ∀ v ∉ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom (2 ^ r) : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    Units.map (algebraMap K E).toMonoidHom x ∈ (powMonoidHom (2 ^ r) : Eˣ →* Eˣ).range := by
  let L := CyclotomicField (2 ^ r) E
  obtain ⟨y, hy⟩ := map_mem_range_powMonoidHom_of_isPrimitiveRoot (L := L)
    (IsCyclotomicExtension.zeta_spec (2 ^ r) E L) hS hx
  obtain ⟨z, hz⟩ := TauCeti.exists_pow_eq_of_isCyclotomicExtension (p := 2) (M := E) (L := L)
    (e := r) le_rfl (.inr hi) (x := algebraMap K E x) (y := (y : L)) <| by
      rw [← IsScalarTower.algebraMap_apply]
      simpa using congrArg Units.val hy
  rw [← QuotientGroup.eq_one_iff, powMonoidHom_range_mk_eq_one_iff_exists_pow]
  exact ⟨z, by simpa using hz⟩

/-- **Local `n`-th powers become global after adjoining `i`.** Let `S` be a finite set of finite
places of a number field `K`, and `E` an extension of `K` that is a number field containing a
square root of `-1`, such as `K(μ₄)`. If `x ∈ Kˣ` is an `n`-th power in `K_vˣ` for every finite
place `v ∉ S`, then the image of `x` is an `n`-th power in `Eˣ`.

Adjoining `i` is needed: `16` is an eighth power in `ℚ_p` for every odd prime `p`, and in
`ℚ(i)`, where `16 = (1 + i) ^ 8`, but not in `ℚ`. -/
theorem map_mem_range_powMonoidHom_of_sq_eq_neg_one {n : ℕ} {E : Type*} [Field E]
    [NumberField E] [Algebra K E] (hi : ∃ i : E, i ^ 2 = -1) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) {x : Kˣ}
    (hx : ∀ v ∉ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    Units.map (algebraMap K E).toMonoidHom x ∈ (powMonoidHom n : Eˣ →* Eˣ).range := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [eq_one_of_forall_mem_range_powMonoidHom_zero hS hx, map_one]
    exact one_mem _
  -- Split `n = 2 ^ r * m` with `m` odd: the `m`-th root already exists in `K`.
  obtain ⟨r, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hcop : (2 ^ r).Coprime m := (Nat.coprime_two_left.2 hm).pow_left r
  have hloc : ∀ k, k ∣ 2 ^ r * m → ∀ v ∉ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom k : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range :=
    fun k hk v hv ↦ range_powMonoidHom_le_of_dvd hk (hx v hv)
  have hodd : x ∈ (powMonoidHom m : Kˣ →* Kˣ).range := by
    have hm8 : ¬ 8 ∣ m := fun h8 ↦ by
      obtain ⟨k, rfl⟩ := hm
      omega
    rw [← QuotientGroup.eq_one_iff, powMonoidHom_range_mk_eq_one_iff_exists_pow]
    refine Chebotarev.exists_pow_eq_of_forall_adicCompletion (by omega) (.inl hm8) hS
      fun w hw _ ↦ ?_
    obtain ⟨c, hc⟩ := hloc m (dvd_mul_left _ _) w hw
    exact ⟨c, by simpa using congrArg Units.val hc⟩
  rw [← hcop.lcm_eq_mul, ← range_powMonoidHom_inf_range_powMonoidHom]
  obtain ⟨z, rfl⟩ := hodd
  exact ⟨map_mem_range_powMonoidHom_two_pow r hi hS (hloc _ (dvd_mul_right _ _)),
    ⟨Units.map (algebraMap K E).toMonoidHom z, by simp⟩⟩

open TauCeti.GlobalNumberFields in
/-- **The power kernel** `Sha¹_T(K, μ_n)`. For a set `T` of places of `K`, finite or infinite, the
subgroup of `Kˣ ⧸ (Kˣ)ⁿ` of the classes that are trivial in `K_vˣ ⧸ (K_vˣ)ⁿ` at every place
`v ∉ T`. -/
noncomputable def powerKernel (n : ℕ) (T : Set (Place K)) : Subgroup (powerClassQuotient Kˣ n) :=
  ⨅ (v) (_ : v ∉ T),
    (powerClassMap n (Units.map (algebraMap K v.Completion : K →* v.Completion))).ker

open TauCeti.GlobalNumberFields

/-- A class lies in `Sha¹_T(K, μ_n)` exactly when it is trivial in `K_vˣ ⧸ (K_vˣ)ⁿ` for every place
`v ∉ T`. -/
theorem mem_powerKernel_iff {n : ℕ} {T : Set (Place K)} {q : powerClassQuotient Kˣ n} :
    q ∈ powerKernel n T ↔ ∀ v ∉ T,
      q ∈ (powerClassMap n (Units.map (algebraMap K v.Completion : K →* v.Completion))).ker := by
  simp only [powerKernel, Subgroup.mem_iInf]

/-- The class of `x ∈ Kˣ` lies in `Sha¹_T(K, μ_n)` exactly when `x` is an `n`-th power in `K_vˣ` for
every place `v ∉ T`. -/
theorem powerClassHom_mem_powerKernel_iff {n : ℕ} {T : Set (Place K)} (x : Kˣ) :
    powerClassHom Kˣ n x ∈ powerKernel n T ↔
      ∀ v ∉ T, Units.map (algebraMap K v.Completion).toMonoidHom x ∈
        (powMonoidHom n : v.Completionˣ →* v.Completionˣ).range := by
  simp only [mem_powerKernel_iff, powerClassHom_mem_ker_powerClassMap_iff,
    powerSubgroup_eq_range_powMonoidHom, RingHom.toMonoidHom_eq_coe]

/-- Allowing more exceptional places enlarges `Sha¹_T(K, μ_n)`. -/
theorem powerKernel_mono {n : ℕ} {T T' : Set (Place K)} (h : T ⊆ T') :
    powerKernel (K := K) n T ≤ powerKernel n T' :=
  fun _ hq ↦ mem_powerKernel_iff.2 fun v hv ↦ mem_powerKernel_iff.1 hq v fun hT ↦ hv (h hT)

/-- For `m ∣ n`, the reduction `Kˣ ⧸ (Kˣ)ⁿ → Kˣ ⧸ (Kˣ)ᵐ` maps `Sha¹_T(K, μ_n)` to
`Sha¹_T(K, μ_m)`. -/
theorem powerClassReduce_mem_powerKernel {m n : ℕ} (h : m ∣ n) {T : Set (Place K)}
    {q : powerClassQuotient Kˣ n} (hq : q ∈ powerKernel n T) :
    powerClassReduce h q ∈ powerKernel m T :=
  mem_powerKernel_iff.2 fun v hv ↦
    powerClassReduce_mem_ker_powerClassMap h (mem_powerKernel_iff.1 hq v hv)

/-- An element of `Kˣ` whose class lies in `Sha¹_T(K, μ_n)` is an `n`-th power at the finite places
outside `T`. -/
private theorem forall_mem_range_of_powerClassHom_mem_powerKernel {n : ℕ} {T : Set (Place K)}
    {x : Kˣ} (hx : powerClassHom Kˣ n x ∈ powerKernel n T) :
    ∀ v ∉ Sum.inl ⁻¹' T, Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
      (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range :=
  fun v hv ↦ (powerClassHom_mem_powerKernel_iff x).1 hx (.inl v) hv

/-- For `n = 0`, the classes of `Kˣ ⧸ (Kˣ)⁰` that are `0`-th powers at one finite place are
trivial. -/
private theorem powerKernel_zero_eq_bot {T : Set (Place K)} (hT : T.Finite) :
    powerKernel (K := K) 0 T = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := powerClassHom_surjective Kˣ 0 q
  rw [eq_one_of_forall_mem_range_powMonoidHom_zero (hT.preimage Sum.inl_injective.injOn)
    (forall_mem_range_of_powerClassHom_mem_powerKernel hq), map_one]

/-- **Grunwald–Wang outside the exceptional case.** Let `T` be a finite set of places of a number
field `K`. If `8 ∤ n` or `K` is not exceptional, then `Sha¹_T(K, μ_n)` is trivial: a class of
`Kˣ ⧸ (Kˣ)ⁿ` that is trivial in `K_vˣ ⧸ (K_vˣ)ⁿ` for every place `v ∉ T` is trivial. -/
theorem powerKernel_eq_bot {n : ℕ} (h : ¬ 8 ∣ n ∨ ¬ IsExceptional K) {T : Set (Place K)}
    (hT : T.Finite) : powerKernel n T = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact powerKernel_zero_eq_bot hT
  refine (Subgroup.eq_bot_iff_forall _).2 fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := powerClassHom_surjective Kˣ n q
  have hx := forall_mem_range_of_powerClassHom_mem_powerKernel hq
  refine (Units.powerClassHom_eq_one_iff_exists_pow _).2 <|
    Chebotarev.exists_pow_eq_of_forall_adicCompletion hn h
      (hT.preimage Sum.inl_injective.injOn) fun w hw _ ↦ ?_
  obtain ⟨c, hc⟩ := hx w hw
  exact ⟨c, by simpa using congrArg Units.val hc⟩

/-- **The Grunwald–Wang alternative.** Let `T` be a finite set of places of a number field `K`.
The group `Sha¹_T(K, μ_n)` of classes of `Kˣ ⧸ (Kˣ)ⁿ` that are trivial in `K_vˣ ⧸ (K_vˣ)ⁿ` for
every place `v ∉ T` has one or two elements.

It has one element if `8 ∤ n` or `K` is not exceptional (`powerKernel_eq_bot`). For `K = ℚ`,
`n = 8` and `T = {2}` it has two, the class of `16` being nontrivial. -/
theorem natCard_powerKernel_eq_one_or_eq_two (n : ℕ) {T : Set (Place K)} (hT : T.Finite) :
    Nat.card (powerKernel n T) = 1 ∨ Nat.card (powerKernel n T) = 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [powerKernel_zero_eq_bot hT, Subgroup.card_bot]
    exact .inl rfl
  by_cases hK : IsExceptional K
  swap
  · rw [powerKernel_eq_bot (.inr hK) hT, Subgroup.card_bot]
    exact .inl rfl
  obtain ⟨r, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  set Sha := powerKernel (2 ^ r * m) T
  -- Over `E = K(μ₄)`, the kernel `H` on `2 ^ r`-th power classes has at most two elements.
  let E := CyclotomicField 4 K
  have : NumberField E := IsCyclotomicExtension.numberField {4} K E
  have hi : ∃ i : E, i ^ 2 = -1 := ⟨_, (IsCyclotomicExtension.zeta_spec 4 K E).sq_eq_neg_one⟩
  obtain ⟨ρ, hρinv, hρfix⟩ := hK.exists_apply_eq_inv_and_mem_range_of_apply_eq E
  have hE := natCard_ker_powerClassMap_eq_one_or_eq_two (n := 2 ^ r) hρfix (hρinv r)
  set H := (powerClassMap (2 ^ r) (Units.map (algebraMap K E : K →* E))).ker
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  -- The `2 ^ r`-part of a class of `Sha` lies in `H`.
  have hle : ∀ q ∈ powerKernel (2 ^ r) T, q ∈ H := by
    intro q hq
    obtain ⟨x, rfl⟩ := powerClassHom_surjective Kˣ _ q
    rw [powerClassHom_mem_ker_powerClassMap_iff, powerSubgroup_eq_range_powMonoidHom,
      ← RingHom.toMonoidHom_eq_coe]
    exact map_mem_range_powMonoidHom_of_sq_eq_neg_one hi (hT.preimage Sum.inl_injective.injOn)
      (forall_mem_range_of_powerClassHom_mem_powerKernel hq)
  -- The `m`-part of every class of `Sha` is trivial, so a class is determined by its `2 ^ r`-part.
  have h2 : 2 ^ r ∣ 2 ^ r * m := dvd_mul_right _ _
  have hm' : m ∣ 2 ^ r * m := dvd_mul_left _ _
  have hodd : ∀ q : Sha, powerClassReduce hm' (q : powerClassQuotient Kˣ (2 ^ r * m)) = 1 := by
    intro q
    have hm8 : ¬ 8 ∣ m := fun h8 ↦ by
      obtain ⟨k, rfl⟩ := hm
      omega
    simpa [powerKernel_eq_bot (.inl hm8) hT] using
      powerClassReduce_mem_powerKernel hm' q.property
  let f : Sha → H := fun q ↦ ⟨powerClassReduce h2 q,
    hle _ (powerClassReduce_mem_powerKernel h2 q.property)⟩
  have hf : Function.Injective f := fun q₁ q₂ h ↦ Subtype.ext <|
    (powerClassReduce_eq_and_powerClassReduce_eq_iff
      ((Nat.coprime_two_left.2 hm).pow_left r).lcm_eq_mul h2 hm').1
      ⟨congrArg Subtype.val h, (hodd q₁).trans (hodd q₂).symm⟩
  have : Finite Sha := Finite.of_injective f hf
  have h0 : 0 < Nat.card Sha := Nat.card_pos
  have hc := Nat.card_le_card_of_injective f hf
  omega

end NumberField
