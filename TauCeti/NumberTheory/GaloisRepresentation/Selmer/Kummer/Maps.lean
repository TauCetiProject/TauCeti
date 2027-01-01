/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Kummer.Basic
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.RelationSetting
import TauCeti.Algebra.Group.Subgroup.MapMul
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.FieldTheory.KrullTopology
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Kummer maps

Let `K ⊆ E ⊆ Ω` be a tower of fields with `K` a number field, `ℓ` a prime, `ν ≥ 0` and `M` the
group `ℤ/ℓ^ν` with an action of `Gal(Ω/K)`. Let `D` be a relation setting over `K` for `M` and
the modulus `ℓ ^ ν` (`TauCeti.GaloisRep.RelationSetting`), with its primitive `ℓ ^ ν`-th root of
unity `ζ` and its open normal subgroup `U`, and let `T` be a finite set of finite places of `K`.
A **Kummer map** (`TauCeti.GaloisRep.IsKummerMap`) off `T` is a function
`ψ : Gal(Ω/E) → ℤ/ℓ^ν` read off a relation `y` off `T`
(`TauCeti.GaloisRep.RelationSetting.relations`) restricted to `Gal(Ω/E)`: the character `y g` of
`M` is `a ↦ a ψ(g) / ℓ ^ ν` in `ℚ/ℤ` (`ZMod.toRatAddCircle`) for every `g ∈ Gal(Ω/E)`.
The motivation is the restriction to `U` of a dual Selmer class, which is such a relation; the
definition applies to any relation of `D`, whether or not it comes from a dual Selmer class.

In the motivating case `E` is a CM field, `K = F` its maximal real subfield, `Ω` an algebraic
closure, `M = (ℤ/ℓ^ν)((cyc⁺)^{-e})` for the extension `cyc⁺` of the cyclotomic character `cyc` of
`Gal(Ω/E)` that is trivial at a complex conjugation `c`, `U = G_ν` the kernel of `cyc` modulo
`ℓ ^ ν`, and `D` the setting with local conditions above `ℓ` and below a finite family of split
places; here `D` is any relation setting. Suppose `Gal(Ω/E)` acts on `M` through `cyc^{-e}`, its
elements with `cyc ≡ 1 mod ℓ ^ ν` lie in `U`, and some `c ∈ Gal(Ω/K)` fixes `M`, inverts `ζ`, as a
complex conjugation does, and maps `E` to itself, acting on it by a ring automorphism `τ` (`E/K`
need not be normal). Then a Kummer map has Kummer type of exponent `e` for the conjugation by `c`
(`TauCeti.GaloisRep.HasKummerType`): it is locally constant, and on `G_ν` a homomorphism negated
by `c` that conjugation by `g` multiplies by `cyc(g) ^ (e + 1)`. Read through `ψ`, the
reciprocity law of the relation `y` is the following: for a finite family of split primes of `D`
at distinct places outside `T`, with Frobenius elements `φ_j` coming from `g_j ∈ Gal(Ω/E)` and
tame generators `γ_j`, `∑ j, z(γ_j) ψ(g_j) = 0` for every Selmer cocycle `z` of `D` for these
places.

## Main definitions

* `TauCeti.GaloisRep.IsKummerMap`: `ψ` is a Kummer map off `T` for the relation setting `D`.

## Main results

* `TauCeti.GaloisRep.IsKummerMap.hasKummerType`: a Kummer map has Kummer type, under the
  hypotheses stated there.
* `TauCeti.GaloisRep.IsKummerMap.sum_mul_eq_zero`: the reciprocity law at split primes, in terms
  of the Kummer map.
* `TauCeti.GaloisRep.IsKummerMap.apply_eq_zero_of_notMem`: a Kummer map vanishes at the `g`
  whose restriction to `K` lies outside `U`.
* `TauCeti.GaloisRep.IsKummerMap.zero`, `.add`, `.neg`, `.mono`: the Kummer maps off `T` contain
  `0`, are closed under sums and negation, and are Kummer maps off every larger set.

## Provenance

Adapted from `New.Selmer.IsKummerMap` and `New.Selmer.IsKummerMap.hasKummerType` in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/KummerMaps.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC). There `Ω` is the algebraic closure of `ℚ`, `E` a CM
field with a primitive `5040`-th root of unity, `K` its maximal real subfield, `c` a fixed complex
conjugation and `D` the setting `New.Selmer.kummerSetting` for a family of split places; here `D`
is any relation setting, `E/K` need not be normal, the action on `ℤ/ℓ^ν` and `c` are constrained
only by the hypotheses of `TauCeti.GaloisRep.IsKummerMap.hasKummerType`, and the properties of `D`
that the proof uses are hypotheses. The reciprocity law there,
`New.Selmer.IsKummerMap.sum_eq_zero`, is stated for even classes in that setting;
`TauCeti.GaloisRep.IsKummerMap.sum_mul_eq_zero` is the step of its proof that holds in any
relation setting.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} {K E Ω : Type*} [Field K] [NumberField K] [Field E] [Field Ω]
  [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω] {ν : ℕ}
  [DistribMulAction Gal(Ω/K) (ZMod (ℓ ^ ν))]

/-- A **Kummer map** off `T` for the relation setting `D` over `K`, for the module `ℤ/ℓ^ν`: a
function `ψ : Gal(Ω/E) → ℤ/ℓ^ν` such that some relation `y` off `T` has, at every `g ∈ Gal(Ω/E)`,
the character `a ↦ a ψ(g) / ℓ ^ ν` of `ℤ/ℓ^ν`. -/
def IsKummerMap (D : RelationSetting (K := K) (Ω := Ω) (ZMod (ℓ ^ ν)) (ℓ ^ ν))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)) : Prop :=
  ∃ y ∈ D.relations T, ∀ (g : Gal(Ω/E)) (a : ZMod (ℓ ^ ν)),
    y (AlgEquiv.restrictScalarsHom K g) a = ZMod.toRatAddCircle (ℓ ^ ν) (a * ψ g)

/-- A Kummer map is a function read off a relation restricted to `Gal(Ω/E)`. -/
theorem isKummerMap_def {D : RelationSetting (K := K) (Ω := Ω) (ZMod (ℓ ^ ν)) (ℓ ^ ν)}
    {T : Finset (HeightOneSpectrum (𝓞 K))} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)} :
    IsKummerMap D T ψ ↔ ∃ y ∈ D.relations T, ∀ (g : Gal(Ω/E)) (a : ZMod (ℓ ^ ν)),
      y (AlgEquiv.restrictScalarsHom K g) a = ZMod.toRatAddCircle (ℓ ^ ν) (a * ψ g) :=
  (Iff.rfl)

namespace IsKummerMap

variable {D : RelationSetting (K := K) (Ω := Ω) (ZMod (ℓ ^ ν)) (ℓ ^ ν)}
  {T : Finset (HeightOneSpectrum (𝓞 K))} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)}

/-- **Kummer maps have Kummer type.** Let `χ` be the cyclotomic character of `Gal(Ω/E)` modulo
`ℓ ^ ν`. Suppose `Gal(Ω/E)` acts on `ℤ/ℓ^ν` through `χ ^ (-e)`, the kernel of `χ` lies in the
subgroup `U` of `D`, and `c ∈ Gal(Ω/K)` fixes `ℤ/ℓ^ν`, inverts the root of unity of `D` and maps
`E` to itself, acting on it by the ring automorphism `τ` (`E/K` need not be normal). Then a Kummer
map `ψ` is locally constant and, on the kernel of `χ`, a homomorphism negated by the conjugation by
`c` and multiplied by `χ(g) ^ (e + 1)` under the conjugation by `g`. The field `Ω` need not contain
all `ℓ`-power roots of unity: if it does not, `χ` is trivial. -/
theorem hasKummerType [Fact ℓ.Prime] (hψ : IsKummerMap D T ψ) (e : ℕ)
    (hM : ∀ (g : Gal(Ω/E)) (a : ZMod (ℓ ^ ν)), AlgEquiv.restrictScalarsHom K g • a =
      (((cyclotomicCharacterModPow ℓ E Ω ν g)⁻¹ ^ e : (ZMod (ℓ ^ ν))ˣ) : ZMod (ℓ ^ ν)) * a)
    (hU : ∀ g : Gal(Ω/E), cyclotomicCharacterModPow ℓ E Ω ν g = 1 →
      AlgEquiv.restrictScalarsHom K g ∈ D.subgroup)
    (c : Gal(Ω/K)) (hcM : ∀ a : ZMod (ℓ ^ ν), c • a = a) (hcζ : c D.root = D.root⁻¹)
    {τ : E ≃+* E} (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (τ x)) :
    HasKummerType ℓ (c := c.toRingEquiv) hc ν e ψ := by
  obtain ⟨y, hy, hyψ⟩ := hψ
  replace hy := RelationSetting.mem_relations.1 hy
  have h_val (g : Gal(Ω/E)) :
      ZMod.toRatAddCircle (ℓ ^ ν) (ψ g) = y (AlgEquiv.restrictScalarsHom K g) 1 := by
    rw [hyψ, one_mul]
  -- Conjugation by `σ`, with `σ ζ = ζ ^ k`, multiplies the value by `k` and twists the module.
  have h_conj (σ : Gal(Ω/K)) (k : ℕ) (hk : σ D.root = D.root ^ k) {a : Gal(Ω/E)}
      (ha : cyclotomicCharacterModPow ℓ E Ω ν a = 1) :
      y (σ * AlgEquiv.restrictScalarsHom K a * σ⁻¹) 1 =
        ZMod.toRatAddCircle (ℓ ^ ν) ((k : ZMod (ℓ ^ ν)) * ((σ⁻¹ • (1 : ZMod (ℓ ^ ν))) * ψ a)) := by
    rw [hy.map_conj σ k hk _ (hU a ha), hyψ, ZMod.nsmul_toRatAddCircle]
  have h_add {a b : Gal(Ω/E)} (ha : cyclotomicCharacterModPow ℓ E Ω ν a = 1)
      (hb : cyclotomicCharacterModPow ℓ E Ω ν b = 1) : ψ (a * b) = ψ a + ψ b := by
    apply ZMod.toRatAddCircle_injective
    rw [map_add, h_val, h_val, h_val, map_mul, hy.map_mul_eq_add _ (hU a ha) _ (hU b hb),
      add_apply]
  refine ⟨?_, h_add, fun {a} ha ↦ ?_, fun g a ha ↦ ?_⟩
  · refine .desc ψ (ZMod.toRatAddCircle (ℓ ^ ν)) ?_ (ZMod.toRatAddCircle_injective _)
    rw [Function.comp_def, funext h_val]
    exact ((hy.isLocallyConstant.comp_continuous
      (AlgEquiv.continuous_restrictScalarsHom K E Ω)).comp fun f ↦ f 1 :)
  · -- `c` inverts `ζ`, so its cyclotomic character is `-1`, and it acts on the values by `-1`.
    have hk := (D.isPrimitiveRoot_root.autToPow_spec K c).symm
    -- `AlgEquiv.restrictScalarsHom_algAutCongr` needs `E/K` normal; here `c` acts on `E` by `τ`.
    have h_restr : AlgEquiv.restrictScalarsHom K (τ.algAutCongr c.toRingEquiv hc a) =
        c * AlgEquiv.restrictScalarsHom K a * c⁻¹ :=
      AlgEquiv.ext fun x ↦ by simp [RingEquiv.algAutCongr_apply]
    apply ZMod.toRatAddCircle_injective
    rw [h_val, h_restr, h_conj c _ hk ha, inv_smul_eq_iff.2 (hcM 1).symm, ZMod.natCast_zmod_val,
      (D.isPrimitiveRoot_root.autToPow_eq_neg_one_iff c).2 hcζ]
    simp
  by_cases H : ∀ i, ∃ ζ : Ω, IsPrimitiveRoot ζ (ℓ ^ i)
  · -- `g` acts on `ζ` by `χ(g)` and on the module by `χ(g) ^ (-e)`.
    have (i : ℕ) : HasEnoughRootsOfUnity Ω (ℓ ^ i) := ⟨H i, inferInstance⟩
    have hk : AlgEquiv.restrictScalarsHom K g D.root =
        D.root ^ (cyclotomicCharacterModPow ℓ E Ω ν g : ZMod (ℓ ^ ν)).val :=
      cyclotomicCharacterModPow_spec g D.isPrimitiveRoot_root.pow_eq_one
    -- `g⁻¹` acts on the module by `χ(g) ^ e`.
    have h_inv_smul : (AlgEquiv.restrictScalarsHom K g)⁻¹ • (1 : ZMod (ℓ ^ ν)) =
        (cyclotomicCharacterModPow ℓ E Ω ν g : ZMod (ℓ ^ ν)) ^ e := by
      rw [← map_inv, hM, map_inv, inv_inv, mul_one, Units.val_pow_eq_pow_val]
    apply ZMod.toRatAddCircle_injective
    rw [h_val, map_mul, map_mul, map_inv, h_conj _ _ hk ha, h_inv_smul]
    simp [pow_succ', mul_assoc]
  · -- Otherwise `χ` is trivial, so `ψ` is additive on `Gal(Ω/E)` and invariant under conjugation.
    have h1 (b : Gal(Ω/E)) : cyclotomicCharacterModPow ℓ E Ω ν b = 1 :=
      cyclotomicCharacterModPow_eq_one_of_cyclotomicCharacter_eq_one
        (cyclotomicCharacter_eq_one_of_not_forall_isPrimitiveRoot ℓ H _)
    have h_add' (a b : Gal(Ω/E)) : ψ (a * b) = ψ a + ψ b := h_add (h1 a) (h1 b)
    have h_inv : ψ g⁻¹ = -ψ g := by
      rw [eq_neg_iff_add_eq_zero, ← h_add', inv_mul_cancel,
        TauCeti.apply_one_of_apply_mul (N := ⊤) fun a _ b _ ↦ h_add' a b]
    simp [h1, h_add', h_inv]

/-- **The reciprocity law** for a Kummer map `ψ` off `T`: for a finite family of split primes of
`D` at distinct places outside `T`, with Frobenius elements `φ_j` coming from `g_j ∈ Gal(Ω/E)` and
tame generators `γ_j`, and every Selmer cocycle `z` of `D` for these places,
`∑ j, z(γ_j) ψ(g_j) = 0`. -/
theorem sum_mul_eq_zero (hψ : IsKummerMap D T ψ) {J : Type*} [Fintype J]
    (p : J → SplitPrime (ℓ ^ ν) D.root D.subgroup) (hp : Function.Injective fun j ↦ (p j).prime)
    (hT : ∀ j, (p j).prime ∉ T) (g : J → Gal(Ω/E))
    (hg : ∀ j, AlgEquiv.restrictScalarsHom K (g j) = (p j).frob) {z : Gal(Ω/K) → ZMod (ℓ ^ ν)}
    (hz : z ∈ selmerCocycles (ZMod (ℓ ^ ν)) D.place D.allowed (Set.range fun j ↦ (p j).prime)) :
    ∑ j, z (p j).tameGenerator * ψ (g j) = 0 := by
  have : NeZero (ℓ ^ ν) := ⟨D.pos.ne'⟩
  obtain ⟨y, hy, hyψ⟩ := hψ
  replace hy := RelationSetting.mem_relations.1 hy
  apply (ZMod.toRatAddCircle_eq_zero (ℓ ^ ν)).mp
  rw [map_sum, ← hy.sum_eq_zero p hp hT z hz]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← hg j, hyψ]

/-- A Kummer map vanishes at every `g ∈ Gal(Ω/E)` whose restriction to `K` lies outside the
subgroup `U` of `D`. -/
theorem apply_eq_zero_of_notMem (hψ : IsKummerMap D T ψ) {g : Gal(Ω/E)}
    (hg : AlgEquiv.restrictScalarsHom K g ∉ D.subgroup) : ψ g = 0 := by
  have : NeZero (ℓ ^ ν) := ⟨D.pos.ne'⟩
  obtain ⟨y, hy, hyψ⟩ := hψ
  rw [← ZMod.toRatAddCircle_eq_zero (ℓ ^ ν), ← one_mul (ψ g), ← hyψ,
    (RelationSetting.mem_relations.1 hy).eq_zero_of_notMem _ hg, zero_apply]

/-- The zero map is a Kummer map, for the zero relation. -/
theorem zero : IsKummerMap D T (0 : Gal(Ω/E) → ZMod (ℓ ^ ν)) :=
  ⟨0, zero_mem _, fun _ _ ↦ by simp⟩

/-- The sum of two Kummer maps off `T` is a Kummer map off `T`, for the sum of the relations. -/
theorem add {ψ' : Gal(Ω/E) → ZMod (ℓ ^ ν)} (hψ : IsKummerMap D T ψ) (hψ' : IsKummerMap D T ψ') :
    IsKummerMap D T (ψ + ψ') := by
  obtain ⟨y, hy, hyψ⟩ := hψ
  obtain ⟨y', hy', hyψ'⟩ := hψ'
  exact ⟨y + y', add_mem hy hy', fun g a ↦ by
    rw [Pi.add_apply, add_apply, hyψ, hyψ', Pi.add_apply, mul_add, map_add]⟩

/-- The negation of a Kummer map off `T` is a Kummer map off `T`, for the negated relation. -/
theorem neg (hψ : IsKummerMap D T ψ) : IsKummerMap D T (-ψ) := by
  obtain ⟨y, hy, hyψ⟩ := hψ
  exact ⟨-y, neg_mem hy, fun g a ↦ by
    rw [Pi.neg_apply, neg_apply, hyψ, Pi.neg_apply, mul_neg, map_neg]⟩

/-- A Kummer map off `T` is a Kummer map off every larger set `T'`. -/
theorem mono {T' : Finset (HeightOneSpectrum (𝓞 K))} (hψ : IsKummerMap D T ψ) (h : T ⊆ T') :
    IsKummerMap D T' ψ := by
  obtain ⟨y, hy, hyψ⟩ := hψ
  exact ⟨y, RelationSetting.relations_mono h hy, hyψ⟩

end IsKummerMap

end TauCeti.GaloisRep
