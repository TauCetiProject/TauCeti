/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Algebra.AddCircle
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Kummer.Basic
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.RelationSetting
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.KrullTopology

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
Relations stand for the restrictions to `U` of the dual Selmer classes, so `ψ` is the function on
`Gal(Ω/E)` given by a dual Selmer class.

In the motivating case `E` is a CM field, `K = F` its maximal real subfield, `Ω` an algebraic
closure, `M = (ℤ/ℓ^ν)((cyc⁺)^{-e})` for the extension `cyc⁺` of the cyclotomic character `cyc` of
`Gal(Ω/E)` that is trivial at a complex conjugation `c`, `U = G_ν` the kernel of `cyc` modulo
`ℓ ^ ν`, and `D` the setting with local conditions above `ℓ` and below a finite family of split
places; here `D` is any relation setting. If `Gal(Ω/E)` acts on `M` through `cyc^{-e}`, its
elements with `cyc ≡ 1 mod ℓ ^ ν` lie in `U`, and some `c ∈ Gal(Ω/K)` fixes `M` and inverts `ζ`, as
a complex conjugation does, then a Kummer map has Kummer type of exponent `e` for the conjugation
by `c` (`TauCeti.GaloisRep.HasKummerType`): it is locally constant, and on `G_ν` a homomorphism
negated by `c` that conjugation by `g` multiplies by `cyc(g) ^ (e + 1)`. Read through `ψ`, the
reciprocity law of the relation `y` at split primes whose Frobenius elements come from
`Gal(Ω/E)` is `∑ j, z(γ_j) ψ(φ_j) = 0` for every Selmer cocycle `z` of `D`.

## Main definitions

* `TauCeti.GaloisRep.IsKummerMap`: `ψ` is a Kummer map off `T` for the relation setting `D`.

## Main results

* `TauCeti.GaloisRep.IsKummerMap.hasKummerType`: a Kummer map has Kummer type.
* `TauCeti.GaloisRep.IsKummerMap.sum_mul_eq_zero`: the reciprocity law at split primes, in terms
  of the Kummer map.

## Provenance

Adapted from `New.Selmer.IsKummerMap` and `New.Selmer.IsKummerMap.hasKummerType` in
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/KummerMaps.lean
(Apache 2.0, Copyright 2026 Anthropic, PBC). There `Ω` is the algebraic closure of `ℚ`, `E` a CM
field with a primitive `5040`-th root of unity, `K` its maximal real subfield, `c` a fixed complex
conjugation and `D` the setting `New.Selmer.kummerSetting` for a family of split places; here the
tower, the relation setting, the action on `ℤ/ℓ^ν` and `c` are arbitrary, and the properties of
`D` that the proof uses are hypotheses. The reciprocity law there,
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

variable [Fact ℓ.Prime] {D : RelationSetting (K := K) (Ω := Ω) (ZMod (ℓ ^ ν)) (ℓ ^ ν)}
  {T : Finset (HeightOneSpectrum (𝓞 K))} {ψ : Gal(Ω/E) → ZMod (ℓ ^ ν)}

/-- **Kummer maps have Kummer type.** Let `χ` be the cyclotomic character of `Gal(Ω/E)` modulo
`ℓ ^ ν`. Suppose `Gal(Ω/E)` acts on `ℤ/ℓ^ν` through `χ ^ (-e)`, the kernel of `χ` lies in the
subgroup `U` of `D`, and `c ∈ Gal(Ω/K)` fixes `ℤ/ℓ^ν` and inverts the root of unity of `D`. Then a
Kummer map `ψ` is locally constant and, on the kernel of `χ`, a homomorphism negated by the
conjugation by `c` and multiplied by `χ(g) ^ (e + 1)` under the conjugation by `g`. The field `Ω`
need not contain all `ℓ`-power roots of unity: if it does not, `χ` is trivial. -/
theorem hasKummerType [Normal K E]
    (hψ : IsKummerMap D T ψ) (e : ℕ)
    (hM : ∀ (g : Gal(Ω/E)) (a : ZMod (ℓ ^ ν)), AlgEquiv.restrictScalarsHom K g • a =
      (((cyclotomicCharacterModPow ℓ E Ω ν g)⁻¹ ^ e : (ZMod (ℓ ^ ν))ˣ) : ZMod (ℓ ^ ν)) * a)
    (hU : ∀ g : Gal(Ω/E), cyclotomicCharacterModPow ℓ E Ω ν g = 1 →
      AlgEquiv.restrictScalarsHom K g ∈ D.subgroup)
    (c : Gal(Ω/K)) (hcM : ∀ a : ZMod (ℓ ^ ν), c • a = a) (hcζ : c D.root = D.root⁻¹) :
    HasKummerType ℓ (c := c.toRingEquiv) (τ := (c.restrictNormal E).toRingEquiv)
      (fun x ↦ (c.restrictNormal_commutes E x).symm) ν e ψ := by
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
    rw [hy.map_conj σ k hk _ (hU a ha), hyψ, ← nsmul_eq_mul, map_nsmul]
  have h_add {a b : Gal(Ω/E)} (ha : cyclotomicCharacterModPow ℓ E Ω ν a = 1)
      (hb : cyclotomicCharacterModPow ℓ E Ω ν b = 1) : ψ (a * b) = ψ a + ψ b := by
    apply ZMod.toRatAddCircle_injective
    rw [map_add, h_val, h_val, h_val, map_mul, hy.map_mul_eq_add _ (hU a ha) _ (hU b hb)]
    rfl
  refine ⟨?_, h_add, fun {a} ha ↦ ?_, fun g a ha ↦ ?_⟩
  · refine .desc ψ (ZMod.toRatAddCircle (ℓ ^ ν)) ?_ (ZMod.toRatAddCircle_injective _)
    rw [Function.comp_def, funext h_val]
    exact ((hy.isLocallyConstant.comp_continuous
      (AlgEquiv.continuous_restrictScalarsHom K E Ω)).comp fun f ↦ f 1 :)
  · -- `c` inverts `ζ`, so it acts on the values by `ℓ ^ ν - 1`, which is `-1` modulo `ℓ ^ ν`.
    have h_pos : 1 ≤ ℓ ^ ν := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have hk : c D.root = D.root ^ (ℓ ^ ν - 1) := by
      rw [hcζ, eq_comm, ← mul_eq_one_iff_eq_inv₀ (D.isPrimitiveRoot_root.ne_zero (NeZero.ne _)),
        pow_sub_one_mul (NeZero.ne _), D.isPrimitiveRoot_root.pow_eq_one]
    apply ZMod.toRatAddCircle_injective
    rw [h_val, AlgEquiv.restrictScalarsHom_algAutCongr, h_conj c _ hk ha,
      inv_smul_eq_iff.2 (hcM 1).symm, Nat.cast_sub h_pos, ZMod.natCast_self]
    simp
  by_cases H : ∀ i, ∃ ζ : Ω, IsPrimitiveRoot ζ (ℓ ^ i)
  · -- `g` acts on `ζ` by `χ(g)` and on the module by `χ(g) ^ (-e)`.
    have (i : ℕ) : HasEnoughRootsOfUnity Ω (ℓ ^ i) := ⟨H i, inferInstance⟩
    have hk : AlgEquiv.restrictScalarsHom K g D.root =
        D.root ^ (cyclotomicCharacterModPow ℓ E Ω ν g : ZMod (ℓ ^ ν)).val :=
      cyclotomicCharacterModPow_spec g D.isPrimitiveRoot_root.pow_eq_one
    apply ZMod.toRatAddCircle_injective
    rw [h_val, map_mul, map_mul, map_inv, h_conj _ _ hk ha, ← map_inv, hM, ZMod.natCast_zmod_val,
      pow_succ']
    simp [mul_assoc]
  · -- Otherwise `χ` is trivial, so `ψ` is additive on `Gal(Ω/E)` and invariant under conjugation.
    have h1 (b : Gal(Ω/E)) : cyclotomicCharacterModPow ℓ E Ω ν b = 1 :=
      cyclotomicCharacterModPow_eq_one_of_cyclotomicCharacter_eq_one
        (cyclotomicCharacter_eq_one_of_not_forall_isPrimitiveRoot ℓ H _)
    have h_one : ψ 1 = 0 := by simpa using h_add (h1 1) (h1 1)
    rw [h1, Units.val_one, one_pow, one_mul, h_add (h1 _) (h1 _), h_add (h1 _) (h1 _),
      add_right_comm, ← h_add (h1 _) (h1 _), mul_inv_cancel, h_one, zero_add]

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
  obtain ⟨y, hy, hyψ⟩ := hψ
  replace hy := RelationSetting.mem_relations.1 hy
  apply ZMod.toRatAddCircle_injective
  rw [map_sum, map_zero, ← hy.sum_eq_zero p hp hT z hz]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← hg j, hyψ]

end IsKummerMap

end TauCeti.GaloisRep
