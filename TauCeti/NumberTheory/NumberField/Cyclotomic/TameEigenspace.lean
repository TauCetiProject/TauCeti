/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Data.ZMod.RootsOfUnity
public import TauCeti.NumberTheory.NumberField.Cyclotomic.ClassGroupAction
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import TauCeti.Data.ZMod.OrderOf
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.GroupTheory.Exponent
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Tame eigenspaces of cyclotomic class groups

Let `p` be a prime, `r ≠ 0`, and `K` the `p ^ r`-th cyclotomic field, with Galois group
`(ZMod (p ^ r))ˣ` acting on ideal classes covariantly, `σ_a [𝔞] = [σ_a 𝔞]`. The `(p - 1)`-th roots
of unity form a subgroup `Δ_r` of `(ZMod (p ^ r))ˣ`, which reduction modulo `p` identifies with
`(ZMod p)ˣ` (`ZMod.rootsOfUnityPrimePowEquivUnits`). Through this identification `(ZMod p)ˣ` acts
on the `p`-adic class tensor `ℤ_p ⊗ Cl(K)`.

For a character `ω : (ZMod p)ˣ →* ℤ_pˣ`, typically the Teichmüller character, and an integer `i`,
the tame `ω^i`-eigenspace `A^(i)` is the submodule of `ℤ_p ⊗ Cl(K)` on which every `a ∈ Δ_r` acts
by the scalar `ω(a mod p)^i`, and the tame projector is

`e_i = (p - 1)⁻¹ ∑_{a ∈ Δ_r} ω(a mod p)^(-i) σ_a`,

where `(p - 1)⁻¹` is the inverse of the unit `p - 1` of `ℤ_p`. The inverse power belongs to the
coefficient; the image of `e_i` is `A^(i)`, on which `Δ_r` acts through `ω^i`. Both depend only on
`i` modulo `p - 1`. When `ω` is injective, as the Teichmüller character is, the projectors `e_i`
for `i` modulo `p - 1` are orthogonal idempotents summing to the identity, so `ℤ_p ⊗ Cl(K)` is the
internal direct sum of the `A^(i)`; this needs neither bases nor cyclicity of any component.

Only the tame subgroup enters these definitions. The wild part of `(ZMod (p ^ r))ˣ`, of `p`-power
order, is not projected away: every Galois automorphism commutes with each `e_i` and preserves each
`A^(i)`.

## Main definitions

* `TauCeti.cyclotomicClassTameAction p r K`: the representation of `(ZMod p)ˣ` on
  `ℤ_p ⊗ Cl(K)` through the `(p - 1)`-th roots of unity modulo `p ^ r`.
* `TauCeti.cyclotomicClassEigenspace p r K ω i`: the tame `ω^i`-eigenspace.
* `TauCeti.cyclotomicClassProjector p r K ω i`: the tame projector `e_i`.

## Main results

* `TauCeti.cyclotomicClassTameAction_neg_one`: at odd primes the tame action of `-1` is
  complex conjugation.
* `TauCeti.mem_cyclotomicClassEigenspace_iff`, `TauCeti.cyclotomicClassEigenspace_eq_iInf_ker`:
  the eigenspace is cut out by `σ_a x = ω(a mod p)^i x` for the `(p - 1)`-th roots of unity `a`.
* `TauCeti.cyclotomicClassEigenspace_one_eq_charEigenspace`: at level one the tame eigenspace is
  an eigenspace of the whole Galois group.
* `TauCeti.cyclotomicClassProjector_eq_sum`: the formula for `e_i`.
* `TauCeti.range_cyclotomicClassProjector`, `TauCeti.cyclotomicClassProjector_apply_eq_self_iff`:
  the image of `e_i` is `A^(i)`, which is the set of vectors `e_i` fixes.
* `TauCeti.cyclotomicClassEigenspace_def`, `TauCeti.cyclotomicClassProjector_def`: the eigenspace
  and the projector are those of the character `ω ^ i` of the tame action, so the general
  `Representation.charEigenspace` and `TauCeti.charIdempotent` API applies to them.
* `TauCeti.cyclotomicClassEigenspace_eq_of_modEq`, `TauCeti.cyclotomicClassProjector_eq_of_modEq`:
  both depend only on `i` modulo `p - 1`.
* `TauCeti.cyclotomicClassProjector_mul_of_not_modEq`,
  `TauCeti.sum_range_cyclotomicClassProjector`: for injective `ω`, the projectors are orthogonal
  and sum to the identity.
* `TauCeti.isInternal_cyclotomicClassEigenspace`: for injective `ω`, the tame decomposition
  `ℤ_p ⊗ Cl(K) = ⨁_{i mod p - 1} A^(i)`, the case of the tame action in
  `Representation.isInternal_charEigenspace_pow`.
* `TauCeti.cyclotomicClassAction_apply_mem_cyclotomicClassEigenspace`,
  `TauCeti.commute_cyclotomicClassProjector_cyclotomicClassAction`: the Galois action commutes
  with the projectors and preserves the eigenspaces.

## References

* R. Sharifi, *Iwasawa theory*, Definition 2.8.1, Notation 2.8.3, Propositions 2.8.4 and 2.8.6,
  and §4.4.
* L. C. Washington, *Introduction to cyclotomic fields*, §6.3.
-/

public noncomputable section

open NumberField
open scoped TensorProduct

namespace TauCeti

variable (p r : ℕ) [Fact p.Prime] [NeZero r] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p ^ r} ℚ K]

/-- **The tame action** of `(ZMod p)ˣ` on the `p`-adic class tensor of the `p ^ r`-th cyclotomic
field `K`: a unit `b` acts by `σ_a`, where `a` is the unique `(p - 1)`-th root of unity modulo
`p ^ r` reducing to `b` modulo `p`. -/
def cyclotomicClassTameAction :
    Representation ℤ_[p] (ZMod p)ˣ (ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :=
  (cyclotomicClassAction ℤ_[p] (p ^ r) K).comp
    ((rootsOfUnity (p - 1) (ZMod (p ^ r))).subtype.comp
      (ZMod.rootsOfUnityPrimePowEquivUnits p r).symm.toMonoidHom)

/-- **The tame `ω^i`-eigenspace** of the `p`-adic class tensor of the `p ^ r`-th cyclotomic field
`K`: the submodule on which every `(p - 1)`-th root of unity `a` modulo `p ^ r` acts by the scalar
`ω(a mod p)^i` (`TauCeti.mem_cyclotomicClassEigenspace_iff`). -/
def cyclotomicClassEigenspace (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ) :
    Submodule ℤ_[p] (ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :=
  (cyclotomicClassTameAction p r K).charEigenspace (ω ^ i)

/-- **The tame projector** `e_i = (p - 1)⁻¹ ∑_{a ∈ Δ_r} ω(a mod p)^(-i) σ_a` on the `p`-adic class
tensor of the `p ^ r`-th cyclotomic field `K`, where `Δ_r` is the group of `(p - 1)`-th roots of
unity modulo `p ^ r` (`TauCeti.cyclotomicClassProjector_eq_sum`). It is the character idempotent of
`ω^i` acting through the tame action, and its image is the `ω^i`-eigenspace
(`TauCeti.range_cyclotomicClassProjector`). -/
def cyclotomicClassProjector (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ) :
    Module.End ℤ_[p] (ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :=
  (cyclotomicClassTameAction p r K).asAlgebraHom (charIdempotent (ω ^ i))

variable {p r K}

/-- A unit `b` modulo `p` acts by `σ_a` for its lift `a` among the `(p - 1)`-th roots of unity. -/
theorem cyclotomicClassTameAction_apply (b : (ZMod p)ˣ) :
    cyclotomicClassTameAction p r K b =
      cyclotomicClassAction ℤ_[p] (p ^ r) K ((ZMod.rootsOfUnityPrimePowEquivUnits p r).symm b) :=
  (rfl)

/-- The reduction of a `(p - 1)`-th root of unity `a` modulo `p ^ r` acts by `σ_a`. -/
@[simp]
theorem cyclotomicClassTameAction_unitsMap (a : rootsOfUnity (p - 1) (ZMod (p ^ r))) :
    cyclotomicClassTameAction p r K (ZMod.unitsMap (dvd_pow_self p (NeZero.ne r)) a) =
      cyclotomicClassAction ℤ_[p] (p ^ r) K a := by
  rw [← ZMod.rootsOfUnityPrimePowEquivUnits_apply, cyclotomicClassTameAction_apply,
    MulEquiv.symm_apply_apply]

/-- For odd primes the tame action of `-1` agrees with complex conjugation. -/
@[simp]
theorem cyclotomicClassTameAction_neg_one (hp : p ≠ 2) :
    cyclotomicClassTameAction p r K (-1) = cyclotomicClassAction ℤ_[p] (p ^ r) K (-1) := by
  have hc : (-1 : (ZMod (p ^ r))ˣ) ∈ rootsOfUnity (p - 1) (ZMod (p ^ r)) :=
    (mem_rootsOfUnity _ _).mpr ((Fact.out : p.Prime).even_sub_one hp).neg_one_pow
  have hred : ZMod.unitsMap (dvd_pow_self p (NeZero.ne r)) (-1) = -1 := by
    rw [ZMod.unitsMap_def, Units.map_neg_one]
  simpa only [Subgroup.coe_mk, hred] using
    cyclotomicClassTameAction_unitsMap (K := K) (p := p) (r := r) ⟨-1, hc⟩

/-- The tame `ω^i`-eigenspace is the joint eigenspace of the character `ω ^ i` of the tame action,
so the general `Representation.charEigenspace` API applies to it. -/
theorem cyclotomicClassEigenspace_def (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ) :
    cyclotomicClassEigenspace p r K ω i =
      (cyclotomicClassTameAction p r K).charEigenspace (ω ^ i) :=
  (rfl)

/-- The tame projector `e_i` is the character idempotent of `ω ^ i` acting through the tame action,
so the general `TauCeti.charIdempotent` API applies to it. -/
theorem cyclotomicClassProjector_def (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ) :
    cyclotomicClassProjector p r K ω i =
      (cyclotomicClassTameAction p r K).asAlgebraHom (charIdempotent (ω ^ i)) :=
  (rfl)

/-- **The eigenvalue criterion.** A vector lies in the tame `ω^i`-eigenspace exactly when every
`(p - 1)`-th root of unity `a` modulo `p ^ r` acts on it by `ω(a mod p)^i`. -/
@[simp]
theorem mem_cyclotomicClassEigenspace_iff {ω : (ZMod p)ˣ →* ℤ_[p]ˣ} {i : ℤ}
    {x : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))} :
    x ∈ cyclotomicClassEigenspace p r K ω i ↔ ∀ a : rootsOfUnity (p - 1) (ZMod (p ^ r)),
      cyclotomicClassAction ℤ_[p] (p ^ r) K a x =
        ((ω (ZMod.unitsMap (dvd_pow_self p (NeZero.ne r)) a) ^ i : ℤ_[p]ˣ) : ℤ_[p]) • x := by
  rw [cyclotomicClassEigenspace, Representation.mem_charEigenspace_iff,
    (ZMod.rootsOfUnityPrimePowEquivUnits p r).toEquiv.forall_congr_left]
  simp [cyclotomicClassTameAction_apply]

/-- **The tame eigenspaces at level one.** At the prime level `p ^ 1` every unit modulo `p` is a
`(p - 1)`-th root of unity, so the tame `ω^i`-eigenspace is the eigenspace of the whole Galois
group `(ZMod (p ^ 1))ˣ` for the character `a ↦ ω(a mod p)^i`. -/
theorem cyclotomicClassEigenspace_one_eq_charEigenspace {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ 1} ℚ K] (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ) :
    cyclotomicClassEigenspace p 1 K ω i =
      Representation.charEigenspace (cyclotomicClassAction ℤ_[p] (p ^ 1) K)
        ((ω ^ i).comp (ZMod.unitsMap (dvd_pow_self p one_ne_zero))) := by
  ext x
  rw [mem_cyclotomicClassEigenspace_iff, Representation.mem_charEigenspace_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ by simpa using h a⟩
  have ha : a ∈ rootsOfUnity (p - 1) (ZMod (p ^ 1)) := by
    simpa [Nat.totient_prime (Fact.out : p.Prime)] using ZMod.pow_totient a
  simpa using h ⟨a, ha⟩

/-- The tame `ω^i`-eigenspace is the intersection, over the `(p - 1)`-th roots of unity `a`
modulo `p ^ r`, of the kernels of `σ_a - ω(a mod p)^i`. -/
theorem cyclotomicClassEigenspace_eq_iInf_ker (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ) :
    cyclotomicClassEigenspace p r K ω i =
      ⨅ a : rootsOfUnity (p - 1) (ZMod (p ^ r)),
        LinearMap.ker (cyclotomicClassAction ℤ_[p] (p ^ r) K a -
          ((ω (ZMod.unitsMap (dvd_pow_self p (NeZero.ne r)) a) ^ i : ℤ_[p]ˣ) : ℤ_[p]) •
            LinearMap.id) := by
  ext x
  simp [sub_eq_zero]

/-- **The formula for the tame projector**: `e_i = (p - 1)⁻¹ ∑_b ω(b)^(-i) σ_{a(b)}`, the sum
running over the units `b` modulo `p`, with `a(b)` the `(p - 1)`-th root of unity modulo `p ^ r`
reducing to `b`. The inverse of `p - 1` is that of a unit of `ℤ_p`. -/
theorem cyclotomicClassProjector_eq_sum (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ) :
    cyclotomicClassProjector p r K ω i =
      Ring.inverse ((p - 1 : ℕ) : ℤ_[p]) • ∑ b : (ZMod p)ˣ, ((ω b ^ (-i) : ℤ_[p]ˣ) : ℤ_[p]) •
        cyclotomicClassAction ℤ_[p] (p ^ r) K
          ((ZMod.rootsOfUnityPrimePowEquivUnits p r).symm b) := by
  rw [cyclotomicClassProjector, Representation.asAlgebraHom_charIdempotent,
    Nat.card_eq_fintype_card, ZMod.card_units]
  simp [cyclotomicClassTameAction_apply, zpow_neg]

/-- **Periodicity of the eigenspaces.** The tame `ω^i`-eigenspace depends only on `i` modulo
`p - 1`. -/
theorem cyclotomicClassEigenspace_eq_of_modEq (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) {i j : ℤ}
    (h : i ≡ j [ZMOD (p - 1 : ℕ)]) :
    cyclotomicClassEigenspace p r K ω i = cyclotomicClassEigenspace p r K ω j := by
  rw [← ZMod.exponent_units p] at h
  rw [cyclotomicClassEigenspace, cyclotomicClassEigenspace, ω.zpow_eq_zpow_of_modEq h]

/-- **Periodicity of the projectors.** The tame projector `e_i` depends only on `i` modulo
`p - 1`. -/
theorem cyclotomicClassProjector_eq_of_modEq (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) {i j : ℤ}
    (h : i ≡ j [ZMOD (p - 1 : ℕ)]) :
    cyclotomicClassProjector p r K ω i = cyclotomicClassProjector p r K ω j := by
  rw [← ZMod.exponent_units p] at h
  rw [cyclotomicClassProjector, cyclotomicClassProjector, ω.zpow_eq_zpow_of_modEq h]

/-- The tame projector `e_i` takes values in the tame `ω^i`-eigenspace. -/
theorem cyclotomicClassProjector_apply_mem (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ)
    (x : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :
    cyclotomicClassProjector p r K ω i x ∈ cyclotomicClassEigenspace p r K ω i :=
  (cyclotomicClassTameAction p r K).asAlgebraHom_charIdempotent_apply_mem _ x

/-- The tame projector `e_i` fixes the tame `ω^i`-eigenspace. -/
theorem cyclotomicClassProjector_apply_of_mem {ω : (ZMod p)ˣ →* ℤ_[p]ˣ} {i : ℤ}
    {x : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))} (hx : x ∈ cyclotomicClassEigenspace p r K ω i) :
    cyclotomicClassProjector p r K ω i x = x :=
  (cyclotomicClassTameAction p r K).asAlgebraHom_charIdempotent_apply_of_mem
    PadicInt.isUnit_natCard_units_zmod hx

/-- A vector is fixed by the tame projector `e_i` exactly when it lies in the tame
`ω^i`-eigenspace. -/
theorem cyclotomicClassProjector_apply_eq_self_iff {ω : (ZMod p)ˣ →* ℤ_[p]ˣ} {i : ℤ}
    {x : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))} :
    cyclotomicClassProjector p r K ω i x = x ↔ x ∈ cyclotomicClassEigenspace p r K ω i :=
  ⟨fun hx ↦ hx ▸ cyclotomicClassProjector_apply_mem ω i x, cyclotomicClassProjector_apply_of_mem⟩

/-- **The image of the tame projector** `e_i` is the tame `ω^i`-eigenspace. -/
@[simp]
theorem range_cyclotomicClassProjector (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ) :
    LinearMap.range (cyclotomicClassProjector p r K ω i) = cyclotomicClassEigenspace p r K ω i :=
  (cyclotomicClassTameAction p r K).range_asAlgebraHom_charIdempotent
    PadicInt.isUnit_natCard_units_zmod _

/-- The tame projector `e_i` is idempotent. -/
theorem isIdempotentElem_cyclotomicClassProjector (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ) :
    IsIdempotentElem (cyclotomicClassProjector p r K ω i) :=
  (isIdempotentElem_charIdempotent _).map _

/-- **The projectors kill the other eigenspaces.** For an injective character `ω` and
`i ≢ j (mod p - 1)`, the tame projector `e_i` vanishes on the tame `ω^j`-eigenspace. -/
theorem cyclotomicClassProjector_apply_of_mem_of_not_modEq {ω : (ZMod p)ˣ →* ℤ_[p]ˣ}
    (hω : Function.Injective ω) {i j : ℤ} (hij : ¬i ≡ j [ZMOD (p - 1 : ℕ)])
    {x : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))} (hx : x ∈ cyclotomicClassEigenspace p r K ω j) :
    cyclotomicClassProjector p r K ω i x = 0 :=
  (cyclotomicClassTameAction p r K).asAlgebraHom_charIdempotent_apply_of_mem_of_ne
    (by rwa [Ne, MonoidHom.zpow_eq_zpow_iff_of_injective hω, ZMod.exponent_units]) hx

/-- **Orthogonality of the tame projectors.** For an injective character `ω` and
`i ≢ j (mod p - 1)`, `e_i e_j = 0`. -/
theorem cyclotomicClassProjector_mul_of_not_modEq {ω : (ZMod p)ˣ →* ℤ_[p]ˣ}
    (hω : Function.Injective ω) {i j : ℤ} (hij : ¬i ≡ j [ZMOD (p - 1 : ℕ)]) :
    cyclotomicClassProjector p r K ω i * cyclotomicClassProjector p r K ω j = 0 := by
  rw [cyclotomicClassProjector, cyclotomicClassProjector, ← map_mul,
    charIdempotent_mul_charIdempotent_of_ne
      (by rwa [Ne, MonoidHom.zpow_eq_zpow_iff_of_injective hω, ZMod.exponent_units]), map_zero]

/-- **Completeness of the tame projectors.** For an injective character `ω`, the projectors `e_i`
for `0 ≤ i < p - 1` sum to the identity. -/
theorem sum_range_cyclotomicClassProjector {ω : (ZMod p)ˣ →* ℤ_[p]ˣ}
    (hω : Function.Injective ω) :
    ∑ i ∈ Finset.range (p - 1), cyclotomicClassProjector p r K ω i = 1 := by
  have h := sum_range_charIdempotent_pow hω PadicInt.isUnit_natCard_units_zmod
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at h
  simp only [cyclotomicClassProjector, zpow_natCast (a := ω), ← map_sum, h, map_one]

/-- **The tame decomposition.** For an injective character `ω`, such as the Teichmüller
character (`PadicInt.injective_of_toZMod_apply_eq`), the `p`-adic class tensor of the `p ^ r`-th
cyclotomic field is the internal direct sum of its tame `ω^i`-eigenspaces for `0 ≤ i < p - 1`. -/
theorem isInternal_cyclotomicClassEigenspace {ω : (ZMod p)ˣ →* ℤ_[p]ˣ}
    (hω : Function.Injective ω) :
    DirectSum.IsInternal fun i : Fin (p - 1) ↦ cyclotomicClassEigenspace p r K ω i := by
  have h := (cyclotomicClassTameAction p r K).isInternal_charEigenspace_pow hω
    PadicInt.isUnit_natCard_units_zmod
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at h
  convert h using 2 with i
  exact congrArg _ (zpow_natCast ω (i : ℕ))

/-- **The Galois action commutes with the tame projectors.** -/
theorem commute_cyclotomicClassProjector_cyclotomicClassAction (ω : (ZMod p)ˣ →* ℤ_[p]ˣ) (i : ℤ)
    (a : (ZMod (p ^ r))ˣ) :
    Commute (cyclotomicClassProjector p r K ω i) (cyclotomicClassAction ℤ_[p] (p ^ r) K a) := by
  refine (Representation.commute_asAlgebraHom_of_forall_commute (cyclotomicClassTameAction p r K)
    (fun b ↦ ?_) _).symm
  rw [cyclotomicClassTameAction_apply]
  exact (Commute.all a _).map _

/-- **The tame eigenspaces are Galois stable**: every `σ_a`, including the wild part of the Galois
group, preserves the tame `ω^i`-eigenspace. -/
theorem cyclotomicClassAction_apply_mem_cyclotomicClassEigenspace {ω : (ZMod p)ˣ →* ℤ_[p]ˣ} {i : ℤ}
    (a : (ZMod (p ^ r))ˣ) {x : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))}
    (hx : x ∈ cyclotomicClassEigenspace p r K ω i) :
    cyclotomicClassAction ℤ_[p] (p ^ r) K a x ∈ cyclotomicClassEigenspace p r K ω i :=
  Representation.apply_mem_charEigenspace_of_forall_commute (cyclotomicClassAction ℤ_[p] (p ^ r) K)
    (fun _ ↦ Commute.all _ _) hx

end TauCeti
