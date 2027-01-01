/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Defect
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.FiniteFactor
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.Straight.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parity
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange

/-!
# The virtual dimension of an affine Deligne–Lusztig variety

Let `P` be a reduced root datum with cocharacter lattice `N` and base `b`, and let `σ` be an
automorphism of `P` which preserves `b`, for instance the action of Frobenius for an unramified
group `G`. It acts on the Iwahori–Weyl group `N ⋊ W` by conjugation. The affine Deligne–Lusztig
variety `X_w(g)` in the affine flag variety is attached to an element `w` of `N ⋊ W` and to a
`σ`-conjugacy class `[g]`. Every class `[g]` contains the lifts of a `σ`-straight element `v` of
`N ⋊ W`, which is unique up to `σ`-conjugation. In terms of `v` the *virtual dimension* is

`d_w(v) = (ℓ(w) + ℓ(η_σ(w)) - def(v)) / 2 - ⟨ν_v, ρ⟩`

(`RootPairing.Base.virtualDimension`), for the finite factor `η_σ(w)`, the defect `def(v)` and the
dominant Newton point `ν_v`. The definition makes sense for every `v`. It is the virtual dimension
for the class of the lifts of `v` if `v` is straight, or `σ`-conjugate to a straight element by an
element periodic under `σ`. For other `v` it can be different, because the defect of `v` can be
different from the defect of the class: the simple reflection of `SL₂` has defect `1`, but the
class of its lifts for `σ = 1` has defect `0`.

The variety `X_w(g)` can be nonempty only if `w` and `g` have the same Kottwitz invariant. The main
result says that `d_w(v)` is then an integer if `v` is straight and periodic under `σ`. Every `v` is
periodic if `σ` has finite order, as for an unramified group
(`RootPairing.mem_periodicPts_of_eq_conjExtendedAffineWeylGroup`); the Newton point of a `v` which
is not periodic has the junk value `0`.

The other two assumptions are needed as well. Let `P` be the root datum of `SL₂` and `σ = 1`, and
let `s` be the simple reflection of `W`. Then `d_1(s) = -1/2`, where `s` is not straight. For `PGL₂`
and the nontrivial element `τ` of length zero, `d_1(τ) = -1/2`, where `1` and `τ` have different
Kottwitz invariants.

This file is about the Iwahori–Weyl group only. The statements on `X_w(g)` are explanations.

## Main definitions

* `RootPairing.Base.virtualDimension`: the virtual dimension `d_w(v)`.

## Main results

* `RootPairing.Base.virtualDimension_mul_mul_inv`: `d_w(v)` does not change under `σ`-conjugation of
  `v` by elements periodic under `σ`. So **it depends only on the `σ`-conjugacy class of `v`** if
  `σ` has finite order.
* `RootPairing.Base.virtualDimension_eq_iwahoriWeylLength_sub_iff`: when `d_w(v)` is
  `ℓ(w) - ⟨ν_v, 2ρ⟩`.
* `RootPairing.Base.virtualDimension_sub_virtualDimension`: the difference `d_w(v) - d_w'(v)` does
  not depend on `v`.
* `RootPairing.Base.virtualDimension_of_mem_corootKer`: the Newton point does not contribute if all
  roots vanish on it, that is, if the class is basic.
* `RootPairing.Base.virtualDimension_of_isStraight`: the formula for straight `v` in terms of
  lengths and the defect, if `v` is periodic under `σ`.
* `RootPairing.Base.exists_intCast_eq_virtualDimension_iff` and
  `RootPairing.Base.exists_intCast_eq_virtualDimension`: **the virtual dimension is an integer** if
  `v` is straight and periodic under `σ`, and `w` and `v` have the same Kottwitz invariant.
* `RootPairing.Base.virtualDimension_self_nonneg`: `0 ≤ d_v(v)`.
* `virtualDimension_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber`:
  `d_{x t_λ}(v) = ℓ(x) + (⟨2ρ, λ⟩ - def(v)) / 2 - ⟨ν_v, ρ⟩` for `x ∈ W` and a dominant `λ`.
* `RootPairing.Base.virtualDimension_weylGroupToExtendedAffine_one` and
  `RootPairing.Base.virtualDimension_weylGroupToExtendedAffine_mul_cocharacterTranslation`:
  `d_x(1) = ℓ(x)` and `d_{x t_λ}(t_λ) = ℓ(x)` for `x ∈ W` and a dominant `λ` periodic under `σ`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), §10.1.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §2.2.
-/

public section

open Function Module Set TauCeti TensorProduct

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] [P.IsReduced] [P.flip.IsReduced] [Free ℤ M] [Module.Finite ℤ M] [Free ℤ N]
  [Module.Finite ℤ N] [DecidableEq ι] [Fintype P.rationalRootSystem.Component]
  [DecidableEq P.rationalRootSystem.Component] (b : P.Base) (σ : b.basedAut)

-- The action of `σ` on the Iwahori–Weyl group.
local notation "φ" => MulEquiv.toMonoidHom (P.conjExtendedAffineWeylGroup (σ : P.Aut))

/-- **The virtual dimension** `d_w(v) = (ℓ(w) + ℓ(η_σ(w)) - def(v)) / 2 - ⟨ν_v, ρ⟩` of the affine
Deligne–Lusztig variety of `w ∈ N ⋊ W` and of the `σ`-conjugacy class of the lifts of a `σ`-straight
element `v ∈ N ⋊ W`. It is a rational number; it is an integer if `v` is straight and periodic under
`σ`, and `w` and `v` have the same Kottwitz invariant
(`RootPairing.Base.exists_intCast_eq_virtualDimension`). -/
noncomputable def virtualDimension (w v : P.extendedAffineWeylGroup) : ℚ :=
  (b.iwahoriWeylLength w + (inversions P b (b.finiteFactor σ w)).ncard - P.defect σ v) / 2 -
    (P.baseChange ℚ).toLinearMap (weylVector (P.baseChange ℚ) (b.baseChange ℚ))
      (b.dominantNewtonPoint φ v)

variable (w v : P.extendedAffineWeylGroup)

/-- The defining formula of the virtual dimension. -/
theorem virtualDimension_def : b.virtualDimension σ w v =
    (b.iwahoriWeylLength w + (inversions P b (b.finiteFactor σ w)).ncard - P.defect σ v) / 2 -
      (P.baseChange ℚ).toLinearMap (weylVector (P.baseChange ℚ) (b.baseChange ℚ))
        (b.dominantNewtonPoint φ v) :=
  (rfl)

/-- The virtual dimension in terms of the sum `2ρ` of the positive roots. -/
theorem virtualDimension_eq_twoWeylVector : b.virtualDimension σ w v =
    (b.iwahoriWeylLength w + (inversions P b (b.finiteFactor σ w)).ncard - P.defect σ v -
      (P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
        (b.dominantNewtonPoint φ v)) / 2 := by
  rw [virtualDimension_def, weylVector_def, map_smul, LinearMap.smul_apply, smul_eq_mul,
    invOf_eq_inv]
  ring

/-- **The virtual dimension is `ℓ(w) - ⟨ν_v, 2ρ⟩`** if and only if
`ℓ(w) - ℓ(η_σ(w)) = ⟨ν_v, 2ρ⟩ - def(v)`. -/
theorem virtualDimension_eq_iwahoriWeylLength_sub_iff :
    b.virtualDimension σ w v = b.iwahoriWeylLength w -
        (P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
          (b.dominantNewtonPoint φ v) ↔
      (b.iwahoriWeylLength w - (inversions P b (b.finiteFactor σ w)).ncard : ℚ) =
        (P.baseChange ℚ).toLinearMap (twoWeylVector (P.baseChange ℚ) (b.baseChange ℚ))
          (b.dominantNewtonPoint φ v) - P.defect σ v := by
  rw [virtualDimension_eq_twoWeylVector]
  constructor <;> intro h <;> linarith

/-- **The difference of two virtual dimensions** for the same `v` depends only on the lengths of the
elements and of their finite factors. -/
theorem virtualDimension_sub_virtualDimension (w' : P.extendedAffineWeylGroup) :
    b.virtualDimension σ w v - b.virtualDimension σ w' v =
      (b.iwahoriWeylLength w + (inversions P b (b.finiteFactor σ w)).ncard -
        b.iwahoriWeylLength w' - (inversions P b (b.finiteFactor σ w')).ncard) / 2 := by
  rw [virtualDimension_def, virtualDimension_def]
  ring

variable {b σ} in
/-- **The virtual dimension does not change under `σ`-conjugation** of `v` to `g v σ(g)⁻¹`, for `g`
periodic under `σ`. If `σ` has finite order, every `g` is periodic
(`RootPairing.mem_periodicPts_of_eq_conjExtendedAffineWeylGroup`), so the virtual dimension depends
only on the `σ`-conjugacy class of `v`. -/
theorem virtualDimension_mul_mul_inv {g : P.extendedAffineWeylGroup} (hg : g ∈ periodicPts φ) :
    b.virtualDimension σ w (g * v * (P.conjExtendedAffineWeylGroup σ g)⁻¹) =
      b.virtualDimension σ w v := by
  rw [virtualDimension_def, virtualDimension_def, defect_mul_mul_inv,
    ← b.dominantNewtonPoint_mul_mul_inv v hg, MulEquiv.coe_toMonoidHom]

variable {b σ v} in
/-- **The Newton point of a basic class does not contribute**: if all roots vanish on the dominant
Newton point of `v`, then `d_w(v) = (ℓ(w) + ℓ(η_σ(w)) - def(v)) / 2`. -/
theorem virtualDimension_of_mem_corootKer
    (hv : b.dominantNewtonPoint φ v ∈ (P.flip.baseChange ℚ).corootKer) :
    b.virtualDimension σ w v =
      (b.iwahoriWeylLength w + (inversions P b (b.finiteFactor σ w)).ncard - P.defect σ v) / 2 := by
  rw [virtualDimension_def, toLinearMap_weylVector_baseChange_eq_zero_of_mem_corootKer ℚ b hv,
    sub_zero]

/-- `d_w(1) = (ℓ(w) + ℓ(η_σ(w))) / 2`. -/
@[simp]
theorem virtualDimension_one : b.virtualDimension σ w 1 =
    (b.iwahoriWeylLength w + (inversions P b (b.finiteFactor σ w)).ncard) / 2 := by
  simp [virtualDimension_def]

/-- For an element `x` of the finite Weyl group, `d_x(1) = ℓ(x)`. -/
theorem virtualDimension_weylGroupToExtendedAffine_one (x : P.weylGroup) :
    b.virtualDimension σ (P.weylGroupToExtendedAffine x) 1 = (inversions P b x).ncard := by
  simp

/-! ### Straight elements -/

variable {b σ v} in
/-- **The virtual dimension for straight `v`** periodic under `σ` is
`(ℓ(w) + ℓ(η_σ(w)) - def(v) - ℓ(v)) / 2`. -/
theorem virtualDimension_of_isStraight (hp : v ∈ periodicPts φ)
    (hv : (φ).IsStraight b.iwahoriWeylLength v) : b.virtualDimension σ w v =
      (b.iwahoriWeylLength w + (inversions P b (b.finiteFactor σ w)).ncard - P.defect σ v -
        b.iwahoriWeylLength v) / 2 := by
  rw [virtualDimension_eq_twoWeylVector,
    (isStraight_iff_iwahoriWeylLength_eq σ.property (fun _ ↦ rfl) hp).mp hv]

/-- **The virtual dimension of `x t_λ`** for `x` in the finite Weyl group and a dominant cocharacter
`λ` is `ℓ(x) + (⟨2ρ, λ⟩ - def(v)) / 2 - ⟨ν_v, ρ⟩`, for the sum `2ρ` of the positive roots and any
`v`. -/
theorem virtualDimension_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber
    {lam : N} (hlam : lam ∈ dominantChamber P.flip b.flip) (x : P.weylGroup) :
    b.virtualDimension σ (P.weylGroupToExtendedAffine x * P.cocharacterTranslation (.ofAdd lam)) v =
      (inversions P b x).ncard + (P.toLinearMap (twoWeylVector P b) lam - P.defect σ v) / 2 -
        (P.baseChange ℚ).toLinearMap (weylVector (P.baseChange ℚ) (b.baseChange ℚ))
          (b.dominantNewtonPoint φ v) := by
  have hlen : (b.iwahoriWeylLength (P.cocharacterTranslation (.ofAdd lam)) : ℚ) =
      P.toLinearMap (twoWeylVector P b) lam := by
    exact_mod_cast b.iwahoriWeylLength_cocharacterTranslation_of_mem_dominantChamber hlam
  rw [virtualDimension_def,
    b.iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber
      hlam, finiteFactor_weylGroupToExtendedAffine_mul, normalFormRight_cocharacterTranslation hlam,
    normalFormLeft_cocharacterTranslation hlam, map_one, one_mul, mul_one, Nat.cast_add, hlen]
  ring

/-- For dominant `λ` which is periodic under `σ` and `x` in the finite Weyl group,
`d_{x t_λ}(t_λ) = ℓ(x)`. In particular `d_{t_λ}(t_λ) = 0`. -/
theorem virtualDimension_weylGroupToExtendedAffine_mul_cocharacterTranslation {lam : N}
    (hlam : lam ∈ dominantChamber P.flip b.flip)
    (hp : P.cocharacterTranslation (.ofAdd lam) ∈ periodicPts φ) (x : P.weylGroup) :
    b.virtualDimension σ (P.weylGroupToExtendedAffine x * P.cocharacterTranslation (.ofAdd lam))
      (P.cocharacterTranslation (.ofAdd lam)) = (inversions P b x).ncard := by
  rw [virtualDimension_of_isStraight _ hp
      (isStraight_cocharacterTranslation σ.property (fun _ ↦ rfl) hlam),
    b.iwahoriWeylLength_weylGroupToExtendedAffine_mul_cocharacterTranslation_of_mem_dominantChamber
      hlam, defect_cocharacterTranslation, finiteFactor_weylGroupToExtendedAffine_mul]
  simp [hlam]
  ring

variable {b σ} in
/-- **The virtual dimension `d_v(v)` is nonnegative.** -/
theorem virtualDimension_self_nonneg : 0 ≤ b.virtualDimension σ v v := by
  have h : (P.defect σ v : ℚ) ≤ (inversions P b (b.finiteFactor σ v)).ncard := by
    exact_mod_cast b.defect_le_ncard_inversions_finiteFactor σ v
  have hν := toLinearMap_twoWeylVector_dominantNewtonPoint_le (σ := φ) (w := v) σ.property
    fun _ ↦ rfl
  rw [virtualDimension_eq_twoWeylVector]
  linarith

/-! ### Integrality -/

variable {b σ v} in
/-- **The criterion for integrality**: for straight `v` periodic under `σ` the virtual dimension
`d_w(v)` is an integer exactly when the translation parts `w 0` and `v 0` have the same parity, that
is, `⟨2ρ, w 0⟩ ≡ ⟨2ρ, v 0⟩ mod 2` for the sum `2ρ` of the positive roots. -/
theorem exists_intCast_eq_virtualDimension_iff (hp : v ∈ periodicPts φ)
    (hv : (φ).IsStraight b.iwahoriWeylLength v) :
    (∃ d : ℤ, (d : ℚ) = b.virtualDimension σ w v) ↔
      P.coweightParity b (w.val 0) = P.coweightParity b (v.val 0) := by
  set m : ℤ := b.iwahoriWeylLength w + (inversions P b (b.finiteFactor σ w)).ncard -
    P.defect σ v - b.iwahoriWeylLength v with hm
  have hd : b.virtualDimension σ w v = m / 2 := by
    rw [virtualDimension_of_isStraight w hp hv, hm]
    push_cast
    ring
  -- The lengths of the finite parts of `w` and `v` both occur twice modulo `2`.
  have hmod : (m : ZMod 2) = P.coweightParity b (w.val 0) - P.coweightParity b (v.val 0) := by
    simp only [hm, Int.cast_sub, Int.cast_add, Int.cast_natCast, natCast_iwahoriWeylLength,
      natCast_ncard_inversions_finiteFactor, intCast_defect _ _ b, CharTwo.sub_eq_add]
    linear_combination ((inversions P b (P.extendedAffineWeylGroupToWeylGroup w)).ncard +
      (inversions P b (P.extendedAffineWeylGroupToWeylGroup v)).ncard : ZMod 2) *
        CharTwo.two_eq_zero (R := ZMod 2)
  rw [← sub_eq_zero (a := P.coweightParity b (w.val 0)), ← hmod,
    ZMod.intCast_zmod_eq_zero_iff_dvd, hd]
  simp only [eq_div_iff (two_ne_zero' ℚ), dvd_iff_exists_eq_mul_left]
  norm_cast
  simp only [eq_comm]

variable {b σ w v} in
/-- **The virtual dimension is an integer** if `v` is straight and periodic under `σ`, and `w` and
`v` have the same Kottwitz invariant in the coinvariants of `Γ`, for a monoid `Γ` which acts by
automorphisms of the root datum, for instance the powers of Frobenius. -/
theorem exists_intCast_eq_virtualDimension {Γ : Type*} [Monoid Γ] {μ : Γ →* P.Aut}
    (hp : v ∈ periodicPts φ) (hv : (φ).IsStraight b.iwahoriWeylLength v)
    (h : P.extendedAffineWeylGroupToCoinvariants μ w =
      P.extendedAffineWeylGroupToCoinvariants μ v) :
    ∃ d : ℤ, (d : ℚ) = b.virtualDimension σ w v := by
  rw [exists_intCast_eq_virtualDimension_iff w hp hv]
  refine P.coweightParity_eq_of_hodgeSharp_eq μ b (Multiplicative.ofAdd.injective ?_)
  simpa using h

end RootPairing.Base
