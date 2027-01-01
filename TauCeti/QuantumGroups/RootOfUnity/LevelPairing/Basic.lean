/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.RootSystem.Basic
public import TauCeti.LinearAlgebra.RootSystem.Rescale
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.Data.Nat.GCD
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# The level-`ℓ` pairing of a root system

Let `P` be a reduced crystallographic root pairing over a field `K` of characteristic zero, with
roots `β ∈ M` and coroots `β^∨ ∈ N`, and let `d` be a symmetrizer of `P`
(`RootPairing.IsSymmetrizer`), such as the numbers `d_β = (β, β)/2` for a `W`-invariant form
`(-, -)`, which the quantum group at a root of unity normalizes to be `1` on the short roots of
each simple factor.

For a positive integer `ℓ`, the order of `q²` for a root of unity `q`, the **level of a root** is
`ℓ_β = ℓ / gcd(ℓ, d_β)` (`TauCeti.rootLevel`), and the **level-`ℓ` pairing** `P_ℓ`
(`RootPairing.levelPairing`) is the root pairing on `N` and `M` with roots `β^∨/ℓ_β` and coroots
`ℓ_β β`. It is the flip of `P` rescaled by the invariant family `1/ℓ_β`
(`RootPairing.rescale`), so it has the reflections of `P`, and its roots, viewed as functionals
`x ↦ ⟨x, β^∨⟩/ℓ_β` on the weights, cut out the walls `⟨x, β^∨⟩ ∈ ℓ_β ℤ` of the affine Weyl group
`W_ℓ` acting on weights.

The level-`ℓ` pairing is reduced and crystallographic: `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ = (gᵢ/gⱼ) ⟨αⱼ, αᵢ^∨⟩`
with `g_β = gcd(ℓ, d_β)`, and `gⱼ` divides `gᵢ ⟨αⱼ, αᵢ^∨⟩`
(`RootPairing.IsSymmetrizer.gcd_dvd_gcd_mul_pairingIn`). A base `b` of `P` gives a base of `P_ℓ`
on the same simple indices, with simple roots `αᵢ^∨/ℓᵢ` (`RootPairing.Base.levelPairing`). Its roots
span the span of the coroots of `P` and its coroots the span of the roots of `P`
(`RootPairing.rootSpan_levelPairing`, `RootPairing.corootSpan_levelPairing`), so `P_ℓ` is a root
system exactly when the coroots of `P` span `N`.

Two cases give the explicit roots of `P_ℓ` underlying the two descriptions of `W_ℓ` in Sawin's
Lemma 1 (this file does not define `W_ℓ`). When `d_β` is prime to `ℓ`,
`ℓ_β = ℓ` (`TauCeti.rootLevel_of_coprime`), and the root of `P_ℓ` is `β^∨/ℓ`. When `d_β` divides
`ℓ`, `ℓ_β d_β = ℓ` (`TauCeti.rootLevel_mul_of_dvd`), and the root of `P_ℓ` is `(d_β/ℓ) β^∨`; when
`d` comes from a `W`-invariant form with `β ↦ d_β β^∨`, this is the image of `β/ℓ`. For an
irreducible root system with lacing number `m ∈ {1, 2, 3}` and `d_β ∈ {1, m}`, these are the cases
`m ∤ ℓ` and `m ∣ ℓ`.

## Main definitions

* `TauCeti.rootLevel`: the level `ℓ_β = ℓ / gcd(ℓ, d_β)` of a root.
* `RootPairing.levelPairing`: the level-`ℓ` pairing, with roots `β^∨/ℓ_β` and coroots `ℓ_β β`.
* `RootPairing.Base.levelPairing`: the base of the level-`ℓ` pairing given by a base of `P`.

## Main results

* `TauCeti.natCast_rootLevel_dvd_iff` and `TauCeti.natCast_rootLevel_dvd_iff_of_ne_zero`: `ℓ_β`
  divides `n` exactly when `ℓ` divides `d_β n`, if `ℓ ≠ 0` or `d_β ≠ 0`.
* `TauCeti.rootLevel_eq_or_eq_mul`: if `d_γ = p d_β` for a prime `p`, then `ℓ_γ = ℓ_β` and `p` does
  not divide `ℓ_β`, or `ℓ_β = p ℓ_γ`.
* `RootPairing.IsSymmetrizer.rootLevel_dvd_rootLevel_mul_pairingIn`: `ℓ_j` divides
  `ℓ_i ⟨α_i, α_j^∨⟩`.
* `RootPairing.pairing_levelPairing`: `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ = (ℓⱼ/ℓᵢ) ⟨αⱼ, αᵢ^∨⟩`.
* `RootPairing.instLevelPairingIsCrystallographic`, `RootPairing.instLevelPairingIsReduced`,
  `RootPairing.instLevelPairingIsIrreducible`: the level-`ℓ` pairing is crystallographic and
  reduced, and irreducible when `P` is.
* `RootPairing.instLevelPairingIsRootSystem`: the level-`ℓ` pairing of a root system is a root
  system.
* `RootPairing.corootSpan_levelPairing_of_coprime`, `RootPairing.corootSpan_levelPairing_of_dvd`
  and `RootPairing.corootSpan_levelPairing_eq_map_of_dvd`: the lattice `M_ℓ` spanned by the
  coroots `ℓ_β β` is `ℓ ℤΦ` when every `d_β` is prime to `ℓ`, and `ℓ ℤΦ^∨` through the form when
  every `d_β` divides `ℓ` (Sawin, Lemma 1).

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2 and Lemma 1.
-/

public section

open Set Function Module Submodule

namespace TauCeti

variable {ι : Type*}

/-- The **level of a root** at level `ℓ`: `ℓ_β = ℓ / gcd(ℓ, d_β)` for a symmetrizer `d`. -/
def rootLevel (d : ι → ℕ) (ℓ : ℕ) (i : ι) : ℕ :=
  ℓ / ℓ.gcd (d i)

variable {d : ι → ℕ} {ℓ : ℕ}

theorem rootLevel_def (i : ι) : rootLevel d ℓ i = ℓ / ℓ.gcd (d i) :=
  (rfl)

theorem rootLevel_mul_gcd (i : ι) : rootLevel d ℓ i * ℓ.gcd (d i) = ℓ :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem rootLevel_pos [NeZero ℓ] (i : ι) : 0 < rootLevel d ℓ i :=
  Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos ℓ)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ))

theorem rootLevel_cast_ne_zero {K : Type*} [Semiring K] [CharZero K] [NeZero ℓ] (i : ι) :
    (rootLevel d ℓ i : K) ≠ 0 := by
  exact_mod_cast (rootLevel_pos i).ne'

/-- If `d_β` is prime to `ℓ`, then `ℓ_β = ℓ`. -/
theorem rootLevel_of_coprime {i : ι} (h : ℓ.Coprime (d i)) : rootLevel d ℓ i = ℓ := by
  rw [rootLevel_def, Nat.Coprime.gcd_eq_one h, Nat.div_one]

/-- If `d_β` divides `ℓ`, then `ℓ_β d_β = ℓ`. -/
theorem rootLevel_mul_of_dvd {i : ι} (h : d i ∣ ℓ) : rootLevel d ℓ i * d i = ℓ := by
  rw [← Nat.gcd_eq_right h]
  exact rootLevel_mul_gcd i

/-- Let `p` be a prime and `d_j = p d_i`. Either `ℓ_j = ℓ_i` and `p` does not divide `ℓ_i`, or
`ℓ_i = p ℓ_j`. -/
theorem rootLevel_eq_or_eq_mul {i j : ι} {p : ℕ} (hp : p.Prime) (h : d j = p * d i) :
    (rootLevel d ℓ j = rootLevel d ℓ i ∧ ¬ p ∣ rootLevel d ℓ i) ∨
      rootLevel d ℓ i = p * rootLevel d ℓ j := by
  obtain rfl | hℓ := Nat.eq_zero_or_pos ℓ
  · exact .inr (by simp [rootLevel_def])
  have hg : 0 < ℓ.gcd (d i) := Nat.gcd_pos_of_pos_left _ hℓ
  have hi := rootLevel_mul_gcd (d := d) (ℓ := ℓ) i
  have hj := rootLevel_mul_gcd (d := d) (ℓ := ℓ) j
  -- `gcd(ℓ, d_j) = gcd(ℓ_i, p) gcd(ℓ, d_i)`
  have hgcd : ℓ.gcd (d j) = (rootLevel d ℓ i).gcd p * ℓ.gcd (d i) := by
    have hc : (rootLevel d ℓ i).Coprime (d i / ℓ.gcd (d i)) := by
      rw [rootLevel_def]
      exact Nat.coprime_div_gcd_div_gcd hg
    calc ℓ.gcd (d j) = (rootLevel d ℓ i * ℓ.gcd (d i)).gcd
          (p * (d i / ℓ.gcd (d i)) * ℓ.gcd (d i)) := by
          rw [hi, h, mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
      _ = _ := by rw [Nat.gcd_mul_right, hc.symm.gcd_mul_right_cancel_right]
  rw [hgcd, ← mul_assoc] at hj
  have hj' := Nat.eq_of_mul_eq_mul_right hg (hj.trans hi.symm)
  by_cases hdvd : p ∣ rootLevel d ℓ i
  · right
    rw [Nat.gcd_eq_right hdvd] at hj'
    rw [← hj', mul_comm]
  · left
    rw [((Nat.Prime.coprime_iff_not_dvd hp).mpr hdvd).symm.gcd_eq_one, mul_one] at hj'
    exact ⟨hj', hdvd⟩

/-- **The multiples of the level of a root**: `ℓ_β ∣ n` exactly when `ℓ ∣ d_β n`. -/
theorem natCast_rootLevel_dvd_iff [NeZero ℓ] (i : ι) (n : ℤ) :
    (rootLevel d ℓ i : ℤ) ∣ n ↔ (ℓ : ℤ) ∣ d i * n := by
  simp only [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, rootLevel_def]
  exact (Nat.dvd_mul_left_iff_div_gcd_dvd (NeZero.ne ℓ)).symm

/-- The form of `TauCeti.natCast_rootLevel_dvd_iff` that allows `ℓ = 0`, where `ℓ_β = 0`: if
`d_β ≠ 0`, then `ℓ_β ∣ n` exactly when `ℓ ∣ d_β n`. -/
theorem natCast_rootLevel_dvd_iff_of_ne_zero {i : ι} (h : d i ≠ 0) (n : ℤ) :
    (rootLevel d ℓ i : ℤ) ∣ n ↔ (ℓ : ℤ) ∣ d i * n := by
  obtain rfl | hℓ := eq_or_ne ℓ 0
  · simp [rootLevel_def, h]
  · have : NeZero ℓ := ⟨hℓ⟩
    exact natCast_rootLevel_dvd_iff i n

end TauCeti

namespace RootPairing

open TauCeti

/-- **The level of a root is invariant under the reflections**: `ℓ_(sᵢ β) = ℓ_β`. -/
theorem IsSymmetrizer.rootLevel_reflectionPerm {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsCrystallographic] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) (i j : ι) :
    rootLevel d ℓ (P.reflectionPerm i j) = rootLevel d ℓ j := by
  rw [rootLevel_def, rootLevel_def, hd.apply_reflectionPerm]

/-- `ℓ_j` divides `ℓ_i ⟨α_i, α_j^∨⟩`. -/
theorem IsSymmetrizer.rootLevel_dvd_rootLevel_mul_pairingIn {ι R M N : Type*} [CommRing R]
    [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [P.IsCrystallographic] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ)
    (i j : ι) : (rootLevel d ℓ j : ℤ) ∣ rootLevel d ℓ i * P.pairingIn ℤ i j := by
  obtain ⟨k, hk⟩ := (natCast_rootLevel_dvd_iff_of_ne_zero (ℓ := ℓ) (hd.pos i).ne' _).mp dvd_rfl
  refine (natCast_rootLevel_dvd_iff_of_ne_zero (hd.pos j).ne' _).mpr ⟨k * P.pairingIn ℤ j i, ?_⟩
  linear_combination rootLevel d ℓ i * hd.mul_pairingIn j i + P.pairingIn ℤ j i * hk

/-- **The level of a root is invariant under the Weyl group**: `ℓ_(w β) = ℓ_β`, when the levels are
invariant under the reflections. They are for a symmetrizer `d`
(`RootPairing.IsSymmetrizer.rootLevel_reflectionPerm`), for a constant `d`, and when every `d_β` is
prime to `ℓ`. -/
theorem rootLevel_weylGroupToPerm {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} {d : ι → ℕ} {ℓ : ℕ}
    (hl : ∀ i j, rootLevel d ℓ (P.reflectionPerm i j) = rootLevel d ℓ j) (w : P.weylGroup)
    (j : ι) : rootLevel d ℓ (P.weylGroupToPerm w j) = rootLevel d ℓ j := by
  have key {g : Equiv.Perm ι} (hg : g ∈ P.weylGroupToPerm.range) :
      rootLevel d ℓ (g j) = rootLevel d ℓ j := by
    induction hg using range_weylGroupToPerm_induction with
    | one => rfl
    | mul_left i g _ ih => rw [Equiv.Perm.mul_apply, hl, ih]
  exact key ⟨w, rfl⟩

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N) [P.IsCrystallographic]
  [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) [NeZero ℓ]

/-- The unit `1/ℓ_β` by which the level-`ℓ` pairing rescales the coroot `β^∨`. -/
private noncomputable def levelScale (i : ι) : Kˣ :=
  (Units.mk0 (rootLevel d ℓ i : K) (rootLevel_cast_ne_zero i))⁻¹

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem val_levelScale (i : ι) :
    (levelScale (K := K) (d := d) ℓ i : K) = (rootLevel d ℓ i : K)⁻¹ := by
  rw [levelScale, Units.val_inv_eq_inv_val, Units.val_mk0]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem val_inv_levelScale (i : ι) :
    ((levelScale (K := K) (d := d) ℓ i)⁻¹ : Kˣ) = (rootLevel d ℓ i : K) := by
  rw [levelScale, inv_inv, Units.val_mk0]

omit [Finite ι] [P.IsReduced] in
include hd in
private theorem levelScale_reflectionPerm (i j : ι) :
    levelScale (K := K) (d := d) ℓ (P.reflectionPerm i j) = levelScale (K := K) (d := d) ℓ j := by
  rw [levelScale, levelScale]
  simp only [hd.rootLevel_reflectionPerm]

omit [Finite ι] [P.IsReduced] in
include hd in
private theorem inv_levelScale_reflectionPerm (i j : ι) :
    (levelScale (K := K) (d := d) ℓ (P.reflectionPerm i j))⁻¹ =
      (levelScale (K := K) (d := d) ℓ j)⁻¹ := by
  rw [levelScale_reflectionPerm P hd]

/-- **The level-`ℓ` pairing** `P_ℓ` of a root pairing `P` with symmetrizer `d`: the root pairing
on the coweights and weights of `P` with roots `β^∨/ℓ_β` and coroots `ℓ_β β`, where
`ℓ_β = ℓ / gcd(ℓ, d_β)`. It is the flip of `P` rescaled by `1/ℓ_β`. -/
noncomputable def levelPairing : RootPairing ι K N M :=
  P.flip.rescale (levelScale (K := K) (d := d) ℓ) (levelScale_reflectionPerm P hd ℓ)
    (injective_smul_root P.flip (levelScale_reflectionPerm P hd ℓ))
    (injective_smul_root P (c := fun i ↦ (levelScale (K := K) (d := d) ℓ i)⁻¹)
      (inv_levelScale_reflectionPerm P hd ℓ))

-- The lemmas below close with `P.flip.root i = P.coroot i` and the like, which hold by
-- definition of `RootPairing.flip`.

@[simp]
theorem levelPairing_toLinearMap : (P.levelPairing hd ℓ).toLinearMap = P.toLinearMap.flip :=
  P.flip.rescale_toLinearMap _ _ _

/-- The roots of the level-`ℓ` pairing are the coroots `β^∨` scaled by `1/ℓ_β`. -/
@[simp]
theorem levelPairing_root (i : ι) :
    (P.levelPairing hd ℓ).root i = (rootLevel d ℓ i : K)⁻¹ • P.coroot i := by
  refine (P.flip.rescale_root _ _ _ i).trans ?_
  rw [val_levelScale]
  rfl

/-- The coroots of the level-`ℓ` pairing are the roots `β` scaled by `ℓ_β`. -/
@[simp]
theorem levelPairing_coroot (i : ι) :
    (P.levelPairing hd ℓ).coroot i = (rootLevel d ℓ i : K) • P.root i := by
  refine (P.flip.rescale_coroot _ _ _ i).trans ?_
  rw [Units.smul_def, val_inv_levelScale]
  rfl

@[simp]
theorem levelPairing_reflectionPerm (i : ι) :
    (P.levelPairing hd ℓ).reflectionPerm i = P.reflectionPerm i :=
  P.flip.rescale_reflectionPerm _ _ _ i

/-- The level-`ℓ` pairing has the coreflections of `P` as its reflections. -/
@[simp]
theorem reflection_levelPairing (i : ι) :
    (P.levelPairing hd ℓ).reflection i = P.coreflection i :=
  P.flip.reflection_rescale _ _ _ i

/-- The level-`ℓ` pairing has the reflections of `P` as its coreflections. -/
@[simp]
theorem coreflection_levelPairing (i : ι) :
    (P.levelPairing hd ℓ).coreflection i = P.reflection i :=
  P.flip.coreflection_rescale _ _ _ i

/-- `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ = (ℓⱼ/ℓᵢ) ⟨αⱼ, αᵢ^∨⟩`. -/
@[simp]
theorem pairing_levelPairing (i j : ι) :
    (P.levelPairing hd ℓ).pairing i j =
      (rootLevel d ℓ i : K)⁻¹ * rootLevel d ℓ j * P.pairing j i := by
  refine (P.flip.pairing_rescale _ _ _ i j).trans ?_
  rw [val_levelScale, val_inv_levelScale, pairing_flip]

/-- `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ gcd(ℓ, dⱼ) = gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`. -/
theorem pairing_levelPairing_mul_gcd (i j : ι) :
    (P.levelPairing hd ℓ).pairing i j * (ℓ.gcd (d j) : K) =
      (ℓ.gcd (d i) : K) * P.pairing j i := by
  have hi : (rootLevel d ℓ i : K) * ℓ.gcd (d i) = ℓ := by exact_mod_cast rootLevel_mul_gcd i
  have hj : (rootLevel d ℓ j : K) * ℓ.gcd (d j) = ℓ := by exact_mod_cast rootLevel_mul_gcd j
  have hi0 : (rootLevel d ℓ i : K) ≠ 0 := rootLevel_cast_ne_zero i
  rw [pairing_levelPairing]
  field_simp
  linear_combination (P.pairing j i) * (hj - hi)

/-- **The level-`ℓ` pairing is crystallographic.** -/
instance instLevelPairingIsCrystallographic : (P.levelPairing hd ℓ).IsCrystallographic := by
  refine ⟨fun i j ↦ ?_⟩
  obtain ⟨z, hz⟩ := hd.gcd_dvd_gcd_mul_pairingIn ℓ i j
  refine ⟨z, ?_⟩
  have hj0 : (ℓ.gcd (d j) : K) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ)).ne'
  have hp : P.pairing j i = (P.pairingIn ℤ j i : K) := by
    rw [← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, eq_intCast]
  have hz' : ((ℓ.gcd (d i) : ℕ) : K) * P.pairing j i = (ℓ.gcd (d j) : K) * z := by
    rw [hp]
    exact_mod_cast hz
  rw [algebraMap_int_eq, eq_intCast]
  apply mul_left_cancel₀ hj0
  rw [← hz', ← pairing_levelPairing_mul_gcd, mul_comm]

/-- **The level-`ℓ` pairing is reduced.** -/
instance instLevelPairingIsReduced : (P.levelPairing hd ℓ).IsReduced := by
  exact P.flip.instRescaleIsReduced _ _ _

/-- **The level-`ℓ` pairing of an irreducible pairing is irreducible.** -/
instance instLevelPairingIsIrreducible [P.IsIrreducible] : (P.levelPairing hd ℓ).IsIrreducible :=
  P.flip.instRescaleIsIrreducible _ _ _

/-- `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ gcd(ℓ, dⱼ) = gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`, as integers. -/
theorem pairingIn_levelPairing_mul_gcd (i j : ι) :
    (P.levelPairing hd ℓ).pairingIn ℤ i j * ℓ.gcd (d j) = ℓ.gcd (d i) * P.pairingIn ℤ j i := by
  have h := P.pairing_levelPairing_mul_gcd hd ℓ i j
  rw [← (P.levelPairing hd ℓ).algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ,
    algebraMap_int_eq, eq_intCast, eq_intCast] at h
  exact_mod_cast h

/-- The roots of the level-`ℓ` pairing span the span of the coroots of `P`. -/
theorem rootSpan_levelPairing : (P.levelPairing hd ℓ).rootSpan K = P.corootSpan K :=
  P.flip.rootSpan_rescale _ _ _

/-- The coroots of the level-`ℓ` pairing span the span of the roots of `P`. -/
theorem corootSpan_levelPairing : (P.levelPairing hd ℓ).corootSpan K = P.rootSpan K :=
  P.flip.corootSpan_rescale _ _ _

/-- **The level-`ℓ` pairing of a root system is a root system.** -/
instance instLevelPairingIsRootSystem [P.IsRootSystem] : (P.levelPairing hd ℓ).IsRootSystem :=
  P.flip.instRescaleIsRootSystem _ _ _

/-- If `d_β` is prime to `ℓ`, the root `β^∨/ℓ_β` of the level-`ℓ` pairing is `β^∨/ℓ`. -/
theorem levelPairing_root_of_coprime {i : ι} (h : ℓ.Coprime (d i)) :
    (P.levelPairing hd ℓ).root i = (ℓ : K)⁻¹ • P.coroot i := by
  rw [levelPairing_root, rootLevel_of_coprime h]

/-- If `d_β` divides `ℓ`, the root `β^∨/ℓ_β` of the level-`ℓ` pairing is `(d_β/ℓ) β^∨`. -/
theorem levelPairing_root_of_dvd {i : ι} (h : d i ∣ ℓ) :
    (P.levelPairing hd ℓ).root i = ((d i : K) / ℓ) • P.coroot i := by
  have h' : (rootLevel d ℓ i : K) * d i = ℓ := by exact_mod_cast rootLevel_mul_of_dvd h
  have hd0 : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  rw [levelPairing_root, ← h', div_mul_cancel_right₀ hd0]

/-- The roots of the level-`ℓ` pairing as functionals on `M`: `x ↦ ⟨x, β^∨⟩/ℓ_β`. -/
@[simp]
theorem root'_levelPairing (i : ι) (x : M) :
    (P.levelPairing hd ℓ).root' i x = (rootLevel d ℓ i : K)⁻¹ * P.coroot' i x := by
  simp [root', coroot', levelPairing_toLinearMap, levelPairing_root]

/-- The value of a root of the level-`ℓ` pairing is the value of the coroot divided by the level:
`⟨x, β^∨⟩ / ℓ_β`. -/
theorem root'_levelPairing_eq_div (i : ι) (x : M) :
    (P.levelPairing hd ℓ).root' i x = P.coroot' i x / rootLevel d ℓ i := by
  rw [root'_levelPairing, inv_mul_eq_div]

/-- The lattice `M_ℓ` of the level-`ℓ` pairing is spanned by the `ℓ_β β`. -/
theorem corootSpan_levelPairing_int :
    (P.levelPairing hd ℓ).corootSpan ℤ =
      span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i) := by
  rw [corootSpan]
  congr 2
  ext i
  exact P.levelPairing_coroot hd ℓ i

/-- When every `d_β` is prime to `ℓ`, the lattice `M_ℓ` is `ℓ ℤΦ`. -/
theorem corootSpan_levelPairing_of_coprime (h : ∀ i, ℓ.Coprime (d i)) :
    (P.levelPairing hd ℓ).corootSpan ℤ = span ℤ (range fun i ↦ (ℓ : K) • P.root i) := by
  simp only [corootSpan_levelPairing_int, rootLevel_of_coprime (h _)]

/-- When every `d_β` divides `ℓ`, the lattice `M_ℓ` is spanned by the `(ℓ/d_β) β`. -/
theorem corootSpan_levelPairing_of_dvd (h : ∀ i, d i ∣ ℓ) :
    (P.levelPairing hd ℓ).corootSpan ℤ =
      span ℤ (range fun i ↦ ((ℓ : K) / d i) • P.root i) := by
  rw [corootSpan_levelPairing_int]
  congr! with i
  have hdi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  rw [eq_div_iff hdi]
  exact_mod_cast rootLevel_mul_of_dvd (h i)

/-- When every `d_β` divides `ℓ`, the lattice `M_ℓ` is `ℓ ℤΦ^∨` through any linear map
`φ : N → M` with `d_β φ(β^∨) = β`, such as the inverse of the map `β ↦ d_β β^∨` given by an
invariant form. -/
theorem corootSpan_levelPairing_eq_map_of_dvd (h : ∀ i, d i ∣ ℓ) {φ : N →ₗ[K] M}
    (hφ : ∀ i, (d i : K) • φ (P.coroot i) = P.root i) :
    (P.levelPairing hd ℓ).corootSpan ℤ =
      (span ℤ (range fun i ↦ (ℓ : K) • P.coroot i)).map (φ.restrictScalars ℤ) := by
  rw [corootSpan_levelPairing_of_dvd P hd ℓ h, map_span, ← range_comp]
  congr! with i
  have hdi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  simp only [comp_apply, LinearMap.coe_restrictScalars, map_smul]
  rw [← hφ i, smul_smul, div_mul_cancel₀ _ hdi]

/-- The roots of the level-`ℓ` pairing vanish on a weight exactly when the coroots of `P` do: the
central kernel of the flip of `P_ℓ` is that of `P`. -/
@[simp]
theorem corootKer_flip_levelPairing : (P.levelPairing hd ℓ).flip.corootKer = P.corootKer := by
  ext x
  simp [mem_corootKer, rootLevel_cast_ne_zero (K := K) (ℓ := ℓ) (d := d)]

namespace Base

variable {P}

/-- **The base of the level-`ℓ` pairing**: for a base `b` of `P`, the scaled simple coroots
`αᵢ^∨/ℓᵢ`, `i ∈ b.support`, are a base of the level-`ℓ` pairing. -/
noncomputable def levelPairing (b : P.Base) : (P.levelPairing hd ℓ).Base :=
  -- distinct simple roots keep the sign of their pairing, since `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩` is a positive
  -- multiple of `⟨αⱼ, αᵢ^∨⟩`, and every root and coroot lies in the `ℤ`-span of the simple ones
  Base.mkOfPairwiseLEZero (P.levelPairing hd ℓ) (s := b.support)
    (by
      unfold LinearIndepOn
      convert b.linearIndepOn_coroot.linearIndependent.units_smul
        (fun i : b.support ↦ Units.mk0 ((rootLevel d ℓ i : K)⁻¹)
          (inv_ne_zero (rootLevel_cast_ne_zero (d := d) (ℓ := ℓ) (i : ι)))) using 1
      ext i
      simp)
    (fun i hi j hj hij ↦ by
      have h := P.pairingIn_levelPairing_mul_gcd hd ℓ i j
      have hle := b.pairingIn_le_zero_of_ne (Ne.symm hij) hj hi
      have hpos : (0 : ℤ) < ℓ.gcd (d j) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ)
      nlinarith)
    (b.root_mem_span_int_of_reflectionPerm_eq (P.levelPairing hd ℓ).flip
      (P.levelPairing_reflectionPerm hd ℓ))
    (b.root_mem_span_int_of_reflectionPerm_eq (P.levelPairing hd ℓ)
      (P.levelPairing_reflectionPerm hd ℓ))

@[simp]
theorem levelPairing_support (b : P.Base) : (b.levelPairing hd ℓ).support = b.support :=
  Base.mkOfPairwiseLEZero_support ..

/-- **A root is positive for the base of the level-`ℓ` pairing exactly when it is positive for
`b`.** -/
@[simp]
theorem isPos_levelPairing_iff (b : P.Base) (i : ι) : (b.levelPairing hd ℓ).IsPos i ↔ b.IsPos i :=
  b.isPos_iff_of_reflectionPerm_eq (b.levelPairing hd ℓ) (levelPairing_support hd ℓ b)
    (fun i j ↦ by rw [levelPairing_reflectionPerm]) i

end Base

/-- A root of the level-`ℓ` pairing takes the integer value `n` at `x` exactly when `x` lies on the
wall `⟨x, β^∨⟩ = n ℓ_β`. -/
theorem root'_levelPairing_eq_intCast_iff {i : ι} {x : M} {n : ℤ} :
    (P.levelPairing hd ℓ).root' i x = n ↔ P.coroot' i x = n * rootLevel d ℓ i := by
  rw [root'_levelPairing_eq_div, div_eq_iff (rootLevel_cast_ne_zero i)]

/-- If a coroot takes an integer value at `x`, then the corresponding root of the level-`ℓ` pairing
is bounded below by an integer at `x`. This is trivial over an archimedean field. -/
theorem exists_intCast_lt_root'_levelPairing {K M N : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] (hd : P.IsSymmetrizer d)
    {i : ι} {x : M} (hx : ∃ n : ℤ, P.coroot' i x = n) :
    ∃ n : ℤ, (n : K) < (P.levelPairing hd ℓ).root' i x := by
  obtain ⟨m, hm⟩ := hx
  have hl : (1 : K) ≤ rootLevel d ℓ i := by exact_mod_cast rootLevel_pos i
  refine ⟨-(|m| + 1), ?_⟩
  rw [root'_levelPairing_eq_div, hm, lt_div_iff₀ (by linarith)]
  push_cast
  nlinarith [abs_nonneg (m : K), neg_abs_le (m : K)]

end RootPairing
