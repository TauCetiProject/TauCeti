/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.RootSystem.Rescale
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.Base.Integral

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
on the same simple indices, with simple roots `hᵢ/ℓᵢ` (`RootPairing.Base.levelPairing`). Its roots
span the span of the coroots of `P` and its coroots the span of the roots of `P`
(`RootPairing.rootSpan_levelPairing`, `RootPairing.corootSpan_levelPairing`), so `P_ℓ` is a root
system exactly when the coroots of `P` span `N`.

Two cases recover the two descriptions of `W_ℓ` in Sawin's Lemma 1. When `d_β` is prime to `ℓ`,
`ℓ_β = ℓ` (`TauCeti.rootLevel_of_coprime`), and the root of `P_ℓ` is `β^∨/ℓ`. When `d_β` divides
`ℓ`, `ℓ_β d_β = ℓ` (`TauCeti.rootLevel_mul_of_dvd`), and the root of `P_ℓ` is `(d_β/ℓ) β^∨`, the
image of `β/ℓ` under the form. For an irreducible root system with lacing number `m ∈ {1, 2, 3}`
and `d_β ∈ {1, m}`, these are the cases `m ∤ ℓ` and `m ∣ ℓ`.

## Main definitions

* `TauCeti.rootLevel`: the level `ℓ_β = ℓ / gcd(ℓ, d_β)` of a root.
* `RootPairing.levelPairing`: the level-`ℓ` pairing, with roots `β^∨/ℓ_β` and coroots `ℓ_β β`.
* `RootPairing.Base.levelPairing`: the base of the level-`ℓ` pairing given by a base of `P`.

## Main results

* `RootPairing.pairing_levelPairing`: `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ = (ℓⱼ/ℓᵢ) ⟨αⱼ, αᵢ^∨⟩`.
* `RootPairing.levelPairing_isCrystallographic`, `RootPairing.levelPairing_isReduced`: the
  level-`ℓ` pairing is crystallographic and reduced.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2 and Lemma 1.
-/

public section

open Function Module Submodule

namespace TauCeti

variable {ι : Type*}

/-- The **level of a root** at level `ℓ`: `ℓ_β = ℓ / gcd(ℓ, d_β)` for a symmetrizer `d`. -/
def rootLevel (d : ι → ℕ) (ℓ : ℕ) (i : ι) : ℕ :=
  ℓ / ℓ.gcd (d i)

variable {d : ι → ℕ} {ℓ : ℕ}

theorem rootLevel_mul_gcd (i : ι) : rootLevel d ℓ i * ℓ.gcd (d i) = ℓ :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem rootLevel_pos [NeZero ℓ] (i : ι) : 0 < rootLevel d ℓ i :=
  Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos ℓ)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ))

theorem rootLevel_cast_ne_zero {K : Type*} [Semiring K] [CharZero K] [NeZero ℓ] (i : ι) :
    (rootLevel d ℓ i : K) ≠ 0 := by
  exact_mod_cast (rootLevel_pos i).ne'

/-- If `d_β` is prime to `ℓ`, then `ℓ_β = ℓ`. -/
theorem rootLevel_of_coprime {i : ι} (h : ℓ.Coprime (d i)) : rootLevel d ℓ i = ℓ := by
  rw [rootLevel, Nat.Coprime.gcd_eq_one h, Nat.div_one]

/-- If `d_β` divides `ℓ`, then `ℓ_β d_β = ℓ`. -/
theorem rootLevel_mul_of_dvd {i : ι} (h : d i ∣ ℓ) : rootLevel d ℓ i * d i = ℓ := by
  rw [← Nat.gcd_eq_right h]
  exact rootLevel_mul_gcd i

end TauCeti

namespace RootPairing

open TauCeti

/-- `gcd(ℓ, dⱼ)` divides `gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`. -/
theorem IsSymmetrizer.gcd_dvd_gcd_mul_pairingIn {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
    {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) (i j : ι) :
    ((ℓ.gcd (d j) : ℕ) : ℤ) ∣ (ℓ.gcd (d i) : ℕ) * P.pairingIn ℤ j i := by
  -- it divides `ℓ ⟨αⱼ, αᵢ^∨⟩`, and it divides `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    ← Nat.gcd_mul_right]
  refine Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) ?_
  have h := congrArg Int.natAbs (hd.mul_pairingIn i j)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
  rw [h]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _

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
  simp only [levelScale, rootLevel, hd.apply_reflectionPerm]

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

/-! The lemmas below close with `P.flip.root i = P.coroot i`, `P.flip.reflectionPerm = ...` and
the like, which hold by definition of `RootPairing.flip`. -/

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
instance levelPairing_isCrystallographic : (P.levelPairing hd ℓ).IsCrystallographic := by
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
instance levelPairing_isReduced : (P.levelPairing hd ℓ).IsReduced := by
  exact P.flip.rescale_isReduced _ _ _

/-- `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ gcd(ℓ, dⱼ) = gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`, as integers. -/
theorem pairingIn_levelPairing_mul_gcd (i j : ι) :
    (P.levelPairing hd ℓ).pairingIn ℤ i j * ℓ.gcd (d j) = ℓ.gcd (d i) * P.pairingIn ℤ j i := by
  have h := P.pairing_levelPairing_mul_gcd hd ℓ i j
  rw [← (P.levelPairing hd ℓ).algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ,
    algebraMap_int_eq, eq_intCast, eq_intCast] at h
  exact_mod_cast h

/-- The roots of the level-`ℓ` pairing span the span of the coroots of `P`. -/
theorem rootSpan_levelPairing : (P.levelPairing hd ℓ).rootSpan K = P.corootSpan K := by
  apply le_antisymm <;> rw [rootSpan, corootSpan, span_le] <;> rintro _ ⟨i, rfl⟩
  · rw [levelPairing_root]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · have : P.coroot i = (rootLevel d ℓ i : K) • (P.levelPairing hd ℓ).root i := by
      rw [levelPairing_root, smul_smul, mul_inv_cancel₀ (rootLevel_cast_ne_zero i), one_smul]
    rw [this]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- The coroots of the level-`ℓ` pairing span the span of the roots of `P`. -/
theorem corootSpan_levelPairing : (P.levelPairing hd ℓ).corootSpan K = P.rootSpan K := by
  apply le_antisymm <;> rw [rootSpan, corootSpan, span_le] <;> rintro _ ⟨i, rfl⟩
  · rw [levelPairing_coroot]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · have : P.root i = (rootLevel d ℓ i : K)⁻¹ • (P.levelPairing hd ℓ).coroot i := by
      rw [levelPairing_coroot, smul_smul, inv_mul_cancel₀ (rootLevel_cast_ne_zero i), one_smul]
    rw [this]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- If `d_β` is prime to `ℓ`, the root `β^∨/ℓ_β` of the level-`ℓ` pairing is `β^∨/ℓ`. -/
theorem levelPairing_root_of_coprime {i : ι} (h : ℓ.Coprime (d i)) :
    (P.levelPairing hd ℓ).root i = (ℓ : K)⁻¹ • P.coroot i := by
  rw [levelPairing_root, rootLevel_of_coprime h]

/-- If `d_β` divides `ℓ`, the root `β^∨/ℓ_β` of the level-`ℓ` pairing is `(d_β/ℓ) β^∨`, the image
of `β/ℓ` under the form `β ↦ d_β β^∨`. -/
theorem levelPairing_root_of_dvd {i : ι} (h : d i ∣ ℓ) :
    (P.levelPairing hd ℓ).root i = ((d i : K) / ℓ) • P.coroot i := by
  have h' : (rootLevel d ℓ i : K) * d i = ℓ := by exact_mod_cast rootLevel_mul_of_dvd h
  have hd0 : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  rw [levelPairing_root, ← h', div_mul_cancel_right₀ hd0]

namespace Base

variable {P}

/-- **The base of the level-`ℓ` pairing**: for a base `b` of `P`, the scaled simple coroots
`hᵢ/ℓᵢ`, `i ∈ b.support`, are a base of the level-`ℓ` pairing. -/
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

end Base

end RootPairing
