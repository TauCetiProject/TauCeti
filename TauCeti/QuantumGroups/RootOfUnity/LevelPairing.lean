/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.RootSystem.Rescale
public import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The level-`ℓ` pairing of a root system

Let `P` be a finite, reduced, crystallographic root pairing over a field `K` of characteristic
zero, with roots `β ∈ M` and coroots `β^∨ ∈ N`. A **symmetrizer** is a family `d` of positive
integers, one for each root, with `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`
(`RootPairing.IsSymmetrizer`): the numbers `d_β = (β, β)/2` for a `W`-invariant form `(-, -)`,
which the quantum group at a root of unity normalizes to be `1` on the short roots of each simple
factor. A symmetrizer is invariant under the reflections
(`RootPairing.IsSymmetrizer.apply_reflectionPerm`).

For a positive integer `ℓ`, the order of `q²` for a root of unity `q`, the **level of a root** is
`ℓ_β = ℓ / gcd(ℓ, d_β)` (`RootPairing.rootLevel`), and the **level-`ℓ` pairing** `P_ℓ`
(`RootPairing.levelPairing`) is the root pairing on `N` and `M` with roots `β^∨/ℓ_β` and coroots
`ℓ_β β`. It is the flip of `P` rescaled by the invariant family `1/ℓ_β`
(`RootPairing.rescale`), so it has the reflections of `P`, and its roots, viewed as functionals
`x ↦ ⟨x, β^∨⟩/ℓ_β` on the weights, cut out the walls `⟨x, β^∨⟩ ∈ ℓ_β ℤ` of the affine Weyl group
`W_ℓ` acting on weights.

The level-`ℓ` pairing is reduced and crystallographic: `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ = (gᵢ/gⱼ) ⟨αⱼ, αᵢ^∨⟩`
with `g_β = gcd(ℓ, d_β)`, and `gⱼ` divides `gᵢ ⟨αⱼ, αᵢ^∨⟩` because it divides both
`ℓ ⟨αⱼ, αᵢ^∨⟩` and `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`. A base `b` of `P` gives a base of `P_ℓ` on the
same simple indices, with simple roots `hᵢ/ℓᵢ` (`RootPairing.Base.level`). Its roots span the span
of the coroots of `P` (`RootPairing.rootSpan_levelPairing`), so `P_ℓ` is a root system exactly when
the coroots of `P` span `N`.

Two cases recover the two descriptions of `W_ℓ` in Sawin's Lemma 1. When every `d_β` is prime to
`ℓ`, every `ℓ_β = ℓ` (`RootPairing.rootLevel_of_coprime`), and `P_ℓ` is the flip of `P` with roots
scaled by `1/ℓ`. When every `d_β` divides `ℓ`, `ℓ_β d_β = ℓ` (`RootPairing.rootLevel_mul_of_dvd`),
and the roots of `P_ℓ` are `(d_β/ℓ) β^∨`, the images of the roots `β/ℓ` of `P` under the form.
For an irreducible root system with lacing number `m ∈ {1, 2, 3}` and `d_β ∈ {1, m}`, these are the
cases `m ∤ ℓ` and `m ∣ ℓ`.

## Main definitions

* `RootPairing.IsSymmetrizer`: a positive symmetrizer of the pairings of a root pairing.
* `RootPairing.rootLevel`: the level `ℓ_β = ℓ / gcd(ℓ, d_β)` of a root.
* `RootPairing.levelPairing`: the level-`ℓ` pairing, with roots `β^∨/ℓ_β` and coroots `ℓ_β β`.
* `RootPairing.Base.level`: the base of the level-`ℓ` pairing given by a base of `P`.

## Main results

* `RootPairing.pairing_levelPairing`: `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ = (ℓⱼ/ℓᵢ) ⟨αⱼ, αᵢ^∨⟩`.
* `RootPairing.levelPairing_isCrystallographic`, `RootPairing.levelPairing_isReduced`: the
  level-`ℓ` pairing is crystallographic and reduced.
* `RootPairing.Base.root_mem_span_int_of_reflectionPerm_eq`: for any crystallographic root
  pairing with the reflection permutations of `P`, every root lies in the `ℤ`-span of the simple
  roots of a base of `P`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2 and Lemma 1.
-/

@[expose] public section

open Function Module Submodule

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [P.IsCrystallographic]

/-- A **symmetrizer** of a crystallographic root pairing: positive integers `dᵢ`, one for each
root, with `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`. For a `W`-invariant form `(-, -)` taking even values
`(β, β)` on the roots, `d_β = (β, β)/2` is one, since `(αⱼ, αᵢ) = dᵢ ⟨αⱼ, αᵢ^∨⟩`. -/
structure IsSymmetrizer (d : ι → ℕ) : Prop where
  pos (i : ι) : 0 < d i
  mul_pairingIn (i j : ι) : (d i : ℤ) * P.pairingIn ℤ j i = d j * P.pairingIn ℤ i j

namespace IsSymmetrizer

variable {P} {d : ι → ℕ} (hd : P.IsSymmetrizer d)
include hd

/-- **A symmetrizer is invariant under the reflections.** Writing `k = sᵢ j`, the symmetry
condition for `k` and `i` gives `dₖ ⟨αᵢ, αⱼ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`, and if `⟨αᵢ, αⱼ^∨⟩ = 0` then
`⟨αⱼ, αᵢ^∨⟩ = 0` as well, so `sᵢ` fixes `αⱼ`. -/
theorem apply_reflectionPerm (i j : ι) : d (P.reflectionPerm i j) = d j := by
  have hdi : (d i : ℤ) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  by_cases hp : P.pairingIn ℤ i j = 0
  · have hp' : P.pairingIn ℤ j i = 0 := by
      have h := hd.mul_pairingIn i j
      rw [hp, mul_zero, mul_eq_zero] at h
      exact h.resolve_left hdi
    have hk : P.root (P.reflectionPerm i j) = P.root j := by
      rw [root_reflectionPerm, P.reflection_apply_root' ℤ, hp', zero_smul, sub_zero]
    rw [P.root.injective hk]
  · have h := hd.mul_pairingIn (P.reflectionPerm i j) i
    rw [pairingIn_reflectionPerm, pairingIn_reflectionPerm_self_left, ← pairingIn_reflectionPerm,
      pairingIn_reflectionPerm_self_right, mul_neg, mul_neg, hd.mul_pairingIn i j, neg_inj] at h
    exact_mod_cast mul_right_cancel₀ hp h

omit [CharZero K] in
/-- `gcd(ℓ, dⱼ)` divides `gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`: it divides `ℓ ⟨αⱼ, αᵢ^∨⟩`, and it divides
`dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`. -/
theorem gcd_dvd_gcd_mul_pairingIn (ℓ : ℕ) (i j : ι) :
    ((ℓ.gcd (d j) : ℕ) : ℤ) ∣ (ℓ.gcd (d i) : ℕ) * P.pairingIn ℤ j i := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    ← Nat.gcd_mul_right]
  refine Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) ?_
  have h := congrArg Int.natAbs (hd.mul_pairingIn i j)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
  rw [h]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _

end IsSymmetrizer

/-- The **level of a root** at level `ℓ`: `ℓ_β = ℓ / gcd(ℓ, d_β)` for a symmetrizer `d`. -/
def rootLevel (d : ι → ℕ) (ℓ : ℕ) (i : ι) : ℕ :=
  ℓ / ℓ.gcd (d i)

section rootLevel

variable {d : ι → ℕ} {ℓ : ℕ}

theorem rootLevel_mul_gcd (i : ι) : rootLevel d ℓ i * ℓ.gcd (d i) = ℓ :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem rootLevel_pos [NeZero ℓ] (i : ι) : 0 < rootLevel d ℓ i :=
  Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos ℓ)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ))

/-- If `d_β` is prime to `ℓ`, then `ℓ_β = ℓ`. -/
theorem rootLevel_of_coprime {i : ι} (h : ℓ.Coprime (d i)) : rootLevel d ℓ i = ℓ := by
  rw [rootLevel, Nat.Coprime.gcd_eq_one h, Nat.div_one]

/-- If `d_β` divides `ℓ`, then `ℓ_β d_β = ℓ`. -/
theorem rootLevel_mul_of_dvd {i : ι} (h : d i ∣ ℓ) : rootLevel d ℓ i * d i = ℓ := by
  rw [← Nat.gcd_eq_right h]
  exact rootLevel_mul_gcd i

end rootLevel

variable [Finite ι] [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) [NeZero ℓ]

/-- The unit `1/ℓ_β` by which the level-`ℓ` pairing rescales the coroot `β^∨`. -/
noncomputable def levelScale (i : ι) : Kˣ :=
  (Units.mk0 (rootLevel d ℓ i : K) (by exact_mod_cast (rootLevel_pos (d := d) (ℓ := ℓ) i).ne'))⁻¹

omit [P.IsCrystallographic] [Finite ι] [P.IsReduced] in
@[simp]
theorem coe_levelScale (i : ι) : (levelScale (K := K) (d := d) ℓ i : K) = (rootLevel d ℓ i : K)⁻¹ :=
  rfl

omit [P.IsCrystallographic] [Finite ι] [P.IsReduced] in
@[simp]
theorem coe_inv_levelScale (i : ι) :
    ((levelScale (K := K) (d := d) ℓ i)⁻¹ : Kˣ) = (rootLevel d ℓ i : K) := by
  simp [levelScale]

omit [Finite ι] [P.IsReduced] in
include hd in
theorem levelScale_reflectionPerm (i j : ι) :
    levelScale (K := K) (d := d) ℓ (P.reflectionPerm i j) = levelScale (K := K) (d := d) ℓ j := by
  simp only [levelScale, rootLevel, hd.apply_reflectionPerm]

/-- **The level-`ℓ` pairing** `P_ℓ` of a root pairing `P` with symmetrizer `d`: the root pairing
on the coweights and weights of `P` with roots `β^∨/ℓ_β` and coroots `ℓ_β β`, where
`ℓ_β = ℓ / gcd(ℓ, d_β)`. It is the flip of `P` rescaled by `1/ℓ_β`. -/
noncomputable def levelPairing : RootPairing ι K N M :=
  P.flip.rescale (levelScale (K := K) (d := d) ℓ) (levelScale_reflectionPerm P hd ℓ)
    (have := P.flip_isReduced; injective_smul_root P.flip (levelScale_reflectionPerm P hd ℓ))
    (by
      have := P.flip_isReduced
      have : HasUniqueDiv M := .of_isTorsionFree K M
      have : HasUniqueDiv N := .of_isTorsionFree K N
      exact P.flip.injective_inv_smul_coroot
        (injective_smul_root P.flip (levelScale_reflectionPerm P hd ℓ)))

@[simp]
theorem levelPairing_toLinearMap : (P.levelPairing hd ℓ).toLinearMap = P.toLinearMap.flip :=
  rfl

/-- The roots of the level-`ℓ` pairing are the coroots `β^∨` scaled by `1/ℓ_β`. -/
@[simp]
theorem levelPairing_root (i : ι) :
    (P.levelPairing hd ℓ).root i = (rootLevel d ℓ i : K)⁻¹ • P.coroot i :=
  rfl

/-- The coroots of the level-`ℓ` pairing are the roots `β` scaled by `ℓ_β`. -/
@[simp]
theorem levelPairing_coroot (i : ι) :
    (P.levelPairing hd ℓ).coroot i = (rootLevel d ℓ i : K) • P.root i := by
  change ((levelScale (K := K) (d := d) ℓ i)⁻¹ : Kˣ) • P.root i = _
  rw [Units.smul_def, coe_inv_levelScale]

@[simp]
theorem levelPairing_reflectionPerm (i : ι) :
    (P.levelPairing hd ℓ).reflectionPerm i = P.reflectionPerm i :=
  rfl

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
theorem pairing_levelPairing (i j : ι) :
    (P.levelPairing hd ℓ).pairing i j =
      (rootLevel d ℓ i : K)⁻¹ * rootLevel d ℓ j * P.pairing j i := by
  refine (P.flip.pairing_rescale _ _ _ i j).trans ?_
  rw [coe_levelScale, coe_inv_levelScale, pairing_flip]

/-- `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩ gcd(ℓ, dⱼ) = gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`. -/
theorem pairing_levelPairing_mul_gcd (i j : ι) :
    (P.levelPairing hd ℓ).pairing i j * (ℓ.gcd (d j) : K) =
      (ℓ.gcd (d i) : K) * P.pairing j i := by
  have hi : (rootLevel d ℓ i : K) * ℓ.gcd (d i) = ℓ := by exact_mod_cast rootLevel_mul_gcd i
  have hj : (rootLevel d ℓ j : K) * ℓ.gcd (d j) = ℓ := by exact_mod_cast rootLevel_mul_gcd j
  have hi0 : (rootLevel d ℓ i : K) ≠ 0 := by exact_mod_cast (rootLevel_pos i).ne'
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
  have := P.flip_isReduced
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
  · exact smul_mem _ _ (subset_span ⟨i, rfl⟩)
  · have : P.coroot i = (rootLevel d ℓ i : K) • (P.levelPairing hd ℓ).root i := by
      rw [levelPairing_root, smul_smul, mul_inv_cancel₀ (by exact_mod_cast (rootLevel_pos i).ne'),
        one_smul]
    rw [this]
    exact smul_mem _ _ (subset_span ⟨i, rfl⟩)

/-- If every `d_β` is prime to `ℓ`, the roots of the level-`ℓ` pairing are the coroots `β^∨/ℓ`. -/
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

omit [CharZero K] [P.IsCrystallographic] [Finite ι] [P.IsReduced] [NeZero ℓ] in
/-- **The roots of a crystallographic pairing with the reflections of `P` lie in the `ℤ`-span of
the simple roots of a base of `P`.** If a crystallographic root pairing `Q` on the same root
indices permutes them by the same reflections as `P`, then for any base `b` of `P` the roots of
`Q` lie in the `ℤ`-span of `{Q.root i : i ∈ b.support}`: that span contains the simple roots, is
stable under negation and under `sⱼ` for `j ∈ b.support`, and every root is reached from the
simple roots by negation and simple reflections. -/
theorem root_mem_span_int_of_reflectionPerm_eq [Finite ι] [CharZero K] [P.IsCrystallographic]
    [P.IsReduced] (b : P.Base) {M' N' : Type*} [AddCommGroup M'] [Module K M'] [AddCommGroup N']
    [Module K N']
    (Q : RootPairing ι K M' N') [Q.IsCrystallographic]
    (hQ : ∀ i, Q.reflectionPerm i = P.reflectionPerm i) (i : ι) :
    Q.root i ∈ span ℤ (Q.root '' b.support) := by
  refine b.induction_reflect i (fun k hk ↦ ?_)
    (fun k hk ↦ subset_span (Set.mem_image_of_mem Q.root hk)) (fun k j hk hj ↦ ?_)
  · rw [← hQ, root_reflectionPerm, reflection_apply_self]
    exact neg_mem hk
  · rw [← hQ, root_reflectionPerm, Q.reflection_apply_root' ℤ]
    exact sub_mem hk (zsmul_mem (subset_span (Set.mem_image_of_mem Q.root hj)) _)

/-- **The base of the level-`ℓ` pairing**: for a base `b` of `P`, the scaled simple coroots
`hᵢ/ℓᵢ`, `i ∈ b.support`, are a base of the level-`ℓ` pairing. The pairings between distinct
simple roots keep their sign, since `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩` is a positive multiple of
`⟨αⱼ, αᵢ^∨⟩`, and every root and coroot of the level-`ℓ` pairing lies in the `ℤ`-span of the simple
ones by `RootPairing.Base.root_mem_span_int_of_reflectionPerm_eq`. -/
noncomputable def level (b : P.Base) : (P.levelPairing hd ℓ).Base :=
  Base.mkOfPairwiseLEZero (P.levelPairing hd ℓ) (s := b.support)
    (by
      have h := b.linearIndepOn_coroot.linearIndependent.units_smul
        (fun i : b.support ↦ levelScale (K := K) (d := d) ℓ i)
      exact h)
    (fun i hi j hj hij ↦ by
      have h := P.pairingIn_levelPairing_mul_gcd hd ℓ i j
      have hle := b.pairingIn_le_zero_of_ne (Ne.symm hij) hj hi
      have hpos : (0 : ℤ) < ℓ.gcd (d j) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ)
      nlinarith)
    (b.root_mem_span_int_of_reflectionPerm_eq (P.levelPairing hd ℓ).flip fun _ ↦ rfl)
    (b.root_mem_span_int_of_reflectionPerm_eq (P.levelPairing hd ℓ) fun _ ↦ rfl)

@[simp]
theorem level_support (b : P.Base) : (b.level hd ℓ).support = b.support :=
  Base.mkOfPairwiseLEZero_support ..

end Base

end RootPairing
