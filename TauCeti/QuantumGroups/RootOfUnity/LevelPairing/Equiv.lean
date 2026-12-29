/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.Basic
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.WeightAction

/-!
# Equivalences of the level-`ℓ` pairing in two extreme cases

Let `P` be a finite reduced crystallographic root pairing over a field `K` of characteristic zero,
with weights `M` and coweights `N`, let `d` be a symmetrizer of `P`, and let `ℓ > 0`. The level-`ℓ`
pairing `P_ℓ` (`RootPairing.levelPairing`) has the roots `β^∨/ℓ_β` and the coroots `ℓ_β β`, for
`ℓ_β = ℓ / gcd(ℓ, d_β)`. This file identifies it in the two extreme cases.

* If every `d_β` is prime to `ℓ`, then `P_ℓ` is the dual `P.flip` scaled by `1/ℓ`, and
  multiplication by `ℓ` is an equivalence from `P_ℓ` to `P.flip`
  (`RootPairing.levelPairingEquivFlip`).
* If every `d_β` divides `ℓ`, then `P_ℓ` is equivalent to `P`
  (`RootPairing.nonempty_levelPairing_equiv_self_of_dvd`), by `ℓ ψ⁻¹` for every isomorphism
  `ψ : M ≃ N` with `ψ β = d_β β^∨` and `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩`
  (`RootPairing.levelPairingEquivOfLinearEquiv`). If `P` is a root system, there is exactly one such
  `ψ` (`RootPairing.IsSymmetrizer.weightEquivCoweight`), and it gives the equivalence
  `RootPairing.levelPairingEquivSelf`. This `ψ` is the isomorphism of `M` with `N` given by the
  invariant form for which `d_β = (β, β)/2`.

Let `m` be `1` or a prime number, and let all `d_β` be `1` or `m`. This is the case for the
symmetrizer of an irreducible root system which is `1` on the short roots, where `m ∈ {1, 2, 3}` is
the lacing number. Then `P_ℓ` is equivalent to `P.flip` if `m ∤ ℓ`
(`RootPairing.nonempty_levelPairing_equiv_flip`) and to `P` if `m ∣ ℓ`
(`RootPairing.nonempty_levelPairing_equiv_self`). The roots of `P` need not span in either
statement.

If `P` is irreducible, with a base and the lacing number `m` (`RootPairing.Base.lacingNumber`), and
`d` takes the value `1`, then every `d_β` is `1` or `m`, so the first two equivalences apply:
`RootPairing.levelPairingEquivFlipOfNotLacingNumberDvd` for `m ∤ ℓ` and
`RootPairing.levelPairingEquivSelfOfLacingNumberDvd` for `m ∣ ℓ`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2 and Lemma 1.
-/

public section

open Function Module Set TauCeti

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N) [P.IsCrystallographic]
  [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d)

variable (ℓ : ℕ) [NeZero ℓ]

/-! ### The case of a level prime to the symmetrizer -/

/-- **If every `d_β` is prime to `ℓ`, the level-`ℓ` pairing is the dual root pairing scaled by
`1/ℓ`**: multiplication by `ℓ` is an equivalence. -/
noncomputable def levelPairingEquivFlip (h : ∀ i, ℓ.Coprime (d i)) :
    (P.levelPairing hd ℓ).Equiv P.flip where
  weightMap := LinearEquiv.smulOfNeZero K N (ℓ : K) (NeZero.ne _)
  coweightMap := LinearEquiv.smulOfNeZero K M (ℓ : K) (NeZero.ne _)
  indexEquiv := .refl ι
  weight_coweight_transpose := by
    ext
    simp
  root_weightMap := by
    have hℓ : (ℓ : K) ≠ 0 := NeZero.ne _
    ext i
    simp [levelPairing_root_of_coprime P hd ℓ (h i), smul_smul, hℓ]
  coroot_coweightMap := by
    ext i
    simp [rootLevel_of_coprime (h i)]
  bijective_weightMap := LinearEquiv.bijective _
  bijective_coweightMap := LinearEquiv.bijective _

@[simp]
theorem levelPairingEquivFlip_weightMap_apply (h : ∀ i, ℓ.Coprime (d i)) (y : N) :
    (P.levelPairingEquivFlip hd ℓ h).weightMap y = (ℓ : K) • y :=
  LinearEquiv.smulOfNeZero_apply ..

@[simp]
theorem levelPairingEquivFlip_coweightMap_apply (h : ∀ i, ℓ.Coprime (d i)) (x : M) :
    (P.levelPairingEquivFlip hd ℓ h).coweightMap x = (ℓ : K) • x :=
  LinearEquiv.smulOfNeZero_apply ..

@[simp]
theorem levelPairingEquivFlip_indexEquiv (h : ∀ i, ℓ.Coprime (d i)) :
    (P.levelPairingEquivFlip hd ℓ h).indexEquiv = .refl ι := (rfl)

/-! ### The case of a level divisible by the symmetrizer -/

/-- **If every `d_β` divides `ℓ`, the level-`ℓ` pairing is equivalent to `P`** by `ℓ ψ⁻¹`, for every
linear isomorphism `ψ : M ≃ N` with `ψ β = d_β β^∨` for every root `β` and
`⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩` for every root `β` and every weight `x`. Such a `ψ` exists by
`RootPairing.IsSymmetrizer.exists_linearEquiv`. -/
noncomputable def levelPairingEquivOfLinearEquiv (h : ∀ i, d i ∣ ℓ) (ψ : M ≃ₗ[K] N)
    (hψ : ∀ i, ψ (P.root i) = (d i : K) • P.coroot i)
    (hψ' : ∀ i x, P.root' i (ψ x) = d i * P.coroot' i x) : (P.levelPairing hd ℓ).Equiv P :=
  let f : N ≃ₗ[K] M := ψ.symm.trans (.smulOfNeZero K M (ℓ : K) (NeZero.ne _))
  have hf (y : N) : f y = (ℓ : K) • ψ.symm y := by simp [f]
  .ofWeightEquiv (P.levelPairing hd ℓ) P f (.refl ι)
    (fun i ↦ by
      rw [Equiv.refl_apply]
      have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
      have hℓ : (ℓ : K) ≠ 0 := NeZero.ne _
      have hr : ψ.symm (P.coroot i) = (d i : K)⁻¹ • P.root i := by
        rw [LinearEquiv.symm_apply_eq, map_smul, hψ, inv_smul_smul₀ hi]
      have hs : (ℓ : K) * ((d i : K) / ℓ * (d i : K)⁻¹) = 1 := by field_simp
      simp [levelPairing_root_of_dvd P hd ℓ (h i), hf, hr, smul_smul, hs])
    fun i y ↦ by
      rw [Equiv.refl_apply]
      have hs : (rootLevel d ℓ i : K) * d i = ℓ := by exact_mod_cast rootLevel_mul_of_dvd (h i)
      have h' : P.root' i y = d i * P.coroot' i (ψ.symm y) := by
        simpa only [LinearEquiv.apply_symm_apply] using hψ' i (ψ.symm y)
      calc P.coroot' i (f y) = ℓ * P.coroot' i (ψ.symm y) := by rw [hf, map_smul, smul_eq_mul]
        _ = rootLevel d ℓ i * P.root' i y := by rw [h', ← hs, mul_assoc]
        _ = (P.levelPairing hd ℓ).coroot' i y := by simp

@[simp]
theorem levelPairingEquivOfLinearEquiv_weightMap_apply (h : ∀ i, d i ∣ ℓ) (ψ : M ≃ₗ[K] N)
    (hψ : ∀ i, ψ (P.root i) = (d i : K) • P.coroot i)
    (hψ' : ∀ i x, P.root' i (ψ x) = d i * P.coroot' i x) (y : N) :
    (P.levelPairingEquivOfLinearEquiv hd ℓ h ψ hψ hψ').weightMap y = (ℓ : K) • ψ.symm y := by
  rw [← Equiv.weightEquiv_apply, levelPairingEquivOfLinearEquiv]
  simp only [Equiv.weightEquiv_ofWeightEquiv, LinearEquiv.trans_apply,
    LinearEquiv.smulOfNeZero_apply]

@[simp]
theorem levelPairingEquivOfLinearEquiv_indexEquiv (h : ∀ i, d i ∣ ℓ) (ψ : M ≃ₗ[K] N)
    (hψ : ∀ i, ψ (P.root i) = (d i : K) • P.coroot i)
    (hψ' : ∀ i x, P.root' i (ψ x) = d i * P.coroot' i x) :
    (P.levelPairingEquivOfLinearEquiv hd ℓ h ψ hψ hψ').indexEquiv = .refl ι :=
  Equiv.indexEquiv_ofWeightEquiv ..

variable {ℓ} in
/-- **If every `d_β` divides `ℓ`, the level-`ℓ` pairing is equivalent to `P`.** The roots need not
span. For a root system, a canonical equivalence is `RootPairing.levelPairingEquivSelf`; in general
`RootPairing.levelPairingEquivOfLinearEquiv` gives one for each linear isomorphism `ψ : M ≃ N` that
satisfies its two conditions. -/
theorem nonempty_levelPairing_equiv_self_of_dvd (h : ∀ i, d i ∣ ℓ) :
    Nonempty ((P.levelPairing hd ℓ).Equiv P) :=
  let ⟨ψ, hψ, hψ'⟩ := hd.exists_linearEquiv
  ⟨P.levelPairingEquivOfLinearEquiv hd ℓ h ψ hψ hψ'⟩

section Dvd

variable [P.IsRootSystem]

/-- **If every `d_β` divides `ℓ`, the level-`ℓ` pairing of a root system `P` is equivalent to `P`**,
by `ℓ` times the isomorphism of coweights and weights given by the symmetrizer. -/
noncomputable def levelPairingEquivSelf (h : ∀ i, d i ∣ ℓ) : (P.levelPairing hd ℓ).Equiv P :=
  P.levelPairingEquivOfLinearEquiv hd ℓ h hd.weightEquivCoweight hd.weightEquivCoweight_root
    hd.root'_weightEquivCoweight

@[simp]
theorem levelPairingEquivSelf_weightMap_apply (h : ∀ i, d i ∣ ℓ) (y : N) :
    (P.levelPairingEquivSelf hd ℓ h).weightMap y = (ℓ : K) • hd.weightEquivCoweight.symm y := by
  simp [levelPairingEquivSelf]

@[simp]
theorem levelPairingEquivSelf_indexEquiv (h : ∀ i, d i ∣ ℓ) :
    (P.levelPairingEquivSelf hd ℓ h).indexEquiv = .refl ι := by
  simp [levelPairingEquivSelf]

/-- The equivalence is given on coweights by the same map as on weights, because the invariant form
is symmetric. -/
@[simp]
theorem levelPairingEquivSelf_coweightMap_apply (h : ∀ i, d i ∣ ℓ) (y : N) :
    (P.levelPairingEquivSelf hd ℓ h).coweightMap y = (ℓ : K) • hd.weightEquivCoweight.symm y := by
  suffices H : (P.levelPairingEquivSelf hd ℓ h).coweightMap =
      (ℓ : K) • hd.weightEquivCoweight.symm.toLinearMap from LinearMap.congr_fun H y
  refine LinearMap.ext_on_range (v := P.coroot) IsRootSystem.span_coroot_eq_top fun i ↦ ?_
  have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  have hℓ : (rootLevel d ℓ i : K) * d i = ℓ := by exact_mod_cast rootLevel_mul_of_dvd (h i)
  refine (congrFun (P.levelPairingEquivSelf hd ℓ h).coroot_coweightMap i).trans ?_
  simp [smul_smul, ← hℓ, hi]

end Dvd

/-! ### Symmetrizers with values `1` and `m` -/

variable {ℓ} {m : ℕ}

/-- **If the `d_β` are `1` or `m`, for `m` equal to `1` or prime, and `m ∤ ℓ`, the level-`ℓ` pairing
is equivalent to the dual root pairing.** -/
theorem nonempty_levelPairing_equiv_flip (hm : m = 1 ∨ m.Prime) (hdm : ∀ i, d i = 1 ∨ d i = m)
    (h : ¬ m ∣ ℓ) : Nonempty ((P.levelPairing hd ℓ).Equiv P.flip) := by
  have hm : m.Prime := hm.resolve_left fun h1 ↦ h (h1 ▸ one_dvd ℓ)
  refine ⟨P.levelPairingEquivFlip hd ℓ fun i ↦ ?_⟩
  rcases hdm i with hi | hi <;> rw [hi]
  · exact ℓ.coprime_one_right
  · exact (hm.coprime_iff_not_dvd.mpr h).symm

/-- **If the `d_β` are `1` or `m` and `m ∣ ℓ`, the level-`ℓ` pairing is equivalent to `P`.** -/
theorem nonempty_levelPairing_equiv_self (hdm : ∀ i, d i = 1 ∨ d i = m) (h : m ∣ ℓ) :
    Nonempty ((P.levelPairing hd ℓ).Equiv P) :=
  P.nonempty_levelPairing_equiv_self_of_dvd hd fun i ↦
    (hdm i).elim (fun hi ↦ hi ▸ one_dvd ℓ) fun hi ↦ hi ▸ h

end RootPairing

/-! ### Irreducible root pairings -/

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Fintype ι] [Nonempty ι] (P : RootPairing ι K M N)
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {d : ι → ℕ} (hd : P.IsSymmetrizer d)
  (b : P.Base) (h : ∃ i, d i = 1) {ℓ : ℕ} [NeZero ℓ]

/-- **If the lacing number of an irreducible root pairing `P` does not divide `ℓ`, the level-`ℓ`
pairing is equivalent to the dual root pairing**, by multiplication by `ℓ`. The symmetrizer takes
the value `1`. -/
noncomputable def levelPairingEquivFlipOfNotLacingNumberDvd (hℓ : ¬ b.lacingNumber ∣ ℓ) :
    (P.levelPairing hd ℓ).Equiv P.flip :=
  P.levelPairingEquivFlip hd ℓ (hd.coprime_of_not_lacingNumber_dvd b h hℓ)

@[simp]
theorem levelPairingEquivFlipOfNotLacingNumberDvd_weightMap_apply (hℓ : ¬ b.lacingNumber ∣ ℓ)
    (y : N) :
    (P.levelPairingEquivFlipOfNotLacingNumberDvd hd b h hℓ).weightMap y = (ℓ : K) • y := by
  rw [levelPairingEquivFlipOfNotLacingNumberDvd, levelPairingEquivFlip_weightMap_apply]

@[simp]
theorem levelPairingEquivFlipOfNotLacingNumberDvd_coweightMap_apply (hℓ : ¬ b.lacingNumber ∣ ℓ)
    (x : M) :
    (P.levelPairingEquivFlipOfNotLacingNumberDvd hd b h hℓ).coweightMap x = (ℓ : K) • x := by
  rw [levelPairingEquivFlipOfNotLacingNumberDvd, levelPairingEquivFlip_coweightMap_apply]

@[simp]
theorem levelPairingEquivFlipOfNotLacingNumberDvd_indexEquiv (hℓ : ¬ b.lacingNumber ∣ ℓ) :
    (P.levelPairingEquivFlipOfNotLacingNumberDvd hd b h hℓ).indexEquiv = .refl ι := by
  rw [levelPairingEquivFlipOfNotLacingNumberDvd, levelPairingEquivFlip_indexEquiv]

/-- **If the lacing number of an irreducible root pairing `P` divides `ℓ`, the level-`ℓ` pairing is
equivalent to `P`**, by `ℓ` times the isomorphism of coweights and weights given by the symmetrizer.
The symmetrizer takes the value `1`. -/
noncomputable def levelPairingEquivSelfOfLacingNumberDvd (hℓ : b.lacingNumber ∣ ℓ) :
    (P.levelPairing hd ℓ).Equiv P :=
  P.levelPairingEquivSelf hd ℓ (hd.dvd_of_lacingNumber_dvd b h hℓ)

@[simp]
theorem levelPairingEquivSelfOfLacingNumberDvd_weightMap_apply (hℓ : b.lacingNumber ∣ ℓ) (y : N) :
    (P.levelPairingEquivSelfOfLacingNumberDvd hd b h hℓ).weightMap y =
      (ℓ : K) • hd.weightEquivCoweight.symm y := by
  rw [levelPairingEquivSelfOfLacingNumberDvd, levelPairingEquivSelf_weightMap_apply]

/-- The equivalence is given on coweights by the same map as on weights, because the invariant form
is symmetric. -/
@[simp]
theorem levelPairingEquivSelfOfLacingNumberDvd_coweightMap_apply (hℓ : b.lacingNumber ∣ ℓ)
    (y : N) :
    (P.levelPairingEquivSelfOfLacingNumberDvd hd b h hℓ).coweightMap y =
      (ℓ : K) • hd.weightEquivCoweight.symm y := by
  rw [levelPairingEquivSelfOfLacingNumberDvd, levelPairingEquivSelf_coweightMap_apply]

@[simp]
theorem levelPairingEquivSelfOfLacingNumberDvd_indexEquiv (hℓ : b.lacingNumber ∣ ℓ) :
    (P.levelPairingEquivSelfOfLacingNumberDvd hd b h hℓ).indexEquiv = .refl ι := by
  rw [levelPairingEquivSelfOfLacingNumberDvd, levelPairingEquivSelf_indexEquiv]

end RootPairing
