/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# The level-`ℓ` pairing is the dual root system or the root system itself

Let `P` be a finite reduced crystallographic root pairing over a field `K` of characteristic zero,
with weights `M` and coweights `N`, let `d` be a symmetrizer of `P`, and let `ℓ > 0`. The level-`ℓ`
pairing `P_ℓ` (`RootPairing.levelPairing`) has the roots `β^∨/ℓ_β` and the coroots `ℓ_β β`, for
`ℓ_β = ℓ / gcd(ℓ, d_β)`. This file identifies it in the two extreme cases.

* If every `d_β` is prime to `ℓ`, then `P_ℓ` is the dual `P.flip` scaled by `1/ℓ`, and
  multiplication by `ℓ` is an equivalence from `P_ℓ` to `P.flip`
  (`RootPairing.levelPairingEquivFlip`).
* If every `d_β` divides `ℓ` and `P` is a root system, then `P_ℓ` is equivalent to `P`
  (`RootPairing.levelPairingEquivSelf`). The equivalence is `ℓ` times the isomorphism `N ≃ M`
  inverse to `β ↦ d_β β^∨` (`RootPairing.IsSymmetrizer.weightEquivCoweight`). This is the
  isomorphism of `M` with `N` given by the invariant form for which `d_β = (β, β)/2`.

Let `m` be `1` or a prime number, and let all `d_β` be `1` or `m`. This is the case for the
symmetrizer of an irreducible root system which is `1` on the short roots, where `m ∈ {1, 2, 3}` is
the lacing number. Then the first case applies if `m ∤ ℓ`, and the second if `m ∣ ℓ`
(`RootPairing.nonempty_levelPairing_equiv_flip`, `RootPairing.nonempty_levelPairing_equiv_self`).

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2 and Lemma 1.
-/

public section

open Function Module Set TauCeti

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N} [P.IsCrystallographic]
  [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d)

/-! ### The isomorphism of weights and coweights given by a symmetrizer -/

section Symmetrizer

variable [P.IsRootSystem]

include hd in
private theorem IsSymmetrizer.exists_linearEquiv :
    ∃ ψ : M ≃ₗ[K] N, ∀ i, ψ (P.root i) = (d i : K) • P.coroot i := by
  obtain ⟨ψ, hψ⟩ := hd.exists_linearMap P.nonempty_base.some
  have : FiniteDimensional K M := Module.finite_def.mpr <|
    IsRootSystem.span_root_eq_top (P := P) ▸ Submodule.fg_span (finite_range P.root)
  have : FiniteDimensional K N := Module.finite_def.mpr <|
    IsRootSystem.span_coroot_eq_top (P := P) ▸ Submodule.fg_span (finite_range P.coroot)
  have hsurj : Surjective ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← IsRootSystem.span_coroot_eq_top (P := P),
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
    exact ⟨(d i : K)⁻¹ • P.root i, by rw [map_smul, hψ, inv_smul_smul₀ hi]⟩
  have hrank : finrank K M = finrank K N := P.toPerfPair.finrank_eq.trans Subspace.dual_finrank_eq
  exact ⟨.ofBijective ψ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj,
    hsurj⟩, hψ⟩

/-- **The isomorphism of weights and coweights given by a symmetrizer** `d` of a root system: the
linear map with `β ↦ d_β β^∨` for every root `β`. -/
noncomputable def IsSymmetrizer.weightEquivCoweight : M ≃ₗ[K] N :=
  hd.exists_linearEquiv.choose

@[simp]
theorem IsSymmetrizer.weightEquivCoweight_root (i : ι) :
    hd.weightEquivCoweight (P.root i) = (d i : K) • P.coroot i :=
  hd.exists_linearEquiv.choose_spec i

@[simp]
theorem IsSymmetrizer.weightEquivCoweight_symm_coroot (i : ι) :
    hd.weightEquivCoweight.symm (P.coroot i) = (d i : K)⁻¹ • P.root i := by
  have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  rw [LinearEquiv.symm_apply_eq, map_smul, weightEquivCoweight_root, inv_smul_smul₀ hi]

end Symmetrizer

variable (ℓ : ℕ) [NeZero ℓ]

/-! ### The case of a level prime to the symmetrizer -/

/-- **If every `d_β` is prime to `ℓ`, the level-`ℓ` pairing is the dual root pairing scaled by
`1/ℓ`**: multiplication by `ℓ` is an equivalence. -/
noncomputable def levelPairingEquivFlip (h : ∀ i, ℓ.Coprime (d i)) :
    (P.levelPairing hd ℓ).Equiv P.flip where
  weightMap := (ℓ : K) • .id
  coweightMap := (ℓ : K) • .id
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
  bijective_weightMap := (LinearEquiv.smulOfNeZero K N (ℓ : K) (NeZero.ne _)).bijective
  bijective_coweightMap := (LinearEquiv.smulOfNeZero K M (ℓ : K) (NeZero.ne _)).bijective

@[simp]
theorem levelPairingEquivFlip_weightMap_apply (h : ∀ i, ℓ.Coprime (d i)) (y : N) :
    (levelPairingEquivFlip hd ℓ h).weightMap y = (ℓ : K) • y := (rfl)

@[simp]
theorem levelPairingEquivFlip_coweightMap_apply (h : ∀ i, ℓ.Coprime (d i)) (x : M) :
    (levelPairingEquivFlip hd ℓ h).coweightMap x = (ℓ : K) • x := (rfl)

@[simp]
theorem levelPairingEquivFlip_indexEquiv (h : ∀ i, ℓ.Coprime (d i)) :
    (levelPairingEquivFlip hd ℓ h).indexEquiv = .refl ι := (rfl)

/-! ### The case of a level divisible by the symmetrizer -/

section Dvd

variable [P.IsRootSystem]

/-- The level-`ℓ` pairing of a root system is a root system. -/
instance isRootSystem_levelPairing : (P.levelPairing hd ℓ).IsRootSystem where
  span_root_eq_top := (P.rootSpan_levelPairing hd ℓ).trans IsRootSystem.span_coroot_eq_top
  span_coroot_eq_top := (P.corootSpan_levelPairing hd ℓ).trans IsRootSystem.span_root_eq_top

/-- **If every `d_β` divides `ℓ`, the level-`ℓ` pairing of a root system `P` is equivalent to `P`**,
by `ℓ` times the isomorphism of coweights and weights given by the symmetrizer. -/
noncomputable def levelPairingEquivSelf (h : ∀ i, d i ∣ ℓ) : (P.levelPairing hd ℓ).Equiv P :=
  .mk' _ _ (hd.weightEquivCoweight.symm.trans (.smulOfNeZero K M (ℓ : K) (NeZero.ne _))) (.refl ι)
    fun i ↦ by
      have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
      have hℓ : (ℓ : K) ≠ 0 := NeZero.ne _
      have hs : (d i : K) / ℓ * ((d i : K)⁻¹ * ℓ) = 1 := by field_simp
      rw [levelPairing_root_of_dvd P hd ℓ (h i)]
      simp [smul_smul, hs]

@[simp]
theorem levelPairingEquivSelf_weightMap_apply (h : ∀ i, d i ∣ ℓ) (y : N) :
    (levelPairingEquivSelf hd ℓ h).weightMap y = (ℓ : K) • hd.weightEquivCoweight.symm y := by
  simp [levelPairingEquivSelf]

@[simp]
theorem levelPairingEquivSelf_indexEquiv (h : ∀ i, d i ∣ ℓ) :
    (levelPairingEquivSelf hd ℓ h).indexEquiv = .refl ι := by
  simp [levelPairingEquivSelf]

/-- The equivalence is given on coweights by the same map as on weights, because the invariant form
is symmetric. -/
@[simp]
theorem levelPairingEquivSelf_coweightMap_apply (h : ∀ i, d i ∣ ℓ) (y : N) :
    (levelPairingEquivSelf hd ℓ h).coweightMap y = (ℓ : K) • hd.weightEquivCoweight.symm y := by
  suffices H : (levelPairingEquivSelf hd ℓ h).coweightMap =
      (ℓ : K) • hd.weightEquivCoweight.symm.toLinearMap from LinearMap.congr_fun H y
  refine LinearMap.ext_on_range (v := P.coroot) IsRootSystem.span_coroot_eq_top fun i ↦ ?_
  have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  have hℓ : (rootLevel d ℓ i : K) * d i = ℓ := by exact_mod_cast rootLevel_mul_of_dvd (h i)
  refine (congrFun (levelPairingEquivSelf hd ℓ h).coroot_coweightMap i).trans ?_
  simp [smul_smul, ← hℓ, hi]

end Dvd

/-! ### Symmetrizers with values `1` and `m` -/

variable {ℓ} {m : ℕ}

/-- **If the `d_β` are `1` or `m`, for `m` equal to `1` or prime, and `m ∤ ℓ`, the level-`ℓ` pairing
is equivalent to the dual root pairing.** -/
theorem nonempty_levelPairing_equiv_flip (hm : m = 1 ∨ m.Prime) (hdm : ∀ i, d i = 1 ∨ d i = m)
    (h : ¬ m ∣ ℓ) : Nonempty ((P.levelPairing hd ℓ).Equiv P.flip) := by
  have hm : m.Prime := hm.resolve_left fun h1 ↦ h (h1 ▸ one_dvd ℓ)
  refine ⟨levelPairingEquivFlip hd ℓ fun i ↦ ?_⟩
  rcases hdm i with hi | hi <;> rw [hi]
  · exact ℓ.coprime_one_right
  · exact (hm.coprime_iff_not_dvd.mpr h).symm

/-- **If the `d_β` are `1` or `m` and `m ∣ ℓ`, the level-`ℓ` pairing of a root system is equivalent
to the root system.** -/
theorem nonempty_levelPairing_equiv_self [P.IsRootSystem] (hdm : ∀ i, d i = 1 ∨ d i = m)
    (h : m ∣ ℓ) : Nonempty ((P.levelPairing hd ℓ).Equiv P) :=
  ⟨levelPairingEquivSelf hd ℓ fun i ↦ (hdm i).elim (fun hi ↦ hi ▸ one_dvd ℓ) fun hi ↦ hi ▸ h⟩

end RootPairing
