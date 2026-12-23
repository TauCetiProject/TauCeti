/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.RootPositive
public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Basic

/-!
# Symmetrizers of a crystallographic root pairing

A **symmetrizer** of a crystallographic root pairing `P` over a ring of characteristic zero,
where the integer pairings `⟨αᵢ, αⱼ^∨⟩` are determined by `P`, is a family `d` of positive
integers, one for each root, with `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩` (`RootPairing.IsSymmetrizer`).
The root lengths of a root-positive form with integer values form a symmetrizer
(`RootPairing.RootPositiveForm.isSymmetrizer`), and so do the numbers `d_β = (β, β)/2` for an
invariant form taking even values on the roots, which is how the symmetrizer of a Cartan matrix is
usually normalized.

A symmetrizer is invariant under the reflections (`RootPairing.IsSymmetrizer.apply_reflectionPerm`):
reflections permute the roots of each length.

## Main definitions

* `RootPairing.IsSymmetrizer`: a positive symmetrizer of the pairings of a root pairing.
* `RootPairing.IsSymmetrizer.weightEquivCoweight`: for a root system over a field, the isomorphism
  `M ≃ N` with `β ↦ d_β β^∨`.

## Main results

* `RootPairing.IsSymmetrizer.apply_reflectionPerm`: a symmetrizer is reflection invariant.
* `RootPairing.IsSymmetrizer.gcd_dvd_gcd_mul_pairingIn`: for every `ℓ`, `gcd(ℓ, dⱼ)` divides
  `gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`.
* `RootPairing.IsSymmetrizer.restrictScalars'`: a symmetrizer of `P` is a symmetrizer of the root
  system `P.restrictScalars' K` on the spans of the roots and of the coroots over a subfield `K`.
* `RootPairing.IsSymmetrizer.exists_linearMap`: for a finite reduced pairing over a field with a
  base, some linear map `ψ : M → N` sends every root `β` to `d_β β^∨`.
* `RootPairing.IsSymmetrizer.root'_weightEquivCoweight`: the isomorphism `ψ = weightEquivCoweight`
  satisfies `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩` for every weight `x`.
* `RootPairing.IsSymmetrizer.eq_weightEquivCoweight`: `weightEquivCoweight` is the only linear map
  with `β ↦ d_β β^∨`.
* `RootPairing.IsSymmetrizer.exists_linearEquiv`: for a balanced pairing over a field, whose roots
  need not span, some isomorphism `ψ : M ≃ N` sends every root `β` to `d_β β^∨` and satisfies
  `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩` for every weight `x`.
* `RootPairing.RootPositiveForm.isSymmetrizer`: the root lengths of an integral root-positive form
  are a symmetrizer.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [P.IsCrystallographic]

/-- A **symmetrizer** of a crystallographic root pairing: positive integers `dᵢ`, one for each
root, with `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`. -/
structure IsSymmetrizer [CharZero R] (d : ι → ℕ) : Prop where
  pos (i : ι) : 0 < d i
  mul_pairingIn (i j : ι) : (d i : ℤ) * P.pairingIn ℤ j i = d j * P.pairingIn ℤ i j

namespace IsSymmetrizer

variable [CharZero R] {P} {d : ι → ℕ} (hd : P.IsSymmetrizer d)
include hd

/-- **A symmetrizer is invariant under the reflections**: `d (sᵢ j) = d j`. -/
theorem apply_reflectionPerm (i j : ι) : d (P.reflectionPerm i j) = d j := by
  by_cases hp : P.pairingIn ℤ i j = 0
  · rw [P.reflectionPerm_eq_of_pairing_eq_zero' (by rw [← P.algebraMap_pairingIn ℤ, hp, map_zero])]
  · -- the symmetry condition for `sᵢ j` and `i` gives `d (sᵢ j) ⟨αᵢ, αⱼ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`
    have h := hd.mul_pairingIn (P.reflectionPerm i j) i
    have h₁ : P.pairingIn ℤ i (P.reflectionPerm i j) = -P.pairingIn ℤ i j := by
      rw [pairingIn_reflectionPerm, pairingIn_reflectionPerm_self_left]
    have h₂ : P.pairingIn ℤ (P.reflectionPerm i j) i = -P.pairingIn ℤ j i := by
      rw [← pairingIn_reflectionPerm, pairingIn_reflectionPerm_self_right]
    have h₃ : (d (P.reflectionPerm i j) : ℤ) * P.pairingIn ℤ i j = d j * P.pairingIn ℤ i j := by
      linear_combination -h + (d (P.reflectionPerm i j) : ℤ) * h₁ - (d i : ℤ) * h₂ +
        hd.mul_pairingIn i j
    exact_mod_cast mul_right_cancel₀ hp h₃

/-- `gcd(ℓ, dⱼ)` divides `gcd(ℓ, dᵢ) ⟨αⱼ, αᵢ^∨⟩`. -/
theorem gcd_dvd_gcd_mul_pairingIn (ℓ : ℕ) (i j : ι) :
    ((ℓ.gcd (d j) : ℕ) : ℤ) ∣ (ℓ.gcd (d i) : ℕ) * P.pairingIn ℤ j i := by
  -- it divides `ℓ ⟨αⱼ, αᵢ^∨⟩`, and it divides `dᵢ ⟨αⱼ, αᵢ^∨⟩ = dⱼ ⟨αᵢ, αⱼ^∨⟩`
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    ← Nat.gcd_mul_right]
  refine Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) ?_
  have h := congrArg Int.natAbs (hd.mul_pairingIn i j)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
  rw [h]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _

/-- **The symmetry of a linear map `ψ` with `ψ β = d_β β^∨` for every root `β`**: on the span of the
roots, `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩`. -/
theorem root'_apply_of_mem_rootSpan {ψ : M →ₗ[R] N}
    (hψ : ∀ i, ψ (P.root i) = (d i : R) • P.coroot i) (i : ι) {x : M} (hx : x ∈ P.rootSpan R) :
    P.root' i (ψ x) = d i * P.coroot' i x := by
  let g : M →ₗ[R] R := (d i : R) • P.coroot' i
  suffices H : Set.EqOn (P.root' i ∘ₗ ψ) g (Set.range P.root) from
    LinearMap.eqOn_span (f := P.root' i ∘ₗ ψ) H hx
  rintro _ ⟨j, rfl⟩
  have h := congrArg (algebraMap ℤ R) (hd.mul_pairingIn i j)
  simp only [map_mul, map_natCast, algebraMap_pairingIn] at h
  simpa [g, hψ] using h.symm

end IsSymmetrizer

/-- **A symmetrizer is the scaling of a linear map from roots to coroots**: for a finite reduced
pairing over a field with a base, some linear map `ψ : M → N` satisfies `ψ β = d_β β^∨` for every
root `β`. -/
theorem IsSymmetrizer.exists_linearMap [Finite ι] {K : Type*} [Field K] [CharZero K] [Module K M]
    [Module K N] {Q : RootPairing ι K M N} [Q.IsCrystallographic] [Q.IsReduced] {d : ι → ℕ}
    (hd : Q.IsSymmetrizer d) (b : Q.Base) :
    ∃ ψ : M →ₗ[K] N, ∀ i, ψ (Q.root i) = (d i : K) • Q.coroot i := by
  -- define `ψ` on the span of the simple roots, extend it to `M`, and propagate the identity from
  -- the simple roots to all roots along simple reflections
  let B := Module.Basis.span b.linearIndepOn_root.linearIndependent
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (B.constr K fun i ↦ (d i : K) • Q.coroot i)
  refine ⟨ψ, fun i ↦ ?_⟩
  have hsymm : ∀ j k, Q.pairing j k * d k = d j * Q.pairing k j := fun j k ↦ by
    have h := congrArg (algebraMap ℤ K) (hd.mul_pairingIn j k)
    simp only [map_mul, map_natCast, algebraMap_pairingIn] at h
    linear_combination -h
  have hrefl : ∀ j k, ψ (Q.root j) = (d j : K) • Q.coroot j →
      ψ (Q.root k) = (d k : K) • Q.coroot k →
      ψ (Q.root (Q.reflectionPerm k j)) = (d (Q.reflectionPerm k j) : K) •
        Q.coroot (Q.reflectionPerm k j) := fun j k hj hk ↦ by
    rw [root_reflectionPerm, reflection_apply_root, coroot_reflectionPerm,
      coreflection_apply_coroot, hd.apply_reflectionPerm, map_sub, map_smul, hj, hk]
    -- the `αₖ^∨` coefficients agree by the symmetrizer identity
    linear_combination (norm := module) -(hsymm j k) • Q.coroot k
  have hsimple : ∀ j ∈ b.support, ψ (Q.root j) = (d j : K) • Q.coroot j := fun j hj ↦ by
    have h := LinearMap.congr_fun hψ (B ⟨j, hj⟩)
    rwa [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis,
      Module.Basis.coe_span_apply] at h
  exact b.induction_reflect (p := fun j ↦ ψ (Q.root j) = (d j : K) • Q.coroot j) i
    (fun j hj ↦ hrefl j j hj hj) hsimple fun j k hj hk ↦ hrefl j k hj (hsimple k hk)

/-- **A symmetrizer of a root pairing is a symmetrizer of its restriction to the spans** of the
roots and of the coroots over a subfield `K` in which the pairings take values. -/
theorem IsSymmetrizer.restrictScalars' {ι L M N : Type*} [Field L] [CharZero L] [AddCommGroup M]
    [Module L M] [AddCommGroup N] [Module L N] {P : RootPairing ι L M N} [P.IsCrystallographic]
    {d : ι → ℕ} (hd : P.IsSymmetrizer d) (K : Type*) [Field K] [CharZero K] [Algebra K L]
    [Module K M] [Module K N] [IsScalarTower K L M] [IsScalarTower K L N] [P.IsBalanced]
    [P.IsValuedIn K] : (P.restrictScalars' K).IsSymmetrizer d where
  pos := hd.pos
  mul_pairingIn i j := by simpa using hd.mul_pairingIn i j

section WeightEquivCoweight

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsCrystallographic] {d : ι → ℕ}

/-- The values `d_β ⟨x, β^∨⟩` of a weight `x` at all coroots, scaled by `d`. -/
private def scaledCorootValues (P : RootPairing ι K M N) (d : ι → ℕ) : M →ₗ[K] ι → K :=
  LinearMap.pi fun i ↦ (d i : K) • P.coroot' i

/-- The values `⟨β, y⟩` of a coweight `y` at all roots. -/
private def rootValues (P : RootPairing ι K M N) : N →ₗ[K] ι → K :=
  LinearMap.pi P.root'

variable (hd : P.IsSymmetrizer d)

include hd in
private theorem IsSymmetrizer.scaledCorootValues_root (j : ι) :
    scaledCorootValues P d (P.root j) = (d j : K) • rootValues P (P.coroot j) := by
  ext i
  have h := congrArg (algebraMap ℤ K) (hd.mul_pairingIn i j)
  simp only [map_mul, map_natCast, algebraMap_pairingIn] at h
  simpa [scaledCorootValues, rootValues] using h

include hd in
private theorem IsSymmetrizer.range_scaledCorootValues [P.IsRootSystem] :
    LinearMap.range (scaledCorootValues P d) = LinearMap.range (rootValues P) := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← IsRootSystem.span_root_eq_top (P := P), Submodule.map_span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨(d j : K) • P.coroot j, by rw [map_smul, hd.scaledCorootValues_root]⟩
  · rw [LinearMap.range_eq_map, ← IsRootSystem.span_coroot_eq_top (P := P), Submodule.map_span_le]
    rintro _ ⟨j, rfl⟩
    have hj : (d j : K) ≠ 0 := by exact_mod_cast (hd.pos j).ne'
    exact ⟨(d j : K)⁻¹ • P.root j, by rw [map_smul, hd.scaledCorootValues_root, inv_smul_smul₀ hj]⟩

include hd in
private theorem IsSymmetrizer.injective_scaledCorootValues [P.IsRootSystem] :
    Function.Injective (scaledCorootValues P d) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦
    P.eq_zero_iff_forall_coroot'_eq_zero.mpr fun i ↦ ?_
  have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  exact (mul_eq_zero.mp (congrFun hx i)).resolve_left hi

omit [CharZero K] [P.IsCrystallographic] in
private theorem injective_rootValues [P.IsRootSystem] : Function.Injective (rootValues P) :=
  (injective_iff_map_eq_zero _).mpr fun _ hy ↦
    P.flip.eq_zero_iff_forall_coroot'_eq_zero.mpr (congrFun hy)

/-- **The isomorphism of weights and coweights given by a symmetrizer** `d` of a root system: the
linear map with `β ↦ d_β β^∨` for every root `β`. -/
noncomputable def IsSymmetrizer.weightEquivCoweight [P.IsRootSystem] : M ≃ₗ[K] N :=
  -- a weight `x` and a coweight `y` correspond if `d_β ⟨x, β^∨⟩ = ⟨β, y⟩` for every root `β`
  .ofInjective _ hd.injective_scaledCorootValues ≪≫ₗ .ofEq _ _ hd.range_scaledCorootValues ≪≫ₗ
    (LinearEquiv.ofInjective _ injective_rootValues).symm

private theorem IsSymmetrizer.rootValues_weightEquivCoweight [P.IsRootSystem] (x : M) :
    rootValues P (hd.weightEquivCoweight x) = scaledCorootValues P d x := by
  simp [weightEquivCoweight]

/-- **The isomorphism of weights and coweights is symmetric**: `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩` for every
root `β` and every weight `x`. -/
@[simp]
theorem IsSymmetrizer.root'_weightEquivCoweight [P.IsRootSystem] (i : ι) (x : M) :
    P.root' i (hd.weightEquivCoweight x) = d i * P.coroot' i x :=
  congrFun (hd.rootValues_weightEquivCoweight x) i

@[simp]
theorem IsSymmetrizer.weightEquivCoweight_root [P.IsRootSystem] (i : ι) :
    hd.weightEquivCoweight (P.root i) = (d i : K) • P.coroot i :=
  injective_rootValues <| by
    rw [hd.rootValues_weightEquivCoweight, hd.scaledCorootValues_root, map_smul]

@[simp]
theorem IsSymmetrizer.weightEquivCoweight_symm_coroot [P.IsRootSystem] (i : ι) :
    hd.weightEquivCoweight.symm (P.coroot i) = (d i : K)⁻¹ • P.root i := by
  have hi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  rw [LinearEquiv.symm_apply_eq, map_smul, weightEquivCoweight_root, inv_smul_smul₀ hi]

/-- The isomorphism of weights and coweights is the only linear map with `β ↦ d_β β^∨` for every
root `β`. -/
theorem IsSymmetrizer.eq_weightEquivCoweight [P.IsRootSystem] {ψ : M →ₗ[K] N}
    (hψ : ∀ i, ψ (P.root i) = (d i : K) • P.coroot i) : ψ = hd.weightEquivCoweight :=
  LinearMap.ext_on_range IsRootSystem.span_root_eq_top fun i ↦
    (hψ i).trans (hd.weightEquivCoweight_root i).symm

include hd in
/-- **A symmetrizer is the scaling of a linear isomorphism of weights with coweights**: for a
balanced pairing over a field, some linear isomorphism `ψ : M ≃ N` satisfies `ψ β = d_β β^∨` for
every root `β` and `⟨β, ψ x⟩ = d_β ⟨x, β^∨⟩` for every root `β` and every weight `x`. The roots need
not span `M`; if they do, `ψ` is unique (`RootPairing.IsSymmetrizer.eq_weightEquivCoweight`). -/
theorem IsSymmetrizer.exists_linearEquiv [P.IsBalanced] :
    ∃ ψ : M ≃ₗ[K] N, (∀ i, ψ (P.root i) = (d i : K) • P.coroot i) ∧
      ∀ i x, P.root' i (ψ x) = d i * P.coroot' i x := by
  -- on the span of the roots, `ψ` is the isomorphism `e₁` for the root system there, so the
  -- complements `P.corootKer` and `P.flip.corootKer` of the spans have the same dimension
  have : Module.IsReflexive K M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive K N := .of_isPerfPair P.flip.toLinearMap
  have hM := P.isCompl_rootSpan_corootKer
  have hN : IsCompl (P.corootSpan K) P.flip.corootKer := P.flip.isCompl_rootSpan_corootKer
  let e₁ : P.rootSpan K ≃ₗ[K] P.corootSpan K := (hd.restrictScalars' K).weightEquivCoweight
  have hrank : Module.finrank K P.corootKer = Module.finrank K P.flip.corootKer := by
    have h₁ := Submodule.finrank_add_eq_of_isCompl hM
    have h₂ := Submodule.finrank_add_eq_of_isCompl hN
    have h₃ := Module.finrank_of_isPerfPair P.toLinearMap
    have h₄ := e₁.finrank_eq
    lia
  let e₂ : P.corootKer ≃ₗ[K] P.flip.corootKer := .ofFinrankEq _ _ hrank
  let ψ : M ≃ₗ[K] N := (Submodule.prodEquivOfIsCompl _ _ hM).symm ≪≫ₗ
    (e₁.prodCongr e₂) ≪≫ₗ Submodule.prodEquivOfIsCompl _ _ hN
  have hψ₁ (x : P.rootSpan K) : ψ x = e₁ x := by
    simp [ψ]
  have hψ₂ (x : P.corootKer) : ψ x = e₂ x := by
    simp [ψ]
  have hroot (i : ι) : ψ (P.root i) = (d i : K) • P.coroot i :=
    (hψ₁ ((P.restrictScalars' K).root i)).trans
      (congrArg Subtype.val ((hd.restrictScalars' K).weightEquivCoweight_root i))
  refine ⟨ψ, hroot, fun i x ↦ ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hM.sup_eq_top ▸ Submodule.mem_top (x := x))
  have hz₁ : P.coroot' i z = 0 := P.mem_corootKer.mp hz i
  have hz₂ : P.root' i (ψ z) = 0 := by
    rw [hψ₂ ⟨z, hz⟩]
    exact P.flip.mem_corootKer.mp (e₂ ⟨z, hz⟩).property i
  rw [map_add, map_add, map_add, hz₁, hz₂, add_zero, add_zero]
  exact hd.root'_apply_of_mem_rootSpan (ψ := ψ.toLinearMap) hroot i hy

end WeightEquivCoweight

/-- **The root lengths of an integral root-positive form are a symmetrizer.** -/
theorem RootPositiveForm.isSymmetrizer [CharZero R] (B : P.RootPositiveForm ℤ) :
    P.IsSymmetrizer fun i ↦ (B.rootLength i).toNat where
  pos i := Int.lt_toNat.mpr (B.rootLength_pos i)
  mul_pairingIn i j := by
    rw [Int.toNat_of_nonneg (B.rootLength_pos i).le, Int.toNat_of_nonneg (B.rootLength_pos j).le]
    linear_combination B.pairingIn_mul_eq_pairingIn_mul_swap i j

end RootPairing
