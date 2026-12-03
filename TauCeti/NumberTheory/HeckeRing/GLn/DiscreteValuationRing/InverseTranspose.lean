/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
public import TauCeti.RepresentationTheory.HeckeOperator

import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing

/-!
# Inverse-transpose duality for minuscule double cosets and Hecke operators of `GL_n`

Let `R` be a commutative ring with an algebra map to a field `K`, let `K₀ = integralGL R K (Fin n)`,
and let `η_j = diag(π^{(j)}, 1^{(n - j)})` (`HeckeRing.GLn.minusculeDiag`) for `π ∈ Kˣ` and `j ≤ n`.
The inverse-transpose automorphism `θ(g) = (g⁻¹)ᵀ` (`Matrix.GeneralLinearGroup.inverseTranspose`)
preserves `K₀` and inverts diagonal matrices, so `g ↦ η_n · θ(g)` descends to an involution on
`GL_n(K) ⧸ K₀` swapping `K₀ η_j K₀` and `K₀ η_{n - j} K₀`. On any representation `ρ` of `GL_n(K)`
and `K₀`-invariant vector `v`, `[K₀ η_j K₀]` for `ρ ∘ θ` equals `ρ(η_n⁻¹) ∘ [K₀ η_{n - j} K₀]`.

## Main definitions

* `HeckeRing.GLn.inverseTransposeCosetEquiv`: the involution `g K₀ ↦ η_n · θ(g) K₀` on
  `GL_n(K) ⧸ K₀`.

## Main results

* `HeckeRing.GLn.inverseTranspose_minusculeDiag`,
  `HeckeRing.GLn.minusculeDiag_self_mul_inverseTranspose_minusculeDiag_eq`: `θ(η_j) = η_j⁻¹` and
  `η_n · θ(η_j)` is conjugate to `η_{n - j}` by the reversal permutation matrix.
* `HeckeRing.GLn.image_inverseTranspose_doubleCoset_integralGL`,
  `HeckeRing.GLn.inverseTranspose_mem_doubleCoset_integralGL_iff`,
  `HeckeRing.GLn.minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff`: action of `θ` and
  `g ↦ η_n · θ(g)` on `integralGL` and minuscule double cosets.
* `HeckeRing.GLn.single_minusculeCoset_self_mul_single_inverseTranspose`,
  `HeckeRing.GLn.single_inverseTranspose_minusculeDiag_eq`: local Hecke ring identities
  `T^{(n)} [K₀ θ(η_j) K₀] = T^{(n - j)}` and `[K₀ θ(η_j) K₀] = (T^{(n)})⁻¹ T^{(n - j)}`.
* `HeckeRing.GLn.exists_out_inverseTransposeCosetEquiv`,
  `HeckeRing.GLn.out_inverseTransposeCosetEquiv_mem_doubleCoset_iff`,
  `HeckeRing.GLn.doubleCosetOperator_comp_inverseTranspose_minusculeDiag`: representative formula,
  coset-membership duality, and representation-theoretic duality of minuscule double coset
  operators.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), Chapter 3.
* Adapted from `grh-lean` (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
  Anthropic PBC): `New.mem_partialCosets_invTransposeGL_iff` and `New.partialHecke_dual` (`m = 0`)
  in `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean`, generalized to any commutative ring `R`, field
  `K`, `π : Kˣ`, and representation over a commutative ring `A`.
-/

public section

open Matrix DoubleCoset TauCeti
open scoped HeckeCosetModule Pointwise

namespace HeckeRing.GLn

section MatrixDuality

variable {K : Type*} [Field K] {n : ℕ}

/-- Inverse transpose acts on the minuscule diagonal matrix `η_j` by inversion. -/
@[simp]
theorem inverseTranspose_minusculeDiag (π : Kˣ) (n j : ℕ) :
    GeneralLinearGroup.inverseTranspose (minusculeDiag π n j) = (minusculeDiag π n j)⁻¹ := by
  rw [minusculeDiag_def, inverseTranspose_diagGL, ← map_inv]; rfl

/-- `η_n · θ(η_j)` is conjugate to `η_{n - j}` by the reversal permutation matrix. -/
theorem minusculeDiag_self_mul_inverseTranspose_minusculeDiag_eq (π : Kˣ) {j : ℕ} (hj : j ≤ n) :
    minusculeDiag π n n * GeneralLinearGroup.inverseTranspose (minusculeDiag π n j) =
      (permutationGL (k := K) Fin.revPerm)⁻¹ * minusculeDiag π n (n - j) *
        permutationGL (k := K) Fin.revPerm := by
  rw [inverseTranspose_minusculeDiag, minusculeDiag_self_mul_inv_eq π hj]

variable {R : Type*} [CommRing R] [Algebra R K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inverse transpose maps `K₀ g K₀` onto `K₀ θ(g) K₀`. -/
theorem image_inverseTranspose_doubleCoset_integralGL (g : GL ι K) :
    GeneralLinearGroup.inverseTranspose ''
        doubleCoset g (integralGL R K ι) (integralGL R K ι) =
      doubleCoset (GeneralLinearGroup.inverseTranspose g)
        (integralGL R K ι) (integralGL R K ι) := by
  ext h; simp only [Set.mem_image, mem_doubleCoset]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, rfl⟩
    exact ⟨_, inverseTranspose_mem_integralGL_iff.mpr hk₁, _,
      inverseTranspose_mem_integralGL_iff.mpr hk₂, by simp only [map_mul]⟩
  · rintro ⟨k₁, hk₁, k₂, hk₂, rfl⟩
    exact ⟨GeneralLinearGroup.inverseTranspose k₁ * g * GeneralLinearGroup.inverseTranspose k₂,
      ⟨_, inverseTranspose_mem_integralGL_iff.mpr hk₁, _,
        inverseTranspose_mem_integralGL_iff.mpr hk₂, rfl⟩,
      by simp only [map_mul, GeneralLinearGroup.inverseTranspose_inverseTranspose]⟩

/-- Membership in an `integralGL` double coset is preserved by `inverseTranspose`. -/
theorem inverseTranspose_mem_doubleCoset_integralGL_iff {g h : GL ι K} :
    GeneralLinearGroup.inverseTranspose h ∈
        doubleCoset (GeneralLinearGroup.inverseTranspose g)
          (integralGL R K ι) (integralGL R K ι) ↔
      h ∈ doubleCoset g (integralGL R K ι) (integralGL R K ι) := by
  rw [← image_inverseTranspose_doubleCoset_integralGL,
    GeneralLinearGroup.inverseTranspose.injective.mem_set_image]

/-- **Duality of minuscule double cosets.** For `j ≤ n`, `g ↦ η_n · θ(g)` carries `K₀ η_j K₀`
bijectively onto `K₀ η_{n - j} K₀`. -/
theorem minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff (π : Kˣ) {j : ℕ} (hj : j ≤ n)
    (g : GL (Fin n) K) :
    minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g ∈
        doubleCoset (minusculeDiag π n (n - j))
          (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      g ∈ doubleCoset (minusculeDiag π n j)
        (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  have hmem (k : ℕ) (hk : k ≤ n) (x : GL (Fin n) K)
      (hx : x ∈ doubleCoset (minusculeDiag π n k)
        (integralGL R K (Fin n)) (integralGL R K (Fin n))) :
      minusculeDiag π n n * GeneralLinearGroup.inverseTranspose x ∈
        doubleCoset (minusculeDiag π n (n - k))
          (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hx
    have hc := Subgroup.mem_center_iff.mp (minusculeDiag_self_mem_center π n)
    have hmul : minusculeDiag π n n * GeneralLinearGroup.inverseTranspose
          (k₁ * minusculeDiag π n k * k₂) = GeneralLinearGroup.inverseTranspose k₁ *
          (minusculeDiag π n n * GeneralLinearGroup.inverseTranspose (minusculeDiag π n k)) *
          GeneralLinearGroup.inverseTranspose k₂ := by
      rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← hc]; group
    rw [hmul, minusculeDiag_self_mul_inverseTranspose_minusculeDiag_eq π hk]
    exact mem_doubleCoset.mpr ⟨_, mul_mem (inverseTranspose_mem_integralGL_iff.mpr hk₁)
        (inv_mem (permutationGL_mem_integralGL Fin.revPerm)), _,
      mul_mem (permutationGL_mem_integralGL Fin.revPerm)
        (inverseTranspose_mem_integralGL_iff.mpr hk₂), by group⟩
  refine ⟨fun h ↦ ?_, hmem j hj g⟩
  simpa only [Nat.sub_sub_self hj, map_mul, inverseTranspose_minusculeDiag,
    GeneralLinearGroup.inverseTranspose_inverseTranspose, ← mul_assoc, mul_inv_cancel,
    one_mul] using hmem (n - j) (Nat.sub_le n j) _ h

end MatrixDuality

section HeckeRing

open HeckeCosetModule

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Ring.HasFiniteQuotients R] (S : Type*) [Semiring S] {n : ℕ}

/-- In the local Hecke ring of `(GL_n(K), GL_n(R))`, `T^{(n)} [K₀ θ(η_j) K₀] = T^{(n - j)}`. -/
theorem single_minusculeCoset_self_mul_single_inverseTranspose (π : Kˣ) {j : ℕ} (hj : j ≤ n) :
    single S (minusculeCoset R π n n) 1 *
        single S (HeckeCoset.mk (integralGL R K (Fin n)) (integralGL R K (Fin n))
          ⟨GeneralLinearGroup.inverseTranspose (minusculeDiag π n j), Submonoid.mem_top _⟩) 1 =
      single S (minusculeCoset R π n (n - j)) 1 := by
  rw [inverseTranspose_minusculeDiag, single_minusculeCoset_self_mul_single_inv S π hj]

/-- In the local Hecke ring, `[K₀ θ(η_j) K₀] = (T^{(n)})⁻¹ T^{(n - j)}`. -/
theorem single_inverseTranspose_minusculeDiag_eq (π : Kˣ) {j : ℕ} (hj : j ≤ n) :
    single S (HeckeCoset.mk (integralGL R K (Fin n)) (integralGL R K (Fin n))
        ⟨GeneralLinearGroup.inverseTranspose (minusculeDiag π n j), Submonoid.mem_top _⟩) 1 =
      ↑(scalarCosetUnit R S π n)⁻¹ * single S (minusculeCoset R π n (n - j)) 1 := by
  rw [inverseTranspose_minusculeDiag, single_inv_minusculeDiag_eq S π hj]

end HeckeRing

section RepresentationDuality

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommRing A] [AddCommMonoid W] [Module A W] {n : ℕ}

variable (R) in
/-- The involution `g K₀ ↦ (η_n · θ(g)) K₀` on `GL_n(K) ⧸ integralGL R K (Fin n)`. -/
def inverseTransposeCosetEquiv (π : Kˣ) (n : ℕ) :
    GL (Fin n) K ⧸ integralGL R K (Fin n) ≃ GL (Fin n) K ⧸ integralGL R K (Fin n) :=
  Function.Involutive.toPerm
    (Quotient.lift (fun g ↦ ((minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g :
        GL (Fin n) K) : GL (Fin n) K ⧸ integralGL R K (Fin n)))
      fun g₁ g₂ h ↦ QuotientGroup.eq.mpr <| by
        have h' : g₁⁻¹ * g₂ ∈ integralGL R K (Fin n) := QuotientGroup.eq.mp (Quotient.sound h)
        have heq : (minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g₁)⁻¹ *
            (minusculeDiag π n n * GeneralLinearGroup.inverseTranspose g₂) =
            GeneralLinearGroup.inverseTranspose (g₁⁻¹ * g₂) := by rw [map_mul, map_inv]; group
        rw [heq]; exact inverseTranspose_mem_integralGL_iff.mpr h')
    (Quotient.ind fun g ↦ QuotientGroup.eq.mpr <| by
      simp only [map_mul, inverseTranspose_minusculeDiag,
        GeneralLinearGroup.inverseTranspose_inverseTranspose, ← mul_assoc, mul_inv_cancel, one_mul,
        inv_mul_cancel, one_mem])

/-- Representative formula for `inverseTransposeCosetEquiv`: `(e q).out = η_n · θ(q.out) · k` for
some `k ∈ integralGL R K (Fin n)`. -/
theorem exists_out_inverseTransposeCosetEquiv (π : Kˣ)
    (q : GL (Fin n) K ⧸ integralGL R K (Fin n)) :
    ∃ k ∈ integralGL R K (Fin n), (inverseTransposeCosetEquiv R π n q).out =
      minusculeDiag π n n * GeneralLinearGroup.inverseTranspose q.out * k := by
  have hrel : ((minusculeDiag π n n * GeneralLinearGroup.inverseTranspose q.out : GL (Fin n) K) :
      GL (Fin n) K ⧸ integralGL R K (Fin n)) = inverseTransposeCosetEquiv R π n q := by
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  exact ⟨_, QuotientGroup.eq.mp (hrel.trans (QuotientGroup.out_eq' _).symm), by group⟩

/-- `inverseTransposeCosetEquiv` swaps membership in the minuscule double cosets of `η_j` and
`η_{n - j}` on chosen coset representatives. -/
theorem out_inverseTransposeCosetEquiv_mem_doubleCoset_iff (π : Kˣ) {j : ℕ} (hj : j ≤ n)
    (q : GL (Fin n) K ⧸ integralGL R K (Fin n)) :
    (inverseTransposeCosetEquiv R π n q).out ∈
        doubleCoset (minusculeDiag π n (n - j))
          (integralGL R K (Fin n)) (integralGL R K (Fin n)) ↔
      q.out ∈ doubleCoset (minusculeDiag π n j)
        (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  obtain ⟨k, hk, hout⟩ := exists_out_inverseTransposeCosetEquiv (R := R) π q
  rw [hout, ← minusculeDiag_self_mul_inverseTranspose_mem_doubleCoset_iff (R := R) π hj]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := mem_doubleCoset.mp h
    exact mem_doubleCoset.mpr ⟨a, ha, b * k⁻¹, mul_mem hb (inv_mem hk), by
      rw [← mul_assoc, ← hab, mul_inv_cancel_right]⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := mem_doubleCoset.mp h
    exact mem_doubleCoset.mpr ⟨a, ha, b * k, mul_mem hb hk, by rw [← mul_assoc, ← hab]⟩

/-- **Duality of minuscule Hecke operators on representations.** On any `GL_n(R)`-invariant vector
`v`, `[K₀ η_j K₀]` for `ρ ∘ θ` equals `ρ(η_n⁻¹)` applied to `[K₀ η_{n - j} K₀]` for `ρ`. -/
theorem doubleCosetOperator_comp_inverseTranspose_minusculeDiag
    (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ) {j : ℕ} (hj : j ≤ n) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    Representation.doubleCosetOperator (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom)
        (integralGL R K (Fin n)) (minusculeDiag π n j) v =
      ρ (minusculeDiag π n n)⁻¹
        (ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n (n - j)) v) := by
  set K₀ := integralGL R K (Fin n)
  set θ : GL (Fin n) K ≃* GL (Fin n) K := GeneralLinearGroup.inverseTranspose
  set e := inverseTransposeCosetEquiv R π n
  have hvK (k : GL (Fin n) K) (hk : k ∈ K₀) : ρ k v = v := by
    simpa using Representation.mem_weightSpace.mp hv ⟨k, hk⟩
  rw [Representation.doubleCosetOperator_def, Representation.doubleCosetOperator_def,
    Representation.heckeOperator_def, Representation.heckeOperator_def]
  set F₁ : GL (Fin n) K ⧸ K₀ → Module.End A W := fun q ↦
    (doubleCoset (minusculeDiag π n j) K₀ K₀).indicator (1 : GL (Fin n) K → A) q.out •
      (ρ.comp θ.toMonoidHom) q.out
  set F₂ : GL (Fin n) K ⧸ K₀ → Module.End A W := fun q ↦
    (doubleCoset (minusculeDiag π n (n - j)) K₀ K₀).indicator (1 : GL (Fin n) K → A) q.out • ρ q.out
  have hmem (q : GL (Fin n) K ⧸ K₀) : (e q).out ∈ doubleCoset (minusculeDiag π n (n - j)) K₀ K₀ ↔
      q.out ∈ doubleCoset (minusculeDiag π n j) K₀ K₀ :=
    out_inverseTransposeCosetEquiv_mem_doubleCoset_iff (R := R) π hj q
  have hsupp : Function.support F₁ = e ⁻¹' Function.support F₂ := by
    ext q; simp only [Set.mem_preimage, Function.mem_support, ne_eq, F₁, F₂]
    by_cases hq : q.out ∈ doubleCoset (minusculeDiag π n j) K₀ K₀
    · simp only [Set.indicator_of_mem hq, Set.indicator_of_mem ((hmem q).mpr hq), Pi.one_apply,
        one_smul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      have h0 (g : GL (Fin n) K) : ρ g = 0 ↔ (1 : Module.End A W) = 0 :=
        ⟨fun h ↦ by rw [← map_one ρ, ← inv_mul_cancel g, map_mul, h, mul_zero],
          fun h ↦ by rw [← mul_one (ρ g), h, mul_zero]⟩
      rw [h0, h0]
    · simp [Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt (hmem q).mp hq)]
  by_cases hfin : (Function.support F₂).Finite
  · have hfin₁ : (Function.support F₁).Finite := hsupp ▸ hfin.preimage e.injective.injOn
    rw [finsum_eq_sum _ hfin₁, finsum_eq_sum _ hfin, LinearMap.sum_apply, LinearMap.sum_apply,
      map_sum]
    refine Finset.sum_bij (fun q _ ↦ e q)
      (fun q hq ↦ hfin.mem_toFinset.mpr (by simpa [hsupp] using hfin₁.mem_toFinset.mp hq))
      (fun _ _ _ _ h ↦ e.injective h) (fun q hq ↦ ⟨e.symm q, hfin₁.mem_toFinset.mpr
        (by simpa [hsupp] using hfin.mem_toFinset.mp hq), e.apply_symm_apply q⟩) fun q _ ↦ ?_
    obtain ⟨k, hk, hout⟩ := exists_out_inverseTransposeCosetEquiv (R := R) π q
    by_cases hq : q.out ∈ doubleCoset (minusculeDiag π n j) K₀ K₀
    · simp only [F₁, F₂, Set.indicator_of_mem hq, Set.indicator_of_mem ((hmem q).mpr hq),
        Pi.one_apply, one_smul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [hout, ← mul_apply_eq_comp, ← map_mul, ← mul_assoc, inv_mul_cancel_left, map_mul,
        mul_apply_eq_comp, hvK k hk]
    · simp [F₁, F₂, Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt (hmem q).mp hq)]
  · have hfin₁ : ¬(Function.support F₁).Finite :=
      fun h ↦ hfin (by simpa [hsupp, Set.image_preimage_eq _ e.surjective] using h.image e)
    rw [finsum_of_infinite_support hfin₁, finsum_of_infinite_support hfin, LinearMap.zero_apply,
      map_zero]

end RepresentationDuality

end HeckeRing.GLn
