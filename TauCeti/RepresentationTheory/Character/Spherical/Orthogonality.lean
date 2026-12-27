/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Spherical
public import TauCeti.RepresentationTheory.CharacterTable.Convolution
public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandPair
import TauCeti.GroupTheory.Coset.Card

/-!
# Orthogonality of spherical functions

Let `K` be a subgroup of a finite group `G` and `k` an algebraically closed field in which `|G|`
is nonzero. For irreducible representations `π` and `ρ` of `G`, the spherical functions
`ω_π(g) = |K|⁻¹ ∑_{a ∈ K} χ_π(g a)` of `Representation.sphericalFunction` satisfy

`ω_π ⋆ ω_ρ = δ_{πρ} ω_π / dim π`

for the normalized convolution `(f ⋆ g)(x) = |G|⁻¹ ∑_y f(x y⁻¹) g(y)`. In particular the
functions `(dim π) ω_π` are idempotent and those of inequivalent representations are orthogonal.
Evaluating at the identity gives the orthogonality relations

`|G|⁻¹ ∑_x ω_π(x) ω_ρ(x⁻¹) = δ_{πρ} dim(V_π^K) / dim π`,

and over `ℂ` the Hermitian form `⟨ω_π, ω_ρ⟩_G = |G|⁻¹ ∑_x ω_π(x) conj(ω_ρ(x))` takes the same
value. For a spherical `π`, whose fixed space is a line, this is `δ_{πρ} / dim π`.

The proof writes `ω_π = χ_π ⋆ ε_K`, where `ε_K = (|G|/|K|) 1_K` is the unit of normalized
convolution on bi-`K`-invariant functions, and reduces to the generalized orthogonality relation
`Representation.normalizedConvolution_character_character` for characters, which are central for
convolution.

## Main results

* `Representation.sphericalFunction_eq_normalizedConvolution`: `ω_π = χ_π ⋆ ε_K`.
* `Representation.normalizedConvolution_sphericalFunction_sphericalFunction`:
  `ω_π ⋆ ω_ρ = δ_{πρ} ω_π / dim π`.
* `Representation.normalizedConvolution_finrank_smul_sphericalFunction_self`: `(dim π) ω_π` is
  idempotent for normalized convolution.
* `Representation.sphericalFunction_orthogonal` and
  `Representation.sphericalFunction_orthogonal_conj`: the orthogonality relations.

## Reference

I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., VII.1, (1.4)–(1.8).
-/

public section

open Module TauCeti

namespace Representation

variable {k G V W : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
  (K : Subgroup G) [Fintype K]

/-- The spherical function is the normalized convolution of the character with the subgroup
indicator scaled by `|G| / |K|`, which is the unit of normalized convolution on bi-invariant
functions. -/
theorem sphericalFunction_eq_normalizedConvolution (hG : (Fintype.card G : k) ≠ 0) :
    ρ.sphericalFunction K = normalizedConvolution ρ.character
      (((Fintype.card G : k) / Nat.card K) • Set.indicator (K : Set G) 1) := by
  classical
  funext x
  have hsum : ∑ y, ρ.character (x * y⁻¹) * Set.indicator (K : Set G) 1 y =
      ∑ a : K, ρ.character (x * a) := by
    simp only [Set.indicator_apply, SetLike.mem_coe, Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_subtype (p := (· ∈ K)) _ (by simp)]
    exact Fintype.sum_equiv (Equiv.inv K) _ _ fun a ↦ by simp
  rw [sphericalFunction_apply, normalizedConvolution_apply, countingConvolution_apply]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ ((Fintype.card G : k) / Nat.card K)]
  rw [← Finset.mul_sum, hsum, Nat.card_eq_fintype_card, ← mul_assoc, div_eq_mul_inv,
    ← mul_assoc, inv_mul_cancel₀ hG, one_mul]

section Irreducible

variable [IsAlgClosed k] [ρ.IsIrreducible] [σ.IsIrreducible]

open scoped Classical in
/-- **Convolution of spherical functions.** Over an algebraically closed field in which `|G|` is
nonzero, the normalized convolution of the spherical functions of irreducible representations
`ρ` and `σ` is the spherical function of `ρ` divided by its degree when `ρ` and `σ` are
equivalent, and zero otherwise:

`ω_ρ ⋆ ω_σ = δ_{ρσ} ω_ρ / dim V`. -/
theorem normalizedConvolution_sphericalFunction_sphericalFunction
    (hG : (Fintype.card G : k) ≠ 0) :
    normalizedConvolution (ρ.sphericalFunction K) (σ.sphericalFunction K) =
      if Nonempty (ρ.Equiv σ) then (finrank k V : k)⁻¹ • ρ.sphericalFunction K else 0 := by
  have hρ := ρ.sphericalFunction_eq_normalizedConvolution K hG
  set ε := ((Fintype.card G : k) / Nat.card K) • Set.indicator (K : Set G) (1 : G → k)
  have hcomm : normalizedConvolution ε σ.character = normalizedConvolution σ.character ε :=
    (normalizedConvolution_comm_of_apply_mul_comm (fun a b ↦ σ.char_mul_comm b a) ε).symm
  have hσ : σ.sphericalFunction K = normalizedConvolution ε σ.character := by
    rw [σ.sphericalFunction_eq_normalizedConvolution K hG, hcomm]
  have hunit : normalizedConvolution (ρ.sphericalFunction K) ε = ρ.sphericalFunction K :=
    Subgroup.IsHeckeFunction.normalizedConvolution_smul_indicator_one_right
      (ρ.biInvariant_sphericalFunction K).isHeckeFunction hG rfl
  calc normalizedConvolution (ρ.sphericalFunction K) (σ.sphericalFunction K)
      = normalizedConvolution (ρ.sphericalFunction K) σ.character := by
        rw [hσ, ← normalizedConvolution_assoc, hunit]
    _ = normalizedConvolution (normalizedConvolution ρ.character σ.character) ε := by
        rw [hρ, normalizedConvolution_assoc, hcomm, ← normalizedConvolution_assoc]
    _ = _ := by
        rw [normalizedConvolution_character_character ρ σ hG]
        split_ifs
        · rw [normalizedConvolution_smul_left, ← hρ]
        · exact normalizedConvolution_zero_left ε

/-- **The spherical idempotents.** Over an algebraically closed field in which `|G|` is nonzero,
the spherical function of an irreducible representation, scaled by its degree, is idempotent for
normalized convolution. -/
theorem normalizedConvolution_finrank_smul_sphericalFunction_self
    (hG : (Fintype.card G : k) ≠ 0) :
    normalizedConvolution ((finrank k V : k) • ρ.sphericalFunction K)
        ((finrank k V : k) • ρ.sphericalFunction K) =
      (finrank k V : k) • ρ.sphericalFunction K := by
  classical
  let := invertibleOfNonzero (by rwa [Nat.card_eq_fintype_card] : (Nat.card G : k) ≠ 0)
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  have hd : (finrank k V : k) ≠ 0 := by
    rw [← ρ.char_one]
    exact ρ.isUnit_char_one.ne_zero
  rw [normalizedConvolution_smul_left, normalizedConvolution_smul_right,
    normalizedConvolution_sphericalFunction_sphericalFunction ρ ρ K hG,
    ite_eq_left ⟨Representation.Equiv.refl ρ⟩, smul_smul, smul_smul, mul_assoc,
    mul_inv_cancel₀ hd, mul_one]

open scoped Classical in
/-- **Orthogonality of spherical functions.** Over an algebraically closed field in which `|G|`
is nonzero, the spherical functions of irreducible representations `ρ` and `σ` satisfy

`|G|⁻¹ ∑_x ω_ρ(x) ω_σ(x⁻¹) = δ_{ρσ} dim(V^K) / dim V`.

For a spherical `ρ`, whose `K`-fixed space is a line, the right side is `δ_{ρσ} / dim V`. -/
theorem sphericalFunction_orthogonal (hG : (Fintype.card G : k) ≠ 0) :
    (Fintype.card G : k)⁻¹ * ∑ x, ρ.sphericalFunction K x * σ.sphericalFunction K x⁻¹ =
      if Nonempty (ρ.Equiv σ) then
        (finrank k (invariants (ρ.comp K.subtype)) : k) / finrank k V else 0 := by
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  have hK := K.natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero hG
  rw [Nat.card_eq_fintype_card] at hK
  let := invertibleOfNonzero hK
  have h := congrFun (normalizedConvolution_sphericalFunction_sphericalFunction ρ σ K hG) 1
  rw [normalizedConvolution_apply, countingConvolution_apply] at h
  have hs : ∑ x, ρ.sphericalFunction K x * σ.sphericalFunction K x⁻¹ =
      ∑ y, ρ.sphericalFunction K (1 * y⁻¹) * σ.sphericalFunction K y :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun x ↦ by simp
  rw [hs, h]
  split_ifs
  · rw [Pi.smul_apply, smul_eq_mul, sphericalFunction_one, div_eq_inv_mul]
  · exact Pi.zero_apply 1

end Irreducible

open scoped Classical in
/-- **Orthogonality of complex spherical functions.** For irreducible complex representations
`ρ` and `σ` of a finite group,

`⟨ω_ρ, ω_σ⟩_G = |G|⁻¹ ∑_x ω_ρ(x) conj(ω_σ(x)) = δ_{ρσ} dim(V^K) / dim V`.

For a spherical `ρ`, whose `K`-fixed space is a line, the right side is `δ_{ρσ} / dim V`. -/
theorem sphericalFunction_orthogonal_conj [Module ℂ V] [Module ℂ W] (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) [ρ.IsIrreducible] [σ.IsIrreducible] :
    (Fintype.card G : ℂ)⁻¹ *
        ∑ x, ρ.sphericalFunction K x * starRingEnd ℂ (σ.sphericalFunction K x) =
      if Nonempty (ρ.Equiv σ) then
        (finrank ℂ (invariants (ρ.comp K.subtype)) : ℂ) / finrank ℂ V else 0 := by
  simp_rw [conj_sphericalFunction]
  exact sphericalFunction_orthogonal ρ σ K (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end Representation
