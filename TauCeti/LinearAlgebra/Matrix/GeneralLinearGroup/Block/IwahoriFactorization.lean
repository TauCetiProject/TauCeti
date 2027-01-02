/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.CentralTorus
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.GroupTheory.Coset.Card

/-!
# Iwahori factorizations of the principal congruence subgroups of `GL_n`

Let `O → L` be a homomorphism of commutative rings and `J` an ideal of `O` contained in the Jacobson
radical. The image `K_J` in `GL_m(L)` of the principal congruence subgroup of level `J` of
`GL_m(O)` has an Iwahori factorization with respect to every standard parabolic subgroup: with
unique block upper unitriangular, block diagonal and block lower unitriangular factors for a ranking
`b` of the indices.

The block-scalar matrix of a family `a` of units of `L` is positive for `K_J`, for every ideal `J`,
if the ratios `a x / a y` for blocks `x < y` are images of elements of `O`. For instance, if `ϖ` is
the image of an element of `O`, the block-central cocharacters `ν_a(ϖ)` with `a` antitone on the
blocks are positive. Strictly positive elements over a
discretely valued field are in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence`.

## Main results

* `TauCeti.hasIwahoriFactorization_map_ker_map_quotientMk`: the factorization, with unique factors.
* `TauCeti.leviBlockScalar_mem_positiveSubmonoid`: positive elements;
  `TauCeti.blockCocharacter_mem_positiveSubmonoid` is the case of the cocharacters.
* `TauCeti.relIndex_conjAct_blockScalar_smul_sup_center`: for a subgroup `K` of `GL_m(L)` with an
  Iwahori factorization and a block-scalar matrix `t`, the index of `K ∩ t K t⁻¹` in `K` does not
  change when `t K t⁻¹` is enlarged by the centre, which lies in the Levi subgroup.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Matrix OrderDual
open scoped Pointwise

namespace TauCeti

open BlockTriangularGroup

variable {I β O L : Type*} [Fintype I] [DecidableEq I] [LinearOrder β] [CommRing O]
  [CommRing L] [Algebra O L] {b : I → β} {J : Ideal O}

/-- **Positive block-scalar matrices.** If the ratios `a (b i) / a (b j)` for `b i < b j` are images
of elements of `O`, then the block-scalar matrix of `a` is positive for the principal congruence
subgroups. -/
theorem leviBlockScalar_mem_positiveSubmonoid {a : β → Lˣ}
    (ha : ∀ ⦃i j⦄, b i < b j → (a (b i) : L) * ((a (b j))⁻¹ : Lˣ) ∈ Set.range (algebraMap O L)) :
    leviBlockScalar b a ∈
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L))).positiveSubmonoid (unitriangularSubgroup b L)
          (unitriangularSubgroup (toDual ∘ b) L) (leviSubgroup b L).subtype := by
  rw [Subgroup.mem_positiveSubmonoid_iff, Subgroup.subtype_apply, coe_leviBlockScalar,
    coe_blockScalar]
  have hle : (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (⊤ * J))).ker.map
      (GeneralLinearGroup.map (algebraMap O L)) ≤ (GeneralLinearGroup.map (n := I)
        (Ideal.Quotient.mk J)).ker.map (GeneralLinearGroup.map (algebraMap O L)) :=
    Subgroup.map_mono (GeneralLinearGroup.ker_map_quotientMk_mono Ideal.mul_le_right)
  refine ⟨fun u hu ↦ Subgroup.mem_inf.2 ⟨hle ?_, ?_⟩, fun u hu ↦ ?_⟩
  · exact diagGL_mul_mul_inv_mem_map_ker (fun i j hij ↦ by simpa using ha hij) hu.2 hu.1
  · exact diagGL_mul_mul_inv_mem_unitriangularSubgroup _ hu.2
  · have hinv : GeneralLinearGroup.diagonal (fun i ↦ (a (b i))⁻¹) =
        (GeneralLinearGroup.diagonal fun i ↦ a (b i))⁻¹ :=
      map_inv GeneralLinearGroup.diagonal fun i ↦ a (b i)
    have h := diagGL_mul_mul_inv_mem_map_ker (J' := ⊤) (c := fun i ↦ (a (b i))⁻¹)
      (fun i j hij ↦ by simpa [mul_comm] using ha (toDual_lt_toDual.1 hij)) hu.2 hu.1
    have h' := diagGL_mul_mul_inv_mem_unitriangularSubgroup (fun i ↦ (a (b i))⁻¹) hu.2
    rw [hinv, inv_inv] at h h'
    exact Subgroup.mem_inf.2 ⟨hle h, h'⟩

/-- **The block-central cocharacters with antitone exponents are positive** for the principal
congruence subgroups: if `ϖ` is the image of an element of `O` and `a` is antitone on the values of
`b`, then `ν_a(ϖ)` is positive. -/
theorem blockCocharacter_mem_positiveSubmonoid {π : O} {ϖ : Lˣ} (hπ : algebraMap O L π = ϖ)
    {a : β → ℤ} (ha : AntitoneOn a (Set.range b)) :
    (⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩ : leviSubgroup b L) ∈
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L))).positiveSubmonoid (unitriangularSubgroup b L)
          (unitriangularSubgroup (toDual ∘ b) L) (leviSubgroup b L).subtype := by
  rw [← leviBlockScalar_zpow]
  refine leviBlockScalar_mem_positiveSubmonoid fun i j hij ↦ ?_
  rw [← Units.val_mul, ← _root_.zpow_sub]
  exact ⟨_, map_pow_toNat_eq_val_zpow (algebraMap O L) hπ
    (sub_nonneg.2 (ha ⟨i, rfl⟩ ⟨j, rfl⟩ hij.le))⟩

/-- **The Iwahori factorization of a principal congruence subgroup.** If `J` lies in the Jacobson
radical of `O`, then every matrix over `O` congruent to `1` modulo `J` is the product of a block
upper unitriangular, a block diagonal and a block lower unitriangular matrix congruent to `1`
modulo `J`, and these factors are unique. This is stated for the images of these matrices in
`GL_m(L)`. -/
theorem hasIwahoriFactorization_map_ker_map_quotientMk (hJ : J ≤ Ring.jacobson O) :
    ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap O L))).HasIwahoriFactorization
        (unitriangularSubgroup b L) (unitriangularSubgroup (toDual ∘ b) L)
        (leviSubgroup b L).subtype := by
  refine Subgroup.hasIwahoriFactorization_iff.2 ⟨?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, hu, d, hd, n, hn, hudn⟩ :=
      BlockCongruenceSubgroup.exists_eq_unitriangular_mul_levi_mul_unitriangular hJ (q := q)
        (lev := b) <| (mem_blockCongruenceSubgroup_iff_of_le le_top).2 ⟨fun i j hij ↦
          GeneralLinearGroup.apply_mem_of_mem_ker_map_quotientMk hq (ne_of_apply_ne b hij.ne'),
          fun _ _ _ ↦ trivial⟩
    have hU := (mem_unitriangularSubgroup _).1 hu
    have hN := (mem_unitriangularSubgroup _).1 hn.1
    -- Modulo `J` the product is `1`, so each factor is `1` by uniqueness.
    obtain ⟨hu₁, hd₁, hn₁⟩ := eq_of_unitriangular_mul_levi_mul_unitriangular_eq (τ := b)
      (u := GeneralLinearGroup.map (Ideal.Quotient.mk J) u)
      (l := GeneralLinearGroup.map (Ideal.Quotient.mk J) n)
      ((mem_unitriangularSubgroup _).2 (hU.map (Ideal.Quotient.mk J)))
      (map_mem_leviSubgroup (Ideal.Quotient.mk J) hd)
      ((mem_unitriangularSubgroup _).2 (hN.map (Ideal.Quotient.mk J)))
      (one_mem _) (one_mem _) (one_mem _)
      (by rw [← map_mul, ← map_mul, ← hudn, MonoidHom.mem_ker.1 hq, mul_one, mul_one])
    refine ⟨GeneralLinearGroup.map (algebraMap O L) u, ⟨⟨u, hu₁, rfl⟩, ?_⟩,
      ⟨GeneralLinearGroup.map (algebraMap O L) d, map_mem_leviSubgroup _ hd⟩, ⟨d, hd₁, rfl⟩,
      GeneralLinearGroup.map (algebraMap O L) n, ⟨⟨n, hn₁, rfl⟩, ?_⟩, ?_⟩
    · exact (mem_unitriangularSubgroup _).2 (hU.map (algebraMap O L))
    · exact (mem_unitriangularSubgroup _).2 (hN.map (algebraMap O L))
    · rw [hudn, map_mul, map_mul, Subgroup.subtype_apply]
  · rintro ⟨u, d, n⟩ ⟨hu, -, hn⟩ ⟨u', d', n'⟩ ⟨hu', -, hn'⟩ h
    obtain ⟨h₁, h₂, h₃⟩ := eq_of_unitriangular_mul_levi_mul_unitriangular_eq hu.2 d.property hn.2
      hu'.2 d'.property hn'.2 h
    exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) h₃)

/-- Let `K` be a subgroup of `GL_m(L)` with an Iwahori factorization along `b`, and let `t` be the
block-scalar matrix of `a`. Then the index of `K ∩ t K t⁻¹` in `K` does not change when `t K t⁻¹` is
enlarged by the centre of `GL_m(L)`. -/
theorem relIndex_conjAct_blockScalar_smul_sup_center {K : Subgroup (GL I L)}
    (hf : K.HasIwahoriFactorization (unitriangularSubgroup b L)
      (unitriangularSubgroup (toDual ∘ b) L) (leviSubgroup b L).subtype) (a : β → Lˣ) :
    (ConjAct.toConjAct (blockScalar b a : GL I L) • K ⊔ Subgroup.center (GL I L)).relIndex K =
      (ConjAct.toConjAct (blockScalar b a : GL I L) • K).relIndex K := by
  refine Subgroup.relIndex_conjAct_smul_sup_center fun k hk z hz hx ↦ ?_
  obtain ⟨n, hn, l, hl, n', hn', rfl⟩ := hf.exists_eq_mul k hk
  obtain ⟨n₁, hn₁, l₁, hl₁, n₁', hn₁', h⟩ := hf.exists_eq_mul _ hx
  have hz' : z ∈ leviSubgroup b L := by
    obtain ⟨u, rfl⟩ := GeneralLinearGroup.center_eq_range_scalar.le hz
    rw [← coe_blockScalar_const (b := b)]
    exact blockScalar_mem_leviSubgroup _
  rw [Subgroup.subtype_apply, Subgroup.subtype_apply] at h
  have hl' (x : GL I L) : (blockScalar b a : GL I L)⁻¹ * (l * (blockScalar b a * x)) = l * x := by
    rw [← mul_assoc (l : GL I L), ← (commute_blockScalar a l.property).eq, mul_assoc,
      inv_mul_cancel_left]
  rw [coe_blockScalar] at h hl'
  -- As `t` commutes with `l`, this is `(t n t⁻¹) (l z) (t n' t⁻¹) = n₁ l₁ n₁'`.
  obtain ⟨-, h₂, -⟩ := eq_of_unitriangular_mul_levi_mul_unitriangular_eq
    (diagGL_mul_mul_inv_mem_unitriangularSubgroup (fun i ↦ a (b i)) hn.2) (mul_mem l.property hz')
    (diagGL_mul_mul_inv_mem_unitriangularSubgroup (fun i ↦ a (b i)) hn'.2) hn₁.2 l₁.property
    hn₁'.2 <| by
      rw [← h, mul_assoc, mul_assoc _ z, ← Subgroup.mem_center_iff.1 hz]
      simp only [mul_assoc, hl']
  exact eq_inv_mul_of_mul_eq h₂ ▸ mul_mem (inv_mem hl) hl₁

end TauCeti
