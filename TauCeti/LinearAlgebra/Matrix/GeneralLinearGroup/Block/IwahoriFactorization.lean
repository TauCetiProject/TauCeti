/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid

/-!
# Iwahori factorizations of the principal congruence subgroups of `GL_n`

Let `O → L` be a homomorphism of commutative rings and `J` an ideal of `O` contained in the Jacobson
radical. The image `K_J` in `GL_m(L)` of the principal congruence subgroup of level `J` of
`GL_m(O)` has an Iwahori factorization with respect to every standard parabolic subgroup: with
unique block upper unitriangular, block diagonal and block lower unitriangular factors for a ranking
`b` of the indices.

If `ϖ` is the image of an element of `O`, the block-central cocharacters `ν_a(ϖ)` with `a` antitone
on the blocks are positive for `K_J`, for every ideal `J`. Strictly positive elements over a
discretely valued field are in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence`.

## Main results

* `TauCeti.hasIwahoriFactorization_map_ker_map_quotientMk`: the factorization, with unique factors.
* `TauCeti.blockCocharacter_mem_positiveSubmonoid`: positive elements.
* `TauCeti.exists_eq_mul_forall_blockCocharacter_conj_mem`: inside a standard parabolic subgroup, a
  principal congruence subgroup splits into a part that one positive block-central cocharacter
  conjugates into it and a part that the inverse powers of another one conjugate into it.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Matrix OrderDual

namespace TauCeti

variable {I β O L : Type*} [Fintype I] [DecidableEq I] [LinearOrder β] [CommRing O]
  [CommRing L] [Algebra O L] {b : I → β} {J : Ideal O}

/-- **The block-central cocharacters with antitone exponents are positive** for the principal
congruence subgroups: if `ϖ` is the image of an element of `O` and `a` is antitone on the values of
`b`, then `ν_a(ϖ)` is positive. -/
theorem blockCocharacter_mem_positiveSubmonoid {π : O} {ϖ : Lˣ} (hπ : algebraMap O L π = ϖ)
    {a : β → ℤ} (ha : AntitoneOn a (Set.range b)) :
    (⟨blockCocharacter b ϖ a, blockCocharacter_mem_leviSubgroup ϖ a⟩ : leviSubgroup b L) ∈
      ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L))).positiveSubmonoid (unitriangularSubgroup b L)
          (unitriangularSubgroup (toDual ∘ b) L) (leviSubgroup b L).subtype := by
  refine Subgroup.mem_positiveSubmonoid_iff.2 ⟨fun u hu ↦ ⟨?_, ?_⟩, fun u hu ↦ ⟨?_, ?_⟩⟩
  · exact Subgroup.map_mono (GeneralLinearGroup.ker_map_quotientMk_mono Ideal.mul_le_right) <|
      blockCocharacter_mul_mul_inv_mem_map_ker (k := 0) hπ
        (fun i j h ↦ by simpa using ha ⟨i, rfl⟩ ⟨j, rfl⟩ h.le) hu.2 hu.1
  · exact blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup ϖ a hu.2
  · exact Subgroup.map_mono (GeneralLinearGroup.ker_map_quotientMk_mono Ideal.mul_le_right) <|
      inv_blockCocharacter_mul_mul_mem_map_ker (k := 0) hπ
        (fun i j h ↦ by simpa using ha ⟨i, rfl⟩ ⟨j, rfl⟩ h.le) hu.2 hu.1
  · simpa using blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup (b := b) ϖ (-a) hu.2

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

/-- **Splitting a principal congruence subgroup inside a standard parabolic subgroup.** Let `J` lie
in the Jacobson radical of `O`, let `b` and `c` be rankings such that `b i < b j` implies
`c i ≤ c j`, for instance with `b` finer than `c`, and let `ϖ ∈ Lˣ` be the image of an element of
`O`. Let `t` and `t'` be the values `ν_a(ϖ)` and `ν_{a'}(ϖ)` of block-central cocharacters for
exponents `a` and `a'` that are antitone on the values of `b`. Then every element of the parabolic
subgroup of `c` that lies in the image of the principal congruence subgroup of level `J` is a
product `x * y` of elements of the parabolic subgroup, such that conjugation by `t` maps `x`, and
conjugation by every power of `t'⁻¹` maps `y`, into this image. -/
theorem exists_eq_mul_forall_blockCocharacter_conj_mem {γ : Type*} [LinearOrder γ] {c : I → γ}
    (hbc : ∀ i j, b i < b j → c i ≤ c j) (hJ : J ≤ Ring.jacobson O) {π : O} {ϖ : Lˣ}
    (hπ : algebraMap O L π = ϖ) {a a' : β → ℤ} (ha : AntitoneOn a (Set.range b))
    (ha' : AntitoneOn a' (Set.range b)) {t t' : blockTriangularGroup L c}
    (ht : (t : GL I L) = blockCocharacter b ϖ a) (ht' : (t' : GL I L) = blockCocharacter b ϖ a')
    {g : blockTriangularGroup L c}
    (hg : g ∈ ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap O L))).subgroupOf (blockTriangularGroup L c)) :
    ∃ x y : blockTriangularGroup L c, g = x * y ∧
      t * x * t⁻¹ ∈ ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L))).subgroupOf (blockTriangularGroup L c) ∧
      ∀ j : ℕ, (t' ^ j)⁻¹ * y * t' ^ j ∈
        ((GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
          (GeneralLinearGroup.map (algebraMap O L))).subgroupOf (blockTriangularGroup L c) := by
  have hK := hasIwahoriFactorization_map_ker_map_quotientMk (L := L) (b := b) hJ
  have hpos := blockCocharacter_mem_positiveSubmonoid (b := b) (J := J) hπ ha
  have hpos' := blockCocharacter_mem_positiveSubmonoid (b := b) (J := J) hπ ha'
  obtain ⟨x, hx, y, hxy, hy⟩ := hK.exists_eq_mul_forall_inv_pow_mul_mul_mem hpos' (fun m hm ↦ by
    have h : (⟨blockCocharacter b ϖ a', blockCocharacter_mem_leviSubgroup ϖ a'⟩ :
        leviSubgroup b L) * m = m * ⟨_, blockCocharacter_mem_leviSubgroup ϖ a'⟩ :=
      Subtype.ext (commute_blockCocharacter m.property ϖ a').eq
    rwa [mul_assoc, ← h, inv_mul_cancel_left]) (Subgroup.mem_subgroupOf.1 hg)
  -- The entries of `x ∈ N_b` off the diagonal vanish unless `b i < b j`, and then `c i ≤ c j`.
  have hxP : x ∈ blockTriangularGroup L c := mem_blockTriangularGroup_iff.2 fun i j hij ↦
    (blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup b).1 hx.2) i j
      (not_lt.1 fun h ↦ (hbc i j h).not_gt hij)).trans (one_apply_ne (ne_of_apply_ne c hij.ne'))
  refine ⟨⟨x, hxP⟩, ⟨x, hxP⟩⁻¹ * g, (mul_inv_cancel_left ⟨x, hxP⟩ g).symm, ?_, fun j ↦ ?_⟩
  · simpa [Subgroup.mem_subgroupOf, ht] using ((Subgroup.mem_positiveSubmonoid_iff.1 hpos).1 x hx).1
  · simpa [Subgroup.mem_subgroupOf, ht', hxy] using hy j

end TauCeti
