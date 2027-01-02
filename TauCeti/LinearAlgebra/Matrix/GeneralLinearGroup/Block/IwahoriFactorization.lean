/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid

/-!
# Iwahori factorizations of congruence subgroups of `GL_n`

Let `O → L` be a homomorphism of commutative rings and `J` an ideal of `O` contained in the Jacobson
radical. The image `K_J` in `GL_m(L)` of the principal congruence subgroup of level `J` of `GL_m(O)`
has an Iwahori factorization with respect to the parabolic subgroup of every ranking `b` of the
indices: with unique block upper unitriangular, block diagonal and block lower unitriangular
factors. For a linear order on the indices the same holds for the groups of the matrices that are
upper triangular or upper unitriangular modulo `J`, where `b` need not be monotone. If `O` is local
and `J` is its maximal ideal, these are the Iwahori subgroup and the pro-`p` Iwahori subgroup.

If `ϖ` is the image of an element of `O`, the block-central cocharacters `ν_a(ϖ)` with `a` antitone
on the blocks are positive for `K_J`, for every ideal `J`. Strictly positive elements over a
discretely valued field are in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence`.

## Main results

* `TauCeti.hasIwahoriFactorization_unitriangularSubgroup_iff`: uniqueness of the factors is
  automatic.
* `Subgroup.HasIwahoriFactorization.map_generalLinearGroupMap`: images under ring homomorphisms.
* `TauCeti.hasIwahoriFactorization_map_ker_map_quotientMk`: the factorization of the principal
  congruence subgroups, with unique factors.
* `TauCeti.hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup` and
  `TauCeti.hasIwahoriFactorization_map_upperUnitriangularCongruenceSubgroup`: the factorizations of
  the Iwahori subgroup and of the pro-`p` Iwahori subgroup.
* `TauCeti.blockCocharacter_mem_positiveSubmonoid`: positive elements.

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

/-- For the block upper and block lower unitriangular matrices and the block diagonal Levi subgroup
of `GL_m(L)`, the factors in an Iwahori factorization are automatically unique. -/
theorem hasIwahoriFactorization_unitriangularSubgroup_iff {K : Subgroup (GL I L)} :
    K.HasIwahoriFactorization (unitriangularSubgroup b L) (unitriangularSubgroup (toDual ∘ b) L)
        (leviSubgroup b L).subtype ↔
      ∀ c ∈ K, ∃ u ∈ K ⊓ unitriangularSubgroup b L, ∃ d ∈ K ⊓ leviSubgroup b L,
        ∃ n ∈ K ⊓ unitriangularSubgroup (toDual ∘ b) L, c = u * d * n := by
  refine Subgroup.hasIwahoriFactorization_iff.trans ⟨fun h c hc ↦ ?_, fun h ↦ ⟨fun c hc ↦ ?_, ?_⟩⟩
  · obtain ⟨u, hu, d, hd, n, hn, hc⟩ := h.1 c hc
    exact ⟨u, hu, d, ⟨hd, d.property⟩, n, hn, hc⟩
  · obtain ⟨u, hu, d, hd, n, hn, hc⟩ := h c hc
    exact ⟨u, hu, ⟨d, hd.2⟩, hd.1, n, hn, hc⟩
  · rintro ⟨u, d, n⟩ ⟨hu, -, hn⟩ ⟨u', d', n'⟩ ⟨hu', -, hn'⟩ h
    obtain ⟨h₁, h₂, h₃⟩ := eq_of_unitriangular_mul_levi_mul_unitriangular_eq hu.2 d.property hn.2
      hu'.2 d'.property hn'.2 h
    exact Prod.ext h₁ (Prod.ext (Subtype.ext h₂) h₃)

/-- The image under a ring homomorphism `f : O → S` of a subgroup of `GL_m(O)` with an Iwahori
factorization, with respect to the parabolic subgroup of a ranking `b`, has an Iwahori
factorization. -/
theorem _root_.Subgroup.HasIwahoriFactorization.map_generalLinearGroupMap {S : Type*} [CommRing S]
    (f : O →+* S) {K : Subgroup (GL I O)}
    (hK : K.HasIwahoriFactorization (unitriangularSubgroup b O)
      (unitriangularSubgroup (toDual ∘ b) O) (leviSubgroup b O).subtype) :
    (K.map (GeneralLinearGroup.map f)).HasIwahoriFactorization (unitriangularSubgroup b S)
      (unitriangularSubgroup (toDual ∘ b) S) (leviSubgroup b S).subtype := by
  rw [hasIwahoriFactorization_unitriangularSubgroup_iff] at hK ⊢
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨u, hu, d, hd, n, hn, rfl⟩ := hK q hq
  exact ⟨_, ⟨⟨u, hu.1, rfl⟩,
      (mem_unitriangularSubgroup _).2 (((mem_unitriangularSubgroup _).1 hu.2).map _)⟩,
    _, ⟨⟨d, hd.1, rfl⟩, map_mem_leviSubgroup _ hd.2⟩, _, ⟨⟨n, hn.1, rfl⟩,
      (mem_unitriangularSubgroup _).2 (((mem_unitriangularSubgroup _).1 hn.2).map _)⟩,
    by rw [map_mul, map_mul]⟩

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
  refine Subgroup.HasIwahoriFactorization.map_generalLinearGroupMap _ <|
    hasIwahoriFactorization_unitriangularSubgroup_iff.2 fun q hq ↦ ?_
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
  exact ⟨u, ⟨hu₁, hu⟩, d, ⟨hd₁, hd⟩, n, ⟨hn₁, hn.1⟩, hudn⟩

/-! ### The Iwahori subgroup -/

section UpperTriangular

variable {I β : Type*} [Fintype I] [LinearOrder I] [LinearOrder β] {b : I → β}

/-- **The Iwahori factorization of the Iwahori subgroup** with respect to the parabolic subgroup
of any ranking `b` of the indices, which is standard if `b` is monotone. If `J` lies in the Jacobson
radical of `O`, then every invertible matrix over `O` that is upper triangular modulo `J` is the
product of a block upper unitriangular, a block diagonal and a block lower unitriangular matrix that
are upper triangular modulo `J`, and these factors are unique. This is stated for the images of
these matrices in `GL_m(L)`. If `O` is local and `J` is its maximal ideal, this is the Iwahori
subgroup. -/
theorem hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup (hJ : J ≤ Ring.jacobson O) :
    ((upperTriangularCongruenceSubgroup I J).map
      (GeneralLinearGroup.map (algebraMap O L))).HasIwahoriFactorization
        (unitriangularSubgroup b L) (unitriangularSubgroup (toDual ∘ b) L)
        (leviSubgroup b L).subtype := by
  refine Subgroup.HasIwahoriFactorization.map_generalLinearGroupMap _ <|
    hasIwahoriFactorization_unitriangularSubgroup_iff.2 fun q hq ↦ ?_
  -- Split a block upper unitriangular matrix off `q`, and then a block lower unitriangular matrix
  -- off the inverse of the other factor `h`.
  obtain ⟨u, hu, h, hh, huU, hhb, rfl⟩ :=
    exists_eq_blockUnitriangular_mul_blockTriangular hJ hq (toDual ∘ b)
  obtain ⟨n, hn, d, hd, hnU, hdb, hnd⟩ :=
    exists_eq_blockUnitriangular_mul_blockTriangular hJ (inv_mem hh) b
  obtain rfl : d = n⁻¹ * h⁻¹ := by rw [hnd, inv_mul_cancel_left]
  have hlow := mem_blockTriangularGroup_iff.1 <| mul_mem (inv_mem <|
    unitriangularSubgroup_le_blockTriangularGroup _ <| (mem_unitriangularSubgroup _).2 hnU)
      (inv_mem (mem_blockTriangularGroup_iff.2 hhb))
  have hdL : n⁻¹ * h⁻¹ ∈ leviSubgroup b O := (mem_leviSubgroup b).2 fun i j hij ↦
    hij.lt_or_gt.elim (fun h ↦ hlow (toDual_lt_toDual.2 h)) fun h ↦ hdb h
  exact ⟨u, ⟨hu, (mem_unitriangularSubgroup _).2 huU⟩, (n⁻¹ * h⁻¹)⁻¹, inv_mem ⟨hd, hdL⟩, n⁻¹,
    inv_mem ⟨hn, (mem_unitriangularSubgroup _).2 hnU⟩, by group⟩

/-- A block unitriangular matrix, for any ranking of the indices, that is upper triangular modulo
`J` is upper unitriangular modulo `J`. -/
private theorem mem_upperUnitriangularCongruenceSubgroup_of_mem_unitriangularSubgroup {γ : Type*}
    [LinearOrder γ] {c : I → γ} {g : GL I O} (hg : g ∈ upperTriangularCongruenceSubgroup I J)
    (hgU : g ∈ unitriangularSubgroup c O) : g ∈ upperUnitriangularCongruenceSubgroup I J :=
  mem_upperUnitriangularCongruenceSubgroup_iff.2
    ⟨mem_upperTriangularCongruenceSubgroup_iff.1 hg, fun i ↦ by
      rw [blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hgU) i i le_rfl]
      simp⟩

/-- **The Iwahori factorization of the pro-`p` Iwahori subgroup** with respect to the parabolic
subgroup of any ranking `b` of the indices. If `J` lies in the Jacobson radical of `O`, then every
matrix over `O` that is upper unitriangular modulo `J` is the product of a block upper
unitriangular, a block diagonal and a block lower unitriangular matrix that are upper unitriangular
modulo `J`, and these factors are unique. This is stated for the images of these matrices in
`GL_m(L)`. If `O` is local and `J` is its maximal ideal, this is the pro-`p` Iwahori subgroup. -/
theorem hasIwahoriFactorization_map_upperUnitriangularCongruenceSubgroup
    (hJ : J ≤ Ring.jacobson O) :
    ((upperUnitriangularCongruenceSubgroup I J).map
      (GeneralLinearGroup.map (algebraMap O L))).HasIwahoriFactorization
        (unitriangularSubgroup b L) (unitriangularSubgroup (toDual ∘ b) L)
        (leviSubgroup b L).subtype := by
  refine Subgroup.HasIwahoriFactorization.map_generalLinearGroupMap _ <|
    hasIwahoriFactorization_unitriangularSubgroup_iff.2 fun q hq ↦ ?_
  have hB := hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup (L := O) (b := b) hJ
  rw [hasIwahoriFactorization_unitriangularSubgroup_iff, Algebra.algebraMap_self,
    GeneralLinearGroup.map_id, Subgroup.map_id] at hB
  obtain ⟨u, hu, d, hd, n, hn, rfl⟩ :=
    hB q (upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup hq)
  -- The block unitriangular factors have ones on the diagonal.
  have hu' := mem_upperUnitriangularCongruenceSubgroup_of_mem_unitriangularSubgroup hu.1 hu.2
  have hn' := mem_upperUnitriangularCongruenceSubgroup_of_mem_unitriangularSubgroup hn.1 hn.2
  have hd' : u⁻¹ * (u * d * n) * n⁻¹ ∈ upperUnitriangularCongruenceSubgroup I J :=
    mul_mem (mul_mem (inv_mem hu') hq) (inv_mem hn')
  exact ⟨u, ⟨hu', hu.2⟩, d, ⟨by simpa [mul_assoc] using hd', hd.2⟩, n, ⟨hn', hn.2⟩, rfl⟩

end UpperTriangular

end TauCeti
