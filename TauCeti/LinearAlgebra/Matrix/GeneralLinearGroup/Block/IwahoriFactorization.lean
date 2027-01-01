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
has an Iwahori factorization with respect to every standard parabolic subgroup: with unique block
upper unitriangular, block diagonal and block lower unitriangular factors for a ranking `b` of the
indices. If `b` is monotone for a linear order on the indices, the same holds for the group of the
matrices that are upper triangular modulo `J`. This is the Iwahori subgroup if `O` is local and `J`
is its maximal ideal.

If `ϖ` is the image of an element of `O`, the block-central cocharacters `ν_a(ϖ)` with `a` antitone
on the blocks are positive for `K_J`, for every ideal `J`. Strictly positive elements over a
discretely valued field are in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence`.

## Main results

* `TauCeti.hasIwahoriFactorization_unitriangularSubgroup_iff`: uniqueness of the factors is
  automatic.
* `Subgroup.HasIwahoriFactorization.map_algebraMap`: passage from `GL_m(O)` to `GL_m(L)`.
* `TauCeti.hasIwahoriFactorization_map_ker_map_quotientMk`: the factorization of the principal
  congruence subgroups, with unique factors.
* `TauCeti.hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup`: the factorization of the
  Iwahori subgroup.
* `TauCeti.map_upperTriangularCongruenceSubgroup_inf_unitriangularSubgroup` and
  `TauCeti.map_upperTriangularCongruenceSubgroup_inf_unitriangularSubgroup_toDual`: the Iwahori
  subgroup has the same block unitriangular elements as the principal congruence subgroups of levels
  `⊤` and `J`.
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

/-- The image in `GL_m(L)` of a subgroup of `GL_m(O)` with an Iwahori factorization, with respect to
a standard parabolic subgroup, has an Iwahori factorization. -/
theorem _root_.Subgroup.HasIwahoriFactorization.map_algebraMap {K : Subgroup (GL I O)}
    (hK : K.HasIwahoriFactorization (unitriangularSubgroup b O)
      (unitriangularSubgroup (toDual ∘ b) O) (leviSubgroup b O).subtype) :
    (K.map (GeneralLinearGroup.map (algebraMap O L))).HasIwahoriFactorization
      (unitriangularSubgroup b L) (unitriangularSubgroup (toDual ∘ b) L)
      (leviSubgroup b L).subtype := by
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
  refine Subgroup.HasIwahoriFactorization.map_algebraMap <|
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

/-- If `b` is monotone, then the block upper unitriangular matrices are upper triangular, hence
upper triangular modulo every ideal. -/
theorem unitriangularSubgroup_le_upperTriangularCongruenceSubgroup (hb : Monotone b) :
    unitriangularSubgroup b O ≤ upperTriangularCongruenceSubgroup I J := fun g hg ↦ by
  refine mem_upperTriangularCongruenceSubgroup_iff.2 fun i j hij ↦ ?_
  rw [blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hg) i j (hb hij.le),
    one_apply_ne hij.ne']
  exact J.zero_mem

/-- **The Iwahori factorization of the Iwahori subgroup** with respect to a standard parabolic
subgroup. If `J` lies in the Jacobson radical of `O` and `b` is monotone, then every invertible
matrix over `O` that is upper triangular modulo `J` is the product of a block upper unitriangular, a
block diagonal and a block lower unitriangular matrix that are upper triangular modulo `J`, and
these factors are unique. This is stated for the images of these matrices in `GL_m(L)`. If `O` is
local and `J` is its maximal ideal, this is the Iwahori subgroup. -/
theorem hasIwahoriFactorization_map_upperTriangularCongruenceSubgroup (hJ : J ≤ Ring.jacobson O)
    (hb : Monotone b) :
    ((upperTriangularCongruenceSubgroup I J).map
      (GeneralLinearGroup.map (algebraMap O L))).HasIwahoriFactorization
        (unitriangularSubgroup b L) (unitriangularSubgroup (toDual ∘ b) L)
        (leviSubgroup b L).subtype := by
  refine Subgroup.HasIwahoriFactorization.map_algebraMap <|
    hasIwahoriFactorization_unitriangularSubgroup_iff.2 fun q hq ↦ ?_
  obtain ⟨u, hu, d, hd, n, hn, rfl⟩ :=
    BlockCongruenceSubgroup.exists_eq_unitriangular_mul_levi_mul_unitriangular hJ (q := q)
      (lev := b) <| (mem_blockCongruenceSubgroup_iff_of_le le_top).2 ⟨fun i j hij ↦
        mem_upperTriangularCongruenceSubgroup_iff.1 hq (hb.reflect_lt hij), fun _ _ _ ↦ trivial⟩
  have hu₁ := unitriangularSubgroup_le_upperTriangularCongruenceSubgroup (J := J) hb hu
  have hn₁ : n ∈ upperTriangularCongruenceSubgroup I J := by
    refine mem_upperTriangularCongruenceSubgroup_iff.2 fun i j hij ↦ ?_
    obtain h | h := (hb hij.le).lt_or_eq
    · exact ((mem_blockCongruenceSubgroup_iff_of_le le_top).1 hn.2).1 h
    · rw [blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hn.1) i j h.ge,
        one_apply_ne hij.ne']
      exact J.zero_mem
  exact ⟨u, ⟨hu₁, hu⟩, d, ⟨(Subgroup.mul_mem_cancel_left _ hu₁).1
    ((Subgroup.mul_mem_cancel_right _ hn₁).1 hq), hd⟩, n, ⟨hn₁, hn.1⟩, rfl⟩

/-- If `b` is monotone, then the block upper unitriangular elements of the image of the group of the
matrices that are upper triangular modulo `J` are those with entries in the image of `O`. They are
written here as the block upper unitriangular elements of the image of the principal congruence
subgroup of level `⊤`. -/
theorem map_upperTriangularCongruenceSubgroup_inf_unitriangularSubgroup (hb : Monotone b) :
    (upperTriangularCongruenceSubgroup I J).map (GeneralLinearGroup.map (algebraMap O L)) ⊓
        unitriangularSubgroup b L =
      (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (⊤ : Ideal O))).ker.map
        (GeneralLinearGroup.map (algebraMap O L)) ⊓ unitriangularSubgroup b L := by
  refine le_antisymm (le_inf ?_ inf_le_right) (le_inf ?_ inf_le_right)
  · rintro _ ⟨⟨g, -, rfl⟩, hu⟩
    exact (mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup hu).2 fun i j _ ↦
      ⟨g i j, Submodule.mem_top, (GeneralLinearGroup.map_apply _ i j g).symm⟩
  · rintro u ⟨hu, hu'⟩
    obtain ⟨g, hg, rfl⟩ := exists_mem_unitriangularSubgroup_inf_ker_map_quotientMk hu'
      ((mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup hu').1 hu)
    exact ⟨g, unitriangularSubgroup_le_upperTriangularCongruenceSubgroup hb hg.1, rfl⟩

/-- If `b` is monotone, then a block lower unitriangular matrix lies in the image of the group of
the matrices that are upper triangular modulo `J` if and only if it lies in the image of the
principal congruence subgroup of level `J`. -/
theorem map_upperTriangularCongruenceSubgroup_inf_unitriangularSubgroup_toDual (hb : Monotone b) :
    (upperTriangularCongruenceSubgroup I J).map (GeneralLinearGroup.map (algebraMap O L)) ⊓
        unitriangularSubgroup (toDual ∘ b) L =
      (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L)) ⊓ unitriangularSubgroup (toDual ∘ b) L := by
  refine le_antisymm (le_inf ?_ inf_le_right) (inf_le_inf_right _ (Subgroup.map_mono fun g hg ↦
    mem_upperTriangularCongruenceSubgroup_iff.2 fun i j hij ↦
      GeneralLinearGroup.apply_mem_of_mem_ker_map_quotientMk hg hij.ne'))
  rintro _ ⟨⟨g, hg, rfl⟩, hu⟩
  exact (mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup hu).2 fun i j hij ↦
    ⟨g i j, mem_upperTriangularCongruenceSubgroup_iff.1 hg (hb.reflect_lt hij),
      (GeneralLinearGroup.map_apply _ i j g).symm⟩

end UpperTriangular

end TauCeti
