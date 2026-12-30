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
* `TauCeti.mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup`: the block unitriangular
  elements of `K_J` in terms of their entries.
* `TauCeti.blockCocharacter_mul_mul_inv_mem_map_ker`: how `ν_a(ϖ)` contracts them.
* `TauCeti.blockCocharacter_mem_positiveSubmonoid`: positive elements.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open Matrix OrderDual

namespace TauCeti

variable {I β γ O L : Type*} [Fintype I] [DecidableEq I] [LinearOrder β] [LinearOrder γ]
  [CommRing O] [CommRing L] [Algebra O L] {b : I → β} {lev : I → γ} {J : Ideal O}

/-- A block unitriangular matrix over `L` lies in the image of the principal congruence subgroup of
level `J` if and only if its entries above the diagonal blocks lie in the image of `J`. -/
theorem mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup {u : GL I L}
    (hu : u ∈ unitriangularSubgroup lev L) :
    u ∈ (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap O L)) ↔
      ∀ ⦃i j⦄, lev i < lev j → u i j ∈ algebraMap O L '' J := by
  constructor
  · rintro ⟨g, hg, rfl⟩ i j hij
    exact ⟨_, GeneralLinearGroup.apply_mem_of_mem_ker_map_quotientMk hg (ne_of_apply_ne lev hij.ne),
      rfl⟩
  · intro h
    choose! x hxJ hx using fun i j ↦ @h i j
    let g : GL I O := BlockTriangularGroup.blockUnipotentGL (b := lev) fun p ↦ x p.val.1 p.val.2
    refine ⟨g, (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).2 fun i j ↦ ?_,
      Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    · obtain rfl | hij := eq_or_ne i j
      · simp [g]
      · by_cases h : lev i < lev j
        · simpa [g, hij, h] using hxJ i j h
        · simp [g, hij, h]
    · rw [GeneralLinearGroup.map_apply]
      by_cases h : lev i < lev j
      · simp [g, h, ne_of_apply_ne lev h.ne, hx i j h]
      · rw [blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hu) i j
          (not_lt.1 h)]
        obtain rfl | hij := eq_or_ne i j
        · simp [g]
        · simp [g, hij, h]

omit [LinearOrder β] in
/-- Conjugation by a block-central cocharacter preserves the block unitriangular matrices. -/
theorem blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup (ϖ : Lˣ) (a : β → ℤ) {u : GL I L}
    (hu : u ∈ unitriangularSubgroup lev L) :
    blockCocharacter b ϖ a * u * (blockCocharacter b ϖ a)⁻¹ ∈ unitriangularSubgroup lev L := by
  have h : blockCocharacter b ϖ a ∈ leviSubgroup lev L := by
    rw [blockCocharacter_def]
    exact diagGL_mem_leviSubgroup lev _
  exact (Subgroup.mem_normalizer_iff.1
    (leviSubgroup_le_normalizer_unitriangularSubgroup L lev h) u).1 hu

omit [LinearOrder β] in
/-- Let `ϖ` be the image of `π`, and suppose that `a` drops by at least `k` between any two blocks
of `lev`. Then conjugation by `ν_a(ϖ)` maps the block unitriangular matrices of level `J` to
matrices of level `π ^ k J`. -/
theorem blockCocharacter_mul_mul_inv_mem_map_ker {π : O} {ϖ : Lˣ} (hπ : algebraMap O L π = ϖ)
    {a : β → ℤ} {k : ℕ} (hk : ∀ ⦃i j⦄, lev i < lev j → (k : ℤ) ≤ a (b i) - a (b j)) {u : GL I L}
    (hu : u ∈ unitriangularSubgroup lev L)
    (huJ : u ∈ (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap O L))) :
    blockCocharacter b ϖ a * u * (blockCocharacter b ϖ a)⁻¹ ∈
      (GeneralLinearGroup.map (n := I) (Ideal.Quotient.mk (Ideal.span {π ^ k} * J))).ker.map
        (GeneralLinearGroup.map (algebraMap O L)) := by
  rw [mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup hu] at huJ
  rw [mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup
    (blockCocharacter_mul_mul_inv_mem_unitriangularSubgroup ϖ a hu)]
  intro i j hij
  obtain ⟨x, hx, hxu⟩ := huJ hij
  obtain ⟨n, hn⟩ := Int.le.dest (hk hij)
  have hpow : ((ϖ ^ (a (b i) - a (b j)) : Lˣ) : L) = algebraMap O L (π ^ k * π ^ n) := by
    rw [← hn, ← Nat.cast_add, zpow_natCast, Units.val_pow_eq_pow_val, ← hπ, ← map_pow, pow_add]
  refine ⟨π ^ k * (π ^ n * x),
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (J.mul_mem_left _ hx), ?_⟩
  calc algebraMap O L (π ^ k * (π ^ n * x)) = ((ϖ ^ (a (b i) - a (b j)) : Lˣ) : L) * u i j := by
        rw [hpow, ← hxu, ← map_mul, mul_assoc]
    _ = _ := (blockCocharacter_mul_mul_inv_apply ϖ a u i j).symm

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
  · have h := Subgroup.map_mono (GeneralLinearGroup.ker_map_quotientMk_mono Ideal.mul_le_right) <|
      blockCocharacter_mul_mul_inv_mem_map_ker (b := b) (a := -a) (k := 0) hπ
        (fun i j h ↦ by
          simpa using ha ⟨j, rfl⟩ ⟨i, rfl⟩ (toDual_lt_toDual.1 h).le) hu.2 hu.1
    rwa [blockCocharacter_neg, inv_inv] at h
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
    obtain ⟨U, D, N, hU, hD, hD', hN, -, hDdet, h⟩ :=
      BlockCongruenceSubgroup.exists_blockUDL hJ (q := q) (lev := b) <|
        (mem_blockCongruenceSubgroup_iff_of_le le_top).2 ⟨fun i j hij ↦
          GeneralLinearGroup.apply_mem_of_mem_ker_map_quotientMk hq (ne_of_apply_ne b hij.ne'),
          fun _ _ _ ↦ trivial⟩
    let u := GeneralLinearGroup.mk'' U hU.isUnit_det
    let d := GeneralLinearGroup.mk'' D hDdet
    let n := GeneralLinearGroup.mk'' N hN.isUnit_det
    have hudn : q = u * d * n := Units.ext h
    have hd : d ∈ leviSubgroup b O := (mem_leviSubgroup b).2 fun i j hij ↦
      hij.lt_or_gt.elim (fun h ↦ hD' (toDual_lt_toDual.2 h)) fun h ↦ hD h
    -- Modulo `J` the product is `1`, so each factor is `1` by uniqueness.
    obtain ⟨hu₁, hd₁, hn₁⟩ := eq_of_unitriangular_mul_levi_mul_unitriangular_eq (lev := b)
      (u := GeneralLinearGroup.map (Ideal.Quotient.mk J) u)
      (n := GeneralLinearGroup.map (Ideal.Quotient.mk J) n)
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

end TauCeti
