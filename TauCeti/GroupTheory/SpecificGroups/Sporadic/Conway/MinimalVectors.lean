/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Sextet

/-!
# `Co₀` is transitive on the minimal vectors of the Leech lattice

The Leech lattice `Λ` has `196560` vectors of norm `4`, of three shapes in the congruence
coordinates `x = a / 2`: the shape `(±4², 0²²)`, the shape `(±2⁸, 0¹⁶)` on an octad, and the
shape `(∓3, ±1²³)`. The monomial subgroup `2¹² : M₂₄` of `Co₀ = Aut(Λ)` preserves each shape.
This file proves that the monomial subgroup together with Conway's isometry `ξ` of the sextet
`BinaryGolay.standardSextet` fuses the three shapes: any subgroup of `Co₀` containing them acts
transitively on the minimal vectors. Hence `Co₀` is transitive on the `196560` minimal vectors,
and `Co₁ = Co₀ / {±1}` is transitive on the `98280` antipodal pairs of minimal vectors and on the
`98280` classes of type 2 in `Λ / 2Λ`. By the orbit–stabilizer theorem the stabilizer in `Co₁` of
a minimal pair, or of a class of type 2, has index `98280`. Classically this stabilizer is the
second Conway group `Co₂`; its identification with the model `TauCeti.Sporadic.Co2` is not proved
here.

The argument uses that the automorphism group of the Golay code is 5-transitive on the
coordinates (`TauCeti.BinaryGolay.isMultiplyPretransitive_permutationAut_five`), and the value of
`ξ` at the coordinate `0`, whose tetrad is `{0, 1, 2, 3}`:

```text
(ξ y)₀ = (-y₀ + y₁ + y₂ + y₃) / 2.
```

* The vectors of the third shape form one orbit of the monomial subgroup: a sign change by a
  Golay codeword and a coordinate permutation carry any of them to `(-3, 1, …, 1) / 2`.
* For a vector of the second shape, on an octad, a coordinate permutation moves three points of
  the octad and one point off it onto the tetrad `{0, 1, 2, 3}`. The image under `ξ` then has
  the coordinate `m / 2` with `m` odd in congruence coordinates, so it has the third shape.
* For a vector of the first shape, a coordinate permutation moves its two nonzero coordinates to
  `0` and `4`, which lie in different tetrads. The image under `ξ` has the coordinate `±2` in
  congruence coordinates, so it has the second shape.

## Main declarations

* `TauCeti.Sporadic.Co0.exists_apply_intCast_div_two_eq`: an isometry of the Leech lattice carries
  a minimal vector `a / 2` to a minimal vector `a' / 2`, in congruence coordinates.
* `TauCeti.Sporadic.Co0.exists_mem_apply_eq_of_mem_vectorsOfNorm_four`: a subgroup of `Co₀`
  containing the monomial subgroup and Conway's isometry is transitive on the minimal vectors.
* `TauCeti.Sporadic.Co0.exists_apply_eq_of_mem_vectorsOfNorm_four` and
  `TauCeti.Sporadic.Co0.exists_normShellHom_apply_eq`: `Co₀` is transitive on the minimal vectors.
* `TauCeti.Sporadic.Co1.instIsPretransitiveAntipodalPairs`: `Co₁` is transitive on the antipodal
  pairs of minimal vectors.
* `TauCeti.Sporadic.Co1.index_stabilizer_antipodalPairs` and
  `TauCeti.Sporadic.Co1.natCard_eq_mul_natCard_stabilizer_antipodalPairs`: the stabilizer of a
  minimal pair has index `98280` in `Co₁`.
* `TauCeti.Sporadic.Co1.exists_smul_eq_of_mem_normClassesModTwo_four` and
  `TauCeti.Sporadic.Co1.index_stabilizer_of_mem_normClassesModTwo_four`: the same for the classes
  of type 2 in `Λ / 2Λ`.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.3,
  Theorem 27.
* R. A. Wilson, *The Finite Simple Groups*, §5.4.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice BinaryGolay MulAction

namespace Co0

/-! ### Conway's isometry after a coordinate permutation -/

/-- The value at the coordinate `0` of Conway's isometry of the standard sextet applied after a
coordinate permutation: the tetrad of `0` is `{0, 1, 2, 3}`, and it is the negated one. -/
private theorem sextetIsometry_mul_coordPermHom_inv_apply_zero
    (σ : AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup) (x : Fin 24 → ℚ) :
    (sextetIsometry isSextet_standardSextet 0 * coordPermHom σ⁻¹) x 0 =
      (-x ((σ : Equiv.Perm (Fin 24)) 0) + x ((σ : Equiv.Perm (Fin 24)) 1) +
        x ((σ : Equiv.Perm (Fin 24)) 2) + x ((σ : Equiv.Perm (Fin 24)) 3)) / 2 := by
  have h0 : standardSextet 0 = 0 := by
    rw [standardSextet_def]
    decide
  rw [Isometry.mul_apply, sextetIsometry_standardSextet_apply_of_eq_zero h0]
  simp only [coordPermHom_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
  ring

/-! ### The three shapes of minimal vectors -/

/-- **Isometries of the Leech lattice permute the minimal vectors**, in congruence coordinates:
this is the action `Isometry.normShellHom` on the vectors of norm `4`. The image of `a / 2` is
`a' / 2` for an integer vector `a'` of one of the three shapes, and each coordinate of the image
known to be `n / 2` for an integer `n` gives the coordinate `n` of `a'`. -/
theorem exists_apply_intCast_div_two_eq (g : Co0) {a : Fin 24 → ℤ}
    (ha : a ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) :
    ∃ a' ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors,
      g (fun i ↦ (a i : ℚ) / 2) = (fun i ↦ (a' i : ℚ) / 2) ∧
        ∀ (k : Fin 24) (n : ℤ), g (fun i ↦ (a i : ℚ) / 2) k = (n : ℚ) / 2 → a' k = n := by
  let x : leechLattice := ⟨fun i ↦ (a i : ℚ) / 2,
    ((intCast_div_two_mem_leechLattice_carrier_and_sum_sq_eq_iff a).mpr ha).1⟩
  have hx : x ∈ leechLattice.vectorsOfNorm 4 :=
    (mem_vectorsOfNorm_four_leechLattice_iff x).mpr ⟨a, ha, rfl⟩
  obtain ⟨a', ha', hga'⟩ := (mem_vectorsOfNorm_four_leechLattice_iff _).mp
    (Isometry.normShellHom leechLattice 4 g ⟨x, hx⟩).property
  rw [Isometry.coe_normShellHom_apply] at hga'
  refine ⟨a', ha', hga', fun k n hn ↦ ?_⟩
  rw [hga'] at hn
  exact_mod_cast (div_left_inj₀ (two_ne_zero' ℚ)).mp hn

/-- **The minimal vectors of the third shape form one orbit of the monomial subgroup**: a sign
change by a Golay codeword followed by a coordinate permutation carries the vector of the Golay
codeword `c` with distinguished coordinate `j` to `(-3, 1, …, 1) / 2`. -/
private theorem exists_mem_monomialSubgroup_apply_leechOddVector {c : Fin 24 → ZMod 2}
    (hc : c ∈ BinaryGolay.code) (j : Fin 24) :
    ∃ g ∈ monomialSubgroup, g (fun i ↦ (leechOddVector c j i : ℚ) / 2) =
      fun i ↦ (leechOddVector 0 0 i : ℚ) / 2 := by
  obtain ⟨σ, hσ⟩ := exists_smul_eq (AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup) j 0
  rw [Subgroup.smul_def, Equiv.Perm.smul_def] at hσ
  refine ⟨coordPermHom σ * signChangeHom (Multiplicative.ofAdd ⟨c, hc⟩),
    mul_mem (coordPermHom_mem_monomialSubgroup σ) (signChangeHom_mem_monomialSubgroup _),
    funext fun i ↦ ?_⟩
  have hi : (σ : Equiv.Perm (Fin 24)).symm i = j ↔ i = 0 := by
    rw [Equiv.symm_apply_eq, hσ]
  rw [Isometry.mul_apply, coordPermHom_apply, signChangeHom_apply]
  simp only [toAdd_ofAdd, leechOddVector_apply, hi, Pi.zero_apply, ZMod.val_zero]
  rcases (c ((σ : Equiv.Perm (Fin 24)).symm i)).eq_zero_or_eq_one with h | h
  · simp only [h, ZMod.val_zero, ↓reduceIte]
  · simp only [h, ZMod.val_one, ↓reduceIte, one_ne_zero]
    push_cast
    ring

/-- A minimal vector of the second shape is carried to one with an odd coordinate in congruence
coordinates: a coordinate permutation moves three points of its octad and one point off it onto
the tetrad `{0, 1, 2, 3}`, and Conway's isometry then halves the sum of three odd integers. -/
private theorem exists_apply_zero_eq_odd_div_two {K : Subgroup Co0}
    (hN : monomialSubgroup ≤ K) (hξ : sextetIsometry isSextet_standardSextet 0 ∈ K)
    {a : Fin 24 → ℤ} (ha : a ∈ leechOctadVectors) :
    ∃ g ∈ K, ∃ m : ℤ, Odd m ∧ g (fun i ↦ (a i : ℚ) / 2) 0 = (m : ℚ) / 2 := by
  obtain ⟨c, -, hc8, d, -, -, rfl⟩ := mem_leechOctadVectors.mp ha
  -- Three points `p₁, p₂, p₃` of the octad and a point `q` off it.
  rw [hammingNorm] at hc8
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (Finset.univ.filter fun i ↦ c i ≠ 0).card)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [hc8, Finset.card_univ, Fintype.card_fin]; norm_num :
      (Finset.univ.filter fun i ↦ c i ≠ 0).card < (Finset.univ : Finset (Fin 24)).card)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp₁ hp₂ hp₃ hq
  have hcp : ∀ {p : Fin 24}, c p ≠ 0 → c p = 1 := fun {p} hp ↦
    (c p).eq_zero_or_eq_one.resolve_left hp
  -- A Golay automorphism `σ` with `σ 0 = q` and `σ i = pᵢ` for `i = 1, 2, 3`.
  have hinj : Function.Injective ![q, p₁, p₂, p₃] := by
    have hq₁ : q ≠ p₁ := fun h ↦ hp₁ (h ▸ hq)
    have hq₂ : q ≠ p₂ := fun h ↦ hp₂ (h ▸ hq)
    have hq₃ : q ≠ p₃ := fun h ↦ hp₃ (h ▸ hq)
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all
  have : IsMultiplyPretransitive (AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup)
      (Fin 24) 4 := isMultiplyPretransitive_of_le (n := 5) (by norm_num) (by simp)
  obtain ⟨σ, hσ⟩ := exists_smul_eq (AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup)
    (⟨![0, 1, 2, 3], by decide⟩ : Fin 4 ↪ Fin 24) ⟨![q, p₁, p₂, p₃], hinj⟩
  have hσi : ∀ i : Fin 4, (σ : Equiv.Perm (Fin 24)) (![0, 1, 2, 3] i) = ![q, p₁, p₂, p₃] i := by
    intro i
    have h := DFunLike.congr_fun hσ i
    rwa [smul_apply, Subgroup.smul_def, Equiv.Perm.smul_def] at h
  have h0 : (σ : Equiv.Perm (Fin 24)) 0 = q := hσi 0
  have h1 : (σ : Equiv.Perm (Fin 24)) 1 = p₁ := hσi 1
  have h2 : (σ : Equiv.Perm (Fin 24)) 2 = p₂ := hσi 2
  have h3 : (σ : Equiv.Perm (Fin 24)) 3 = p₃ := hσi 3
  refine ⟨_, K.mul_mem hξ (hN (coordPermHom_mem_monomialSubgroup σ⁻¹)),
    (1 - 2 * (d p₁).val) + (1 - 2 * (d p₂).val) + (1 - 2 * (d p₃).val),
    ⟨1 - (d p₁).val - (d p₂).val - (d p₃).val, by ring⟩, ?_⟩
  rw [sextetIsometry_mul_coordPermHom_inv_apply_zero, h0, h1, h2, h3]
  simp only [leechOctadVector_apply, hq, hcp hp₁, hcp hp₂, hcp hp₃, ZMod.val_zero, ZMod.val_one]
  push_cast
  ring

/-- A minimal vector of the first shape is carried to one with the coordinate `±2` in congruence
coordinates: a coordinate permutation moves its two nonzero coordinates to `0` and `4`, which lie
in different tetrads of the standard sextet, and Conway's isometry then halves the coordinate at
`0`. -/
private theorem exists_apply_zero_eq_units {K : Subgroup Co0}
    (hN : monomialSubgroup ≤ K) (hξ : sextetIsometry isSextet_standardSextet 0 ∈ K)
    {a : Fin 24 → ℤ} (ha : a ∈ leechPairVectors) :
    ∃ g ∈ K, ∃ s : ℤˣ, g (fun i ↦ (a i : ℚ) / 2) 0 = ((2 * (s : ℤ) : ℤ) : ℚ) / 2 := by
  obtain ⟨i, j, hij, s, t, rfl⟩ := mem_leechPairVectors.mp ha
  -- A Golay automorphism `σ` with `σ 0 = i` and `σ 4 = j`.
  have : IsMultiplyPretransitive (AdditiveCode.permutationAut BinaryGolay.code.toAddSubgroup)
      (Fin 24) 2 := isMultiplyPretransitive_of_le (n := 5) (by norm_num) (by simp)
  obtain ⟨σ, hσ0, hσ4⟩ := is_two_pretransitive_iff.mp this
    (show (0 : Fin 24) ≠ 4 by decide) hij.ne
  rw [Subgroup.smul_def, Equiv.Perm.smul_def] at hσ0 hσ4
  have hne : ∀ k : Fin 24, k ≠ 0 → k ≠ 4 →
      (σ : Equiv.Perm (Fin 24)) k ≠ i ∧ (σ : Equiv.Perm (Fin 24)) k ≠ j := fun k hk0 hk4 ↦
    ⟨fun h ↦ hk0 ((σ : Equiv.Perm (Fin 24)).injective (h.trans hσ0.symm)),
      fun h ↦ hk4 ((σ : Equiv.Perm (Fin 24)).injective (h.trans hσ4.symm))⟩
  refine ⟨_, K.mul_mem hξ (hN (coordPermHom_mem_monomialSubgroup σ⁻¹)), -s, ?_⟩
  rw [sextetIsometry_mul_coordPermHom_inv_apply_zero, hσ0]
  simp only [leechPairVector_apply, ↓reduceIte, (hne 1 (by decide) (by decide)).1,
    (hne 1 (by decide) (by decide)).2, (hne 2 (by decide) (by decide)).1,
    (hne 2 (by decide) (by decide)).2, (hne 3 (by decide) (by decide)).1,
    (hne 3 (by decide) (by decide)).2, Units.val_neg]
  push_cast
  ring

/-! ### Transitivity on the minimal vectors -/

variable {K : Subgroup Co0}

/-- A minimal vector of the second shape lies in the orbit of `(-3, 1, …, 1) / 2` under any
subgroup containing the monomial subgroup and Conway's isometry. -/
private theorem exists_mem_apply_eq_of_mem_leechOctadVectors
    (hN : monomialSubgroup ≤ K) (hξ : sextetIsometry isSextet_standardSextet 0 ∈ K)
    {a : Fin 24 → ℤ} (ha : a ∈ leechOctadVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = fun i ↦ (leechOddVector 0 0 i : ℚ) / 2 := by
  obtain ⟨g₁, hg₁, m, hm, hg₁m⟩ := exists_apply_zero_eq_odd_div_two hN hξ ha
  obtain ⟨a', ha', hga', ha'k⟩ := exists_apply_intCast_div_two_eq g₁ (Or.inl (Or.inr ha))
  obtain ⟨c, hc, j, rfl⟩ := mem_leechOddVectors.mp
    (mem_leechOddVectors_of_odd ha' (ha'k 0 m hg₁m ▸ hm))
  obtain ⟨g₂, hg₂, hg₂v⟩ := exists_mem_monomialSubgroup_apply_leechOddVector hc j
  exact ⟨g₂ * g₁, K.mul_mem (hN hg₂) hg₁, by rw [Isometry.mul_apply, hga', hg₂v]⟩

/-- Every minimal vector of the Leech lattice, in congruence coordinates, lies in the orbit of
`(-3, 1, …, 1) / 2` under any subgroup of `Co₀` containing the monomial subgroup and Conway's
isometry of the standard sextet. -/
private theorem exists_mem_apply_eq_leechOddVector
    (hN : monomialSubgroup ≤ K) (hξ : sextetIsometry isSextet_standardSextet 0 ∈ K)
    {a : Fin 24 → ℤ} (ha : a ∈ leechPairVectors ∪ leechOctadVectors ∪ leechOddVectors) :
    ∃ g ∈ K, g (fun i ↦ (a i : ℚ) / 2) = fun i ↦ (leechOddVector 0 0 i : ℚ) / 2 := by
  rcases ha with (hpair | hoct) | hodd
  · -- Conway's isometry carries the first shape to the second.
    obtain ⟨g₁, hg₁, s, hg₁s⟩ := exists_apply_zero_eq_units hN hξ hpair
    obtain ⟨a', ha', hga', ha'k⟩ := exists_apply_intCast_div_two_eq g₁ (Or.inl (Or.inl hpair))
    have ha'0 := ha'k 0 _ hg₁s
    have hoct' : a' ∈ leechOctadVectors := by
      refine mem_leechOctadVectors_of_even_of_not_four_dvd ha' (k := 0)
        (ha'0 ▸ even_two_mul _) fun h4 ↦ ?_
      rw [ha'0] at h4
      rcases Int.units_eq_one_or s with rfl | rfl <;> revert h4 <;> decide
    obtain ⟨g₂, hg₂, hg₂v⟩ := exists_mem_apply_eq_of_mem_leechOctadVectors hN hξ hoct'
    exact ⟨g₂ * g₁, K.mul_mem hg₂ hg₁, by rw [Isometry.mul_apply, hga', hg₂v]⟩
  · exact exists_mem_apply_eq_of_mem_leechOctadVectors hN hξ hoct
  · obtain ⟨c, hc, j, rfl⟩ := mem_leechOddVectors.mp hodd
    obtain ⟨g, hg, hgv⟩ := exists_mem_monomialSubgroup_apply_leechOddVector hc j
    exact ⟨g, hN hg, hgv⟩

/-- **The monomial subgroup and Conway's isometry act transitively on the minimal vectors of the
Leech lattice**: any subgroup `K` of `Co₀` containing the monomial subgroup `2¹² : M₂₄` and
Conway's isometry of the standard sextet carries any vector of norm `4` to any other. -/
theorem exists_mem_apply_eq_of_mem_vectorsOfNorm_four
    (hN : monomialSubgroup ≤ K) (hξ : sextetIsometry isSextet_standardSextet 0 ∈ K)
    {x y : leechLattice} (hx : x ∈ leechLattice.vectorsOfNorm 4)
    (hy : y ∈ leechLattice.vectorsOfNorm 4) :
    ∃ g ∈ K, g (x : Fin 24 → ℚ) = y := by
  obtain ⟨a, ha, hxa⟩ := (mem_vectorsOfNorm_four_leechLattice_iff x).mp hx
  obtain ⟨a', ha', hya⟩ := (mem_vectorsOfNorm_four_leechLattice_iff y).mp hy
  obtain ⟨g, hg, hgv⟩ := exists_mem_apply_eq_leechOddVector hN hξ ha
  obtain ⟨g', hg', hgv'⟩ := exists_mem_apply_eq_leechOddVector hN hξ ha'
  refine ⟨g'⁻¹ * g, K.mul_mem (K.inv_mem hg') hg, ?_⟩
  rw [Isometry.mul_apply, hxa, hgv, ← hgv', ← hya, Isometry.inv_apply, Isometry.symm_apply_apply]

/-- **`Co₀` is transitive on the minimal vectors of the Leech lattice**: any vector of norm `4`
is carried to any other by an isometry of the lattice. -/
theorem exists_apply_eq_of_mem_vectorsOfNorm_four {x y : leechLattice}
    (hx : x ∈ leechLattice.vectorsOfNorm 4) (hy : y ∈ leechLattice.vectorsOfNorm 4) :
    ∃ g : Co0, g (x : Fin 24 → ℚ) = y := by
  obtain ⟨g, -, hg⟩ := exists_mem_apply_eq_of_mem_vectorsOfNorm_four (K := ⊤) le_top
    (Subgroup.mem_top _) hx hy
  exact ⟨g, hg⟩

/-- **`Co₀` is transitive on the minimal vectors of the Leech lattice**, in terms of its
permutation representation `Isometry.normShellHom` on the vectors of norm `4`. -/
theorem exists_normShellHom_apply_eq (x y : leechLattice.vectorsOfNorm 4) :
    ∃ g : Co0, Isometry.normShellHom leechLattice 4 g x = y := by
  obtain ⟨g, hg⟩ := exists_apply_eq_of_mem_vectorsOfNorm_four x.property y.property
  exact ⟨g, Subtype.ext (Subtype.ext ((Isometry.coe_normShellHom_apply g 4 x).trans hg))⟩

end Co0

/-! ### The first Conway group on minimal pairs and on classes of type 2 -/

namespace Co1

/-- **`Co₁` is transitive on the `98280` antipodal pairs of minimal vectors** of the Leech
lattice. -/
instance instIsPretransitiveAntipodalPairs :
    IsPretransitive Co1 (leechLattice.antipodalPairs 4) where
  exists_smul_eq p q := by
    obtain ⟨x, hx, hp⟩ := mem_antipodalPairs.mp p.property
    obtain ⟨y, hy, hq⟩ := mem_antipodalPairs.mp q.property
    obtain ⟨g, hg⟩ := Co0.exists_apply_eq_of_mem_vectorsOfNorm_four hx hy
    have hgx : g.carrierEquiv x = y := Subtype.ext ((g.coe_carrierEquiv_apply x).trans hg)
    refine ⟨(g : Co1), Subtype.ext ?_⟩
    rw [Co1.mk_smul, Isometry.coe_antipodalPairsHom_apply, ← hp, ← hq, Sym2.map_mk, map_neg, hgx]

/-- **The stabilizer of a minimal pair has index `98280` in `Co₁`.** -/
theorem index_stabilizer_antipodalPairs (p : leechLattice.antipodalPairs 4) :
    (stabilizer Co1 p).index = 98280 := by
  rw [index_stabilizer_of_transitive, Nat.card_coe_set_eq,
    ncard_antipodalPairs_four_leechLattice]

/-- **The orbit–stabilizer formula for `Co₁` on minimal pairs**: the order of `Co₁` is `98280`
times the order of the stabilizer of a minimal pair. -/
theorem natCard_eq_mul_natCard_stabilizer_antipodalPairs (p : leechLattice.antipodalPairs 4) :
    Nat.card Co1 = 98280 * Nat.card (stabilizer Co1 p) := by
  rw [← index_stabilizer_antipodalPairs p, Subgroup.index_mul_card]

/-- **`Co₁` is transitive on the classes of type 2 in `Λ / 2Λ`**, the classes of the minimal
vectors of the Leech lattice. -/
theorem exists_smul_eq_of_mem_normClassesModTwo_four {c c' : QuotSMulTop (2 : ℤ) leechLattice}
    (hc : c ∈ leechLattice.normClassesModTwo 4) (hc' : c' ∈ leechLattice.normClassesModTwo 4) :
    ∃ g : Co1, g • c = c' := by
  obtain ⟨p, hp⟩ := leechAntipodalPairsEquivModTwo.surjective ⟨c, hc⟩
  obtain ⟨p', hp'⟩ := leechAntipodalPairsEquivModTwo.surjective ⟨c', hc'⟩
  have hpc : (leechAntipodalPairsEquivModTwo p : QuotSMulTop (2 : ℤ) leechLattice) = c :=
    congrArg Subtype.val hp
  have hpc' : (leechAntipodalPairsEquivModTwo p' : QuotSMulTop (2 : ℤ) leechLattice) = c' :=
    congrArg Subtype.val hp'
  obtain ⟨g, rfl⟩ := exists_smul_eq Co1 p p'
  exact ⟨g, by rw [← hpc, ← hpc', Co1.coe_leechAntipodalPairsEquivModTwo_smul]⟩

/-- **The stabilizer of a class of type 2 in `Λ / 2Λ` has index `98280` in `Co₁`.** -/
theorem index_stabilizer_of_mem_normClassesModTwo_four {c : QuotSMulTop (2 : ℤ) leechLattice}
    (hc : c ∈ leechLattice.normClassesModTwo 4) : (stabilizer Co1 c).index = 98280 := by
  obtain ⟨p, hp⟩ := leechAntipodalPairsEquivModTwo.surjective ⟨c, hc⟩
  have hpc : (leechAntipodalPairsEquivModTwo p : QuotSMulTop (2 : ℤ) leechLattice) = c :=
    congrArg Subtype.val hp
  rw [← hpc, Co1.stabilizer_leechAntipodalPairsEquivModTwo,
    index_stabilizer_antipodalPairs]

end Co1

end TauCeti.Sporadic
