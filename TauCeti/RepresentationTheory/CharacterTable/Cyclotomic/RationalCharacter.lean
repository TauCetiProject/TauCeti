/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.GroupTheory.Division
public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.GaloisConj
import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.FieldOfValues

/-!
# Rational characters and divisions

Let `G` be a finite group and `k` an algebraically closed field of characteristic zero. The
**rational character** of a Galois orbit of irreducible characters is the sum of the characters in
the orbit. It is integer-valued, and it is constant on the divisions of `G`: its values at `g` and
at `g ^ n` agree when `n` is prime to the order of `g`.

This file proves that the rational characters are a `ℚ`-basis of the `ℚ`-valued functions on `G`
that are constant on divisions. Hence `G` has as many Galois orbits of irreducible characters as
divisions, and the *rational character table*, with rows the orbits and columns the divisions, is
a square integer matrix with linearly independent rows. The irreducible rational representations
of `G` have characters that are positive multiples of the rational characters, the multiples being
Schur indices.

The functions here take values in `ℚ`. For functions with values in `k` the same statement holds
with coefficients in `k` (`TauCeti.existsUnique_eq_sum_mul_rationalCharacter`), but not with
rational ones: on the trivial group, a constant function with irrational value is no rational
multiple of the trivial character.

## Main definitions

* `TauCeti.rationalCharacter`: the sum of the irreducible characters in a Galois orbit.
* `TauCeti.rationalCharacterTable`: the values of the rational characters on the divisions, as an
  integer matrix.
* `TauCeti.basisRationalCharacter`: the rows of that table, as a `ℚ`-basis of the functions
  `Division G → ℚ`.

## Main results

* `TauCeti.exists_int_eq_rationalCharacter`: a rational character is integer-valued.
* `TauCeti.rationalCharacter_eq_of_divisionSetoid`: a rational character is constant on divisions.
* `TauCeti.linearIndependent_rationalCharacter`: the rational characters are linearly independent
  over `k`.
* `TauCeti.existsUnique_eq_sum_mul_rationalCharacter`: every `k`-valued function on `G` constant on
  divisions is a unique `k`-combination of the rational characters.
* `TauCeti.natCard_quotient_galoisConjSetoid_eq_natCard_division`: **there are as many Galois
  orbits of irreducible characters as divisions**.
* `TauCeti.existsUnique_eq_sum_rationalCharacter`: every `ℚ`-valued function on `G` constant on
  divisions is a unique `ℚ`-combination of the rational characters.

## Implementation notes

The equality of the two numbers is usually deduced from Brauer's permutation lemma and Burnside's
orbit count. Here it comes out of the basis statement over `k`: the coefficients of a function
constant on divisions in the basis of irreducible characters are constant on Galois orbits, by
uniqueness of the expansion.

## References

* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Theorem 6.32 and Chapter 9.
* J.-P. Serre, *Linear Representations of Finite Groups* (1977), §§12.4 and 13.1.
-/

public section

open Module

namespace TauCeti

variable {k G : Type*} [Field k] [Group G]

/-- **The rational character of a Galois orbit** `o` of irreducible characters: the sum of the
characters in `o`. -/
noncomputable def rationalCharacter (o : Quotient (galoisConjSetoid k G)) (g : G) : k :=
  ∑ᶠ (χ : irreducibleCharacters k G) (_ : (⟦χ⟧ : Quotient (galoisConjSetoid k G)) = o),
    (χ : G → k) g

/-- Unfolds `TauCeti.rationalCharacter`. -/
theorem rationalCharacter_def (o : Quotient (galoisConjSetoid k G)) (g : G) :
    rationalCharacter o g =
      ∑ᶠ (χ : irreducibleCharacters k G) (_ : (⟦χ⟧ : Quotient (galoisConjSetoid k G)) = o),
        (χ : G → k) g :=
  (rfl)

/-- The rational character of an orbit as a `Finset` sum. -/
theorem rationalCharacter_eq_sum [Fintype (irreducibleCharacters k G)]
    [DecidableEq (Quotient (galoisConjSetoid k G))] (o : Quotient (galoisConjSetoid k G)) (g : G) :
    rationalCharacter o g =
      ∑ χ : irreducibleCharacters k G with ⟦χ⟧ = o, (χ : G → k) g :=
  finsum_cond_eq_sum_of_cond_iff _ (by simp)

variable [Finite G] [IsAlgClosed k] [CharZero k]

section Values

/-- A rational character is unchanged by the power maps of exponent prime to the exponent of the
group: they permute the characters in each orbit. -/
theorem rationalCharacter_pow (o : Quotient (galoisConjSetoid k G)) {n : ℕ}
    (hn : n.Coprime (Monoid.exponent G)) (g : G) :
    rationalCharacter o (g ^ n) = rationalCharacter o g := by
  classical
  have := Fintype.ofFinite (irreducibleCharacters k G)
  simp only [rationalCharacter_eq_sum, Finset.sum_filter]
  refine Fintype.sum_equiv (powEquivIrreducibleCharacters hn) _ _ fun χ ↦ ?_
  rw [powEquivIrreducibleCharacters_apply,
    Quotient.sound (galoisConjSetoid_powEquivIrreducibleCharacters hn χ)]

omit [IsAlgClosed k] in
/-- A rational character is a virtual character. -/
theorem rationalCharacter_mem_virtualCharacters (o : Quotient (galoisConjSetoid k G)) :
    rationalCharacter o ∈ virtualCharacters k G := by
  classical
  have := Fintype.ofFinite (irreducibleCharacters k G)
  have h : rationalCharacter o =
      ∑ χ : irreducibleCharacters k G with ⟦χ⟧ = o, (χ : G → k) :=
    funext fun g ↦ by rw [rationalCharacter_eq_sum, Finset.sum_apply]
  exact h ▸ sum_mem fun χ _ ↦ irreducibleCharacters_subset_virtualCharacters χ.property

/-- **A rational character is integer-valued.** -/
theorem exists_int_eq_rationalCharacter (o : Quotient (galoisConjSetoid k G)) (g : G) :
    ∃ z : ℤ, rationalCharacter o g = z :=
  exists_int_eq_of_forall_apply_pow_eq (rationalCharacter_mem_virtualCharacters o)
    (fun _ hj ↦ rationalCharacter_pow o (hj.coprime_dvd_right Group.exponent_dvd_nat_card)) g

/-- **A rational character is constant on divisions.** -/
theorem rationalCharacter_eq_of_divisionSetoid (o : Quotient (galoisConjSetoid k G)) {x y : G}
    (h : divisionSetoid G x y) : rationalCharacter o x = rationalCharacter o y := by
  obtain ⟨n, hn, hxy⟩ :=
    (divisionSetoid_iff_exists_coprime_exponent Monoid.exponent_ne_zero_of_finite).1 h
  rw [← rationalCharacter_pow o hn x]
  exact ClassFunction.eq_of_isConj
    ⟨_, virtualCharacters_le_classFunction (rationalCharacter_mem_virtualCharacters o)⟩ hxy

variable (k G) in
/-- **The rational character table** of a finite group: the integer matrix whose rows are the
Galois orbits of irreducible characters, whose columns are the divisions, and whose entries are the
values of the rational characters. -/
noncomputable def rationalCharacterTable :
    Matrix (Quotient (galoisConjSetoid k G)) (Division G) ℤ :=
  fun o d ↦ (exists_int_eq_rationalCharacter o d.out).choose

/-- The entry of the rational character table at the orbit `o` and the division of `g` is the value
at `g` of the rational character of `o`. -/
@[simp]
theorem intCast_rationalCharacterTable (o : Quotient (galoisConjSetoid k G)) (g : G) :
    (rationalCharacterTable k G o ⟦g⟧ : k) = rationalCharacter o g := by
  rw [rationalCharacterTable, ← (exists_int_eq_rationalCharacter o _).choose_spec]
  exact rationalCharacter_eq_of_divisionSetoid o (Quotient.mk_out g)

end Values

section Basis

omit [Finite G] [IsAlgClosed k] [CharZero k] in
/-- A combination of rational characters is the combination of the irreducible characters in which
each of them has the coefficient of its orbit. -/
private theorem sum_mul_rationalCharacter [Fintype (irreducibleCharacters k G)]
    [Fintype (Quotient (galoisConjSetoid k G))] (c : Quotient (galoisConjSetoid k G) → k) (g : G) :
    ∑ o, c o * rationalCharacter o g =
      ∑ χ : irreducibleCharacters k G, c ⟦χ⟧ * (χ : G → k) g := by
  classical
  rw [← Finset.sum_fiberwise (g := fun χ : irreducibleCharacters k G ↦
    (⟦χ⟧ : Quotient (galoisConjSetoid k G)))]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [rationalCharacter_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun χ hχ ↦ by rw [(Finset.mem_filter.1 hχ).2]

/-- **The rational characters are linearly independent** over the coefficient field. -/
theorem linearIndependent_rationalCharacter :
    LinearIndependent k (rationalCharacter : Quotient (galoisConjSetoid k G) → G → k) := by
  have := Fintype.ofFinite (irreducibleCharacters k G)
  have := Fintype.ofFinite (Quotient (galoisConjSetoid k G))
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have hli : LinearIndependent k ((↑) : irreducibleCharacters k G → G → k) :=
    linearIndependent_irreducibleCharacter.linearIndepOn_id' range_irreducibleCharacter
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc o
  obtain ⟨χ, rfl⟩ := Quotient.exists_rep o
  have h : ∑ χ : irreducibleCharacters k G, c ⟦χ⟧ • (χ : G → k) = 0 := by
    funext g
    have hg := congrFun hc g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hg ⊢
    exact (sum_mul_rationalCharacter c g).symm.trans hg
  exact hli (fun χ ↦ c ⟦χ⟧) h χ

/-- **Expansion in rational characters over the coefficient field**: every `k`-valued function on
the finite group `G` that is constant on divisions is a unique `k`-combination of the rational
characters. For `ℚ`-valued functions the coefficients are rational, see
`TauCeti.existsUnique_eq_sum_rationalCharacter`. -/
theorem existsUnique_eq_sum_mul_rationalCharacter {f : G → k}
    (hf : ∀ x y : G, divisionSetoid G x y → f x = f y) :
    ∃! c : Quotient (galoisConjSetoid k G) → k,
      ∀ g : G, f g = ∑ᶠ o : Quotient (galoisConjSetoid k G), c o * rationalCharacter o g := by
  have := Fintype.ofFinite (Quotient (galoisConjSetoid k G))
  simp only [finsum_eq_sum_of_fintype]
  -- Uniqueness is the linear independence of the rational characters.
  refine existsUnique_of_exists_of_unique ?_ fun c c' hc hc' ↦ funext <|
    Fintype.linearIndependent_iffₛ.1 linearIndependent_rationalCharacter c c' <| funext fun g ↦ by
      simpa using (hc g).symm.trans (hc' g)
  have := Fintype.ofFinite (irreducibleCharacters k G)
  have : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  -- Expand `f` in the irreducible characters.
  obtain ⟨a, ha⟩ : ∃ a : irreducibleCharacters k G → k,
      ∀ g, f g = ∑ χ : irreducibleCharacters k G, a χ * (χ : G → k) g := by
    let b := (basisIrreducibleCharacter k G).reindex (finEquivIrreducibleCharacters k G)
    let F : ClassFunction k G := ⟨f, ClassFunction.mem_iff.2 fun g h ↦
      hf _ _ (isConj_iff.2 ⟨h, rfl⟩ : IsConj g _).symm.divisionSetoid⟩
    have hb (χ : irreducibleCharacters k G) (g : G) : (b χ).val g = (χ : G → k) g := by
      rw [Basis.reindex_apply, basisIrreducibleCharacter_apply,
        ← coe_finEquivIrreducibleCharacters_apply, Equiv.apply_symm_apply]
    refine ⟨b.repr F, fun g ↦ ?_⟩
    have h := congrFun (congrArg Subtype.val (b.sum_repr F)) g
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hb] at h
    exact h.symm
  -- The coefficients are constant on orbits, since the expansion is unique.
  have hac (χ ψ : irreducibleCharacters k G) (h : galoisConjSetoid k G χ ψ) : a χ = a ψ := by
    obtain ⟨n, hn, h⟩ := galoisConjSetoid_iff.1 h
    obtain rfl : powEquivIrreducibleCharacters hn χ = ψ :=
      Subtype.ext <| funext fun g ↦ by rw [powEquivIrreducibleCharacters_apply, h]
    have hsum : ∑ χ, a χ • (χ : G → k) =
        ∑ χ, a ((powEquivIrreducibleCharacters hn).symm χ) • (χ : G → k) := by
      funext g
      have hg := hf g (g ^ n) (divisionSetoid_pow g
        (hn.coprime_dvd_right (Monoid.order_dvd_exponent g)))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← ha, hg, ha]
      exact Fintype.sum_equiv (powEquivIrreducibleCharacters hn) _ _ fun χ ↦ by simp
    have hli : LinearIndependent k ((↑) : irreducibleCharacters k G → G → k) :=
      linearIndependent_irreducibleCharacter.linearIndepOn_id' range_irreducibleCharacter
    have := Fintype.linearIndependent_iffₛ.1 hli _ _ hsum (powEquivIrreducibleCharacters hn χ)
    simpa using this.symm
  exact ⟨Quotient.lift a hac, fun g ↦ by rw [ha, sum_mul_rationalCharacter]; rfl⟩

/-- The rows of the rational character table, read in the coefficient field, are a basis of the
functions on the divisions. -/
private theorem exists_basis_rationalCharacterTable :
    ∃ b : Basis (Quotient (galoisConjSetoid k G)) k (Division G → k),
      ∀ o d, b o d = rationalCharacterTable k G o d := by
  have := Fintype.ofFinite (Quotient (galoisConjSetoid k G))
  let v (o : Quotient (galoisConjSetoid k G)) (d : Division G) : k := rationalCharacterTable k G o d
  have hli : LinearIndependent k v := by
    refine LinearIndependent.of_comp (LinearMap.funLeft k k (Quotient.mk (divisionSetoid G))) ?_
    convert linearIndependent_rationalCharacter (k := k) (G := G) using 1
    ext o g
    simp [v, LinearMap.funLeft_apply]
  refine ⟨Basis.mk hli fun F _ ↦ ?_, fun o d ↦ by simp [v]⟩
  obtain ⟨c, hc⟩ := (existsUnique_eq_sum_mul_rationalCharacter (f := fun g ↦ F ⟦g⟧)
    fun x y h ↦ congrArg F (Quotient.sound h)).exists
  refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, funext <| Quotient.ind fun g ↦ ?_⟩
  simp [v, hc, finsum_eq_sum_of_fintype]

variable (k G) in
/-- **A finite group has as many Galois orbits of irreducible characters as divisions**, over an
algebraically closed field of characteristic zero. -/
theorem natCard_quotient_galoisConjSetoid_eq_natCard_division :
    Nat.card (Quotient (galoisConjSetoid k G)) = Nat.card (Division G) := by
  have := Fintype.ofFinite (Division G)
  obtain ⟨b, -⟩ := exists_basis_rationalCharacterTable (k := k) (G := G)
  exact Nat.card_congr (b.indexEquiv (Pi.basisFun k (Division G)))

/-- The rows of the rational character table are a `ℚ`-basis of the `ℚ`-valued functions on the
divisions: they are linearly independent, since they are so over `k`, and there are enough of
them. -/
private theorem exists_ratBasis_rationalCharacterTable :
    ∃ b : Basis (Quotient (galoisConjSetoid k G)) ℚ (Division G → ℚ),
      ∀ o d, b o d = rationalCharacterTable k G o d := by
  have := Fintype.ofFinite (Quotient (galoisConjSetoid k G))
  have := Fintype.ofFinite (Division G)
  obtain ⟨b, hb⟩ := exists_basis_rationalCharacterTable (k := k) (G := G)
  let v (o : Quotient (galoisConjSetoid k G)) (d : Division G) : ℚ := rationalCharacterTable k G o d
  have hli : LinearIndependent ℚ v := by
    refine LinearIndependent.of_comp ((Algebra.linearMap ℚ k).compLeft (Division G)) ?_
    convert b.linearIndependent.restrict_scalars (R := ℚ)
      (smul_left_injective ℚ (one_ne_zero (α := k))) using 1
    ext o d
    simp [v, hb]
  have hcard : Fintype.card (Quotient (galoisConjSetoid k G)) = finrank ℚ (Division G → ℚ) := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
      natCard_quotient_galoisConjSetoid_eq_natCard_division]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' v hli hcard, fun o d ↦ by simp [v]⟩

variable (k G) in
/-- **The rational characters as a basis**: the rows of the rational character table are a `ℚ`-basis
of the `ℚ`-valued functions on the divisions of a finite group. In particular this table is
invertible over `ℚ`. -/
noncomputable def basisRationalCharacter :
    Basis (Quotient (galoisConjSetoid k G)) ℚ (Division G → ℚ) :=
  exists_ratBasis_rationalCharacterTable.choose

/-- The members of `TauCeti.basisRationalCharacter` are the rows of the rational character
table. -/
@[simp]
theorem basisRationalCharacter_apply (o : Quotient (galoisConjSetoid k G)) (d : Division G) :
    basisRationalCharacter k G o d = rationalCharacterTable k G o d :=
  exists_ratBasis_rationalCharacterTable.choose_spec o d

/-- **The rational characters are a basis of the functions constant on divisions**: every
`ℚ`-valued function on the finite group `G` that is constant on divisions is a unique
`ℚ`-combination of the rational characters. -/
theorem existsUnique_eq_sum_rationalCharacter {f : G → ℚ}
    (hf : ∀ x y : G, divisionSetoid G x y → f x = f y) :
    ∃! c : Quotient (galoisConjSetoid k G) → ℚ,
      ∀ g : G, (f g : k) =
        ∑ᶠ o : Quotient (galoisConjSetoid k G), (c o : k) * rationalCharacter o g := by
  have := Fintype.ofFinite (Quotient (galoisConjSetoid k G))
  -- The condition on `c` says that `c` is the coordinate vector of `f` in the basis.
  have key (c : Quotient (galoisConjSetoid k G) → ℚ) :
      (∀ g : G, (f g : k) =
        ∑ᶠ o : Quotient (galoisConjSetoid k G), (c o : k) * rationalCharacter o g) ↔
      (basisRationalCharacter k G).equivFun.symm c = Quotient.lift f hf := by
    rw [Basis.equivFun_symm_apply, funext_iff, Quotient.forall]
    refine forall_congr' fun g ↦ ?_
    rw [finsum_eq_sum_of_fintype, eq_comm, ← (Rat.cast_injective (α := k)).eq_iff]
    simp [Finset.sum_apply]
  simp only [key, LinearEquiv.symm_apply_eq]
  exact existsUnique_eq

end Basis

end TauCeti
