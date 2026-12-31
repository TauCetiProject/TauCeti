/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.LinearAlgebra.GeneralLinearGroup.BorelOrSpecialLinear
public import TauCeti.LinearAlgebra.GeneralLinearGroup.NonsplitCartan
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Semisimple

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Algebra.Subalgebra.Normalizer
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.LinearAlgebra.End.Centralizer.Orbit
import TauCeti.LinearAlgebra.GeneralLinearGroup.Center
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Pole
import TauCeti.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.Projectivization.Cardinality

/-!
# Subgroups of `GL₂` of order prime to the characteristic

Let `V` be a plane over `𝔽ₚ` and `H` a subgroup of `GL(V)` of order prime to `p`. Serre's
Proposition 16 says that one of the following holds for the image of `H` in `PGL(V)`.

* It is cyclic, and `H` lies in a Cartan subgroup.
* It is dihedral, and `H` lies in the normalizer of a Cartan subgroup, but not in the Cartan
  subgroup itself.
* It is *exceptional*: isomorphic to `A₄`, `S₄` or `A₅`.

This file proves a weaker trichotomy, for a plane `V` over any field `k` and a subgroup `H` of
`GL(V)` whose image in `PGL(V) = GL(V) / k*` is finite of order nonzero in `k`.

* `H` preserves a pair of distinct lines, so it lies in the normalizer of a split Cartan subgroup.
* `H` lies in the normalizer of a nonsplit Cartan subgroup.
* The image of `H` in `PGL(V)` has the order `12`, `24` or `60` of an exceptional group, and its
  elements have order at most `3`, `4` or `5` respectively.

It is weaker in two ways: it does not separate the cyclic case, where `H` lies in the Cartan
subgroup, from the dihedral one, and it does not identify the image in the third case with `A₄`,
`S₄` or `A₅` up to isomorphism.

The bounds on the orders of the elements are what one uses to exclude the third case: a subgroup
with an element of projective order at least `6` lies in the normalizer of a Cartan subgroup. When
`k` has `q` elements and characteristic other than `5`, order `60` moreover forces `q ≡ ±1 mod 5`.

Together with Serre's Proposition 15
(`Subgroup.range_toGeneralLinearGroup_le_or_exists_stable_line_of_dvd_natCard`) this restricts the
subgroups of `GL₂(𝔽ₚ)`: each of them contains `SL₂(𝔽ₚ)`, preserves a line, lies in the normalizer of
a Cartan subgroup, or has projective image of one of the three exceptional orders.

## The proof

Embed `PGL(V)` in `PGL₂(K)`, for `K` an algebraic closure of `k`, and let the image of `H` act on
the projective line over `K`. By the count of poles
(`Matrix.ProjGenLinGroup.exists_forall_smul_fixedBy_eq_or_natCard_eq`) either the image has one of
the three exceptional orders, or it preserves the pair of points fixed by the class of some
nonscalar `g ∈ H`. In the second case, for `h ∈ H`, the matrices of `g` and `h g h⁻¹` over `K` fix
the same two points, so they commute, and hence `g` commutes with `h g h⁻¹` already in `GL(V)`.

This descends the pair to `k`. As `g` commutes with its conjugates, `H` permutes the eigenlines of
`g` in `V`, and it normalizes the centralizer of `g` in `End(V)`. A power of `g` prime to the
characteristic is scalar, so `g` is semisimple, and it has either exactly two eigenlines over `k`,
which `H` permutes, or none, in which case its centralizer is a nonsplit Cartan subalgebra.

## Main results

All declarations are in the namespace `Subgroup`.

* `exists_stable_pair_or_exists_isNonsplitCartan_le_normalizer_of_forall_commute_conj`: a group
  containing a nonscalar semisimple element which commutes with its conjugates lies in the
  normalizer of a Cartan subgroup.
* `exists_stable_pair_or_exists_isNonsplitCartan_le_normalizer_or_natCard_map_mk_center_eq`: the
  weak form of Serre's Proposition 16 described above.
* `exists_stable_pair_or_exists_isNonsplitCartan_le_normalizer_of_five_lt_orderOf`: an element of
  projective order greater than five rules out the exceptional orders.
* `dvd_natCard_sub_one_or_dvd_natCard_add_one_of_dvd_natCard_map_mk_center`: over a finite field
  with `q` elements, a prime other than the characteristic which divides the order of the projective
  image divides `q - 1` or `q + 1`. For the order `60` and the prime `5` this is `q ≡ ±1 mod 5`.
* `range_toGeneralLinearGroup_le_or_exists_stable_line_or_pair_or_le_normalizer_or_natCard_eq`: the
  resulting alternatives for an arbitrary subgroup of `GL₂(𝔽ₚ)`.
* `range_toGeneralLinearGroup_le_or_exists_stable_line_or_pair_or_le_normalizer_of_five_lt_orderOf`:
  the same for a subgroup with an element of projective order greater than five.

## References

* J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), §2.5, Proposition 16, p. 281.
* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner, 1901,
  §§255–256.
-/

public section

open Module LinearMap LinearMap.GeneralLinearGroup

open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise

namespace Subgroup

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (H : Subgroup (GeneralLinearGroup k V))

/-! ### Descent of the stable pair to the ground field -/

/-- **A group containing a nonscalar semisimple element which commutes with its conjugates lies in
the normalizer of a Cartan subgroup.** Let `g` be a nonscalar semisimple automorphism of a plane,
commuting with `h * g * h⁻¹` for every `h` in a subgroup `H` of `GL(V)`. Then `H` preserves a pair
of distinct lines or normalizes a nonsplit Cartan subgroup. -/
theorem exists_stable_pair_or_exists_isNonsplitCartan_le_normalizer_of_forall_commute_conj
    (hV : finrank k V = 2) {g : GeneralLinearGroup k V} (hg : ∀ a : k, (g : End k V) ≠ a • 1)
    (hs : IsSemisimple g) (hH : ∀ h ∈ H, Commute g (h * g * h⁻¹)) :
    (∃ p q : ℙ k V, p ≠ q ∧ H ≤ MulAction.stabilizer _ ({p, q} : Set (ℙ k V))) ∨
      ∃ C : Subalgebra k (End k V), C.IsNonsplitCartan ∧
        H ≤ normalizer (C.toSubmonoid.units : Set (End k V)ˣ) := by
  have hcomm (h) (hh : h ∈ H) : Commute (g : End k V) (h * g * ↑h⁻¹) := by
    simpa using (hH h hh).units_val
  obtain he | hne := Set.eq_empty_or_nonempty (End.eigenlines (g : End k V))
  · have hC := Subalgebra.isNonsplitCartan_centralizer_of_eigenlines_eq_empty hV he
    have := hC.finiteDimensional
    refine .inr ⟨_, hC, fun h hh ↦ (Subalgebra.mem_normalizer_units_iff hC.isField).mpr
      fun c hc ↦ ?_⟩
    rw [Subalgebra.mem_centralizer_singleton_iff] at hc ⊢
    -- Both `g` and `h * c * h⁻¹` commute with the nonscalar operator `h * g * h⁻¹`.
    refine End.commute_of_commute_of_finrank_eq_two hV (T := (h * g * ↑h⁻¹ : End k V))
      (fun a ha ↦ hg a ?_) (hcomm h hh).symm ?_
    · simpa [mul_assoc] using congrArg (fun S : End k V ↦ ↑h⁻¹ * S * (h : End k V)) ha
    · simpa [commute_iff_eq, mul_assoc] using congrArg (· * (↑h⁻¹ : End k V)) hc.eq
  · obtain ⟨p, q, hpq, he⟩ := Set.ncard_eq_two.mp
      (((isSemisimple_def g).mp hs).ncard_eigenlines_eq_two hV hg hne)
    refine .inl ⟨p, q, hpq, fun h hh ↦ ?_⟩
    rw [MulAction.mem_stabilizer_iff, ← he,
      End.smul_eigenlines_eq_of_commute_conj hV (hcomm h hh)]

/-- A group of scalars preserves a pair of distinct lines of a plane. -/
private theorem exists_ne_le_stabilizer_of_le_center (hV : finrank k V = 2)
    (hH : H ≤ center (GeneralLinearGroup k V)) :
    ∃ p q : ℙ k V, p ≠ q ∧ H ≤ MulAction.stabilizer _ ({p, q} : Set (ℙ k V)) := by
  have : Nontrivial (ℙ k V) := (ENat.one_lt_card_iff_nontrivial _).mp <|
    lt_of_lt_of_le (by norm_num) <|
      Projectivization.three_le_enatCard (one_lt_rank_of_one_lt_finrank (by omega))
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (ℙ k V)
  refine ⟨p, q, hpq, fun g hg ↦ ?_⟩
  obtain ⟨a, ha⟩ := mem_center_iff_exists_eq_smul_one.mp (hH hg)
  have hfix := (TauCeti.Projectivization.forall_smul_eq_iff_exists_smul (K := k) (V := V) g).mpr
    ⟨a, fun v ↦ by rw [Units.smul_def, End.smul_def, ha, LinearMap.smul_apply, one_apply_eq_self]⟩
  rw [MulAction.mem_stabilizer_iff, Set.smul_set_insert, Set.smul_set_singleton, hfix, hfix]

/-! ### Passage to the projective line over the algebraic closure -/

/-- The count of poles for a nonscalar group: either the group contains a nonscalar element
commuting with its conjugates, or the projective image has order `12`, `24` or `60`, with elements
of order at most `3`, `4` or `5` respectively. -/
private theorem exists_forall_commute_conj_or_natCard_eq (hV : finrank k V = 2)
    (hH : (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V)))) : k) ≠ 0)
    (hc : ¬ H ≤ center (GeneralLinearGroup k V)) :
    (∃ g ∈ H, g ∉ center (GeneralLinearGroup k V) ∧
        ∀ h ∈ H, Commute g (h * g * h⁻¹)) ∨
      (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V)))) = 12 ∧
        ∀ x ∈ H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V))), orderOf x ≤ 3) ∨
      (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V)))) = 24 ∧
        ∀ x ∈ H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V))), orderOf x ≤ 4) ∨
      (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V)))) = 60 ∧
        ∀ x ∈ H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V))), orderOf x ≤ 5) := by
  classical
  set P := H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V))) with hP
  have := Module.finite_of_finrank_eq_succ hV
  let K := AlgebraicClosure k
  let e := Matrix.ProjGenLinGroup.quotientCenterEquiv (finBasisOfFinrankEq k V hV)
  -- `f` takes the matrix over `K`, and `φ` is the embedding of `PGL(V)` in `PGL₂(K)` it induces.
  let f : GeneralLinearGroup k V →* GL (Fin 2) K :=
    (Matrix.GeneralLinearGroup.map (algebraMap k K)).comp
      (Matrix.GeneralLinearGroup.toLin' (finBasisOfFinrankEq k V hV)).symm.toMonoidHom
  have hf : Function.Injective f :=
    (Matrix.GeneralLinearGroup.map_injective (algebraMap k K).injective).comp
      (MulEquiv.injective _)
  let φ := (Matrix.ProjGenLinGroup.map (n := Fin 2) (algebraMap k K)).comp e.toMonoidHom
  have hφ : Function.Injective φ :=
    (Matrix.ProjGenLinGroup.map_injective (algebraMap k K).injective).comp e.injective
  have hφf (a : GeneralLinearGroup k V) :
      φ (QuotientGroup.mk' _ a) = Matrix.ProjGenLinGroup.mk (f a) := by simp [φ, e, f]
  have hcard : Nat.card (P.map φ) = Nat.card P :=
    Nat.card_congr (P.equivMapOfInjective φ hφ).symm.toEquiv
  have hcardK : (Nat.card (P.map φ) : K) ≠ 0 := by
    rw [hcard, ← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr hH
  have : Nontrivial (P.map φ) := by
    rwa [(P.equivMapOfInjective φ hφ).symm.toEquiv.nontrivial_congr, nontrivial_iff_ne_bot, hP,
      ne_eq, map_eq_bot_iff, QuotientGroup.ker_mk']
  have horder {n : ℕ} (h : ∀ x ∈ P.map φ, orderOf x ≤ n) (x) (hx : x ∈ P) : orderOf x ≤ n :=
    (orderOf_injective φ hφ x).symm.trans_le (h _ (mem_map_of_mem φ hx))
  have key := Matrix.ProjGenLinGroup.exists_forall_smul_fixedBy_eq_or_natCard_eq hcardK
  rw [hcard] at key
  refine key.imp ?_ (.imp (.imp_right horder) (.imp (.imp_right horder) (.imp_right horder)))
  rintro ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, hg1, htwo, hstab⟩
  refine ⟨g, hg, fun h ↦ hg1 ?_, fun h hh ↦ ?_⟩
  · rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr h, map_one]
  -- Over `K`, the elements `g` and `h * g * h⁻¹` fix the same two points.
  have hstabh := hstab _ (mem_map_of_mem φ (mem_map_of_mem _ hh))
  rw [hφf] at htwo hstabh
  rw [hφf] at hstabh
  refine Commute.of_map hf ?_
  rw [map_mul, map_mul, map_inv]
  exact Matrix.ProjGenLinGroup.commute_conj_of_smul_fixedBy_eq htwo hstabh

/-! ### Normalizers of Cartan subgroups and exceptional orders -/

/-- **Normalizer of a Cartan subgroup, or exceptional order**: a weak form of Serre's
Proposition 16. Let `H` be a subgroup of the general linear group of a plane over a field `k`,
whose image in `PGL(V)` is finite of order nonzero in `k`. Then `H` preserves a pair of distinct
lines (it lies in the normalizer of a split Cartan subgroup), or `H` lies in the normalizer of a
nonsplit Cartan subgroup, or its image in `PGL(V)` has order `12`, `24` or `60` with elements of
order at most `3`, `4` or `5` respectively. Unlike Serre's statement, this does not say when `H`
lies in the Cartan subgroup itself, nor that the image is isomorphic to `A₄`, `S₄` or `A₅` in the
last case. -/
theorem exists_stable_pair_or_exists_isNonsplitCartan_le_normalizer_or_natCard_map_mk_center_eq
    (hV : finrank k V = 2)
    (hH : (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V)))) : k) ≠ 0) :
    (∃ p q : ℙ k V, p ≠ q ∧ H ≤ MulAction.stabilizer _ ({p, q} : Set (ℙ k V))) ∨
      (∃ C : Subalgebra k (End k V), C.IsNonsplitCartan ∧
        H ≤ normalizer (C.toSubmonoid.units : Set (End k V)ˣ)) ∨
      (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V)))) = 12 ∧
        ∀ x ∈ H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V))), orderOf x ≤ 3) ∨
      (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V)))) = 24 ∧
        ∀ x ∈ H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V))), orderOf x ≤ 4) ∨
      (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V)))) = 60 ∧
        ∀ x ∈ H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V))), orderOf x ≤ 5) := by
  by_cases hc : H ≤ center (GeneralLinearGroup k V)
  · exact .inl (H.exists_ne_le_stabilizer_of_le_center hV hc)
  obtain ⟨g, hg, hgc, hcomm⟩ | h := H.exists_forall_commute_conj_or_natCard_eq hV hH hc
  · rw [← or_assoc]
    exact .inl (H.exists_stable_pair_or_exists_isNonsplitCartan_le_normalizer_of_forall_commute_conj
      hV
      (fun a ha ↦ hgc (mem_center_iff_exists_eq_smul_one.mpr ⟨a, ha⟩))
      (isSemisimple_of_orderOf_mk_center_ne_zero
        (natCast_orderOf_ne_zero _ (mem_map_of_mem _ hg) hH)) hcomm)
  · exact .inr (.inr h)

/-- **An element of projective order greater than five rules out the exceptional orders.** Let `H`
be a subgroup of the general linear group of a plane over a field `k`, whose image in `PGL(V)` is
finite of order nonzero in `k`. If some element of `H` has image of order greater than `5` in
`PGL(V)`, then `H` lies in the normalizer of a split or of a nonsplit Cartan subgroup. -/
theorem exists_stable_pair_or_exists_isNonsplitCartan_le_normalizer_of_five_lt_orderOf
    (hV : finrank k V = 2)
    (hH : (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V)))) : k) ≠ 0)
    {g : GeneralLinearGroup k V} (hg : g ∈ H)
    (h5 : 5 < orderOf (QuotientGroup.mk' (center (GeneralLinearGroup k V)) g)) :
    (∃ p q : ℙ k V, p ≠ q ∧ H ≤ MulAction.stabilizer _ ({p, q} : Set (ℙ k V))) ∨
      (∃ C : Subalgebra k (End k V), C.IsNonsplitCartan ∧
        H ≤ normalizer (C.toSubmonoid.units : Set (End k V)ˣ)) := by
  have hg' := mem_map_of_mem (QuotientGroup.mk' (center (GeneralLinearGroup k V))) hg
  obtain h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ :=
    H.exists_stable_pair_or_exists_isNonsplitCartan_le_normalizer_or_natCard_map_mk_center_eq hV hH
  · exact .inl h
  · exact .inr h
  all_goals exact absurd (h _ hg') (by omega)

/-- **A prime divisor `ℓ` of the projective order divides `q - 1` or `q + 1`.** Let `H` be a
subgroup of the general linear group of a plane over a field with `q` elements, and `ℓ` a prime
other than the characteristic. If `ℓ` divides the order of the image of `H` in `PGL(V)`, then it
divides `q - 1` or `q + 1`, since this order divides `|PGL₂(k)| = q (q - 1) (q + 1)`. (Over an
infinite field `Nat.card k` is `0`, and the statement is trivial.) -/
theorem dvd_natCard_sub_one_or_dvd_natCard_add_one_of_dvd_natCard_map_mk_center
    (hV : finrank k V = 2) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓk : (ℓ : k) ≠ 0)
    (hH : ℓ ∣ Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup k V))))) :
    ℓ ∣ Nat.card k - 1 ∨ ℓ ∣ Nat.card k + 1 := by
  classical
  obtain h | h := finite_or_infinite k
  swap
  · simp
  have := Fintype.ofFinite k
  have := Module.finite_of_finrank_eq_succ hV
  have := Fact.mk hℓ
  have hq : ¬ ℓ ∣ Nat.card k := by
    rwa [Nat.card_eq_fintype_card, ← prime_dvd_char_iff_dvd_card, ← isUnit_iff_not_dvd_char,
      isUnit_iff_ne_zero]
  have hfactor : Nat.card k ^ 3 - Nat.card k =
      Nat.card k * ((Nat.card k + 1) * (Nat.card k - 1)) := by
    rw [← Nat.sq_sub_sq, one_pow, Nat.mul_sub, mul_one, ← pow_succ']
  have hdvd := hH.trans (card_subgroup_dvd_card _)
  rw [Nat.card_congr (Matrix.ProjGenLinGroup.quotientCenterEquiv
    (finBasisOfFinrankEq k V hV)).toEquiv, TauCeti.natCard_PGL_fin_two,
    ← Nat.card_eq_fintype_card, hfactor] at hdvd
  exact (hℓ.dvd_mul.mp ((hℓ.dvd_mul.mp hdvd).resolve_left hq)).symm

end Field

/-! ### Subgroups of `GL₂(𝔽ₚ)` -/

section ZMod

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  (H : Subgroup (GeneralLinearGroup (ZMod p) V))

/-- **Alternatives for a subgroup of `GL₂(𝔽ₚ)`**, from Serre's Proposition 15 and the weak form of
his Proposition 16 above. A subgroup of the general linear group of a plane over `𝔽ₚ` contains the
special linear group, or preserves a line, or lies in the normalizer of a split or of a nonsplit
Cartan subgroup, or has image in `PGL(V)` of order `12`, `24` or `60`, with elements of order at
most `3`, `4` or `5` respectively, the last only when `p ≡ ±1 mod 5`. -/
theorem range_toGeneralLinearGroup_le_or_exists_stable_line_or_pair_or_le_normalizer_or_natCard_eq
    (hV : finrank (ZMod p) V = 2) :
    (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p) (V := V)).range ≤ H ∨
      (∃ L : Submodule (ZMod p) V, finrank (ZMod p) L = 1 ∧ ∀ g ∈ H, L.map g.val ≤ L) ∨
      (∃ P Q : ℙ (ZMod p) V, P ≠ Q ∧ H ≤ MulAction.stabilizer _ ({P, Q} : Set (ℙ (ZMod p) V))) ∨
      (∃ C : Subalgebra (ZMod p) (End (ZMod p) V), C.IsNonsplitCartan ∧
        H ≤ normalizer (C.toSubmonoid.units : Set (End (ZMod p) V)ˣ)) ∨
      (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V)))) = 12 ∧
        ∀ x ∈ H.map (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V))), orderOf x ≤ 3) ∨
      (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V)))) = 24 ∧
        ∀ x ∈ H.map (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V))), orderOf x ≤ 4) ∨
      (Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V)))) = 60 ∧
        (p % 5 = 1 ∨ p % 5 = 4) ∧
        ∀ x ∈ H.map (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V))),
          orderOf x ≤ 5) := by
  by_cases hp : p ∣ Nat.card H
  · exact (H.range_toGeneralLinearGroup_le_or_exists_stable_line_of_dvd_natCard hV hp).imp_right
      .inl
  have hdvd := H.card_map_dvd (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V)))
  refine .inr (.inr ?_)
  refine (H.exists_stable_pair_or_exists_isNonsplitCartan_le_normalizer_or_natCard_map_mk_center_eq
    hV fun h ↦ hp (((ZMod.natCast_eq_zero_iff _ _).mp h).trans hdvd)).imp_right
      (.imp_right (.imp_right (.imp_right fun ⟨h60, h⟩ ↦ ⟨h60, ?_, h⟩)))
  have h5 : 5 ∣ Nat.card (H.map (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V)))) :=
    h60 ▸ by norm_num
  have := H.dvd_natCard_sub_one_or_dvd_natCard_add_one_of_dvd_natCard_map_mk_center hV
    Nat.prime_five
    (fun h0 ↦ hp (((ZMod.natCast_eq_zero_iff 5 p).mp h0).trans (h5.trans hdvd))) h5
  rw [Nat.card_zmod] at this
  have := (Fact.out : p.Prime).pos
  omega

/-- **Subgroups of `GL₂(𝔽ₚ)` with an element of projective order greater than five.** Such a
subgroup contains the special linear group, preserves a line, or lies in the normalizer of a split
or of a nonsplit Cartan subgroup. -/
theorem
    range_toGeneralLinearGroup_le_or_exists_stable_line_or_pair_or_le_normalizer_of_five_lt_orderOf
    (hV : finrank (ZMod p) V = 2) {g : GeneralLinearGroup (ZMod p) V} (hg : g ∈ H)
    (h5 : 5 < orderOf (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V)) g)) :
    (SpecialLinearGroup.toGeneralLinearGroup (R := ZMod p) (V := V)).range ≤ H ∨
      (∃ L : Submodule (ZMod p) V, finrank (ZMod p) L = 1 ∧ ∀ h ∈ H, L.map h.val ≤ L) ∨
      (∃ P Q : ℙ (ZMod p) V, P ≠ Q ∧ H ≤ MulAction.stabilizer _ ({P, Q} : Set (ℙ (ZMod p) V))) ∨
      (∃ C : Subalgebra (ZMod p) (End (ZMod p) V), C.IsNonsplitCartan ∧
        H ≤ normalizer (C.toSubmonoid.units : Set (End (ZMod p) V)ˣ)) := by
  have hg' := mem_map_of_mem
    (QuotientGroup.mk' (center (GeneralLinearGroup (ZMod p) V))) hg
  obtain h | h | h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ :=
    H.range_toGeneralLinearGroup_le_or_exists_stable_line_or_pair_or_le_normalizer_or_natCard_eq hV
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  all_goals exact absurd (h _ hg') (by omega)

end ZMod

end Subgroup
