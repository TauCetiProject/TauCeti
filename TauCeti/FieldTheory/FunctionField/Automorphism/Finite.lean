/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Automorphism.Rigidity
public import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Inertia

/-!
# Finite automorphism groups from invariant places

A finite, automorphism-invariant set of sufficiently many rational places detects every
automorphism of a function field. Restricting the action to this set embeds the full
automorphism group in its symmetric group, and in particular makes it finite. This is the
group-theoretic step in the Weierstrass-point argument for finiteness of the automorphism
group in genus at least two. The finite invariant set is an explicit input; for the Weierstrass
points it is supplied in `TauCeti.finite_algEquiv_of_not_isHyperellipticFunctionField`.

Over a finite constant field there is a substitute made of places of any degree. The places of
degree at most `r` form a finite invariant set, and their residue fields are finite. So the
automorphisms fixing each of these places and acting trivially on its residue field form a
subgroup of finite index, and rigidity at places of any degree
(`TauCeti.eq_one_of_degree_lt_sum_degree`) shows that this subgroup is trivial once `r` is large.
Hence **a function field over a finite field has finitely many automorphisms, in every genus and
every characteristic** (`TauCeti.finite_algEquiv_of_finite`); the constants need not be exact,
since the full constant field is finite. In genus at least two,
`TauCeti.finite_algEquiv_of_two_le_genus_of_perfectField_of_ringChar_eq_zero_or_ge` covers perfect
fields only in characteristic zero or large characteristic, while this theorem has no restriction
on the characteristic.

## Main results

* `TauCeti.finite_algEquiv_of_invariant_rational_places`: an invariant set of at least `2g + 3`
  rational places makes `Aut(F / k)` finite.
* `TauCeti.finite_algEquiv_of_finite`: over a finite constant field `Aut(F / k)` is finite.

## References

* G. D. Villa Salvador, *Topics in the Theory of Algebraic Function Fields*, Birkhäuser,
  2006, Chapter 9.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Exercise 3.17 for rigidity, and Section 5.1 for the finiteness of places of bounded degree.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

variable {G : Type*} [Group G] (φ : G →* (F ≃ₐ[k] F))

/-- Restricting the action on places to an invariant finite set gives an action by permutations of
that set, along a homomorphism `φ` into the automorphism group. Taking `φ` to be the identity gives
the action of the automorphism group itself. -/
noncomputable def placePermHomOfInvariant {S : Finset (Place k F)}
    (hS : ∀ (g : G) (P : Place k F), P ∈ S → φ g • P ∈ S) :
    G →* Equiv.Perm S where
  toFun g := {
    toFun P := ⟨φ g • P, hS g P.val P.property⟩
    invFun P := ⟨(φ g)⁻¹ • P, by
      rw [← map_inv]
      exact hS g⁻¹ P.val P.property⟩
    left_inv P := Subtype.ext (inv_smul_smul (φ g) P.val)
    right_inv P := Subtype.ext (smul_inv_smul (φ g) P.val) }
  map_one' := by
    apply Equiv.ext
    intro P
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply Equiv.ext
    intro P
    apply Subtype.ext
    simp [mul_smul]

/-- Evaluating the restricted permutation recovers the action on places. -/
@[simp] theorem placePermHomOfInvariant_apply {S : Finset (Place k F)}
    (hS : ∀ (g : G) (P : Place k F), P ∈ S → φ g • P ∈ S) (g : G) (P : S) :
    ((placePermHomOfInvariant φ hS g) P).val = φ g • P.val := (rfl)

/-- Evaluating the inverse of the restricted permutation. -/
@[simp] theorem placePermHomOfInvariant_symm_apply {S : Finset (Place k F)}
    (hS : ∀ (g : G) (P : Place k F), P ∈ S → φ g • P ∈ S) (g : G) (P : S) :
    (((placePermHomOfInvariant φ hS g).symm) P).val = (φ g)⁻¹ • P.val := (rfl)

/-- An element acting trivially on `F` acts trivially on every invariant set of places. -/
theorem ker_le_ker_placePermHomOfInvariant {S : Finset (Place k F)}
    (hS : ∀ (g : G) (P : Place k F), P ∈ S → φ g • P ∈ S) :
    φ.ker ≤ (placePermHomOfInvariant φ hS).ker := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  exact Equiv.ext fun P ↦ Subtype.ext (by simp [hg])

/-- **An invariant set of at least `2g + 3` rational places detects the kernel**: an element acting
trivially on the set already acts trivially on `F`. -/
theorem ker_placePermHomOfInvariant_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (S : Finset (Place k F))
    (hS : ∀ (g : G) (P : Place k F), P ∈ S → φ g • P ∈ S)
    (hrat : ∀ P ∈ S, P.degree = 1)
    (hcard : 2 * genus k F + 3 ≤ S.card) :
    (placePermHomOfInvariant φ hS).ker ≤ φ.ker := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  refine eq_one_of_two_mul_genus_add_three_le_card hF hex (S := S) (fun P hP ↦ ⟨hrat P hP, ?_⟩)
    hcard
  have h := congrArg (fun e : Equiv.Perm S ↦ (e ⟨P, hP⟩).val) hg
  simpa using h

/-- The restricted action is faithful when the invariant set contains at least `2g + 3`
rational places. -/
theorem placePermHomOfInvariant_injective (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (S : Finset (Place k F))
    (hS : ∀ (σ : F ≃ₐ[k] F) (P : Place k F), P ∈ S → σ • P ∈ S)
    (hrat : ∀ P ∈ S, P.degree = 1)
    (hcard : 2 * genus k F + 3 ≤ S.card) :
    Function.Injective (placePermHomOfInvariant (MonoidHom.id (F ≃ₐ[k] F)) hS) := by
  rw [← MonoidHom.ker_eq_bot_iff, ← le_bot_iff]
  simpa using ker_placePermHomOfInvariant_le (MonoidHom.id (F ≃ₐ[k] F)) hF hex S hS hrat hcard

/-- An invariant set of at least `2g + 3` rational places forces the full automorphism
group to be finite. -/
theorem finite_algEquiv_of_invariant_rational_places (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (S : Finset (Place k F))
    (hS : ∀ (σ : F ≃ₐ[k] F) (P : Place k F), P ∈ S → σ • P ∈ S)
    (hrat : ∀ P ∈ S, P.degree = 1)
    (hcard : 2 * genus k F + 3 ≤ S.card) :
    Finite (F ≃ₐ[k] F) :=
  Finite.of_injective (placePermHomOfInvariant (MonoidHom.id (F ≃ₐ[k] F)) hS)
    (placePermHomOfInvariant_injective hF hex S hS hrat hcard)

/-- The finite invariant set also bounds the automorphism group's order by the order of
its symmetric group. -/
theorem card_algEquiv_le_factorial_of_invariant_rational_places (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (S : Finset (Place k F))
    (hS : ∀ (σ : F ≃ₐ[k] F) (P : Place k F), P ∈ S → σ • P ∈ S)
    (hrat : ∀ P ∈ S, P.degree = 1)
    (hcard : 2 * genus k F + 3 ≤ S.card) :
    Nat.card (F ≃ₐ[k] F) ≤ S.card.factorial := by
  have hle := Nat.card_le_card_of_injective
    (placePermHomOfInvariant (MonoidHom.id (F ≃ₐ[k] F)) hS)
    (placePermHomOfInvariant_injective hF hex S hS hrat hcard)
  simpa only [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe] using hle

/-! ### Finite constant fields -/

/-- The case of `TauCeti.finite_algEquiv_of_finite` with exact constants: the automorphisms fixing
each place of degree at most `r` and acting trivially on its finite residue field have finite
index, and are trivial for `r` large by rigidity at a fixed place. -/
private theorem finite_algEquiv_of_finite_of_isIntegrallyClosedIn [Finite k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) : Finite (F ≃ₐ[k] F) := by
  classical
  have := Place.infinite hF
  obtain ⟨P₀⟩ : Nonempty (Place k F) := inferInstance
  set N := (2 * genus k F + 1) * P₀.degree + 1
  -- `S` is the set of places of degree at most `r`; it contains `P₀` and the `N + 1` places of `s`.
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (Place k F) (N + 1)
  set r := max P₀.degree (s.sup Place.degree)
  set S := (Place.finite_setOf_degree_le hF r).toFinset
  have hmem {P : Place k F} : P ∈ S ↔ P.degree ≤ r := by simp [S]
  have hP₀ : P₀ ∈ S := hmem.mpr (le_max_left _ _)
  have hsS : s ⊆ S := fun P hP ↦ hmem.mpr ((Finset.le_sup hP).trans (le_max_right _ _))
  -- The automorphisms fixing each place of `S` and its residues form a subgroup of finite index.
  set H := ⨅ P ∈ S, (P.integers.inertiaSubgroup k).map (P.integers.decompositionSubgroup k).subtype
  have hH : H.FiniteIndex := by
    refine Subgroup.finiteIndex_iInf' _ fun P hP ↦ ?_
    have := P.finiteDimensional_residueField hF
    have : Finite P.ResidueField := Module.finite_of_finite k
    refine P.finiteIndex_map_inertiaSubgroup ((Place.finite_setOf_degree_le hF r).subset ?_)
    rintro _ ⟨σ, rfl⟩
    simpa [Place.degree_smul] using hmem.mp hP
  -- By rigidity at `P₀` it is trivial.
  have hbot : H = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun σ hσ ↦ ?_
    have hσ' (P) (hP : P ∈ S) := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hσ P) hP
    have hσP₀ : σ • P₀ = P₀ := by
      rw [← MulAction.mem_stabilizer_iff, Place.stabilizer_eq_decompositionSubgroup]
      exact ((ValuationSubring.mem_map_inertiaSubgroup_iff _).mp (hσ' P₀ hP₀)).1
    refine eq_one_of_smul_eq_of_mul_degree_lt_sum_degree hF hex hσP₀ (T := S.erase P₀)
      (fun Q hQ ↦ ⟨Finset.ne_of_mem_erase hQ, fun z hz ↦
        Q.valuation_apply_sub_lt_one_of_mem_map_inertiaSubgroup
          (hσ' Q (Finset.mem_of_mem_erase hQ)) hz⟩) ?_
    have hcard : N ≤ (S.erase P₀).card := by
      have := Finset.card_le_card (Finset.erase_subset_erase P₀ hsS)
      have := Finset.card_sub_one_le_card_erase (s := s) (a := P₀)
      omega
    calc (((2 * genus k F + 1) * P₀.degree : ℕ) : ℤ) < (S.erase P₀).card := by omega
      _ = ∑ _Q ∈ S.erase P₀, (1 : ℤ) := by simp
      _ ≤ ∑ Q ∈ S.erase P₀, (Q.degree : ℤ) := Finset.sum_le_sum fun Q _ ↦ by
          exact_mod_cast Q.one_le_degree_of_isFunctionField hF
  rw [hbot] at hH
  exact Subgroup.finiteIndex_bot_iff.mp hH

/-- **Over a finite constant field a function field has only finitely many automorphisms**: if
`k` is finite, then `Aut(F / k)` is finite, in every genus and every characteristic. -/
theorem finite_algEquiv_of_finite [Finite k] (hF : IsFunctionField k F) :
    Finite (F ≃ₐ[k] F) := by
  -- Pass to the full constant field `E`, which is finite and exact in `F`.
  set E := algebraicClosure k F
  have := hF.finiteDimensional_algebraicClosure
  have : Finite E := Module.finite_of_finite k
  -- Restriction to `E` has finite image, and its kernel is `Aut(F / E)`.
  have : Finite (F ≃ₐ[E] F) :=
    finite_algEquiv_of_finite_of_isIntegrallyClosedIn hF.algebraicClosure inferInstance
  refine (AlgEquiv.restrictNormalHom (F := k) E).finite_iff_finite_ker_range.mpr ⟨?_, inferInstance⟩
  rw [IntermediateField.restrictNormalHom_ker]
  exact .of_equiv _ (IntermediateField.fixingSubgroupEquiv E).toEquiv.symm

end TauCeti
