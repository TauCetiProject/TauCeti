/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Basic
public import TauCeti.RepresentationTheory.Induction.ClassFunction
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.GroupTheory.OrderOfElement.Basic
import TauCeti.RepresentationTheory.BrauerCharacter.CycleTrace

/-!
# Brauer characters of induced representations

The Brauer character of a representation induced from a finite-index subgroup is the induced
class function of the Brauer character of the original representation. In the right-coset model
of induction, `g` permutes the coordinates by `S.rightCosetPerm g` and acts on each coordinate by
an element of the subgroup; by
`TauCeti.sum_map_rootsOfUnityLift_roots_charpoly_eq_sum_ite_of_weightedPerm`, only the cosets
fixed by `g` contribute to the lifted characteristic-root sum. Inverting the representatives turns
the sum over fixed right cosets into the usual sum over left cosets.

## Main results

* `Representation.brauerCharacter_ind_eq_indClassFun`: at an element whose order divides `m`, the
  Brauer character of `Representation.ind S.subtype σ` is `S.indClassFun (σ.brauerCharacter p τ)`.
* `Representation.indClassFun_brauerCharacter_of_not_coprime`: the induced class function of a
  Brauer character vanishes at the `p`-singular elements.
* `Representation.brauerCharacter_ind_eq_inv_mul_sum`: when `|S|` is invertible in `L`, this is
  `g ↦ |S|⁻¹ ∑_{x ∈ G, x⁻¹ g x ∈ S} φ(x⁻¹ g x)`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, 2016, §10.1, p. 170, and
  Proposition 10.1.3, pp. 170–171.
-/

public section

namespace Representation

open TauCeti
open TauCeti.Rep (rightCosetFactor rightCosetFactor_eq_of_fixed)

variable {k L G W : Type*} [Field k] [Group G] {S : Subgroup G}
  [AddCommGroup W] [Module k W] [FiniteDimensional k W] {m : ℕ} [NeZero m]

section CommRing

variable [CommRing L]

/-- The contribution of one right coset: zero unless the coset is fixed, in which case it is the
Brauer character at the conjugate of `g` into the subgroup. -/
private theorem brauerCharacter_rightCoset_term
    [DecidableEq (Quotient (QuotientGroup.rightRel S))]
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (σ : Representation k S W) {g : G} (hg : p.Coprime (orderOf g))
    (q : Quotient (QuotientGroup.rightRel S)) :
    (if S.rightCosetPerm g q = q then
      ((σ (rightCosetFactor (S := S) (q.out * g))).charpoly.roots.map
        (rootsOfUnityLift τ)).sum else 0) =
        Function.indTerm (σ.brauerCharacter p τ) g q.out⁻¹ := by
  rw [S.rightCosetPerm_out, Function.indTerm_apply]
  simp only [inv_inv]
  by_cases hfix : Quotient.mk'' (q.out * g) = q
  · have hmem := (S.out_mul_mul_out_inv_mem_iff g q).mpr hfix
    have horder : orderOf (⟨q.out * g * q.out⁻¹, hmem⟩ : S) = orderOf g :=
      Subgroup.orderOf_eq_of_coe_eq_conj rfl
    rw [ite_eq_left hfix, dite_eq_left (by simpa using hmem),
      rightCosetFactor_eq_of_fixed S g q hfix,
      Representation.brauerCharacter_of_coprime p τ _ (horder ▸ hg)]
  · rw [ite_eq_right hfix,
      dite_eq_right (by simpa using mt (S.out_mul_mul_out_inv_mem_iff g q).mp hfix)]

private theorem brauerCharacter_ind_eq_indClassFun_of_coprime [IsDomain L] [S.FiniteIndex]
    [HasEnoughRootsOfUnity k m] (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (σ : Representation k S W) {g : G} (hg : p.Coprime (orderOf g)) (hm : orderOf g ∣ m) :
    (Representation.ind S.subtype σ).brauerCharacter p τ g =
      S.indClassFun (σ.brauerCharacter p τ) g := by
  classical
  let := Fintype.ofFinite (G ⧸ S)
  let : Fintype (Quotient (QuotientGroup.rightRel S)) := QuotientGroup.fintypeQuotientRightRel
  let e := Representation.indVEquivPi σ
  have hgm := orderOf_dvd_iff_pow_eq_one.mp hm
  have hpow : e.conj (Representation.ind S.subtype σ g) ^ m = 1 := by
    -- `e.conj` is definitionally the ring equivalence `e.conjRingEquiv`, which preserves powers.
    rw [show e.conj (Representation.ind S.subtype σ g) =
        e.conjRingEquiv (Representation.ind S.subtype σ g) from rfl,
      ← map_pow, ← map_pow, hgm, map_one, map_one]
  -- In the right-coset coordinates this is the lifted characteristic-root sum of a weighted
  -- coordinate permutation.
  rw [Representation.brauerCharacter_of_coprime p τ _ hg,
    ← LinearEquiv.charpoly_conj e,
    sum_map_rootsOfUnityLift_roots_charpoly_eq_sum_ite_of_weightedPerm τ (S.rightCosetPerm g)
      (by rw [← S.rightCosetPerm_pow, hgm, S.rightCosetPerm_one])
      (fun q ↦ σ (rightCosetFactor (S := S) (q.out * g))) _
      (Representation.indVEquivPi_conj_ind_apply σ g) hpow]
  rw [Finset.sum_congr rfl fun q _ ↦ brauerCharacter_rightCoset_term p τ σ hg q]
  exact S.sum_rightCosets_indTerm_eq_indClassFun (σ.brauerCharacter_mem_classFunction p τ) g

/-- The induced class function of a Brauer character vanishes at the `p`-singular elements. -/
theorem indClassFun_brauerCharacter_of_not_coprime [S.FiniteIndex] (p : ℕ)
    (τ : rootsOfUnity m k ≃* rootsOfUnity m L) (σ : Representation k S W) {g : G}
    (hg : ¬p.Coprime (orderOf g)) : S.indClassFun (σ.brauerCharacter p τ) g = 0 :=
  S.indClassFun_apply_eq_zero_of_forall_conj_notMem (A := {g | p.Coprime (orderOf g)})
    (fun s hs ↦ σ.brauerCharacter_of_not_coprime p τ
      (by rwa [Set.notMem_ofPred_iff, Subgroup.orderOf_coe] at hs))
    fun x ↦ by rwa [Set.mem_ofPred_eq, (isConj_iff.2 ⟨x⁻¹, by rw [inv_inv]⟩ :
      IsConj g (x⁻¹ * g * x)).orderOf_eq.symm]

/-- **Brauer characters of induced representations.** At an element whose order divides `m`,
the Brauer character of the representation induced from a finite-index subgroup `S` is the
induced class function of the Brauer character of the original representation. Both sides
vanish at elements whose order is not prime to `p`. -/
theorem brauerCharacter_ind_eq_indClassFun [IsDomain L] [S.FiniteIndex]
    [HasEnoughRootsOfUnity k m]
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (σ : Representation k S W) {g : G} (hm : orderOf g ∣ m) :
    (Representation.ind S.subtype σ).brauerCharacter p τ g =
      S.indClassFun (σ.brauerCharacter p τ) g := by
  by_cases hg : p.Coprime (orderOf g)
  · exact brauerCharacter_ind_eq_indClassFun_of_coprime p τ σ hg hm
  · rw [Representation.brauerCharacter_of_not_coprime p τ _ hg,
      indClassFun_brauerCharacter_of_not_coprime p τ σ hg]

end CommRing

variable [Field L]

open scoped Classical in
/-- **Brauer characters of induced representations, averaged over the group.** When the order
of the subgroup is invertible, the Brauer character of an induced representation at an element
`g` whose order divides `m` is `|S|⁻¹ ∑_{x ∈ G, x⁻¹ g x ∈ S} φ(x⁻¹ g x)`. -/
theorem brauerCharacter_ind_eq_inv_mul_sum [Fintype G] [HasEnoughRootsOfUnity k m]
    (p : ℕ) (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
    (σ : Representation k S W) {g : G} (hm : orderOf g ∣ m) (hS : IsUnit (Nat.card S : L)) :
    (Representation.ind S.subtype σ).brauerCharacter p τ g =
      (Nat.card S : L)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ S then
        σ.brauerCharacter p τ ⟨x⁻¹ * g * x, h⟩ else 0 := by
  rw [brauerCharacter_ind_eq_indClassFun p τ σ hm]
  exact S.indClassFun_eq_natCard_inv_mul_sum hS (σ.brauerCharacter_mem_classFunction p τ) g

end Representation
