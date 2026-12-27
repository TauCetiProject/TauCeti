/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.KernelCentralizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# The reflection of a root of a reductive group

Let `T` be a maximal torus of a reductive group `G` over an algebraically closed field of
characteristic zero, and let `α` be a root. The points of `Z_G(ker α)` normalizing `T` act on the
characters of `T` through a group of order at most two
(`TauCeti.SplitMaximalTorus.enatCard_centralizerKerWeylGroup_le_two`). This file proves that the
order is exactly two. The nontrivial element is a reflection `χ ↦ χ - c(χ) • α` with `c(α) = 2`:
this is the reflection of the root `α`, and `c` is its coroot.

The argument uses Borel subgroups instead of the structure of groups of semisimple rank one. Choose
a cocharacter `ψ` with `⟨β, ψ⟩ ≠ 0` for every root `β`. The Borel subgroups `P(ψ)` and `P(ψ⁻¹)`
contain `T`, and exactly one of the two contains the root space of `α`, the other that of `-α`.
Both root spaces lie in the Lie algebra of `Z_G(ker α)`. So the identity components of
`P(ψ) ∩ Z_G(ker α)` and `P(ψ⁻¹) ∩ Z_G(ker α)` are connected solvable subgroups of `Z_G(ker α)`
containing `T`, one with the root space of `α` and the other with that of `-α`. Enlarge them to
Borel subgroups `B₁` and `B₂` of `Z_G(ker α)`. These are conjugate by a point `n` of `Z_G(ker α)`
normalizing `T`. If `n` acted trivially on the characters of `T`, it would centralize `ψ`, hence lie
in `Z(ψ) = T`, and `B₁ = B₂` would be a connected solvable subgroup with both root spaces in its Lie
algebra. A reductive group has no such subgroup
(`TauCeti.SplitMaximalTorus.IsPositiveRoot.not_neg`).

## Main results

* `TauCeti.SplitMaximalTorus.exists_mem_centralizerKerWeylGroup_ne_one`: some point of `Z_G(ker α)`
  normalizing `T` acts nontrivially on the characters of `T`.
* `TauCeti.SplitMaximalTorus.natCard_centralizerKerWeylGroup_eq_two`: the points of `Z_G(ker α)`
  normalizing `T` act on the characters through a group of order two.
* `TauCeti.SplitMaximalTorus.exists_reflection_mem_centralizerKerWeylGroup`: the nontrivial element
  is a reflection in `α`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §7.1.
-/

public section

open CategoryTheory Module TauCeti.Cocharacter

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-- For regular `ψ`, the identity component `C` of `P(ψ) ∩ Z_G(ker α)` is a connected solvable
subgroup of `Z_G(ker α)` containing `T`, and the root space of a root `n • α` with
`⟨n • α, ψ⟩ ≥ 0` lies in the Lie algebra of every subgroup containing `C`. -/
private theorem exists_isBorelCandidate_centralizerKerHopfIdeal_le
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) (α : ULift.{u} (Fin r) →₀ ℤ)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ β ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
      DiagonalizableGroup.pairing β ψ ≠ 0) :
    ∃ C : HopfIdeal k H, HopfIdeal.IsBorelCandidate k (FiniteTypeCommHopfAlgCat.of k H) C ∧
      T.centralizerKerHopfIdeal α ≤ C ∧ C ≤ T.definingIdeal ∧
      ∀ n : ℤ, Multiplicative.ofAdd (n • α) ∈
          Derivation.nontrivialAdjointWeights T.coordinateMap.hom →
        0 ≤ DiagonalizableGroup.pairing (Multiplicative.ofAdd (n • α)) ψ →
        ∀ B ≤ C, T.IsPositiveRoot B (n • α) := by
  let P := parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ)
  let J : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k H) := P ⊔ T.centralizerKerHopfIdeal α
  have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient _ J) :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _)
  have hP := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp
    (T.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH hψ)).2.prop
  refine ⟨J.identityComponent, hP.identityComponent_of_le le_sup_left,
    le_sup_right.trans J.le_identityComponent, HopfIdeal.identityComponent_le_of_le
      (sup_le ((parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal _).trans
        (T.leviDefiningHopfIdeal_cocharacter_le_definingIdeal ψ))
        (T.centralizerKerHopfIdeal_le_definingIdeal α))
      (T.splitTorus_quotient.torus k _).geometricallyConnected, fun n hw hn B hB ↦ ?_⟩
  have hPn := (T.isPositiveRoot_iff _ _).mp
    ((T.isPositiveRoot_parabolicDefiningHopfIdeal_cocharacter_iff ψ).mpr ⟨hw, hn⟩)
  refine (T.isPositiveRoot_iff _ _).mpr ⟨hw, fun x hx ↦ HopfIdeal.lieSubalgebra_antitone hB
    (J.lieSubalgebra_identityComponent.ge
      ((HopfIdeal.mem_lieSubalgebra_sup_iff ..).mpr ⟨hPn.2 x hx, ?_⟩))⟩
  exact (T.cotangentLinearEquiv_mem_lieSubalgebra_centralizerKerHopfIdeal_iff α x).mpr
    (Submodule.mem_iSup_of_mem n hx)

/-- **The Weyl group of `Z_G(ker α)` is nontrivial for a root `α`.** Some rational point of
`Z_G(ker α)` normalizing the maximal torus acts nontrivially on its characters. -/
theorem exists_mem_centralizerKerWeylGroup_ne_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ w ∈ T.centralizerKerWeylGroup α, w ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom)
    (fun h ↦ ((Derivation.mem_nontrivialAdjointWeights ..).mp h).1 rfl)
  obtain ⟨C₁, hC₁, hZ₁, hT₁, hpos₁⟩ :=
    T.exists_isBorelCandidate_centralizerKerHopfIdeal_le hH α hψ
  obtain ⟨C₂, hC₂, hZ₂, hT₂, hpos₂⟩ :=
    T.exists_isBorelCandidate_centralizerKerHopfIdeal_le hH α (ψ := ψ⁻¹) fun β hβ ↦ by
      rw [DiagonalizableGroup.pairing_inv_right]
      exact neg_ne_zero.mpr (hψ β hβ)
  obtain ⟨B₁, B₂, h₁, -, -, hBC₁, -, hBC₂, n, hnT, hnZ, hnB⟩ :=
    T.isMaximalTorus_definingIdeal.exists_mem_stabilizer_conjugate_eq_of_isBorelCandidate
      (H := FiniteTypeCommHopfAlgCat.of k H) hC₁ hC₂ hZ₁ hZ₂ hT₁ hT₂
  let g : BialgHom.normalizerPoints T.coordinateMap.hom T.surjective :=
    ⟨n, (BialgHom.mem_normalizerPoints _ T.surjective n).mpr
      (T.definingIdeal_eq_kerOfSurjective ▸ MulAction.mem_stabilizer_iff.mp hnT)⟩
  refine ⟨_, (T.mem_centralizerKerWeylGroup_iff α _).mpr ⟨g, hnZ, rfl⟩, fun hg ↦ ?_⟩
  -- If `n` acts trivially on the characters, it centralizes `ψ`, so it lies in `T`.
  have hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup H B₁ (CommAlgCat.of k k) := by
    have hψg := BialgHom.conjCocharacter_cocharacter T.coordinateMap.hom T.surjective g ψ
    rw [map_inv, hg, inv_one] at hψg
    refine CommHopfAlgCat.mem_quotientPointsSubgroup_of_le H (hBC₁.trans hT₁) _ ?_
    rw [← T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ,
      quotientPointsSubgroup_leviDefiningHopfIdeal, ← BialgHom.conjCocharacter_eq_self_iff]
    exact hψg
  obtain rfl : B₁ = B₂ :=
    (HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup B₁ hn).symm.trans hnB
  -- Then `B₁` has the opposite positive roots `α` and `-α`.
  have := h₁.geometricallyConnected.connectedSpace
  have := h₁.geometricallySolvable.isSolvable
  have hα' := (T.ofAdd_neg_mem_nontrivialAdjointWeights_iff hH).mpr hα
  have hp₁ := hpos₁ 1
  have hq₁ := hpos₁ (-1)
  have hp₂ := hpos₂ 1
  have hq₂ := hpos₂ (-1)
  simp only [one_smul, neg_smul, DiagonalizableGroup.pairing_def, inv_apply, toAdd_inv,
    ofAdd_neg, map_inv] at hp₁ hq₁ hp₂ hq₂
  rcases le_total 0 (ψ (Multiplicative.ofAdd α)).toAdd with h | h
  · exact (hp₁ hα h B₁ hBC₁).not_neg hH (hBC₁.trans hT₁) (hq₂ hα' (by simpa only [neg_neg]) B₁ hBC₂)
  · exact (hp₂ hα (neg_nonneg.mpr h) B₁ hBC₂).not_neg hH (hBC₁.trans hT₁)
      (hq₁ hα' (neg_nonneg.mpr h) B₁ hBC₁)

/-- **The Weyl group of `Z_G(ker α)` has order two for a root `α`.** -/
theorem natCard_centralizerKerWeylGroup_eq_two
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    Nat.card (T.centralizerKerWeylGroup α) = 2 := by
  obtain ⟨w, hw, hne⟩ := T.exists_mem_centralizerKerWeylGroup_ne_one hH hα
  have hle := T.enatCard_centralizerKerWeylGroup_le_two α
  rw [ENat.card_eq_coe_natCard] at hle
  have : Nontrivial (T.centralizerKerWeylGroup α) :=
    ⟨⟨w, hw⟩, 1, fun h ↦ hne (congrArg Subtype.val h)⟩
  exact le_antisymm (by exact_mod_cast hle) Finite.one_lt_card

/-- **The reflection of a root.** For a root `α` of a reductive group there are an additive
functional `c` on the characters of the maximal torus with `c(α) = 2` and a rational point of
`Z_G(ker α)` normalizing the torus which acts on the characters by `χ ↦ χ - c(χ) • α`. The
functional `c` is the coroot of `α`. -/
theorem exists_reflection_mem_centralizerKerWeylGroup
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    ∃ c : (ULift.{u} (Fin r) →₀ ℤ) →+ ℤ, c α = 2 ∧ ∃ w ∈ T.centralizerKerWeylGroup α,
      ∀ χ, (w (Multiplicative.ofAdd χ)).toAdd = χ - c χ • α := by
  obtain ⟨w, hw, hne⟩ := T.exists_mem_centralizerKerWeylGroup_ne_one hH hα
  obtain ⟨c, ⟨hcα, hc⟩, -⟩ := T.existsUnique_reflection_of_mem_centralizerKerWeylGroup α hw hne
  exact ⟨c, hcα, w, hw, hc⟩

end TauCeti.SplitMaximalTorus
