/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Map
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.GroupTheory.Index.Exact
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Hall numbers of abelian groups: symmetry and associativity

For an additive commutative group `G` and additive groups `A` and `B`, the Hall number
`TauCeti.hallNumber G A B` counts the subgroups `H` of `G` with `G ⧸ H ≃+ A` and `H ≃+ B` (as a
`Nat.card`, so it is `0` when there are infinitely many). For a prime `p` and partition classes
`λ`, `μ`, `ν` of finite abelian `p`-groups, `TauCeti.hallCoeff p λ μ ν` is the Hall number of the
standard representatives, Macdonald's `G^λ_{μν}(p)`: the number of subgroups of type `ν` and
cotype `μ` in the group of type `λ`. These numbers are the structure constants of the Hall algebra.

## Main results

* `TauCeti.card_eq_mul_of_hallNumber_ne_zero` gives `Nat.card G = Nat.card A * Nat.card B`
  whenever `hallNumber G A B ≠ 0`.
* `TauCeti.hallNumber_congr`: Hall numbers only depend on the isomorphism types of `G`, `A`
  and `B`.
* `TauCeti.hallNumber_comm`: **symmetry of Hall numbers.** For a finite `G`, exchanging the
  roles of the subgroup and the quotient does not change the count:
  `hallNumber G A B = hallNumber G B A`.
* `TauCeti.hallCoeff_comm`: `G^λ_{μν}(p) = G^λ_{νμ}(p)`.
* `TauCeti.sum_map_min_parts_le_add_of_hallCoeff_ne_zero`: if `G^λ_{μν}(p) ≠ 0`, then `λ` has at
  most as many cells in its first `k` columns as `μ` and `ν` have together.
* `TauCeti.hallCoeff_eq_natCard_addSubgroup_of_forall_eq`: if every subgroup of
  type `ν` in the group of type `λ` has cotype `μ`, then `G^λ_{μν}(p)` is the number of all
  subgroups of type `ν`.
* `TauCeti.hallNumber_quotient_eq_natCard`, `TauCeti.hallNumber_addSubgroup_eq_natCard`: the
  correspondence theorems for Hall numbers. The Hall number of `G ⧸ K` counts the subgroups `L`
  of `G` containing `K`, with the conditions read off `G ⧸ L` and `L ⧸ K`, and that of a
  subgroup `L` counts the subgroups `K` of `G` contained in `L`, with the conditions read off
  `L ⧸ K` and `K`.
* `TauCeti.finsum_hallNumber_quotient_eq_finsum_hallNumber`: when `G` has finitely many subgroups,
  both `∑_{K ≃ C} hallNumber (G ⧸ K) A B` and `∑_{G ⧸ L ≃ A} hallNumber L B C` count the chains
  `K ≤ L ≤ G` with `K ≃+ C`, `L ⧸ K ≃+ B` and `G ⧸ L ≃+ A`.
* `TauCeti.sum_ite_hallCoeff_eq_hallNumber` expands a Hall number as a sum over the possible
  partition classes of the ambient group.
* `TauCeti.hallCoeff_assoc`: **associativity of Hall numbers.** For a prime `p`,
  `∑_β G^β_{μν}(p) G^λ_{βρ}(p) = ∑_γ G^λ_{μγ}(p) G^γ_{νρ}(p)`, the sums running over the
  partitions `β` of `|μ| + |ν|` and `γ` of `|ν| + |ρ|`.

Finiteness of `G` is needed for symmetry: in `ℤ` the subgroup `2ℤ` is the only subgroup `H` with
`ℤ ⧸ H ≃+ ZMod 2` and `H ≃+ ℤ`, while no subgroup of `ℤ` is isomorphic to `ZMod 2`.

## Proof

Let `G^` be the group of complex characters of `G`, and send a subgroup `H` to the subgroup
`H^⊥ ≤ G^` of characters trivial on `H`. This is a bijection between the subgroups of `G` and
those of `G^` (Mathlib's `CommGroup.subgroupOrderIsoSubgroupMonoidHom`), with `H^⊥ ≃ G ⧸ H` and
`G^ ⧸ H^⊥ ≃ H` (`CommGroup.nonempty_subgroupOrderIsoSubgroupMonoidHom_mulEquiv_quotient` and
`CommGroup.nonempty_quotient_subgroupOrderIsoSubgroupMonoidHom_mulEquiv`). So it carries the
subgroups counted by `hallNumber G A B` onto those counted by `hallNumber G^ B A`, and
`G^ ≃ G` finishes the proof. Mathlib's character duality is multiplicative, so the count is
transported through `Multiplicative G`.

For associativity, both sides of the general identity count the chains `K ≤ L ≤ G` of the
prescribed types: by the correspondence theorem (`QuotientAddGroup.comapMk'OrderIso`) the
subgroups of `G ⧸ K` are the images of the subgroups `L ≥ K`, with `(G ⧸ K) ⧸ (L ⧸ K) ≃ G ⧸ L`,
and the subgroups of `L` are the subgroups of `G` below `L`. For the standard representatives,
a group `Q` with a nonzero Hall number with respect to `A_μ` and `A_ν` has order
`p ^ (|μ| + |ν|)`, so it is isomorphic to `A_β` for exactly one partition `β` of `|μ| + |ν|`, and
then its Hall number is `G^β_{μν}(p)`. So sorting the chains by the type of `A_λ ⧸ K`, resp. of
`L`, turns the general identity into the one for Hall coefficients.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Theorem 2.6 i) and its proof,
  for nilpotent modules over `𝔽_q[t]` with the transpose in place of characters, and
  Proposition 1.1 (Ringel) and its proof, associativity for any finitary abelian category.
-/

public section

namespace TauCeti

/-- The Hall number of `G` with respect to `A` and `B`: the number of subgroups `H` of `G` with
`G ⧸ H ≃+ A` and `H ≃+ B`, as a `Nat.card` (so `0` when there are infinitely many). -/
noncomputable def hallNumber (G A B : Type*) [AddCommGroup G] [AddGroup A] [AddGroup B] : ℕ :=
  Nat.card {H : AddSubgroup G // Nonempty ((G ⧸ H) ≃+ A) ∧ Nonempty (H ≃+ B)}

/-- Unfolds `TauCeti.hallNumber` to the count of subgroups it is defined as. -/
theorem hallNumber_def (G A B : Type*) [AddCommGroup G] [AddGroup A] [AddGroup B] :
    hallNumber G A B =
      Nat.card {H : AddSubgroup G // Nonempty ((G ⧸ H) ≃+ A) ∧ Nonempty (H ≃+ B)} :=
  (rfl)

/-- A nonzero Hall number forces the ambient order to be the product of the orders of
the two factors. -/
theorem card_eq_mul_of_hallNumber_ne_zero {G A B : Type*} [AddCommGroup G] [AddGroup A]
    [AddGroup B] (h : hallNumber G A B ≠ 0) : Nat.card G = Nat.card A * Nat.card B := by
  rw [hallNumber_def] at h
  obtain ⟨H, ⟨e⟩, ⟨f⟩⟩ := (Nat.card_ne_zero.mp h).1
  rw [H.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_congr e.toEquiv,
    Nat.card_congr f.toEquiv]

open Classical in
/-- With a trivial quotient type `A`, the only candidate subgroup is `⊤`, so the Hall number is
`1` if `G ≃+ B` and `0` otherwise. -/
theorem hallNumber_of_subsingleton_left (G A B : Type*) [AddCommGroup G] [AddGroup A]
    [AddGroup B] [Subsingleton A] :
    hallNumber G A B = if Nonempty (G ≃+ B) then 1 else 0 := by
  have : Unique A := uniqueOfSubsingleton 0
  have hQ (H : AddSubgroup G) : Nonempty ((G ⧸ H) ≃+ A) ↔ H = ⊤ := by
    rw [← QuotientAddGroup.subsingleton_iff]
    refine ⟨fun ⟨e⟩ ↦ e.toEquiv.subsingleton, fun h ↦ ?_⟩
    have : Unique (G ⧸ H) := uniqueOfSubsingleton 0
    exact ⟨AddEquiv.ofUnique⟩
  rw [hallNumber_def]
  simp_rw [hQ]
  split_ifs with hB
  · obtain ⟨e⟩ := hB
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨⊤, rfl, ⟨AddSubgroup.topEquiv.trans e⟩⟩, ?_⟩
    rintro ⟨H, rfl, -⟩
    rfl
  · have : IsEmpty {H : AddSubgroup G // H = ⊤ ∧ Nonempty (H ≃+ B)} :=
      ⟨fun ⟨_, rfl, ⟨e⟩⟩ ↦ hB ⟨AddSubgroup.topEquiv.symm.trans e⟩⟩
    exact Nat.card_of_isEmpty

open Classical in
/-- With a trivial subgroup type `B`, the only candidate subgroup is `⊥`, so the Hall number is
`1` if `G ≃+ A` and `0` otherwise. Here `G` may be infinite, so this does not follow from
`TauCeti.hallNumber_comm`. -/
theorem hallNumber_of_subsingleton_right (G A B : Type*) [AddCommGroup G] [AddGroup A]
    [AddGroup B] [Subsingleton B] :
    hallNumber G A B = if Nonempty (G ≃+ A) then 1 else 0 := by
  have : Unique B := uniqueOfSubsingleton 0
  have hS (H : AddSubgroup G) : Nonempty (H ≃+ B) ↔ H = ⊥ := by
    refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨AddEquiv.ofUnique⟩⟩
    have := e.toEquiv.subsingleton
    exact H.eq_bot_of_subsingleton
  rw [hallNumber_def]
  simp_rw [hS]
  split_ifs with hA
  · obtain ⟨e⟩ := hA
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨⊥, ⟨QuotientAddGroup.quotientBot.trans e⟩, rfl⟩, ?_⟩
    rintro ⟨H, -, rfl⟩
    rfl
  · have : IsEmpty {H : AddSubgroup G // Nonempty ((G ⧸ H) ≃+ A) ∧ H = ⊥} :=
      ⟨fun ⟨_, ⟨e⟩, h⟩ ↦ hA (by subst h; exact ⟨QuotientAddGroup.quotientBot.symm.trans e⟩)⟩
    exact Nat.card_of_isEmpty

/-- Hall numbers only depend on the isomorphism types of the three groups. -/
theorem hallNumber_congr {G G' A A' B B' : Type*} [AddCommGroup G] [AddCommGroup G']
    [AddGroup A] [AddGroup A'] [AddGroup B] [AddGroup B'] (e : G ≃+ G')
    (eA : A ≃+ A') (eB : B ≃+ B') : hallNumber G A B = hallNumber G' A' B' := by
  refine Nat.card_congr <| (AddEquiv.mapAddSubgroup e).toEquiv.subtypeEquiv fun H ↦ ?_
  have eQ : G ⧸ H ≃+ G' ⧸ AddEquiv.mapAddSubgroup e H := QuotientAddGroup.congr H _ e rfl
  have eH : H ≃+ AddEquiv.mapAddSubgroup e H := e.addSubgroupMap H
  exact and_congr
    (Nonempty.congr (fun f ↦ eQ.symm.trans (f.trans eA)) fun f ↦ eQ.trans (f.trans eA.symm))
    (Nonempty.congr (fun f ↦ eH.symm.trans (f.trans eB)) fun f ↦ eH.trans (f.trans eB.symm))

/-- The Hall number of `G`, counted through the subgroups of `Multiplicative G`. -/
private theorem hallNumber_eq_natCard_subgroup (G A B : Type*) [AddCommGroup G] [AddGroup A]
    [AddGroup B] :
    hallNumber G A B = Nat.card {H : Subgroup (Multiplicative G) //
      Nonempty ((Multiplicative G ⧸ H) ≃* Multiplicative A) ∧
        Nonempty (H ≃* Multiplicative B)} :=
  -- `Multiplicative G ⧸ H.toSubgroup` and `H.toSubgroup` are `Multiplicative (G ⧸ H)` and
  -- `Multiplicative H` by definition, so `AddEquiv.toMultiplicative` matches the conditions.
  Nat.card_congr <| AddSubgroup.toSubgroup.toEquiv.subtypeEquiv fun _ ↦
    and_congr AddEquiv.toMultiplicative.nonempty_congr AddEquiv.toMultiplicative.nonempty_congr

/-- **Symmetry of Hall numbers.** In a finite commutative group `G` there are as many subgroups
`H` with `G ⧸ H ≃+ A` and `H ≃+ B` as with `G ⧸ H ≃+ B` and `H ≃+ A`. -/
theorem hallNumber_comm (G A B : Type*) [AddCommGroup G] [AddGroup A] [AddGroup B]
    [Finite G] : hallNumber G A B = hallNumber G B A := by
  have : NeZero ((Monoid.exponent (Multiplicative G) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  -- `Φ` sends a subgroup to the characters trivial on it.
  let Φ := CommGroup.subgroupOrderIsoSubgroupMonoidHom (Multiplicative G) ℂ
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative G) ℂ
  calc hallNumber G A B
      = Nat.card {K : Subgroup (Multiplicative G →* ℂˣ) //
          Nonempty (((Multiplicative G →* ℂˣ) ⧸ K) ≃* Multiplicative B) ∧
            Nonempty (K ≃* Multiplicative A)} := by
        rw [hallNumber_eq_natCard_subgroup]
        refine Nat.card_congr <| (Φ.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun H ↦ ?_
        obtain ⟨eK⟩ :=
          CommGroup.nonempty_subgroupOrderIsoSubgroupMonoidHom_mulEquiv_quotient ℂ H
        obtain ⟨eQ⟩ :=
          CommGroup.nonempty_quotient_subgroupOrderIsoSubgroupMonoidHom_mulEquiv ℂ H
        exact and_comm.trans <| and_congr
          (Nonempty.congr eQ.trans eQ.symm.trans) (Nonempty.congr eK.trans eK.symm.trans)
    -- `Multiplicative (Additive G^)` is `G^` by definition.
    _ = hallNumber (Additive (Multiplicative G →* ℂˣ)) B A :=
        (hallNumber_eq_natCard_subgroup (Additive (Multiplicative G →* ℂˣ)) B A).symm
    _ = hallNumber G B A :=
        hallNumber_congr (MulEquiv.toAdditiveLeft e) (AddEquiv.refl B) (AddEquiv.refl A)

/-- **Correspondence theorem for Hall numbers of a quotient.** The subgroups `L'` of `G ⧸ K`
counted by `hallNumber (G ⧸ K) A B` correspond to the subgroups `L` of `G` containing `K` with
`G ⧸ L ≃+ A` and `L ⧸ K ≃+ B`. -/
theorem hallNumber_quotient_eq_natCard {G : Type*} [AddCommGroup G] (A B : Type*) [AddGroup A]
    [AddGroup B] (K : AddSubgroup G) :
    hallNumber (G ⧸ K) A B = Nat.card {L : AddSubgroup G //
      K ≤ L ∧ Nonempty ((G ⧸ L) ≃+ A) ∧ Nonempty ((L ⧸ K.addSubgroupOf L) ≃+ B)} := by
  rw [hallNumber_def]
  -- `L ↦ L.map (mk' K)` identifies the subgroups `L ≥ K` with the subgroups of `G ⧸ K`.
  refine Nat.card_congr <| (((QuotientAddGroup.comapMk'OrderIso K).symm.toEquiv.subtypeEquiv
    fun L ↦ ?_).symm.trans (Equiv.subtypeSubtypeEquivSubtypeInter (K ≤ ·) _))
  have eQ : (G ⧸ K) ⧸ L.val.map (QuotientAddGroup.mk' K) ≃+ G ⧸ L.val :=
    QuotientAddGroup.quotientQuotientEquivQuotient K L.val L.property
  -- The image of `L` in `G ⧸ K` is `L ⧸ K`, by the first isomorphism theorem for `L → G ⧸ K`.
  have eL : L.val.map (QuotientAddGroup.mk' K) ≃+ L.val ⧸ K.addSubgroupOf L.val :=
    AddEquiv.toMultiplicative.symm (Subgroup.quotientSubgroupOfMulEquivMap
      (AddSubgroup.toSubgroup K) (AddSubgroup.toSubgroup L.val)).symm
  exact and_congr (Nonempty.congr eQ.trans eQ.symm.trans) (Nonempty.congr eL.trans eL.symm.trans)

/-- **Correspondence theorem for Hall numbers of a subgroup.** The subgroups of `L` counted by
`hallNumber L B C` correspond to the subgroups `K` of `G` contained in `L` with `L ⧸ K ≃+ B` and
`K ≃+ C`. -/
theorem hallNumber_addSubgroup_eq_natCard {G : Type*} [AddCommGroup G] (B C : Type*) [AddGroup B]
    [AddGroup C] (L : AddSubgroup G) :
    hallNumber L B C = Nat.card {K : AddSubgroup G //
      K ≤ L ∧ Nonempty ((L ⧸ K.addSubgroupOf L) ≃+ B) ∧ Nonempty (K ≃+ C)} := by
  rw [hallNumber_def]
  refine Nat.card_congr <| (((AddSubgroup.MapSubtype.orderIso L).symm.toEquiv.subtypeEquiv
    fun K ↦ ?_).symm.trans (Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ L) _))
  have eK : K.val.addSubgroupOf L ≃+ K.val := AddSubgroup.addSubgroupOfEquivOfLe K.property
  rw [OrderIso.coe_toEquiv, AddSubgroup.MapSubtype.orderIso_symm_apply]
  exact and_congr Iff.rfl (Nonempty.congr eK.trans eK.symm.trans)

/-- **Associativity of Hall numbers**, for a commutative group `G` with finitely many
subgroups. Both sides count the chains `K ≤ L ≤ G` with `K ≃+ C`, `L ⧸ K ≃+ B` and `G ⧸ L ≃+ A`,
the left side sorted by `K` and the right side by `L`. -/
theorem finsum_hallNumber_quotient_eq_finsum_hallNumber {G : Type*} [AddCommGroup G]
    [Finite (AddSubgroup G)]
    (A B C : Type*) [AddGroup A] [AddGroup B] [AddGroup C] :
    ∑ᶠ (K : AddSubgroup G) (_ : Nonempty (K ≃+ C)), hallNumber (G ⧸ K) A B =
      ∑ᶠ (L : AddSubgroup G) (_ : Nonempty ((G ⧸ L) ≃+ A)), hallNumber L B C := by
  classical
  have := Fintype.ofFinite (AddSubgroup G)
  simp only [finsum_eq_sum_of_fintype, finsum_eq_if, ← Finset.sum_filter,
    hallNumber_quotient_eq_natCard, hallNumber_addSubgroup_eq_natCard, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  -- Both sides count the pairs `K ≤ L` with `L ⧸ K ≃+ B`, with `K ≃+ C` and `G ⧸ L ≃+ A`.
  convert Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun K L : AddSubgroup G ↦ K ≤ L ∧ Nonempty ((L ⧸ K.addSubgroupOf L) ≃+ B)) using 3 <;>
    ext <;>
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, Finset.mem_filter,
      Finset.mem_univ, true_and] <;> tauto

/-- Macdonald's Hall number `G^λ_{μν}(p)`: the number of subgroups `H` of the standard
representative of the class `λ` with `H` isomorphic to the representative of `ν` and quotient
isomorphic to the representative of `μ`. The second class is the cotype (quotient), the third
the type (subgroup). -/
noncomputable def hallCoeff (p : ℕ) (lam mu nu : FinAbPGroupClass) : ℕ :=
  hallNumber (lam.toGroup p) (mu.toGroup p) (nu.toGroup p)

/-- Unfolds `TauCeti.hallCoeff` to the Hall number of the standard representatives. -/
theorem hallCoeff_def (p : ℕ) (lam mu nu : FinAbPGroupClass) :
    hallCoeff p lam mu nu = hallNumber (lam.toGroup p) (mu.toGroup p) (nu.toGroup p) :=
  (rfl)

/-- **Symmetry of Hall numbers.** `G^λ_{μν}(p) = G^λ_{νμ}(p)`. -/
theorem hallCoeff_comm (p : ℕ) [NeZero p] (lam mu nu : FinAbPGroupClass) :
    hallCoeff p lam mu nu = hallCoeff p lam nu mu :=
  hallNumber_comm _ _ _

/-- `G^λ_{μν}(p)` vanishes unless `|λ| = |μ| + |ν|`: a subgroup of type `ν` and cotype `μ` in
`A_λ` forces `p ^ |λ| = p ^ |μ| * p ^ |ν|`. -/
theorem fst_eq_add_of_hallCoeff_ne_zero {p : ℕ} (hp : 1 < p) {lam mu nu : FinAbPGroupClass}
    (h : hallCoeff p lam mu nu ≠ 0) : lam.1 = mu.1 + nu.1 :=
  Nat.pow_right_injective hp <| by
    rw [hallCoeff_def] at h
    have hcard := card_eq_mul_of_hallNumber_ne_zero h
    rwa [FinAbPGroupClass.card_toGroup, FinAbPGroupClass.card_toGroup,
      FinAbPGroupClass.card_toGroup, ← pow_add] at hcard

/-- The Hall coefficient with trivial cotype: the only subgroup of `A_λ` with trivial quotient
is `A_λ` itself, so `G^λ_{∅ν}(p)` is `1` if `λ = ν` and `0` otherwise. -/
@[simp]
theorem hallCoeff_zero_left {p : ℕ} (hp : 1 < p) (lam nu : FinAbPGroupClass) :
    hallCoeff p lam 0 nu = if lam = nu then 1 else 0 := by
  simp only [hallCoeff_def, hallNumber_of_subsingleton_left,
    FinAbPGroupClass.nonempty_addEquiv_toGroup_iff hp]

/-- The Hall coefficient with trivial type: the only trivial subgroup of `A_λ` has quotient `A_λ`,
so `G^λ_{μ∅}(p)` is `1` if `λ = μ` and `0` otherwise. -/
@[simp]
theorem hallCoeff_zero_right {p : ℕ} (hp : 1 < p) (lam mu : FinAbPGroupClass) :
    hallCoeff p lam mu 0 = if lam = mu then 1 else 0 := by
  have : NeZero p := ⟨by omega⟩
  rw [hallCoeff_comm, hallCoeff_zero_left hp]

/-- **Column bound for Hall numbers.** If `G^λ_{μν}(p) ≠ 0`, then for every `k` the first `k`
columns of the Young diagram of `λ` have at most as many cells as those of `μ` and `ν` together:
`∑ᵢ min k λᵢ ≤ ∑ᵢ min k μᵢ + ∑ᵢ min k νᵢ`. For `k = 1` this bounds the number of parts of `λ`, the
rank of `A_λ`, by the sum of the ranks of a subgroup and its quotient. -/
theorem sum_map_min_parts_le_add_of_hallCoeff_ne_zero {p : ℕ} (hp : 1 < p)
    {lam mu nu : FinAbPGroupClass} (h : hallCoeff p lam mu nu ≠ 0) (k : ℕ) :
    (lam.2.parts.map (min k)).sum ≤
      (mu.2.parts.map (min k)).sum + (nu.2.parts.map (min k)).sum := by
  have : NeZero p := ⟨by omega⟩
  rw [hallCoeff_def, hallNumber_def] at h
  obtain ⟨H, ⟨e⟩, ⟨f⟩⟩ := (Nat.card_ne_zero.1 h).1
  -- The `p ^ k`-torsion of `H → A_λ → A_λ ⧸ H` is exact, so `|A_λ[p^k]|` divides the product of
  -- the orders of `H[p^k]` and `(A_λ ⧸ H)[p^k]`.
  have hdvd := AddMonoidHom.card_dvd_card_mul_card_of_ker_le_range
    (torsionByMap ((p ^ k : ℕ) : ℤ) H.toIntSubmodule.subtype).toAddMonoidHom
    (torsionByMap ((p ^ k : ℕ) : ℤ) H.toIntSubmodule.mkQ).toAddMonoidHom
    fun x hx ↦ (exact_torsionByMap (LinearMap.exact_subtype_mkQ _)
      H.toIntSubmodule.injective_subtype x).1 hx
  have hG := FinAbPGroupClass.card_torsionBy_pow (p := p) lam k
  have hH := (Nat.card_congr (f.torsionByCongr ((p ^ k : ℕ) : ℤ)).toEquiv).trans
    (FinAbPGroupClass.card_torsionBy_pow nu k)
  have hQ := (Nat.card_congr (e.torsionByCongr ((p ^ k : ℕ) : ℤ)).toEquiv).trans
    (FinAbPGroupClass.card_torsionBy_pow mu k)
  rw [add_comm, ← Nat.pow_dvd_pow_iff_le_right hp, pow_add, ← hG, ← hH, ← hQ]
  -- `hdvd` is about the submodule `H.toIntSubmodule` and `Submodule.torsionBy ℤ`, the goal about
  -- `H` and `AddSubgroup.torsionBy`, which is defined as the underlying additive subgroup.
  exact hdvd

/-- If every subgroup of type `ν` in the group of type `λ` has cotype `μ`, then `G^λ_{μν}(p)` is
the number of all subgroups of type `ν`. The hypothesis is stated through the Hall coefficients:
`G^λ_{κν}(p)` can be nonzero only for `κ = μ`. If there is no subgroup of type `ν`, both sides
are `0`. -/
theorem hallCoeff_eq_natCard_addSubgroup_of_forall_eq {p : ℕ} (hp : p.Prime)
    {lam mu nu : FinAbPGroupClass} (h : ∀ κ, hallCoeff p lam κ nu ≠ 0 → κ = mu) :
    hallCoeff p lam mu nu =
      Nat.card {H : AddSubgroup (lam.toGroup p) // Nonempty (H ≃+ nu.toGroup p)} := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [hallCoeff_def, hallNumber_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun H ↦ and_iff_right_of_imp fun hH ↦ ?_)
  obtain ⟨κ, hκ⟩ := FinAbPGroupClass.exists_nonempty_addEquiv_toGroup hp (lam.toGroup p ⧸ H)
    ((IsAddPGroup.of_card (FinAbPGroupClass.card_toGroup p lam)).to_quotient H)
  have hne : hallCoeff p lam κ nu ≠ 0 := by
    rw [hallCoeff_def, hallNumber_def]
    exact Nat.card_ne_zero.2 ⟨⟨⟨H, hκ, hH⟩⟩, inferInstance⟩
  exact h κ hne ▸ hκ

open Classical in
/-- Sorting by type: the Hall number of a commutative group `Q` with respect to the
representatives of `μ` and `ν` is the Hall coefficient `G^β_{μν}(p)` of the type `β` of `Q`, where
only the partitions `β` of `|μ| + |ν|` need to be searched (both sides vanish when `Q` is not
isomorphic to such a representative). -/
theorem sum_ite_hallCoeff_eq_hallNumber {p : ℕ} (hp : p.Prime) (Q : Type*) [AddCommGroup Q]
    (mu nu : FinAbPGroupClass) :
    ∑ β : Nat.Partition (mu.1 + nu.1),
        (if Nonempty (Q ≃+ FinAbPGroupClass.toGroup p ⟨_, β⟩) then hallCoeff p ⟨_, β⟩ mu nu
          else 0) =
      hallNumber Q (mu.toGroup p) (nu.toGroup p) := by
  set h := hallNumber Q (mu.toGroup p) (nu.toGroup p)
  have hterm (β : Nat.Partition (mu.1 + nu.1)) :
      (if Nonempty (Q ≃+ FinAbPGroupClass.toGroup p ⟨_, β⟩) then hallCoeff p ⟨_, β⟩ mu nu
        else 0) = if Nonempty (Q ≃+ FinAbPGroupClass.toGroup p ⟨_, β⟩) then h else 0 := by
    split_ifs with hβ
    · obtain ⟨e⟩ := hβ
      exact hallNumber_congr e.symm (AddEquiv.refl _) (AddEquiv.refl _)
    · rfl
  simp_rw [hterm]
  rcases eq_or_ne h 0 with h0 | h0
  · simp [h0]
  -- A nonzero Hall number forces `|Q| = p ^ (|μ| + |ν|)`, so `Q` is a finite `p`-group whose
  -- type is a partition of `|μ| + |ν|`, and that partition is the only one isomorphic to `Q`.
  have hcard : Nat.card Q = p ^ (mu.1 + nu.1) := by
    rw [card_eq_mul_of_hallNumber_ne_zero h0, FinAbPGroupClass.card_toGroup,
      FinAbPGroupClass.card_toGroup, pow_add]
  obtain ⟨β₀, ⟨e⟩, huniq⟩ := FinAbPGroupClass.existsUnique_partition_nonempty_addEquiv hp hcard
  have hiff (β : Nat.Partition (mu.1 + nu.1)) :
      Nonempty (Q ≃+ FinAbPGroupClass.toGroup p ⟨_, β⟩) ↔ β₀ = β :=
    ⟨fun hf ↦ (huniq _ hf).symm, fun hβ ↦ hβ ▸ ⟨e⟩⟩
  simp_rw [hiff]
  simp

/-- **Associativity of Hall numbers.** For a prime `p` and classes `λ`, `μ`, `ν`, `ρ`,
`∑_β G^β_{μν}(p) G^λ_{βρ}(p) = ∑_γ G^λ_{μγ}(p) G^γ_{νρ}(p)`, where `β` runs over the partitions of
`|μ| + |ν|` and `γ` over those of `|ν| + |ρ|`. Both sides count the chains `K ≤ L ≤ A_λ` with
`K ≃+ A_ρ`, `L ⧸ K ≃+ A_ν` and `A_λ ⧸ L ≃+ A_μ`. -/
theorem hallCoeff_assoc {p : ℕ} (hp : p.Prime) (lam mu nu rho : FinAbPGroupClass) :
    ∑ β : Nat.Partition (mu.1 + nu.1), hallCoeff p ⟨_, β⟩ mu nu * hallCoeff p lam ⟨_, β⟩ rho =
      ∑ γ : Nat.Partition (nu.1 + rho.1),
        hallCoeff p lam mu ⟨_, γ⟩ * hallCoeff p ⟨_, γ⟩ nu rho := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  set G := lam.toGroup p
  have := Fintype.ofFinite (AddSubgroup G)
  have hcount (A B : FinAbPGroupClass) : hallCoeff p lam A B = ∑ H : AddSubgroup G,
      if Nonempty ((G ⧸ H) ≃+ A.toGroup p) ∧ Nonempty (H ≃+ B.toGroup p) then 1 else 0 := by
    rw [hallCoeff_def, hallNumber_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_filter]
  have key := finsum_hallNumber_quotient_eq_finsum_hallNumber (G := G) (mu.toGroup p)
    (nu.toGroup p) (rho.toGroup p)
  simp only [finsum_eq_sum_of_fintype, finsum_eq_if] at key
  calc _ = ∑ K : AddSubgroup G, if Nonempty (K ≃+ rho.toGroup p) then
          hallNumber (G ⧸ K) (mu.toGroup p) (nu.toGroup p) else 0 := by
        -- Sort the subgroups `K` counted by `G^λ_{βρ}(p)` by the type `β` of `A_λ ⧸ K`.
        simp_rw [hcount, Finset.mul_sum, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ ↦ ?_
        by_cases hK : Nonempty (K ≃+ rho.toGroup p)
        · simp only [hK, and_true, ite_true]
          exact sum_ite_hallCoeff_eq_hallNumber hp _ mu nu
        · simp [hK]
    _ = ∑ L : AddSubgroup G, if Nonempty ((G ⧸ L) ≃+ mu.toGroup p) then
          hallNumber L (nu.toGroup p) (rho.toGroup p) else 0 := key
    _ = _ := by
        -- Sort the subgroups `L` counted by `G^λ_{μγ}(p)` by their type `γ`.
        simp_rw [hcount, Finset.sum_mul, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        by_cases hL : Nonempty ((G ⧸ L) ≃+ mu.toGroup p)
        · simp only [hL, true_and, ite_true]
          exact (sum_ite_hallCoeff_eq_hallNumber hp _ nu rho).symm
        · simp [hL]

end TauCeti
