/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.TopBranchedCover.Deck
public import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Iso

import TauCeti.GroupTheory.GroupAction.Free

/-!
# Automorphism groups of analytic Belyi pairs

Since every homeomorphism over the sphere is holomorphic, the automorphisms of a pair are the deck
transformations of its Belyi map (`TauCeti.AnalyticBelyiPair.isoMulEquivDeck`). These restrict to
the deck transformations of the attached cover of `ℂ ∖ {0, 1}`
(`TauCeti.AnalyticBelyiPair.isoMulEquivDeckRestrict`), and those are the automorphisms of its
monodromy triple. So the automorphism group of a pair is the automorphism group of its monodromy
triple, for any numbering of the fibre over `1/2`
(`TauCeti.AnalyticBelyiPair.isoMulEquivAutomorphismGroup`), and a pair has as many automorphisms
as its degree exactly when its triple is regular.

## Main declarations

* `TauCeti.AnalyticBelyiPair.Iso.natCard_dvd_degree`: the order of the automorphism group
  `P.Iso P` divides the degree of `P`.
* `TauCeti.AnalyticBelyiPair.isoMulEquivDeck`: the automorphisms of a pair are the deck
  transformations of its Belyi map.
* `TauCeti.AnalyticBelyiPair.isoMulEquivDeckRestrict`: the automorphisms of a pair are the deck
  transformations of its cover of `ℂ ∖ {0, 1}`.
* `TauCeti.AnalyticBelyiPair.isoMulEquivAutomorphismGroup`: the automorphism group of a pair is
  the automorphism group of its monodromy triple.
* `TauCeti.AnalyticBelyiPair.isRegular_monodromyTriple_iff_natCard_iso`: the monodromy triple is
  regular exactly when the pair has as many automorphisms as its degree.
-/

public noncomputable section

open Function OnePoint Set Topology

open scoped Manifold

universe u

namespace TauCeti

open RiemannSurface ThricePuncturedSphere

namespace AnalyticBelyiPair.Iso

variable {P : AnalyticBelyiPair.{u}}

/-- **The automorphism group of an analytic Belyi pair**: its automorphisms form a group under
composition, `e * e'` being `e'` followed by `e`. It is finite, with order dividing the degree
(`TauCeti.AnalyticBelyiPair.Iso.natCard_dvd_degree`). -/
instance : Group (P.Iso P) where
  mul e e' := e'.trans e
  one := .refl P
  inv := Iso.symm
  mul_assoc e e' e'' := (trans_assoc e'' e' e).symm
  one_mul := trans_refl
  mul_one := refl_trans
  inv_mul_cancel := self_trans_symm

theorem one_def : (1 : P.Iso P) = .refl P :=
  (rfl)

theorem mul_def (e e' : P.Iso P) : e * e' = e'.trans e :=
  (rfl)

theorem inv_def (e : P.Iso P) : e⁻¹ = e.symm :=
  (rfl)

@[simp]
theorem one_apply (x : P.X) : (1 : P.Iso P) x = x :=
  refl_apply x

@[simp]
theorem mul_apply (e e' : P.Iso P) (x : P.X) : (e * e') x = e (e' x) :=
  trans_apply e' e x

@[simp]
theorem inv_apply (e : P.Iso P) (x : P.X) : e⁻¹ x = e.symm x :=
  (rfl)

/-- Automorphisms of an analytic Belyi pair act on every fibre of its restricted cover by
evaluation. -/
instance instMulActionRestrictFiber (P : AnalyticBelyiPair.{u}) (b : ThricePuncturedSphere) :
    MulAction (P.Iso P) (P.restrict ⁻¹' {b}) where
  smul e x := ⟨e.restrict x, by simpa only [Set.mem_preimage, Set.mem_singleton_iff,
    restrict_restrict] using x.property⟩
  one_smul x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (coe_restrict_apply (1 : P.Iso P) x).trans (one_apply (P := P) (x : P.X))
  mul_smul e e' x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (coe_restrict_apply (e * e') x).trans <| (mul_apply e e' x).trans <|
      (congrArg e (coe_restrict_apply e' x).symm).trans (coe_restrict_apply e (e'.restrict x)).symm

/-- On underlying points, the action on a fibre of the restricted cover is evaluation of the
automorphism. -/
@[simp]
theorem coe_smul (b : ThricePuncturedSphere) (e : P.Iso P) (x : P.restrict ⁻¹' {b}) :
    ((e • x : P.restrict ⁻¹' {b}) : P.X) = e x :=
  coe_restrict_apply e x

/-- The action of the automorphism group of an analytic Belyi pair on every fibre of its
restricted cover is free. -/
instance instIsCancelSMulRestrictFiber (P : AnalyticBelyiPair.{u}) (b : ThricePuncturedSphere) :
    IsCancelSMul (P.Iso P) (P.restrict ⁻¹' {b}) where
  right_cancel' e e' x h := eq_of_apply_eq x <| by
    simpa only [coe_smul] using congrArg (fun y : P.restrict ⁻¹' {b} ↦ (y : P.X)) h

/-- **The order of the automorphism group of an analytic Belyi pair divides its degree.** -/
theorem natCard_dvd_degree : Nat.card (P.Iso P) ∣ degree P.β := by
  have := (P.finite_restrict_preimage_singleton basePt).to_subtype
  rw [← P.ncard_restrict_preimage_singleton basePt, ← Nat.card_coe_set_eq]
  exact MulAction.natCard_dvd_natCard_of_isCancelSMul

end AnalyticBelyiPair.Iso

/-! ### Automorphisms, deck transformations and the monodromy triple -/

namespace AnalyticBelyiPair

section Deck

variable (P : AnalyticBelyiPair.{u})

/-- **The automorphisms of an analytic Belyi pair are the deck transformations of its Belyi
map**, the homeomorphisms of the surface over the sphere: these are automatically biholomorphic
(`TauCeti.AnalyticBelyiPair.Iso.ofHomeomorph`). -/
def isoMulEquivDeck : P.Iso P ≃* deck P.β where
  toFun e := ⟨e.toHomeomorph, deck.mem_iff.2 (by simpa only [Iso.coe_toHomeomorph] using e.β_comp)⟩
  invFun φ := .ofHomeomorph φ.val (congrFun φ.property)
  left_inv e := Iso.ext fun _ ↦ by simp
  right_inv φ := Subtype.ext <| Homeomorph.ext fun _ ↦ by simp
  map_mul' e e' := Subtype.ext <| Homeomorph.ext fun x ↦ by simp [Homeomorph.mul_apply]

/-- The deck transformation of an automorphism of a pair is the automorphism. -/
@[simp]
theorem coe_isoMulEquivDeck_apply (e : P.Iso P) : ⇑(P.isoMulEquivDeck e : P.X ≃ₜ P.X) = e :=
  e.coe_toHomeomorph

/-- The automorphism of a pair given by a deck transformation of its Belyi map is the deck
transformation. -/
@[simp]
theorem coe_isoMulEquivDeck_symm_apply (φ : deck P.β) :
    ⇑(P.isoMulEquivDeck.symm φ) = (φ : P.X ≃ₜ P.X) :=
  Iso.coe_ofHomeomorph _ _

/-- Conjugation by `e : P.Iso Q` identifies the automorphism groups `P.Iso P` and `Q.Iso Q`. -/
def Iso.autMulEquiv {P Q : AnalyticBelyiPair.{u}} (e : P.Iso Q) : P.Iso P ≃* Q.Iso Q :=
  P.isoMulEquivDeck.trans <|
    (Deck.conjMulEquiv e.toHomeomorph (fun x ↦ by simp)).trans Q.isoMulEquivDeck.symm

/-- Conjugating an automorphism by `e : P ≅ Q` evaluates as `e ∘ f ∘ e.symm`. -/
@[simp] theorem Iso.autMulEquiv_apply {P Q : AnalyticBelyiPair.{u}} (e : P.Iso Q) (f : P.Iso P)
    (y : Q.X) : e.autMulEquiv f y = e (f (e.symm y)) := by
  simp [autMulEquiv]

/-- The inverse of `autMulEquiv` evaluates as `e.symm ∘ g ∘ e`. -/
@[simp] theorem Iso.autMulEquiv_symm_apply {P Q : AnalyticBelyiPair.{u}} (e : P.Iso Q)
    (g : Q.Iso Q) (x : P.X) : e.autMulEquiv.symm g x = e.symm (g (e x)) := by
  simp [autMulEquiv]

/-- Isomorphic analytic Belyi pairs have automorphism groups of the same cardinality. -/
theorem Iso.natCard_iso_eq {P Q : AnalyticBelyiPair.{u}} (e : P.Iso Q) :
    Nat.card (P.Iso P) = Nat.card (Q.Iso Q) :=
  Nat.card_congr e.autMulEquiv.toEquiv

/-- **The automorphisms of an analytic Belyi pair are the deck transformations of its cover of
`ℂ ∖ {0, 1}`.** An automorphism goes to its restriction to the points over `ℂ ∖ {0, 1}`
(`TauCeti.AnalyticBelyiPair.coe_isoMulEquivDeckRestrict_apply`). It is the composite of
`TauCeti.AnalyticBelyiPair.isoMulEquivDeck` and the restriction of deck transformations of the
underlying topological branched cover (`TauCeti.TopBranchedCover.deckMulEquivDeckRestrict`). -/
def isoMulEquivDeckRestrict : P.Iso P ≃* deck P.restrict :=
  P.isoMulEquivDeck.trans <|
    (P.toTopBranchedCover rfl).deckMulEquivDeckRestrict.trans <|
      MulEquiv.subgroupCongr (congrArg deck (P.restrict_toTopBranchedCover rfl))

/-- The deck transformation of the cover of `ℂ ∖ {0, 1}` attached to an automorphism of a pair is
the automorphism. -/
@[simp]
theorem coe_isoMulEquivDeckRestrict_apply (e : P.Iso P) (x : P.β ⁻¹' range toOnePoint) :
    ((P.isoMulEquivDeckRestrict e : P.β ⁻¹' range toOnePoint ≃ₜ P.β ⁻¹' range toOnePoint) x :
      P.X) = e x :=
  (TopBranchedCover.coe_deckMulEquivDeckRestrict_apply _ _ _).trans <|
    congrFun (P.coe_isoMulEquivDeck_apply e) _

/-- The automorphism of a pair attached to a deck transformation of its cover of `ℂ ∖ {0, 1}` is
the deck transformation over `ℂ ∖ {0, 1}`. -/
@[simp]
theorem coe_isoMulEquivDeckRestrict_symm_apply (ψ : deck P.restrict)
    (x : P.β ⁻¹' range toOnePoint) :
    P.isoMulEquivDeckRestrict.symm ψ x =
      ((ψ : P.β ⁻¹' range toOnePoint ≃ₜ P.β ⁻¹' range toOnePoint) x : P.X) :=
  (congrFun (P.coe_isoMulEquivDeck_symm_apply _) _).trans <|
    (TopBranchedCover.coe_deckMulEquivDeckRestrict_symm_apply _ _ _).trans <|
      congrArg (fun f => (DFunLike.coe f x : P.X)) (MulEquiv.subgroupCongr_symm_apply _ ψ)

end Deck

section AutomorphismGroup

variable (P : AnalyticBelyiPair.{u}) {n : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin n)

/-- **The automorphism group of an analytic Belyi pair is the automorphism group of its monodromy
triple**, for any numbering `ν` of the fibre over `1/2`. An automorphism goes to the permutation it
induces on the labels (`TauCeti.AnalyticBelyiPair.coe_isoMulEquivAutomorphismGroup_apply`). It is
the composite of three identifications: automorphisms of the pair are the deck transformations of
the Belyi map, these restrict to the deck transformations of the cover of `ℂ ∖ {0, 1}` attached to
the pair (`TauCeti.TopBranchedCover.deckMulEquivDeckRestrict`), and those are the automorphisms of
its monodromy triple (`IsCoveringMap.deckMulEquivAutomorphismGroup`). -/
noncomputable def isoMulEquivAutomorphismGroup :
    P.Iso P ≃* (P.isCoveringMap_restrict.monodromyTriple ν).automorphismGroup :=
  P.isoMulEquivDeckRestrict.trans <| P.isCoveringMap_restrict.deckMulEquivAutomorphismGroup ν

/-- The automorphism of the monodromy triple attached to an automorphism `e` of a pair sends the
label `i` to the label of the image under `e` of the point labelled `i`. -/
@[simp]
theorem coe_isoMulEquivAutomorphismGroup_apply (e : P.Iso P) (i : Fin n) :
    (P.isoMulEquivAutomorphismGroup ν e : Equiv.Perm (Fin n)) i = ν (e • ν.symm i) := by
  refine (IsCoveringMap.coe_deckMulEquivAutomorphismGroup_apply _ _ _ i).trans
    (congrArg ν (Subtype.ext (Subtype.ext ?_)))
  exact (congrArg Subtype.val (deck.fiber_smul_coe _ (ν.symm i))).trans <|
    (P.coe_isoMulEquivDeckRestrict_apply e _).trans (Iso.coe_smul _ e _).symm

/-- The automorphism of a pair attached to an automorphism `τ` of its monodromy triple sends the
point labelled `i` to the point labelled `τ i`. -/
@[simp]
theorem isoMulEquivAutomorphismGroup_symm_smul
    (τ : (P.isCoveringMap_restrict.monodromyTriple ν).automorphismGroup) (i : Fin n) :
    (P.isoMulEquivAutomorphismGroup ν).symm τ • ν.symm i =
      ν.symm ((τ : Equiv.Perm (Fin n)) i) := by
  rw [← ν.symm_apply_apply ((P.isoMulEquivAutomorphismGroup ν).symm τ • ν.symm i),
    ← coe_isoMulEquivAutomorphismGroup_apply, MulEquiv.apply_symm_apply]

variable {P} in
/-- **The monodromy triple of an analytic Belyi pair is regular exactly when the pair has as many
automorphisms as its degree**, the number `n` of points of the fibre over `1/2`. -/
theorem isRegular_monodromyTriple_iff_natCard_iso :
    (P.isCoveringMap_restrict.monodromyTriple ν).IsRegular ↔ Nat.card (P.Iso P) = n := by
  rw [PermutationTriple.isRegular_iff_card_automorphismGroup,
    and_iff_right (P.isCoveringMap_restrict.isConnected_monodromyTriple ν),
    Nat.card_congr (P.isoMulEquivAutomorphismGroup ν).toEquiv]

end AutomorphismGroup

/-- An analytic Belyi pair is *regular* (or *Galois*) when `Nat.card (P.Iso P) = degree P.β`. -/
def IsRegular (P : AnalyticBelyiPair.{u}) : Prop := Nat.card (P.Iso P) = degree P.β

/-- Unfold `AnalyticBelyiPair.IsRegular` to `Nat.card (P.Iso P) = degree P.β`. -/
theorem isRegular_iff {P : AnalyticBelyiPair.{u}} : P.IsRegular ↔ Nat.card (P.Iso P) = degree P.β :=
  Iff.rfl

/-- `P` is regular if and only if its monodromy triple is regular. -/
theorem isRegular_iff_monodromyTriple {P : AnalyticBelyiPair.{u}} {n : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin n) :
    P.IsRegular ↔ (P.isCoveringMap_restrict.monodromyTriple ν).IsRegular := by
  rw [isRegular_iff, P.degree_β_eq_of_restrict_preimage_singleton_equiv ν,
    isRegular_monodromyTriple_iff_natCard_iso]

/-- Passing to the underlying topological branched cover preserves regularity. -/
@[simp] theorem isRegular_toTopBranchedCover {P : AnalyticBelyiPair.{u}} {n : ℕ}
    (h : degree P.β = n) : (P.toTopBranchedCover h).IsRegular ↔ P.IsRegular := by
  have e : P.Iso P ≃* deck (P.toTopBranchedCover h).π := P.isoMulEquivDeck
  rw [TopBranchedCover.isRegular_iff, isRegular_iff, h, Nat.card_congr e.toEquiv]

/-- Regularity of analytic Belyi pairs is invariant under isomorphism. -/
theorem Iso.isRegular_iff {P Q : AnalyticBelyiPair.{u}} (e : P.Iso Q) :
    P.IsRegular ↔ Q.IsRegular := by
  simp only [AnalyticBelyiPair.isRegular_iff, e.natCard_iso_eq, e.degree_eq]

/-! ### Automorphism invariants of isomorphism classes -/

/-- The order of the automorphism group of an isomorphism class of analytic Belyi pairs. -/
def isoClassNatCardAut (n : ℕ) : Quotient (isoSetoid.{u} n) → ℕ :=
  Quotient.lift (fun P ↦ Nat.card (P.val.Iso P.val))
    fun _ _ h ↦ (isoSetoid_r.1 h).elim Iso.natCard_iso_eq

/-- Evaluating `isoClassNatCardAut` on `⟦P⟧` gives `Nat.card (P.val.Iso P.val)`. -/
@[simp] theorem isoClassNatCardAut_mk {n : ℕ} (P : {P : AnalyticBelyiPair.{u} // degree P.β = n}) :
    isoClassNatCardAut n ⟦P⟧ = Nat.card (P.val.Iso P.val) := (rfl)

/-- Regularity on isomorphism classes of degree-`n` analytic Belyi pairs. -/
def IsoClassIsRegular (n : ℕ) : Quotient (isoSetoid.{u} n) → Prop :=
  Quotient.lift (fun P ↦ P.val.IsRegular)
    fun _ _ h ↦ (isoSetoid_r.1 h).elim fun e ↦ propext e.isRegular_iff

/-- Evaluating `IsoClassIsRegular` on `⟦P⟧` recovers `P.val.IsRegular`. -/
@[simp] theorem isoClassIsRegular_mk {n : ℕ} (P : {P : AnalyticBelyiPair.{u} // degree P.β = n}) :
    IsoClassIsRegular n ⟦P⟧ ↔ P.val.IsRegular := Iff.rfl

/-- Forgetting the complex structure matches `isoClassNatCardAut` with `natCardDeck`. -/
@[simp] theorem natCardDeck_toTopBranchedCoverIsoClass {n : ℕ} (P : Quotient (isoSetoid.{u} n)) :
    (toTopBranchedCoverIsoClass n P).natCardDeck = isoClassNatCardAut n P :=
  Quotient.inductionOn P fun P ↦ by
    have e : P.val.Iso P.val ≃* deck (P.val.toTopBranchedCover P.property).π :=
      P.val.isoMulEquivDeck
    simpa using (Nat.card_congr e.toEquiv).symm

/-- Forgetting the complex structure preserves regularity. -/
@[simp] theorem isRegular_toTopBranchedCoverIsoClass {n : ℕ} (P : Quotient (isoSetoid.{u} n)) :
    (toTopBranchedCoverIsoClass n P).IsRegular ↔ IsoClassIsRegular n P :=
  Quotient.inductionOn P fun _ ↦ by simp

end AnalyticBelyiPair

end TauCeti
