/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.RootsOfUnity
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Center
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction

/-!
# Central cocharacters and their restrictions to the roots of unity

Let `G` be an affine group with a split maximal torus `T`, and let `P` be a root datum that is
identified with the root datum of `(G, T)` by a root model. An element `y` of the coweight lattice
of `P` gives a cocharacter `𝔾ₘ → T → G`. This file determines when this cocharacter, or its
restriction to the group `μ_n` of `n`th roots of unity, is central in `G`, and when two elements of
the lattice have the same restriction to `μ_n`.

* The cocharacter of `y` is central exactly when `⟨α, y⟩ = 0` for all roots `α`.
* Its restriction to `μ_n` is central exactly when `n` divides `⟨α, y⟩` for all roots `α`.
* The cocharacters of `y` and `y'` have the same restriction to `μ_n` exactly when
  `y - y' ∈ n Y`. So the homomorphisms `μ_n → T` that extend to `𝔾ₘ` form the group `Y / n Y`.

The method is to evaluate at the universal points of `𝔾ₘ` and `μ_n`, which are the unit `T` of
`k[T, T⁻¹]` and the generator of the group algebra `k[ℤ/n]`. The first has infinite order and the
second has order `n`. The results on the centre are proved over a field, for a connected group,
where the central points of the torus are known.

If the group has the dual root datum `P.flip`, the cocharacters of its torus are the weights of `P`.
For an action of a group `W` that lifts the dual of an action on the based root datum `P`, the last
section computes the action on these cocharacters.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_cocharacter_iff` and
  `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_restrictRootsOfUnity_cocharacter_iff`: the
  criteria for a cocharacter and its restriction to `μ_n` to be central.
* `TauCeti.SplitMaximalTorus.RootModel.restrictRootsOfUnity_cocharacter_eq_iff`: the criterion for
  two cocharacters to have the same restriction to `μ_n`.
* `TauCeti.SplitMaximalTorus.RootModel.cocharacter_injective`: an element of the lattice is
  determined by its cocharacter.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.cocharacter_comp_coordinate`: a lift of the dual
  action acts on the cocharacters of the dual torus as on the weights.
-/

public section

noncomputable section

open WithConv TauCeti.RootsOfUnityGroup

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section CommRing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [CommRing k]
  [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)

/-- The cocharacter of `y`, as a point of the group with values in `k[T, T⁻¹]`, is its value at the
unit `T`. -/
theorem toConv_cocharacter (y : Y) :
    toConv (M.cocharacter y).toAlgHom =
      M.cocharacterPoints y (LaurentPolynomial.genericUnit k) := by
  rw [← M.pointsHom_cocharacter, ← Cocharacter.genericPoint_eq_pointsHom,
    BialgHom.genericPoint_self]

/-- Two cocharacters of the maximal torus have the same restriction to `μ_n` exactly when they are
congruent modulo `n`. -/
theorem restrictRootsOfUnity_cocharacter_eq_iff {n : ℕ} {y y' : Y} :
    (M.cocharacter y).restrictRootsOfUnity n = (M.cocharacter y').restrictRootsOfUnity n ↔
      ∃ z, y - y' = n • z := by
  have : Nontrivial k := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have h : (M.cocharacter y).restrictRootsOfUnity n = (M.cocharacter y').restrictRootsOfUnity n ↔
      ∀ x, (n : ℤ) ∣ P.toLinearMap x (y - y') := by
    rw [← BialgHom.coe_toAlgHom_injective.eq_iff, ← toConv_injective.eq_iff,
      BialgHom.toConv_restrictRootsOfUnity, BialgHom.toConv_restrictRootsOfUnity,
      pointsHom_cocharacter, pointsHom_cocharacter, cocharacterPoints_apply,
      cocharacterPoints_apply, M.torusPoints_injective.eq_iff, DFunLike.ext_iff,
      Multiplicative.ofAdd.surjective.forall]
    refine forall_congr' fun x ↦ ?_
    rw [RootPairing.cocharacterHom_apply, RootPairing.cocharacterHom_apply, ← div_eq_one,
      div_eq_mul_inv, ← zpow_sub, toHomUnits_generator_zpow_eq_one_iff, map_sub, toAdd_ofAdd]
  rw [h]
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ x ↦ ⟨P.toLinearMap x z, by simp [hz]⟩⟩
  -- Divide the values on the standard basis of the character lattice.
  choose c hc using fun i ↦ h (M.characterEquiv.symm (Finsupp.single i 1))
  refine ⟨M.cocharacterEquiv.symm (Finsupp.linearCombination ℤ c), M.cocharacterEquiv.injective ?_⟩
  ext i
  simp [← hc]

/-- Distinct elements of the cocharacter lattice give distinct cocharacters of the group. -/
theorem cocharacter_injective : Function.Injective M.cocharacter := fun y y' h ↦ by
  -- For `n = 0` the group `μ_n` is `𝔾ₘ`, and congruence modulo `n` is equality.
  obtain ⟨z, hz⟩ := (M.restrictRootsOfUnity_cocharacter_eq_iff (n := 0)).mp <|
    congrArg (BialgHom.restrictRootsOfUnity 0) h
  rwa [zero_smul, sub_eq_zero] at hz

end CommRing

section Field

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {r : ℕ} {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)

/-- The value at `u` of the cocharacter of `y` is central exactly when `u ^ ⟨α, y⟩ = 1` for every
root `α`. -/
theorem isCentralPoint_cocharacterPoints_iff {A : Type*} [CommRing A] [Algebra k A] {y : Y}
    {u : Aˣ} : HopfAlgebra.IsCentralPoint (M.cocharacterPoints y u) ↔
      ∀ i, u ^ P.root' i y = 1 := by
  simp [cocharacterPoints_apply, isCentralPoint_torusPoints_iff]

/-- **A cocharacter of the maximal torus is central exactly when it pairs to `0` with every
root.** -/
theorem isCentralPoint_cocharacter_iff {y : Y} :
    HopfAlgebra.IsCentralPoint (toConv (M.cocharacter y).toAlgHom) ↔ ∀ i, P.root' i y = 0 := by
  rw [toConv_cocharacter, isCentralPoint_cocharacterPoints_iff]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  have h := congrArg Units.val h
  rw [LaurentPolynomial.genericUnit_zpow_val, Units.val_one, ← LaurentPolynomial.T_zero] at h
  exact (AddMonoidAlgebra.of_injective (R := k)).eq_iff.mp h

/-- **The restriction of a cocharacter of the maximal torus to `μ_n` is central exactly when its
pairings with the roots are divisible by `n`.** -/
theorem isCentralPoint_restrictRootsOfUnity_cocharacter_iff {n : ℕ} {y : Y} :
    HopfAlgebra.IsCentralPoint (toConv ((M.cocharacter y).restrictRootsOfUnity n).toAlgHom) ↔
      ∀ i, (n : ℤ) ∣ P.root' i y := by
  rw [BialgHom.toConv_restrictRootsOfUnity, pointsHom_cocharacter,
    isCentralPoint_cocharacterPoints_iff]
  exact forall_congr' fun i ↦ toHomUnits_generator_zpow_eq_one_iff

end Field

section PinnedAction

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [CommRing k]
  [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] {r : ℕ} {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r}
  {N : p.torus.RootModel p.borel b.flip} {W : Type*} [Group W] {a : W →* b.basedAut}

/-- A lift of the dual action carries the cocharacter of the dual torus given by a weight `x` to
the cocharacter given by the transformed weight. The coordinate map of the action of `w` is that of
`w⁻¹`. -/
theorem PinnedAction.cocharacter_comp_coordinate (L : N.PinnedAction (b.dualGaloisAction a))
    (w : W) (x : X) : (N.cocharacter x).comp (L.coordinate w).asIso.hom.hom =
      N.cocharacter ((a w : P.Aut)⁻¹ • x) := by
  have h := L.pointsAction_cocharacterPoints w⁻¹ x (LaurentPolynomial.genericUnit k)
  rw [← toConv_cocharacter, ← toConv_cocharacter, CommHopfAlgCat.pointsAction_apply] at h
  refine BialgHom.coe_toAlgHom_injective <| toConv_injective <| Eq.trans ?_ (h.trans ?_)
  · simp [BialgHom.mapDomain_apply]
  · simp [RootPairing.weightRepresentation_apply]

end PinnedAction

end TauCeti.SplitMaximalTorus.RootModel
