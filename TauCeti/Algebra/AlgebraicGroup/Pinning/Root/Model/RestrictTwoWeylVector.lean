/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.CentralCocharacter
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.TwistingElement
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The central homomorphism `μ₂ → G'` given by the sum of the positive roots

Let `P` be a root datum with a base `b`, and let `G'` be a group with a split maximal torus and the
dual root datum `P.flip`. The sum `2ρ` of the positive roots of `P` is a weight of `P`, so it is a
cocharacter of the torus of `G'`. This file studies its restriction `ε : μ₂ → G'`. Buzzard and Gee
use it to define the C-group: if `G'` is the dual group of a connected reductive group `𝒢`, then
`(G' × 𝔾ₘ) / μ₂` is the dual group of an extension of `𝒢` by `𝔾ₘ`.

* Over a field, `ε` is central in `G'` if `G'` is connected, for example if it is pinned. Indeed
  `2ρ` pairs with a coroot of `P`, which is a root of `G'`, to twice the height of the coroot.
* It is fixed by every action on `G'` that lifts the dual of an action on the based root datum.
* It does not change if `2ρ` is replaced by `w (2ρ)` for `w` in the Weyl group, since
  `w (2ρ) - 2ρ` is twice a sum of roots.
* It is trivial exactly when `ρ` is a weight.

A character `θ` is a *twisting element* if it is fixed by `W` and pairs to `1` with every simple
coroot. This is a condition on the root datum. We show that, for a pinned group `G'` over a field,
it means that the cocharacter `2ρ - 2θ`, which also restricts to `ε` on `μ₂`, is central in `G'` and
fixed by `W`. So a twisting element gives an extension of `ε` to a central cocharacter that is fixed
by `W`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.restrictTwoWeylVector`: the coordinate map of `ε : μ₂ → G'`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_restrictTwoWeylVector`: `ε` is central, over a
  field and for connected `G'`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.restrictTwoWeylVector_comp_coordinate`:
  `ε` is fixed by `W`.
* `TauCeti.SplitMaximalTorus.RootModel.restrictToRootsOfUnityGroup_cocharacter_smul_twoWeylVector`:
  `ε` is unchanged when `2ρ` is replaced by `w (2ρ)`, for `w` in the Weyl group.
* `TauCeti.SplitMaximalTorus.RootModel.restrictTwoWeylVector_eq_unitBialgHom_comp_counitBialgHom_iff`:
  `ε` is trivial exactly when `2ρ` is divisible by `2`.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.isTwistingElement_iff`: twisting elements in
  terms of central cocharacters.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §§5.2–5.3.
-/

public section

noncomputable section

open WithConv TauCeti.RootsOfUnityGroup

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section CommRing

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {k : Type u} [CommRing k]
  [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (N : T.RootModel B b.flip)

/-- The coordinate map of the homomorphism `ε : μ₂ → G'` given by restricting to `μ₂` the
cocharacter `2ρ` of the dual torus, where `2ρ` is the sum of the positive roots of `P`. -/
def restrictTwoWeylVector : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2)) :=
  (N.cocharacter (twoWeylVector P b)).restrictToRootsOfUnityGroup 2

/-- The definition of `restrictTwoWeylVector`: the restriction of the cocharacter `2ρ` to `μ₂`. -/
theorem restrictTwoWeylVector_def :
    N.restrictTwoWeylVector = (N.cocharacter (twoWeylVector P b)).restrictToRootsOfUnityGroup 2 :=
  (rfl)

/-- The value of `ε` at a square root of unity `ζ` is `(2ρ)(ζ)`. -/
@[simp high] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem mapDomain_restrictTwoWeylVector {A : Type*} [CommRing A] [Algebra k A]
    (ζ : rootsOfUnity 2 A) :
    BialgHom.mapDomain N.restrictTwoWeylVector ((RootsOfUnityGroup.pointsMulEquiv 2).symm ζ) =
      N.cocharacterPoints (twoWeylVector P b) (ζ : Aˣ) := by
  rw [restrictTwoWeylVector_def, BialgHom.mapDomain_restrictToRootsOfUnityGroup,
    pointsHom_cocharacter]

/-- A cocharacter `x` of the dual torus restricts to `ε` on `μ₂` exactly when `x` and `2ρ` are
congruent modulo `2`. -/
theorem restrictToRootsOfUnityGroup_cocharacter_eq_restrictTwoWeylVector_iff {x : X} :
    (N.cocharacter x).restrictToRootsOfUnityGroup 2 = N.restrictTwoWeylVector ↔
      ∃ z, x - twoWeylVector P b = 2 • z := by
  rw [restrictTwoWeylVector_def, restrictToRootsOfUnityGroup_cocharacter_eq_iff]

/-- **The homomorphism `ε` is unchanged when `2ρ` is replaced by `w (2ρ)`**, for `w` in the Weyl
group. -/
theorem restrictToRootsOfUnityGroup_cocharacter_smul_twoWeylVector (w : P.weylGroup) :
    (N.cocharacter (w • twoWeylVector P b)).restrictToRootsOfUnityGroup 2 =
      N.restrictTwoWeylVector := by
  have := b.isReduced
  refine N.restrictToRootsOfUnityGroup_cocharacter_eq_restrictTwoWeylVector_iff.mpr
    ⟨-∑ i ∈ inversionsFinset P b w⁻¹, P.root i, ?_⟩
  rw [smul_twoWeylVector_sub_twoWeylVector, neg_smul, smul_neg, ofNat_smul_eq_nsmul]

/-- The cocharacter `2ρ - 2θ` of the dual torus extends `ε : μ₂ → G'`. -/
theorem restrictToRootsOfUnityGroup_cocharacter_twoWeylVector_sub (θ : X) :
    (N.cocharacter (twoWeylVector P b - 2 • θ)).restrictToRootsOfUnityGroup 2 =
      N.restrictTwoWeylVector :=
  N.restrictToRootsOfUnityGroup_cocharacter_eq_restrictTwoWeylVector_iff.mpr ⟨-θ, by simp⟩

/-- **The homomorphism `ε` is trivial exactly when `2ρ` is divisible by `2`** in the character
lattice, that is, when the half sum `ρ` of the positive roots is a character. -/
theorem restrictTwoWeylVector_eq_unitBialgHom_comp_counitBialgHom_iff :
    N.restrictTwoWeylVector = (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H) ↔
      ∃ z, twoWeylVector P b = 2 • z := by
  rw [restrictTwoWeylVector_def,
    restrictToRootsOfUnityGroup_cocharacter_eq_unitBialgHom_comp_counitBialgHom_iff]

end CommRing

section Field

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {r : ℕ} {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (N : T.RootModel B b.flip)

/-- **Over a field, the homomorphism `ε : μ₂ → G'` is central if `G'` is connected.** The
cocharacter `2ρ` pairs with every coroot of `P`, that is, with every root of `G'`, to twice the
height of the coroot. -/
theorem isCentralPoint_restrictTwoWeylVector :
    HopfAlgebra.IsCentralPoint (toConv N.restrictTwoWeylVector.toAlgHom) := by
  have := b.isReduced
  rw [restrictTwoWeylVector_def, isCentralPoint_restrictToRootsOfUnityGroup_cocharacter_iff]
  intro i
  rw [RootPairing.flip_root', coroot'_twoWeylVector_eq_two_mul_height_flip]
  exact ⟨b.flip.height i, by simp⟩

end Field

section PinnedAction

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {k : Type u} [CommRing k]
  [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.Smooth k H]
  {r : ℕ} {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r}
  {N : p.torus.RootModel p.borel b.flip} {W : Type*} [Monoid W] {a : W →* b.basedAut}
  (L : N.PinnedAction (b.dualGaloisAction a))

/-- The action of `W` on `G'` fixes the cocharacter `2ρ`. -/
theorem PinnedAction.cocharacter_twoWeylVector_comp_coordinate (w : W) :
    (N.cocharacter (twoWeylVector P b)).comp (L.coordinate w).asIso.hom.hom =
      N.cocharacter (twoWeylVector P b) := by
  rw [L.cocharacter_comp_coordinate_dualGaloisAction,
    RootPairing.Base.smul_twoWeylVector_of_mem_basedAut (inv_mem (a w).property)]

/-- **The action of `W` on `G'` fixes the homomorphism `ε : μ₂ → G'`.** -/
@[simp]
theorem PinnedAction.restrictTwoWeylVector_comp_coordinate (w : W) :
    N.restrictTwoWeylVector.comp (L.coordinate w).asIso.hom.hom = N.restrictTwoWeylVector := by
  rw [restrictTwoWeylVector_def, ← BialgHom.restrictToRootsOfUnityGroup_comp,
    L.cocharacter_twoWeylVector_comp_coordinate]

end PinnedAction

section Twisting

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r}

/-- For a pinned group over a field with root datum `P.flip`, the homomorphism `ε : μ₂ → G'` is
central. The group is connected because it has a pinning. -/
theorem isCentralPoint_restrictTwoWeylVector_of_pinning (N : p.torus.RootModel p.borel b.flip) :
    HopfAlgebra.IsCentralPoint (toConv N.restrictTwoWeylVector.toAlgHom) :=
  have := p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected.connectedSpace
  N.isCentralPoint_restrictTwoWeylVector

variable {N : p.torus.RootModel p.borel b.flip} {W : Type*} [Monoid W] {a : W →* b.basedAut}
  (L : N.PinnedAction (b.dualGaloisAction a))

/-- **Twisting elements and central cocharacters.** A character `θ` is a twisting element for the
action of `W` exactly when the cocharacter `2ρ - 2θ` of the dual torus is central in `G'` and fixed
by `W`. This cocharacter extends `ε : μ₂ → G'` for every `θ`: see
`restrictToRootsOfUnityGroup_cocharacter_twoWeylVector_sub`. -/
theorem PinnedAction.isTwistingElement_iff {θ : X} :
    b.IsTwistingElement (b.basedAut.subtype.comp a) θ ↔
      HopfAlgebra.IsCentralPoint
          (toConv (N.cocharacter (twoWeylVector P b - 2 • θ)).toAlgHom) ∧
        ∀ w, (N.cocharacter (twoWeylVector P b - 2 • θ)).comp (L.coordinate w).asIso.hom.hom =
          N.cocharacter (twoWeylVector P b - 2 • θ) := by
  have := p.reductive.reductiveCommHopfAlgProperty.geometricallyConnected.connectedSpace
  have := b.isReduced
  have hθ : twoWeylVector P b - 2 • θ = -((2 : ℤ) • θ - twoWeylVector P b) := by
    rw [neg_sub, two_smul, two_smul]
  rw [b.isTwistingElement_iff_two_smul_sub_twoWeylVector fun w ↦ (a w).property, and_comm,
    isCentralPoint_cocharacter_iff, RootPairing.mem_corootKer, hθ]
  refine and_congr (forall_congr' fun i ↦ ?_) ?_
  · rw [map_neg, neg_eq_zero, RootPairing.flip_root']
  · simp only [L.cocharacter_comp_coordinate_dualGaloisAction, N.cocharacter_injective.eq_iff,
      smul_neg, neg_inj, inv_smul_eq_iff, MonoidHom.comp_apply, Subgroup.subtype_apply]
    exact forall_congr' fun w ↦ eq_comm

end Twisting

end TauCeti.SplitMaximalTorus.RootModel
