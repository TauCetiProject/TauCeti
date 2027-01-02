/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.CentralPushout.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.OfSimpleRootVector

/-!
# The pinning of `(G' × 𝔾ₘ) / μ₂`

Let `P` be a root datum with a base, and let `G'` be a pinned group over a field of characteristic
zero with the dual root datum `P.flip`. Let `μ₂ → G'` be a central homomorphism that is the
restriction of a cocharacter `μ` of the torus. The pinning of `G'` gives a pinning of
`E = (G' × 𝔾ₘ) / μ₂`, with the same simple root vectors. So `E` is a pinned group whose root datum
is dual to the extension of `P` by a central rank-one torus that `μ` defines.

Let `μ` be the sum `2ρ` of the positive roots of `P`. Then the integers `dᵢ = ⟨μ, αᵢ∨⟩ / 2` are the
heights of the coroots, and the extension of `P` is the *canonical extension*. If `P` is the root
datum of a reductive group `G`, it is the root datum of the central extension of `G` by `𝔾ₘ` that
Buzzard and Gee construct. So `E`, the identity component of the C-group of `G`, is the pinned dual
group of that extension. Buzzard and Gee describe the cocharacters of the extension as the pairs
`(y, m)` with `m ≡ ⟨2ρ, y⟩` modulo `2`, and the coroots as the pairs `(αᵢ∨, 0)`. The cocharacter
`(y, j)` in the coordinates used here is their `(y, 2 j - ⟨2ρ, y⟩)`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.pushoutPinning`: the pinning of `E`.
* `TauCeti.SplitMaximalTorus.RootModel.pushoutPinningRootModel`: its root model over the dual of the
  extension of `P`.
* `TauCeti.SplitMaximalTorus.RootModel.dualCanonicalExtensionPinning` and
  `TauCeti.SplitMaximalTorus.RootModel.dualCanonicalExtensionRootModel`: the case `μ = 2ρ`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.pushoutPinningRootModel_simpleRootVector`: the simple root
  vectors of `E` are the images of those of `G'`.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, Proposition 5.3.1, Proposition 5.3.3 and their proofs.
-/

public section

noncomputable section

open CategoryTheory WithConv RootPairing TauCeti.DiagonalizableGroup TauCeti.RootsOfUnityGroup

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

section CommRing

variable {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.Smooth k H] {r : ℕ} {P : RootDatum ι X Y}
  {b : P.Base} {p : Pinning k H r} (N : p.torus.RootModel p.borel b.flip) {μ : X}
  {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  (hμ : (N.cocharacter μ).restrictToRootsOfUnityGroup 2 = ε)
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
  {d : ι → ℤ} (hd : ∀ i, 2 * d i = P.toLinearMap μ (P.coroot i))

/-- **The simple root vectors of `E = (G' × 𝔾ₘ) / μ₂`**: the images of those of `G'` under the
inclusion `G' → E`. -/
def pushoutSimpleRootVector (i : (b.extendCoroot _ d hd).flip.support) :
    Module.Dual k (Bialgebra.CotangentSpace k
      (centralPushout hε (toMultiplicativeZMod_surjective 2))) :=
  Derivation.dualCotangentMap (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2))
    (N.simpleRootVector ⟨i, by simpa using i.property⟩)

/-- The definition of `pushoutSimpleRootVector`: the image of the simple root vector of `G'`. -/
theorem pushoutSimpleRootVector_def (i : (b.extendCoroot _ d hd).flip.support) :
    N.pushoutSimpleRootVector hε hd i =
      Derivation.dualCotangentMap (CentralPushout.inl hε (toMultiplicativeZMod_surjective 2))
        (N.simpleRootVector ⟨i, by simpa using i.property⟩) :=
  (rfl)

/-- The vector of a simple root is in the root space of that root. -/
theorem pushoutSimpleRootVector_mem
    [Module.Finite k (Bialgebra.CotangentSpace k
      (centralPushout hε (toMultiplicativeZMod_surjective 2)))]
    [Module.Projective k (Bialgebra.CotangentSpace k
      (centralPushout hε (toMultiplicativeZMod_surjective 2)))]
    (i : (b.extendCoroot _ d hd).flip.support) :
    N.pushoutSimpleRootVector hε hd i ∈
      Derivation.adjointWeightSpace (N.pushoutTorusMap hμ hε)
        (.ofAdd (N.extendCharacterEquiv ((P.extendCoroot _ d hd).coroot i))) := by
  have hi : P.coroot i ≠ 0 := P.ne_zero' i
  rw [extendCoroot_coroot, N.adjointWeightSpace_pushoutTorusMap hμ hε hi (hd i)]
  have h := N.simpleRootVector_mem ⟨i, by simpa using i.property⟩
  rw [flip_root] at h
  exact Submodule.mem_map_of_mem h

/-- The simple root vectors of `E` are nonzero. -/
theorem pushoutSimpleRootVector_ne_zero (i : (b.extendCoroot _ d hd).flip.support) :
    N.pushoutSimpleRootVector hε hd i ≠ 0 :=
  (map_ne_zero_iff _ ((CentralPushout.inl hε
    (toMultiplicativeZMod_surjective 2)).dualCotangentMap_injective_of_surjective
      (CentralPushout.inl_surjective hε _))).mpr (N.simpleRootVector_ne_zero _)

end CommRing

variable [Finite ι] {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.Smooth k H] {r : ℕ} {P : RootDatum ι X Y}
  {b : P.Base} {p : Pinning k H r} (N : p.torus.RootModel p.borel b.flip) {μ : X}
  {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  (hμ : (N.cocharacter μ).restrictToRootsOfUnityGroup 2 = ε)
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
  {d : ι → ℤ} (hd : ∀ i, 2 * d i = P.toLinearMap μ (P.coroot i))

/-- **The pinning of `E = (G' × 𝔾ₘ) / μ₂`** given by the pinning of `G'`. Its torus is
`(T × 𝔾ₘ) / μ₂`, and its simple root vectors are those of `G'`. -/
def pushoutPinning : Pinning k (centralPushout hε (toMultiplicativeZMod_surjective 2)) (r + 1) :=
  (N.pushoutRootModel hμ hε hd p.reductive.reductiveCommHopfAlgProperty).pinningOfSimpleRootVector
    (CentralPushout.reductive_toMultiplicativeZMod hε p.reductive.reductiveCommHopfAlgProperty)
    (HopfIdeal.isBorelOver_iff_isBorel.mpr
      (N.isBorel_pushoutBorel hμ hε p.reductive.reductiveCommHopfAlgProperty))
    (N.pushoutBorel_le_definingIdeal hμ hε _) (N.pushoutSimpleRootVector hε hd)
    (fun i ↦ by
      rw [pushoutTorus_coordinateMap, _root_.CommHopfAlgCat.hom_ofHom,
        pushoutRootModel_characterEquiv]
      exact N.pushoutSimpleRootVector_mem hμ hε hd i)
    (N.pushoutSimpleRootVector_ne_zero hε hd)

/-- **The root model of the pinned group `E = (G' × 𝔾ₘ) / μ₂`** over the dual of the extension of
`P` by a central rank-one torus. -/
def pushoutPinningRootModel :
    (N.pushoutPinning hμ hε hd).torus.RootModel (N.pushoutPinning hμ hε hd).borel
      (b.extendCoroot _ d hd).flip :=
  (N.pushoutRootModel hμ hε hd
    p.reductive.reductiveCommHopfAlgProperty).pinningOfSimpleRootVectorRootModel _ _ _ _ _ _

/-- The torus of the pinning of `E`. -/
@[simp]
theorem pushoutPinning_torus : (N.pushoutPinning hμ hε hd).torus =
    N.pushoutTorus hμ hε p.reductive.reductiveCommHopfAlgProperty :=
  pinningOfSimpleRootVector_torus ..

/-- The Borel subgroup of the pinning of `E`. -/
@[simp]
theorem pushoutPinning_borel : (N.pushoutPinning hμ hε hd).borel = N.pushoutBorel hε :=
  pinningOfSimpleRootVector_borel ..

/-- The characters of the torus of `E` are `Y × ℤ`. -/
@[simp]
theorem pushoutPinningRootModel_characterEquiv :
    (N.pushoutPinningRootModel hμ hε hd).characterEquiv = N.extendCharacterEquiv :=
  (pinningOfSimpleRootVectorRootModel_characterEquiv ..).trans (pushoutRootModel_characterEquiv ..)

/-- **The simple root vectors of `E` are the images of those of `G'`.** -/
@[simp]
theorem pushoutPinningRootModel_simpleRootVector (i : (b.extendCoroot _ d hd).flip.support) :
    (N.pushoutPinningRootModel hμ hε hd).simpleRootVector i = N.pushoutSimpleRootVector hε hd i :=
  pinningOfSimpleRootVectorRootModel_simpleRootVector ..

/-! ### The dual group of the canonical extension -/

/-- **The pinned dual group of the canonical extension.** It is the group `(G' × 𝔾ₘ) / μ₂` of the
C-group, where `μ₂ → G'` is the restriction of the sum `2ρ` of the positive roots of `P`. -/
def dualCanonicalExtensionPinning : Pinning k
    (centralPushout N.isCentralPoint_restrictTwoWeylVector_of_pinning
      (toMultiplicativeZMod_surjective 2)) (r + 1) :=
  N.pushoutPinning N.restrictTwoWeylVector_def.symm _
    b.two_mul_height_flip_eq_toLinearMap_twoWeylVector

/-- The definition of `dualCanonicalExtensionPinning`: the pinning of `(G' × 𝔾ₘ) / μ₂` for the
cocharacter `2ρ`. -/
theorem dualCanonicalExtensionPinning_def : N.dualCanonicalExtensionPinning =
    N.pushoutPinning N.restrictTwoWeylVector_def.symm
      N.isCentralPoint_restrictTwoWeylVector_of_pinning
      b.two_mul_height_flip_eq_toLinearMap_twoWeylVector :=
  (rfl)

/-- The torus of the pinned dual group of the canonical extension. -/
@[simp]
theorem dualCanonicalExtensionPinning_torus : N.dualCanonicalExtensionPinning.torus =
    N.pushoutTorus N.restrictTwoWeylVector_def.symm
      N.isCentralPoint_restrictTwoWeylVector_of_pinning p.reductive.reductiveCommHopfAlgProperty :=
  N.pushoutPinning_torus ..

/-- The Borel subgroup of the pinned dual group of the canonical extension. -/
@[simp]
theorem dualCanonicalExtensionPinning_borel : N.dualCanonicalExtensionPinning.borel =
    N.pushoutBorel N.isCentralPoint_restrictTwoWeylVector_of_pinning :=
  N.pushoutPinning_borel ..

/-- **The root datum of `(G' × 𝔾ₘ) / μ₂` is dual to the canonical extension of `P`**, which has the
roots `(αᵢ, 0)` and the coroots `(αᵢ∨, ht αᵢ∨)`. -/
def dualCanonicalExtensionRootModel :
    N.dualCanonicalExtensionPinning.torus.RootModel N.dualCanonicalExtensionPinning.borel
      (b.extendCoroot (P.toLinearMap (twoWeylVector P b)) b.flip.height
        b.two_mul_height_flip_eq_toLinearMap_twoWeylVector).flip :=
  N.pushoutPinningRootModel N.restrictTwoWeylVector_def.symm _
    b.two_mul_height_flip_eq_toLinearMap_twoWeylVector

/-- The characters of the torus of `(G' × 𝔾ₘ) / μ₂` are the cocharacters `Y × ℤ` of the canonical
extension of `P`. -/
@[simp]
theorem dualCanonicalExtensionRootModel_characterEquiv :
    N.dualCanonicalExtensionRootModel.characterEquiv = N.extendCharacterEquiv :=
  N.pushoutPinningRootModel_characterEquiv ..

/-- The simple root vectors of `(G' × 𝔾ₘ) / μ₂` are the images of those of `G'`. -/
@[simp]
theorem dualCanonicalExtensionRootModel_simpleRootVector (i : (b.extendCoroot
    (P.toLinearMap (twoWeylVector P b)) b.flip.height
      b.two_mul_height_flip_eq_toLinearMap_twoWeylVector).flip.support) :
    N.dualCanonicalExtensionRootModel.simpleRootVector i =
      N.pushoutSimpleRootVector N.isCentralPoint_restrictTwoWeylVector_of_pinning
        b.two_mul_height_flip_eq_toLinearMap_twoWeylVector i :=
  N.pushoutPinningRootModel_simpleRootVector ..

end TauCeti.SplitMaximalTorus.RootModel
