/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.AbsoluteRoot
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# The absolute root datum of a split reductive group

Let `G = Spec H` be a reductive group over a field `k` with a chosen split maximal torus
`T : SplitMaximalTorus k H r`. This file constructs an absolute root datum of `G` from a based root
datum `Ψ` with weight lattice `ℤʳ`, given two facts over `k`:

* the roots of `Ψ` are the nontrivial adjoint weights of `T`;
* each reflection in a simple root of `Ψ` is induced by a `k`-point normalizing `T`.

These facts determine the roots and coroots over the algebraic closure. The reflections in the other
roots are products of the simple ones, so no point has to be found for them.

The absolute Galois group acts trivially on such an absolute root datum and on the root datum of the
torus, because all characters of `T` are defined over `k`. By
`RootPairing.dualGaloisAction_one`, it also acts trivially on the dual root datum.

## Main definitions

* `TauCeti.AbsoluteRootData.ofSplit`: the absolute root datum of a split reductive group.

## Main results

* `TauCeti.AbsoluteRootData.galoisAction_ofSplit`,
  `TauCeti.AbsoluteRootData.basedGaloisAction_ofSplit`,
  `TauCeti.AbsoluteRootData.torusGaloisAction_ofSplit`,
  `TauCeti.AbsoluteRootData.splittingAction_ofSplit`: the actions of the Galois groups are trivial.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open CategoryTheory

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  {ι Y : Type*} [AddCommGroup Y]

variable (hH : reductiveCommHopfAlgProperty k H) (T : SplitMaximalTorus k H.obj r)
  (Ψ : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) (b : Ψ.Base)
  (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (Ψ.root i)) =
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
  (hrefl : ∀ i ∈ b.support, ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
    w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (Ψ.reflection i x))

/-- **The absolute root datum of a split reductive group** `G`, constructed from a split maximal
torus `T` and a based root datum `Ψ` with weight lattice `ℤʳ` whose roots are the nontrivial
adjoint weights of `T` over the ground field, and whose simple reflections are induced by rational
points normalizing `T`. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def ofSplit : AbsoluteRootData H ι (ULift.{u} (Fin r) →₀ ℤ) Y where
  reductive := hH
  torus := T.definingIdeal
  isMaximalTorus_baseChange := T.isMaximalTorus_geometricFiber (AlgebraicClosure k)
  rootDatum := Ψ
  isReduced := by
    have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroot.le
    exact b.isReduced
  base := b
  characterEquiv := T.characterEquiv
  image_range_root := by
    rw [← T.image_characterEquiv_eq_absoluteRoots, ← hroot]
    -- Taking preimages under the type tag `Multiplicative.ofAdd` undoes taking images.
    rw [Set.range_comp' Multiplicative.ofAdd, Equiv.preimage_image]
  exists_reflection i := by
    have := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights hroot.le
    -- The simple reflections generate the Weyl group, which contains the reflection in `i`.
    obtain ⟨w, hw, h⟩ := BialgHom.exists_mem_weylGroup_forall_ofAdd_smul
      (M := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom T.surjective b hrefl
      (RootPairing.weylGroup.ofIdx Ψ i)
    obtain ⟨w', hw', h'⟩ := T.exists_mem_absoluteWeylGroup _ hw
    refine ⟨w', hw', fun x ↦ ?_⟩
    rw [← h', h, toAdd_ofAdd, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]
  splittingField := ⊥
  split := T.splitTorus_quotient.baseChange _

@[simp]
theorem torus_ofSplit : (ofSplit hH T Ψ b hroot hrefl).torus = T.definingIdeal := (rfl)

@[simp]
theorem rootDatum_ofSplit : (ofSplit hH T Ψ b hroot hrefl).rootDatum = Ψ := (rfl)

@[simp]
theorem base_ofSplit : (ofSplit hH T Ψ b hroot hrefl).base = b := (rfl)

@[simp]
theorem characterEquiv_ofSplit :
    (ofSplit hH T Ψ b hroot hrefl).characterEquiv = T.characterEquiv := (rfl)

@[simp]
theorem splittingField_ofSplit : (ofSplit hH T Ψ b hroot hrefl).splittingField = ⊥ := (rfl)

/-- **The absolute Galois group acts trivially on the based root datum of a split group.** -/
@[simp]
theorem galoisAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).galoisAction = 1 :=
  galoisAction_eq_one_of_split _ T.splitTorus_quotient

/-- The Galois action on the based root datum of a split group, with values in the based
automorphisms, is trivial. -/
@[simp]
theorem basedGaloisAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).basedGaloisAction = 1 :=
  MonoidHom.ext fun σ ↦ Subtype.ext <| by
    rw [coe_basedGaloisAction_apply, galoisAction_ofSplit, one_apply, one_apply,
      OneMemClass.coe_one]

/-- The absolute Galois group acts trivially on the root datum of a split maximal torus. -/
@[simp]
theorem torusGaloisAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).torusGaloisAction = 1 :=
  torusGaloisAction_eq_one_of_split_self _ T.splitTorus_quotient

/-- The Galois group of the splitting field, which is trivial, acts trivially. -/
@[simp]
theorem splittingAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).splittingAction = 1 :=
  splittingAction_eq_one_of_split _ T.splitTorus_quotient

end TauCeti.AbsoluteRootData
