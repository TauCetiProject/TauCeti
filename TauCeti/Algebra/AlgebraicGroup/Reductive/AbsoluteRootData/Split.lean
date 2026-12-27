/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.AbsoluteRoot
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections

/-!
# The absolute root datum of a split reductive group

Let `G = Spec H` be a reductive group over a field `k` with a chosen split maximal torus
`T : SplitMaximalTorus k H r`. This file constructs an absolute root datum of `G` from a reduced
based root datum `Ψ` with weight lattice `ℤʳ`, given two facts over `k`:

* the roots of `Ψ` are the nontrivial adjoint weights of `T`;
* each reflection in a simple root of `Ψ` is induced by a `k`-point normalizing `T`.

These facts determine the roots and coroots over the algebraic closure. The reflections in the other
roots are products of the simple ones, so no point has to be found for them.

The absolute Galois group acts trivially on such an absolute root datum, on its dual, and on the
root datum of the torus, because all characters of `T` are defined over `k`.

## Main definitions

* `TauCeti.AbsoluteRootData.ofSplit`: the absolute root datum of a split reductive group.

## Main results

* `TauCeti.AbsoluteRootData.galoisAction_ofSplit`,
  `TauCeti.AbsoluteRootData.torusGaloisAction_ofSplit`,
  `TauCeti.AbsoluteRootData.splittingAction_ofSplit`: the actions of the Galois groups are trivial.
* `TauCeti.AbsoluteRootData.torusGaloisAction_eq_one_of_split_self`,
  `TauCeti.AbsoluteRootData.splittingAction_eq_one_of_split`: the same for any absolute root datum
  whose torus splits over `k`.
* `TauCeti.AbsoluteRootData.dualGaloisAction_ofSplit`: the action on the dual root datum is
  trivial.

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

/-! ### Tori which split over the ground field -/

section SplitTorus

variable {X : Type*} [AddCommGroup X] (D : AbsoluteRootData H ι X Y)

/-- If the torus of an absolute root datum splits over the ground field, then the absolute Galois
group acts trivially on the root datum of the torus. -/
theorem torusGaloisAction_eq_one_of_split_self (h : splitTorusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient H D.torus)) : D.torusGaloisAction = 1 :=
  MonoidHom.ext fun σ ↦ D.torusGaloisAction_eq_one_of_split (h.baseChange k) fun a ↦ by
    rw [Field.absoluteGaloisGroup.smul_def, AlgEquiv.commutes]

/-- If the torus of an absolute root datum splits over the ground field, then the Galois group of
the chosen splitting field acts trivially on the based root datum. -/
theorem splittingAction_eq_one_of_split (h : splitTorusCommHopfAlgProperty k
    (FiniteTypeCommHopfAlgCat.quotient H D.torus)) : D.splittingAction = 1 := by
  refine MonoidHom.ext fun τ ↦ ?_
  obtain ⟨σ, rfl⟩ := D.restrictSplittingField_surjective τ
  rw [splittingAction_restrictSplittingField, D.galoisAction_eq_one_of_split h, one_apply,
    one_apply]

end SplitTorus

/-! ### The construction -/

/-- If the simple reflections of a based root datum with weight lattice `ℤʳ` are induced by points
normalizing a split maximal torus, then so are all reflections. -/
private theorem exists_mem_weylGroup_reflection (T : SplitMaximalTorus k H.obj r)
    (Ψ : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) [Finite ι] (b : Ψ.Base)
    (hrefl : ∀ i ∈ b.support, ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ∧
        ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (Ψ.reflection i x)) (i : ι) :
    ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
      w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ∧
        ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (Ψ.reflection i x) := by
  -- The linear automorphisms of `ℤʳ` induced by normalizing points form a group.
  let W : Subgroup ((ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)) :=
    { carrier := {v | ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
        w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ∧
          ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (v x)}
      one_mem' := ⟨1, one_mem _, fun _ ↦ rfl⟩
      mul_mem' := by
        rintro v v' ⟨w, hw, h⟩ ⟨w', hw', h'⟩
        exact ⟨w * w', mul_mem hw hw', fun x ↦ (congrArg w (h' x)).trans (h _)⟩
      inv_mem' := by
        rintro v ⟨w, hw, h⟩
        refine ⟨w⁻¹, inv_mem hw, fun x ↦ w.injective ?_⟩
        rw [MulAut.apply_inv_self, h, ← mul_apply_eq_comp, mul_inv_cancel,
          FunLike.coe_one_eq_id, id_eq] }
  have hW : Subgroup.closure (Set.range Ψ.reflection) ≤ W := by
    rw [← b.closure_range_reflection_support, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact hrefl j j.property
  exact hW (Subgroup.subset_closure ⟨i, rfl⟩)

variable (hH : reductiveCommHopfAlgProperty k H) (T : SplitMaximalTorus k H.obj r)
  (Ψ : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y) [Ψ.IsReduced] (b : Ψ.Base)
  (hroot : Set.range (fun i ↦ Multiplicative.ofAdd (Ψ.root i)) =
    Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
  (hrefl : ∀ i ∈ b.support, ∃ w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)),
    w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective ∧
      ∀ x, w (Multiplicative.ofAdd x) = Multiplicative.ofAdd (Ψ.reflection i x))

/-- **The absolute root datum of a split reductive group** `G`, constructed from a split maximal
torus `T` and a reduced based root datum `Ψ` with weight lattice `ℤʳ` whose roots are the nontrivial
adjoint weights of `T` over the ground field, and whose simple reflections are induced by rational
points normalizing `T`. -/
@[expose]
noncomputable def ofSplit : AbsoluteRootData H ι (ULift.{u} (Fin r) →₀ ℤ) Y where
  reductive := hH
  torus := T.definingIdeal
  isMaximalTorus_baseChange := T.isMaximalTorus_geometricFiber (AlgebraicClosure k)
  rootDatum := Ψ
  isReduced := inferInstance
  base := b
  characterEquiv := T.characterEquiv
  image_range_root := by
    rw [← T.image_characterEquiv_eq_absoluteRoots, ← hroot]
    congr 1
  exists_reflection i := by
    have : Finite ι := by
      have := (Derivation.finite_nontrivialAdjointWeights T.coordinateMap.hom).to_subtype
      refine Finite.of_injective (β := Derivation.nontrivialAdjointWeights T.coordinateMap.hom)
        (fun i ↦ ⟨Multiplicative.ofAdd (Ψ.root i), hroot ▸ Set.mem_range_self i⟩) fun i j h ↦ ?_
      exact Ψ.root.injective (Multiplicative.ofAdd.injective (congrArg Subtype.val h))
    obtain ⟨w, hw, h⟩ := exists_mem_weylGroup_reflection T Ψ b hrefl i
    obtain ⟨w', hw', h'⟩ := T.exists_mem_absoluteWeylGroup _ hw
    exact ⟨w', hw', fun x ↦
      (congrArg (fun y ↦ (T.characterEquiv y.toAdd).toMul) (h x)).symm.trans (h' x)⟩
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

/-- The absolute Galois group acts trivially on the root datum of a split maximal torus. -/
@[simp]
theorem torusGaloisAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).torusGaloisAction = 1 :=
  torusGaloisAction_eq_one_of_split_self _ T.splitTorus_quotient

/-- The Galois group of the splitting field, which is trivial, acts trivially. -/
@[simp]
theorem splittingAction_ofSplit : (ofSplit hH T Ψ b hroot hrefl).splittingAction = 1 :=
  splittingAction_eq_one_of_split _ T.splitTorus_quotient

/-- **The absolute Galois group acts trivially on the dual root datum of a split group.** -/
theorem dualGaloisAction_ofSplit :
    RootPairing.dualGaloisAction (ofSplit hH T Ψ b hroot hrefl).galoisAction = 1 := by
  simp

end TauCeti.AbsoluteRootData
