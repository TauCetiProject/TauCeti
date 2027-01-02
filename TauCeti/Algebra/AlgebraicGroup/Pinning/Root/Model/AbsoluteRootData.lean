/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Split
public import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Existence
import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Comparison
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange

/-!
# The absolute root datum given by a root model

Let `T` be a split maximal torus of a reductive group `G` over a field `k`, with a root model
(`TauCeti.SplitMaximalTorus.RootModel`) for a based root datum `(P, b)`. This file constructs the
absolute root datum of `G` with torus `T` whose root datum is `P`, transported to the character
lattice `ℤʳ` of `T`.

All maximal tori over the algebraic closure are conjugate, so the root datum `P` does not depend on
`T`. No assumption on the characteristic is needed, and `T` need not lie in a Borel subgroup.

Conversely, in characteristic zero every absolute root datum of a reductive group comes from a pinning
over the algebraic closure.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootModel.absoluteRootData`: the absolute root datum of a root model.
* `TauCeti.SplitMaximalTorus.RootModel.nonempty_equiv_of_baseChange_iso`: reductive groups which are
  isomorphic over the algebraic closure have isomorphic root data.
* `TauCeti.AbsoluteRootData.exists_pinning_rootModel_baseChange`: an absolute root datum comes from
  a pinning over the algebraic closure.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open CategoryTheory

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {b : P.Base} {Q : RootDatum ι' X' Y'} {c : Q.Base}
  {k : Type u} [Field k] {H L : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.FiniteType k L] {r r' : ℕ} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  {B' : HopfIdeal k L}

section AbsoluteRootData

variable (M : T.RootModel B b)
  (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))

/-- The Weyl group of the torus contains the reflections of the root datum transported to the
character lattice of the torus. -/
private theorem exists_mem_weylGroup_reflection (i : ι) :
    ∃ w ∈ BialgHom.weylGroup (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.coordinateMap.hom
        T.surjective,
      ∀ x, w (.ofAdd x) = .ofAdd ((P.mapDual (.refl ι) M.characterEquiv).reflection i x) := by
  refine ⟨_, (M.weylGroupEquiv.symm (RootPairing.weylGroup.ofIdx P i)).property, fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  have hx := RootPairing.Equiv.weightEquiv_reflection
    (P.equivMapDual (.refl ι) M.characterEquiv) i x
  rw [RootPairing.equivMapDual_weightEquiv, RootPairing.equivMapDual_indexEquiv, Equiv.refl_apply,
    ← RootPairing.Equiv.reflection_smul P, ← RootPairing.weylGroup.ofIdx_smul] at hx
  exact (M.weylGroupEquiv_symm_apply _ x).trans (congrArg Multiplicative.ofAdd hx)

/-- **The absolute root datum given by a root model** of a reductive group over a field: the root
datum of the model, transported to the character lattice of the torus. -/
-- The types of `base` and `characterEquiv` depend on `rootDatum` and `torus`, so the lemmas
-- computing them can only be stated if the body is exposed.
@[expose]
noncomputable def absoluteRootData :
    AbsoluteRootData (FiniteTypeCommHopfAlgCat.of k H) ι (ULift.{u} (Fin r) →₀ ℤ)
      (Module.Dual ℤ (ULift.{u} (Fin r) →₀ ℤ)) :=
  .ofSplit hH T (P.mapDual (.refl ι) M.characterEquiv)
    (b.map (P.equivMapDual (.refl ι) M.characterEquiv))
    (by simpa only [RootPairing.mapDual_root_apply, Equiv.refl_symm, Equiv.refl_apply] using
      M.range_root_eq)
    (by exact fun i _ ↦ M.exists_mem_weylGroup_reflection i)

/-- The torus of the absolute root datum is the torus of the model. -/
@[simp]
theorem torus_absoluteRootData : (M.absoluteRootData hH).torus = T.definingIdeal :=
  AbsoluteRootData.torus_ofSplit ..

/-- The root datum of the absolute root datum is that of the model, on the character lattice of the
torus. -/
@[simp]
theorem rootDatum_absoluteRootData :
    (M.absoluteRootData hH).rootDatum = P.mapDual (.refl ι) M.characterEquiv :=
  AbsoluteRootData.rootDatum_ofSplit ..

/-- The base of the absolute root datum is that of the model. -/
@[simp]
theorem base_absoluteRootData :
    (M.absoluteRootData hH).base = b.map (P.equivMapDual (.refl ι) M.characterEquiv) :=
  AbsoluteRootData.base_ofSplit ..

/-- The characters of the torus over the algebraic closure are identified with the character lattice
by `TauCeti.SplitMaximalTorus.characterEquiv`. -/
@[simp]
theorem characterEquiv_absoluteRootData :
    (M.absoluteRootData hH).characterEquiv =
      T.characterEquiv (H := FiniteTypeCommHopfAlgCat.of k H) :=
  AbsoluteRootData.characterEquiv_ofSplit ..

/-- The splitting field of the absolute root datum is the ground field. -/
@[simp]
theorem splittingField_absoluteRootData : (M.absoluteRootData hH).splittingField = ⊥ :=
  AbsoluteRootData.splittingField_ofSplit ..

/-- The absolute Galois group acts trivially on the based root datum of a root model. -/
@[simp]
theorem galoisAction_absoluteRootData : (M.absoluteRootData hH).galoisAction = 1 :=
  AbsoluteRootData.galoisAction_ofSplit ..

/-- The absolute Galois group acts trivially on the root datum of the torus. -/
@[simp]
theorem torusGaloisAction_absoluteRootData : (M.absoluteRootData hH).torusGaloisAction = 1 :=
  AbsoluteRootData.torusGaloisAction_ofSplit ..

/-- The Galois group of the splitting field, which is trivial, acts trivially. -/
@[simp]
theorem splittingAction_absoluteRootData : (M.absoluteRootData hH).splittingAction = 1 :=
  AbsoluteRootData.splittingAction_ofSplit ..

end AbsoluteRootData

/-- **The root datum of a reductive group does not depend on the split maximal torus**: if a
reductive group over a field is isomorphic over the algebraic closure to another group, both with
split maximal tori, then their root data are isomorphic. The other group is then reductive too. -/
theorem nonempty_equiv_of_baseChange_iso {T' : SplitMaximalTorus k L r'} (M : T.RootModel B b)
    (N : T'.RootModel B' c)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (e : CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H ≅
      CommHopfAlgCat.baseChange (K := AlgebraicClosure k) L) : Nonempty (P.Equiv Q) := by
  have hL : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k L) :=
    .of_baseChange ((reductiveCommHopfAlgProperty (AlgebraicClosure k)).prop_of_iso
      (ObjectProperty.isoMk _ e) hH.baseChange)
  obtain ⟨f, -⟩ := (M.absoluteRootData hH).exists_isConjugation (N.absoluteRootData hL) e.symm
  rw [rootDatum_absoluteRootData, rootDatum_absoluteRootData] at f
  exact ⟨.comp (Q.equivMapDual (.refl ι') N.characterEquiv).symm
    (.comp f (P.equivMapDual (.refl ι) M.characterEquiv))⟩

end TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.AbsoluteRootData

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- **An absolute root datum comes from a pinning over the algebraic closure.** Let `G` be a
reductive group over a field `k` of characteristic zero, with an absolute root datum `D`. Over the
algebraic closure, `G` has a pinning whose torus is that of `D` and whose based root datum is that
of `D`. -/
theorem exists_pinning_rootModel_baseChange {k : Type u} [Field k] [CharZero k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} (D : AbsoluteRootData H ι X Y)
    [Algebra.Smooth (AlgebraicClosure k)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj)] :
    ∃ p : Pinning (AlgebraicClosure k)
        (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) H.obj) (Module.finrank ℤ X),
      p.torus.definingIdeal =
          CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k) D.torus ∧
        Nonempty (p.torus.RootModel p.borel D.base) := by
  obtain ⟨T, e, hT, hroot, hrefl⟩ := D.exists_splitMaximalTorus_baseChange
  obtain ⟨p, rfl, hp⟩ := T.exists_pinning_rootModel D.base D.reductive.baseChange e hroot
    fun i _ ↦ hrefl i
  exact ⟨p, hT, hp⟩

end TauCeti.AbsoluteRootData
