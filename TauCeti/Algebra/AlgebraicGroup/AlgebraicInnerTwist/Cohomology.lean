/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AlgebraicInnerTwist.Basic
public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Cohomology
import TauCeti.GroupTheory.CrossedCocycle.NonabelianH1

/-!
# Classes of inner twists rigidified by algebraic 1-cocycles

Let `1 → Lˣ → W → Gal(L/k) → 1` be an extension of groups and let `G` be an affine group over `k`.
A triple `(G', ψ, b)` as in `TauCeti.AlgebraicInnerTwist` has the class `[b]` in the set
`H¹_alg(W, G(L))` of classes of algebraic 1-cocycles. For the Weil group of an archimedean local
field, `(G', ψ, b)` is an extended pure inner twist and `[b]` is an element of Kottwitz's set
`B(k, G)`.

Suppose that `k` is the fixed field of `Gal(L/k)`, for instance that `L/k` is Galois. This file
proves that two triples are then isomorphic exactly when their classes are equal. If `L` is
infinite, the classes that occur are basic. So the isomorphism classes embed in the set of basic
classes, and for commutative `G` the embedding is a bijection.

Inflation of cocycles from `Gal(L/k)` to `W` makes the pure inner twists of `G` a full subgroupoid.
If `Gal(L/k)` is discrete, for instance if `L/k` is finite, it consists of the triples with trivial
Newton point.

## Main definitions

* `TauCeti.AlgebraicInnerTwist.algebraicClass`: the class `[b]` of `(G', ψ, b)`.
* `TauCeti.AlgebraicInnerTwist.isoClassToAlgebraicH1`: the class as a function of the isomorphism
  class, with values in the basic classes.
* `TauCeti.AlgebraicInnerTwist.isoClassEquivAlgebraicH1`: the bijection with `H¹_alg(W, G(L))` for
  commutative `G`.
* `TauCeti.AlgebraicInnerTwist.isoClassEquivCentralCocharacter`: for trivial `Gal(L/k)`, the
  bijection with the central cocharacters.
* `TauCeti.AlgebraicInnerTwist.Hom.ofPure`, `TauCeti.AlgebraicInnerTwist.ofPureFunctor`: the
  functor from pure inner twists.

## Main results

* `TauCeti.AlgebraicInnerTwist.nonempty_iso_iff`: isomorphism is equality of classes.
* `TauCeti.AlgebraicInnerTwist.isoClassToAlgebraicH1_injective`: isomorphism classes embed in the
  basic classes.
* `TauCeti.AlgebraicInnerTwist.nonempty_form_iso`: for trivial `Gal(L/k)` the group `G'` is
  isomorphic to `G`.
* `TauCeti.AlgebraicInnerTwist.fullyFaithfulOfPureFunctor`: the functor from pure inner twists is
  fully faithful.
* `TauCeti.AlgebraicInnerTwist.exists_ofPure_eq_iff`: the triples that come from pure inner twists
  are those with trivial Newton point.

## Implementation notes

The classes of the triples and their comparison with isomorphism are adapted from
`TauCeti.RigidInnerTwist.cohomologyClass`, `TauCeti.RigidInnerTwist.nonempty_iso_iff` and
`TauCeti.RigidInnerTwist.isoClassToH1` in
`TauCeti.Algebra.AlgebraicGroup.RigidInnerTwist.Cohomology`, and from their specializations to pure
inner twists in `TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Cohomology`.

## References

* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §4.
* R. E. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728 (2014), §§2.3–2.7, §10.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.AlgebraicInnerTwist

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {W : Type*} [Group W]
  {S : GroupExtension Lˣ W (L ≃ₐ[k] L)} {H : _root_.CommHopfAlgCat.{u} k}
  {P Q : AlgebraicInnerTwist S H}

/-- The class in `H¹_alg(W, G(L))` of the algebraic 1-cocycle of `(G', ψ, b)`. -/
noncomputable def algebraicClass (P : AlgebraicInnerTwist S H) : AlgebraicH1 S H :=
  .mk P.cocycle

/-- The class of `(G', ψ, b)` is the class of `b`. -/
theorem algebraicClass_def (P : AlgebraicInnerTwist S H) :
    P.algebraicClass = .mk P.cocycle :=
  (rfl)

/-- The class of `(G', ψ, b)` is basic, if `L` has infinitely many units. -/
@[simp]
theorem isBasic_algebraicClass [Infinite Lˣ] (P : AlgebraicInnerTwist S H) :
    P.algebraicClass.IsBasic :=
  P.isBasic_mk_cocycle

/-- The class of `(G, id, b)` for a commutative group `G` is the class of `b`. -/
@[simp]
theorem algebraicClass_ofIsCocomm [Coalgebra.IsCocomm k H] (b : AlgebraicCocycle S H) :
    (ofIsCocomm b).algebraicClass = .mk b := by
  rw [algebraicClass_def, ofIsCocomm_cocycle]

/-- If `Gal(L/k)` is trivial, the class of `(G, id, ν)` for a central cocharacter `ν` is the class
of the algebraic 1-cocycle with Newton point `ν`. -/
@[simp]
theorem algebraicClass_ofCentralCocharacter [Subsingleton (L ≃ₐ[k] L)]
    (ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L)
    (hν : HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (WithConv.toConv ν.toAlgHom)) :
    (ofCentralCocharacter ν hν : AlgebraicInnerTwist S H).algebraicClass =
      .mk (.ofCocharacter ν) := by
  rw [algebraicClass_def, ofCentralCocharacter_cocycle]

/-- The class of a pure inner twist in `H¹_alg(W, G(L))` is the image of its class in
`H¹(Gal(L/k), G(L))`. -/
@[simp]
theorem algebraicClass_ofPure (P : PureInnerTwist H L) :
    (ofPure S P).algebraicClass = .ofNonabelianH1 P.cohomologyClass := by
  rw [algebraicClass_def, ofPure_cocycle, PureInnerTwist.cohomologyClass_def,
    AlgebraicH1.ofNonabelianH1_mk]

/-- Isomorphic triples have the same class. -/
theorem Hom.algebraicClass_eq (a : Hom P Q) : P.algebraicClass = Q.algebraicClass :=
  AlgebraicH1.mk_eq_mk_iff.mpr ⟨a.point, a.smul_cocycle⟩

variable (S H) in
/-- The class of an isomorphism class of triples `(G', ψ, b)`, as a basic class. -/
noncomputable def isoClassToAlgebraicH1 [Infinite Lˣ] :
    Quotient (isIsomorphicSetoid (AlgebraicInnerTwist S H)) →
      {x : AlgebraicH1 S H // x.IsBasic} :=
  Quotient.lift (fun P ↦ ⟨P.algebraicClass, P.isBasic_algebraicClass⟩)
    fun _ _ ⟨e⟩ ↦ Subtype.ext (Hom.algebraicClass_eq e.hom)

/-- The class of the isomorphism class of a triple is its class. -/
@[simp]
theorem coe_isoClassToAlgebraicH1_mk [Infinite Lˣ] (P : AlgebraicInnerTwist S H) :
    (isoClassToAlgebraicH1 S H (Quotient.mk _ P) : AlgebraicH1 S H) = P.algebraicClass :=
  (rfl)

section Galois

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)]

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, two triples
`(G', ψ, b)` are isomorphic exactly when their classes are equal. -/
theorem nonempty_iso_iff : Nonempty (P ≅ Q) ↔ P.algebraicClass = Q.algebraicClass := by
  refine ⟨fun ⟨e⟩ ↦ Hom.algebraicClass_eq e.hom, fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := AlgebraicH1.mk_eq_mk_iff.mp h
  exact ⟨(Groupoid.isoEquivHom P Q).symm (homOfPoint g hg)⟩

variable (S H) in
/-- If `L` has infinitely many units and `k` is the fixed field of `Gal(L/k)`, for instance if `L/k`
is a Galois extension of infinite fields, the isomorphism classes of triples `(G', ψ, b)` embed in
the basic classes of `H¹_alg(W, G(L))`. -/
theorem isoClassToAlgebraicH1_injective [Infinite Lˣ] :
    Function.Injective (isoClassToAlgebraicH1 S H) := by
  rintro ⟨P⟩ ⟨Q⟩ h
  exact Quotient.sound (nonempty_iso_iff.mpr (congrArg Subtype.val h))

section Commutative

variable [Coalgebra.IsCocomm k H]

/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, a triple `(G', ψ, b)`
for a commutative group `G` is isomorphic to `(G, id, b)`. -/
theorem nonempty_iso_ofIsCocomm (P : AlgebraicInnerTwist S H) :
    Nonempty (P ≅ ofIsCocomm P.cocycle) := by
  rw [nonempty_iso_iff, algebraicClass_ofIsCocomm, algebraicClass_def]

variable (S H) in
/-- If `k` is the fixed field of `Gal(L/k)`, for instance if `L/k` is Galois, the isomorphism
classes of triples `(G', ψ, b)` for a commutative group `G` are in bijection with
`H¹_alg(W, G(L))`. -/
noncomputable def isoClassEquivAlgebraicH1 :
    Quotient (isIsomorphicSetoid (AlgebraicInnerTwist S H)) ≃ AlgebraicH1 S H where
  toFun := Quotient.lift algebraicClass fun _ _ ⟨e⟩ ↦ Hom.algebraicClass_eq e.hom
  invFun := AlgebraicH1.lift (fun b ↦ Quotient.mk _ (ofIsCocomm b)) fun g b ↦
    Quotient.sound (nonempty_iso_iff.mpr (by simp))
  left_inv := by
    rintro ⟨P⟩
    exact (AlgebraicH1.lift_mk _).trans (Quotient.sound (nonempty_iso_ofIsCocomm P)).symm
  right_inv x := by
    obtain ⟨b, rfl⟩ := AlgebraicH1.mk_surjective x
    rw [AlgebraicH1.lift_mk]
    exact algebraicClass_ofIsCocomm b

/-- The bijection with `H¹_alg(W, G(L))` is the class. -/
@[simp]
theorem isoClassEquivAlgebraicH1_mk (P : AlgebraicInnerTwist S H) :
    isoClassEquivAlgebraicH1 S H (Quotient.mk _ P) = P.algebraicClass :=
  (rfl)

/-- The class of `b` corresponds to the triple `(G, id, b)`. -/
@[simp]
theorem isoClassEquivAlgebraicH1_symm_mk (b : AlgebraicCocycle S H) :
    (isoClassEquivAlgebraicH1 S H).symm (.mk b) = Quotient.mk _ (ofIsCocomm b) := by
  rw [Equiv.symm_apply_eq, isoClassEquivAlgebraicH1_mk, algebraicClass_ofIsCocomm]

end Commutative

section TrivialGalois

variable [Subsingleton (L ≃ₐ[k] L)]

/-- Let `Gal(L/k)` be trivial and let `k` be its fixed field, so that `L = k`. Then the group `G'`
of every triple `(G', ψ, b)` is isomorphic to `G`, because `ψ` is defined over `k`. -/
theorem nonempty_form_iso (P : AlgebraicInnerTwist S H) : Nonempty (P.form ≅ H) :=
  ⟨galoisDescendIso P.iso fun σ ↦ by rw [Subsingleton.elim σ 1, BialgHom.scalarConj_one]⟩

variable [Infinite Lˣ]

variable (S H) in
/-- **Classification for a trivial Galois group.** Let `L` have infinitely many units, let
`Gal(L/k)` be trivial and let `k` be its fixed field, so that `L = k`. Then the isomorphism classes
of triples `(G', ψ, b)` are in bijection with the central cocharacters of `G_L`: the class of
`(G', ψ, b)` corresponds to the Newton point of `b`. -/
noncomputable def isoClassEquivCentralCocharacter :
    Quotient (isIsomorphicSetoid (AlgebraicInnerTwist S H)) ≃
      {ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L //
        HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (WithConv.toConv ν.toAlgHom)} where
  toFun := Quotient.lift
    (fun P ↦ ⟨P.cocycle.newtonPoint, AlgebraicH1.isBasic_mk_iff.mp P.isBasic_mk_cocycle⟩)
    fun _ _ ⟨e⟩ ↦ Subtype.ext (Hom.newtonPoint_eq e.hom)
  invFun ν := Quotient.mk _ (ofCentralCocharacter ν.val ν.property)
  left_inv := by
    rintro ⟨P⟩
    refine Quotient.sound (nonempty_iso_iff.mpr ?_)
    rw [algebraicClass_ofCentralCocharacter, algebraicClass_def]
    exact congrArg AlgebraicH1.mk <| AlgebraicCocycle.newtonPoint_bijective.injective <|
      AlgebraicCocycle.newtonPoint_ofCocharacter _
  right_inv ν := Subtype.ext (by simp)

/-- The central cocharacter of the isomorphism class of `(G', ψ, b)` is the Newton point of `b`. -/
@[simp]
theorem coe_isoClassEquivCentralCocharacter_mk (P : AlgebraicInnerTwist S H) :
    (isoClassEquivCentralCocharacter S H (Quotient.mk _ P)).val = P.cocycle.newtonPoint :=
  (rfl)

/-- The isomorphism class of a central cocharacter `ν` is the one of `(G, id, ν)`. -/
@[simp]
theorem isoClassEquivCentralCocharacter_symm_apply
    (ν : {ν : L ⊗[k] H →ₐc[L] LaurentPolynomial L //
      HopfAlgebra.IsCentralPoint (R := L) (H := L ⊗[k] H) (WithConv.toConv ν.toAlgHom)}) :
    (isoClassEquivCentralCocharacter S H).symm ν =
      Quotient.mk _ (ofCentralCocharacter ν.val ν.property) :=
  (rfl)

end TrivialGalois

end Galois

/-! ### Comparison with pure inner twists -/

variable (S) in
/-- An isomorphism `(f, g)` of pure inner twists is an isomorphism `(f, g)` of the triples that they
give by inflation to `W`. -/
noncomputable def Hom.ofPure {P Q : PureInnerTwist H L} (a : P ⟶ Q) :
    AlgebraicInnerTwist.ofPure S P ⟶ AlgebraicInnerTwist.ofPure S Q where
  iso := RigidInnerTwist.Hom.iso a
  point := RigidInnerTwist.Hom.point a
  baseChangeMap_comp := RigidInnerTwist.Hom.baseChangeMap_comp a
  smul_cocycle := by
    rw [ofPure_cocycle, ofPure_cocycle, ← AlgebraicCocycle.inflate_smul]
    congr 1
    ext1 σ
    simpa using (RigidInnerTwist.Hom.cocycle_eq a σ).symm

/-- Inflation does not change the point `g` of an isomorphism `(f, g)` of pure inner twists. -/
@[simp]
theorem Hom.ofPure_point {P Q : PureInnerTwist H L} (a : P ⟶ Q) :
    Hom.point (Hom.ofPure S a) = RigidInnerTwist.Hom.point a :=
  (rfl)

/-- Inflation does not change the isomorphism `f` over `k` of an isomorphism `(f, g)` of pure inner
twists. -/
@[simp]
theorem Hom.ofPure_iso {P Q : PureInnerTwist H L} (a : P ⟶ Q) :
    Hom.iso (Hom.ofPure S a) = RigidInnerTwist.Hom.iso a :=
  (rfl)

variable (S H) in
/-- The functor from the pure inner twists `(G', ψ, z)` to the triples `(G', ψ, b)`, by inflation of
`z` to `W`. It does not change `ψ` and the isomorphisms `(f, g)`. -/
-- Exposed because the types of the values on morphisms depend on the values on objects.
@[expose, simps obj]
noncomputable def ofPureFunctor : PureInnerTwist H L ⥤ AlgebraicInnerTwist S H where
  obj := ofPure S
  map := Hom.ofPure S
  map_id P := by
    apply hom_ext
    simp only [Hom.ofPure_point, id_point, RigidInnerTwist.id_point]
  map_comp a b := by
    apply hom_ext
    simp only [Hom.ofPure_point, comp_point, RigidInnerTwist.comp_point]

/-- The functor from pure inner twists does not change the point `g` of an isomorphism `(f, g)`. -/
@[simp]
theorem ofPureFunctor_map_point {P Q : PureInnerTwist H L} (a : P ⟶ Q) :
    Hom.point ((ofPureFunctor S H).map a) = RigidInnerTwist.Hom.point a :=
  (rfl)

/-- The functor from pure inner twists does not change the isomorphism `f` over `k` of an
isomorphism `(f, g)`. -/
@[simp]
theorem ofPureFunctor_map_iso {P Q : PureInnerTwist H L} (a : P ⟶ Q) :
    Hom.iso ((ofPureFunctor S H).map a) = RigidInnerTwist.Hom.iso a :=
  (rfl)

variable (S H) in
/-- The functor from pure inner twists is fully faithful: an isomorphism `(f, g)` of the triples is
an isomorphism of the pure inner twists. -/
noncomputable def fullyFaithfulOfPureFunctor : (ofPureFunctor S H).FullyFaithful where
  preimage {P Q} a :=
    { iso := Hom.iso a
      point := Hom.point a
      baseChangeMap_comp := Hom.baseChangeMap_comp a
      cocycle_eq := fun σ ↦ by
        have h := Hom.smul_cocycle a
        obtain ⟨w, rfl⟩ := S.rightHom_surjective σ
        simpa using
          (DFunLike.congr_fun (congrArg AlgebraicCocycle.toCrossedCocycle h) w).symm }

instance : (ofPureFunctor S H).Full := (fullyFaithfulOfPureFunctor S H).full

instance : (ofPureFunctor S H).Faithful := (fullyFaithfulOfPureFunctor S H).faithful

/-- **Pure inner twists are the triples with trivial Newton point**, if `Gal(L/k)` is discrete, for
instance if `L/k` is finite. -/
theorem exists_ofPure_eq_iff [DiscreteTopology (L ≃ₐ[k] L)] :
    (∃ P₀ : PureInnerTwist H L, ofPure S P₀ = P) ↔
      P.cocycle.newtonPoint = trivialCocharacter L (L ⊗[k] H) := by
  refine ⟨by rintro ⟨P₀, rfl⟩; simp, fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := AlgebraicCocycle.mem_range_inflate_iff.mpr h
  let z : NonabelianH1.Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L) :=
    CrossedCocycle.nonabelianCocycleEquiv (fun _ _ ↦ by simp) c
  refine ⟨.mk P.form P.iso z fun σ ↦ ?_, AlgebraicInnerTwist.ext rfl HEq.rfl ?_⟩
  · obtain ⟨w, rfl⟩ := S.rightHom_surjective σ
    simpa [z, ← hc] using P.scalarConj_iso w
  · have hz : z.toCrossedCocycle (fun _ _ ↦ by simp) = c := by ext1 σ; simp [z]
    rw [ofPure_cocycle, hz, hc]

end TauCeti.AlgebraicInnerTwist
