/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.ComponentIdempotent
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor
public import TauCeti.GroupTheory.FreeGroup.Substitution.Induction
public import TauCeti.RingTheory.PiTensorProduct.Equiv
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Invariant functions on tuples in a semidirect product with a finite constant group

Let `H` be a commutative Hopf algebra over a commutative ring `R`, let a finite group `Q` act on `H`
by `ρ : Q →* Aut H`, and let `J = Spec H ⋊ Q_R` be the semidirect product. There are two forms of
the functions on `Jⁿ` that are invariant under simultaneous conjugation by the normal factor
`Spec H`. The first one is a subalgebra of the `n`-th tensor power of the coordinate algebra of `J`.
The second one is the algebra of the functions on `n`-tuples in the groups `H(A) ⋊ Q` that are
natural in the `R`-algebra `A` and invariant under conjugation by `H(A)`. This file proves that they
agree.

A pair in `H(A) ⋊ Q` gives a point of `J` in `A`, but not each point of `J` has this form if the
spectrum of `A` is not connected. So the comparison uses two facts. The coordinate algebra of `Jⁿ`
is the product over `s : Fin n → Q` of the coordinate algebras of `(Spec H)ⁿ`, and the component at
`s` is the value at the universal tuple of pairs with the components `s`. For the invariance, it is
sufficient to compare values in local rings, and there each point of `J` comes from a pair.

## Main definitions

* `TauCeti.CommHopfAlgCat.pointsFunctorAction`: the action of `Q` on the functor of points of
  `Spec H`.
* `TauCeti.ConstantGroup.tupleCoordinateAlgEquiv`: the coordinate algebra of `J^ι` as a product.
* `TauCeti.ConstantGroup.semidirectInvariants`: the natural invariant functions on tuples of pairs.
* `TauCeti.ConstantGroup.semidirectInvariantsEquiv`: the comparison of the two forms.

## Main results

* `TauCeti.ConstantGroup.mem_tupleInvariantsAlong_coordinateInl_iff`: the invariance of a function
  on `Jⁿ` can be tested on tuples of pairs.
* `TauCeti.ConstantGroup.semidirectInvariantsEquiv_reindexInvariants`,
  `TauCeti.ConstantGroup.semidirectInvariantsEquiv_mergeInvariants`,
  `TauCeti.ConstantGroup.semidirectInvariantsEquiv_componentIdempotent`: the comparison commutes
  with the reindexing of the coordinates and with the multiplication of the last two coordinates,
  and it sends the component idempotents to the indicator functions of the components.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

noncomputable section

open CategoryTheory PiTensorProduct TensorProduct WithConv
open TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

universe u v w w'

namespace TauCeti

namespace CommHopfAlgCat

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R} {Q : Type w} [Monoid Q]
  (ρ : Q →* Aut H)

/-- The action of `Q` on the functor of points of `Spec H`. It is `pointsAction` for each algebra of
values, as an action on the objects of the functor. The definition is exposed, so that the
automorphisms agree by definition with those of `pointsAction`. -/
@[expose] def pointsFunctorAction (A : CommAlgCat.{w'} R) :
    Q →* MulAut ((HopfAlgebra.pointsFunctor (R := R) (H := H)).obj A) :=
  pointsAction ρ A

/-- The action on the functor of points is natural in the algebra of values. -/
theorem map_pointsFunctorAction ⦃A B : CommAlgCat.{w'} R⦄ (f : A ⟶ B) (q : Q)
    (x : (HopfAlgebra.pointsFunctor (R := R) (H := H)).obj A) :
    (HopfAlgebra.pointsFunctor (R := R) (H := H)).map f (pointsFunctorAction ρ A q x) =
      pointsFunctorAction ρ B q ((HopfAlgebra.pointsFunctor (R := R) (H := H)).map f x) :=
  mapValue_pointsAction ρ f.hom q x

end CommHopfAlgCat

namespace ConstantGroup

variable {R : Type u} [CommRing R] {Q : Type u} [Finite Q] [Group Q]
  {H : _root_.CommHopfAlgCat.{u} R} (ρ : Q →* Aut H)

section Evaluation

variable (ι : Type*) [Fintype ι]

/-- The coordinate algebra of `(Spec H ⋊ Q_R)^ι` is the product over `s : ι → Q` of the coordinate
algebras of `(Spec H)^ι`. The component at `s` is the restriction to the part of `(Spec H ⋊ Q_R)^ι`
over `s`. -/
def tupleCoordinateAlgEquiv :
    (⨂[R] _ : ι, (action ρ).coordinateHopfAlgebra) ≃ₐ[R] ((ι → Q) → ⨂[R] _ : ι, H) :=
  (congrAlgEquiv fun _ ↦ semidirectProductAlgEquiv ρ).trans (piAlgEquiv R fun _ _ ↦ H)

theorem tupleCoordinateAlgEquiv_tprod (f : ι → (action ρ).coordinateHopfAlgebra) (s : ι → Q) :
    tupleCoordinateAlgEquiv ρ ι (tprod R f) s =
      tprod R fun i ↦ semidirectProductAlgEquiv ρ (f i) (s i) := by
  simp [tupleCoordinateAlgEquiv]

variable {ι} {A : Type u} [CommRing A] [Algebra R A]

/-- The value of a function on `(Spec H ⋊ Q_R)^ι` at a tuple of pairs in `H(A) ⋊ Q` is the value of
its component at the tuple of the coordinates in `Q`. -/
theorem tupleEval_semidirectPoint (x : ι → WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q)
    (f : ⨂[R] _ : ι, (action ρ).coordinateHopfAlgebra) :
    tupleEval (fun i ↦ semidirectPoint ρ A (x i)) f =
      tupleEval (fun i ↦ (x i).left) (tupleCoordinateAlgEquiv ρ ι f fun i ↦ (x i).right) := by
  induction f using PiTensorProduct.induction_on with
  | smul_tprod a f =>
    rw [map_smul, map_smul, Pi.smul_apply, map_smul, tupleCoordinateAlgEquiv_tprod, tupleEval_tprod,
      tupleEval_tprod]
    simp only [ofConv_semidirectPoint_apply]
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]

end Evaluation

section Invariance

variable {n : ℕ} {f : ⨂[R] _ : Fin n, (action ρ).coordinateHopfAlgebra}

private theorem tupleEval_conj_of_forall
    (hf : ∀ (A : Type u) [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A))
      (x : Fin n → WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q),
      tupleEval (fun i ↦ semidirectPoint ρ A (MulAut.conj (SemidirectProduct.inl g) (x i))) f =
        tupleEval (fun i ↦ semidirectPoint ρ A (x i)) f)
    {S : Type u} [CommRing S] [Algebra R S] (g : WithConv (H →ₐ[R] S))
    (x : Fin n → WithConv ((action ρ).coordinateHopfAlgebra →ₐ[R] S)) :
    tupleEval (fun i ↦ BialgHom.mapDomain (action ρ).coordinateInl.hom g * x i *
      (BialgHom.mapDomain (action ρ).coordinateInl.hom g)⁻¹) f = tupleEval x f := by
  refine MaximalSpectrum.toPiLocalization_injective S (funext fun P ↦ ?_)
  let φ : S →ₐ[R] Localization.AtPrime P.asIdeal := IsScalarTower.toAlgHom R S _
  -- The component at `P` of the map to the product of the localizations is `φ` by definition.
  change φ (tupleEval (fun i ↦ _ * x i * _) f) = φ (tupleEval x f)
  choose y hy using fun i ↦ semidirectPoint_surjective ρ (AlgHom.mapValue φ (x i))
  simp only [map_tupleEval, map_mul, map_inv, ← BialgHom.mapDomain_mapValue_apply, ← hy,
    ← semidirectPoint_conj_inl]
  exact hf _ _ y

/-- A function on `(Spec H ⋊ Q_R)ⁿ` is invariant under conjugation by `Spec H` if its values at the
tuples of points that come from pairs in `H(A) ⋊ Q` do not change under conjugation by `H(A)`. It is
sufficient to compare values in local rings, where each point of `Spec H ⋊ Q_R` comes from a
pair. -/
theorem mem_tupleInvariantsAlong_coordinateInl_iff :
    f ∈ (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n) ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A] (g : WithConv (H →ₐ[R] A))
        (x : Fin n → WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q),
        tupleEval (fun i ↦ semidirectPoint ρ A (MulAut.conj (SemidirectProduct.inl g) (x i))) f =
          tupleEval (fun i ↦ semidirectPoint ρ A (x i)) f := by
  refine ⟨fun hf A _ _ g x ↦ ?_, fun hf ↦ mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ ?_⟩
  · simpa only [semidirectPoint_conj_inl] using tupleEval_conj_mapDomain hf g _
  · -- A commutative semiring that is an algebra over the ring `R` is a ring.
    let _ : CommRing S := (algebraMap R S).commSemiringToCommRing
    exact tupleEval_conj_of_forall ρ hf g x

end Invariance

variable (n : ℕ)

/-- The algebra of the functions on `n`-tuples in `H(A) ⋊ Q` that are natural in the `R`-algebra `A`
and invariant under simultaneous conjugation by `H(A)`. This is `InvariantWordAlgebra.invariants`
for the functor of points of `Spec H` with the action of `Q`. -/
abbrev semidirectInvariants :=
  InvariantWordAlgebra.invariants (pointsFunctor (R := R) (H := H) : CommAlgCat.{u} R ⥤ _)
    (pointsFunctorAction ρ) (map_pointsFunctorAction ρ) n

variable {n}

/-- An invariant function on `(Spec H ⋊ Q_R)ⁿ` gives a natural function on tuples of pairs: its
evaluation at the points of `Spec H ⋊ Q_R` that the pairs give. -/
private def toInvariants :
    (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n) →ₐ[R] semidirectInvariants ρ n :=
  (AlgHom.pi fun A : CommAlgCat.{u} R ↦ AlgHom.pi fun x ↦
    (tupleEval (S := A) fun i ↦ semidirectPoint ρ A (x i)).comp
      ((action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n)).val).codRestrict _
    fun f ↦ InvariantWordAlgebra.mem_invariants.mpr ⟨
      fun a x ↦ (map_tupleEval a.hom _ f.val).trans <| congrArg (tupleEval · f.val) <|
        funext fun i ↦ (mapValue_semidirectPoint ρ a.hom (x i)).trans <|
          congrArg (semidirectPoint ρ _) <| (SemidirectProduct.ext
            ((InvariantWordAlgebra.points_map_left _ _ _ a (x i)).trans
              (pointsFunctor_map_eq_mapValue a (x i).left))
            (InvariantWordAlgebra.points_map_right _ _ _ a (x i))).symm,
      fun _ g x ↦ (congrArg (tupleEval · f.val) <| funext fun i ↦
        semidirectPoint_conj_inl ρ g (x i)).trans <| tupleEval_conj_mapDomain f.property g _⟩

/-- The tuple of pairs in `H(⨂ H) ⋊ Q` with the universal tuple of points of `Spec H` and the
components `s` in `Q`. -/
private def univPair (s : Fin n → Q) (i : Fin n) :
    WithConv (H →ₐ[R] ⨂[R] _ : Fin n, H) ⋊[pointsAction ρ (⨂[R] _ : Fin n, H)] Q :=
  ⟨univTuple R H (Fin n) i, s i⟩

omit [Finite Q] in
/-- The value of a natural function at a tuple of pairs is the image of its value at the universal
tuple with the same components in `Q`. -/
private theorem tupleEval_apply_univPair (F : semidirectInvariants ρ n) (A : CommAlgCat.{u} R)
    (x : Fin n → WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q) :
    tupleEval (fun i ↦ (x i).left) (F.val (.of R (⨂[R] _ : Fin n, H))
      (univPair ρ fun i ↦ (x i).right)) = F.val A x :=
  ((InvariantWordAlgebra.mem_invariants.mp F.property).1
    (CommAlgCat.ofHom (tupleEval fun i ↦ (x i).left) : .of R (⨂[R] _ : Fin n, H) ⟶ A) _).trans <|
      congrArg (F.val A) <| funext fun i ↦ SemidirectProduct.ext
        ((InvariantWordAlgebra.points_map_left ..).trans <|
          (pointsFunctor_map_eq_mapValue _ _).trans (mapValue_tupleEval_univTuple _ i))
        (InvariantWordAlgebra.points_map_right ..)

/-- The function on `(Spec H ⋊ Q_R)ⁿ` of a natural function on tuples of pairs: its component at
`s : Fin n → Q` is the value at the universal tuple with the components `s`. -/
private def ofInvariants : semidirectInvariants ρ n →ₐ[R]
    ⨂[R] _ : Fin n, (action ρ).coordinateHopfAlgebra :=
  (tupleCoordinateAlgEquiv ρ (Fin n)).symm.toAlgHom.comp <|
    AlgHom.pi fun s ↦ (Pi.evalAlgHom R _ (univPair ρ s)).comp <|
      (Pi.evalAlgHom R _ (CommAlgCat.of R (⨂[R] _ : Fin n, H))).comp (semidirectInvariants ρ n).val

private theorem tupleCoordinateAlgEquiv_ofInvariants (F : semidirectInvariants ρ n)
    (s : Fin n → Q) : tupleCoordinateAlgEquiv ρ (Fin n) (ofInvariants ρ F) s =
      F.val (.of R (⨂[R] _ : Fin n, H)) (univPair ρ s) :=
  congrFun ((tupleCoordinateAlgEquiv ρ (Fin n)).apply_symm_apply _) s

private theorem tupleEval_ofInvariants (F : semidirectInvariants ρ n) (A : CommAlgCat.{u} R)
    (x : Fin n → WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q) :
    tupleEval (fun i ↦ semidirectPoint ρ A (x i)) (ofInvariants ρ F) = F.val A x := by
  rw [tupleEval_semidirectPoint, tupleCoordinateAlgEquiv_ofInvariants]
  exact tupleEval_apply_univPair ρ F A x

private theorem ofInvariants_mem (F : semidirectInvariants ρ n) :
    ofInvariants ρ F ∈ (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n) :=
  (mem_tupleInvariantsAlong_coordinateInl_iff ρ).mpr fun A _ _ g x ↦
    (tupleEval_ofInvariants ρ F (.of R A) _).trans <|
      ((InvariantWordAlgebra.mem_invariants.mp F.property).2 (.of R A) g x).trans
        (tupleEval_ofInvariants ρ F (.of R A) x).symm

variable (n) in
/-- **The two forms of invariant functions agree.** The functions on `(Spec H ⋊ Q_R)ⁿ` that are
invariant under simultaneous conjugation by `Spec H` are the natural invariant functions on
`n`-tuples in the groups `H(A) ⋊ Q`. A tuple of pairs is a point of `(Spec H ⋊ Q_R)ⁿ` in one
component, and these points determine a function. -/
def semidirectInvariantsEquiv :
    (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n) ≃ₐ[R] semidirectInvariants ρ n :=
  .ofAlgHom (toInvariants ρ) ((ofInvariants ρ).codRestrict _ (ofInvariants_mem ρ))
    (AlgHom.ext fun F ↦ Subtype.ext <| funext fun A ↦ funext fun x ↦ tupleEval_ofInvariants ρ F A x)
    (AlgHom.ext fun f ↦ Subtype.ext <| (tupleCoordinateAlgEquiv ρ (Fin n)).injective <|
      funext fun s ↦ by
        refine (tupleCoordinateAlgEquiv_ofInvariants ρ _ s).trans ?_
        refine (tupleEval_semidirectPoint ρ (univPair ρ s) f.val).trans ?_
        exact DFunLike.congr_fun tupleEval_univTuple _)

variable {m : ℕ}

-- The lemmas below are not `@[simp]`, because their left sides are not in `simp` normal form:
-- `simp` rewrites the carrier of `(action ρ).coordinateHopfAlgebra` to the tensor product
-- `H ⊗[R] coordinateRing R Q`.

/-- The natural function of `f` has at a tuple of pairs the value of `f` at the points of
`Spec H ⋊ Q_R` that the pairs give. -/
theorem semidirectInvariantsEquiv_apply
    (f : (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin n)) (A : CommAlgCat.{u} R) (x) :
    (semidirectInvariantsEquiv ρ n f).val A x =
      tupleEval (S := A) (fun i ↦ semidirectPoint ρ A (x i)) f.val :=
  (rfl)

/-- The function on `(Spec H ⋊ Q_R)ⁿ` of a natural function `F` has at the points that a tuple of
pairs gives the value of `F` at this tuple. -/
theorem tupleEval_semidirectInvariantsEquiv_symm (F : semidirectInvariants ρ n)
    (A : CommAlgCat.{u} R) (x : Fin n → WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q) :
    tupleEval (fun i ↦ semidirectPoint ρ A (x i)) ((semidirectInvariantsEquiv ρ n).symm F).val =
      F.val A x :=
  tupleEval_ofInvariants ρ F A x

/-- The comparison commutes with the reindexing of the coordinates. -/
theorem semidirectInvariantsEquiv_reindexInvariants (ζ : Fin m → Fin n)
    (f : (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin m)) :
    semidirectInvariantsEquiv ρ n (reindexInvariants ζ f) =
      InvariantWordAlgebra.reindex _ _ _ ζ (semidirectInvariantsEquiv ρ m f) :=
  Subtype.ext <| funext fun A ↦ funext fun x ↦
    (tupleEval_reindexInvariants ζ f _).trans <|
      (InvariantWordAlgebra.reindex_apply _ _ _ ζ (semidirectInvariantsEquiv ρ m f) A x).symm

/-- The inverse of the comparison commutes with the reindexing of the coordinates. -/
theorem semidirectInvariantsEquiv_symm_reindex (ζ : Fin m → Fin n) (F : semidirectInvariants ρ m) :
    (semidirectInvariantsEquiv ρ n).symm (InvariantWordAlgebra.reindex _ _ _ ζ F) =
      reindexInvariants ζ ((semidirectInvariantsEquiv ρ m).symm F) := by
  rw [AlgEquiv.symm_apply_eq, semidirectInvariantsEquiv_reindexInvariants,
    AlgEquiv.apply_symm_apply]

/-- The comparison sends the pullback along the multiplication of the last two coordinates to the
substitution of the product of the last two letters. -/
theorem semidirectInvariantsEquiv_mergeInvariants
    (f : (action ρ).coordinateInl.hom.tupleInvariantsAlong (Fin (n + 1))) :
    semidirectInvariantsEquiv ρ (n + 2) (mergeInvariants f) =
      InvariantWordAlgebra.substitute _ _ _ (FreeGroup.mulLast n)
        (semidirectInvariantsEquiv ρ (n + 1) f) :=
  Subtype.ext <| funext fun A ↦ funext fun x ↦
    (tupleEval_mergeInvariants f _).trans <| Eq.trans
      (congrArg (tupleEval · f.val) <| (Fin.comp_contractNth (· * ·) (· * ·)
        (map_mul (semidirectPoint ρ A)) _ x).symm.trans <|
          congrArg (semidirectPoint ρ A ∘ ·) (FreeGroup.lift_comp_mulLast x).symm) <|
      (InvariantWordAlgebra.substitute_apply _ _ _ _ (semidirectInvariantsEquiv ρ (n + 1) f)
        A x).symm

/-- The inverse of the comparison sends the substitution of the product of the last two letters to
the pullback along the multiplication of the last two coordinates. -/
theorem semidirectInvariantsEquiv_symm_substitute_mulLast (F : semidirectInvariants ρ (n + 1)) :
    (semidirectInvariantsEquiv ρ (n + 2)).symm
        (InvariantWordAlgebra.substitute _ _ _ (FreeGroup.mulLast n) F) =
      mergeInvariants ((semidirectInvariantsEquiv ρ (n + 1)).symm F) := by
  rw [AlgEquiv.symm_apply_eq, semidirectInvariantsEquiv_mergeInvariants,
    AlgEquiv.apply_symm_apply]

/-- The value at a pair `x` of the function on `Spec H ⋊ Q_R` that is the indicator function of
`q ∈ Q` is `1` for `x.right = q` and `0` otherwise. -/
private theorem ofConv_semidirectPoint_delta [DecidableEq Q] {A : Type u} [CommRing A] [Algebra R A]
    (x : WithConv (H →ₐ[R] A) ⋊[pointsAction ρ A] Q) (q : Q) :
    (semidirectPoint ρ A x).ofConv ((action ρ).coordinateRightHom.hom (delta R Q q)) =
      if x.right = q then 1 else 0 := by
  rw [← BialgHom.mapDomain_apply_apply, mapDomain_coordinateRightHom_semidirectPoint]
  split_ifs with h
  · simp [← h]
  · simp [eval_delta_of_ne R Q h]

/-- The comparison sends the component idempotents to the indicator functions of the components. -/
theorem semidirectInvariantsEquiv_componentIdempotent [DecidableEq (Fin n → Q)] (q : Fin n → Q) :
    semidirectInvariantsEquiv ρ n
        (componentIdempotent (action ρ).coordinateInl_coordinateRightHom q) =
      InvariantWordAlgebra.componentFunctions _ _ _ (Pi.single q 1) :=
  Subtype.ext <| funext fun A ↦ funext fun x ↦ by
    classical
    refine Eq.trans ?_ (InvariantWordAlgebra.componentFunctions_apply _ _ _ _ A x).symm
    refine (tupleEval_componentIdempotent _ q _).trans <|
      (Finset.prod_congr rfl fun i _ ↦ ofConv_semidirectPoint_delta ρ (x i) (q i)).trans ?_
    simp [Pi.single_apply, funext_iff, Finset.prod_ite_zero]

/-- The inverse of the comparison sends the indicator functions of the components to the component
idempotents. -/
theorem semidirectInvariantsEquiv_symm_componentFunctions_single [DecidableEq (Fin n → Q)]
    (q : Fin n → Q) :
    (semidirectInvariantsEquiv ρ n).symm
        (InvariantWordAlgebra.componentFunctions _ _ _ (Pi.single q 1)) =
      componentIdempotent (action ρ).coordinateInl_coordinateRightHom q := by
  rw [AlgEquiv.symm_apply_eq, semidirectInvariantsEquiv_componentIdempotent]

end ConstantGroup

end TauCeti
