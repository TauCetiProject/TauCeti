/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Shrink
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Basic
public import TauCeti.Algebra.AlgebraicGroup.PointsFunctor

/-!
# The generic tuple of points of a commutative Hopf algebra

Let `H` be a commutative Hopf algebra over a commutative ring `k`, with an action of a group `Q`
on its functor of points. For a finite type `ι` and `s : ι → Q`, the generic tuple is the universal
tuple of points of `H`, with the component `s` in `Q`. It has values in the coordinate algebra of
`H^ι`. Each tuple with the component `s` is its image under exactly one morphism. Hence a natural
function on tuples is determined by its values at the generic tuples.

If the coefficient algebras are in the universe of the coordinate algebra of `H^ι`, then the value
of a natural function at a tuple is the evaluation of its value at the universal tuple of points.

## Main declarations

* `TauCeti.InvariantWordAlgebra.points_map_mk`: a morphism acts on the component in `H`.
* `TauCeti.InvariantWordAlgebra.tupleEval_apply_univTuple`: a natural function on tuples is the
  evaluation of its value at the universal tuple.
* `TauCeti.InvariantWordAlgebra.genericTuple`: the generic tuple.
* `TauCeti.InvariantWordAlgebra.exists_map_genericTuple_eq` and
  `TauCeti.InvariantWordAlgebra.hom_ext_genericTuple`: its universal property.
* `TauCeti.InvariantWordAlgebra.eq_of_genericTuple_eq` and
  `TauCeti.InvariantWordAlgebra.invariants_ext_genericTuple`: a natural function on tuples is
  determined by its values at the generic tuples, over each base ring.
-/

public section

open CategoryTheory TauCeti.HopfAlgebra WithConv
open scoped TensorProduct

universe u v w a b

namespace TauCeti

noncomputable section

namespace InvariantWordAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable {Q : Type w} [Group Q]
variable {φ : ∀ R : CommAlgCat.{a} k, Q →* MulAut ((pointsFunctor (H := H)).obj R)}
variable {hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q)
  (x : (pointsFunctor (H := H)).obj R),
  (pointsFunctor (H := H)).map f (φ R q x) = φ T q ((pointsFunctor (H := H)).map f x)}

/-- A homomorphism of coefficient algebras acts on the component in `H`. -/
theorem points_map_mk {R T : CommAlgCat.{a} k} (f : R ⟶ T) (x : WithConv (H →ₐ[k] R)) (s : Q) :
    (points (pointsFunctor (H := H)) φ hφ).map f (SemidirectProduct.mk x s) =
      SemidirectProduct.mk (AlgHom.mapValue f.hom x) s :=
  SemidirectProduct.ext ((points_map_left ..).trans (pointsFunctor_map_eq_mapValue f x))
    (points_map_right ..)

variable {ι : Type b} [Finite ι] [DecidableEq ι] [Small.{a} (⨂[k] _ : ι, H)]

variable (φ hφ) in
/-- The generic `ι`-tuple of points of `H`, with values in the coordinate algebra of `H^ι`, and with
the component `s` in `Q`. The coordinate algebra is replaced by its copy in the universe `a` of
the algebras on which the functor of points is defined. -/
def genericTuple (s : ι → Q) :
    ι → (points (pointsFunctor (H := H)) φ hφ).obj
      (.of k (Shrink.{a} (⨂[k] _ : ι, H))) :=
  fun i ↦ ⟨AlgHom.mapValue (Shrink.algEquiv k _).symm.toAlgHom (univTuple k H (ι) i), s i⟩

omit [Finite ι] in
@[simp]
theorem genericTuple_left (s : ι → Q) (i : ι) :
    (genericTuple φ hφ s i).left =
      AlgHom.mapValue (Shrink.algEquiv k _).symm.toAlgHom (univTuple k H (ι) i) :=
  (rfl)

omit [Finite ι] in
@[simp]
theorem genericTuple_right (s : ι → Q) (i : ι) : (genericTuple φ hφ s i).right = s i :=
  (rfl)

/-- Each tuple is the image of the generic tuple with the same component in `Q`. -/
theorem exists_map_genericTuple_eq {R : CommAlgCat.{a} k} {s : ι → Q}
    {x : ι → (points (pointsFunctor (H := H)) φ hφ).obj R} (hx : ∀ i, (x i).right = s i) :
    ∃ f : .of k (Shrink.{a} (⨂[k] _ : ι, H)) ⟶ R,
      (points (pointsFunctor (H := H)) φ hφ).map f ∘ genericTuple φ hφ s = x := by
  have := Fintype.ofFinite ι
  let f : .of k (Shrink.{a} (⨂[k] _ : ι, H)) ⟶ R :=
    CommAlgCat.ofHom ((tupleEval fun i ↦ (x i).left).comp (Shrink.algEquiv k _).toAlgHom)
  refine ⟨f, funext fun i ↦ (points_map_mk f _ (s i)).trans <| SemidirectProduct.ext ?_ (hx i).symm⟩
  dsimp only [f]
  rw [AlgHom.mapValue_mapValue, CommAlgCat.hom_ofHom, AlgHom.comp_assoc, AlgEquiv.comp_symm,
    AlgHom.comp_id]
  exact mapValue_tupleEval_univTuple _ i

/-- A morphism out of the coordinate algebra of `H^ι` is determined by the image of the generic
tuple. With `exists_map_genericTuple_eq` this is the universal property of the generic tuple. -/
theorem hom_ext_genericTuple {R : CommAlgCat.{a} k} {s : ι → Q}
    {f g : .of k (Shrink.{a} (⨂[k] _ : ι, H)) ⟶ R}
    (h : (points (pointsFunctor (H := H)) φ hφ).map f ∘ genericTuple φ hφ s =
      (points (pointsFunctor (H := H)) φ hφ).map g ∘ genericTuple φ hφ s) : f = g := by
  have e : f.hom.comp (Shrink.algEquiv k _).symm.toAlgHom =
      g.hom.comp (Shrink.algEquiv k (⨂[k] _ : ι, H)).symm.toAlgHom := by
    refine PiTensorProduct.algHom_ext fun i ↦ ?_
    have hl := (points_map_left (pointsFunctor (H := H)) φ hφ f (genericTuple φ hφ s i)).symm.trans
      ((congrArg SemidirectProduct.left (congrFun h i)).trans
        (points_map_left (pointsFunctor (H := H)) φ hφ g (genericTuple φ hφ s i)))
    have hi := congrArg WithConv.ofConv ((HopfAlgebra.pointsFunctor_map_eq_mapValue f _).symm.trans
      (hl.trans (HopfAlgebra.pointsFunctor_map_eq_mapValue g _)))
    simpa only [genericTuple_left, AlgHom.mapValue_apply, ofConv_toConv, ← AlgHom.comp_assoc,
      univTuple_ofConv] using hi
  apply CommAlgCat.hom_ext
  exact (AlgHom.cancel_right (Shrink.algEquiv k _).symm.surjective).mp e

/-- **A natural function on tuples is determined by the generic tuple.** Two functions on tuples
that are natural in the algebra and agree at the generic tuple with the component `s` in `Q` agree
at all tuples with this component. The functions do not have to be invariant. -/
theorem eq_of_genericTuple_eq
    {f h : ∀ R : CommAlgCat.{a} k,
      (ι → (points (pointsFunctor (H := H)) φ hφ).obj R) → R}
    (hf : ∀ {R S : CommAlgCat.{a} k} (g : R ⟶ S) x,
      g.hom (f R x) = f S ((points (pointsFunctor (H := H)) φ hφ).map g ∘ x))
    (hh : ∀ {R S : CommAlgCat.{a} k} (g : R ⟶ S) x,
      g.hom (h R x) = h S ((points (pointsFunctor (H := H)) φ hφ).map g ∘ x))
    {s : ι → Q} (e : f _ (genericTuple φ hφ s) = h _ (genericTuple φ hφ s))
    {R : CommAlgCat.{a} k} {x : ι → (points (pointsFunctor (H := H)) φ hφ).obj R}
    (hx : ∀ i, (x i).right = s i) : f R x = h R x := by
  obtain ⟨g, hg⟩ := exists_map_genericTuple_eq hx
  rw [← hg, ← hf, ← hh, e]

/-- Invariant functions on tuples that agree at all generic tuples are equal. For trivial `Q` there
is one generic tuple. -/
theorem invariants_ext_genericTuple {n : ℕ} [Small.{a} (⨂[k] _ : Fin n, H)]
    {f h : invariants (pointsFunctor (H := H)) φ hφ n}
    (e : ∀ s, f.val _ (genericTuple φ hφ s) = h.val _ (genericTuple φ hφ s)) : f = h :=
  Subtype.ext <| funext fun _ ↦ funext fun x ↦
    eq_of_genericTuple_eq (mem_invariants.mp f.property).1 (mem_invariants.mp h.property).1
      (e fun i ↦ (x i).right) fun _ ↦ rfl

end InvariantWordAlgebra

/-! ### The universal tuple -/

namespace InvariantWordAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable {Q : Type w} [Group Q] {ι : Type b} [Fintype ι] [DecidableEq ι]
variable {φ : ∀ R : CommAlgCat.{max b u v} k, Q →* MulAut ((pointsFunctor (H := H)).obj R)}
variable {hφ : ∀ ⦃R T : CommAlgCat.{max b u v} k⦄ (f : R ⟶ T) (q : Q)
  (x : (pointsFunctor (H := H)).obj R),
  (pointsFunctor (H := H)).map f (φ R q x) = φ T q ((pointsFunctor (H := H)).map f x)}

/-- The value of a natural function at a tuple with the components `x` in `H` and `s` in `Q` is the
evaluation at `x` of its value at the universal tuple of points of `H` with the components `s`. The
function does not have to be invariant. -/
theorem tupleEval_apply_univTuple
    {f : ∀ R : CommAlgCat.{max b u v} k, (ι → (points (pointsFunctor (H := H)) φ hφ).obj R) → R}
    (hf : ∀ {R S : CommAlgCat.{max b u v} k} (g : R ⟶ S) x,
      g.hom (f R x) = f S ((points (pointsFunctor (H := H)) φ hφ).map g ∘ x))
    (R : CommAlgCat.{max b u v} k) (x : ι → WithConv (H →ₐ[k] R)) (s : ι → Q) :
    tupleEval x (f (.of k (⨂[k] _ : ι, H)) fun i ↦ SemidirectProduct.mk (univTuple k H ι i) (s i)) =
      f R fun i ↦ SemidirectProduct.mk (x i) (s i) :=
  (hf (CommAlgCat.ofHom (tupleEval x)) _).trans <| congrArg (f R) <| funext fun i ↦
    (points_map_mk _ _ _).trans <|
      congrArg (SemidirectProduct.mk · (s i)) (mapValue_tupleEval_univTuple x i)

end InvariantWordAlgebra

end

end TauCeti
