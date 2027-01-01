/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Perfect
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.FilteredColimit
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Fibres of a morphism on points over perfect algebras

Let `f : X ⟶ Y` be a morphism of schemes over a commutative ring `R`. On points over perfect
`R`-algebras of characteristic `p`, the fibre of `f` over a point `Spec S ⟶ Y` is the functor of
points of the scheme `X ×_Y Spec S` over `S`.

If the map induced by `f` on points is the base change of a map `π : E ⟶ F` of functors, then the
fibres of `f` are described by those of `π`. In particular `f` is geometrically connected if the
fibres of `π` over algebraically closed fields are connected, in the sense that every natural map
from their points to locally constant functions is constant. The functors `E` and `F` need not be
representable.

## Main results

* `TauCeti.CommAlgCat.exists_isFiber_perfectPointsFunctor_map`: the fibre of a morphism over a point
  is the functor of points of the base change along this point.
* `TauCeti.CommAlgCat.connectedSpace_left_of_existsUnique_app_eq_const`: a scheme is connected if
  every natural map from its points to locally constant functions is constant.
* `TauCeti.CommAlgCat.geometricallyConnected_left_of_isPullback`: a base change of a map of functors
  with connected fibres is geometrically connected.
-/

public section

open CategoryTheory AlgebraicGeometry Limits CommAlgCat TauCeti.FunctorOfPoints.Perfect

universe u

namespace TauCeti.CommAlgCat

variable {p : ℕ} {R : Type u} [CommRing R] {X : Over (Spec (CommRingCat.of R))}
  {F : PerfectFpAlgCat.{u} p R ⥤ Type u}

section Fiber

variable {Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y) {S : PerfectFpAlgCat.{u} p R}
  {s : ((perfectPointsFunctor p R).obj Y).obj S} {q : Spec (.of S.obj) ⟶ Y.left}
  (hq : Over.Hom.left s = q) {T : PerfectFpAlgCat.{u} p S.obj}

include hq in
/-- The extension of `s` to a perfect `S`-algebra `T` is the composite `Spec T ⟶ Spec S ⟶ Y`. -/
private theorem left_map_perfectStructureMap :
    Over.Hom.left (((perfectPointsFunctor p R).obj Y).map (perfectStructureMap T) s) =
      Spec.map (CommRingCat.ofHom (algebraMap S.obj T.obj)) ≫ q := by
  rw [perfectPointsFunctor_obj_map_apply_left, hq]
  exact congrArg (fun φ : S.obj →+* T.obj ↦ Spec.map (CommRingCat.ofHom φ) ≫ q)
    (RingHom.ext (perfectStructureMap_hom_hom_apply T))

include hq in
/-- A morphism `g : Spec T ⟶ X ×_Y Spec S` over `Spec S` becomes a morphism over `Spec R` after
projection to `X`. -/
private theorem comp_fst_comp_hom (g : Spec (.of T.obj) ⟶ pullback f.left q)
    (hg : g ≫ pullback.snd f.left q = Spec.map (CommRingCat.ofHom (algebraMap S.obj T.obj))) :
    (g ≫ pullback.fst f.left q) ≫ X.hom = Over.hom ((algSpec (.of R)).obj
      (Opposite.op ((perfectRestrictScalars (algebraMap R S.obj)).obj T).obj)) := by
  have hT := Over.w (((perfectPointsFunctor p R).obj Y).map (perfectStructureMap T) s)
  rw [left_map_perfectStructureMap hq] at hT
  rw [← Over.w f, Category.assoc, pullback.condition_assoc, ← Category.assoc, hg]
  exact (Category.assoc ..).symm.trans hT

/-- The projection to `X` of a point `z` of `X ×_Y Spec S` with values in `T`. -/
private noncomputable def fiberPoint
    (z : ((perfectPointsFunctor p S.obj).obj (Over.mk (pullback.snd f.left q))).obj T) :
    ((perfectPointsFunctor p R).obj X).obj
      ((perfectRestrictScalars (algebraMap R S.obj)).obj T) :=
  let g : Spec (.of T.obj) ⟶ pullback f.left q := Over.Hom.left z
  Over.homMk (g ≫ pullback.fst f.left q) (comp_fst_comp_hom f hq g (Over.w z))

/-- The morphism underlying `fiberPoint`. The morphism underlying `z` is given by an equation, since
unifying the types of points over different algebras is slow. -/
private theorem left_fiberPoint
    {z : ((perfectPointsFunctor p S.obj).obj (Over.mk (pullback.snd f.left q))).obj T}
    {g : Spec (.of T.obj) ⟶ pullback f.left q} (hz : Over.Hom.left z = g) :
    Over.Hom.left (fiberPoint f hq z) = g ≫ pullback.fst f.left q := by
  subst hz
  rfl

/-- `fiberPoint` is natural. -/
private theorem fiberPoint_map {T' : PerfectFpAlgCat.{u} p S.obj} (χ : T ⟶ T')
    (z : ((perfectPointsFunctor p S.obj).obj (Over.mk (pullback.snd f.left q))).obj T) :
    fiberPoint f hq
      (((perfectPointsFunctor p S.obj).obj (Over.mk (pullback.snd f.left q))).map χ z) =
      ((perfectPointsFunctor p R).obj X).map
        ((perfectRestrictScalars (algebraMap R S.obj)).map χ) (fiberPoint f hq z) := by
  let g : Spec (.of T.obj) ⟶ pullback f.left q := Over.Hom.left z
  let r : Spec (.of T'.obj) ⟶ Spec (.of T.obj) :=
    Spec.map (CommRingCat.ofHom χ.hom.hom.toRingHom)
  have h₁ : Over.Hom.left
      (((perfectPointsFunctor p S.obj).obj (Over.mk (pullback.snd f.left q))).map χ z) = r ≫ g :=
    perfectPointsFunctor_obj_map_apply_left χ z
  have h₂ := perfectPointsFunctor_obj_map_apply_left
    ((perfectRestrictScalars (algebraMap R S.obj)).map χ) (fiberPoint f hq z)
  -- By definition restriction of scalars does not change the ring map underlying `χ`.
  have h₃ : r ≫ Over.Hom.left (fiberPoint f hq z) = r ≫ g ≫ pullback.fst f.left q :=
    congrArg (r ≫ ·) (left_fiberPoint f hq rfl)
  exact Over.OverMorphism.ext <| (left_fiberPoint f hq h₁).trans <|
    (Category.assoc ..).trans <| h₃.symm.trans h₂.symm

include hq in
/-- **The fibre of a morphism over a point.** For a morphism `f : X ⟶ Y` of schemes over `R` and a
point `s` of `Y` with values in a perfect `R`-algebra `S`, given by `q : Spec S ⟶ Y`, the fibre over
`s` of the map induced by `f` on points over perfect algebras is the functor of points of the base
change `X ×_Y Spec S`, as a scheme over `S`. It is included by the projection to `X`. -/
theorem exists_isFiber_perfectPointsFunctor_map :
    ∃ j : (perfectPointsFunctor p S.obj).obj (Over.mk (pullback.snd f.left q)) ⟶
        perfectRestrictScalars (algebraMap R S.obj) ⋙ (perfectPointsFunctor p R).obj X,
      IsFiber ((perfectPointsFunctor p R).map f) s j ∧
        ∀ (T : PerfectFpAlgCat.{u} p S.obj) (z), Over.Hom.left (j.app T z) =
          (Over.Hom.left z : Spec (.of T.obj) ⟶ pullback f.left q) ≫ pullback.fst f.left q := by
  let j : (perfectPointsFunctor p S.obj).obj (Over.mk (pullback.snd f.left q)) ⟶
      perfectRestrictScalars (algebraMap R S.obj) ⋙ (perfectPointsFunctor p R).obj X :=
    { app T := ↾fun z ↦ fiberPoint f hq z
      naturality T T' χ := ConcreteCategory.hom_ext _ _ (fiberPoint_map f hq χ) }
  have key {W : Scheme.{u}} (g : W ⟶ pullback f.left q) :
      (g ≫ pullback.fst f.left q) ≫ f.left = (g ≫ pullback.snd f.left q) ≫ q := by
    rw [Category.assoc, pullback.condition, Category.assoc]
  refine ⟨j, ⟨fun T z z' h ↦ Over.OverMorphism.ext ?_, fun {T x} ↦ ⟨?_, fun hx ↦ ?_⟩⟩,
    fun T z ↦ left_fiberPoint f hq rfl⟩
  · have h' := (left_fiberPoint f hq rfl).symm.trans <|
      (congrArg Over.Hom.left h).trans (left_fiberPoint f hq rfl)
    exact pullback.hom_ext h' ((Over.w z).trans (Over.w z').symm)
  · rintro ⟨z, rfl⟩
    refine Over.OverMorphism.ext <| (perfectPointsFunctor_map_app_apply_left f _).trans ?_
    refine Eq.trans ?_ (left_map_perfectStructureMap hq).symm
    refine (congrArg (· ≫ f.left) (left_fiberPoint f hq rfl)).trans ?_
    exact (key (Over.Hom.left z)).trans (congrArg (· ≫ q) (Over.w z))
  · have h := (perfectPointsFunctor_map_app_apply_left f x).symm.trans <|
      (congrArg Over.Hom.left hx).trans (left_map_perfectStructureMap hq)
    let g : Spec (.of T.obj) ⟶ pullback f.left q := pullback.lift (Over.Hom.left x) _ h
    let z : ((perfectPointsFunctor p S.obj).obj (Over.mk (pullback.snd f.left q))).obj T :=
      Over.homMk g (pullback.lift_snd ..)
    exact ⟨z, Over.OverMorphism.ext ((left_fiberPoint f hq rfl).trans (pullback.lift_fst ..))⟩

end Fiber

variable [Fact p.Prime]

/-- **Connectedness is detected on points.** Let `X` be a scheme over `R` with `p = 0` in all its
residue fields, and let `T` be a set with at least two elements. Suppose that every natural map
which sends the points of `X` over a perfect `R`-algebra `A` to locally constant functions on
`Spec A` with values in `T` is constant, with a unique value. Then `X` is connected. The uniqueness
excludes that `X` is empty. -/
theorem connectedSpace_left_of_existsUnique_app_eq_const
    (hX : ∀ t : X.left, (p : X.left.residueField t) = 0) {T : Type u} [Nontrivial T]
    (h : ∀ g : (perfectPointsFunctor p R).obj X ⟶ ObjectProperty.ι _ ⋙
        forget₂ (CommAlgCat R) CommRingCat ⋙ PrimeSpectrum.locallyConstantFunctor T,
      ∃! t : T, ∀ (A : PerfectFpAlgCat.{u} p R) (x : ((perfectPointsFunctor p R).obj X).obj A),
        g.app A x = LocallyConstant.const _ t) : ConnectedSpace X.left := by
  -- A locally constant function `φ` on `X` gives a natural map by composition with points.
  let g (φ : LocallyConstant X.left T) : (perfectPointsFunctor p R).obj X ⟶ ObjectProperty.ι _ ⋙
      forget₂ (CommAlgCat R) CommRingCat ⋙ PrimeSpectrum.locallyConstantFunctor T :=
    { app A := ↾fun x ↦ φ.comap ⟨Over.Hom.left x, (Over.Hom.left x).continuous⟩
      naturality A B ψ := ConcreteCategory.hom_ext _ _ fun x ↦ LocallyConstant.ext
        fun q : PrimeSpectrum B.obj ↦ congrArg φ <|
          (congrArg (fun f : Spec (.of B.obj) ⟶ X.left ↦ f q)
            (perfectPointsFunctor_obj_map_apply_left ψ x)).trans (Scheme.Hom.comp_apply _ _ _) }
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  have : Nonempty X.left := by
    by_contra hX'
    have : IsEmpty X.left := not_nonempty_iff.1 hX'
    have hconst (t : T) (A : PerfectFpAlgCat.{u} p R)
        (x : ((perfectPointsFunctor p R).obj X).obj A) :
        (g (.const _ a)).app A x = LocallyConstant.const _ t :=
      LocallyConstant.ext fun q ↦ isEmptyElim (Over.Hom.left x q)
    exact hab ((h _).unique (hconst a) (hconst b))
  have : PreconnectedSpace X.left := preconnectedSpace_of_forall_constant fun s hs v w ↦ ?_
  · exact ⟨‹_›⟩
  -- Replace the values of `s` by `a` and `b`. The result is constant on geometric points of `X`.
  let φ : LocallyConstant X.left T :=
    (⟨s, (IsLocallyConstant.iff_continuous s).2 hs⟩ : LocallyConstant X.left Bool).map (cond · a b)
  obtain ⟨t, ht, -⟩ := h (g φ)
  have key (w : X.left) : φ w = t := by
    obtain ⟨_, hK, x, hx⟩ := exists_perfectPoint_left_eq hX (X.left.fromSpecAlgebraicClosure w)
    let η : PrimeSpectrum (AlgebraicClosure (X.left.residueField w)) := ⊥
    have hw := (congrArg (fun f : Spec (.of (AlgebraicClosure (X.left.residueField w))) ⟶
      X.left ↦ f η) hx).trans (X.left.fromSpecAlgebraicClosure_apply w η)
    exact (congrArg φ hw).symm.trans (LocallyConstant.congr_fun (ht _ x) η)
  have hφ : cond (s v) a b = cond (s w) a b := (key v).trans (key w).symm
  cases hv : s v <;> cases hw : s w <;> simp_all [hab.symm]

/-- **Geometric connectedness is detected on points.** Let `f` be the base change of a map
`π : E ⟶ F` of functors along a map from the points of a scheme `Y` to `F`, and suppose that `p = 0`
in all residue fields of `Y`. Let `T` be a set with at least two elements. Suppose that, over each
algebraically closed field `K` of characteristic `p`, the fibres of `π` are connected, in the sense
that every natural map from their points to locally constant functions with values in `T` is
constant, with a unique value. Then `f` is geometrically connected. -/
theorem geometricallyConnected_left_of_isPullback {Y : Over (Spec (CommRingCat.of R))}
    (hY : ∀ t : Y.left, (p : Y.left.residueField t) = 0)
    {E : PerfectFpAlgCat.{u} p R ⥤ Type u} {π : E ⟶ F} {f : X ⟶ Y}
    {x : (perfectPointsFunctor p R).obj X ⟶ E} {y : (perfectPointsFunctor p R).obj Y ⟶ F}
    (h : IsPullback x ((perfectPointsFunctor p R).map f) π y) {T : Type u} [Nontrivial T]
    (hπ : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K]
      (hK : isPerfectFpAlgebra p (of R K)) (e : F.obj ⟨of R K, hK⟩),
      ∃ (H : PerfectFpAlgCat.{u} p K ⥤ Type u)
        (j : H ⟶ perfectRestrictScalars (algebraMap R K) ⋙ E), IsFiber π e j ∧
          ∀ g : H ⟶ ObjectProperty.ι _ ⋙ forget₂ (CommAlgCat K) CommRingCat ⋙
              PrimeSpectrum.locallyConstantFunctor T,
            ∃! t : T, ∀ (A : PerfectFpAlgCat.{u} p K) (z : H.obj A),
              g.app A z = LocallyConstant.const _ t) :
    GeometricallyConnected f.left := by
  refine geometricallyConnected_iff_forall_connectedSpace_pullback_of_isAlgClosed.2
    fun K _ _ q ↦ ?_
  obtain ⟨_, hK, a, ha⟩ := exists_perfectPoint_left_eq hY q
  obtain ⟨H, j, hj, hH⟩ := hπ K hK (y.app _ a)
  obtain ⟨j₀, hj₀, -⟩ := exists_isFiber_perfectPointsFunctor_map f ha
  obtain ⟨e, -⟩ := (hj₀.comp_isPullback h).exists_iso hj
  have hZ (t : ↥(pullback f.left q)) : (p : (pullback f.left q).residueField t) = 0 := by
    have hp : (p : K) = 0 := hK.natCast_eq_zero
    by_contra ht
    exact (Spec.natCast_residueField_ne_zero_iff _).1
      ((pullback.snd f.left q).natCast_residueField_ne_zero_iff.1 ht) hp
  refine connectedSpace_left_of_existsUnique_app_eq_const (p := p) (R := K)
    (X := Over.mk (pullback.snd f.left q)) hZ (T := T) fun g ↦ ?_
  obtain ⟨t, ht, ht'⟩ := hH (e.inv ≫ g)
  refine ⟨t, fun A z ↦ ?_, fun t' h' ↦ ht' t' fun A z ↦ h' A _⟩
  simpa using ht A (e.hom.app A z)

end TauCeti.CommAlgCat
