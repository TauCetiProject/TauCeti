/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.SigmaOver
public import TauCeti.AlgebraicGeometry.Stack.Substack
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.NonspecialLocus
public import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# Open substacks of the stack of vector bundles given by vanishing of cohomology

Let `X` be a scheme over a base `B` and `V` a finite locally free sheaf on `X`. The stack
`Bun_n(X/B)` of vector bundles of rank `n` on `X` is the stack over all schemes whose objects over
`T` are a morphism `T ⟶ B` and a vector bundle `E` of rank `n` on `X_T = X ×_B T`. If `X` is
quasi-compact and quasi-separated over `B`, the *nonspecial substack* of `V` consists of the
`(T ⟶ B, E)` such that `H¹(X_t, (E ⊗ V_T)_t) = 0` for all points `t` of `T`, where `V_T` is the
pullback of `V` to `X_T`.

If `X` is proper, flat and locally of finite presentation over `B`, then the nonspecial substack is
open in `Bun_n(X/B)`. Let moreover `P` be a line bundle on `X` ample relatively to `B`. Then the
nonspecial substacks of the twists `V ⊗ P^m` exhaust `Bun_n(X/B)`: a family over a quasi-compact
base `T` lies in the substack of `V ⊗ P^m` for all large `m`. If `X` is of finite type and
quasi-separated over `B` with fibres of dimension at most one, then the nonspecial substack grows
when `V` is twisted by a line bundle globally generated relatively to `B`.

Let `B` be the spectrum of a field `k`, let `X` be a curve over `k`, and let `V` be a line bundle.
Then the vector bundles on `X` itself, that is, the objects over `Spec k`, which lie in one of these
substacks have Harder–Narasimhan slopes bounded below, and the other way round `H¹` of the twist by
`P^m` vanishes for all large `m` and all vector bundles with slopes at least a given `μ`. This is
not stated here in terms of the substacks. It follows from the results on coherent sheaves in
`TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.Nonspecial`. For general `V` there need not be a
lower bound: if `V = 0`, then the nonspecial substack is all of `Bun_n(X/B)`.

The substacks are not shown to be of finite type here. This needs further conditions, such as `V`
being a line bundle and the degree being fixed.

## Main definitions

In the namespace `TauCeti.AlgebraicGeometry.vectorBundleStack`:

* `nonspecialLocus`: for a vector bundle `E` on `X_T`, the points `t` of `T` such that
  `H¹(X_t, (E ⊗ V_T)_t) = 0`.
* `nonspecialSubstack`: the substack of `Bun_n(X/B)` of the vector bundles whose nonspecial locus is
  the whole base.

## Main results

* `nonspecialLocus_map`: the nonspecial locus is compatible with pullback along `T' ⟶ T`, if `X` is
  quasi-compact and quasi-separated over `B`.
* `nonspecialSubstack_eq_ofLocus`: the nonspecial substack as a substack given by a pointwise
  condition.
* `comap_nonspecialSubstack_eq_ofMono`: its inverse image in a scheme `T` over which a vector bundle
  is given is the nonspecial locus of this bundle.
* `isOpen_nonspecialSubstack`: the nonspecial substack is open, if `X` is proper, flat and locally
  of finite presentation over `B`.
* `nonspecialSubstack_le_nonspecialSubstack_iff`: inclusions of nonspecial substacks are inclusions
  of the nonspecial loci of all vector bundles.
* `nonspecialSubstack_le_nonspecialSubstack_tensor`: it grows when `V` is twisted by a line bundle
  globally generated relatively to `B`, in relative dimension at most one.
* `eventually_nonspecialSubstack_prop`: for `X` as in the openness statement and `P` relatively
  ample, a family over a quasi-compact base lies in the nonspecial substack of `V ⊗ P^m` for all
  large `m`.
* `eq_top_of_forall_nonspecialSubstack_le`: a substack containing all these substacks is everything.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory

namespace TauCeti.AlgebraicGeometry.vectorBundleStack

open _root_.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.sigmaOver (Obj Hom lift pullId vert_rfl)

universe u

noncomputable section

variable (n : ℕ) {B : Scheme.{u}} (X : Over B) (V : FiniteLocallyFreeSheaf X.left)

/-- The nonspecial locus of a vector bundle `E` of rank `n` on `X_T`, with respect to a finite
locally free sheaf `V` on `X`: the set of the points `t` of `T` with `H¹(X_t, (E ⊗ V_T)_t) = 0`. -/
def nonspecialLocus {T : Over B} (E : (vectorBundleStack n X).obj (.mk (op T))) : Set T.left :=
  (((objEquiv n X T).functor.obj E).of.obj ⊗
    (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom X.hom)).obj V).nonspecialLocus
      (pullback.fst T.hom X.hom)

/-- The nonspecial locus of `E` with respect to `V` is the nonspecial locus of the finite locally
free sheaf `E ⊗ V_T` on `X_T`, relatively to the projection `X_T ⟶ T`. -/
theorem nonspecialLocus_def {T : Over B} (E : (vectorBundleStack n X).obj (.mk (op T))) :
    nonspecialLocus n X V E = (((objEquiv n X T).functor.obj E).of.obj ⊗
      (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom X.hom)).obj V).nonspecialLocus
        (pullback.fst T.hom X.hom) :=
  (rfl)

variable {n X V} in
/-- A point `t` of `T` lies in the nonspecial locus of `E` when `H¹(X_t, (E ⊗ V_T)_t) = 0`. -/
@[simp]
theorem mem_nonspecialLocus {T : Over B} {E : (vectorBundleStack n X).obj (.mk (op T))}
    {t : T.left} : t ∈ nonspecialLocus n X V E ↔ Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback ((pullback.fst T.hom X.hom).fiberι t)).obj
        (((objEquiv n X T).functor.obj E).of.obj ⊗
          (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom X.hom)).obj V).obj) 1) := by
  rw [nonspecialLocus_def, FiniteLocallyFreeSheaf.mem_nonspecialLocus]

variable {n X}

/-- Isomorphic vector bundles have the same nonspecial locus. -/
theorem nonspecialLocus_congr {T : Over B} {E F : (vectorBundleStack n X).obj (.mk (op T))}
    (e : E ≅ F) : nonspecialLocus n X V E = nonspecialLocus n X V F :=
  FiniteLocallyFreeSheaf.nonspecialLocus_congr ((ObjectProperty.ι _).mapIso
    ((Core.inclusion _).mapIso ((objEquiv n X T).functor.mapIso e)) ▷ᵢ _) _

/-- The nonspecial locus only depends on the isomorphism class of the sheaf `V`. -/
theorem nonspecialLocus_congr_right {V W : FiniteLocallyFreeSheaf X.left} (e : V ≅ W) {T : Over B}
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    nonspecialLocus n X V E = nonspecialLocus n X W E :=
  FiniteLocallyFreeSheaf.nonspecialLocus_congr
    (_ ◁ᵢ (FiniteLocallyFreeSheaf.pullback _).mapIso e) _

/-- If `X` is quasi-compact and quasi-separated over `B`, the nonspecial locus is compatible with
pullback: for `φ : T' ⟶ T`, the nonspecial locus of the pullback of `E` to `X_{T'}` is the inverse
image of the nonspecial locus of `E`. -/
-- `↓` because `Pseudofunctor.mapping_map` would otherwise first rewrite the pullback of `E`.
@[simp↓]
theorem nonspecialLocus_map [QuasiCompact X.hom] [QuasiSeparated X.hom] {T T' : Over B}
    (φ : T' ⟶ T) (E : (vectorBundleStack n X).obj (.mk (op T))) :
    nonspecialLocus n X V (((vectorBundleStack n X).map φ.op.toLoc).toFunctor.obj E) =
      φ.left ⁻¹' nonspecialLocus n X V E := by
  -- `X_{T'} ⟶ X_T` is by definition the morphism of fibre products induced by `φ` and `𝟙 X`.
  have hφ : ((Over.fiberProduct B).obj X).map φ ≫ pullback.snd T.hom X.hom =
      pullback.snd T'.hom X.hom := pullback.lift_snd _ _ _
  refine (FiniteLocallyFreeSheaf.nonspecialLocus_congr ?_ _).trans
    (FiniteLocallyFreeSheaf.nonspecialLocus_pullback_of_isPullback
      (Over.isPullback_pullback_map_left X.hom φ) _)
  -- The finite locally free sheaf underlying a pullback of a sheaf of rank `n` is by definition the
  -- pullback of the underlying one (`FixedRank.pullback_obj_obj`).
  exact ((ObjectProperty.ι _).mapIso ((Core.inclusion _).mapIso ((mapObjEquivIso n X φ).app E)) ⊗ᵢ
    ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hφ).app V).symm) ≪≫
    Functor.Monoidal.μIso (FiniteLocallyFreeSheaf.pullback _) _ _

/-- The nonspecial locus of `E` with respect to a twist `V ⊗ P` is that of the twist of `E ⊗ V_T` by
the line bundle `P_T`. -/
theorem nonspecialLocus_tensor (P : InvertibleSheaf X.left) {T : Over B}
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    nonspecialLocus n X (V ⊗ (InvertibleSheaf.toFiniteLocallyFree _).obj P) E =
      ((((objEquiv n X T).functor.obj E).of.obj ⊗
        (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom X.hom)).obj V) ⊗
          (InvertibleSheaf.toFiniteLocallyFree _).obj
            ((InvertibleSheaf.pullback (pullback.snd T.hom X.hom)).obj P)).nonspecialLocus
              (pullback.fst T.hom X.hom) :=
  FiniteLocallyFreeSheaf.nonspecialLocus_congr
    (_ ◁ᵢ ((Functor.Monoidal.μIso (FiniteLocallyFreeSheaf.pullback _) _ _).symm ≪≫
      _ ◁ᵢ InvertibleSheaf.pullbackToFiniteLocallyFreeIso _ P) ≪≫ (α_ _ _ _).symm) _

/-- If `X` is proper, flat and locally of finite presentation over `B`, then the nonspecial locus of
a vector bundle on `X_T` is open in `T`. -/
theorem isOpen_nonspecialLocus [IsProper X.hom] [Flat X.hom] [LocallyOfFinitePresentation X.hom]
    {T : Over B} (E : (vectorBundleStack n X).obj (.mk (op T))) :
    IsOpen (nonspecialLocus n X V E) :=
  FiniteLocallyFreeSheaf.isOpen_nonspecialLocus _ _

/-- If `X` is of finite type and quasi-separated over `B` with fibres of dimension at most one, then
the nonspecial locus grows when `V` is twisted by a line bundle globally generated relatively to
`B`. -/
theorem nonspecialLocus_subset_nonspecialLocus_tensor [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [QuasiSeparated X.hom] [RelativeDimensionLE 1 X.hom]
    {P : InvertibleSheaf X.left}
    (hP : (LineBundleClass.mk P).IsRelativelyGloballyGenerated X.hom) {T : Over B}
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    nonspecialLocus n X V E ⊆
      nonspecialLocus n X (V ⊗ (InvertibleSheaf.toFiniteLocallyFree _).obj P) E := by
  rw [nonspecialLocus_tensor]
  refine FiniteLocallyFreeSheaf.nonspecialLocus_subset_nonspecialLocus_tensor _ ?_
  rw [← LineBundleClass.pullback_mk]
  exact hP.pullback_of_commSq (IsPullback.of_hasPullback T.hom X.hom).flip.toCommSq

/-- Let `X` be proper, flat and locally of finite presentation over `B`, and let `P` be a line
bundle ample relatively to `B`. For a vector bundle `E` on `X_T` with `T` quasi-compact, the
nonspecial locus of `E` with respect to `V ⊗ P^m` is all of `T` for all large `m`. -/
theorem eventually_nonspecialLocus_tensor_objTensorPow_eq_univ [IsProper X.hom] [Flat X.hom]
    [LocallyOfFinitePresentation X.hom] {P : InvertibleSheaf X.left}
    (hP : (LineBundleClass.mk P).IsRelativelyAmple X.hom) {T : Over B} [CompactSpace T.left]
    (E : (vectorBundleStack n X).obj (.mk (op T))) :
    ∀ᶠ m in Filter.atTop, nonspecialLocus n X
      (V ⊗ (InvertibleSheaf.toFiniteLocallyFree _).obj (P.objTensorPow m)) E = Set.univ := by
  have h := hP.of_isPullback (IsPullback.of_hasPullback T.hom X.hom).flip
  rw [LineBundleClass.pullback_mk] at h
  filter_upwards [FiniteLocallyFreeSheaf.eventually_nonspecialLocus_tensor_objTensorPow_eq_univ
    (((objEquiv n X T).functor.obj E).of.obj ⊗
        (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom X.hom)).obj V) h] with m hm
  rw [nonspecialLocus_tensor, ← hm]
  refine FiniteLocallyFreeSheaf.nonspecialLocus_tensor_congr _ ?_ _
  simp only [← LineBundleClass.pullback_mk, LineBundleClass.mk_objTensorPow,
    LineBundleClass.pullback_pow]

/-- Isomorphic objects of `Bun_n(X/B)` over a scheme `T` have the same nonspecial locus. -/
theorem nonspecialLocus_fiber_congr {T : Scheme.{u}}
    {x y : (StackInGroupoids.sigmaOver (vectorBundleStack n X)).toSchPseudofunctor.obj
      (.mk (op T))} (e : x ≅ y) :
    nonspecialLocus n X V (Obj.fiber x) = nonspecialLocus n X V (Obj.fiber y) := by
  obtain ⟨a, E⟩ := x
  obtain ⟨b, F⟩ := y
  obtain rfl : a = b := Hom.base_eq e.hom
  -- Now `e` identifies `E` with the pullback of `F` along the identity of `T`.
  exact nonspecialLocus_congr V (asIso (Hom.fiber e.hom) ≪≫ pullId _ _ (vert_rfl a) F)

/-- If `X` is quasi-compact and quasi-separated over `B`, the nonspecial locus of the pullback along
`g : T' ⟶ T` of an object of `Bun_n(X/B)` over `T` is the inverse image of its nonspecial locus. -/
-- `↓` because `simp` would otherwise first rewrite the pullback of `x`.
@[simp↓]
theorem nonspecialLocus_fiber_map [QuasiCompact X.hom] [QuasiSeparated X.hom] {T T' : Scheme.{u}}
    (g : T' ⟶ T) (x : (StackInGroupoids.sigmaOver (vectorBundleStack n X)).toSchPseudofunctor.obj
      (.mk (op T))) :
    nonspecialLocus n X V (Obj.fiber (((StackInGroupoids.sigmaOver
      (vectorBundleStack n X)).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)) =
        g ⁻¹' nonspecialLocus n X V (Obj.fiber x) :=
  -- The pullback of `x` along `g` has, by definition, the bundle of `x` pulled back along `g`.
  nonspecialLocus_map V (lift g (Obj.base x)) (Obj.fiber x)

variable (n X)

/-- The nonspecial substack of `Bun_n(X/B)` with respect to a finite locally free sheaf `V` on `X`:
its objects over `T` are the vector bundles `E` of rank `n` on `X_T` with `H¹(X_t, (E ⊗ V_T)_t) = 0`
for every point `t` of `T`. -/
def nonspecialSubstack [QuasiCompact X.hom] [QuasiSeparated X.hom] :
    Substack (StackInGroupoids.sigmaOver (vectorBundleStack n X)) :=
  .ofLocus (fun _ x ↦ nonspecialLocus n X V (Obj.fiber x))
    (fun _ _ _ e ↦ nonspecialLocus_fiber_congr V e) (fun _ _ g x ↦ nonspecialLocus_fiber_map V g x)

/-- The nonspecial substack is the substack of the pointwise condition given by the nonspecial
locus. So the results on `Substack.ofLocus` apply to it. -/
theorem nonspecialSubstack_eq_ofLocus [QuasiCompact X.hom] [QuasiSeparated X.hom] :
    nonspecialSubstack n X V = .ofLocus (fun _ x ↦ nonspecialLocus n X V (Obj.fiber x))
      (fun _ _ _ e ↦ nonspecialLocus_fiber_congr V e)
      (fun _ _ g x ↦ nonspecialLocus_fiber_map V g x) :=
  (rfl)

variable {n X V}

/-- A vector bundle belongs to the nonspecial substack when its nonspecial locus is the whole
base. -/
@[simp]
theorem nonspecialSubstack_prop_iff [QuasiCompact X.hom] [QuasiSeparated X.hom] {T : Scheme.{u}}
    {x : (StackInGroupoids.sigmaOver (vectorBundleStack n X)).toSchPseudofunctor.obj
      (.mk (op T))} :
    (nonspecialSubstack n X V).prop _ x ↔ nonspecialLocus n X V (Obj.fiber x) = Set.univ :=
  Substack.ofLocus_prop_iff ..

/-- A vector bundle `E` on `X_K`, for a field `K` over `B`, belongs to the nonspecial substack with
respect to `V` exactly when `H¹(X_K, E ⊗ V_K) = 0`. -/
theorem nonspecialSubstack_prop_iff_of_field [QuasiCompact X.hom] [QuasiSeparated X.hom]
    {K : Type u} [Field K]
    {x : (StackInGroupoids.sigmaOver (vectorBundleStack n X)).toSchPseudofunctor.obj
      (.mk (op (Spec (.of K))))} :
    (nonspecialSubstack n X V).prop _ x ↔ Subsingleton (Scheme.Modules.Cohomology
      (((objEquiv n X (.mk (Obj.base x))).functor.obj (Obj.fiber x)).of.obj ⊗
        (FiniteLocallyFreeSheaf.pullback (pullback.snd (Obj.base x) X.hom)).obj V).obj
          1) := by
  let : (pullback (Obj.base x) X.hom).Over (Spec (.of K)) := ⟨pullback.fst _ _⟩
  rw [nonspecialSubstack_prop_iff, Set.eq_univ_iff_forall, nonspecialLocus_def]
  -- The source and the structure morphism of `Over.mk (Obj.base x)` are `Spec K` and `Obj.base x`,
  -- and `↘` is the projection `pullback.fst` chosen above, by definition.
  exact (forall_congr' fun s : Spec (.of K) ↦
    FiniteLocallyFreeSheaf.mem_nonspecialLocus_iff_of_field (k := K)
      (Z := pullback (Obj.base x) X.hom) _ s).trans (forall_const _)

/-- The nonspecial substack of `V` is contained in that of `W` exactly when the nonspecial locus of
every vector bundle with respect to `V` is contained in that with respect to `W`. -/
@[simp]
theorem nonspecialSubstack_le_nonspecialSubstack_iff [QuasiCompact X.hom] [QuasiSeparated X.hom]
    {W : FiniteLocallyFreeSheaf X.left} : nonspecialSubstack n X V ≤ nonspecialSubstack n X W ↔
      ∀ ⦃T : Over B⦄ (E : (vectorBundleStack n X).obj (.mk (op T))),
        nonspecialLocus n X V E ⊆ nonspecialLocus n X W E :=
  -- An object of `Bun_n(X/B)` over a scheme `T` is by definition a morphism `T ⟶ B` with a bundle.
  Substack.ofLocus_le_ofLocus_iff.trans
    ⟨fun h T E ↦ h (T := T.left) ⟨T.hom, E⟩, fun h _ x ↦ h (Obj.fiber x)⟩

/-- The nonspecial substack only depends on the isomorphism class of the sheaf `V`. -/
theorem nonspecialSubstack_congr [QuasiCompact X.hom] [QuasiSeparated X.hom]
    {W : FiniteLocallyFreeSheaf X.left} (e : V ≅ W) :
    nonspecialSubstack n X V = nonspecialSubstack n X W :=
  Substack.ofLocus_eq_ofLocus_iff.2 fun _ _ ↦ nonspecialLocus_congr_right e _

/-- The inverse image of the nonspecial substack under a morphism `y` from a scheme `T` is the open
subscheme `W` of `T`, if `W` is the nonspecial locus of the vector bundle on `X_T` which corresponds
to `y`. This locus is open if `X` is proper, flat and locally of finite presentation over `B`, see
`isOpen_nonspecialLocus`. -/
theorem comap_nonspecialSubstack_eq_ofMono [QuasiCompact X.hom] [QuasiSeparated X.hom]
    {T : Scheme.{u}}
    (y : (StackInGroupoids.ofScheme T).Hom (StackInGroupoids.sigmaOver (vectorBundleStack n X)))
    (W : T.Opens) (hW : (W : Set T) = nonspecialLocus n X V (Obj.fiber
      ((y.app (.mk (op T))).toFunctor.obj
        ((StackInGroupoids.ofScheme.objEquiv T T).symm (𝟙 T))))) :
    (nonspecialSubstack n X V).comap y = .ofMono W.ι := by
  rw [nonspecialSubstack_eq_ofLocus]
  exact Substack.comap_ofLocus_eq_ofMono _ _ _ y W hW

variable (V) in
/-- **Openness.** If `X` is proper, flat and locally of finite presentation over `B`, then the
nonspecial substacks of `Bun_n(X/B)` are open. -/
theorem isOpen_nonspecialSubstack [IsProper X.hom] [Flat X.hom]
    [LocallyOfFinitePresentation X.hom] : (nonspecialSubstack n X V).IsOpen :=
  Substack.isOpen_ofLocus _ _ _ fun _ x ↦ isOpen_nonspecialLocus V (Obj.fiber x)

variable (n V) in
/-- If `X` is of finite type and quasi-separated over `B` with fibres of dimension at most one, then
the nonspecial substack grows when `V` is twisted by a line bundle globally generated relatively to
`B`. -/
theorem nonspecialSubstack_le_nonspecialSubstack_tensor [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [QuasiSeparated X.hom] [RelativeDimensionLE 1 X.hom]
    {P : InvertibleSheaf X.left}
    (hP : (LineBundleClass.mk P).IsRelativelyGloballyGenerated X.hom) :
    nonspecialSubstack n X V ≤
      nonspecialSubstack n X (V ⊗ (InvertibleSheaf.toFiniteLocallyFree _).obj P) :=
  nonspecialSubstack_le_nonspecialSubstack_iff.2 fun _ _ ↦
    nonspecialLocus_subset_nonspecialLocus_tensor V hP _

variable (V) in
/-- **Exhaustion.** Let `X` be proper, flat and locally of finite presentation over `B`, and let `P`
be a line bundle ample relatively to `B`. A family of vector bundles over a quasi-compact base lies
in the nonspecial substack of `V ⊗ P^m` for all large `m`. -/
theorem eventually_nonspecialSubstack_prop [IsProper X.hom] [Flat X.hom]
    [LocallyOfFinitePresentation X.hom] {P : InvertibleSheaf X.left}
    (hP : (LineBundleClass.mk P).IsRelativelyAmple X.hom) {T : Scheme.{u}} [CompactSpace T]
    (x : (StackInGroupoids.sigmaOver (vectorBundleStack n X)).toSchPseudofunctor.obj
      (.mk (op T))) :
    ∀ᶠ m in Filter.atTop, (nonspecialSubstack n X
      (V ⊗ (InvertibleSheaf.toFiniteLocallyFree _).obj (P.objTensorPow m))).prop _ x := by
  -- The source of `Over.mk (Obj.base x)` is `T` by definition.
  have : CompactSpace (Over.mk (Obj.base x)).left := ‹_›
  simpa only [nonspecialSubstack_prop_iff] using
    eventually_nonspecialLocus_tensor_objTensorPow_eq_univ V hP (Obj.fiber x)

variable (V) in
/-- The nonspecial substacks of the twists `V ⊗ P^m` by powers of a line bundle ample relatively to
`B` exhaust `Bun_n(X/B)`: a substack which contains all of them is the whole stack. -/
theorem eq_top_of_forall_nonspecialSubstack_le [IsProper X.hom] [Flat X.hom]
    [LocallyOfFinitePresentation X.hom] {P : InvertibleSheaf X.left}
    (hP : (LineBundleClass.mk P).IsRelativelyAmple X.hom)
    {Z : Substack (StackInGroupoids.sigmaOver (vectorBundleStack n X))}
    (hZ : ∀ m, nonspecialSubstack n X
      (V ⊗ (InvertibleSheaf.toFiniteLocallyFree _).obj (P.objTensorPow m)) ≤ Z) : Z = ⊤ := by
  refine Substack.eq_top_of_forall_isAffine fun T _ x ↦ ?_
  obtain ⟨m, hm⟩ := (eventually_nonspecialSubstack_prop V hP x).exists
  exact Substack.le_iff.1 (hZ m) x hm

end

end TauCeti.AlgebraicGeometry.vectorBundleStack
