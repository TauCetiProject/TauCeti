/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Cubical.Refined
public import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
public import TauCeti.AlgebraicGeometry.Over.Opens
public import TauCeti.AlgebraicTopology.CubicalModule.Connection.Fiber
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Cubical cycle complexes with supports

Let `X` be a scheme locally of finite type over a field `k` and `Z` a closed subset of `X`, with
open complement `U`. The complex of cubical cycles on `X` with supports in `Z` is the homotopy fibre
of the restriction of cubical cycles from `X` to `U`. It is a cochain complex indexed by `ℤ`, whose
term of degree `-n` consists of the pairs of a normalized cycle on `𝔸ⁿ_X` and one on `𝔸ⁿ⁺¹_U`, with
differential `(α, β) ↦ (∂ α, α|_U - ∂ β)`. Here `α` is the first projection `mappingCocone.fst` of
the homotopy fibre, and `β` is the negative of the second one, `mappingCocone.snd`. The cycles on
`X` need not be supported on `Z`: the second component records why their restriction to `U` is
trivial.

The construction is given in terms of `U`. It is covariant for shrinking `U`, that is for enlarging
the support, contravariant for flat morphisms and covariant for proper morphisms.

The same homotopy fibre can be formed with the refined cycles, whose faces vanish except possibly
the face at `0` in the first coordinate. The main result is that the inclusion of the refined
version is a homotopy equivalence, with integral coefficients and over every field, and that it is
compatible with these operations. It follows from the connections on the cubical cycles of `X` and
of `U` (`Chow.cubicalCycleConnection`), because the retraction and the homotopy they define commute
with restriction to `U` on the level of cycles. Being homotopy equivalent, the two complexes remain
so after applying any additive functor in each degree, in particular after tensoring with a ring of
coefficients.

## Main definitions

* `Chow.cubicalCycleRestrictionArrow`: the restriction of cubical cycles from `X` to `U`, as an
  arrow of cubical abelian groups.
* `Chow.cubicalCycleSupportComplex`: the complex of cubical cycles with supports in the complement
  of `U`.
* `Chow.refinedCubicalCycleSupportComplex`: the version for refined cycles.
* `Chow.refinedCubicalCycleSupportHomotopyEquiv`: the inclusion of the refined version is a homotopy
  equivalence.
* `Chow.cubicalCycleRestrictionArrowPullback`: flat pullback, and enlargement of supports.
* `Chow.cubicalCycleRestrictionArrowMap`: proper pushforward.

## Main results

* `Chow.intHomotopyFiber_map_cubicalCycleRestrictionArrowPullback_comp_inv` and
  `Chow.intHomotopyFiber_map_cubicalCycleRestrictionArrowMap_comp_inv`: the retractions onto the
  refined versions commute with these operations.
* `Chow.intHomotopyFiber_map_cubicalCycleRestrictionArrowPullback_f_comp_homotopyInvHomId_hom` and
  `Chow.intHomotopyFiber_map_cubicalCycleRestrictionArrowMap_f_comp_homotopyInvHomId_hom`: so do the
  homotopies from the retractions to the identity.
* `Chow.cubicalCycleRestrictionArrowPullback_comp_cubicalCycleRestrictionArrowMap`: base change for
  flat pullback and proper pushforward with supports.
* `Chow.acyclic_cubicalCycleSupportComplex_top`: with empty support, the complex is acyclic.

## References

* J. I. Burgos Gil and E. Feliu, [*Higher arithmetic Chow groups*](https://arxiv.org/abs/0907.5169),
  Proposition 1.20, §2.1 and §2.2.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.CubicalModule (normalizedComplexFunctor refinedComplexFunctor refinedComplexFunctorι)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k]

section Defs

variable (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  (U : X.Opens) (j : ℤ)

/-- The **restriction of cubical cycles to an open subscheme** `U` of `X`, as an arrow of cubical
abelian groups. -/
@[expose] def cubicalCycleRestrictionArrow : Arrow (CubicalModule.{u} ℤ) :=
  Arrow.mk (cubicalCycleModulePullback k U.ι 0 (add_zero j))

@[simp]
theorem cubicalCycleRestrictionArrow_left :
    (cubicalCycleRestrictionArrow k X U j).left = cubicalCycleModule k X j :=
  (rfl)

@[simp]
theorem cubicalCycleRestrictionArrow_right :
    (cubicalCycleRestrictionArrow k X U j).right = cubicalCycleModule k U j :=
  (rfl)

@[simp]
theorem cubicalCycleRestrictionArrow_hom :
    (cubicalCycleRestrictionArrow k X U j).hom =
      cubicalCycleModulePullback k U.ι 0 (add_zero j) :=
  (rfl)

/-- The **complex of cubical cycles with supports** in the closed complement of an open subscheme
`U` of `X`: the homotopy fibre of the restriction of cubical cycles from `X` to `U`. -/
abbrev cubicalCycleSupportComplex : CochainComplex (ModuleCat.{u} ℤ) ℤ :=
  normalizedComplexFunctor.intHomotopyFiber.obj (cubicalCycleRestrictionArrow k X U j)

/-- The **complex of refined cubical cycles with supports** in the closed complement of an open
subscheme `U` of `X`: the homotopy fibre of the restriction of refined cubical cycles from `X` to
`U`. -/
abbrev refinedCubicalCycleSupportComplex : CochainComplex (ModuleCat.{u} ℤ) ℤ :=
  refinedComplexFunctor.intHomotopyFiber.obj (cubicalCycleRestrictionArrow k X U j)

/-- The inclusion of the refined cubical cycles with supports into all normalized cubical cycles
with supports is a **homotopy equivalence**, with integral coefficients and over every field. -/
def refinedCubicalCycleSupportHomotopyEquiv :
    HomotopyEquiv (refinedCubicalCycleSupportComplex k X U j)
      (cubicalCycleSupportComplex k X U j) :=
  -- Here and below, the compatibility of the pullback with the connections is used for the arrow
  -- `cubicalCycleRestrictionArrow k X U j`, whose map is this pullback by definition
  -- (`cubicalCycleRestrictionArrow_hom`). `rw` does not apply, because the types of the connections
  -- depend on the arrow.
  CubicalModule.Connection.refinedFiberHomotopyEquiv (φ := cubicalCycleRestrictionArrow k X U j)
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k U.ι 0 (add_zero j))

/-- The homotopy equivalence is the map of homotopy fibres induced by the inclusion of the refined
complexes. This is not a `simp` lemma: `simp` keeps the two maps of the equivalence, for which
`refinedCubicalCycleSupportHomotopyEquiv_hom_comp_inv` is stated. -/
theorem refinedCubicalCycleSupportHomotopyEquiv_hom :
    (refinedCubicalCycleSupportHomotopyEquiv k X U j).hom =
      (NatTrans.intHomotopyFiber refinedComplexFunctorι).app
        (cubicalCycleRestrictionArrow k X U j) :=
  CubicalModule.Connection.refinedFiberHomotopyEquiv_hom
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k U.ι 0 (add_zero j))

/-- The homotopy inverse is the retraction onto the refined cycles given by the connections on the
cubical cycles of `X` and `U`. Like `refinedCubicalCycleSupportHomotopyEquiv_hom`, this is not a
`simp` lemma. -/
theorem refinedCubicalCycleSupportHomotopyEquiv_inv :
    (refinedCubicalCycleSupportHomotopyEquiv k X U j).inv =
      CubicalModule.Connection.refinedFiberRetraction (φ := cubicalCycleRestrictionArrow k X U j)
        (cubicalCycleConnection_conn_cubicalCycleModulePullback k U.ι 0 (add_zero j)) :=
  CubicalModule.Connection.refinedFiberHomotopyEquiv_inv
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k U.ι 0 (add_zero j))

/-- The retraction onto the refined cubical cycles with supports is a left inverse of the inclusion,
and not only up to homotopy. -/
@[reassoc (attr := simp)]
theorem refinedCubicalCycleSupportHomotopyEquiv_hom_comp_inv :
    (refinedCubicalCycleSupportHomotopyEquiv k X U j).hom ≫
      (refinedCubicalCycleSupportHomotopyEquiv k X U j).inv = 𝟙 _ := by
  rw [refinedCubicalCycleSupportHomotopyEquiv_hom, refinedCubicalCycleSupportHomotopyEquiv_inv]
  exact
    CubicalModule.Connection.intHomotopyFiber_refinedComplexFunctorι_app_comp_refinedFiberRetraction
      _

/-- The homotopy from the retraction onto the refined cycles to the identity is the one given by the
connections on the cubical cycles of `X` and `U`. Its components are described by
`CubicalModule.Connection.refinedFiberHomotopy_hom_fst_f` and
`CubicalModule.Connection.refinedFiberHomotopy_hom_snd_v`. -/
theorem refinedCubicalCycleSupportHomotopyEquiv_homotopyInvHomId_hom (p q : ℤ) :
    (refinedCubicalCycleSupportHomotopyEquiv k X U j).homotopyInvHomId.hom p q =
      (CubicalModule.Connection.refinedFiberHomotopy (φ := cubicalCycleRestrictionArrow k X U j)
        (cubicalCycleConnection_conn_cubicalCycleModulePullback k U.ι 0 (add_zero j))).hom p q :=
  CubicalModule.Connection.refinedFiberHomotopyEquiv_homotopyInvHomId_hom
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k U.ι 0 (add_zero j)) p q

end Defs

variable {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [Z.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (Z ↘ Spec (.of k))]
  {j j' j'' : ℤ}

/-- With empty support, the complex of cubical cycles is acyclic. -/
theorem acyclic_cubicalCycleSupportComplex_top :
    (cubicalCycleSupportComplex k X ⊤ j).Acyclic := by
  have : IsIso (cubicalCycleRestrictionArrow k X ⊤ j).hom := by
    rw [cubicalCycleRestrictionArrow_hom]
    exact isIso_cubicalCycleModulePullback (Scheme.Opens.ι ⊤) (add_zero j)
  rw [cubicalCycleSupportComplex, Functor.intHomotopyFiber_obj,
    ChainComplex.acyclic_intHomotopyFiber_iff_quasiIso]
  infer_instance

/-! ### Flat pullback and enlargement of supports -/

section Pullback

/-- **Flat pullback of cubical cycles with supports**, as a morphism of arrows. Let `f : Y ⟶ X` be
flat of pure relative dimension `e`, and let `U ⊆ X` and `V ⊆ Y` be open with `f(V) ⊆ U`, so that
the complement of `V` contains the inverse image of the complement of `U`. For `f` the identity this
is the enlargement of the support. -/
def cubicalCycleRestrictionArrowPullback (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))]
    (e : ℕ) [PureRelativeDimension e f] (h : j + e = j') {U : X.Opens} {V : Y.Opens}
    (hV : V ≤ f ⁻¹ᵁ U) :
    cubicalCycleRestrictionArrow k X U j ⟶ cubicalCycleRestrictionArrow k Y V j' :=
  haveI := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  Arrow.homMk (cubicalCycleModulePullback k f e h)
    (cubicalCycleModulePullback k (f.resLE U V hV) e h)
    (cubicalCycleModulePullback_comp_eq_comp (f.resLE_comp_ι hV).symm _ _ _ _)

variable (f : Y ⟶ X) [Flat f] [f.IsOver (Spec (.of k))] (e : ℕ) [PureRelativeDimension e f]
  (h : j + e = j') {U : X.Opens} {V : Y.Opens} (hV : V ≤ f ⁻¹ᵁ U)

@[simp]
theorem cubicalCycleRestrictionArrowPullback_left :
    (cubicalCycleRestrictionArrowPullback k f e h hV).left = cubicalCycleModulePullback k f e h :=
  (rfl)

@[simp]
theorem cubicalCycleRestrictionArrowPullback_right :
    haveI := f.locallyOfFiniteType_of_isOver (Spec (.of k))
    (cubicalCycleRestrictionArrowPullback k f e h hV).right =
      cubicalCycleModulePullback k (f.resLE U V hV) e h :=
  (rfl)

/-- Pullback of cubical cycles with supports along the identity is the identity. -/
@[simp]
theorem cubicalCycleRestrictionArrowPullback_id (U : X.Opens) :
    cubicalCycleRestrictionArrowPullback k (𝟙 X) 0 (add_zero j) (Scheme.Hom.id_preimage U).ge =
      𝟙 _ := by
  refine Arrow.hom_ext _ _ ?_ ?_
  · rw [cubicalCycleRestrictionArrowPullback_left, Arrow.id_left]
    exact cubicalCycleModulePullback_id
  · rw [cubicalCycleRestrictionArrowPullback_right, Arrow.id_right]
    refine Eq.trans ?_ cubicalCycleModulePullback_id
    congr 1
    exact (Scheme.Hom.resLE_id _).trans (X.homOfLE_rfl U)

/-- Flat pullback of cubical cycles with supports is functorial. -/
@[reassoc]
theorem cubicalCycleRestrictionArrowPullback_comp (g : X ⟶ Z) [Flat g] [g.IsOver (Spec (.of k))]
    (e' d : ℕ) [PureRelativeDimension e' g]
    [PureRelativeDimension d (f ≫ g)] {i : ℤ} (hd : i + d = j') (hg : i + e' = j) {W : Z.Opens}
    (hU : U ≤ g ⁻¹ᵁ W) :
    cubicalCycleRestrictionArrowPullback k (f ≫ g) d hd
        (hV.trans (f.preimage_mono hU)) =
      cubicalCycleRestrictionArrowPullback k g e' hg hU ≫
        cubicalCycleRestrictionArrowPullback k f e h hV := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have := g.locallyOfFiniteType_of_isOver (Spec (.of k))
  have hr := f.resLE_comp_resLE hV g hU
  have : PureRelativeDimension d (f.resLE U V hV ≫ g.resLE W U hU) := hr ▸ inferInstance
  refine Arrow.hom_ext _ _ ?_ ?_
  · rw [Arrow.comp_left, cubicalCycleRestrictionArrowPullback_left,
      cubicalCycleRestrictionArrowPullback_left, cubicalCycleRestrictionArrowPullback_left]
    exact cubicalCycleModulePullback_comp f g e e' d hd hg h
  · rw [Arrow.comp_right, cubicalCycleRestrictionArrowPullback_right,
      cubicalCycleRestrictionArrowPullback_right, cubicalCycleRestrictionArrowPullback_right]
    refine Eq.trans ?_
      (cubicalCycleModulePullback_comp (f.resLE U V hV) (g.resLE W U hU) e e' d hd hg h)
    congr 1
    exact hr.symm

/-- Flat pullback of cubical cycles with supports commutes with the retractions onto the refined
cycles. -/
@[reassoc]
theorem intHomotopyFiber_map_cubicalCycleRestrictionArrowPullback_comp_inv :
    normalizedComplexFunctor.intHomotopyFiber.map
          (cubicalCycleRestrictionArrowPullback k f e h hV) ≫
        (refinedCubicalCycleSupportHomotopyEquiv k Y V j').inv =
      (refinedCubicalCycleSupportHomotopyEquiv k X U j).inv ≫
        refinedComplexFunctor.intHomotopyFiber.map
          (cubicalCycleRestrictionArrowPullback k f e h hV) := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  rw [refinedCubicalCycleSupportHomotopyEquiv_inv, refinedCubicalCycleSupportHomotopyEquiv_inv]
  -- The components of the morphism of arrows are these pullbacks by definition
  -- (`cubicalCycleRestrictionArrowPullback_left` and `cubicalCycleRestrictionArrowPullback_right`);
  -- the types of the connections depend on the arrows, so `rw` does not apply.
  exact CubicalModule.Connection.refinedFiberRetraction_naturality _ _ _
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k f e h)
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k (f.resLE U V hV) e h)

/-- Flat pullback of cubical cycles with supports commutes with the homotopies from the retractions
to the identity. -/
@[reassoc]
theorem intHomotopyFiber_map_cubicalCycleRestrictionArrowPullback_f_comp_homotopyInvHomId_hom
    (p q : ℤ) :
    (normalizedComplexFunctor.intHomotopyFiber.map
          (cubicalCycleRestrictionArrowPullback k f e h hV)).f p ≫
        (refinedCubicalCycleSupportHomotopyEquiv k Y V j').homotopyInvHomId.hom p q =
      (refinedCubicalCycleSupportHomotopyEquiv k X U j).homotopyInvHomId.hom p q ≫
        (normalizedComplexFunctor.intHomotopyFiber.map
          (cubicalCycleRestrictionArrowPullback k f e h hV)).f q := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  rw [refinedCubicalCycleSupportHomotopyEquiv_homotopyInvHomId_hom,
    refinedCubicalCycleSupportHomotopyEquiv_homotopyInvHomId_hom]
  -- As for the retractions, the components are these pullbacks by definition.
  exact CubicalModule.Connection.refinedFiberHomotopy_hom_naturality _ _ _
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k f e h)
    (cubicalCycleConnection_conn_cubicalCycleModulePullback k (f.resLE U V hV) e h) p q

end Pullback

/-! ### Proper pushforward -/

section Pushforward

/-- **Proper pushforward of cubical cycles with supports**, as a morphism of arrows: for `f : X ⟶ Y`
proper and `U ⊆ Y` open, from cycles with supports in the complement of `f⁻¹(U)` to cycles with
supports in the complement of `U`. -/
def cubicalCycleRestrictionArrowMap (f : X ⟶ Y) [IsProper f] (U : Y.Opens) (j : ℤ) :
    cubicalCycleRestrictionArrow k X (f ⁻¹ᵁ U) j ⟶ cubicalCycleRestrictionArrow k Y U j :=
  Arrow.homMk (cubicalCycleModuleMap k f j) (cubicalCycleModuleMap k (f ∣_ U) j)
    (cubicalCycleModulePullback_comp_cubicalCycleModuleMap (isPullback_morphismRestrict f U) 0
      (add_zero j)).symm

variable (f : X ⟶ Y) [IsProper f] (U : Y.Opens)

@[simp]
theorem cubicalCycleRestrictionArrowMap_left :
    (cubicalCycleRestrictionArrowMap k f U j).left = cubicalCycleModuleMap k f j :=
  (rfl)

@[simp]
theorem cubicalCycleRestrictionArrowMap_right :
    (cubicalCycleRestrictionArrowMap k f U j).right = cubicalCycleModuleMap k (f ∣_ U) j :=
  (rfl)

/-- Pushforward of cubical cycles with supports along the identity is the identity. -/
@[simp]
theorem cubicalCycleRestrictionArrowMap_id (U : X.Opens) :
    cubicalCycleRestrictionArrowMap k (𝟙 X) U j = 𝟙 _ := by
  refine Arrow.hom_ext _ _ ?_ ?_
  · rw [cubicalCycleRestrictionArrowMap_left, Arrow.id_left]
    exact cubicalCycleModuleMap_id k
  · rw [cubicalCycleRestrictionArrowMap_right, Arrow.id_right]
    refine Eq.trans ?_ (cubicalCycleModuleMap_id k)
    congr 1
    exact morphismRestrict_id U

/-- Proper pushforward of cubical cycles with supports is functorial. -/
@[reassoc]
theorem cubicalCycleRestrictionArrowMap_comp (g : Y ⟶ Z) [IsProper g] (W : Z.Opens) :
    cubicalCycleRestrictionArrowMap k (f ≫ g) W j =
      cubicalCycleRestrictionArrowMap k f (g ⁻¹ᵁ W) j ≫
        cubicalCycleRestrictionArrowMap k g W j := by
  refine Arrow.hom_ext _ _ ?_ ?_
  · rw [Arrow.comp_left, cubicalCycleRestrictionArrowMap_left,
      cubicalCycleRestrictionArrowMap_left, cubicalCycleRestrictionArrowMap_left]
    exact cubicalCycleModuleMap_comp k f g
  · rw [Arrow.comp_right, cubicalCycleRestrictionArrowMap_right,
      cubicalCycleRestrictionArrowMap_right, cubicalCycleRestrictionArrowMap_right]
    refine Eq.trans ?_ (cubicalCycleModuleMap_comp k (f ∣_ g ⁻¹ᵁ W) (g ∣_ W))
    congr 1
    exact morphismRestrict_comp f g W

/-- Proper pushforward of cubical cycles with supports commutes with the retractions onto the
refined cycles. -/
@[reassoc]
theorem intHomotopyFiber_map_cubicalCycleRestrictionArrowMap_comp_inv :
    normalizedComplexFunctor.intHomotopyFiber.map (cubicalCycleRestrictionArrowMap k f U j) ≫
        (refinedCubicalCycleSupportHomotopyEquiv k Y U j).inv =
      (refinedCubicalCycleSupportHomotopyEquiv k X (f ⁻¹ᵁ U) j).inv ≫
        refinedComplexFunctor.intHomotopyFiber.map (cubicalCycleRestrictionArrowMap k f U j) := by
  rw [refinedCubicalCycleSupportHomotopyEquiv_inv, refinedCubicalCycleSupportHomotopyEquiv_inv]
  -- As for the pullback, the components of the morphism of arrows are these pushforwards by
  -- definition (`cubicalCycleRestrictionArrowMap_left`, `cubicalCycleRestrictionArrowMap_right`).
  exact CubicalModule.Connection.refinedFiberRetraction_naturality _ _ _
    (cubicalCycleConnection_conn_cubicalCycleModuleMap k f)
    (cubicalCycleConnection_conn_cubicalCycleModuleMap k (f ∣_ U))

/-- Proper pushforward of cubical cycles with supports commutes with the homotopies from the
retractions to the identity. -/
@[reassoc]
theorem intHomotopyFiber_map_cubicalCycleRestrictionArrowMap_f_comp_homotopyInvHomId_hom
    (p q : ℤ) :
    (normalizedComplexFunctor.intHomotopyFiber.map (cubicalCycleRestrictionArrowMap k f U j)).f p ≫
        (refinedCubicalCycleSupportHomotopyEquiv k Y U j).homotopyInvHomId.hom p q =
      (refinedCubicalCycleSupportHomotopyEquiv k X (f ⁻¹ᵁ U) j).homotopyInvHomId.hom p q ≫
        (normalizedComplexFunctor.intHomotopyFiber.map
          (cubicalCycleRestrictionArrowMap k f U j)).f q := by
  rw [refinedCubicalCycleSupportHomotopyEquiv_homotopyInvHomId_hom,
    refinedCubicalCycleSupportHomotopyEquiv_homotopyInvHomId_hom]
  -- As for the retractions, the components are these pushforwards by definition.
  exact CubicalModule.Connection.refinedFiberHomotopy_hom_naturality _ _ _
    (cubicalCycleConnection_conn_cubicalCycleModuleMap k f)
    (cubicalCycleConnection_conn_cubicalCycleModuleMap k (f ∣_ U)) p q

end Pushforward

variable {k} in
/-- **Base change for cubical cycles with supports.** For a cartesian square with `f : Y ⟶ X` flat
of pure relative dimension `e` and `g : Z ⟶ X` proper, `f^* g_* = g'_* f'^*`, where `f'` and `g'`
are the base changes of `f` and `g`. For `f` the identity this says that proper pushforward commutes
with the enlargement of supports. -/
@[reassoc]
theorem cubicalCycleRestrictionArrowPullback_comp_cubicalCycleRestrictionArrowMap {W : Scheme.{u}}
    [W.Over (Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))] {g' : W ⟶ Y} {f' : W ⟶ Z}
    {f : Y ⟶ X} {g : Z ⟶ X} [f.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))]
    [IsProper g] [IsProper g'] [Flat f] [Flat f'] (H : IsPullback g' f' f g) (e : ℕ)
    [PureRelativeDimension e f] [PureRelativeDimension e f'] (h : j + e = j') {U : X.Opens}
    {V : Y.Opens} (hV : V ≤ f ⁻¹ᵁ U) :
    have hV' : g' ⁻¹ᵁ V ≤ f' ⁻¹ᵁ g ⁻¹ᵁ U := by
      rw [← Scheme.Hom.comp_preimage, ← H.w, Scheme.Hom.comp_preimage]
      exact g'.preimage_mono hV
    cubicalCycleRestrictionArrowPullback k f' e h hV' ≫
        cubicalCycleRestrictionArrowMap k g' V j' =
      cubicalCycleRestrictionArrowMap k g U j ≫
        cubicalCycleRestrictionArrowPullback k f e h hV := by
  intro hV'
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have := f'.locallyOfFiniteType_of_isOver (Spec (.of k))
  have hr := Scheme.Hom.isPullback_resLE H le_rfl hV (inf_eq_left.mpr hV').symm
  rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_eq_morphismRestrict] at hr
  refine Arrow.hom_ext _ _ ?_ ?_
  · rw [Arrow.comp_left, Arrow.comp_left, cubicalCycleRestrictionArrowPullback_left,
      cubicalCycleRestrictionArrowPullback_left, cubicalCycleRestrictionArrowMap_left,
      cubicalCycleRestrictionArrowMap_left]
    exact cubicalCycleModulePullback_comp_cubicalCycleModuleMap H e h
  · rw [Arrow.comp_right, Arrow.comp_right, cubicalCycleRestrictionArrowPullback_right,
      cubicalCycleRestrictionArrowPullback_right, cubicalCycleRestrictionArrowMap_right,
      cubicalCycleRestrictionArrowMap_right]
    exact cubicalCycleModulePullback_comp_cubicalCycleModuleMap hr e h

end TauCeti.AlgebraicGeometry.Chow
