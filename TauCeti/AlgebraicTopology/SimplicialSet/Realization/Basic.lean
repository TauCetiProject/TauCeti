/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Topology.Category.TopCat.ULift
public import TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
public import TauCeti.AlgebraicTopology.TopologicalSimplex
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import TauCeti.CategoryTheory.Functor.KanExtension.Dense

/-!
# Open cells, faithfulness, and universe lift of geometric realization

Every point of the geometric realization `|X|` of `X : SSet` has the form `SSet.toTopObjMk x w`
(`SSet.exists_toTopObjMk`). Comparing `|X|` with the thin geometric realization of
`X ⋙ TopCat.discrete` (`SSet.toTopIsoGeometricRealization`) gives Milnor's open-cell bijection
onto nondegenerate simplices and interior coordinates (`SSet.toTopCellEquiv`).
Evaluating at any interior point (`SSet.toTopObjMk_injective_of_weights_ne_zero`,
`SSet.toTopObjMk_barycenter_injective`) shows that `sSetTopAdj.unit.app X` is a monomorphism,
`SSet.toTop` is faithful, and `SSet.toTopPoint` is injective. We also identify realizations of
constant maps (`SSet.toTop_map_const`) and universe lifts (`SSet.toTopUliftNatIso`,
`SSet.toTopUliftIso`, `SSet.toTopUliftHomeomorph`).

Two representatives of a point with all coordinates nonzero are degeneracies of a common
nondegenerate simplex, along epimorphisms carrying their coordinates to the same point
(`SSet.exists_map_eq_of_toTopObjMk_eq`). The realization `|X|` carries the quotient topology of the
disjoint union of the topological simplices of its simplices
(`SSet.isQuotientMap_sigma_toTopObjMk`), and of those of its nondegenerate simplices
(`SSet.isQuotientMap_sigma_nonDegenerate_toTopObjMk`). So it is compact when `X` has finitely many
nondegenerate simplices (`SSet.compactSpace_toTop_of_finite`).

The image of a realized map only depends on the range of the map, also after applying a functor
preserving epimorphisms (`CategoryTheory.Functor.range_map_range_ι`). Realization is compatible with
preimages: a pullback square of simplicial sets gives the preimage of the image of a realized map
(`SSet.range_toTop_map_of_isPullback`).

## References

* J. Milnor, *The geometric realization of a semi-simplicial complex*, Ann. of Math. (2) 65
  (1957), 357–362, Lemma 1.
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Section I.2.
-/

public section

open CategoryTheory Limits Opposite Simplicial Convexity

universe v u

namespace CategoryTheory.Functor

/-- A functor to topological spaces preserving epimorphisms, for instance the realization of an
iterated subdivision, sends a map of simplicial sets and the inclusion of its range to maps with the
same image. -/
lemma range_map_range_ι (G : SSet.{u} ⥤ TopCat.{v}) [G.PreservesEpimorphisms] {X Y : SSet.{u}}
    (f : Y ⟶ X) :
    Set.range (G.map (SSet.Subcomplex.range f).ι) = Set.range (G.map f) := by
  have h : Function.Surjective (G.map (SSet.Subcomplex.toRange f)) :=
    (TopCat.epi_iff_surjective _).1 inferInstance
  conv_rhs => rw [← SSet.Subcomplex.toRange_ι f, G.map_comp, TopCat.coe_comp, h.range_comp]

end CategoryTheory.Functor

namespace SSet

section Points

variable {X : SSet.{u}}

/-- On a `0`-simplex, `toTopObjMk` is independent of the coordinates and equals `toTopPoint`. -/
@[simp] lemma toTopObjMk_zero (x : X _⦋0⦌) (w : StdSimplex ℝ (Fin 1)) :
    toTopObjMk x w = toTopPoint x := (toTopPoint_eq_toTopObjMk x w).symm

/-- At `StdSimplex.single i`, `toTopObjMk x` gives the realized `i`-th vertex of `x`. -/
@[simp] lemma toTopObjMk_single {n : ℕ} (x : X _⦋n⦌) (i : Fin (n + 1)) :
    toTopObjMk x (StdSimplex.single i) =
      toTopPoint (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) := by
  have hs : (StdSimplex.single i : StdSimplex ℝ (Fin (n + 1))) =
      StdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) (StdSimplex.single 0) := by
    rw [StdSimplex.map_single]; rfl
  rw [hs, ← toTopObjMk_map, toTopObjMk_zero]

/-- Evaluating `⦋n⦌.toTopHomeo` on a realized simplex `x` of `Δ[n]` pushes forward barycentric
coordinates along `stdSimplex.objEquiv x`. -/
@[simp] lemma stdSimplex.toTopHomeo_toTopObjMk {m n : ℕ} (x : (Δ[n] : SSet.{u}) _⦋m⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) :
    ⦋n⦌.toTopHomeo.{u} (toTopObjMk x w) = w.map (stdSimplex.objEquiv.{u} x) := by
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
  rw [Equiv.apply_symm_apply, ← toTop_map_yonedaEquiv_symm_toTopHomeo_symm, ← yonedaEquiv_map θ,
    Equiv.symm_apply_apply, SimplexCategory.toTopHomeo_naturality_apply,
    Homeomorph.apply_symm_apply]

/-- Two points of `|Δ[k]|`, given by simplices `θ` and `θ'` and coordinates `v` and `v'`, are equal
exactly when `θ` and `θ'` push `v` and `v'` forward to the same coordinates. -/
lemma stdSimplex.toTopObjMk_objEquiv_symm_eq_iff {k m m' : ℕ} {θ : ⦋m⦌ ⟶ ⦋k⦌}
    {θ' : ⦋m'⦌ ⟶ ⦋k⦌} {v : StdSimplex ℝ (Fin (m + 1))} {v' : StdSimplex ℝ (Fin (m' + 1))} :
    toTopObjMk (stdSimplex.objEquiv.symm θ : (Δ[k] : SSet.{u}) _⦋m⦌) v =
        toTopObjMk (stdSimplex.objEquiv.symm θ') v' ↔ v.map θ = v'.map θ' := by
  rw [← ⦋k⦌.toTopHomeo.{u}.injective.eq_iff, stdSimplex.toTopHomeo_toTopObjMk,
    stdSimplex.toTopHomeo_toTopObjMk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `SSet.const y` realizes to `TopCat.const (toTopPoint y)` (dual to `TopCat.toSSet_map_const`). -/
@[simp] lemma toTop_map_const (X : SSet.{u}) {Y : SSet.{u}} (y : Y _⦋0⦌) :
    toTop.map (SSet.const (X := X) y) = TopCat.const (X := |X|) (toTopPoint y) :=
  toTop_hom_ext fun _ _ _ ↦ by
    rw [toTop_map_toTopObjMk, SSet.const_app, TypeCat.ofHom_apply, toTopObjMk_map, toTopObjMk_zero,
      TopCat.const_apply]

end Points

section Cells

private noncomputable def toTopToGeometricRealizationHom (X : SSet.{u}) :
    |X| ⟶ SimplicialObject.geometricRealization (X ⋙ TopCat.discrete) :=
  (sSetTopAdj.homEquiv X (SimplicialObject.geometricRealization (X ⋙ TopCat.discrete))).symm
    { app m := ↾fun x ↦
        ((SimplicialObject.geometricRealization (X ⋙ TopCat.discrete)).toSSetObjEquiv m).symm
          (let d : (X ⋙ TopCat.discrete) _⦋m.unop.len⦌ :=
            X.map (eqToHom (by cases m using Opposite.rec; cases ‹SimplexCategory›; rfl)) x
          ⟨fun w ↦ SimplicialObject.geometricRealization.ι (X ⋙ TopCat.discrete) m.unop.len
            (d, ULift.up w),
            (SimplicialObject.geometricRealization.ι (X ⋙ TopCat.discrete)
                m.unop.len).continuous.comp
              (Continuous.prodMk
                (continuous_const (X := StdSimplex ℝ (Fin (m.unop.len + 1)))
                  (Y := ↑((X ⋙ TopCat.discrete) _⦋m.unop.len⦌)) (y := d))
                continuous_uliftUp)⟩)
      naturality m₁ m₂ f := by
        obtain ⟨⟨d₁⟩, rfl⟩ : ∃ a, m₁ = op a := ⟨m₁.unop, rfl⟩
        obtain ⟨⟨d₂⟩, rfl⟩ : ∃ a, m₂ = op a := ⟨m₂.unop, rfl⟩
        obtain ⟨g, rfl⟩ : ∃ g : ⦋d₂⦌ ⟶ ⦋d₁⦌, f = g.op := ⟨f.unop, rfl⟩
        ext x
        apply ((SimplicialObject.geometricRealization
          (X ⋙ TopCat.discrete)).toSSetObjEquiv (op ⦋d₂⦌)).injective
        apply ContinuousMap.ext
        intro w
        simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
          TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply, ContinuousMap.coe_mk,
          eqToHom_refl, CategoryTheory.Functor.map_id, types_id_apply]
        exact (SimplicialObject.geometricRealization.ι_map
            (X ⋙ TopCat.discrete) g x (ULift.up.{u} w)).trans
          (congrArg (fun t ↦ SimplicialObject.geometricRealization.ι
              (X ⋙ TopCat.discrete) d₁ (x, t))
            (ULift.ext (SimplexCategory.toTop_map_down.{u} g (ULift.up.{u} w)).symm)) }

private lemma toTopToGeometricRealizationHom_toTopObjMk {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopToGeometricRealizationHom X (toTopObjMk x w) =
      SimplicialObject.geometricRealization.ι (X ⋙ TopCat.discrete) n (x, ULift.up w) := by
  rw [toTopToGeometricRealizationHom, apply_toTopObjMk, Equiv.apply_symm_apply]
  simp only [TypeCat.ofHom_apply, Equiv.apply_symm_apply, ContinuousMap.coe_mk, eqToHom_refl,
    CategoryTheory.Functor.map_id, types_id_apply]

private noncomputable def toTopFromGeometricRealizationHom (X : SSet.{u}) :
    SimplicialObject.geometricRealization (X ⋙ TopCat.discrete) ⟶ |X| :=
  TopCat.ofHom <| SimplicialObject.geometricRealization.desc (Z := |X|)
    (fun n ↦
      ⟨fun p : (X ⋙ TopCat.discrete) _⦋n⦌ × SimplexCategory.toTop.{u}.obj ⦋n⦌ ↦
          toTopObjMk p.1 p.2.down,
        letI : DiscreteTopology ((X ⋙ TopCat.discrete) _⦋n⦌) := ⟨rfl⟩
        continuous_prod_of_discrete_left.mpr fun x ↦
          (continuous_toTopObjMk x).comp continuous_uliftDown⟩)
    fun m n f x t ↦ by
      dsimp only [Functor.comp_obj, Functor.comp_map, ContinuousMap.coe_mk]
      exact (toTopObjMk_map f x t.down).trans
        (congrArg (toTopObjMk x) (SimplexCategory.toTop_map_down f t).symm)

private lemma toTopFromGeometricRealizationHom_ι {X : SSet.{u}} {n : ℕ}
    (x : (X ⋙ TopCat.discrete) _⦋n⦌) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    toTopFromGeometricRealizationHom X
        (SimplicialObject.geometricRealization.ι (X ⋙ TopCat.discrete) n (x, t)) =
      toTopObjMk x t.down :=
  SimplicialObject.geometricRealization.desc_ι _ _ n (x, t)

/-- The geometric realization `|X|` is isomorphic in `TopCat` to the thin geometric realization of
`X` viewed as a discrete simplicial space `X ⋙ TopCat.discrete`. -/
noncomputable def toTopIsoGeometricRealization (X : SSet.{u}) :
    |X| ≅ SimplicialObject.geometricRealization (X ⋙ TopCat.discrete) where
  hom := toTopToGeometricRealizationHom X
  inv := toTopFromGeometricRealizationHom X
  hom_inv_id := toTop_hom_ext fun n x w ↦ by
    rw [ConcreteCategory.comp_apply, TopCat.id_app, toTopToGeometricRealizationHom_toTopObjMk]
    exact toTopFromGeometricRealizationHom_ι (X := X) x (ULift.up w)
  inv_hom_id := SimplicialObject.geometricRealization.hom_ext (X ⋙ TopCat.discrete) fun n x t ↦ by
    rw [ConcreteCategory.comp_apply, TopCat.id_app, toTopFromGeometricRealizationHom_ι]
    exact toTopToGeometricRealizationHom_toTopObjMk (X := X) x t.down

@[simp] lemma toTopIsoGeometricRealization_hom_toTopObjMk {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopIsoGeometricRealization X).hom (toTopObjMk x w) =
      SimplicialObject.geometricRealization.ι (X ⋙ TopCat.discrete) n (x, ULift.up w) :=
  toTopToGeometricRealizationHom_toTopObjMk x w

-- Not `@[simp]`: `simpNF` rejects it because `CategoryTheory.Functor.comp_obj` simplifies
-- `(X ⋙ TopCat.discrete).obj` in the implicit domain type of `geometricRealization.ι`.
lemma toTopIsoGeometricRealization_inv_ι {X : SSet.{u}} {n : ℕ}
    (x : X _⦋n⦌) (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    (toTopIsoGeometricRealization X).inv
        (SimplicialObject.geometricRealization.ι (X ⋙ TopCat.discrete) n (x, t)) =
      toTopObjMk x t.down :=
  toTopFromGeometricRealizationHom_ι x t

/-- Every point of `|X|` lies in the image of `toTopObjMk` for some simplex of `X`. -/
lemma exists_toTopObjMk {X : SSet.{u}} (p : |X|) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))), p = toTopObjMk x w := by
  obtain ⟨n, x, t, ht⟩ := SimplicialObject.geometricRealization.ι_jointly_surjective
    (X ⋙ TopCat.discrete) ((toTopIsoGeometricRealization X).hom p)
  refine ⟨n, x, t.down, ?_⟩
  rw [← toTopIsoGeometricRealization_inv_ι x t, ht, ← ConcreteCategory.comp_apply,
    Iso.hom_inv_id, TopCat.id_app]

/-- The geometric realization `|X|` is nonempty if and only if `X` has a `0`-simplex. -/
@[simp] lemma nonempty_toTop_iff (X : SSet.{u}) : Nonempty |X| ↔ X.Nonempty :=
  ⟨fun ⟨p⟩ ↦ let ⟨_, x, _, _⟩ := exists_toTopObjMk p; .mk x, fun ⟨x⟩ ↦ ⟨toTopPoint x⟩⟩

/-- The geometric realization `|X|` is empty if and only if `X` has no `0`-simplices. -/
@[simp] lemma isEmpty_toTop_iff (X : SSet.{u}) : IsEmpty |X| ↔ IsEmpty (X _⦋0⦌) := by
  rw [← not_nonempty_iff, nonempty_toTop_iff, SSet.Nonempty, not_nonempty_iff]

/-- Milnor's open-cell bijection
`|X| ≃ SimplicialObject.geometricRealization.NormalForm (X ⋙ TopCat.discrete)` onto pairs of a
nondegenerate simplex of `X` and an interior point of the standard simplex, obtained by
transporting `SimplicialObject.geometricRealization.NormalForm.realizationEquiv` along
`toTopIsoGeometricRealization X`. -/
noncomputable def toTopCellEquiv (X : SSet.{u}) :
    |X| ≃ SimplicialObject.geometricRealization.NormalForm (X ⋙ TopCat.discrete) :=
  (TopCat.homeoOfIso (toTopIsoGeometricRealization X)).toEquiv.trans
    (SimplicialObject.geometricRealization.NormalForm.realizationEquiv
      (X ⋙ TopCat.discrete)).symm

@[simp] lemma toTopCellEquiv_symm_apply {X : SSet.{u}}
    (c : SimplicialObject.geometricRealization.NormalForm (X ⋙ TopCat.discrete)) :
    (toTopCellEquiv X).symm c = toTopObjMk c.simplex.val c.point.val.down := by
  dsimp only [toTopCellEquiv]
  rw [Equiv.symm_trans_apply, Equiv.symm_symm,
    SimplicialObject.geometricRealization.NormalForm.realizationEquiv_apply,
    SimplicialObject.geometricRealization.NormalForm.toRealization_def]
  exact (TopCat.homeoOfIso_symm_apply (toTopIsoGeometricRealization X) _).trans
    (toTopIsoGeometricRealization_inv_ι _ _)

@[simp] lemma toTopCellEquiv_toTopObjMk {X : SSet.{u}} {n : ℕ}
    {x : X _⦋n⦌} (hx : x ∈ X.nonDegenerate n) {w : StdSimplex ℝ (Fin (n + 1))}
    (hw : ∀ j, 0 < w.weights j) :
    toTopCellEquiv X (toTopObjMk x w) =
      ⟨n, ⟨x, hx⟩, ⟨ULift.up w, SimplexCategory.mem_toTopInterior_iff.2 hw⟩⟩ := by
  dsimp only [toTopCellEquiv, Equiv.trans_apply]
  rw [Homeomorph.coe_toEquiv, TopCat.homeoOfIso_apply,
    toTopIsoGeometricRealization_hom_toTopObjMk]
  -- `X.nonDegenerate n` and `SSet.nonDegenerate ((X ⋙ TopCat.discrete) ⋙ forget TopCat) n`
  -- agree definitionally, so `normalForm_ι_of_nonDegenerate` applies directly.
  have hnf := SimplicialObject.geometricRealization.normalForm_ι_of_nonDegenerate
    (X ⋙ TopCat.discrete) hx (SimplexCategory.mem_toTopInterior_iff.2 hw)
  rwa [← SimplicialObject.geometricRealization.NormalForm.realizationEquiv_symm_apply] at hnf

/-- If `toTopObjMk x w = toTopObjMk x' w'` with all coordinates of `w` and `w'` nonzero, then `x`
and `x'` are degeneracies of a common nondegenerate simplex `x₀`: there are epimorphisms `π` and
`π'` with `X.map π.op x₀ = x` and `X.map π'.op x₀ = x'`, and they carry `w` and `w'` to the same
coordinates. Both representatives lie in the open cell of `x₀` (`SSet.toTopCellEquiv`). -/
lemma exists_map_eq_of_toTopObjMk_eq {X : SSet.{u}} {n n' : ℕ} {x : X _⦋n⦌} {x' : X _⦋n'⦌}
    {w : StdSimplex ℝ (Fin (n + 1))} {w' : StdSimplex ℝ (Fin (n' + 1))}
    (hw : ∀ j, w.weights j ≠ 0) (hw' : ∀ j, w'.weights j ≠ 0)
    (h : toTopObjMk x w = toTopObjMk x' w') :
    ∃ (k : ℕ) (x₀ : X.nonDegenerate k) (π : ⦋n⦌ ⟶ ⦋k⦌) (π' : ⦋n'⦌ ⟶ ⦋k⦌), Epi π ∧ Epi π' ∧
      X.map π.op x₀ = x ∧ X.map π'.op x₀ = x' ∧ w.map π = w'.map π' := by
  obtain ⟨k, π, hπ, x₀, rfl⟩ := X.exists_nonDegenerate x
  obtain ⟨k', π', hπ', x₀', rfl⟩ := X.exists_nonDegenerate x'
  rw [toTopObjMk_map, toTopObjMk_map] at h
  have hc := congrArg (toTopCellEquiv X) h
  rw [toTopCellEquiv_toTopObjMk x₀.property (fun j ↦ ((w.map π).nonneg j).lt_iff_ne'.2
        (StdSimplex.weights_map_ne_zero_of_surjective
          (SimplexCategory.epi_iff_surjective.1 hπ) hw j)),
    toTopCellEquiv_toTopObjMk x₀'.property (fun j ↦ ((w'.map π').nonneg j).lt_iff_ne'.2
        (StdSimplex.weights_map_ne_zero_of_surjective
          (SimplexCategory.epi_iff_surjective.1 hπ') hw' j))] at hc
  obtain rfl : k = k' := congrArg SimplicialObject.geometricRealization.NormalForm.dim hc
  injection hc with _ hsimp hp
  obtain rfl : x₀ = x₀' := Subtype.ext (congrArg Subtype.val hsimp)
  exact ⟨k, x₀, π, π', hπ, hπ', rfl, rfl, congrArg (fun t ↦ t.val.down) hp⟩

/-- Evaluating `toTopObjMk · w` at any interior point `w` of `StdSimplex ℝ (Fin (n + 1))` is
injective on `n`-simplices. -/
theorem toTopObjMk_injective_of_weights_ne_zero (X : SSet.{u}) {n : ℕ}
    {w : StdSimplex ℝ (Fin (n + 1))} (hw : ∀ j, w.weights j ≠ 0) :
    Function.Injective fun x : X _⦋n⦌ ↦ toTopObjMk x w := fun x₁ x₂ h ↦ by
  obtain ⟨k, x₀, π₁, π₂, -, -, rfl, rfl, hπ⟩ := exists_map_eq_of_toTopObjMk_eq hw hw h
  rw [SimplexCategory.eq_of_stdSimplex_map_eq_of_weights_ne_zero hw hπ]

/-- Evaluating `toTopObjMk · StdSimplex.barycenter` on `n`-simplices is injective. -/
theorem toTopObjMk_barycenter_injective (X : SSet.{u}) (n : ℕ) :
    Function.Injective fun x : X _⦋n⦌ ↦
      toTopObjMk x (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1))) :=
  toTopObjMk_injective_of_weights_ne_zero X fun _ ↦ by
    rw [StdSimplex.weights_barycenter_apply, Fintype.card_fin]; positivity

/-- The unit `X ⟶ Sing |X|` of `sSetTopAdj` is componentwise injective. -/
theorem sSetTopAdj_unit_app_app_injective (X : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((sSetTopAdj.unit.app X).app m) := by
  rcases m with ⟨⟨n⟩⟩
  exact fun _ _ h ↦ toTopObjMk_barycenter_injective X n (by simp only [toTopObjMk_def, h])

/-- The unit `X ⟶ Sing |X|` of `sSetTopAdj` is a monomorphism. -/
instance mono_sSetTopAdj_unit_app (X : SSet.{u}) : Mono (sSetTopAdj.unit.app X) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun m ↦ (mono_iff_injective _).2 (sSetTopAdj_unit_app_app_injective X m)

/-- The geometric realization functor `SSet.toTop` is faithful. -/
instance : toTop.{u}.Faithful := sSetTopAdj.faithful_L_of_mono_unit_app

/-- Distinct `0`-simplices of `X` map to distinct points of `|X|`. -/
theorem toTopPoint_injective (X : SSet.{u}) : Function.Injective (toTopPoint (X := X)) :=
  fun _ _ h ↦ toTopObjMk_barycenter_injective X 0 (by simpa using h)

@[simp] lemma toTopPoint_inj {X : SSet.{u}} {x₁ x₂ : X _⦋0⦌} :
    toTopPoint x₁ = toTopPoint x₂ ↔ x₁ = x₂ := (toTopPoint_injective X).eq_iff

/-- `|X|` carries the quotient topology of the disjoint union, over the simplices `s` of `X`, of
the topological simplices that `SSet.toTopObjMk s.simplex` maps into it. This is
`SimplicialObject.geometricRealization.isQuotientMap_sigma` for `X ⋙ TopCat.discrete`, transported
along `SSet.toTopIsoGeometricRealization`. -/
theorem isQuotientMap_sigma_toTopObjMk (X : SSet.{u}) :
    Topology.IsQuotientMap fun p : Σ s : X.S, StdSimplex ℝ (Fin (s.dim + 1)) ↦
      toTopObjMk p.1.simplex p.2 := by
  have hd (n : ℕ) : DiscreteTopology ((X ⋙ TopCat.discrete) _⦋n⦌) :=
    inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (X _⦋n⦌)))
  refine Topology.IsQuotientMap.of_comp
    (f := fun p : Σ n : ℕ, (X ⋙ TopCat.discrete) _⦋n⦌ × SimplexCategory.toTop.{u}.obj ⦋n⦌ ↦
      (⟨S.mk p.2.1, p.2.2.down⟩ : Σ s : X.S, StdSimplex ℝ (Fin (s.dim + 1))))
    (continuous_sigma fun n ↦ continuous_prod_of_discrete_left.2 fun x ↦
      (continuous_sigmaMk (σ := fun s : X.S ↦ StdSimplex ℝ (Fin (s.dim + 1)))
        (i := S.mk x)).comp continuous_uliftDown)
    (continuous_sigma fun s ↦ continuous_toTopObjMk s.simplex) ?_
  convert (TopCat.homeoOfIso (toTopIsoGeometricRealization X)).symm.isQuotientMap.comp
    (SimplicialObject.geometricRealization.isQuotientMap_sigma (X ⋙ TopCat.discrete)) using 1
  funext p
  exact (toTopIsoGeometricRealization_inv_ι p.2.1 p.2.2).symm

/-- `|X|` carries the quotient topology of the disjoint union, over the nondegenerate simplices `s`
of `X`, of the topological simplices that `SSet.toTopObjMk s.simplex` maps into it. Every simplex
is a degeneracy `X.map π.op y` of a nondegenerate simplex `y`, so its chart in
`SSet.isQuotientMap_sigma_toTopObjMk` is the chart of `y` after `StdSimplex.map π`. -/
theorem isQuotientMap_sigma_nonDegenerate_toTopObjMk (X : SSet.{u}) :
    Topology.IsQuotientMap fun p : Σ s : X.N, StdSimplex ℝ (Fin (s.dim + 1)) ↦
      toTopObjMk p.1.simplex p.2 := by
  choose m π _ y hy using fun s : X.S ↦ X.exists_nonDegenerate s.simplex
  refine Topology.IsQuotientMap.of_comp
    (f := fun p : Σ s : X.S, StdSimplex ℝ (Fin (s.dim + 1)) ↦
      (⟨N.mk (y p.1).val (y p.1).property, p.2.map (π p.1)⟩ :
        Σ s : X.N, StdSimplex ℝ (Fin (s.dim + 1))))
    (continuous_sigma fun s ↦
      (continuous_sigmaMk (σ := fun s : X.N ↦ StdSimplex ℝ (Fin (s.dim + 1)))
        (i := N.mk (y s).val (y s).property)).comp (StdSimplex.continuous_map ℝ ⇑(π s)))
    (continuous_sigma fun s ↦ continuous_toTopObjMk s.simplex) ?_
  convert isQuotientMap_sigma_toTopObjMk X using 1
  funext ⟨s, w⟩
  exact (toTopObjMk_map (π s) (y s).val w).symm.trans (congrArg (toTopObjMk · w) (hy s).symm)

/-- The realization of a simplicial set with finitely many nondegenerate simplices is compact: it
is the image of the disjoint union of their finitely many topological simplices
(`SSet.isQuotientMap_sigma_nonDegenerate_toTopObjMk`). -/
instance compactSpace_toTop_of_finite (X : SSet.{u}) [X.Finite] : CompactSpace |X| :=
  have : Finite X.N := ‹X.Finite›.finite
  (isQuotientMap_sigma_nonDegenerate_toTopObjMk X).surjective.compactSpace
    (isQuotientMap_sigma_nonDegenerate_toTopObjMk X).continuous

/-- Every point of `|X|` is `toTopObjMk x w` for a nondegenerate simplex `x` and coordinates `w`
that are all nonzero, given by the open cell of the point (`SSet.toTopCellEquiv`). -/
lemma exists_toTopObjMk_weights_ne_zero {X : SSet.{u}} (p : |X|) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))),
      x ∈ X.nonDegenerate n ∧ (∀ j, w.weights j ≠ 0) ∧ p = toTopObjMk x w := by
  obtain ⟨c, rfl⟩ := (toTopCellEquiv X).symm.surjective p
  exact ⟨c.dim, c.simplex.val, c.point.val.down, c.simplex.property,
    fun j ↦ (SimplexCategory.mem_toTopInterior_iff.1 c.point.property j).ne',
    toTopCellEquiv_symm_apply c⟩

/-- Geometric realization is compatible with preimages: if `P` is the pullback of `q : X ⟶ Y` along
`i : K ⟶ Y`, then the image of `|P|` in `|X|` is the preimage under `|q|` of the image of `|K|` in
`|Y|`. -/
theorem range_toTop_map_of_isPullback {P X Y K : SSet.{u}} {a : P ⟶ X} {c : P ⟶ K} {q : X ⟶ Y}
    {i : K ⟶ Y} (sq : IsPullback a c q i) :
    Set.range (toTop.map a) = toTop.map q ⁻¹' Set.range (toTop.map i) := by
  ext y
  refine ⟨?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨toTop.map c z, by simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, sq.w]⟩
  · obtain ⟨n, x, w, -, hw, rfl⟩ := exists_toTopObjMk_weights_ne_zero y
    obtain ⟨m, x', w', -, hw', rfl⟩ := exists_toTopObjMk_weights_ne_zero z
    rw [toTop_map_toTopObjMk, toTop_map_toTopObjMk] at hz
    obtain ⟨k, x₀, π', π, _, -, hx', hx, -⟩ := exists_map_eq_of_toTopObjMk_eq hw' hw hz
    have := isSplitEpi_of_epi π'
    have h : q.app _ x = i.app _ (K.map (π ≫ section_ π').op x') := by
      rw [NatTrans.naturality_apply, ← hx', ← hx, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← op_comp, Category.assoc, IsSplitEpi.id, Category.comp_id]
    obtain ⟨p, hp, -⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj _)) _ _ h
    exact ⟨toTopObjMk p w, by rw [toTop_map_toTopObjMk]; exact congrArg (toTopObjMk · w) hp⟩

end Cells

section ULift

private noncomputable def toTopUliftRestrictIso :
    stdSimplex.{u} ⋙ uliftFunctor.{v, u} ⋙ toTop.{max u v} ≅
      stdSimplex.{u} ⋙ toTop.{u} ⋙ TopCat.uliftFunctor.{v, u} :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight stdSimplexUliftIso.{u, v} toTop.{max u v} ≪≫
    toTopSimplex.{max u v} ≪≫
    SimplexCategory.toTopUliftIso.{u, v} ≪≫
    Functor.isoWhiskerRight toTopSimplex.{u}.symm TopCat.uliftFunctor.{v, u} ≪≫
    Functor.associator _ _ _

private local instance :
    Functor.IsLeftKanExtension (uliftFunctor.{v, u} ⋙ toTop.{max u v})
      (𝟙 (stdSimplex.{u} ⋙ uliftFunctor.{v, u} ⋙ toTop.{max u v})) :=
  Functor.IsDense.isLeftKanExtension_id stdSimplex.{u} (uliftFunctor.{v, u} ⋙ toTop.{max u v})

private local instance :
    Functor.IsLeftKanExtension (toTop.{u} ⋙ TopCat.uliftFunctor.{v, u})
      (𝟙 (stdSimplex.{u} ⋙ toTop.{u} ⋙ TopCat.uliftFunctor.{v, u})) :=
  Functor.IsDense.isLeftKanExtension_id stdSimplex.{u} (toTop.{u} ⋙ TopCat.uliftFunctor.{v, u})

/-- Natural isomorphism `|uliftFunctor.obj ·| ≅ uliftFunctor.obj |·|`. -/
noncomputable def toTopUliftNatIso :
    uliftFunctor.{v, u} ⋙ toTop.{max u v} ≅ toTop.{u} ⋙ TopCat.uliftFunctor.{v, u} :=
  Functor.leftKanExtensionUniqueOfIso
    (uliftFunctor.{v, u} ⋙ toTop.{max u v}) (𝟙 _)
    toTopUliftRestrictIso.{v, u}
    (toTop.{u} ⋙ TopCat.uliftFunctor.{v, u}) (𝟙 _)

/-- Geometric realization of a universe-lifted simplicial set is isomorphic in `TopCat` to the
universe lift of its geometric realization (see `SSet.toTopUliftNatIso` for naturality in `X`). -/
noncomputable def toTopUliftIso (X : SSet.{u}) :
    |uliftFunctor.{v, u}.obj X| ≅ TopCat.uliftFunctor.{v, u}.obj |X| :=
  toTopUliftNatIso.{v, u}.app X

@[simp] lemma toTopUliftNatIso_hom_app (X : SSet.{u}) :
    toTopUliftNatIso.{v, u}.hom.app X = (toTopUliftIso.{v, u} X).hom := (rfl)

@[simp] lemma toTopUliftNatIso_inv_app (X : SSet.{u}) :
    toTopUliftNatIso.{v, u}.inv.app X = (toTopUliftIso.{v, u} X).inv := (rfl)

@[simp] lemma toTopUliftNatIso_app (X : SSet.{u}) :
    toTopUliftNatIso.{v, u}.app X = toTopUliftIso.{v, u} X := (rfl)

private lemma toTopUliftNatIso_hom_app_stdSimplex (m : SimplexCategory) :
    toTopUliftNatIso.{v, u}.hom.app (stdSimplex.{u}.obj m) =
      toTopUliftRestrictIso.{v, u}.hom.app m := by
  have h := Functor.descOfIsLeftKanExtension_fac_app
    (uliftFunctor.{v, u} ⋙ toTop.{max u v}) (𝟙 _)
    (toTop.{u} ⋙ TopCat.uliftFunctor.{v, u}) (toTopUliftRestrictIso.{v, u}.hom ≫ 𝟙 _) m
  simpa [toTopUliftNatIso, Functor.leftKanExtensionUniqueOfIso] using h

private lemma toTopUliftNatIso_hom_app_stdSimplex_apply (n : ℕ)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopUliftNatIso.{v, u}.hom.app (stdSimplex.{u}.obj ⦋n⦌)
        (toTop.{max u v}.map (stdSimplexUliftIso.{u, v}.inv.app ⦋n⦌) (⦋n⦌.toTopHomeo.symm w)) =
      |stdSimplex.{u}.obj ⦋n⦌|.uliftFunctorObjHomeo (⦋n⦌.toTopHomeo.symm w) := by
  rw [toTopUliftNatIso_hom_app_stdSimplex, toTopUliftRestrictIso]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id, ConcreteCategory.comp_apply,
    ← Functor.map_comp_apply, Iso.inv_hom_id_app]
  rw [CategoryTheory.Functor.map_id, TopCat.id_app,
    SimplexCategory.toTopUliftIso_hom_app_toTopSimplex,
    TopCat.uliftFunctorObjHomeo_naturality_apply, ← ConcreteCategory.comp_apply,
    Iso.hom_inv_id_app, TopCat.id_app]
  -- `(stdSimplex ⋙ toTop).obj ⦋n⦌` is definitionally `toTop.obj Δ[n]`.
  rfl

@[simp]
lemma toTopUliftIso_hom_toTopObjMk {X : SSet.{u}} {n : ℕ}
    (x : (uliftFunctor.{v, u}.obj X) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopUliftIso.{v, u} X).hom (toTopObjMk x w) =
      |X|.uliftFunctorObjHomeo (toTopObjMk ((X.uliftFunctorObjEquiv.{v} (op ⦋n⦌)).symm x) w) := by
  let x' : X _⦋n⦌ := (X.uliftFunctorObjEquiv.{v} (op ⦋n⦌)).symm x
  have hfac : yonedaEquiv.symm x =
      stdSimplexUliftIso.{u, v}.inv.app ⦋n⦌ ≫ uliftFunctor.{v, u}.map (yonedaEquiv.symm x') := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, stdSimplexUliftIso_inv_app,
      uliftFunctorHomEquiv_symm_apply, Equiv.apply_symm_apply,
      uliftFunctor_map_uliftFunctorObjEquiv, yonedaEquiv_symm_app_id, Equiv.apply_symm_apply]
  have hnat := ConcreteCategory.congr_hom
    (toTopUliftNatIso.{v, u}.hom.naturality (yonedaEquiv.symm x'))
    (toTop.{max u v}.map (stdSimplexUliftIso.{u, v}.inv.app ⦋n⦌) (⦋n⦌.toTopHomeo.symm w))
  rw [← toTop_map_yonedaEquiv_symm_toTopHomeo_symm, hfac, toTop.map_comp,
    ConcreteCategory.comp_apply,
    ← toTopUliftNatIso_hom_app]
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  rw [← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply,
    toTopUliftNatIso_hom_app_stdSimplex_apply, TopCat.uliftFunctorObjHomeo_naturality_apply,
    toTop_map_yonedaEquiv_symm_toTopHomeo_symm]

@[simp]
lemma toTopUliftIso_inv_uliftFunctorObjHomeo_toTopObjMk {X : SSet.{u}} {n : ℕ}
    (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopUliftIso.{v, u} X).inv (|X|.uliftFunctorObjHomeo (toTopObjMk x w)) =
      toTopObjMk (X.uliftFunctorObjEquiv.{v} (op ⦋n⦌) x) w := by
  have h := toTopUliftIso_hom_toTopObjMk.{v, u} (X.uliftFunctorObjEquiv.{v} (op ⦋n⦌) x) w
  rw [Equiv.symm_apply_apply] at h
  rw [← h, ← ConcreteCategory.comp_apply, Iso.hom_inv_id, TopCat.id_app]

@[simp]
lemma toTopUliftIso_hom_toTopPoint {X : SSet.{u}} (x : (uliftFunctor.{v, u}.obj X) _⦋0⦌) :
    (toTopUliftIso.{v, u} X).hom (toTopPoint x) =
      |X|.uliftFunctorObjHomeo (toTopPoint ((X.uliftFunctorObjEquiv.{v} (op ⦋0⦌)).symm x)) := by
  rw [toTopPoint_eq_toTopObjMk x default, toTopUliftIso_hom_toTopObjMk, toTopObjMk_zero]

@[simp]
lemma toTopUliftIso_inv_uliftFunctorObjHomeo_toTopPoint {X : SSet.{u}} (x : X _⦋0⦌) :
    (toTopUliftIso.{v, u} X).inv (|X|.uliftFunctorObjHomeo (toTopPoint x)) =
      toTopPoint (X.uliftFunctorObjEquiv.{v} (op ⦋0⦌) x) := by
  rw [toTopPoint_eq_toTopObjMk x default, toTopUliftIso_inv_uliftFunctorObjHomeo_toTopObjMk,
    toTopObjMk_zero]

/-- Homeomorphism `|X| ≃ₜ |uliftFunctor.obj X|` between the geometric realization of `X` and the
geometric realization of its universe lift, matching `TopCat.uliftFunctorObjHomeo`. -/
noncomputable def toTopUliftHomeomorph (X : SSet.{u}) :
    |X| ≃ₜ |uliftFunctor.{v, u}.obj X| :=
  |X|.uliftFunctorObjHomeo.trans (TopCat.homeoOfIso (toTopUliftIso.{v, u} X)).symm

@[simp] lemma toTopUliftHomeomorph_toTopObjMk {X : SSet.{u}} {n : ℕ}
    (x : X _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopUliftHomeomorph.{v, u} X (toTopObjMk x w) =
      toTopObjMk (X.uliftFunctorObjEquiv.{v} (op ⦋n⦌) x) w := by
  simp [toTopUliftHomeomorph]

@[simp] lemma toTopUliftHomeomorph_symm_toTopObjMk {X : SSet.{u}} {n : ℕ}
    (x : (uliftFunctor.{v, u}.obj X) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    (toTopUliftHomeomorph.{v, u} X).symm (toTopObjMk x w) =
      toTopObjMk ((X.uliftFunctorObjEquiv.{v} (op ⦋n⦌)).symm x) w := by
  simp [toTopUliftHomeomorph]

@[simp] lemma toTopUliftHomeomorph_toTopPoint {X : SSet.{u}} (x : X _⦋0⦌) :
    toTopUliftHomeomorph.{v, u} X (toTopPoint x) =
      toTopPoint (X.uliftFunctorObjEquiv.{v} (op ⦋0⦌) x) := by
  simp [toTopUliftHomeomorph]

@[simp] lemma toTopUliftHomeomorph_symm_toTopPoint {X : SSet.{u}}
    (x : (uliftFunctor.{v, u}.obj X) _⦋0⦌) :
    (toTopUliftHomeomorph.{v, u} X).symm (toTopPoint x) =
      toTopPoint ((X.uliftFunctorObjEquiv.{v} (op ⦋0⦌)).symm x) := by
  simp [toTopUliftHomeomorph]

@[simp] lemma toTopUliftHomeomorph_naturality_apply {X Y : SSet.{u}} (f : X ⟶ Y) (p : |X|) :
    toTop.map (uliftFunctor.{v, u}.map f) (toTopUliftHomeomorph.{v, u} X p) =
      toTopUliftHomeomorph.{v, u} Y (toTop.map f p) := by
  obtain ⟨_, _, _, rfl⟩ := exists_toTopObjMk p; simp

@[simp] lemma toTopUliftHomeomorph_symm_naturality_apply {X Y : SSet.{u}} (f : X ⟶ Y)
    (p : |uliftFunctor.{v, u}.obj X|) :
    (toTopUliftHomeomorph.{v, u} Y).symm (toTop.map (uliftFunctor.{v, u}.map f) p) =
      toTop.map f ((toTopUliftHomeomorph.{v, u} X).symm p) := by
  obtain ⟨_, _, _, rfl⟩ := exists_toTopObjMk p; simp

end ULift

end SSet
