/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Prod
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Basic
public import TauCeti.Topology.Category.CompactlyGenerated.CartesianClosed
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.Topology.Category.CompactlyGenerated.CWComplex
import TauCeti.Topology.Homotopy.HomotopyGroup.GeneratedBy

/-!
# Products of simplicial realizations in compactly generated spaces

The geometric realization of a simplicial set is compactly generated. The realization functor
with values in compactly generated spaces preserves finite products. In particular, its binary
product comparison gives a homeomorphism from `|X ⊗ Y|` to the Kelley product of `|X|` and `|Y|`.
Use `CompactlyGenerated.homeoOfIso` on
`CartesianMonoidalCategory.prodComparisonIso SSet.toCompactlyGenerated X Y` for the homeomorphism.

The binary comparison uses `SSet.prodComparison_toTop_bijective` and the homeomorphism for
locally compact factors. Each projection of a compact Hausdorff test map into the Kelley product
lands in the realization of a finite simplicial subcomplex by
`SSet.exists_finite_subcomplex_of_isCompact`. The comparison on these finite subcomplexes then
computes the inverse on that test map.

The ordinary product has the same homotopy groups as the Kelley product. So the comparison map
`|X ⊗ Y| → |X| × |Y|` into the ordinary product, which need not be a homeomorphism, is always a
weak homotopy equivalence (`SSet.isWeakHomotopyEquivalence_prodComparison_toTop`).

The comparison commutes with projections and is natural by
`CartesianMonoidalCategory.prodComparison_fst`, `CartesianMonoidalCategory.prodComparison_snd`
and `CartesianMonoidalCategory.prodComparison_natural`. The diagonal and paired basepoint maps
are preserved by `Functor.map_lift_prodComparison`.

## References

* J. Milnor, *The geometric realization of a semi-simplicial complex*, Ann. of Math. 65 (1957).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CompactlyGenerated
  Simplicial Topology

universe v u

namespace SSet

/-- Geometric realization as a functor to compactly generated spaces. The underlying space
is the usual realization with its CW topology. -/
@[expose]
def toCompactlyGenerated : SSet.{u} ⥤ CompactlyGenerated.{v, u} where
  obj X := {
    toTop := |X|
    is_compactly_generated := by
      let := simplicialRealizationCW X
      infer_instance }
  map f := InducedCategory.homMk (toTop.map f)

/-- Forgetting compact generation recovers the ordinary geometric realization functor. -/
@[simp]
lemma toCompactlyGenerated_comp_compactlyGeneratedToTop :
    toCompactlyGenerated.{v, u} ⋙ compactlyGeneratedToTop = toTop := (rfl)

/-- The realization of a simplicial map acts on points as in ordinary geometric realization. -/
@[simp]
lemma toCompactlyGenerated_map_apply {X Y : SSet.{u}} (f : X ⟶ Y)
    (x : toCompactlyGenerated.{v, u}.obj X) :
    toCompactlyGenerated.{v, u}.map f x = toTop.map f x := (rfl)

/-- The Kelley product comparison has the same underlying function as the ordinary product
comparison. -/
@[simp]
lemma prodComparison_toCompactlyGenerated_apply (X Y : SSet.{u})
    (z : toCompactlyGenerated.{v, u}.obj (X ⊗ Y)) :
    prodComparison toCompactlyGenerated.{v, u} X Y z = prodComparison toTop X Y z :=
  CompactlyGenerated.lift_apply _ _ _

/-- The canonical comparison from the realization of a product of simplicial sets to the Kelley
product of their realizations is an isomorphism. -/
private theorem isIso_prodComparison_toCompactlyGenerated (X Y : SSet.{u}) :
    IsIso (prodComparison toCompactlyGenerated.{v, u} X Y) := by
  let F := toCompactlyGenerated.{v, u}
  let e : F.obj (X ⊗ Y) ≃ ↑(F.obj X ⊗ F.obj Y) :=
    Equiv.ofBijective _ (prodComparison_toTop_bijective X Y)
  have he (z : F.obj (X ⊗ Y)) : prodComparison F X Y z = e z :=
    prodComparison_toCompactlyGenerated_apply.{v, u} X Y z
  have hcont : Continuous e.symm := by
    refine continuous_from_uCompactlyGeneratedSpace.{v} _ fun K g ↦ ?_
    let g₁ := (fst (F.obj X) (F.obj Y)).hom.hom.comp g
    let g₂ := (snd (F.obj X) (F.obj Y)).hom.hom.comp g
    obtain ⟨A, hA, hg₁⟩ := exists_finite_subcomplex_of_isCompact (isCompact_range g₁.continuous)
    obtain ⟨B, _, hg₂⟩ := exists_finite_subcomplex_of_isCompact (isCompact_range g₂.continuous)
    obtain ⟨a, ha⟩ := exists_toTop_map_comp_eq_of_range_subset A.ι g₁ hg₁
    obtain ⟨b, hb⟩ := exists_toTop_map_comp_eq_of_range_subset B.ι g₂ hg₂
    let : SSet.Finite A := hA
    let eAB : |(A : SSet.{u}) ⊗ (B : SSet.{u})| ≃ₜ |(A : SSet.{u})| × |(B : SSet.{u})| :=
      (isHomeomorph_prodComparison_toTop (A : SSet.{u}) B
        (Or.inl inferInstance)).homeomorph
    -- On the test space the inverse factors through the product of the two finite subcomplexes.
    refine ((toTop.map (A.ι ⊗ₘ B.ι)).hom.continuous.comp
      (eAB.symm.continuous.comp (a.continuous.prodMk b.continuous))).congr fun t ↦ e.injective ?_
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    have hab : prodComparison toTop (A : SSet.{u}) B (eAB.symm (a t, b t)) = (a t, b t) :=
      eAB.apply_symm_apply _
    have h := ConcreteCategory.congr_hom (prodComparison_natural toTop A.ι B.ι)
      (eAB.symm (a t, b t))
    simp only [ConcreteCategory.comp_apply, hab] at h
    exact h.trans (Prod.ext (DFunLike.congr_fun ha t) (DFunLike.congr_fun hb t))
  let homeo : F.obj (X ⊗ Y) ≃ₜ ↑(F.obj X ⊗ F.obj Y) :=
    ⟨e, (prodComparison F X Y).hom.hom.continuous.congr he, hcont⟩
  let i := CompactlyGenerated.isoOfHomeo (X := F.obj (X ⊗ Y)) (Y := F.obj X ⊗ F.obj Y) homeo
  have hi : i.hom = prodComparison F X Y :=
    ConcreteCategory.hom_ext _ _ fun z ↦ (he z).symm
  exact hi ▸ inferInstanceAs (IsIso i.hom)

open CategoryTheory.Limits in
/-- Geometric realization preserves finite products in compactly generated spaces. The binary
product is the Kelley product, and the realization of the terminal simplex is a point. -/
instance preservesFiniteProducts_toCompactlyGenerated :
    PreservesFiniteProducts toCompactlyGenerated.{v, u} := by
  let F := toCompactlyGenerated.{v, u}
  have (X Y : SSet.{u}) : IsIso (CartesianMonoidalCategory.prodComparison F X Y) :=
    isIso_prodComparison_toCompactlyGenerated X Y
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison F
  let Z := F.obj (Δ[0] : SSet.{u})
  let : Unique Z := ⦋0⦌.toTopHomeo.{u}.toEquiv.unique
  let hZ : IsTerminal Z := IsTerminal.ofUniqueHom
    (fun X ↦ CompactlyGenerated.ofHom (ContinuousMap.const X default))
    (fun _ f ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _)
  have := preservesLimit_of_preserves_limit_cone stdSimplex.isTerminalObj₀
    ((isLimitMapConeEmptyConeEquiv F _).symm hZ)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal F
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal F

/-- **The realization of a product is weakly equivalent to the ordinary product.** The comparison
map `|X ⊗ Y| → |X| × |Y|` is a weak homotopy equivalence, although it need not be a homeomorphism:
it is the homeomorphism onto the Kelley product, followed by the counit of compact generation. -/
theorem isWeakHomotopyEquivalence_prodComparison_toTop (X Y : SSet.{u}) :
    (prodComparison toTop X Y).hom.IsWeakHomotopyEquivalence := by
  let F := toCompactlyGenerated.{u, u}
  let e : F.obj (X ⊗ Y) ≃ₜ ↑(F.obj X ⊗ F.obj Y) := homeoOfIso (prodComparisonIso F X Y)
  let c := (adjCounit.{u}.app (|X| ⊗ |Y|)).hom
  have hc : c.IsWeakHomotopyEquivalence :=
    TopCat.isWeakHomotopyEquivalence_compactlyGeneratedAdjCounit.{u} _
  have h : (prodComparison toTop X Y).hom = c.comp e.toContinuousMap :=
    ContinuousMap.ext fun z ↦ (prodComparison_toCompactlyGenerated_apply.{u} X Y z).symm.trans
      (adjCounit_app_apply.{u} (|X| ⊗ |Y|) _).symm
  rw [h]
  exact hc.comp e.isWeakHomotopyEquivalence

end SSet
