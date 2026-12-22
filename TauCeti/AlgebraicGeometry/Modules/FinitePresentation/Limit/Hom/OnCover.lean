/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Hom.Basic
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Hom.AffinePresheaf
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.CategoryTheory.Filtered.Basic
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered
import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.CategoryTheory.Sites.IsSheafFor

/-!
# Morphisms of quasi-coherent modules on inverse limits over quasi-compact bases

Consider a cofiltered inverse system of schemes affine over a quasi-compact base.
Two morphisms out of a finite-type source that agree on the limit agree at a later stage.
If the base is also quasi-separated, a morphism out of a finitely presented source on the
limit descends to a stage.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open Limits hiding pullback
open TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace CategoryTheory.Functor

noncomputable section

local notation "presheafHom" => qcohPseudofunctor.presheafHom
local notation "chart" r:arg => (Over.pullback r ⋙ Over.map r)

section Charts

variable {S : Scheme.{u}}

open Scheme.Modules

variable (M N : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S) (U : Over S)
  (𝒰 : S.OpenCover.{u})

private theorem isSheafFor_chartProjections :
    (Presieve.ofArrows (fun i ↦ (chart (𝒰.f i)).obj U)
      (fun i ↦ (Over.mapPullbackAdj (𝒰.f i)).counit.app U)).IsSheafFor (presheafHom M N) := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).1
    (Pseudofunctor.IsPrestack.isSheaf (F := qcohPseudofunctor) Scheme.fpqcTopology M N)
  exact h.isSheafFor_ofArrows_over (fun i ↦ (Over.mapPullbackAdj (𝒰.f i)).counit.app U)
    (Scheme.zariskiTopology_le_fpqcTopology _
      (Scheme.Cover.mem_grothendieckTopology (𝒰.pullback₁ U.hom)))

end Charts

section Global

open Scheme.Modules

variable {I : Type u} [Category.{u} I] [IsFiltered I] {S : Scheme.{u}}
  (𝒰 : S.OpenCover.{u}) [Finite 𝒰.I₀]
  (D : Iᵒᵖ ⥤ Over S) [∀ j, IsAffineHom (D.obj j).hom]
  (c : Cone D) (hc : IsLimit ((Over.forget S).mapCone c)) (i : I)
  (M N : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S)

local instance : IsConnected Iᵒᵖ := IsCofiltered.isConnected _

omit [Finite 𝒰.I₀] in
private theorem presheafHom_ext_on_cover {U : Over S} {x y : (presheafHom M N).obj (op U)}
    (h : ∀ a, (presheafHom M N).map ((Over.mapPullbackAdj (𝒰.f a)).counit.app U).op x =
      (presheafHom M N).map ((Over.mapPullbackAdj (𝒰.f a)).counit.app U).op y) : x = y :=
  ((Presieve.isSheafFor_ofArrows_iff_bijective_toCompatible _ _).mp
    (isSheafFor_chartProjections M N U 𝒰)).1 (Subtype.ext (funext h))

include hc in
/-- Equality of maps of pulled back quasi-coherent modules, out of a finite type source, is
detected at a later stage when each stage is affine over a quasi-compact base.
See [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_presheafHom_eq_of_limit_over_compact [CompactSpace S] [M.obj.IsFiniteType]
    {x y : (qcohPseudofunctor.presheafHom M N).obj (op (D.obj (op i)))}
    (h : (qcohPseudofunctor.presheafHom M N).map (c.π.app (op i)).op x =
      (qcohPseudofunctor.presheafHom M N).map (c.π.app (op i)).op y) :
    ∃ (j : I) (a : i ⟶ j),
      (qcohPseudofunctor.presheafHom M N).map (D.map a.op).op x =
        (qcohPseudofunctor.presheafHom M N).map (D.map a.op).op y := by
  let 𝒰 := S.affineCover.finiteSubcover
  have (a : 𝒰.I₀) : IsAffine (𝒰.X a) := inferInstanceAs (IsAffine (S.affineCover.X _))
  let P := presheafHom M N
  let E (a : 𝒰.I₀) := D ⋙ chart (𝒰.f a)
  have (a : 𝒰.I₀) (j : Iᵒᵖ) : IsAffine ((E a).obj j).left :=
    inferInstanceAs (IsAffine (Limits.pullback (D.obj j).hom (𝒰.f a)))
  let ε (a : 𝒰.I₀) := (Over.mapPullbackAdj (𝒰.f a)).counit
  let x' (a : 𝒰.I₀) := P.map ((ε a).app (D.obj (op i))).op x
  let y' (a : 𝒰.I₀) := P.map ((ε a).app (D.obj (op i))).op y
  have he (a : 𝒰.I₀) := exists_presheafHom_eq_of_affine_limit M N (E a)
    ((chart (𝒰.f a)).mapCone c) (hc.overPullbackCompMap (𝒰.f a)) i (x := x' a) (y := y' a) (by
      -- The cone leg on the chart is the chart functor applied to the original leg.
      change P.map ((chart (𝒰.f a)).map (c.π.app (op i))).op (x' a) =
        P.map ((chart (𝒰.f a)).map (c.π.app (op i))).op (y' a)
      dsimp only [x', y']
      rw [P.map_natTrans_naturality (ε a), P.map_natTrans_naturality (ε a)]
      exact congrArg (P.map ((ε a).app c.pt).op) h)
  obtain ⟨j, b, hb⟩ := exists_common_equalities P E i x' y' he
  refine ⟨j, b, presheafHom_ext_on_cover 𝒰 M N fun a ↦ ?_⟩
  exact (P.map_natTrans_naturality (ε a) (D.map b.op) x).symm.trans
    ((hb a).trans (P.map_natTrans_naturality (ε a) (D.map b.op) y))

private abbrev overlap (a b : 𝒰.I₀) : Limits.pullback (𝒰.f a) (𝒰.f b) ⟶ S :=
  Limits.pullback.fst _ _ ≫ 𝒰.f a

private abbrev overlapFst (a b : 𝒰.I₀) : chart (overlap 𝒰 a b) ⟶ chart (𝒰.f a) :=
  Over.pullbackCompMapNatTrans (Limits.pullback.fst _ _) rfl

private abbrev overlapSnd (a b : 𝒰.I₀) : chart (overlap 𝒰 a b) ⟶ chart (𝒰.f b) :=
  Over.pullbackCompMapNatTrans (Limits.pullback.snd _ _) Limits.pullback.condition.symm

include hc in
/-- Equality after a compact base change is detected on the diagram over the new base. -/
private theorem exists_presheafHom_eq_over_base_change {T : Scheme.{u}} [CompactSpace T]
    (r : T ⟶ S) [M.obj.IsFiniteType]
    {x y : (presheafHom M N).obj (op ((chart r).obj (D.obj (op i))))}
    (h : (presheafHom M N).map ((chart r).map (c.π.app (op i))).op x =
      (presheafHom M N).map ((chart r).map (c.π.app (op i))).op y) :
    ∃ (j : I) (a : i ⟶ j), (presheafHom M N).map ((chart r).map (D.map a.op)).op x =
      (presheafHom M N).map ((chart r).map (D.map a.op)).op y := by
  let R := D ⋙ Over.pullback r
  let Q := (Over.pullback r).mapCone c
  have (j : Iᵒᵖ) : IsAffineHom (R.obj j).hom :=
    inferInstanceAs (IsAffineHom ((Over.pullback r).obj (D.obj j)).hom)
  have hQ : IsLimit ((Over.forget T).mapCone Q) := hc.overPullbackCompMap r
  let M' := (qcohPseudofunctor.map r.op.toLoc).toFunctor.obj M
  let N' := (qcohPseudofunctor.map r.op.toLoc).toFunctor.obj N
  have : M'.obj.IsFiniteType := isFiniteType_pullback r M.obj
  let e := qcohPseudofunctor.overMapCompPresheafHomIso M N r
  let P := (Over.map r).op ⋙ presheafHom M N
  let P' := presheafHom M' N'
  let e' : P ≅ P' := e
  let U := op (R.obj (op i))
  have transport {V : (Over T)ᵒᵖ} (t : U ⟶ V) (x y : P.obj U) :
      P'.map t (e'.hom.app U x) = P'.map t (e'.hom.app U y) ↔ P.map t x = P.map t y := by
    rw [← e'.hom.naturality_apply t x, ← e'.hom.naturality_apply t y]
    exact (e'.app V).toEquiv.injective.eq_iff
  have h' := (transport (Q.π.app (op i)).op x y).mpr h
  obtain ⟨j, a, ha⟩ := exists_presheafHom_eq_of_limit_over_compact R Q hQ i M' N' h'
  exact ⟨j, a, (transport (R.map a.op).op x y).mp ha⟩

include hc in
/-- At a later stage the local lifts of a single limit map agree on every overlap. -/
private theorem exists_compatible_chart_lifts
    [QuasiSeparatedSpace S] [∀ a, IsAffine (𝒰.X a)] [M.obj.IsFiniteType]
    {x : (presheafHom M N).obj (op c.pt)}
    (y : ∀ a, (presheafHom M N).obj (op ((chart(𝒰.f a)).obj (D.obj (op i)))))
    (hy : ∀ a, (presheafHom M N).map ((chart(𝒰.f a)).map (c.π.app (op i))).op (y a) =
      (presheafHom M N).map ((Over.mapPullbackAdj (𝒰.f a)).counit.app c.pt).op x) :
    ∃ (k : I) (b : i ⟶ k),
      Presieve.Arrows.Compatible (presheafHom M N)
        (fun a ↦ (Over.mapPullbackAdj (𝒰.f a)).counit.app (D.obj (op k)))
        (fun a ↦ (presheafHom M N).map ((chart (𝒰.f a)).map (D.map b.op)).op (y a)) := by
  let P := presheafHom M N
  let R (ab : 𝒰.I₀ × 𝒰.I₀) := D ⋙ chart (overlap 𝒰 ab.1 ab.2)
  let U := D.obj (op i)
  let z₁ (ab : 𝒰.I₀ × 𝒰.I₀) := P.map ((overlapFst 𝒰 ab.1 ab.2).app U).op (y ab.1)
  let z₂ (ab : 𝒰.I₀ × 𝒰.I₀) := P.map ((overlapSnd 𝒰 ab.1 ab.2).app U).op (y ab.2)
  have hz (ab : 𝒰.I₀ × 𝒰.I₀) := exists_presheafHom_eq_over_base_change D c hc i M N
    (overlap 𝒰 ab.1 ab.2) (x := z₁ ab) (y := z₂ ab) (by
      let η₁ := overlapFst 𝒰 ab.1 ab.2
      let η₂ := overlapSnd 𝒰 ab.1 ab.2
      let p : c.pt ⟶ D.obj (op i) := c.π.app (op i)
      -- Express chart restrictions along the limit leg before applying naturality.
      change P.map ((chart (overlap 𝒰 ab.1 ab.2)).map p).op (P.map (η₁.app U).op (y ab.1)) =
        P.map ((chart (overlap 𝒰 ab.1 ab.2)).map p).op (P.map (η₂.app U).op (y ab.2))
      rw [P.map_natTrans_naturality η₁, P.map_natTrans_naturality η₂, hy ab.1, hy ab.2]
      rw [← P.map_comp_apply, ← P.map_comp_apply, ← op_comp, ← op_comp]
      rw [Over.pullbackCompMapNatTrans_counit, Over.pullbackCompMapNatTrans_counit])
  obtain ⟨k, b, hb⟩ := exists_common_equalities P R i z₁ z₂ hz
  refine ⟨k, b, Presieve.Arrows.compatible_pullback_of_overlap 𝒰.f P (D.obj (op k)) _
    fun a₁ a₂ ↦ ?_⟩
  have h := hb (a₁, a₂)
  -- Express the overlap transition as the overlap functor applied to the stage transition.
  change P.map ((chart (overlap 𝒰 a₁ a₂)).map (D.map b.op)).op
      (P.map ((overlapFst 𝒰 a₁ a₂).app U).op (y a₁)) =
    P.map ((chart (overlap 𝒰 a₁ a₂)).map (D.map b.op)).op
      (P.map ((overlapSnd 𝒰 a₁ a₂).app U).op (y a₂)) at h
  rw [P.map_natTrans_naturality (overlapFst 𝒰 a₁ a₂),
    P.map_natTrans_naturality (overlapSnd 𝒰 a₁ a₂)] at h
  exact h

include hc in
/-- A morphism between the pullbacks of two quasi-coherent modules to an inverse limit
descends to a stage when its source is finitely presented and the base is quasi-compact and
quasi-separated. Each stage is affine over the base. The recovery
equation uses the presheaf of morphisms, so it includes the canonical pullback comparison.
See [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR). -/
theorem exists_presheafHom_lift_of_limit_over_qcqs [CompactSpace S] [QuasiSeparatedSpace S]
    [M.obj.IsFinitePresentation]
    (x : (qcohPseudofunctor.presheafHom M N).obj (op c.pt)) :
    ∃ (j : I) (_ : i ⟶ j) (y : (qcohPseudofunctor.presheafHom M N).obj (op (D.obj (op j)))),
      (qcohPseudofunctor.presheafHom M N).map (c.π.app (op j)).op y = x := by
  let 𝒰 := S.affineCover.finiteSubcover
  have (a : 𝒰.I₀) : IsAffine (𝒰.X a) := inferInstanceAs (IsAffine (S.affineCover.X _))
  let P := presheafHom M N
  let E (a : 𝒰.I₀) := D ⋙ chart (𝒰.f a)
  let C (a : 𝒰.I₀) := (chart (𝒰.f a)).mapCone c
  have (a : 𝒰.I₀) (j : Iᵒᵖ) : IsAffine ((E a).obj j).left :=
    inferInstanceAs (IsAffine (Limits.pullback (D.obj j).hom (𝒰.f a)))
  let ε (a : 𝒰.I₀) := (Over.mapPullbackAdj (𝒰.f a)).counit
  let x' (a : 𝒰.I₀) := P.map ((ε a).app c.pt).op x
  have hx (a : 𝒰.I₀) := exists_presheafHom_lift_of_affine_limit M N (E a) (C a)
    (hc.overPullbackCompMap (𝒰.f a)) i (x' a)
  obtain ⟨J, d, hd⟩ := IsCofiltered.exists_forall_of_stable (I := Iᵒᵖ) (i := op i)
    (R := fun a {j} _ ↦ ∃ y : P.obj (op ((E a).obj j)), P.map ((C a).π.app j).op y = x' a)
    (by
      intro a k l _ b hy
      obtain ⟨y, hy⟩ := hy
      refine ⟨P.map ((E a).map b).op y, ?_⟩
      rw [← P.map_comp_apply, ← op_comp, (C a).w]
      exact hy)
    (fun a ↦ by
      obtain ⟨j, d, y, hy⟩ := hx a
      exact ⟨op j, d.op, y, hy⟩)
  choose y hy using hd
  let j := J.unop
  obtain ⟨k, b, hcompat⟩ := exists_compatible_chart_lifts 𝒰 D c hc j M N y hy
  let y' (a : 𝒰.I₀) := P.map ((E a).map b.op).op (y a)
  obtain ⟨z, hz, _⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp
    (isSheafFor_chartProjections M N (D.obj (op k)) 𝒰) y' hcompat
  refine ⟨k, d.unop ≫ b, z, presheafHom_ext_on_cover 𝒰 M N fun a ↦ ?_⟩
  refine (P.map_natTrans_naturality (ε a) (c.π.app (op k)) z).symm.trans ?_
  -- Compare with the original restriction on this limit chart.
  change P.map ((C a).π.app (op k)).op
    (P.map ((ε a).app (D.obj (op k))).op z) = x' a
  rw [hz a]
  dsimp only [y']
  rw [← P.map_comp_apply, ← op_comp, (C a).w b.op]
  exact hy a

end Global

end

end CategoryTheory.Functor
