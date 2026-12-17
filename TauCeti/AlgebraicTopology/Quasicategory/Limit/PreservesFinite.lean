/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
public import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.FiniteInduction
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplices

/-!
# Preservation of finite limits and finite colimits in quasicategories

A map `F : C ⟶ D` of simplicial sets *preserves finite limits* (`SSet.PreservesFiniteLimits`) if
pushing cones forward along `F` (`SSet.slice.map`) sends limit cones over every diagram indexed by
a finite simplicial set to limit cones; dually it *preserves finite colimits*
(`SSet.PreservesFiniteColimits`) if pushing cocones forward along `F` (`SSet.coslice.map`) sends
colimit cocones over every finite diagram to colimit cocones.

The main result is the quasicategorical criterion for preserving finite colimits (Lurie,
*Higher Topos Theory*, Proposition 4.4.2.7): if `C` and `D` are quasicategories and `C` admits all
finite colimits, then `F : C ⟶ D` preserves finite colimits if and only if it preserves initial
vertices and pushout squares (`SSet.preservesFiniteColimits_iff_of_exists_isColimit`). Dually, if
`C` admits all finite limits, `F` preserves finite limits if and only if it preserves terminal
vertices and pullback squares (`SSet.preservesFiniteLimits_iff_of_exists_isLimit`).

The criterion uses three classes of indexing shapes.
* Empty diagrams reduce to initial vertices (`SSet.coslice.isColimit_iff_isInitialVertex_π`).
* Standard simplices `Δ[n]` are handled unconditionally: the inclusion of the last vertex into
  `Δ[n]` is right anodyne (`SSet.stdSimplex.rightAnodyneExtensions_const_last`), so restriction of
  cocones to `Δ[0]` is a trivial fibration, reducing colimits of `Δ[n]`-diagrams to equivalences in
  a coslice under a vertex, which every map of quasicategories preserves
  (`SSet.coslice.isColimit_map_stdSimplex`).
* Finite shapes are built from empty shapes and simplices by pushouts along monomorphisms
  (`SSet.Finite.induction_of_isPushout`). The comparison span for a pushout of shapes
  relates the colimit to the pushout of the three constituent colimits (HTT 4.4.2.2).

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.2, Corollary 4.4.2.5 and Proposition 4.4.2.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial

namespace SSet

variable {C D E : SSet.{u}}

/-! ### Preservation of finite limits and colimits -/

/-- A map `F : C ⟶ D` *preserves finite limits* if, for every finite simplicial set `K` and every
diagram `p : K ⟶ C`, pushing cones forward along `F` (`SSet.slice.map`) sends limit cones over `p`
to limit cones over `p ≫ F`. -/
class PreservesFiniteLimits (F : C ⟶ D) : Prop where
  isLimit_map ⦃K : SSet.{u}⦄ [K.Finite] ⦃p : K ⟶ C⦄ ⦃q : K ⟶ D⦄ (h : 𝟙 K ≫ p ≫ F = q)
    ⦃c : (slice p) _⦋0⦌⦄ (hc : slice.IsLimit p c) :
    slice.IsLimit q ((slice.map (𝟙 K) F h).app _ c)

/-- A map `F : C ⟶ D` *preserves finite colimits* if, for every finite simplicial set `K` and every
diagram `p : K ⟶ C`, pushing cocones forward along `F` (`SSet.coslice.map`) sends colimit cocones
under `p` to colimit cocones under `p ≫ F`. -/
class PreservesFiniteColimits (F : C ⟶ D) : Prop where
  isColimit_map ⦃K : SSet.{u}⦄ [K.Finite] ⦃p : K ⟶ C⦄ ⦃q : K ⟶ D⦄ (h : 𝟙 K ≫ p ≫ F = q)
    ⦃c : (coslice p) _⦋0⦌⦄ (hc : coslice.IsColimit p c) :
    coslice.IsColimit q ((coslice.map (𝟙 K) F h).app _ c)

namespace PreservesFiniteLimits

/-- Isomorphisms preserve finite limits. -/
instance of_isIso (F : C ⟶ D) [IsIso F] : PreservesFiniteLimits F where
  isLimit_map _ _ _ _ h _ hc := (slice.isLimit_iff _).2
    ((isTerminalVertex_iff_of_iso (asIso (slice.map (𝟙 _) F h)) _).2 ((slice.isLimit_iff _).1 hc))

/-- The identity preserves finite limits. -/
instance id : PreservesFiniteLimits (𝟙 C) :=
  of_isIso _

/-- A composite of maps preserving finite limits preserves finite limits. -/
instance comp (F : C ⟶ D) (G : D ⟶ E) [PreservesFiniteLimits F] [PreservesFiniteLimits G] :
    PreservesFiniteLimits (F ≫ G) where
  isLimit_map _ _ p q h c hc := by
    have h' : 𝟙 _ ≫ (p ≫ F) ≫ G = q := by simpa using h
    have e : slice.map (𝟙 _) (F ≫ G) h =
        slice.map (𝟙 _) F (Category.id_comp _) ≫ slice.map (𝟙 _) G h' := by simp
    rw [e, comp_app, ConcreteCategory.comp_apply]
    exact isLimit_map h' (isLimit_map (Category.id_comp _) hc)

/-- A map preserving finite limits sends terminal vertices to terminal vertices. -/
lemma isTerminalVertex_map (F : C ⟶ D) [PreservesFiniteLimits F] {x : C _⦋0⦌}
    (hx : C.IsTerminalVertex x) : D.IsTerminalVertex (F.app _ x) := by
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hK : ¬ K.Nonempty := Subcomplex.not_nonempty_bot
  have : K.Finite := finite_of_mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let p : K ⟶ C := (isInitialOfNotNonempty hK).to C
  have := slice.isIso_π p hK
  let c : (slice p) _⦋0⦌ := (asIso (slice.π p)).inv.app _ x
  have hcx : (slice.π p).app _ c = x := ConcreteCategory.congr_hom
    (congr_app (asIso (slice.π p)).inv_hom_id _) x
  have hc := isLimit_map (F := F) (Category.id_comp _)
    ((slice.isLimit_iff_isTerminalVertex_π p hK c).2 (hcx.symm ▸ hx))
  rw [slice.isLimit_iff_isTerminalVertex_π _ hK] at hc
  have hπ : (slice.π (p ≫ F)).app _ ((slice.map (𝟙 K) F (Category.id_comp _)).app _ c) =
      F.app _ x := by
    rw [← ConcreteCategory.comp_apply, ← comp_app, slice.map_π, comp_app,
      ConcreteCategory.comp_apply, hcx]
  rwa [hπ] at hc

/-- A map preserving finite limits sends pullback squares to pullback squares. -/
lemma isPullbackSquare_map (F : C ⟶ D) [PreservesFiniteLimits F] {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPullbackSquare σ) : IsPullbackSquare (σ ≫ F) := by
  have hc := isLimit_map (F := F) (q := square.cospan (σ ≫ F))
    (by simp [square.cospan_def]) ((isPullbackSquare_iff σ).1 hσ)
  rw [isPullbackSquare_iff]
  convert hc using 1
  apply slice.objEquiv.injective
  ext1
  rw [square.objEquiv_cone, slice.objEquiv_map_app_coe, square.objEquiv_cone,
    join.map_id, Category.id_comp, Category.assoc]

end PreservesFiniteLimits

namespace PreservesFiniteColimits

/-- Isomorphisms preserve finite colimits. -/
instance of_isIso (F : C ⟶ D) [IsIso F] : PreservesFiniteColimits F where
  isColimit_map _ _ _ _ h _ hc := (coslice.isColimit_iff _).2
    ((isInitialVertex_iff_of_iso (asIso (coslice.map (𝟙 _) F h)) _).2
      ((coslice.isColimit_iff _).1 hc))

/-- The identity preserves finite colimits. -/
instance id : PreservesFiniteColimits (𝟙 C) :=
  of_isIso _

/-- A composite of maps preserving finite colimits preserves finite colimits. -/
instance comp (F : C ⟶ D) (G : D ⟶ E) [PreservesFiniteColimits F] [PreservesFiniteColimits G] :
    PreservesFiniteColimits (F ≫ G) where
  isColimit_map _ _ p q h c hc := by
    have h' : 𝟙 _ ≫ (p ≫ F) ≫ G = q := by simpa using h
    have e : coslice.map (𝟙 _) (F ≫ G) h =
        coslice.map (𝟙 _) F (Category.id_comp _) ≫ coslice.map (𝟙 _) G h' := by
      rw [coslice.map_comp]
      exact (coslice.map_eq_map (Category.id_comp _) rfl _ _).symm
    rw [e, comp_app, ConcreteCategory.comp_apply]
    exact isColimit_map h' (isColimit_map (Category.id_comp _) hc)

/-- A map preserving finite colimits sends initial vertices to initial vertices. -/
lemma isInitialVertex_map (F : C ⟶ D) [PreservesFiniteColimits F] {x : C _⦋0⦌}
    (hx : C.IsInitialVertex x) : D.IsInitialVertex (F.app _ x) := by
  let K : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hK : ¬ K.Nonempty := Subcomplex.not_nonempty_bot
  have : K.Finite := finite_of_mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let p : K ⟶ C := (isInitialOfNotNonempty hK).to C
  have := coslice.isIso_π p hK
  let c : (coslice p) _⦋0⦌ := (asIso (coslice.π p)).inv.app _ x
  have hcx : (coslice.π p).app _ c = x := ConcreteCategory.congr_hom
    (congr_app (asIso (coslice.π p)).inv_hom_id _) x
  have hc := isColimit_map (F := F) (Category.id_comp _)
    ((coslice.isColimit_iff_isInitialVertex_π p hK c).2 (hcx.symm ▸ hx))
  rw [coslice.isColimit_iff_isInitialVertex_π _ hK] at hc
  have hπ : (coslice.π (p ≫ F)).app _ ((coslice.map (𝟙 K) F (Category.id_comp _)).app _ c) =
      F.app _ x := by
    rw [← ConcreteCategory.comp_apply, ← comp_app, coslice.map_π, comp_app,
      ConcreteCategory.comp_apply, hcx]
  rwa [hπ] at hc

/-- A map preserving finite colimits sends pushout squares to pushout squares. -/
lemma isPushoutSquare_map (F : C ⟶ D) [PreservesFiniteColimits F] {σ : Δ[1] ⊗ Δ[1] ⟶ C}
    (hσ : IsPushoutSquare σ) : IsPushoutSquare (σ ≫ F) := by
  have hc := isColimit_map (F := F) (q := square.span (σ ≫ F))
    (by simp [square.span_def]) ((isPushoutSquare_iff σ).1 hσ)
  rw [isPushoutSquare_iff]
  convert hc using 1
  apply coslice.objEquiv.injective
  ext1
  rw [square.objEquiv_cocone, coslice.objEquiv_map_app_coe, square.objEquiv_cocone,
    join.map_id, Category.id_comp, Category.assoc]

end PreservesFiniteColimits

/-- The opposite of a map preserves finite limits exactly when the map preserves finite colimits. -/
@[simp]
theorem preservesFiniteLimits_op_iff (F : C ⟶ D) :
    PreservesFiniteLimits (opFunctor.map F) ↔ PreservesFiniteColimits F := by
  constructor
  · intro _
    refine ⟨fun K _ p q h c hc ↦ ?_⟩
    have : K.op.Finite := ⟨Finite.of_equiv K.N N.opEquiv.symm.toEquiv⟩
    rw [coslice.isColimit_map_iff_isLimit_op (𝟙 K) F h (opFunctor.map_id K) rfl c]
    exact PreservesFiniteLimits.isLimit_map (F := opFunctor.map F) _
      ((coslice.isColimit_iff_isLimit_op (p := p) c).1 hc)
  · intro _
    refine ⟨fun K _ p q h c hc ↦ ?_⟩
    have : K.op.Finite := ⟨Finite.of_equiv K.N N.opEquiv.symm.toEquiv⟩
    let eK : K.op.op ≅ K := opFunctorCompOpFunctorIso.app K
    let p₀ : K.op ⟶ C := opFunctor.preimage (eK.hom ≫ p)
    have hp₀ : eK.hom ≫ p ≫ 𝟙 C.op = opFunctor.map p₀ := by
      rw [Category.comp_id, opFunctor.map_preimage]
    let c₀ : (coslice p₀) _⦋0⦌ :=
      (coslice.opSliceIso p₀).inv.app _
        (opObjEquiv.symm ((slice.map eK.hom (𝟙 C.op) hp₀).app _ c))
    have h1 : opObjEquiv ((coslice.opSliceIso p₀).hom.app _ c₀) =
        (slice.map eK.hom (𝟙 C.op) hp₀).app _ c := by
      simp [c₀]
    have hc₀ : coslice.IsColimit p₀ c₀ := by
      rw [coslice.isColimit_iff_isLimit_op, h1]
      exact (slice.isLimit_map_iff_of_isIso eK.hom (𝟙 C.op) hp₀ c).2 hc
    have hres := (coslice.isColimit_map_iff_isLimit_op (𝟙 K.op) F (Category.id_comp _)
      (opFunctor.map_id _) rfl c₀).1
      (PreservesFiniteColimits.isColimit_map (Category.id_comp _) hc₀)
    rw [h1] at hres
    exact (slice.isLimit_map_map_iff eK.hom (opFunctor.map F) hp₀ h
      (q' := opFunctor.map (p₀ ≫ F)) (by simp) c).1 hres

/-- The opposite of a map preserves finite colimits exactly when the map preserves finite limits. -/
@[simp]
theorem preservesFiniteColimits_op_iff (F : C ⟶ D) :
    PreservesFiniteColimits (opFunctor.map F) ↔ PreservesFiniteLimits F := by
  rw [← preservesFiniteLimits_op_iff]
  let e := opFunctorCompOpFunctorIso.{u}
  have eq : opFunctor.map (opFunctor.map F) = (e.app C).hom ≫ F ≫ (e.app D).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact e.hom.naturality F
  constructor
  · intro _
    have h : F = (e.app C).inv ≫ opFunctor.map (opFunctor.map F) ≫ (e.app D).hom := by
      simp [eq]
    rw [h]
    infer_instance
  · intro _
    rw [eq]
    infer_instance

/-! ### Colimits indexed by standard simplices -/

namespace coslice

/-- In a quasicategory `C`, every map `F : C ⟶ D` to a quasicategory `D` preserves initial vertices
of `C_{y/}` (the colimit cocones of a `Δ[0]`-diagram). -/
lemma isInitialVertex_map_const [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) (y : C _⦋0⦌)
    {q : Δ[0] ⟶ D} (hq : 𝟙 Δ[0] ≫ const y ≫ F = q)
    {c : (coslice (const y : Δ[0] ⟶ C)) _⦋0⦌}
    (hc : (coslice (const y : Δ[0] ⟶ C)).IsInitialVertex c) :
    (coslice q).IsInitialVertex ((map (𝟙 Δ[0]) F hq).app _ c) := by
  obtain rfl : q = const (F.app _ y) := by rw [← hq, Category.id_comp, const_comp]
  obtain ⟨e⟩ := (isInitialVertex_idVertex y).nonempty_edge c
  have he : e.IsEquivalence :=
    let ⟨I⟩ := (isInitialVertex_idVertex y).nonempty_invStruct hc e
    I.isEquivalence
  have hid := map_idVertex F y hq
  exact (isInitialVertex_iff_of_isEquivalence ((e.map (map (𝟙 Δ[0]) F hq)).ofEq hid rfl)
    ((Edge.isEquivalence_ofEq_iff hid rfl).2 (he.map _))).1 (isInitialVertex_idVertex (F.app _ y))

/-- Every map `F : C ⟶ D` between quasicategories preserves colimit cocones of diagrams indexed by
a standard simplex `Δ[n]`. -/
lemma isColimit_map_stdSimplex [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) {n : ℕ}
    {p : Δ[n] ⟶ C} {q : Δ[n] ⟶ D} (h : 𝟙 Δ[n] ≫ p ≫ F = q) {c : (coslice p) _⦋0⦌}
    (hc : IsColimit p c) : IsColimit q ((map (𝟙 Δ[n]) F h).app _ c) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hi : rightAnodyneExtensions i := stdSimplex.rightAnodyneExtensions_const_last n
  have hrlpC : (monomorphisms SSet.{u}).rlp (map (p := p) (q := i ≫ p) i (𝟙 C) (by simp)) :=
    rlp_map_of_rightAnodyneExtensions p hi
  have hrlpD : (monomorphisms SSet.{u}).rlp (map (p := q) (q := i ≫ q) i (𝟙 D) (by simp)) :=
    rlp_map_of_rightAnodyneExtensions q hi
  rw [isColimit_iff, ← isInitialVertex_app_iff_of_rlp_monomorphisms hrlpD]
  rw [isColimit_iff, ← isInitialVertex_app_iff_of_rlp_monomorphisms hrlpC] at hc
  have hsq : map (𝟙 Δ[n]) F h ≫ map (p := q) (q := i ≫ q) i (𝟙 D) (by simp) =
      map (p := p) (q := i ≫ p) i (𝟙 C) (by simp) ≫ map (𝟙 Δ[0]) F
        (by rw [Category.id_comp, Category.assoc, ← Category.id_comp (p ≫ F), h]) := by
    rw [map_comp, map_comp]
    exact map_eq_map (by simp) (by simp) _ _
  have happ := ConcreteCategory.congr_hom (congr_app hsq _) c
  simp only [comp_app, ConcreteCategory.comp_apply] at happ
  rw [happ]
  let y : C _⦋0⦌ := p.app _ (stdSimplex.obj₀Equiv.symm (Fin.last n))
  have hip : i ≫ p = const y := const_comp _ _
  have hF := isInitialVertex_map_const F y (q := i ≫ q)
    (by rw [Category.id_comp, ← hip, Category.assoc, ← Category.id_comp (p ≫ F), h])
    ((isInitialVertex_iff_of_iso (asIso (map (𝟙 Δ[0]) (𝟙 C) (by simp [hip]) :
      coslice (i ≫ p) ⟶ coslice (const y))) _).2 hc)
  have hcomm : (map (𝟙 Δ[0]) (𝟙 C) (by simp [hip]) :
      coslice (i ≫ p) ⟶ coslice (const y)) ≫
      map (𝟙 Δ[0]) F
        (by rw [Category.id_comp, ← hip, Category.assoc, ← Category.id_comp (p ≫ F), h]) =
      map (𝟙 Δ[0]) F (by rw [Category.id_comp, Category.assoc, ← Category.id_comp (p ≫ F), h]) := by
    rw [map_comp]
    exact map_eq_map (by simp) (by simp) _ _
  simp only [asIso_hom] at hF
  rwa [← ConcreteCategory.comp_apply, ← comp_app, hcomm] at hF

/-! ### Colimit preservation across a pushout of shapes -/

namespace ComparisonSpan

section Map

variable {A B D' K X Y : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D'} {r : B ⟶ K} {b : D' ⟶ K}
  {sq : IsPushout t l r b} {p : K ⟶ X} (F : ComparisonSpan sq p) (G : X ⟶ Y)

private lemma isColimit_map_horn₂₀_of_preservesPushoutSquares
    {q : (Λ[2, 0] : SSet.{u}) ⟶ X} {q' : (Λ[2, 0] : SSet.{u}) ⟶ Y}
    (hq : 𝟙 _ ≫ q ≫ G = q')
    (hpush : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ X, IsPushoutSquare σ → IsPushoutSquare (σ ≫ G))
    {c : (coslice q) _⦋0⦌} (hc : IsColimit q c) :
    IsColimit q' ((coslice.map (𝟙 _) G hq).app _ c) := by
  let σ : Δ[1] ⊗ Δ[1] ⟶ X := square.coconeIso.inv ≫ (coslice.objEquiv c).val
  have hσspan : square.span σ = q := by
    dsimp only [σ]
    rw [square.span_def, Iso.hom_inv_id_assoc, (coslice.objEquiv c).property]
  have hσ : IsPushoutSquare σ := by
    rw [isPushoutSquare_iff_isColimit hσspan]
    convert hc
    apply coslice.objEquiv.injective
    ext1
    rw [Equiv.apply_symm_apply]
    dsimp only [σ]
    rw [Iso.hom_inv_id_assoc]
  have hσG_span : square.span (σ ≫ G) = q' := by
    simp only [← hq, Category.id_comp, ← hσspan, square.span_def, Category.assoc]
  have hcoc : (coslice.map (𝟙 _) G hq).app _ c =
      coslice.objEquiv.symm ⟨square.coconeIso.hom ≫ σ ≫ G,
        (square.span_def (σ ≫ G)).symm.trans hσG_span⟩ := by
    apply coslice.objEquiv.injective
    ext1
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp]
    dsimp only [σ]
    rw [← Category.assoc, Iso.hom_inv_id_assoc]
  rw [hcoc]
  exact (isPushoutSquare_iff_isColimit hσG_span).1 (hpush σ hσ)

/-- **Colimit preservation across a pushout of shapes** (HTT Proposition 4.4.2.2). If `G : X ⟶ Y`
between quasicategories preserves colimit cocones on the three pieces of a pushout `K = B ⨿_A D'`
(with `A ⟶ D'` a monomorphism) and preserves pushout squares, then `G` preserves colimit cocones
under `p : K ⟶ X` whenever the three restrictions of `p` admit colimit cocones in `X`. -/
theorem isColimit_map_of_isPushout [Quasicategory X] [Quasicategory Y] [Mono l]
    (hL : IsColimit (r ≫ p) F.coconeLeft) (hR : IsColimit (b ≫ p) F.coconeRight)
    (hA : IsColimit (l ≫ b ≫ p) (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ F.span)))
    (hGL : IsColimit (r ≫ p ≫ G) (F.map G).coconeLeft)
    (hGR : IsColimit (b ≫ p ≫ G) (F.map G).coconeRight)
    (hGA : IsColimit (l ≫ b ≫ p ≫ G)
      (yonedaEquiv (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ (F.map G).span)))
    (hpush : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ X, IsPushoutSquare σ → IsPushoutSquare (σ ≫ G))
    {c : (coslice p) _⦋0⦌} (hc : IsColimit p c) :
    IsColimit (p ≫ G) ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ c) := by
  obtain ⟨w, rfl⟩ := exists_app_eq_of_rlp (F.rlp_toCoslice hL hR hA) c
  have hpt : IsColimit F.pointSpan (F.toCoslicePointSpan.app _ w) :=
    (F.isColimit_toCoslice_iff hL hR hA w).1 hc
  have hptG : IsColimit (F.map G).pointSpan
      ((F.map G).toCoslicePointSpan.app _ ((F.mapCocones G).app _ w)) := by
    rw [← ConcreteCategory.comp_apply, ← comp_app, F.mapCocones_toCoslicePointSpan,
      comp_app, ConcreteCategory.comp_apply]
    exact isColimit_map_horn₂₀_of_preservesPushoutSquares G
      (by rw [Category.id_comp, map_pointSpan]) hpush hpt
  have hres := ((F.map G).isColimit_toCoslice_iff hGL hGR hGA ((F.mapCocones G).app _ w)).2 hptG
  rwa [← ConcreteCategory.comp_apply, ← comp_app, F.mapCocones_toCoslice, comp_app,
    ConcreteCategory.comp_apply] at hres

end Map

end ComparisonSpan

end coslice

/-! ### Preservation of finite colimits and finite limits (HTT Proposition 4.4.2.7) -/

section Characterization

private def MapsColimitsOfShape (F : C ⟶ D) (K : SSet.{u}) : Prop :=
  ∀ (p : K ⟶ C) {q : K ⟶ D} (h : 𝟙 K ≫ p ≫ F = q) {c : (coslice p) _⦋0⦌},
    coslice.IsColimit p c → coslice.IsColimit q ((coslice.map (𝟙 K) F h).app _ c)

/-- A pushout of shapes reduces preservation to the three constituent shapes. -/
private lemma mapsColimitsOfShape_of_isPushout [Quasicategory C] [Quasicategory D] (F : C ⟶ D)
    (hcolim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, coslice.IsColimit p c)
    (hpush : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F))
    {A B L K : SSet.{u}} [A.Finite] [B.Finite] [L.Finite]
    {t : A ⟶ B} {l : A ⟶ L} {r : B ⟶ K} {b : L ⟶ K} [Mono l]
    (sq : IsPushout t l r b) (hA : MapsColimitsOfShape F A)
    (hB : MapsColimitsOfShape F B) (hL : MapsColimitsOfShape F L) :
    MapsColimitsOfShape F K := by
  intro p q h c hc
  obtain rfl : q = p ≫ F := by simpa using h.symm
  obtain ⟨cB, hcB⟩ := hcolim B (r ≫ p)
  obtain ⟨cL, hcL⟩ := hcolim L (b ≫ p)
  obtain ⟨cA, hcA⟩ := hcolim A (l ≫ b ≫ p)
  obtain ⟨G, hGB, hGL, hGA⟩ := coslice.ComparisonSpan.exists_of_isColimit sq p cB cL hcA
  refine G.isColimit_map_of_isPushout F (hGB ▸ hcB) (hGL ▸ hcL) (hGA ▸ hcA) ?_ ?_ ?_ hpush hc
  · rw [coslice.ComparisonSpan.map_coconeLeft]
    exact hB _ _ (hGB ▸ hcB)
  · rw [coslice.ComparisonSpan.map_coconeRight]
    exact hL _ _ (hGL ▸ hcL)
  · rw [coslice.ComparisonSpan.map_coconeOverlap]
    exact hA _ _ (hGA ▸ hcA)

/-- **HTT Proposition 4.4.2.7 (colimits):** a functor `F : C ⟶ D` between quasicategories, where
`C` admits all finite colimits, preserves finite colimits if and only if it preserves initial
vertices and pushout squares. -/
theorem preservesFiniteColimits_iff_of_exists_isColimit [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) (hcolim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, coslice.IsColimit p c) :
    PreservesFiniteColimits F ↔
      (∀ x : C _⦋0⦌, C.IsInitialVertex x → D.IsInitialVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F)) := by
  refine ⟨fun _ ↦ ⟨fun _ hx ↦ PreservesFiniteColimits.isInitialVertex_map F hx,
    fun _ hσ ↦ PreservesFiniteColimits.isPushoutSquare_map F hσ⟩, fun ⟨hinit, hpush⟩ ↦ ?_⟩
  have hempty (K : SSet.{u}) (hK : ¬ K.Nonempty) : MapsColimitsOfShape F K := by
    intro p q h c hc
    obtain rfl : q = p ≫ F := by simpa using h.symm
    rw [coslice.isColimit_iff_isInitialVertex_π p hK] at hc
    rw [coslice.isColimit_iff_isInitialVertex_π (p ≫ F) hK,
      ← ConcreteCategory.comp_apply, ← comp_app, coslice.map_π, comp_app,
      ConcreteCategory.comp_apply]
    exact hinit _ hc
  exact ⟨fun K _ p _ h _ hc ↦ Finite.induction_of_isPushout (P := MapsColimitsOfShape F)
    hempty (mapsColimitsOfShape_of_isPushout F hcolim hpush)
    (fun _ _ _ h _ hc ↦ coslice.isColimit_map_stdSimplex F h hc) K p h hc⟩

/-- Preserving pullback squares implies preserving limit cones over cospans `Λ[2, 2] ⟶ C`. -/
private lemma isLimit_map_cospan_of_isPullbackSquare_map (F : C ⟶ D)
    (hpb : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    {q : (Λ[2, 2] : SSet.{u}) ⟶ C} {c : (slice q) _⦋0⦌} (hc : slice.IsLimit q c) :
    slice.IsLimit (q ≫ F) ((slice.map (𝟙 _) F (Category.id_comp _)).app _ c) := by
  let σ : Δ[1] ⊗ Δ[1] ⟶ C := square.coneIso.inv ≫ (slice.objEquiv c).val
  have hσcospan : square.cospan σ = q := by
    dsimp only [σ]
    rw [square.cospan_def, Iso.hom_inv_id_assoc, (slice.objEquiv c).property]
  have hσ : IsPullbackSquare σ := by
    rw [isPullbackSquare_iff_isLimit hσcospan]
    convert hc
    apply slice.objEquiv.injective
    ext1
    rw [Equiv.apply_symm_apply]
    dsimp only [σ]
    rw [Iso.hom_inv_id_assoc]
  have hσF_cospan : square.cospan (σ ≫ F) = q ≫ F := by
    simp only [← hσcospan, square.cospan_def, Category.assoc]
  have hlim := (isPullbackSquare_iff_isLimit hσF_cospan).1 (hpb σ hσ)
  convert hlim
  apply slice.objEquiv.injective
  ext1
  rw [slice.objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp]
  dsimp only [σ]
  rw [← Category.assoc, Iso.hom_inv_id_assoc]

/-- Translating pullback-square preservation of `F` into pushout-square preservation of
`opFunctor.map F`. -/
private lemma isPushoutSquare_map_op_of_isPullbackSquare_map (F : C ⟶ D)
    (hpb : ∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F))
    (τ : Δ[1] ⊗ Δ[1] ⟶ C.op) (hτ : IsPushoutSquare τ) :
    IsPushoutSquare (τ ≫ opFunctor.{u}.map F) := by
  let e : (Λ[2, 0] : SSet.{u}).op ≅ Λ[2, 2] := horn.opIso 2 0
  let φC : C.op.op ≅ C := opFunctorCompOpFunctorIso.{u}.app C
  let φD : D.op.op ≅ D := opFunctorCompOpFunctorIso.{u}.app D
  let q : (Λ[2, 2] : SSet.{u}) ⟶ C := e.inv ≫ opFunctor.{u}.map (square.span τ) ≫ φC.hom
  have hτ_lim : coslice.IsColimit (square.span τ) (square.cocone τ) := (isPushoutSquare_iff τ).1 hτ
  rw [coslice.isColimit_iff_isLimit_op] at hτ_lim
  let c₁ : (slice (opFunctor.{u}.map (square.span τ))) _⦋0⦌ :=
    (slice _).opObjEquiv ((coslice.opSliceIso _).hom.app _ (square.cocone τ))
  let c₂ : (slice q) _⦋0⦌ := (slice.map e.inv φC.hom rfl).app _ c₁
  have hc₂F := isLimit_map_cospan_of_isPullbackSquare_map F hpb
    ((slice.isLimit_map_iff_of_isIso e.inv φC.hom rfl c₁).2 hτ_lim)
  have hspanF : square.span (τ ≫ opFunctor.{u}.map F) = square.span τ ≫ opFunctor.{u}.map F := by
    simp only [square.span_def, Category.assoc]
  have hnatF : φC.hom ≫ F ≫ φD.inv = opFunctor.{u}.map (opFunctor.{u}.map F) := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact (opFunctorCompOpFunctorIso.{u}.hom.naturality F).symm
  have hqF_back : e.hom ≫ (q ≫ F) ≫ φD.inv =
      opFunctor.{u}.map (square.span (τ ≫ opFunctor.{u}.map F)) := by
    rw [hspanF, Functor.map_comp]
    dsimp only [q]
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, hnatF]
  have hback := (slice.isLimit_map_iff_of_isIso e.hom φD.inv hqF_back _).2 hc₂F
  have hcocF : square.cocone (τ ≫ opFunctor.{u}.map F) =
      (coslice.map (𝟙 _) (opFunctor.{u}.map F) (by rw [Category.id_comp, hspanF])).app _
        (square.cocone τ) := by
    apply coslice.objEquiv.injective
    ext1
    rw [coslice.objEquiv_map_app_coe, square.objEquiv_cocone, square.objEquiv_cocone,
      join.map_id, Category.id_comp, Category.assoc]
  rw [isPushoutSquare_iff, hcocF,
    coslice.isColimit_map_iff_isLimit_op (𝟙 _) (opFunctor.{u}.map F)
      (by rw [Category.id_comp, hspanF]) (opFunctor.map_id _) rfl]
  convert hback using 1
  dsimp only [c₂, c₁]
  simp only [← ConcreteCategory.comp_apply, ← comp_app, slice.map_comp]
  congr 3
  simp only [Category.id_comp, Iso.hom_inv_id, Category.assoc, hnatF]

/-- **HTT Proposition 4.4.2.7 (limits):** a functor `F : C ⟶ D` between quasicategories, where
`C` admits all finite limits, preserves finite limits if and only if it preserves terminal
vertices and pullback squares. -/
theorem preservesFiniteLimits_iff_of_exists_isLimit [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) (hlim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C), ∃ c, slice.IsLimit p c) :
    PreservesFiniteLimits F ↔
      (∀ x : C _⦋0⦌, C.IsTerminalVertex x → D.IsTerminalVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F)) := by
  refine ⟨fun _ ↦ ⟨fun _ hx ↦ PreservesFiniteLimits.isTerminalVertex_map F hx,
    fun _ hσ ↦ PreservesFiniteLimits.isPullbackSquare_map F hσ⟩, fun ⟨hterm, hpb⟩ ↦ ?_⟩
  rw [← preservesFiniteColimits_op_iff]
  have hcolim_op : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C.op), ∃ c, coslice.IsColimit p c := by
    intro K _ p
    have : K.op.Finite := ⟨Finite.of_equiv K.N N.opEquiv.symm.toEquiv⟩
    let φC : C.op.op ≅ C := opFunctorCompOpFunctorIso.{u}.app C
    obtain ⟨c, hc⟩ := hlim K.op (opFunctor.{u}.map p ≫ φC.hom)
    have hc' : slice.IsLimit (opFunctor.{u}.map p)
        ((slice.map (𝟙 K.op) φC.inv (by simp)).app _ c) :=
      (slice.isLimit_map_iff_of_isIso (𝟙 K.op) φC.inv (by simp) c).2 hc
    refine ⟨(coslice.opSliceIso p).inv.app _ ((slice _).opObjEquiv.symm
      ((slice.map (𝟙 K.op) φC.inv (by simp)).app _ c)), ?_⟩
    rw [coslice.isColimit_iff_isLimit_op]
    simpa using hc'
  refine (preservesFiniteColimits_iff_of_exists_isColimit (opFunctor.{u}.map F) hcolim_op).2
    ⟨fun x hx ↦ ?_, isPushoutSquare_map_op_of_isPullbackSquare_map F hpb⟩
  obtain ⟨y, rfl⟩ := C.opObjEquiv.symm.surjective x
  rw [isInitialVertex_op_iff] at hx
  have hFy : (opFunctor.{u}.map F).app (op ⦋0⦌) (C.opObjEquiv.symm y) =
      D.opObjEquiv.symm (F.app (op ⦋0⦌) y) := by
    rw [opFunctor_map, Equiv.apply_symm_apply]
  rw [hFy, isInitialVertex_op_iff]
  exact hterm y hx

end Characterization

variable [C.Quasicategory] [D.Quasicategory]

/-- A functor between pointed quasicategories whose source has finite limits preserves them
if and only if it preserves zero vertices and pullback squares. -/
theorem preservesFiniteLimits_iff_of_hasZeroVertex (hC : C.HasZeroVertex) (hD : D.HasZeroVertex)
    (F : C ⟶ D) (hlim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
      ∃ c, slice.IsLimit p c) :
    PreservesFiniteLimits F ↔
      (∀ x : C _⦋0⦌, C.IsZeroVertex x → D.IsZeroVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare σ → IsPullbackSquare (σ ≫ F)) := by
  rw [preservesFiniteLimits_iff_of_exists_isLimit F hlim]
  simp only [isTerminalVertex_iff_isZeroVertex_of_hasZeroVertex hC,
    isTerminalVertex_iff_isZeroVertex_of_hasZeroVertex hD]

/-- A functor between pointed quasicategories whose source has finite colimits preserves them
if and only if it preserves zero vertices and pushout squares. -/
theorem preservesFiniteColimits_iff_of_hasZeroVertex (hC : C.HasZeroVertex) (hD : D.HasZeroVertex)
    (F : C ⟶ D) (hcolim : ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ C),
      ∃ c, coslice.IsColimit p c) :
    PreservesFiniteColimits F ↔
      (∀ x : C _⦋0⦌, C.IsZeroVertex x → D.IsZeroVertex (F.app _ x)) ∧
      (∀ σ : Δ[1] ⊗ Δ[1] ⟶ C, IsPushoutSquare σ → IsPushoutSquare (σ ≫ F)) := by
  rw [preservesFiniteColimits_iff_of_exists_isColimit F hcolim]
  simp only [isInitialVertex_iff_isZeroVertex_of_hasZeroVertex hC,
    isInitialVertex_iff_isZeroVertex_of_hasZeroVertex hD]

end SSet
