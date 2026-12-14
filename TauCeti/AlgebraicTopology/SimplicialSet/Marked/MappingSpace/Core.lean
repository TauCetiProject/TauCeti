/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Flat and sharp mapping spaces into a quasicategory

For marked simplicial sets `X` and `Y`, the flat mapping space is the full subcategory
of the internal hom on maps preserving markings. In particular it is a quasicategory
whenever the underlying simplicial set of `Y` is. For a minimally marked source the
inclusion into the internal hom is an isomorphism.

If `Y` is a quasicategory marked at precisely its equivalences, the sharp mapping
space is the core of the flat one. To see this, the pointwise equivalence criterion
identifies simplices of the core by checking tracks at every vertex of `X`.
A pair consisting of a parameter edge and a marked edge of `X` is the diagonal of
a square. It is the composite of a track and an edge in a vertex restriction,
so its image is an equivalence as well.

## Main results

* `mapFlat.range_toIhom` identifies the image in the underlying functor simplicial set.
* `mapFlat.quasicategory` and `mapFlat.isIso_toIhom_flat` give the quasicategory and
  minimally marked source specializations.
* `range_mapSharpToMapFlat`, `mapSharp.coreIso` and `mapSharp.kanComplex` exhibit the
  sharp mapping space as the maximal Kan subcomplex.

## References

* J. Lurie, *Higher Topos Theory*, Remark 3.1.3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet

universe u

namespace TauCeti.MarkedSSet

variable (X Y : MarkedSSet.{u})

/-- Forgetting markings includes the flat mapping space into the internal hom of
underlying simplicial sets. -/
noncomputable def mapFlat.toIhom : (mapFlat X).obj Y ⟶ (ihom X.toSSet).obj Y.toSSet where
  app n := ↾fun φ ↦ (ihomObjEquiv X.toSSet Y.toSSet (n := n.unop.len)).symm
    ((β_ _ _).hom ≫ (mapFlat.objEquiv φ).hom)
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ f
    apply ConcreteCategory.hom_ext
    intro φ
    apply (ihomObjEquiv X.toSSet Y.toSSet).injective
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk,
      Equiv.apply_symm_apply]
    -- The simplex indices of the components are written using `unop.len`.
    -- Unfold those indices to match the operator lemmas on standard simplices.
    erw [← Quiver.Hom.op_unop f, objEquiv_map, ihomObjEquiv_map,
      (ihomObjEquiv X.toSSet Y.toSSet).apply_symm_apply, hom_comp, whiskerRight_hom, flat_map_hom]
    exact (BraidedCategory.braiding_naturality_right_assoc X.toSSet (stdSimplex.map f.unop)
      (mapFlat.objEquiv φ).hom).symm

variable {X Y}

@[simp]
lemma mapFlat.ihomObjEquiv_toIhom_app {n : ℕ} (φ : ((mapFlat X).obj Y) _⦋n⦌) :
    ihomObjEquiv _ _ ((toIhom X Y).app _ φ) = (β_ _ _).hom ≫ (objEquiv φ).hom :=
  Equiv.apply_symm_apply _ _

instance mapFlat.mono_toIhom : Mono (mapFlat.toIhom X Y) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((mapFlat.toIhom X Y).app n) := by
    obtain ⟨⟨n⟩⟩ := n
    refine (mono_iff_injective _).2 fun φ ψ h ↦ objEquiv.injective (hom_ext ?_)
    have H := congrArg (ihomObjEquiv X.toSSet Y.toSSet) h
    rw [ihomObjEquiv_toIhom_app, ihomObjEquiv_toIhom_app] at H
    exact (cancel_epi (β_ _ _).hom).1 H
  exact NatTrans.mono_of_mono_app _

/-- A simplex of the internal hom is in the image of the flat mapping space when
its restriction to each vertex preserves markings. -/
lemma mapFlat.mem_range_toIhom_iff {n : ℕ} (a : ((ihom X.toSSet).obj Y.toSSet) _⦋n⦌) :
    a ∈ (Subcomplex.range (toIhom X Y)).obj _ ↔
      ∀ v : Δ[n] _⦋0⦌, ∀ e ∈ X.marked,
        (ihomObjEquiv X.toSSet Y.toSSet a).app _ (e, Δ[n].σ 0 v) ∈ Y.marked := by
  constructor
  · rintro ⟨φ, rfl⟩ v e he
    rw [ihomObjEquiv_toIhom_app]
    exact map_mem_marked (objEquiv φ) (e := (Δ[n].σ 0 v, e)) ⟨⟨v, rfl⟩, he⟩
  · intro h
    let f : flat.obj Δ[n] ⊗ X ⟶ Y :=
      ⟨(β_ _ _).hom ≫ ihomObjEquiv _ _ a, by
        rintro ⟨e, x⟩ ⟨he, hx⟩
        obtain ⟨v, rfl⟩ := (mem_flat_marked_iff (X := Δ[n])).1 he
        exact h v x hx⟩
    refine ⟨objEquiv.symm f, (ihomObjEquiv X.toSSet Y.toSSet).injective ?_⟩
    rw [ihomObjEquiv_toIhom_app, Equiv.apply_symm_apply]
    -- Project the underlying map of the marked morphism just constructed.
    change (β_ X.toSSet Δ[n]).hom ≫ (β_ Δ[n] X.toSSet).hom ≫ ihomObjEquiv _ _ a = _
    simp

/-- The flat mapping space is the full subcategory of the functor simplicial set
on the maps preserving marked edges. -/
theorem mapFlat.range_toIhom :
    Subcomplex.range (toIhom X Y) =
      fullEnhancedSubcategory ((ihom X.toSSet).obj Y.toSSet)
        (fun v ↦ v ∈ Set.range ((toIhom X Y).app (Opposite.op ⦋0⦌))) := by
  apply le_antisymm
  · exact (range_le_fullEnhancedSubcategory_iff _ _).2 fun φ ↦ ⟨φ, rfl⟩
  · rintro ⟨⟨n⟩⟩ a ha
    rw [mem_fullEnhancedSubcategory_obj_iff] at ha
    apply (mem_range_toIhom_iff a).2
    intro v e he
    let i := stdSimplex.objEquiv v
    have H := (mem_range_toIhom_iff _).1 (ha i) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) e he
    rw [ihomObjEquiv_map, NatTrans.comp_app_apply] at H
    have hv : (stdSimplex.map i).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = v := by
      rw [← stdSimplex.objEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]
    rw [Monoidal.whiskerLeft_app, SSet.whiskerLeft_app_apply] at H
    rwa [σ_naturality_apply, hv] at H

/-- The flat mapping space is isomorphic to the full subcategory on marked maps. -/
noncomputable def mapFlat.isoFullSubcategory :
    (mapFlat X).obj Y ≅ (fullEnhancedSubcategory ((ihom X.toSSet).obj Y.toSSet)
      (fun v ↦ v ∈ Set.range ((toIhom X Y).app (Opposite.op ⦋0⦌))) : SSet) :=
  asIso (Subcomplex.toRange (toIhom X Y)) ≪≫ Subcomplex.eqToIso range_toIhom

instance mapFlat.quasicategory [Quasicategory Y.toSSet] :
    Quasicategory ((mapFlat X).obj Y) :=
  quasicategory_of_iso (isoFullSubcategory (X := X) (Y := Y))

/-- An equivalence in the functor category between maps preserving marked edges
is also an equivalence in the flat mapping space. -/
theorem mapFlat.isEquivalence_map_toIhom_iff {x y : ((mapFlat X).obj Y) _⦋0⦌}
    (e : Edge x y) : (e.map (toIhom X Y)).IsEquivalence ↔ e.IsEquivalence := by
  let i := isoFullSubcategory (X := X) (Y := Y)
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  have he : (e.map i.hom).IsEquivalence := by
    apply (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ _).1
    exact h
  refine (Edge.isEquivalence_iff_of_edge_eq (e := (e.map i.hom).map i.inv) ?_).1
    (he.map i.inv)
  rw [Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, i.hom_inv_id]
  rfl

/-- For a minimally marked source the flat mapping space is the full internal hom. -/
instance mapFlat.isIso_toIhom_flat (K : SSet.{u}) : IsIso (mapFlat.toIhom (flat.obj K) Y) := by
  have : Epi (mapFlat.toIhom (flat.obj K) Y) := by
    rw [← Subcomplex.range_eq_top_iff]
    refine top_unique ?_
    rintro ⟨⟨n⟩⟩ a _
    apply (mem_range_toIhom_iff a).2
    rintro v _ ⟨x, rfl⟩
    exact map_σ_mem_marked (ihomObjEquiv _ _ a) (x, v)
  exact isIso_of_mono_of_epi _

/-- Evaluating the underlying transformation of a flat edge at a vertex gives the
track of that vertex. -/
lemma mapFlat.evalAt_toIhom_app (φ : ((mapFlat X).obj Y) _⦋1⦌) (x : X.toSSet _⦋0⦌) :
    (evalAt x Y.toSSet).app _ ((toIhom X Y).app _ φ) =
      (objEquiv φ).hom.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), X.toSSet.σ 0 x) := by
  let f : Δ[1] ⊗ X.toSSet ⟶ Y.toSSet := (objEquiv φ).hom
  have hφ : (toIhom X Y).app _ φ = SSet.yonedaEquiv
      (MonoidalClosed.curry ((β_ X.toSSet Δ[1]).hom ≫ f)) := by
    rw [← ihomObjEquiv_symm_apply, Equiv.eq_symm_apply]
    exact ihomObjEquiv_toIhom_app φ
  rw [hφ, ← SSet.yonedaEquiv_comp, curry_evalAt, lift_braiding_hom_assoc,
    SSet.yonedaEquiv_comp]
  exact congrArg (f.app _) (Prod.ext rfl (σ_zero_eq_yonedaEquiv_const x).symm)

/-- A simplex of the flat mapping space is in the core exactly when each edge of
the parameter simplex gives an equivalence at every vertex of the source. -/
theorem mapFlat.mem_core_iff [Quasicategory Y.toSSet] {n : ℕ}
    (φ : ((mapFlat X).obj Y) _⦋n⦌) : φ ∈ ((mapFlat X).obj Y).core.obj _ ↔
      ∀ a : Δ[n] _⦋1⦌, ∀ x : X.toSSet _⦋0⦌,
        (Edge.mk' ((objEquiv φ).hom.app _ (a, X.toSSet.σ 0 x))).IsEquivalence := by
  rw [SSet.mem_core_iff, ← stdSimplex.objEquiv.symm.forall_congr_right]
  apply forall_congr'
  intro f
  rw [← isEquivalence_map_toIhom_iff, Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  apply forall_congr'
  intro x
  apply Edge.isEquivalence_iff_of_edge_eq
  rw [Edge.map_edge, Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, evalAt_toIhom_app,
    objEquiv_map, hom_comp, whiskerRight_hom, flat_map_hom]
  -- Apply the whiskering formula before projecting the coordinates. The source of
  -- the composite is still written as the underlying marked tensor.
  refine congrArg ((objEquiv φ).hom.app _) ((SSet.whiskerRight_app_apply
    (stdSimplex.map f) X.toSSet (SSet.yonedaEquiv (𝟙 Δ[1]), X.toSSet.σ 0 x)).trans ?_)
  refine Prod.ext ?_ rfl
  have hid : SSet.yonedaEquiv.{u} (𝟙 Δ[1]) = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) :=
    stdSimplex.objEquiv.eq_symm_apply.mpr (stdSimplex.objEquiv_yonedaEquiv_id.{u} 1)
  rw [hid, ← stdSimplex.objEquiv_symm_comp, Category.id_comp]

/-- A flat simplex admits a sharp marking precisely when every pair of a parameter
edge and a marked source edge has marked image. -/
theorem mem_range_mapSharpToMapFlat_iff {n : ℕ} (φ : ((mapFlat X).obj Y) _⦋n⦌) :
    φ ∈ (Subcomplex.range ((mapSharpToMapFlat X).app Y)).obj _ ↔
      ∀ a : Δ[n] _⦋1⦌, ∀ e ∈ X.marked, (mapFlat.objEquiv φ).hom.app _ (a, e) ∈ Y.marked := by
  constructor
  · rintro ⟨ψ, rfl⟩ a e he
    rw [mapFlat.objEquiv_mapSharpToMapFlat, hom_comp, whiskerRight_hom, flatToSharp_app_hom]
    exact map_mem_marked (mapSharp.objEquiv ψ) (e := (a, e)) ⟨mem_sharp_marked a, he⟩
  · intro h
    let ψ : sharp.obj Δ[n] ⊗ X ⟶ Y :=
      ⟨(mapFlat.objEquiv φ).hom, fun ⟨a, e⟩ he ↦ h a e he.2⟩
    refine ⟨mapSharp.objEquiv.symm ψ, mapFlat.objEquiv.injective ?_⟩
    rw [mapFlat.objEquiv_mapSharpToMapFlat, Equiv.apply_symm_apply]
    apply hom_ext
    -- The underlying tensors have the same first coordinate after forgetting
    -- the flat and sharp markings on Δ[n].
    erw [hom_comp, whiskerRight_hom, flatToSharp_app_hom, id_whiskerRight, Category.id_comp]

/-- A marking consists precisely of the equivalences of the underlying simplicial set. -/
def MarkedAtEquivalences (Y : MarkedSSet.{u}) : Prop :=
  ∀ ⦃y y' : Y.toSSet _⦋0⦌⦄ (e : Edge y y'), e.edge ∈ Y.marked ↔ e.IsEquivalence

/-- The marking condition can be checked on the edge between any two vertices. -/
lemma markedAtEquivalences_iff :
    Y.MarkedAtEquivalences ↔
      ∀ ⦃y y' : Y.toSSet _⦋0⦌⦄ (e : Edge y y'), e.edge ∈ Y.marked ↔ e.IsEquivalence :=
  Iff.rfl

private lemma mem_marked_diagonal [Quasicategory Y.toSSet] {n : ℕ}
    (hY : Y.MarkedAtEquivalences)
    (φ : ((mapFlat X).obj Y) _⦋n⦌)
    (hφ : φ ∈ ((mapFlat X).obj Y).core.obj _)
    (a : Δ[n] _⦋1⦌) (e : X.toSSet _⦋1⦌) (he : e ∈ X.marked) :
    (mapFlat.objEquiv φ).hom.app _ (a, e) ∈ Y.marked := by
  let f := mapFlat.objEquiv φ
  let σ : (flat.obj Δ[n] ⊗ X).toSSet _⦋2⦌ := (Δ[n].σ 1 a, X.toSSet.σ 0 e)
  obtain ⟨_, _, _, u, v, w, c, hc⟩ := Edge.CompStruct.exists_of_simplex σ
  have hu : u.edge = (a, X.toSSet.σ 0 (X.toSSet.δ 1 e)) := by
    rw [← c.d₂, hc]
    exact Prod.ext (δ_comp_σ_succ_apply 1 a)
      (δ_comp_σ_of_gt'_apply (n := 0) (i := 2) (j := 0) (by decide) e)
  have hv : v.edge = (Δ[n].σ 0 (Δ[n].δ 0 a), e) := by
    rw [← c.d₀, hc]
    exact Prod.ext (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) (by decide) a)
      (δ_comp_σ_self_apply 0 e)
  have hw : w.edge = (a, e) := by
    rw [← c.d₁, hc]
    exact Prod.ext (δ_comp_σ_self_apply 1 a) (δ_comp_σ_succ_apply 0 e)
  have h₁ : (u.map f.hom).IsEquivalence := by
    rw [← Edge.isEquivalence_mk'_edge_iff, Edge.map_edge, hu]
    exact (mapFlat.mem_core_iff φ).1 hφ a _
  have h₂ : (v.map f.hom).IsEquivalence := by
    apply (markedAtEquivalences_iff.mp hY _).1
    exact map_mem_marked f (e := v.edge) (by rw [hv]; exact ⟨⟨_, rfl⟩, he⟩)
  have H := (markedAtEquivalences_iff.mp hY _).2 ((c.map f.hom).isEquivalence₀₂ h₁ h₂)
  rw [Edge.map_edge, hw] at H
  exact H

/-- The sharp mapping space into a quasicategory marked at its equivalences is the
core of the flat mapping space (HTT Remark 3.1.3.1). -/
theorem range_mapSharpToMapFlat [Quasicategory Y.toSSet]
    (hY : Y.MarkedAtEquivalences) :
    Subcomplex.range ((mapSharpToMapFlat X).app Y) = ((mapFlat X).obj Y).core := by
  ext ⟨⟨n⟩⟩ φ
  rw [mem_range_mapSharpToMapFlat_iff]
  refine ⟨fun h ↦ (mapFlat.mem_core_iff φ).2 (fun a x ↦ ?_), fun h a e he ↦
    mem_marked_diagonal hY φ h a e he⟩
  exact (markedAtEquivalences_iff.mp hY _).1 (h a _ (X.σ_mem_marked x))

/-- The sharp mapping space is canonically isomorphic to the core of the flat
mapping space for a quasicategory marked at its equivalences. -/
noncomputable def mapSharp.coreIso [Quasicategory Y.toSSet]
    (hY : Y.MarkedAtEquivalences) :
    (mapSharp X).obj Y ≅ (((mapFlat X).obj Y).core : SSet) :=
  asIso (Subcomplex.toRange ((mapSharpToMapFlat X).app Y)) ≪≫
    Subcomplex.eqToIso (range_mapSharpToMapFlat hY)

@[reassoc (attr := simp)]
lemma mapSharp.coreIso_hom_ι [Quasicategory Y.toSSet]
    (hY : Y.MarkedAtEquivalences) :
    (coreIso (X := X) hY).hom ≫ ((mapFlat X).obj Y).core.ι = (mapSharpToMapFlat X).app Y :=
  (rfl)

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The sharp mapping space into a quasicategory marked at its equivalences is Kan. -/
theorem mapSharp.kanComplex [Quasicategory Y.toSSet]
    (hY : Y.MarkedAtEquivalences) :
    KanComplex ((mapSharp X).obj Y) :=
  isFibrant_of_fibration (coreIso (X := X) hY).hom

end TauCeti.MarkedSSet
