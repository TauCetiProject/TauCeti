/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Cover.Directed

/-!
# Gluing the targets of universal homeomorphisms

Let `V` be a scheme with a morphism `q : V ⟶ Y`, and let `P` single out a basis of the topology of
`V`. Suppose that for each member `W` of the basis we are given a universal homeomorphism
`s W : W ⟶ D W` to a scheme étale over `Y`, compatibly with the inclusions `W ≤ W'`, the transition
morphisms `D W ⟶ D W'` being open immersions. Then the `D W` glue to a scheme `U` étale over `Y`,
and the `s W` glue to a universal homeomorphism `V ⟶ U` over `Y`
(`TauCeti.AlgebraicGeometry.exists_isUniversalHomeomorphism_of_isBasis`).

The diagram `D` is locally directed because the diagram of opens of `V` is and the `s W` are
homeomorphisms, so `U` is Mathlib's colimit of a locally directed diagram of open immersions.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty TopologicalSpace TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

section Gluing

variable {V : Scheme.{u}} {P : V.Opens → Prop} (D : Subtype P ⥤ Scheme.{u})
  (s : ∀ W : Subtype P, W.val.toScheme ⟶ D.obj W)

variable [∀ W, IsUniversalHomeomorphism (s W)]
  [∀ {W W' : Subtype P} (h : W ⟶ W'), IsOpenImmersion (D.map h)]

omit [∀ W, IsUniversalHomeomorphism (s W)]
  [∀ {W W' : Subtype P} (h : W ⟶ W'), IsOpenImmersion (D.map h)] in
/-- The naturality of `s`, on points. -/
private theorem map_apply_of_naturality (hs : ∀ {W W' : Subtype P} (h : W ⟶ W'),
      s W ≫ D.map h = V.homOfLE (leOfHom h) ≫ s W') {W W' : Subtype P} (h : W ⟶ W')
    (x : W.val.toScheme) (y : W'.val.toScheme) (hxy : W.val.ι x = W'.val.ι y) :
    D.map h (s W x) = s W' y := by
  have h₁ : D.map h (s W x) = s W' (V.homOfLE (leOfHom h) x) := by
    simpa only [Scheme.Hom.comp_apply] using congr($(hs h) x)
  rw [h₁]
  congr 1
  apply W'.val.ι.injective
  rw [← Scheme.Hom.comp_apply, V.homOfLE_ι, hxy]

omit [∀ {W W' : Subtype P} (h : W ⟶ W'), IsOpenImmersion (D.map h)] in
/-- Since the `s W` are injective, points which `s` and the diagram send to the same point are the
same point of `V`. This is the converse of `map_apply_of_naturality`. -/
private theorem ι_eq_of_map_apply_eq (hs : ∀ {W W' : Subtype P} (h : W ⟶ W'),
      s W ≫ D.map h = V.homOfLE (leOfHom h) ≫ s W') {W W' : Subtype P} (h : W ⟶ W')
    {x : W.val.toScheme} {y : W'.val.toScheme} (hxy : D.map h (s W x) = s W' y) :
    W.val.ι x = W'.val.ι y := by
  have hι : W.val.ι x = W'.val.ι (V.homOfLE (leOfHom h) x) := by
    rw [← Scheme.Hom.comp_apply, V.homOfLE_ι]
  rw [map_apply_of_naturality D s hs h x _ hι] at hxy
  rw [hι, (IsUniversalHomeomorphism.isHomeomorph (s W')).injective hxy]

omit [∀ {W W' : Subtype P} (h : W ⟶ W'), IsOpenImmersion (D.map h)] in
include s in
/-- The diagram is locally directed, since the diagram of opens is. -/
private theorem isLocallyDirected_of_isBasis (hP : Opens.IsBasis {W : V.Opens | P W})
    (hs : ∀ {W W' : Subtype P} (h : W ⟶ W'),
      s W ≫ D.map h = V.homOfLE (leOfHom h) ≫ s W') :
    (D ⋙ Scheme.forget).IsLocallyDirected where
  cond {i j k} hi hj xi xj h := by
    obtain ⟨xi, rfl⟩ := (s i).surjective xi
    obtain ⟨xj, rfl⟩ := (s j).surjective xj
    have hx : i.val.ι xi = j.val.ι xj := by
      have h' : D.map hi (s i xi) = D.map hj (s j xj) := by
        simpa only [Functor.comp_map, Scheme.forget_map, TypeCat.ofHom_apply] using h
      have hι : j.val.ι xj = k.val.ι (V.homOfLE (leOfHom hj) xj) := by
        rw [← Scheme.Hom.comp_apply, V.homOfLE_ι]
      rw [map_apply_of_naturality D s hs hj xj _ hι] at h'
      rw [ι_eq_of_map_apply_eq D s hs hi h', hι]
    obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.mp hP
      (show i.val.ι xi ∈ i.val ⊓ j.val from ⟨xi.property, hx ▸ xj.property⟩)
    let l : Subtype P := ⟨W, hW⟩
    let hli : l ⟶ i := homOfLE (hle.trans inf_le_left)
    let hlj : l ⟶ j := homOfLE (hle.trans inf_le_right)
    let x : l.val.toScheme := ⟨_, hxW⟩
    exact ⟨l, hli, hlj, s l x, map_apply_of_naturality D s hs hli x xi rfl,
      map_apply_of_naturality D s hs hlj x xj hx⟩

/-- If `g : V ⟶ colimit D` restricts to `s W` over each `W`, then the part of `V` over the image of
`D W` is `W`, so `g` is a universal homeomorphism over that image. -/
private theorem isUniversalHomeomorphism_pullback_snd_colimit_ι
    [(D ⋙ Scheme.forget).IsLocallyDirected] (hP : Opens.IsBasis {W : V.Opens | P W})
    (hs : ∀ {W W' : Subtype P} (h : W ⟶ W'), s W ≫ D.map h = V.homOfLE (leOfHom h) ≫ s W')
    (g : V ⟶ colimit D) (hg : ∀ W : Subtype P, W.val.ι ≫ g = s W ≫ colimit.ι D W)
    (W : Subtype P) : IsUniversalHomeomorphism (pullback.snd g (colimit.ι D W)) := by
  let k : W.val.toScheme ⟶ pullback g (colimit.ι D W) := pullback.lift W.val.ι (s W) (hg W)
  have hk : k ≫ pullback.fst g (colimit.ι D W) = W.val.ι := pullback.lift_fst _ _ _
  have : IsOpenImmersion k :=
    have : IsOpenImmersion (k ≫ pullback.fst g (colimit.ι D W)) := hk ▸ inferInstance
    .of_comp k (pullback.fst g (colimit.ι D W))
  have : Surjective k := by
    refine ⟨fun z ↦ ?_⟩
    let v := pullback.fst g (colimit.ι D W) z
    suffices hv : v ∈ W.val by
      let w : W.val.toScheme := ⟨v, hv⟩
      exact ⟨w, (pullback.fst g (colimit.ι D W)).injective
        (by rw [← Scheme.Hom.comp_apply, hk, Scheme.Opens.ι_apply])⟩
    obtain ⟨W', v', hv'⟩ : ∃ (W' : Subtype P) (v' : W'.val.toScheme), W'.val.ι v' = v :=
      ⟨(Scheme.openCoverOfIsBasis hP).idx v, (Scheme.openCoverOfIsBasis hP).covers v⟩
    have h : colimit.ι D W' (s W' v') = colimit.ι D W (pullback.snd g (colimit.ι D W) z) := by
      rw [← Scheme.Hom.comp_apply, ← hg, Scheme.Hom.comp_apply, hv', ← Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply, pullback.condition]
    obtain ⟨l, hl', hl, x, hx, -⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff D).mp h
    obtain ⟨x, rfl⟩ := (s l).surjective x
    exact ((ι_eq_of_map_apply_eq D s hs hl' hx).trans hv') ▸ leOfHom hl x.property
  have : IsIso k := (isIso_iff_isOpenImmersion_and_surjective k).2 ⟨‹_›, ‹_›⟩
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsUniversalHomeomorphism k,
    pullback.lift_snd]
  infer_instance

/-- **Gluing the targets of universal homeomorphisms.** Universal homeomorphisms `s W : W ⟶ D W`
over `Y`, for `W` in a basis of the topology of `V`, to schemes étale over `Y`, glue to a universal
homeomorphism from `V` to a scheme étale over `Y`. -/
theorem exists_isUniversalHomeomorphism_of_isBasis {Y : Scheme.{u}} (q : V ⟶ Y)
    (hP : Opens.IsBasis {W : V.Opens | P W})
    (hs : ∀ {W W' : Subtype P} (h : W ⟶ W'), s W ≫ D.map h = V.homOfLE (leOfHom h) ≫ s W')
    (d : D ⟶ (Functor.const _).obj Y) [∀ W, Etale (d.app W)]
    (hd : ∀ W, s W ≫ d.app W = W.val.ι ≫ q) :
    ∃ (U : Scheme.{u}) (u : U ⟶ Y) (g : V ⟶ U),
      Etale u ∧ IsUniversalHomeomorphism g ∧ g ≫ u = q := by
  have hD := isLocallyDirected_of_isBasis D s hP hs
  let 𝒰 := Scheme.openCoverOfIsBasis hP
  let 𝒱 : (colimit D).OpenCover := Scheme.IsLocallyDirected.openCover D
  have hc {W W' : Subtype P} (h : W ⟶ W') :
      V.homOfLE (leOfHom h) ≫ s W' ≫ colimit.ι D W' = s W ≫ colimit.ι D W := by
    rw [← reassoc_of% hs h, colimit.w]
  let g : V ⟶ colimit D := 𝒰.glueMorphismsOfLocallyDirected (fun W ↦ s W ≫ colimit.ι D W)
    fun {W W'} h ↦ by
      rw [Scheme.openCoverOfIsBasis_trans]
      exact hc h
  have hg (W : Subtype P) : W.val.ι ≫ g = s W ≫ colimit.ι D W :=
    𝒰.map_glueMorphismsOfLocallyDirected _ _ W
  refine ⟨colimit D, colimit.desc D ⟨Y, d⟩, g, ?_, ?_, ?_⟩
  · -- Instance search does not unify `@Etale` with the ring-map property defining it.
    have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
    refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) 𝒱).mpr fun W ↦ ?_
    have : 𝒱.f W ≫ colimit.desc D ⟨Y, d⟩ = d.app W := colimit.ι_desc _ _
    rw [this]
    exact ‹∀ W, Etale (d.app W)› W
  · refine IsZariskiLocalAtTarget.of_openCover (P := @IsUniversalHomeomorphism) 𝒱
      fun (W : Subtype P) ↦ ?_
    exact isUniversalHomeomorphism_pullback_snd_colimit_ι D s hP hs g hg W
  · have h (W : Subtype P) : W.val.ι ≫ g ≫ colimit.desc D ⟨Y, d⟩ = W.val.ι ≫ q := by
      rw [reassoc_of% hg W, colimit.ι_desc, hd W]
    exact 𝒰.hom_ext _ _ h

end Gluing

end TauCeti.AlgebraicGeometry
