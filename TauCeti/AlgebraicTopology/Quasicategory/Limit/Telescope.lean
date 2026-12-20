/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Lift

/-!
# Colimits along an exhaustive filtration of the shape

Let `p : K ⟶ X` be a diagram in a quasicategory and let `F : ℕ →o K.Subcomplex` be an increasing
sequence of subcomplexes exhausting `K`, such as the skeleta of `K`. If the restriction of `p` to
each stage `F n` has a colimit cocone `c n`, these cocones form a *mapping telescope*: a sequence
of edges `c n ⟶ c (n + 1)|_{F n}` in the cocones under the stages
(`SSet.coslice.Telescope`). Their cone points form a diagram indexed by the infinite spine
(`SSet.coslice.Telescope.pointDiagram`), and `p` has a colimit exactly when this diagram does
(`SSet.coslice.Telescope.exists_isColimit_iff`).

The comparison goes through the simplicial set of *compatible cocones*
(`SSet.coslice.Telescope.cocones`): sequences of cocones under the edges of the telescope, glued
along their common restrictions. Both maps, to the cocones under `p` and to the cocones under the
diagram of cone points, are trivial fibrations. This is the mapping telescope step in the proof of
Lurie, *Higher Topos Theory*, Proposition 4.4.2.6, for a shape of unbounded dimension.

The same comparison decides preservation of colimits. A map `G : X ⟶ Y` of quasicategories carries
a telescope `T` for `p` to a telescope `T.map G` for `p ≫ G`, and the compatible cocones of `T` to
those of `T.map G`, compatibly with both trivial fibrations. So if the cocones of `T` are colimit
cocones and `G` sends them to colimit cocones, then `G` preserves the colimits of `p` exactly when
it preserves the colimits of the diagram of cone points
(`SSet.coslice.Telescope.forall_isColimit_map_iff`). This is the mapping telescope step of the
criterion for preservation of colimits, *Higher Topos Theory*, Proposition 4.4.2.7.

## Main definitions

* `SSet.coslice.restrictStage`: the restriction of cocones under `p` to a stage of `F`.
* `SSet.coslice.Telescope`: a mapping telescope of cocones under the stages.
* `SSet.coslice.Telescope.pointDiagram`: its diagram of cone points, indexed by the infinite spine.
* `SSet.coslice.Telescope.map`: the image of a telescope under a map of simplicial sets.

## Main results

* `SSet.coslice.hom_ext_of_iSup_eq_top`, `SSet.coslice.exists_hom_of_iSup_eq_top`: cocones under
  `p` are the compatible families of cocones under the stages of an exhaustive filtration.
* `SSet.coslice.Telescope.exists_isColimit_iff`: when the cocones of a telescope are colimit
  cocones, `p` has a colimit exactly when the diagram of cone points has one.
* `SSet.coslice.Telescope.exists_of_isColimit`: colimit cocones under the stages extend to a
  telescope.
* `SSet.coslice.exists_isColimit_of_iSup_eq_top`: if every stage has a colimit and every diagram
  indexed by the infinite spine has a colimit, then `p` has a colimit.
* `SSet.coslice.Telescope.forall_isColimit_map_iff`: a map that preserves the colimit cocones of a
  telescope preserves the colimits of `p` exactly when it preserves those of the diagram of cone
  points.
* `SSet.coslice.isColimit_map_of_iSup_eq_top`: if every stage has a colimit, a map that preserves
  the colimits of the stages and of all diagrams indexed by the infinite spine preserves the
  colimits of `p`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 4.4.2.6 and 4.4.2.7.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet.coslice

variable {K X A : SSet.{u}} (F : ℕ →o K.Subcomplex) (p : K ⟶ X)

/-! ### Cocones under the stages of a filtration -/

/-- Restriction of cocones under `p` to cocones under its restriction to the stage `F n`. -/
noncomputable def restrictStage (n : ℕ) : coslice p ⟶ coslice ((F n).ι ≫ p) :=
  map (F n).ι (𝟙 X) (by rw [Category.comp_id])

/-- Restriction of cocones under the stage `F (n + 1)` to cocones under the stage `F n`. -/
noncomputable def restrictSucc (n : ℕ) : coslice ((F (n + 1)).ι ≫ p) ⟶ coslice ((F n).ι ≫ p) :=
  map (Subcomplex.homOfLE (F.monotone n.le_succ)) (𝟙 X)
    (by rw [Category.comp_id, ← Category.assoc, Subcomplex.homOfLE_ι])

/-- Restriction to a stage leaves the cone point unchanged. -/
@[reassoc]
lemma restrictStage_π (n : ℕ) : restrictStage F p n ≫ π ((F n).ι ≫ p) = π p := by
  rw [restrictStage, map_π, Category.comp_id]

/-- Restriction to the previous stage leaves the cone point unchanged. -/
@[reassoc]
lemma restrictSucc_π (n : ℕ) :
    restrictSucc F p n ≫ π ((F n).ι ≫ p) = π ((F (n + 1)).ι ≫ p) := by
  rw [restrictSucc, map_π, Category.comp_id]

/-- Restricting to the stage `F (n + 1)` and then to `F n` is restricting to `F n`. -/
@[reassoc (attr := simp)]
lemma restrictStage_restrictSucc (n : ℕ) :
    restrictStage F p (n + 1) ≫ restrictSucc F p n = restrictStage F p n :=
  map_comp_map_eq _ _ (Subcomplex.homOfLE_ι _) (Category.comp_id _) _

/-- Under the universal property, restriction to a stage is restriction along its inclusion. -/
lemma homEquiv_comp_restrictStage_coe (f : A ⟶ coslice p) (n : ℕ) :
    (homEquiv (f ≫ restrictStage F p n)).val = join.map (F n).ι (𝟙 A) ≫ (homEquiv f).val := by
  rw [restrictStage, homEquiv_comp_map_coe, Category.comp_id]

/-- Under the universal property, restriction to the previous stage is restriction along the
inclusion of the stages. -/
lemma homEquiv_comp_restrictSucc_coe (n : ℕ) (f : A ⟶ coslice ((F (n + 1)).ι ≫ p)) :
    (homEquiv (f ≫ restrictSucc F p n)).val =
      join.map (Subcomplex.homOfLE (F.monotone n.le_succ)) (𝟙 A) ≫ (homEquiv f).val := by
  rw [restrictSucc, homEquiv_comp_map_coe, Category.comp_id]

section Map

variable {Y : SSet.{u}} (G : X ⟶ Y)

/-- Restricting cocones to a stage commutes with pushing them forward along a map `G`. -/
@[reassoc]
lemma restrictStage_map (n : ℕ) :
    restrictStage F p n ≫ coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc]) =
      coslice.map (𝟙 K) G (Category.id_comp _) ≫ restrictStage F (p ≫ G) n := by
  rw [restrictStage, restrictStage, coslice.map_comp, coslice.map_comp]
  exact map_eq_map (by simp) (by simp) _ _

/-- Restricting cocones to the previous stage commutes with pushing them forward along a map
`G`. -/
@[reassoc]
lemma restrictSucc_map (n : ℕ) :
    restrictSucc F p n ≫ coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc]) =
      coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc]) ≫
        restrictSucc F (p ≫ G) n := by
  rw [restrictSucc, restrictSucc, coslice.map_comp, coslice.map_comp]
  exact map_eq_map (by simp) (by simp) _ _

end Map

variable {F p}

/-- For an exhaustive filtration `F` of `K`, maps into the cocones under `p : K ⟶ X` are
determined by their restrictions to the stages. -/
lemma hom_ext_of_iSup_eq_top (hF : ⨆ n, F n = ⊤) {f g : A ⟶ coslice p}
    (h : ∀ n, f ≫ restrictStage F p n = g ≫ restrictStage F p n) : f = g :=
  hom_ext_of_restrict (fun n ↦ (F n).ι) (Subcomplex.hom_ext_of_iSup_eq_top hF) (fun _ ↦ rfl)
    (by rw [← restrictStage_π F p 0, reassoc_of% (h 0)]) fun n ↦ by
      simpa only [restrictStage] using h n

/-- For an exhaustive filtration `F` of `K`, a sequence of maps into the cocones under the stages
of `p : K ⟶ X`, compatible under restriction, glues to a map into the cocones under `p`. -/
lemma exists_hom_of_iSup_eq_top (hF : ⨆ n, F n = ⊤) (φ : ∀ n, A ⟶ coslice ((F n).ι ≫ p))
    (hφ : ∀ n, φ (n + 1) ≫ restrictSucc F p n = φ n) :
    ∃ f : A ⟶ coslice p, ∀ n, f ≫ restrictStage F p n = φ n := by
  have hc (n : ℕ) : φ n ≫ π _ = φ 0 ≫ π _ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← hφ n, Category.assoc, restrictSucc_π]
  -- The relations are the inclusions `F n ⊆ F (n + 1)`.
  obtain ⟨f, -, hf⟩ := exists_hom_of_restrict (fun n ↦ (F n).ι) (s := (· + 1)) (t := fun n ↦ n)
    (fun n ↦ Subcomplex.homOfLE (F.monotone n.le_succ)) (fun n ↦ 𝟙 (F n : SSet.{u}))
    (Subcomplex.hom_ext_of_iSup_eq_top hF)
    (fun g hg ↦ Subcomplex.exists_ι_comp_eq_of_iSup_eq_top hF g fun n ↦ (hg n).trans
      (Category.id_comp _)) (fun _ ↦ rfl) _ φ hc fun n ↦ by
        rw [← homEquiv_comp_restrictSucc_coe, hφ, join.map_id, Category.id_comp]
  exact ⟨f, fun n ↦ by simpa only [restrictStage] using hf n⟩

/-! ### Cocones under diagrams indexed by the infinite spine -/

section infiniteSpine

variable {s : infiniteSpine.{u} ⟶ X} {d : ℕ → (join (Δ[0] : SSet.{u}) Δ[0] ⟶ X)}

/-- Maps into the cocones under a diagram indexed by the infinite spine are determined by their
restrictions to the edges. -/
lemma infiniteSpine_hom_ext (hd : ∀ n, infiniteSpine.edge n ≫ s = d n) {f g : A ⟶ coslice s}
    (h : ∀ n, f ≫ map (q := d n) (infiniteSpine.edge n) (𝟙 X) (by rw [Category.comp_id, hd]) =
      g ≫ map (q := d n) (infiniteSpine.edge n) (𝟙 X) (by rw [Category.comp_id, hd])) :
    f = g :=
  hom_ext_of_restrict infiniteSpine.edge infiniteSpine.hom_ext hd
    (by simpa only [Category.assoc, map_π, Category.comp_id] using h 0 =≫ π (d 0)) h

/-- Cocones under the edges of a diagram indexed by the infinite spine, which agree on the common
vertices of consecutive edges, glue to a cocone under the diagram. The agreement is stated through
the universal property of the cocones. -/
lemma exists_infiniteSpine_hom (hd : ∀ n, infiniteSpine.edge n ≫ s = d n)
    (φ : ∀ n, A ⟶ coslice (d n))
    (hφ : ∀ n, join.map (join.inr _ _) (𝟙 A) ≫ (homEquiv (φ n)).val =
      join.map (join.inl _ _) (𝟙 A) ≫ (homEquiv (φ (n + 1))).val) :
    ∃ f : A ⟶ coslice s, ∀ n,
      f ≫ map (q := d n) (infiniteSpine.edge n) (𝟙 X) (by rw [Category.comp_id, hd]) = φ n := by
  have hc (n : ℕ) : φ n ≫ π _ = φ 0 ≫ π _ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, comp_π, comp_π]
      calc join.inr _ A ≫ (homEquiv (φ (n + 1))).val
          = join.inr _ A ≫ join.map (join.inl _ _) (𝟙 A) ≫ (homEquiv (φ (n + 1))).val := by
            rw [join.inr_map_assoc, Category.id_comp]
        _ = join.inr _ A ≫ (homEquiv (φ n)).val := by
            rw [← hφ, join.inr_map_assoc, Category.id_comp]
  -- The relations identify the target of each edge with the source of the next.
  obtain ⟨f, -, hf⟩ := exists_hom_of_restrict infiniteSpine.edge (s := fun n ↦ n) (t := (· + 1))
    (fun _ ↦ join.inr _ _) (fun _ ↦ join.inl _ _) infiniteSpine.hom_ext
    (fun g hg ↦ ⟨infiniteSpine.desc g hg, infiniteSpine.edge_desc g hg⟩) hd _ φ hc hφ
  exact ⟨f, hf⟩

end infiniteSpine

/-! ### Mapping telescopes of cocones -/

variable (F p) in
/-- A *mapping telescope* of cocones for an increasing sequence `F` of subcomplexes of the shape of
`p : K ⟶ X`: for each `n`, an edge in the cocones under the restriction of `p` to `F n`, from a
cocone `c n` to the restriction of the next cocone `c (n + 1)`. -/
structure Telescope where
  /-- The `n`-th edge of the telescope, from the cocone `c n` to the restriction of `c (n + 1)`. -/
  edge (n : ℕ) : join (Δ[0] : SSet.{u}) Δ[0] ⟶ coslice ((F n).ι ≫ p)
  /-- The target of the `n`-th edge is the restriction of the source of the next edge. -/
  inr_edge (n : ℕ) : join.inr _ _ ≫ edge n = join.inl _ _ ≫ edge (n + 1) ≫ restrictSucc F p n

namespace Telescope

variable (T : Telescope F p)

/-- The `n`-th cocone of a telescope, the source of its `n`-th edge. -/
noncomputable def cocone (n : ℕ) : (coslice ((F n).ι ≫ p)) _⦋0⦌ :=
  yonedaEquiv (join.inl _ _ ≫ T.edge n)

/-- The `n`-th cocone of a telescope is the source of its `n`-th edge. Not `@[simp]`: the left side
simplifies to `SSet.const (T.cocone n)` by `SSet.yonedaEquiv_symm_zero`. -/
lemma yonedaEquiv_symm_cocone (n : ℕ) : yonedaEquiv.symm (T.cocone n) = join.inl _ _ ≫ T.edge n :=
  yonedaEquiv.symm_apply_apply _

/-- The *diagram of cone points* of a telescope, indexed by the infinite spine: the image in `X`
of its sequence of edges. -/
noncomputable def pointDiagram : infiniteSpine.{u} ⟶ X :=
  infiniteSpine.desc (fun n ↦ T.edge n ≫ π _) fun n ↦ by
    rw [reassoc_of% T.inr_edge n, restrictSucc_π]

/-- The `n`-th edge of the diagram of cone points is the image of the `n`-th edge of the
telescope. -/
@[reassoc (attr := simp)]
lemma edge_pointDiagram (n : ℕ) :
    infiniteSpine.edge n ≫ T.pointDiagram = T.edge n ≫ π ((F n).ι ≫ p) := by
  rw [pointDiagram, infiniteSpine.edge_desc]

/-- Restriction of cocones under the `n`-th edge of a telescope to its source. -/
noncomputable def restrictZero (n : ℕ) :
    coslice (T.edge n) ⟶ coslice (join.inl _ _ ≫ T.edge n) :=
  map (join.inl _ _) (𝟙 _) (by rw [Category.comp_id])

/-- Restriction of cocones under the `n`-th edge of a telescope to its target. -/
noncomputable def restrictOne (n : ℕ) :
    coslice (T.edge n) ⟶ coslice (join.inl _ _ ≫ T.edge (n + 1) ≫ restrictSucc F p n) :=
  map (join.inr _ _) (𝟙 _) (by rw [Category.comp_id, T.inr_edge])

/-- Restriction of cocones under the source of the `(n + 1)`-st edge of a telescope, from the stage
`F (n + 1)` to the stage `F n`. -/
noncomputable def transport (n : ℕ) :
    coslice (join.inl _ _ ≫ T.edge (n + 1)) ⟶
      coslice (join.inl _ _ ≫ T.edge (n + 1) ≫ restrictSucc F p n) :=
  map (𝟙 _) (restrictSucc F p n) (by rw [Category.id_comp, Category.assoc])

/-- Restriction to the source of an edge leaves the cone point unchanged. -/
@[reassoc]
lemma restrictZero_π (n : ℕ) : T.restrictZero n ≫ π _ = π (T.edge n) := by
  rw [restrictZero, map_π, Category.comp_id]

/-- Restriction to the target of an edge leaves the cone point unchanged. -/
@[reassoc]
lemma restrictOne_π (n : ℕ) : T.restrictOne n ≫ π _ = π (T.edge n) := by
  rw [restrictOne, map_π, Category.comp_id]

/-- Restricting a cocone under the source of the next edge to the stage `F n` restricts its cone
point. -/
@[reassoc]
lemma transport_π (n : ℕ) :
    T.transport n ≫ π _ = π (join.inl _ _ ≫ T.edge (n + 1)) ≫ restrictSucc F p n := by
  rw [transport, map_π]

/-- The simplicial set of *compatible cocones* of a telescope: sequences of cocones under its
edges, such that the restriction of the `n`-th cocone to the target of its edge is the restriction
of the `(n + 1)`-st cocone to the source of its edge. -/
noncomputable abbrev cocones : SSet.{u} :=
  equalizer (Pi.lift fun n ↦ Pi.π (fun n ↦ coslice (T.edge n)) n ≫ T.restrictOne n)
    (Pi.lift fun n ↦ Pi.π (fun n ↦ coslice (T.edge n)) (n + 1) ≫
      T.restrictZero (n + 1) ≫ T.transport n)

/-- The `n`-th component of a compatible cocone, a cocone under the `n`-th edge. -/
noncomputable def toEdge (n : ℕ) : T.cocones ⟶ coslice (T.edge n) :=
  equalizer.ι _ _ ≫ Pi.π _ n

/-- Consecutive components of a compatible cocone agree on the common vertex of their edges. -/
@[reassoc]
lemma toEdge_restrictOne (n : ℕ) :
    T.toEdge n ≫ T.restrictOne n = T.toEdge (n + 1) ≫ T.restrictZero (n + 1) ≫ T.transport n := by
  have h := equalizer.condition
    (Pi.lift fun n ↦ Pi.π (fun n ↦ coslice (T.edge n)) n ≫ T.restrictOne n)
    (Pi.lift fun n ↦ Pi.π (fun n ↦ coslice (T.edge n)) (n + 1) ≫
      T.restrictZero (n + 1) ≫ T.transport n) =≫ Pi.π _ n
  rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π] at h
  simpa only [toEdge, Category.assoc] using h

/-- A map to the compatible cocones of a telescope, from its components. -/
noncomputable def mkHom (f : ∀ n, A ⟶ coslice (T.edge n))
    (hf : ∀ n, f n ≫ T.restrictOne n = f (n + 1) ≫ T.restrictZero (n + 1) ≫ T.transport n) :
    A ⟶ T.cocones :=
  equalizer.lift (Pi.lift f) (Pi.hom_ext _ _ fun n ↦ by simp [hf])

/-- The components of `SSet.coslice.Telescope.mkHom` are the given maps. -/
@[reassoc (attr := simp)]
lemma mkHom_toEdge (f : ∀ n, A ⟶ coslice (T.edge n)) (hf) (n : ℕ) :
    T.mkHom f hf ≫ T.toEdge n = f n := by
  rw [mkHom, toEdge, equalizer.lift_ι_assoc, Pi.lift_comp_π]

/-- Maps to the compatible cocones of a telescope are determined by their components. -/
lemma cocones_hom_ext {f g : A ⟶ T.cocones} (h : ∀ n, f ≫ T.toEdge n = g ≫ T.toEdge n) :
    f = g :=
  equalizer.hom_ext (Pi.hom_ext _ _ fun n ↦ by
    rw [Category.assoc, Category.assoc]
    exact h n)

/-- The cocone under the stage `F n` at the cone point of the `n`-th component of a compatible
cocone. -/
noncomputable def toStage (n : ℕ) : T.cocones ⟶ coslice ((F n).ι ≫ p) :=
  T.toEdge n ≫ π (T.edge n)

/-- The cone points of the components of a compatible cocone form a compatible sequence of
cocones under the stages. -/
@[reassoc (attr := simp)]
lemma toStage_restrictSucc (n : ℕ) : T.toStage (n + 1) ≫ restrictSucc F p n = T.toStage n := by
  rw [toStage, toStage, Category.assoc, ← T.restrictZero_π_assoc, ← transport_π,
    ← T.toEdge_restrictOne_assoc, restrictOne_π]

/-- The image in `X` of a cocone under the `n`-th edge of a telescope. -/
noncomputable def mapEdge (n : ℕ) : coslice (T.edge n) ⟶ coslice (T.edge n ≫ π _) :=
  map (𝟙 _) (π _) (Category.id_comp _)

/-- Restriction of cocones under the diagram of cone points to its `n`-th edge. -/
noncomputable def restrictPoint (n : ℕ) :
    coslice T.pointDiagram ⟶ coslice (T.edge n ≫ π ((F n).ι ≫ p)) :=
  map (infiniteSpine.edge n) (𝟙 X) (by rw [Category.comp_id, edge_pointDiagram])

/-- The images in `X` of the components of a compatible cocone glue to a cocone under the diagram of
cone points. -/
lemma exists_comp_restrictPoint_eq :
    ∃ g : T.cocones ⟶ coslice T.pointDiagram,
      ∀ n, g ≫ T.restrictPoint n = T.toEdge n ≫ T.mapEdge n := by
  refine (exists_infiniteSpine_hom T.edge_pointDiagram (fun n ↦ T.toEdge n ≫ T.mapEdge n)
    fun n ↦ ?_).imp fun g hg n ↦ by simpa only [restrictPoint] using hg n
  have h := congrArg (fun φ ↦ (homEquiv φ).val) (T.toEdge_restrictOne n)
  rw [restrictZero, transport, map_comp, restrictOne, homEquiv_comp_map_coe,
    homEquiv_comp_map_coe] at h
  simp only [Category.comp_id, Category.id_comp] at h
  simp only [mapEdge, homEquiv_comp_map_coe, join.map_id, Category.id_comp]
  rw [reassoc_of% h, restrictSucc_π]

/-- **Transfer of colimit cocones along a telescope.** For an exhaustive filtration `F` and a
telescope whose cocones are colimit cocones, any map from the compatible cocones to the cocones
under `p` whose restrictions to the stages are the cone points of the components is a trivial
fibration: it has the right lifting property with respect to all monomorphisms. -/
theorem rlp_of_restrictStage (hF : ⨆ n, F n = ⊤) (hc : ∀ n, IsColimit _ (T.cocone n))
    {g : T.cocones ⟶ coslice p} (hg : ∀ n, g ≫ restrictStage F p n = T.toStage n) :
    (monomorphisms SSet.{u}).rlp g := by
  intro P Q i hi
  refine ⟨fun {a β} S ↦ ?_⟩
  have hc' (n : ℕ) : (monomorphisms SSet.{u}).rlp (π (join.inl _ _ ≫ T.edge n)) := by
    have h := (isInitialVertex_iff_rlp_monomorphisms_π _).1 ((isColimit_iff _).1 (hc n))
    rwa [yonedaEquiv_symm_cocone] at h
  -- First lift the restrictions to the stages to cocones under the colimit cocones.
  have hf (n : ℕ) : ∃ f : Q ⟶ coslice (join.inl _ _ ≫ T.edge n),
      i ≫ f = a ≫ T.toEdge n ≫ T.restrictZero n ∧ f ≫ π _ = β ≫ restrictStage F p n := by
    have := hc' n i hi
    have hg' : g ≫ restrictStage F p n = T.toEdge n ≫ π (T.edge n) := by rw [hg, toStage]
    have sq : CommSq (a ≫ T.toEdge n ≫ T.restrictZero n) i (π _) (β ≫ restrictStage F p n) :=
      ⟨by rw [Category.assoc, Category.assoc, restrictZero_π, ← hg', reassoc_of% S.w]⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  choose f hf₁ hf₂ using hf
  -- Then fill the edges of the telescope, whose sources are colimit cocones.
  have hσ (n : ℕ) : ∃ σ : Q ⟶ coslice (T.edge n), i ≫ σ = a ≫ T.toEdge n ∧
      σ ≫ T.restrictZero n = f n ∧ σ ≫ T.restrictOne n = f (n + 1) ≫ T.transport n := by
    have : HasLiftingProperty i (pullback.lift (T.restrictZero n) (T.restrictOne n)
        (by rw [restrictZero_π, restrictOne_π])) :=
      rlp_lift_map_inl_map_inr (hc' n) (T.edge n) rfl (T.inr_edge n) i hi
    have sq : CommSq (a ≫ T.toEdge n) i
        (pullback.lift (T.restrictZero n) (T.restrictOne n) (by rw [restrictZero_π, restrictOne_π]))
        (pullback.lift (f n) (f (n + 1) ≫ T.transport n) (by
          rw [hf₂, Category.assoc, transport_π, reassoc_of% hf₂, restrictStage_restrictSucc])) :=
      ⟨pullback.hom_ext (by simpa using (hf₁ n).symm) (by
        simp only [Category.assoc, pullback.lift_snd]
        rw [T.toEdge_restrictOne, reassoc_of% hf₁])⟩
    obtain ⟨h₁, h₂⟩ := comp_eq_of_comp_eq_pullback_lift (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) sq.fac_right
    exact ⟨sq.lift, sq.fac_left, h₁, h₂⟩
  choose σ hσ₁ hσ₂ hσ₃ using hσ
  exact ⟨⟨{ l := T.mkHom σ fun n ↦ by rw [hσ₃, reassoc_of% hσ₂ (n + 1)]
            fac_left := T.cocones_hom_ext fun n ↦ by rw [Category.assoc, mkHom_toEdge, hσ₁]
            fac_right := hom_ext_of_iSup_eq_top hF fun n ↦ by
              rw [Category.assoc, hg, toStage, mkHom_toEdge_assoc, ← T.restrictZero_π,
                reassoc_of% hσ₂, hf₂] }⟩⟩

/-- The image in `X` of a cocone under the source of the `n`-th edge of a telescope. -/
private noncomputable abbrev mapVertex (n : ℕ) :
    coslice (join.inl _ _ ≫ T.edge n) ⟶ coslice (join.inl _ _ ≫ T.edge n ≫ π ((F n).ι ≫ p)) :=
  map (𝟙 _) (π _) (by rw [Category.id_comp, Category.assoc])

/-- Restriction of cocones under the image of the `n`-th edge of a telescope to its source. -/
private noncomputable abbrev pointZero (n : ℕ) :
    coslice (T.edge n ≫ π ((F n).ι ≫ p)) ⟶ coslice (join.inl _ _ ≫ T.edge n ≫ π _) :=
  map (join.inl _ _) (𝟙 X) (by rw [Category.comp_id])

/-- The inductive step of `SSet.coslice.Telescope.rlp_of_restrictPoint`: a lift at the source of
the `n`-th edge extends to a lift over the `n`-th edge, and to a lift at the source of the next
edge. -/
private lemma exists_lift_succ [Quasicategory X] {P Q : SSet.{u}} {i : P ⟶ Q}
    (hi : monomorphisms SSet.{u} i) {a : P ⟶ T.cocones} {β : Q ⟶ coslice T.pointDiagram}
    {g : T.cocones ⟶ coslice T.pointDiagram} (S : a ≫ g = i ≫ β)
    (hg : ∀ n, g ≫ T.restrictPoint n = T.toEdge n ≫ T.mapEdge n) (n : ℕ)
    (f : Q ⟶ coslice (join.inl _ _ ≫ T.edge n)) (hf₁ : i ≫ f = a ≫ T.toEdge n ≫ T.restrictZero n)
    (hf₂ : f ≫ T.mapVertex n = β ≫ T.restrictPoint n ≫ T.pointZero n) :
    ∃ (σ : Q ⟶ coslice (T.edge n)) (f' : Q ⟶ coslice (join.inl _ _ ≫ T.edge (n + 1))),
      (i ≫ σ = a ≫ T.toEdge n ∧ σ ≫ T.restrictZero n = f ∧
        σ ≫ T.mapEdge n = β ≫ T.restrictPoint n ∧ σ ≫ T.restrictOne n = f' ≫ T.transport n) ∧
      i ≫ f' = a ≫ T.toEdge (n + 1) ≫ T.restrictZero (n + 1) ∧
      f' ≫ T.mapVertex (n + 1) = β ≫ T.restrictPoint (n + 1) ≫ T.pointZero (n + 1) := by
  -- Extend `f` over the `n`-th edge: its source is a left anodyne extension.
  obtain ⟨σ, hσ₁, hσ₂, hσ₃⟩ : ∃ σ : Q ⟶ coslice (T.edge n), i ≫ σ = a ≫ T.toEdge n ∧
      σ ≫ T.restrictZero n = f ∧ σ ≫ T.mapEdge n = β ≫ T.restrictPoint n := by
    have : HasLiftingProperty i (restrictionMap (join.inl _ _) (π ((F n).ι ≫ p)) (T.edge n)) :=
      rlp_restrictionMap_of_anodyneExtensions
        (leftAnodyneExtensions_le_anodyneExtensions _ (join.leftAnodyneExtensions_inl _)) _ _ i hi
    have sq : CommSq (a ≫ T.toEdge n) i (restrictionMap (join.inl _ _) (π _) (T.edge n))
        (pullback.lift f (β ≫ T.restrictPoint n) (by rw [Category.assoc]; exact hf₂)) :=
      ⟨pullback.hom_ext (by
        simp only [Category.assoc, restrictionMap_fst, pullback.lift_fst]
        exact hf₁.symm) (by
        simp only [Category.assoc, restrictionMap_snd, pullback.lift_snd]
        exact (a ≫= hg n).symm.trans (by rw [reassoc_of% S]))⟩
    obtain ⟨h₁, h₂⟩ := comp_eq_of_comp_eq_pullback_lift (restrictionMap_fst _ _ _)
      (restrictionMap_snd _ _ _) sq.fac_right
    exact ⟨sq.lift, sq.fac_left, h₁, h₂⟩
  -- Then lift the restriction of the target to the stage `F n` along the left fibration of
  -- restriction of cocones from `F (n + 1)` to `F n`.
  obtain ⟨f', hf'₁, hf'₂⟩ : ∃ f' : Q ⟶ coslice (join.inl _ _ ≫ T.edge (n + 1)),
      i ≫ f' = a ≫ T.toEdge (n + 1) ≫ T.restrictZero (n + 1) ∧
        f' ≫ T.transport n = σ ≫ T.restrictOne n := by
    have : LeftFibration (restrictSucc F p n) :=
      coslice.leftFibration_map _ (Subcomplex.homOfLE (F.monotone n.le_succ))
    have : HasLiftingProperty i (T.transport n) :=
      rlp_map_of_leftFibration (restrictSucc F p n) _ _ i hi
    have sq : CommSq (a ≫ T.toEdge (n + 1) ≫ T.restrictZero (n + 1)) i (T.transport n)
        (σ ≫ T.restrictOne n) :=
      ⟨by rw [Category.assoc, Category.assoc, ← T.toEdge_restrictOne, reassoc_of% hσ₁]⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨σ, f', ⟨hσ₁, hσ₂, hσ₃, hf'₂.symm⟩, hf'₁, hom_ext ?_⟩
  have e₁ := congrArg (fun φ ↦ (homEquiv φ).val) hf'₂
  have e₂ := congrArg (fun φ ↦ (homEquiv φ).val) hσ₃
  simp only [transport, restrictOne, mapEdge, restrictPoint, homEquiv_comp_map_coe, join.map_id,
    Category.id_comp, Category.comp_id] at e₁ e₂
  simp only [mapVertex, restrictPoint, pointZero, map_comp, homEquiv_comp_map_coe, join.map_id,
    Category.id_comp, Category.comp_id]
  rw [← restrictSucc_π F p n, reassoc_of% e₁, e₂, ← join.map_comp_assoc, Category.comp_id,
    infiniteSpine.inr_edge]

/-- **Transfer of cocones to the diagram of cone points.** For `p` with values in a quasicategory,
any map from the compatible cocones of a telescope to the cocones under its diagram of cone points
whose restrictions to the edges are the images of the components is a trivial fibration: it has the
right lifting property with respect to all monomorphisms. -/
theorem rlp_of_restrictPoint [Quasicategory X] {g : T.cocones ⟶ coslice T.pointDiagram}
    (hg : ∀ n, g ≫ T.restrictPoint n = T.toEdge n ≫ T.mapEdge n) :
    (monomorphisms SSet.{u}).rlp g := by
  intro P Q i hi
  refine ⟨fun {a β} S ↦ ?_⟩
  let Good (n : ℕ) (f : Q ⟶ coslice (join.inl _ _ ≫ T.edge n)) : Prop :=
    i ≫ f = a ≫ T.toEdge n ≫ T.restrictZero n ∧
      f ≫ T.mapVertex n = β ≫ T.restrictPoint n ≫ T.pointZero n
  -- The lift at the source of the first edge, along the left fibration of the cone points.
  have h₀ : ∃ f, Good 0 f := by
    have : HasLiftingProperty i (T.mapVertex 0) :=
      rlp_map_of_leftFibration (π ((F 0).ι ≫ p)) _ _ i hi
    have sq : CommSq (a ≫ T.toEdge 0 ≫ T.restrictZero 0) i (T.mapVertex 0)
        (β ≫ T.restrictPoint 0 ≫ T.pointZero 0) := ⟨by
      have e : T.restrictZero 0 ≫ T.mapVertex 0 = T.mapEdge 0 ≫ T.pointZero 0 := by
        rw [restrictZero, mapVertex, mapEdge, pointZero, map_comp, map_comp]
        exact map_eq_map (by simp) (by simp) _ _
      rw [Category.assoc, Category.assoc, e, ← reassoc_of% (hg 0), reassoc_of% S.w]⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  choose σ f' hσ hf' using fun n (f : {f // Good n f}) ↦
    T.exists_lift_succ hi S.w hg n f.val f.property.1 f.property.2
  let fs : ∀ n, {f // Good n f} := fun n ↦ Nat.rec ⟨h₀.choose, h₀.choose_spec⟩
    (fun n f ↦ ⟨f' n f, hf' n f⟩) n
  exact ⟨⟨{ l := T.mkHom (fun n ↦ σ n (fs n)) fun n ↦ by
              rw [(hσ n (fs n)).2.2.2, reassoc_of% (hσ (n + 1) (fs (n + 1))).2.1]
            fac_left := T.cocones_hom_ext fun n ↦ by
              rw [Category.assoc, mkHom_toEdge, (hσ n (fs n)).1]
            fac_right := infiniteSpine_hom_ext T.edge_pointDiagram fun n ↦ by
              have h₁ := hg n
              have h₂ := (hσ n (fs n)).2.2.1
              rw [restrictPoint] at h₁ h₂
              rw [Category.assoc, h₁, mkHom_toEdge_assoc, h₂] }⟩⟩

/-- **Colimits along a telescope** (HTT, Proposition 4.4.2.6). For an exhaustive filtration `F` of
the shape of a diagram `p` in a quasicategory and a telescope whose cocones are colimit cocones,
`p` has a colimit exactly when the diagram of cone points of the telescope has one. -/
theorem exists_isColimit_iff [Quasicategory X] (hF : ⨆ n, F n = ⊤)
    (hc : ∀ n, IsColimit _ (T.cocone n)) :
    (∃ c, IsColimit p c) ↔ ∃ c, IsColimit T.pointDiagram c := by
  obtain ⟨g₁, hg₁⟩ := exists_hom_of_iSup_eq_top hF T.toStage T.toStage_restrictSucc
  obtain ⟨g₂, hg₂⟩ := T.exists_comp_restrictPoint_eq
  simpa only [isColimit_iff] using
    (exists_isInitialVertex_iff_of_rlp (T.rlp_of_restrictStage hF hc hg₁)).symm.trans
      (exists_isInitialVertex_iff_of_rlp (T.rlp_of_restrictPoint hg₂))

/-- Colimit cocones `c n` under the stages of `F` are the cocones of some telescope. -/
theorem exists_of_isColimit (c : ∀ n, (coslice ((F n).ι ≫ p)) _⦋0⦌)
    (hc : ∀ n, IsColimit _ (c n)) :
    ∃ T : Telescope F p, ∀ n, T.cocone n = c n := by
  have h (n : ℕ) : ∃ e : join (Δ[0] : SSet.{u}) Δ[0] ⟶ coslice ((F n).ι ≫ p),
      join.inl _ _ ≫ e = yonedaEquiv.symm (c n) ∧
        join.inr _ _ ≫ e = yonedaEquiv.symm (c (n + 1)) ≫ restrictSucc F p n := by
    -- The edge from the colimit cocone `c n` exists because `c n` is an initial vertex.
    have hπ := (isInitialVertex_iff_rlp_monomorphisms_π _).1 ((isColimit_iff _).1 (hc n))
    obtain ⟨z, hz⟩ := exists_app_eq_of_rlp hπ ((restrictSucc F p n).app _ (c (n + 1)))
    refine ⟨(homEquiv (yonedaEquiv.symm z)).val, (homEquiv _).property, ?_⟩
    rw [← comp_π, yonedaEquiv_symm_comp, hz, yonedaEquiv_symm_comp]
  choose e he₁ he₂ using h
  exact ⟨⟨e, fun n ↦ by rw [he₂, reassoc_of% (he₁ (n + 1))]⟩,
    fun n ↦ yonedaEquiv.symm.injective (by rw [yonedaEquiv_symm_cocone, he₁])⟩

/-! ### Pushing a telescope forward along a map -/

section Map

variable {Y : SSet.{u}} (G : X ⟶ Y)

/-- The image of a telescope for `p` under a map `G`, a telescope for `p ≫ G`: its edges are the
images of the edges of `T` under pushing cocones forward along `G`. -/
noncomputable def map : Telescope F (p ≫ G) where
  edge n := T.edge n ≫ coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc])
  inr_edge n := by
    rw [reassoc_of% T.inr_edge n]
    simp only [Category.assoc, restrictSucc_map]

/-- The edges of the image of a telescope are the images of its edges. -/
@[simp]
lemma map_edge (n : ℕ) :
    (T.map G).edge n = T.edge n ≫ coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc]) :=
  (rfl)

/-- The cocones of the image of a telescope are the images of its cocones. -/
@[simp]
lemma map_cocone (n : ℕ) :
    (T.map G).cocone n =
      (coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc])).app _ (T.cocone n) := by
  simp only [cocone, map_edge, ← yonedaEquiv_comp, Category.assoc]

/-- The diagram of cone points of the image of a telescope is the image of its diagram of cone
points. -/
@[simp]
lemma map_pointDiagram : (T.map G).pointDiagram = T.pointDiagram ≫ G :=
  infiniteSpine.hom_ext fun n ↦ by
    rw [edge_pointDiagram, edge_pointDiagram_assoc, map_edge, Category.assoc, map_π]

/-- The images in `Y` of the edges of the image of a telescope are the images of the images in `X`
of its edges. -/
private lemma map_edge_π (n : ℕ) :
    (T.map G).edge n ≫ π ((F n).ι ≫ p ≫ G) = T.edge n ≫ π ((F n).ι ≫ p) ≫ G := by
  rw [map_edge, Category.assoc, map_π]

/-- The map of cocones under the `n`-th edge of a telescope induced by pushing cocones forward
along `G`. -/
private noncomputable abbrev mapEdgeCocones (n : ℕ) :
    coslice (T.edge n) ⟶ coslice ((T.map G).edge n) :=
  coslice.map (𝟙 _) (coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc]))
    (by rw [Category.id_comp, map_edge])

private lemma mapEdgeCocones_restrictOne (n : ℕ) :
    T.mapEdgeCocones G n ≫ (T.map G).restrictOne n =
      T.restrictOne n ≫ coslice.map (𝟙 _)
        (coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc]))
        (by simp only [Category.id_comp, map_edge, Category.assoc, restrictSucc_map]) := by
  rw [restrictOne, restrictOne, coslice.map_comp, coslice.map_comp]
  exact map_eq_map (by simp) (by simp) _ _

private lemma mapEdgeCocones_restrictZero_transport (n : ℕ) :
    T.mapEdgeCocones G (n + 1) ≫ (T.map G).restrictZero (n + 1) ≫ (T.map G).transport n =
      T.restrictZero (n + 1) ≫ T.transport n ≫ coslice.map (𝟙 _)
        (coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc]))
        (by simp only [Category.id_comp, map_edge, Category.assoc, restrictSucc_map]) := by
  simp only [restrictZero, transport, coslice.map_comp]
  exact map_eq_map (by simp) (by simp [restrictSucc_map]) _ _

/-- Pushing compatible cocones of a telescope forward along `G`, to compatible cocones of its
image. -/
noncomputable def mapCocones : T.cocones ⟶ (T.map G).cocones :=
  (T.map G).mkHom (fun n ↦ T.toEdge n ≫ T.mapEdgeCocones G n) fun n ↦ by
    simp only [Category.assoc]
    rw [mapEdgeCocones_restrictOne, T.toEdge_restrictOne_assoc,
      mapEdgeCocones_restrictZero_transport]

/-- The components of the image of a compatible cocone are the images of its components. -/
@[reassoc (attr := simp)]
lemma mapCocones_toEdge (n : ℕ) :
    T.mapCocones G ≫ (T.map G).toEdge n =
      T.toEdge n ≫ coslice.map (𝟙 _) (coslice.map (𝟙 _) G
        (by rw [Category.id_comp, Category.assoc])) (by rw [Category.id_comp, map_edge]) :=
  mkHom_toEdge _ _ _ _

/-- Pushing compatible cocones forward commutes with any comparisons with the cocones under `p` and
under `p ≫ G` that restrict to the cone points of the components. -/
private lemma mapCocones_comp_of_restrictStage (hF : ⨆ n, F n = ⊤) {g : T.cocones ⟶ coslice p}
    (hg : ∀ n, g ≫ restrictStage F p n = T.toStage n) {g' : (T.map G).cocones ⟶ coslice (p ≫ G)}
    (hg' : ∀ n, g' ≫ restrictStage F (p ≫ G) n = (T.map G).toStage n) :
    T.mapCocones G ≫ g' = g ≫ coslice.map (𝟙 K) G (Category.id_comp _) :=
  hom_ext_of_iSup_eq_top hF fun n ↦ by
    rw [Category.assoc, hg', Category.assoc, ← restrictStage_map, reassoc_of% (hg n), toStage,
      toStage, mapCocones_toEdge_assoc, map_π, Category.assoc]

/-- Pushing compatible cocones forward commutes with any comparisons with the cocones under the
diagrams of cone points that restrict to the images of the components. -/
private lemma mapCocones_comp_of_restrictPoint {g : T.cocones ⟶ coslice T.pointDiagram}
    (hg : ∀ n, g ≫ T.restrictPoint n = T.toEdge n ≫ T.mapEdge n)
    {g' : (T.map G).cocones ⟶ coslice (T.map G).pointDiagram}
    (hg' : ∀ n, g' ≫ (T.map G).restrictPoint n = (T.map G).toEdge n ≫ (T.map G).mapEdge n) :
    T.mapCocones G ≫ g' ≫ coslice.map (𝟙 _) (𝟙 Y)
        (by rw [Category.id_comp, Category.comp_id, map_pointDiagram]) =
      g ≫ coslice.map (𝟙 _) G (Category.id_comp _) := by
  have hd (n : ℕ) : infiniteSpine.edge n ≫ T.pointDiagram ≫ G = (T.map G).edge n ≫ π _ := by
    rw [← map_pointDiagram, edge_pointDiagram]
  refine infiniteSpine_hom_ext hd fun n ↦ ?_
  have e₁ : coslice.map (𝟙 _) (𝟙 Y)
      (by rw [Category.id_comp, Category.comp_id, map_pointDiagram]) ≫
      coslice.map (infiniteSpine.edge n) (𝟙 Y) (by rw [Category.comp_id, hd]) =
        (T.map G).restrictPoint n := by
    rw [restrictPoint, coslice.map_comp]
    exact map_eq_map (by simp) (by simp) _ _
  have e₂ : coslice.map (𝟙 _) G (Category.id_comp _) ≫
      coslice.map (infiniteSpine.edge n) (𝟙 Y) (by rw [Category.comp_id, hd]) =
        T.restrictPoint n ≫ coslice.map (𝟙 _) G
          (by rw [Category.id_comp, map_edge_π, Category.assoc]) := by
    rw [restrictPoint, coslice.map_comp, coslice.map_comp]
    exact map_eq_map (by simp) (by simp) _ _
  have e₃ : T.mapEdgeCocones G n ≫ (T.map G).mapEdge n =
      T.mapEdge n ≫ coslice.map (𝟙 _) G
        (by rw [Category.id_comp, map_edge_π, Category.assoc]) := by
    rw [mapEdge, mapEdge, coslice.map_comp, coslice.map_comp]
    exact map_eq_map (by simp) (map_π _ _ _) _ _
  simp only [Category.assoc]
  rw [e₁, hg', mapCocones_toEdge_assoc, e₂, reassoc_of% (hg n)]
  exact congrArg (T.toEdge n ≫ ·) e₃

/-- **Preservation of colimits along a telescope** (HTT, Proposition 4.4.2.7). Let `F` be an
exhaustive filtration of the shape of a diagram `p` in a quasicategory, `T` a telescope for `p`
whose cocones are colimit cocones, and `G` a map of quasicategories that sends these cocones to
colimit cocones. Then `G` preserves the colimits of `p` exactly when it preserves the colimits of
the diagram of cone points of `T`. -/
theorem forall_isColimit_map_iff [Quasicategory X] [Quasicategory Y] (hF : ⨆ n, F n = ⊤)
    (hc : ∀ n, IsColimit _ (T.cocone n))
    (hGc : ∀ n, IsColimit ((F n).ι ≫ p ≫ G)
      ((coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc])).app _ (T.cocone n))) :
    (∀ c, IsColimit p c → IsColimit (p ≫ G) ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ c)) ↔
      ∀ d, IsColimit T.pointDiagram d →
        IsColimit (T.pointDiagram ≫ G) ((coslice.map (𝟙 _) G (Category.id_comp _)).app _ d) := by
  obtain ⟨g₁, hg₁⟩ := exists_hom_of_iSup_eq_top hF T.toStage T.toStage_restrictSucc
  obtain ⟨g₂, hg₂⟩ := T.exists_comp_restrictPoint_eq
  obtain ⟨g₁', hg₁'⟩ :=
    exists_hom_of_iSup_eq_top hF (T.map G).toStage (T.map G).toStage_restrictSucc
  obtain ⟨g₂', hg₂'⟩ := (T.map G).exists_comp_restrictPoint_eq
  have hGc' (n : ℕ) : IsColimit _ ((T.map G).cocone n) := by
    rw [map_cocone]
    exact hGc n
  simp only [isColimit_iff]
  refine forall_isInitialVertex_app_iff_of_rlp (T.rlp_of_restrictStage hF hc hg₁)
    (T.rlp_of_restrictPoint hg₂) ((T.map G).rlp_of_restrictStage hF hGc' hg₁') ?_
    (T.mapCocones_comp_of_restrictStage G hF hg₁ hg₁').symm
    (T.mapCocones_comp_of_restrictPoint G hg₂ hg₂').symm
  exact (cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ _).2
    ((T.map G).rlp_of_restrictPoint hg₂')

end Map

end Telescope

/-- **Colimits along an exhaustive filtration** (HTT, Proposition 4.4.2.6). Let `F` be an
increasing sequence of subcomplexes exhausting the shape of a diagram `p` in a quasicategory. If
the restriction of `p` to every stage has a colimit, and every diagram indexed by the infinite spine
has a colimit, then `p` has a colimit. -/
theorem exists_isColimit_of_iSup_eq_top [Quasicategory X] (hF : ⨆ n, F n = ⊤)
    (hc : ∀ n, ∃ c, IsColimit ((F n).ι ≫ p) c)
    (hs : ∀ s : infiniteSpine.{u} ⟶ X, ∃ c, IsColimit s c) :
    ∃ c, IsColimit p c := by
  choose c hc using hc
  obtain ⟨T, hT⟩ := Telescope.exists_of_isColimit c hc
  exact (T.exists_isColimit_iff hF fun n ↦ (hT n).symm ▸ hc n).2 (hs _)

/-- **Preservation of colimits along an exhaustive filtration** (HTT, Proposition 4.4.2.7). Let
`F` be an increasing sequence of subcomplexes exhausting the shape of a diagram `p` in a
quasicategory `X`, whose restrictions to the stages have colimits, and let `G : X ⟶ Y` be a map of
quasicategories that preserves the colimits of these restrictions and of all diagrams indexed by
the infinite spine. Then `G` preserves the colimits of `p`. -/
theorem isColimit_map_of_iSup_eq_top {Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (G : X ⟶ Y) (hF : ⨆ n, F n = ⊤) (hc : ∀ n, ∃ c, IsColimit ((F n).ι ≫ p) c)
    (hGc : ∀ n c, IsColimit ((F n).ι ≫ p) c → IsColimit ((F n).ι ≫ p ≫ G)
      ((coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc])).app _ c))
    (hGs : ∀ (s : infiniteSpine.{u} ⟶ X) d, IsColimit s d →
      IsColimit (s ≫ G) ((coslice.map (𝟙 _) G (Category.id_comp _)).app _ d))
    {c : (coslice p) _⦋0⦌} (hpc : IsColimit p c) :
    IsColimit (p ≫ G) ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ c) := by
  choose c' hc' using hc
  obtain ⟨T, hT⟩ := Telescope.exists_of_isColimit c' hc'
  have hTc (n : ℕ) : IsColimit _ (T.cocone n) := (hT n).symm ▸ hc' n
  exact (T.forall_isColimit_map_iff G hF hTc fun n ↦ hGc n _ (hTc n)).2 (hGs _) c hpc

end SSet.coslice
