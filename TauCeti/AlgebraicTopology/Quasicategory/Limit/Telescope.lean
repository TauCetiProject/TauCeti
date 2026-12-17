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
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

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

## Main definitions

* `SSet.coslice.restrictStage`: the restriction of cocones under `p` to a stage of `F`.
* `SSet.coslice.Telescope`: a mapping telescope of cocones under the stages.
* `SSet.coslice.Telescope.pointDiagram`: its diagram of cone points, indexed by the infinite spine.

## Main results

* `SSet.coslice.hom_ext_of_iSup_eq_top`, `SSet.coslice.exists_hom_of_iSup_eq_top`: cocones under
  `p` are the compatible families of cocones under the stages of an exhaustive filtration.
* `SSet.coslice.Telescope.exists_isColimit_iff`: when the cocones of a telescope are colimit
  cocones, `p` has a colimit exactly when the diagram of cone points has one.
* `SSet.coslice.Telescope.exists_of_isColimit`: colimit cocones under the stages extend to a
  telescope.
* `SSet.coslice.exists_isColimit_of_iSup_eq_top`: if every stage has a colimit and every diagram
  indexed by the infinite spine has a colimit, then `p` has a colimit.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.4.2.6.
-/

@[expose] public section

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

variable {F p}

/-- For an exhaustive filtration `F` of `K`, maps into the cocones under `p : K ⟶ X` are
determined by their restrictions to the stages. -/
lemma hom_ext_of_iSup_eq_top (hF : ⨆ n, F n = ⊤) {f g : A ⟶ coslice p}
    (h : ∀ n, f ≫ restrictStage F p n = g ≫ restrictStage F p n) : f = g := by
  apply hom_ext
  have hπ : f ≫ π p = g ≫ π p := by
    rw [← restrictStage_π F p 0, reassoc_of% (h 0)]
  let f' : K ⟶ slice (f ≫ π p) := slice.homEquiv.symm ⟨(homEquiv f).val, (comp_π f).symm⟩
  let g' : K ⟶ slice (f ≫ π p) :=
    slice.homEquiv.symm ⟨(homEquiv g).val, (comp_π g).symm.trans hπ.symm⟩
  have he : f' = g' := Subcomplex.hom_ext_of_iSup_eq_top hF fun n ↦ by
    apply slice.hom_ext
    simpa only [f', g', slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      homEquiv_comp_restrictStage_coe] using congrArg (fun φ ↦ (homEquiv φ).val) (h n)
  simpa only [f', g', Equiv.apply_symm_apply] using
    congrArg (fun φ ↦ (slice.homEquiv φ).val) he

/-- For an exhaustive filtration `F` of `K`, a sequence of maps into the cocones under the stages
of `p : K ⟶ X`, compatible under restriction, glues to a map into the cocones under `p`. -/
lemma exists_hom_of_iSup_eq_top (hF : ⨆ n, F n = ⊤) (φ : ∀ n, A ⟶ coslice ((F n).ι ≫ p))
    (hφ : ∀ n, φ (n + 1) ≫ restrictSucc F p n = φ n) :
    ∃ f : A ⟶ coslice p, ∀ n, f ≫ restrictStage F p n = φ n := by
  have ht (n : ℕ) : φ n ≫ π _ = φ 0 ≫ π _ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← hφ n, Category.assoc, restrictSucc_π]
  let g (n : ℕ) : (F n : SSet.{u}) ⟶ slice (φ 0 ≫ π _) :=
    slice.homEquiv.symm ⟨(homEquiv (φ n)).val, (comp_π (φ n)).symm.trans (ht n)⟩
  obtain ⟨G, hG⟩ := Subcomplex.exists_ι_comp_eq_of_iSup_eq_top hF g fun n ↦ by
    apply slice.hom_ext
    simp only [g, slice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← hφ n,
      homEquiv_comp_restrictSucc_coe]
  have hG' (n : ℕ) : join.map (F n).ι (𝟙 A) ≫ (slice.homEquiv G).val = (homEquiv (φ n)).val := by
    rw [← slice.homEquiv_comp_coe, hG, Equiv.apply_symm_apply]
  have hp : join.inl K A ≫ (slice.homEquiv G).val = p :=
    Subcomplex.hom_ext_of_iSup_eq_top hF fun n ↦ by
      rw [← join.inl_map_assoc _ (𝟙 A), hG', (homEquiv (φ n)).property]
  exact ⟨homEquiv.symm ⟨_, hp⟩, fun n ↦ hom_ext (by
    rw [homEquiv_comp_restrictStage_coe, Equiv.apply_symm_apply, hG'])⟩

/-! ### Cocones under diagrams indexed by the infinite spine -/

section infiniteSpine

variable {s : infiniteSpine.{u} ⟶ X} {d : ℕ → (join (Δ[0] : SSet.{u}) Δ[0] ⟶ X)}

/-- Maps into the cocones under a diagram indexed by the infinite spine are determined by their
restrictions to the edges. -/
lemma infiniteSpine_hom_ext (hd : ∀ n, infiniteSpine.edge n ≫ s ≫ 𝟙 X = d n)
    {f g : A ⟶ coslice s}
    (h : ∀ n, f ≫ map (infiniteSpine.edge n) (𝟙 X) (hd n) =
      g ≫ map (infiniteSpine.edge n) (𝟙 X) (hd n)) : f = g := by
  apply hom_ext
  have hπ : f ≫ π s = g ≫ π s := by
    have := h 0 =≫ π (d 0)
    simpa only [Category.assoc, map_π, Category.comp_id] using this
  let f' : infiniteSpine ⟶ slice (f ≫ π s) :=
    slice.homEquiv.symm ⟨(homEquiv f).val, (comp_π f).symm⟩
  let g' : infiniteSpine ⟶ slice (f ≫ π s) :=
    slice.homEquiv.symm ⟨(homEquiv g).val, (comp_π g).symm.trans hπ.symm⟩
  have he : f' = g' := infiniteSpine.hom_ext fun n ↦ by
    apply slice.hom_ext
    simpa only [f', g', slice.homEquiv_comp_coe, Equiv.apply_symm_apply, homEquiv_comp_map_coe,
      Category.comp_id] using congrArg (fun φ ↦ (homEquiv φ).val) (h n)
  simpa only [f', g', Equiv.apply_symm_apply] using
    congrArg (fun φ ↦ (slice.homEquiv φ).val) he

/-- Cocones under the edges of a diagram indexed by the infinite spine, which agree on the common
vertices of consecutive edges, glue to a cocone under the diagram. The agreement is stated through
the universal property of the cocones. -/
lemma exists_infiniteSpine_hom (hd : ∀ n, infiniteSpine.edge n ≫ s ≫ 𝟙 X = d n)
    (φ : ∀ n, A ⟶ coslice (d n))
    (hφ : ∀ n, join.map (join.inr _ _) (𝟙 A) ≫ (homEquiv (φ n)).val =
      join.map (join.inl _ _) (𝟙 A) ≫ (homEquiv (φ (n + 1))).val) :
    ∃ f : A ⟶ coslice s, ∀ n, f ≫ map (infiniteSpine.edge n) (𝟙 X) (hd n) = φ n := by
  have ht (n : ℕ) : φ n ≫ π _ = φ 0 ≫ π _ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, comp_π, comp_π]
      calc join.inr _ A ≫ (homEquiv (φ (n + 1))).val
          = join.inr _ A ≫ join.map (join.inl _ _) (𝟙 A) ≫ (homEquiv (φ (n + 1))).val := by
            rw [join.inr_map_assoc, Category.id_comp]
        _ = join.inr _ A ≫ (homEquiv (φ n)).val := by
            rw [← hφ, join.inr_map_assoc, Category.id_comp]
  let g (n : ℕ) : join (Δ[0] : SSet.{u}) Δ[0] ⟶ slice (φ 0 ≫ π _) :=
    slice.homEquiv.symm ⟨(homEquiv (φ n)).val, (comp_π (φ n)).symm.trans (ht n)⟩
  let G := infiniteSpine.desc g fun n ↦ by
    apply slice.hom_ext
    simp only [g, slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hφ]
  have hG (n : ℕ) : join.map (infiniteSpine.edge n) (𝟙 A) ≫ (slice.homEquiv G).val =
      (homEquiv (φ n)).val := by
    rw [← slice.homEquiv_comp_coe, infiniteSpine.edge_desc, Equiv.apply_symm_apply]
  have hp : join.inl _ A ≫ (slice.homEquiv G).val = s := infiniteSpine.hom_ext fun n ↦ by
    rw [← join.inl_map_assoc _ (𝟙 A), hG, (homEquiv (φ n)).property, ← hd n, Category.comp_id]
  exact ⟨homEquiv.symm ⟨_, hp⟩, fun n ↦ hom_ext (by
    rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id]
    exact hG n)⟩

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

/-- The *diagram of cone points* of a telescope, indexed by the infinite spine: the image in `X`
of its sequence of edges. -/
noncomputable def pointDiagram : infiniteSpine.{u} ⟶ X :=
  infiniteSpine.desc (fun n ↦ T.edge n ≫ π _) fun n ↦ by
    rw [reassoc_of% T.inr_edge n, restrictSucc_π]

/-- The `n`-th edge of the diagram of cone points is the image of the `n`-th edge of the
telescope. -/
lemma edge_pointDiagram (n : ℕ) :
    infiniteSpine.edge n ≫ T.pointDiagram ≫ 𝟙 X = T.edge n ≫ π ((F n).ι ≫ p) := by
  rw [Category.comp_id, pointDiagram, infiniteSpine.edge_desc]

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
  map (infiniteSpine.edge n) (𝟙 X) (T.edge_pointDiagram n)

/-- The images in `X` of the components of a compatible cocone glue to a cocone under the diagram of
cone points. -/
lemma exists_toCoslicePointDiagram :
    ∃ g : T.cocones ⟶ coslice T.pointDiagram,
      ∀ n, g ≫ T.restrictPoint n = T.toEdge n ≫ T.mapEdge n := by
  refine exists_infiniteSpine_hom T.edge_pointDiagram _ fun n ↦ ?_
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
    rwa [cocone, Equiv.symm_apply_apply] at h
  -- First lift the restrictions to the stages to cocones under the colimit cocones.
  have hf (n : ℕ) : ∃ f : Q ⟶ coslice (join.inl _ _ ≫ T.edge n),
      i ≫ f = a ≫ T.toEdge n ≫ T.restrictZero n ∧ f ≫ π _ = β ≫ restrictStage F p n := by
    have := hc' n i hi
    have hg' : g ≫ restrictStage F p n = T.toEdge n ≫ π (T.edge n) := hg n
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
    have h₁ := sq.fac_right =≫ pullback.fst _ _
    have h₂ := sq.fac_right =≫ pullback.snd _ _
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst] at h₁
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd] at h₂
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
    have h₁ := sq.fac_right =≫ pullback.fst _ _
    have h₂ := sq.fac_right =≫ pullback.snd _ _
    rw [Category.assoc, restrictionMap_fst, pullback.lift_fst] at h₁
    rw [Category.assoc, restrictionMap_snd, pullback.lift_snd] at h₂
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
              change (_ ≫ g) ≫ T.restrictPoint n = β ≫ T.restrictPoint n
              rw [Category.assoc, hg, mkHom_toEdge_assoc, (hσ n (fs n)).2.2.1] }⟩⟩

/-- **Colimits along a telescope** (HTT, Proposition 4.4.2.6). For an exhaustive filtration `F` of
the shape of a diagram `p` in a quasicategory and a telescope whose cocones are colimit cocones,
`p` has a colimit exactly when the diagram of cone points of the telescope has one. -/
theorem exists_isColimit_iff [Quasicategory X] (hF : ⨆ n, F n = ⊤)
    (hc : ∀ n, IsColimit _ (T.cocone n)) :
    (∃ c, IsColimit p c) ↔ ∃ c, IsColimit T.pointDiagram c := by
  obtain ⟨g₁, hg₁⟩ := exists_hom_of_iSup_eq_top hF T.toStage T.toStage_restrictSucc
  obtain ⟨g₂, hg₂⟩ := T.exists_toCoslicePointDiagram
  simpa only [isColimit_iff] using
    (exists_isInitialVertex_iff_of_rlp (T.rlp_of_restrictStage hF hc hg₁)).symm.trans
      (exists_isInitialVertex_iff_of_rlp (T.rlp_of_restrictPoint hg₂))

/-- Colimit cocones under the stages of `F` extend to a telescope: an edge from each colimit cocone
to the restriction of the next exists because the source is initial. -/
theorem exists_of_isColimit (c : ∀ n, (coslice ((F n).ι ≫ p)) _⦋0⦌)
    (hc : ∀ n, IsColimit _ (c n)) :
    ∃ T : Telescope F p, ∀ n, T.cocone n = c n := by
  have h (n : ℕ) : ∃ e : join (Δ[0] : SSet.{u}) Δ[0] ⟶ coslice ((F n).ι ≫ p),
      join.inl _ _ ≫ e = yonedaEquiv.symm (c n) ∧
        join.inr _ _ ≫ e = yonedaEquiv.symm (c (n + 1)) ≫ restrictSucc F p n := by
    have hπ := (isInitialVertex_iff_rlp_monomorphisms_π _).1 ((isColimit_iff _).1 (hc n))
    obtain ⟨z, hz⟩ := exists_app_eq_of_rlp hπ ((restrictSucc F p n).app _ (c (n + 1)))
    refine ⟨(homEquiv (yonedaEquiv.symm z)).val, (homEquiv _).property, ?_⟩
    rw [← comp_π, yonedaEquiv_symm_comp, hz, yonedaEquiv_symm_comp]
  choose e he₁ he₂ using h
  exact ⟨⟨e, fun n ↦ by rw [he₂, reassoc_of% (he₁ (n + 1))]⟩,
    fun n ↦ by rw [cocone, he₁, Equiv.apply_symm_apply]⟩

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

end SSet.coslice
