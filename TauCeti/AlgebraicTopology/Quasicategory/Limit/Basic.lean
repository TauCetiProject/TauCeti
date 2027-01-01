/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension

/-!
# Limits and colimits in simplicial sets

Let `p : K ⟶ C` be a diagram in a simplicial set `C`, typically a quasicategory. The cones over
`p` are the vertices of the slice `C_{/p}` (`SSet.slice`), that is, the maps `Δ[0] ⋆ K ⟶ C`
extending `p`, and the edges of `C_{/p}` are the morphisms of cones. Following Joyal and Lurie, a
cone is a *limit cone* (`SSet.slice.IsLimit`) if it is a terminal vertex of `C_{/p}`. Dually, the
cocones under `p` are the vertices of the coslice `C_{p/}` (`SSet.coslice`), the maps
`K ⋆ Δ[0] ⟶ C` extending `p`, and a cocone is a *colimit cocone* (`SSet.coslice.IsColimit`) if
it is an initial vertex of `C_{p/}`.

Limit cones are unique up to equivalence: every cone has a morphism to a limit cone
(`SSet.slice.IsLimit.nonempty_edge`), and every morphism between limit cones is an equivalence of
`C_{/p}` (`SSet.slice.IsLimit.isEquivalence`), and dually for colimit cocones. Colimits in `C` are
limits in the opposite simplicial set `Cᵒᵖ` (`SSet.coslice.isColimit_iff_isLimit_op`), since the
coslice `C_{p/}` is the opposite of the slice `Cᵒᵖ_{/pᵒᵖ}`; hence a diagram has a colimit cocone
exactly when its opposite has a limit cone (`SSet.coslice.exists_isColimit_iff_exists_isLimit_op`),
and a cocone pushed forward along a map is a colimit cocone exactly when the opposite cone pushed
forward along the opposite map is a limit cone (`SSet.coslice.isColimit_map_iff_isLimit_op`).
Having a limit cone or a colimit cocone is invariant under isomorphisms of diagrams
(`SSet.slice.exists_isLimit_iff_of_isIso`, `SSet.coslice.exists_isColimit_iff_of_isIso`), and
pushing cones forward commutes with restricting them along an isomorphism of indexing simplicial
sets (`SSet.slice.isLimit_map_map_iff`). For the empty diagram, the slice and
the coslice are `C` itself, so that its limits are the terminal vertices of `C`
(`SSet.slice.isLimit_iff_isTerminalVertex_π`) and its colimits the initial vertices
(`SSet.coslice.isColimit_iff_isInitialVertex_π`). In the nerve of a category these are the
terminal and the initial objects (`SSet.slice.isLimit_iff_nonempty_isTerminal`,
`SSet.coslice.isColimit_iff_nonempty_isInitial`). In the nerve of a preorder, a cocone under any
diagram is a colimit cocone exactly when its cone point is a least upper bound of the vertices of
the diagram (`SSet.coslice.isColimit_iff_isLUB`), through the identification of the coslice with
the nerve of the upper bounds (`CategoryTheory.nerve.upperBoundsCosliceIso`). Hence a cocone pushed
forward along a map `g` to the nerve of a preorder is a colimit cocone exactly when `g` sends its
cone point to a least upper bound of the images of the vertices of the diagram
(`SSet.coslice.isColimit_map_iff_isLUB`). Limit cones and
colimit cocones are invariant under isomorphisms of diagrams
(`SSet.slice.isLimit_map_iff_of_isIso`, `SSet.coslice.isColimit_map_iff_of_isIso`). In a
terminal simplicial set, such as `Δ[0]`, every cone is a limit cone and every cocone a colimit
cocone (`SSet.slice.isLimit_of_isTerminal`, `SSet.coslice.isColimit_of_isTerminal`).
A cone whose cone point and diagram vertices are all terminal is a limit cone, and a cocone whose
cone point and diagram vertices are all initial is a colimit cocone
(`SSet.slice.isLimit_of_forall_isTerminalVertex`,
`SSet.coslice.isColimit_of_forall_isInitialVertex`). Hence a constant map at a terminal vertex
sends every cone to a limit cone, and one at an initial vertex sends every cocone to a colimit
cocone, for any shape and any simplicial sets
(`SSet.slice.isLimit_map_const_of_isTerminalVertex`,
`SSet.coslice.isColimit_map_const_of_isInitialVertex`).
A cocone is a colimit cocone exactly when restricting cocones along its base `K ⟶ K ⋆ Δ[0]` is a
trivial fibration (`SSet.coslice.isColimit_iff_rlp_map_inl`), and dually a cone is a limit cone
exactly when restricting cones along its base `K ⟶ Δ[0] ⋆ K` is a trivial fibration
(`SSet.slice.isLimit_iff_rlp_map_inr`). In a quasicategory, restricting cocones along the apex
`Δ[0] ⟶ K ⋆ Δ[0]` is always a trivial fibration (`SSet.coslice.rlp_map_inr_stdSimplex_zero`).
Maps into the cocones under `p` are determined by their cone point and their restrictions along a
family of maps `L i ⟶ K` along which maps out of `K` are determined
(`SSet.coslice.hom_ext_of_restrict`), and cocones under the restrictions with a common cone point,
compatible along relations between the `L i`, glue to cocones under `p` whenever the corresponding
maps out of the `L i` glue (`SSet.coslice.exists_hom_of_restrict`). The summands of a coproduct and
the stages of an exhaustive filtration are such families.

## References

* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002), §4.
* J. Lurie, *Higher Topos Theory*, Definition 1.2.13.4 and §1.2.12.
* Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VIII.4,
  setup before Theorem VIII.4.1, pp. 290–291, for exact functors.
* `SSet.exists_lift_pre_boundary_of_isTerminalVertex` in `Quasicategory/PointwiseZero`
  for relative extension and `SSet.isTerminalVertex_iff_rlp_monomorphisms_π` in
  `Quasicategory/TerminalVertex` for gluing along the union of two joins.

AI assistance: OpenAI Codex, Claude.
-/

public section

universe v u u'

open CategoryTheory Limits Opposite Simplicial

namespace SSet

variable {K C : SSet.{u}} (p : K ⟶ C)

namespace slice

/-- A cone `c` over a diagram `p : K ⟶ C`, that is a vertex of the slice `C_{/p}`, is a *limit
cone* if it is a terminal vertex of `C_{/p}`. -/
def IsLimit (c : (slice p) _⦋0⦌) : Prop :=
  (slice p).IsTerminalVertex c

variable {p}

lemma isLimit_iff (c : (slice p) _⦋0⦌) : IsLimit p c ↔ (slice p).IsTerminalVertex c :=
  Iff.rfl

namespace IsLimit

variable {c c' : (slice p) _⦋0⦌}

/-- Every cone has a morphism to a limit cone. -/
lemma nonempty_edge (hc : IsLimit p c) (d : (slice p) _⦋0⦌) : Nonempty ((slice p).Edge d c) :=
  IsTerminalVertex.nonempty_edge hc d

/-- Every morphism between limit cones is an equivalence. Thus limit cones are unique up to
equivalence. -/
lemma isEquivalence (hc : IsLimit p c) (hc' : IsLimit p c') (e : (slice p).Edge c c') :
    e.IsEquivalence :=
  let ⟨I⟩ := IsTerminalVertex.nonempty_invStruct hc hc' e
  I.isEquivalence

/-- Being a limit cone only depends on the underlying map `Δ[0] ⋆ K ⟶ C` of a cone. -/
lemma of_val_eq {q : K ⟶ C} {d : (slice q) _⦋0⦌} (hc : IsLimit p c)
    (h : (objEquiv c).val = (objEquiv d).val) : IsLimit q d := by
  obtain rfl : p = q := by rw [← (objEquiv c).property, h, (objEquiv d).property]
  rwa [← objEquiv.injective (Subtype.ext h)]

/-- A cone mapping to a limit cone is itself a limit cone if and only if the map on cone points is
an equivalence. -/
lemma isLimit_iff_isEquivalence_map_π [Quasicategory C]
    (hc : IsLimit p c) (e : Edge c' c) :
    IsLimit p c' ↔ (e.map (π p)).IsEquivalence := by
  rw [Edge.isEquivalence_map_iff_of_rightFibration]
  exact ⟨fun hd ↦ hd.isEquivalence hc e, fun he ↦
    (isLimit_iff _).2 ((isTerminalVertex_iff_of_isEquivalence e he).2 ((isLimit_iff _).1 hc))⟩

end IsLimit

/-- Two cones with the same underlying map `Δ[0] ⋆ K ⟶ C` are limit cones simultaneously. -/
lemma isLimit_iff_of_val_eq {q : K ⟶ C} {c : (slice p) _⦋0⦌} {d : (slice q) _⦋0⦌}
    (h : (objEquiv c).val = (objEquiv d).val) : IsLimit p c ↔ IsLimit q d :=
  ⟨fun hc ↦ hc.of_val_eq h, fun hd ↦ hd.of_val_eq h.symm⟩

variable (p) in
/-- The limit cones of the empty diagram are the terminal vertices: when `K` is empty, a cone over
`p` is a limit cone exactly when its cone point is a terminal vertex of `C`. -/
lemma isLimit_iff_isTerminalVertex_π (hK : ¬ K.Nonempty) (c : (slice p) _⦋0⦌) :
    IsLimit p c ↔ C.IsTerminalVertex ((π p).app _ c) :=
  have := isIso_π p hK
  (isTerminalVertex_iff_of_iso (asIso (π p)) c).symm

/-- The empty diagram has a limit exactly when the target has a terminal vertex. -/
theorem exists_isLimit_iff_exists_isTerminalVertex (p : K ⟶ C) (hK : ¬ K.Nonempty) :
    (∃ c, IsLimit p c) ↔ ∃ x, C.IsTerminalVertex x := by
  have := isIso_π p hK
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isLimit_iff_isTerminalVertex_π p hK c).1 hc⟩
  · rintro ⟨x, hx⟩
    refine ⟨(inv (π p)).app _ x, (isLimit_iff_isTerminalVertex_π p hK _).2 ?_⟩
    simpa using hx

/-- In the nerve of a category `D`, the limit cones of the empty diagram are the cones whose cone
point is a terminal object of `D`. -/
lemma isLimit_iff_nonempty_isTerminal {D : Type u'} [Category.{v} D] {L : SSet.{max u' v}}
    (q : L ⟶ nerve D) (hL : ¬ L.Nonempty) (c : (slice q) _⦋0⦌) :
    IsLimit q c ↔ Nonempty (IsTerminal (nerveEquiv ((π q).app _ c))) := by
  rw [isLimit_iff_isTerminalVertex_π q hL]
  generalize (π q).app _ c = v
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  rw [nerve.isTerminalVertex_iff, Equiv.apply_symm_apply]

/-- Limit cones are invariant under isomorphisms of diagrams: pushing cones forward along
isomorphisms `i` and `g` preserves and reflects limit cones. -/
lemma isLimit_map_iff_of_isIso {L D : SSet.{u}} {q : L ⟶ D} (i : L ⟶ K) [IsIso i] (g : C ⟶ D)
    [IsIso g] (h : i ≫ p ≫ g = q) (c : (slice p) _⦋0⦌) :
    IsLimit q ((map i g h).app _ c) ↔ IsLimit p c :=
  isTerminalVertex_iff_of_iso (asIso (map i g h)) c

variable (p) in
/-- In a terminal simplicial set, such as `Δ[0]`, every cone is a limit cone. -/
lemma isLimit_of_isTerminal (hC : IsTerminal C) (c : (slice p) _⦋0⦌) : IsLimit p c :=
  isTerminalVertex_of_isTerminal (isTerminal p hC) c

/-- Having a limit cone is invariant under isomorphisms of diagrams: if `q` is obtained from `p` by
precomposing and postcomposing with isomorphisms `i` and `g`, then `q` has a limit cone exactly
when `p` has one. -/
lemma exists_isLimit_iff_of_isIso {L D : SSet.{u}} {q : L ⟶ D} (i : L ⟶ K) [IsIso i] (g : C ⟶ D)
    [IsIso g] (h : i ≫ p ≫ g = q) : (∃ c, IsLimit q c) ↔ ∃ c, IsLimit p c :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨(asIso (map i g h)).inv.app _ c,
      (isTerminalVertex_iff_of_iso (asIso (map i g h)).symm c).2 hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨(map i g h).app _ c, (isTerminalVertex_iff_of_iso (asIso (map i g h)) c).2 hc⟩⟩

/-- Pushing cones forward along `g` commutes with restricting them along an isomorphism `i` of
indexing simplicial sets. Hence a cone pushed forward along `g` is a limit cone exactly when its
restriction along `i` is. -/
lemma isLimit_map_map_iff {L D : SSet.{u}} {q : K ⟶ D} {p' : L ⟶ C} {q' : L ⟶ D} (i : L ⟶ K)
    [IsIso i] (g : C ⟶ D) (hp : i ≫ p ≫ 𝟙 C = p') (h : 𝟙 K ≫ p ≫ g = q)
    (h' : 𝟙 L ≫ p' ≫ g = q') (c : (slice p) _⦋0⦌) :
    IsLimit q' ((map (𝟙 L) g h').app _ ((map i (𝟙 C) hp).app _ c)) ↔
      IsLimit q ((map (𝟙 K) g h).app _ c) := by
  have hq : i ≫ q ≫ 𝟙 D = q' := by simp [← h, ← h', ← hp]
  have e : map i (𝟙 C) hp ≫ map (𝟙 L) g h' = map (𝟙 K) g h ≫ map i (𝟙 D) hq := by simp
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, e, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  exact isTerminalVertex_iff_of_iso (asIso (map i (𝟙 D) hq)) _

section RLP

open MorphismProperty

variable {X Y : SSet.{u}}

/-- The lifting property of a slice map is invariant under equality of its two diagrams. -/
lemma rlp_map_iff_of_eq {Z D : SSet.{u}} {p p' : Y ⟶ X} {q q' : Z ⟶ D} (i : Z ⟶ Y)
    (g : X ⟶ D) (hp : p = p') (h : i ≫ p ≫ g = q) (h' : i ≫ p' ≫ g = q') :
    (monomorphisms SSet.{u}).rlp (map i g h) ↔ (monomorphisms SSet.{u}).rlp (map i g h') := by
  subst p' q q'
  rfl

/-- A cone is a limit exactly when restricting cones along its base is a trivial fibration. -/
lemma isLimit_iff_rlp_map_inr {p : Y ⟶ X} (c : (slice p) _⦋0⦌) :
    IsLimit p c ↔
    (monomorphisms SSet.{u}).rlp
      (map (p := (objEquiv c).val) (q := p) (join.inr Δ[0] Y) (𝟙 X)
        (by rw [Category.comp_id, (objEquiv c).property])) := by
  rw [isLimit_iff, isTerminalVertex_iff_rlp_monomorphisms_π,
    ← iteratedIso_hom_map_inr, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]
  exact rlp_map_iff_of_eq _ _ (congrArg Subtype.val (objEquiv_apply c).symm) _ _

end RLP

/-- A vertex of a join `S ⋆ T` is a vertex of `S` or a vertex of `T`. -/
private lemma exists_inl_or_exists_inr {S T : SSet.{u}} (w : (join S T) _⦋0⦌) :
    (∃ x, (join.inl S T).app _ x = w) ∨ ∃ y, (join.inr S T).app _ y = w := by
  have h : w ∈ (joinFiber (join.π S T) 0).obj _ ∨ w ∈ (joinFiber (join.π S T) 1).obj _ := by
    simp only [mem_joinFiber_iff]
    obtain h | h := eq_or_ne ((join.π S T).app _ w 0) 0
    · exact .inl fun j ↦ by rwa [Fin.eq_zero j]
    · exact .inr fun j ↦ by rw [Fin.eq_zero j, Fin.eq_one_of_ne_zero _ h]
  simpa only [← join.range_inl, ← join.range_inr, Subfunctor.range_obj, Set.mem_range] using h

/-- A map on `A ⋆ T ∪ S ⋆ B` extends to `S ⋆ T` if it takes a terminal vertex at each vertex of
the right factor `T` of `A ⋆ T`. -/
private lemma exists_extension_unionJoin {S T X : SSet.{u}} (A : S.Subcomplex) (B : T.Subcomplex)
    (f : (Subcomplex.unionJoin A B : SSet.{u}) ⟶ X)
    (hf : ∀ w : T _⦋0⦌, X.IsTerminalVertex
      (f.app _ ((Subcomplex.unionJoin.ι₁ A B).app _ ((join.inr (A : SSet.{u}) T).app _ w)))) :
    ∃ g : join S T ⟶ X, (Subcomplex.unionJoin A B).ι ≫ g = f := by
  refine exists_extension_of_boundary_at_vertex (Subcomplex.unionJoin A B).ι f Fin.last
    X.IsTerminalVertex (fun _ σ h ↦ (isTerminalVertex_iff_last_vertex _).1 h σ rfl) fun d z ↦ ?_
  have hz : z.simplex ∉ (Subcomplex.unionJoin A B).obj _ := by
    simpa only [← Subfunctor.range_obj, Subfunctor.range_ι] using z.notMem
  -- A simplex outside the union does not lie in `S`, so its last vertex lies in `T`.
  have hy : (join.π S T).app _ z.simplex (Fin.last d) = 1 := by
    refine Fin.eq_one_of_ne_zero _ fun h ↦ hz ?_
    have hl : z.simplex ∈ (Subcomplex.range (join.inl S T)).obj _ := by
      rw [join.range_inl, mem_joinFiber_iff]
      exact fun l ↦ Fin.le_zero_iff.1 (h ▸ stdSimplex.monotone_apply _ (Fin.le_last l))
    obtain ⟨w, hw⟩ := hl
    refine Subcomplex.range_join_map_id_ι_le_unionJoin A B _ ⟨(join.inl S B).app _ w, ?_⟩
    rw [← NatTrans.comp_app_apply, join.inl_map, Category.id_comp, hw]
  have hv : (join S T).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ (Fin.last d)).op z.simplex ∈
      (Subcomplex.range (join.inr S T)).obj _ := by
    rw [join.range_inr, mem_joinFiber_iff, NatTrans.naturality_apply]
    intro j
    rw [stdSimplex.map_apply]
    exact hy
  obtain ⟨w, hw⟩ := hv
  refine ⟨(Subcomplex.unionJoin.ι₁ A B).app _ ((join.inr A T).app _ w), ?_, hf w⟩
  rw [← hw, ← NatTrans.comp_app_apply, Subcomplex.unionJoin.ι₁_ι]
  rw [← NatTrans.comp_app_apply, join.inr_map, Category.id_comp]

/-- For a subcomplex `A` of `S` and a monomorphism `i : R ⟶ T`, two maps `a : A ⋆ T ⟶ X` and
`b : S ⋆ R ⟶ X` that agree on `A ⋆ R` have a common extension to `S ⋆ T`, if `a` takes a terminal
vertex at each vertex of `T`. -/
private lemma exists_extension_join {R S T X : SSet.{u}} (A : S.Subcomplex) (i : R ⟶ T) [Mono i]
    (a : join (A : SSet.{u}) T ⟶ X) (b : join S R ⟶ X)
    (hab : join.map (𝟙 _) i ≫ a = join.map A.ι (𝟙 _) ≫ b)
    (ha : ∀ w : T _⦋0⦌, X.IsTerminalVertex (a.app _ ((join.inr (A : SSet.{u}) T).app _ w))) :
    ∃ g : join S T ⟶ X, join.map A.ι (𝟙 _) ≫ g = a ∧ join.map (𝟙 _) i ≫ g = b := by
  -- Replace `R` by its image `B` in `T`, and glue `a` and `b` over `A ⋆ T ∪ S ⋆ B`.
  let B := Subcomplex.range i
  let t := Subcomplex.toRange i
  have ht : t ≫ B.ι = i := Subcomplex.toRange_ι i
  have hab' : join.map (𝟙 _) B.ι ≫ a = join.map A.ι (𝟙 _) ≫ join.map (𝟙 _) (inv t) ≫ b := by
    rw [join.map_id_comp_id_map_assoc, ← hab, ← join.map_comp_assoc, Category.id_comp,
      (IsIso.inv_comp_eq t).2 ht.symm]
  let po := Subcomplex.unionJoin.isPushout A B
  obtain ⟨g, hg⟩ := exists_extension_unionJoin A B (po.desc a _ hab') fun w ↦ by
    rw [← NatTrans.comp_app_apply, po.inl_desc]
    exact ha w
  refine ⟨g, ?_, ?_⟩
  · rw [← Subcomplex.unionJoin.ι₁_ι A B, Category.assoc, hg, po.inl_desc]
  · have hB : join.map (𝟙 _) B.ι ≫ g = join.map (𝟙 _) (inv t) ≫ b := by
      rw [← Subcomplex.unionJoin.ι₂_ι A B, Category.assoc, hg, po.inr_desc]
    have h := congrArg (join.map (𝟙 S) t ≫ ·) hB
    simpa only [← join.map_comp_assoc, Category.comp_id, ht, IsIso.hom_inv_id, join.map_id,
      Category.id_comp] using h

/-- If the cone point and the vertices of the diagram are terminal, then the map `Δ[0] ⋆ K ⟶ C`
of a cone takes a terminal vertex at every vertex. -/
private lemma isTerminalVertex_objEquiv_app (c : (slice p) _⦋0⦌)
    (hc : C.IsTerminalVertex ((π p).app _ c))
    (hp : ∀ k : K _⦋0⦌, C.IsTerminalVertex (p.app _ k)) (w : (join Δ[0] K) _⦋0⦌) :
    C.IsTerminalVertex ((objEquiv c).val.app _ w) := by
  obtain ⟨u, rfl⟩ | ⟨k, rfl⟩ := exists_inl_or_exists_inr w
  · -- `Δ[0]` has only one vertex, so `u` is the cone point.
    rw [π_app, yonedaEquiv_comp] at hc
    have hu : u = yonedaEquiv (𝟙 _) := stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    rwa [hu, ← yonedaEquiv_comp, Category.id_comp]
  · rw [← NatTrans.comp_app_apply, (objEquiv c).property]
    exact hp k

/-- A cone all of whose vertices are terminal is a limit cone: it suffices that the cone point
and each vertex of the diagram are terminal. -/
theorem isLimit_of_forall_isTerminalVertex (c : (slice p) _⦋0⦌)
    (hc : C.IsTerminalVertex ((π p).app _ c))
    (hp : ∀ k : K _⦋0⦌, C.IsTerminalVertex (p.app _ k)) : IsLimit p c := by
  rw [isLimit_iff_rlp_map_inr]
  intro A B j hj
  have : Mono j := (MorphismProperty.monomorphisms.iff j).1 hj
  refine hasLiftingProperty_of_forall_cell j _ fun n _ ↦ ⟨fun {a b} sq ↦ ?_⟩
  -- Glue the maps on `∂Δ[n] ⋆ (Δ[0] ⋆ K)` and `Δ[n] ⋆ K` that correspond to `a` and `b`.
  have hab : join.map (𝟙 _) (join.inr Δ[0] K) ≫ (homEquiv a).val =
      join.map ∂Δ[n].ι (𝟙 _) ≫ (homEquiv b).val := by
    rw [← homEquiv_comp_coe, ← sq.w, homEquiv_comp_map_coe, Category.comp_id]
  obtain ⟨g, h₁, h₂⟩ := exists_extension_join ∂Δ[n] (join.inr Δ[0] K) _ _ hab fun w ↦ by
    rw [← NatTrans.comp_app_apply, (homEquiv a).property]
    exact isTerminalVertex_objEquiv_app c hc hp w
  -- The glued map corresponds to the lift, and its two restrictions are the two triangles.
  refine ⟨⟨homEquiv.symm ⟨g, (join.inr_comp_eq_of_map_id_comp_eq h₁).trans
    (homEquiv a).property⟩, hom_ext ?_, hom_ext ?_⟩⟩
  · rw [homEquiv_comp_coe, Equiv.apply_symm_apply, h₁]
  · rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id, h₂]

variable {D : SSet.{u}} {x : D _⦋0⦌}

/-- For a terminal vertex `x`, the constant map at `x` carries any cone over `p` to a
limit cone. -/
theorem isLimit_map_const_of_isTerminalVertex (hx : D.IsTerminalVertex x)
    (c : (slice p) _⦋0⦌) :
    IsLimit (p ≫ const x) ((map (𝟙 K) (const x) (Category.id_comp _)).app _ c) := by
  refine isLimit_of_forall_isTerminalVertex _ ?_ fun _ ↦ by
    simpa [SimplexCategory.const_eq_id] using hx
  have h : (objEquiv ((map (𝟙 K) (const x) (Category.id_comp _)).app _ c)).val = const x := by
    rw [objEquiv_map_app_coe, comp_const, comp_const]
  rw [π_app, h, comp_const, yonedaEquiv_const]
  exact hx

end slice

namespace coslice

/-- A cocone `c` under a diagram `p : K ⟶ C`, that is a vertex of the coslice `C_{p/}`, is a
*colimit cocone* if it is an initial vertex of `C_{p/}`. -/
def IsColimit (c : (coslice p) _⦋0⦌) : Prop :=
  (coslice p).IsInitialVertex c

variable {p}

lemma isColimit_iff (c : (coslice p) _⦋0⦌) : IsColimit p c ↔ (coslice p).IsInitialVertex c :=
  Iff.rfl

/-- Colimit cocones under `p` are the limit cones over the opposite diagram `pᵒᵖ` in the
opposite simplicial set `Cᵒᵖ`, under the identification of `C_{p/}` with `(Cᵒᵖ_{/pᵒᵖ})ᵒᵖ`. -/
lemma isColimit_iff_isLimit_op (c : (coslice p) _⦋0⦌) :
    IsColimit p c ↔ slice.IsLimit (opFunctor.map p)
      ((slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ c)) := by
  have h := isInitialVertex_op_iff
    ((slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ c))
  rw [Equiv.symm_apply_apply] at h
  rw [isColimit_iff, ← isInitialVertex_iff_of_iso (opSliceIso p), h, slice.isLimit_iff]

namespace IsColimit

variable {c c' : (coslice p) _⦋0⦌}

/-- Every cocone has a morphism from a colimit cocone. -/
lemma nonempty_edge (hc : IsColimit p c) (d : (coslice p) _⦋0⦌) :
    Nonempty ((coslice p).Edge c d) :=
  IsInitialVertex.nonempty_edge hc d

/-- Every morphism between colimit cocones is an equivalence. Thus colimit cocones are unique up
to equivalence. -/
lemma isEquivalence (hc : IsColimit p c) (hc' : IsColimit p c') (e : (coslice p).Edge c c') :
    e.IsEquivalence :=
  let ⟨I⟩ := IsInitialVertex.nonempty_invStruct hc hc' e
  I.isEquivalence

/-- Being a colimit cocone only depends on the underlying map `K ⋆ Δ[0] ⟶ C` of a cocone. -/
lemma of_val_eq {q : K ⟶ C} {d : (coslice q) _⦋0⦌} (hc : IsColimit p c)
    (h : (objEquiv c).val = (objEquiv d).val) : IsColimit q d := by
  obtain rfl : p = q := by rw [← (objEquiv c).property, h, (objEquiv d).property]
  rwa [← objEquiv.injective (Subtype.ext h)]

/-- A cocone receiving a comparison from a colimit is itself a colimit if and only if the
map on cone points is an equivalence. -/
lemma isColimit_iff_isEquivalence_map_π [Quasicategory C]
    (hc : IsColimit p c) (e : Edge c c') :
    IsColimit p c' ↔ (e.map (π p)).IsEquivalence := by
  rw [Edge.isEquivalence_map_iff_of_leftFibration]
  exact ⟨fun hd ↦ hc.isEquivalence hd e,
    fun he ↦ (isColimit_iff _).2 (he.isInitialVertex_iff.1 ((isColimit_iff _).1 hc))⟩

end IsColimit

/-- Two cocones with the same underlying map `K ⋆ Δ[0] ⟶ C` are colimit cocones simultaneously. -/
lemma isColimit_iff_of_val_eq {q : K ⟶ C} {c : (coslice p) _⦋0⦌} {d : (coslice q) _⦋0⦌}
    (h : (objEquiv c).val = (objEquiv d).val) : IsColimit p c ↔ IsColimit q d :=
  ⟨fun hc ↦ hc.of_val_eq h, fun hd ↦ hd.of_val_eq h.symm⟩

variable (p) in
/-- The colimit cocones of the empty diagram are the initial vertices: when `K` is empty, a cocone
under `p` is a colimit cocone exactly when its cone point is an initial vertex of `C`. -/
lemma isColimit_iff_isInitialVertex_π (hK : ¬ K.Nonempty) (c : (coslice p) _⦋0⦌) :
    IsColimit p c ↔ C.IsInitialVertex ((π p).app _ c) :=
  have := isIso_π p hK
  (isInitialVertex_iff_of_iso (asIso (π p)) c).symm

/-- The empty diagram has a colimit exactly when the target has an initial vertex. -/
theorem exists_isColimit_iff_exists_isInitialVertex (p : K ⟶ C) (hK : ¬ K.Nonempty) :
    (∃ c, IsColimit p c) ↔ ∃ x, C.IsInitialVertex x := by
  have := isIso_π p hK
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (isColimit_iff_isInitialVertex_π p hK c).1 hc⟩
  · rintro ⟨x, hx⟩
    refine ⟨(inv (π p)).app _ x, (isColimit_iff_isInitialVertex_π p hK _).2 ?_⟩
    simpa using hx

/-- In the nerve of a category `D`, the colimit cocones of the empty diagram are the cocones whose
cone point is an initial object of `D`. -/
lemma isColimit_iff_nonempty_isInitial {D : Type u'} [Category.{v} D] {L : SSet.{max u' v}}
    (q : L ⟶ nerve D) (hL : ¬ L.Nonempty) (c : (coslice q) _⦋0⦌) :
    IsColimit q c ↔ Nonempty (IsInitial (nerveEquiv ((π q).app _ c))) := by
  rw [isColimit_iff_isInitialVertex_π q hL]
  generalize (π q).app _ c = v
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  rw [nerve.isInitialVertex_iff, Equiv.apply_symm_apply]

/-- Colimit cocones are invariant under isomorphisms of diagrams: restricting cocones along an
isomorphism `i` and pushing them forward along an isomorphism `g` preserves and reflects colimit
cocones. -/
lemma isColimit_map_iff_of_isIso {L D : SSet.{u}} {q : L ⟶ D} (i : L ⟶ K) [IsIso i] (g : C ⟶ D)
    [IsIso g] (h : i ≫ p ≫ g = q) (c : (coslice p) _⦋0⦌) :
    IsColimit q ((map i g h).app _ c) ↔ IsColimit p c :=
  isInitialVertex_iff_of_iso (asIso (map i g h)) c

/-- In the nerve of a preorder `P`, a cocone under a diagram `q` is a colimit cocone exactly when
its cone point is a least upper bound of the vertices of `q`. -/
lemma isColimit_iff_isLUB {P : Type u} [Preorder P] (q : K ⟶ nerve P) (c : (coslice q) _⦋0⦌) :
    IsColimit q c ↔ IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (q.app _ k))
      (nerveEquiv ((π q).app _ c)) := by
  -- Pass to the nerve of the upper bounds of the vertices of `q`, where the cocone is its cone
  -- point, and an initial vertex is an initial object, that is a least element.
  rw [isColimit_iff, ← isInitialVertex_iff_of_iso (nerve.upperBoundsCosliceIso q).symm,
    Iso.symm_hom, ← nerveEquiv.symm_apply_apply ((nerve.upperBoundsCosliceIso q).inv.app _ c),
    nerve.isInitialVertex_iff, ← nerve.nerveEquiv_upperBoundsCosliceIso_inv_app_coe]
  generalize nerveEquiv ((nerve.upperBoundsCosliceIso q).inv.app _ c) = b
  exact ⟨fun ⟨hb⟩ ↦ ⟨b.property, fun x hx ↦ (hb.to ⟨x, hx⟩).le⟩, fun hb ↦
    ⟨IsInitial.ofUniqueHom (fun y ↦ homOfLE (hb.2 y.property)) fun _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- Restricting a cocone `c` under `p` along a map `i` and pushing it forward along a map `g` to the
nerve of a preorder gives a colimit cocone exactly when `g` sends the cone point of `c` to a least
upper bound of its values on the vertices of the restricted diagram. -/
lemma isColimit_map_iff_isLUB {L : SSet.{u}} {P : Type u} [Preorder P] {q : L ⟶ nerve P}
    (i : L ⟶ K) (g : C ⟶ nerve P) (h : i ≫ p ≫ g = q) (c : (coslice p) _⦋0⦌) :
    IsColimit q ((map i g h).app _ c) ↔
      IsLUB (Set.range fun l : L _⦋0⦌ ↦ nerveEquiv (g.app _ (p.app _ (i.app _ l))))
        (nerveEquiv (g.app _ ((π p).app _ c))) := by
  have hπ := ConcreteCategory.congr_hom (congr_app (map_π i g h) (op ⦋0⦌)) c
  simp only [comp_app, ConcreteCategory.comp_apply] at hπ
  subst h
  rw [isColimit_iff_isLUB, hπ]
  simp only [comp_app, ConcreteCategory.comp_apply]

/-- A diagram `q` in the nerve of a preorder has a colimit cocone exactly when its vertices have a
least upper bound. -/
lemma exists_isColimit_iff_exists_isLUB {P : Type u} [Preorder P] (q : K ⟶ nerve P) :
    (∃ c, IsColimit q c) ↔ ∃ b, IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (q.app _ k)) b := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨_, (isColimit_iff_isLUB q c).1 hc⟩, fun ⟨b, hb⟩ ↦
    ⟨(nerve.upperBoundsCosliceIso q).hom.app (op ⦋0⦌) (nerveEquiv.symm ⟨b, hb.1⟩), ?_⟩⟩
  -- The cocone given by the upper bound `b` has cone point `b`.
  have h := nerve.nerveEquiv_yonedaEquiv_inr_comp_objEquiv_upperBoundsCosliceIso_hom_app_coe q
    (nerveEquiv.symm ⟨b, hb.1⟩)
  rw [← π_app, Equiv.apply_symm_apply] at h
  exact (isColimit_iff_isLUB q _).2 (h.symm ▸ hb)

variable (p) in
/-- In a terminal simplicial set, such as `Δ[0]`, every cocone is a colimit cocone. -/
lemma isColimit_of_isTerminal (hC : IsTerminal C) (c : (coslice p) _⦋0⦌) : IsColimit p c :=
  isInitialVertex_of_isTerminal (isTerminal p hC) c

variable (p) in
/-- A diagram `p` has a colimit cocone exactly when the opposite diagram `pᵒᵖ` has a limit cone in
`Cᵒᵖ`. -/
lemma exists_isColimit_iff_exists_isLimit_op :
    (∃ c, IsColimit p c) ↔ ∃ c, slice.IsLimit (opFunctor.map p) c :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨_, (isColimit_iff_isLimit_op c).1 hc⟩, fun ⟨c, hc⟩ ↦
    ⟨(opSliceIso p).inv.app _ ((slice (opFunctor.map p)).opObjEquiv.symm c),
      (isColimit_iff_isLimit_op _).2 (by simpa using hc)⟩⟩

/-- Having a colimit cocone is invariant under isomorphisms of diagrams: if `q` is obtained from
`p` by precomposing and postcomposing with isomorphisms `i` and `g`, then `q` has a colimit cocone
exactly when `p` has one. -/
lemma exists_isColimit_iff_of_isIso {L D : SSet.{u}} {q : L ⟶ D} (i : L ⟶ K) [IsIso i]
    (g : C ⟶ D) [IsIso g] (h : i ≫ p ≫ g = q) : (∃ c, IsColimit q c) ↔ ∃ c, IsColimit p c := by
  rw [exists_isColimit_iff_exists_isLimit_op q, exists_isColimit_iff_exists_isLimit_op p]
  exact slice.exists_isLimit_iff_of_isIso (opFunctor.map i) (opFunctor.map g) (by simp [← h])

/-- A cocone pushed forward along maps `i` and `g` is a colimit cocone exactly when the
corresponding cone in `Cᵒᵖ`, pushed forward along `iᵒᵖ` and `gᵒᵖ`, is a limit cone. The maps `i'`
and `g'` are any maps equal to `iᵒᵖ` and `gᵒᵖ`, such as `𝟙 Lᵒᵖ` for `i = 𝟙 L`. -/
lemma isColimit_map_iff_isLimit_op {L D : SSet.{u}} {q : L ⟶ D} (i : L ⟶ K) (g : C ⟶ D)
    (h : i ≫ p ≫ g = q) {i' : L.op ⟶ K.op} {g' : C.op ⟶ D.op} (hi : opFunctor.map i = i')
    (hg : opFunctor.map g = g') (c : (coslice p) _⦋0⦌) :
    IsColimit q ((map i g h).app _ c) ↔ slice.IsLimit (opFunctor.map q)
      ((slice.map i' g' (by simp [← hi, ← hg, ← h])).app _
        ((slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ c))) := by
  rw [isColimit_iff_isLimit_op]
  -- Evaluate the identification of maps of coslices with opposite maps of slices at `c`.
  have e := congr_arg (fun f ↦ f.app _ ((opSliceIso p).hom.app _ c))
    (opSliceIso_inv_comp_map i g h hi hg)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply] at e
  rw [e, Iso.inv_hom_id_app_apply, opFunctor_map, Equiv.apply_symm_apply]

/-- A cocone all of whose vertices are initial is a colimit cocone: it suffices that the cone
point and each vertex of the diagram are initial. -/
theorem isColimit_of_forall_isInitialVertex (c : (coslice p) _⦋0⦌)
    (hc : C.IsInitialVertex ((π p).app _ c))
    (hp : ∀ k : K _⦋0⦌, C.IsInitialVertex (p.app _ k)) : IsColimit p c := by
  have h (d : (coslice p) _⦋0⦌) : (slice.π (opFunctor.map p)).app _
      ((slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ d)) =
      opObjEquiv.symm ((π p).app _ d) := by
    have e := congr_arg (fun f ↦ f.app _ ((opSliceIso p).hom.app _ d)) (opSliceIso_inv_comp_π p)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply] at e
    rw [e, opFunctorCompOpFunctorIso_hom_app_app_hom_apply, opFunctor_map,
      Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [isColimit_iff_isLimit_op]
  refine slice.isLimit_of_forall_isTerminalVertex _ ?_ fun k ↦ ?_
  · rw [h]
    exact (isInitialVertex_iff_isTerminalVertex_op _).1 hc
  · rw [opFunctor_map]
    exact (isInitialVertex_iff_isTerminalVertex_op _).1 (hp (opObjEquiv k))

variable {D : SSet.{u}} {x : D _⦋0⦌}

/-- For an initial vertex `x`, the constant map at `x` carries any cocone under `p` to a
colimit cocone. -/
theorem isColimit_map_const_of_isInitialVertex (hx : D.IsInitialVertex x)
    (c : (coslice p) _⦋0⦌) :
    IsColimit (p ≫ const x) ((map (𝟙 K) (const x) (Category.id_comp _)).app _ c) := by
  refine isColimit_of_forall_isInitialVertex _ ?_ fun _ ↦ by
    simpa [SimplexCategory.const_eq_id] using hx
  have h : (objEquiv ((map (𝟙 K) (const x) (Category.id_comp _)).app _ c)).val = const x := by
    rw [objEquiv_map_app_coe, comp_const, comp_const]
  rw [π_app, h, comp_const, yonedaEquiv_const]
  exact hx

section RLP

open MorphismProperty

variable {X Y : SSet.{u}}

/-- The lifting property of a coslice map is invariant under equality of its two diagrams. -/
lemma rlp_map_iff_of_eq {Z D : SSet.{u}} {p p' : Y ⟶ X} {q q' : Z ⟶ D} (i : Z ⟶ Y)
    (g : X ⟶ D) (hp : p = p') (h : i ≫ p ≫ g = q) (h' : i ≫ p' ≫ g = q') :
    (monomorphisms SSet.{u}).rlp (map i g h) ↔ (monomorphisms SSet.{u}).rlp (map i g h') := by
  subst p' q q'
  rfl

/-- A cocone is a colimit exactly when restricting cocones along its base is a trivial fibration. -/
lemma isColimit_iff_rlp_map_inl {p : Y ⟶ X} (c : (coslice p) _⦋0⦌) :
    IsColimit p c ↔
    (monomorphisms SSet.{u}).rlp
      (map (p := (objEquiv c).val) (q := p) (join.inl Y Δ[0]) (𝟙 X)
        (by rw [Category.comp_id, (objEquiv c).property])) := by
  rw [isColimit_iff, isInitialVertex_iff_rlp_monomorphisms_π,
    ← iteratedIso_hom_map_inl, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp]
  exact rlp_map_iff_of_eq _ _ (congrArg Subtype.val (objEquiv_apply c).symm) _ _

/-- In a quasicategory, restricting cocones along the apex of a cone shape is a trivial
fibration. -/
lemma rlp_map_inr_stdSimplex_zero [Quasicategory X] (q : Y.join Δ[0] ⟶ X) :
    (monomorphisms SSet.{u}).rlp
      (map (p := q) (q := join.inr Y Δ[0] ≫ q) (join.inr Y Δ[0]) (𝟙 X)
        (by rw [Category.comp_id])) := by
  let p := join.inl Y Δ[0] ≫ q
  let c : Δ[0] ⟶ coslice p := homEquiv.symm ⟨q, rfl⟩
  have he : (homEquiv c).val = q := by simp only [c, Equiv.apply_symm_apply]
  have h := rlp_map_of_leftFibration (π p) c (y := c ≫ π p) (Category.id_comp _)
  rw [← iteratedIso_hom_map_inr, cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp] at h
  exact (rlp_map_iff_of_eq _ _ he _ _).1 h

end RLP

section glue

variable {ι R : Type*} {L : ι → SSet.{u}} {M : R → SSet.{u}} {X Y A : SSet.{u}}
  (j : ∀ i, L i ⟶ Y) {p : Y ⟶ X} {q : ∀ i, L i ⟶ X}

/-- Maps into the cocones under `p : Y ⟶ X` are determined by their cone point and their
restrictions along a family of maps `j i : L i ⟶ Y`, provided maps out of `Y` are determined by
their restrictions along this family. -/
lemma hom_ext_of_restrict
    (hj : ∀ {Z : SSet.{u}} {u v : Y ⟶ Z}, (∀ i, j i ≫ u = j i ≫ v) → u = v)
    (hq : ∀ i, j i ≫ p = q i) {f g : A ⟶ coslice p} (hπ : f ≫ π p = g ≫ π p)
    (h : ∀ i, f ≫ map (q := q i) (j i) (𝟙 X) (by rw [Category.comp_id, hq]) =
      g ≫ map (q := q i) (j i) (𝟙 X) (by rw [Category.comp_id, hq])) :
    f = g := by
  apply hom_ext
  -- Pass through the slice over the common cone point, where the maps are maps out of `Y`.
  let f' : Y ⟶ slice (f ≫ π p) := slice.homEquiv.symm ⟨(homEquiv f).val, (comp_π f).symm⟩
  let g' : Y ⟶ slice (f ≫ π p) :=
    slice.homEquiv.symm ⟨(homEquiv g).val, (comp_π g).symm.trans hπ.symm⟩
  have he : f' = g' := hj fun i ↦ slice.hom_ext (by
    simpa only [f', g', slice.homEquiv_comp_coe, Equiv.apply_symm_apply, homEquiv_comp_map_coe,
      Category.comp_id] using congrArg (fun φ ↦ (homEquiv φ).val) (h i))
  simpa only [f', g', Equiv.apply_symm_apply] using
    congrArg (fun φ ↦ (slice.homEquiv φ).val) he

/-- Cocones under the restrictions of `p : Y ⟶ X` along a family of maps `j i : L i ⟶ Y`, with a
common cone point `c` and compatible along relations `a r ≫ j (s r) = b r ≫ j (t r)`, glue to a
cocone under `p`, provided maps out of `Y` are determined by their restrictions along `j` and
compatible families of maps out of the `L i` glue to maps out of `Y`. The compatibility is stated
through the universal property of the cocones. -/
lemma exists_hom_of_restrict {s t : R → ι} (a : ∀ r, M r ⟶ L (s r)) (b : ∀ r, M r ⟶ L (t r))
    (hj : ∀ {Z : SSet.{u}} {u v : Y ⟶ Z}, (∀ i, j i ≫ u = j i ≫ v) → u = v)
    (hglue : ∀ {Z : SSet.{u}} (g : ∀ i, L i ⟶ Z), (∀ r, a r ≫ g (s r) = b r ≫ g (t r)) →
      ∃ G : Y ⟶ Z, ∀ i, j i ≫ G = g i)
    (hq : ∀ i, j i ≫ p = q i) (c : A ⟶ X) (f : ∀ i, A ⟶ coslice (q i))
    (hc : ∀ i, f i ≫ π (q i) = c)
    (hf : ∀ r, join.map (a r) (𝟙 A) ≫ (homEquiv (f (s r))).val =
      join.map (b r) (𝟙 A) ≫ (homEquiv (f (t r))).val) :
    ∃ F : A ⟶ coslice p, F ≫ π p = c ∧
      ∀ i, F ≫ map (q := q i) (j i) (𝟙 X) (by rw [Category.comp_id, hq]) = f i := by
  -- Glue the corresponding maps into the slice over `c`, which are maps out of the `L i`.
  let g (i : ι) : L i ⟶ slice c :=
    slice.homEquiv.symm ⟨(homEquiv (f i)).val, (comp_π (f i)).symm.trans (hc i)⟩
  obtain ⟨G, hG⟩ := hglue g fun r ↦ slice.hom_ext (by
    simp only [g, slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hf r])
  have hG' (i : ι) : join.map (j i) (𝟙 A) ≫ (slice.homEquiv G).val = (homEquiv (f i)).val := by
    rw [← slice.homEquiv_comp_coe, hG, Equiv.apply_symm_apply]
  have hp : join.inl Y A ≫ (slice.homEquiv G).val = p := hj fun i ↦ by
    rw [← join.inl_map_assoc _ (𝟙 A), hG', (homEquiv (f i)).property, hq]
  refine ⟨homEquiv.symm ⟨_, hp⟩, ?_, fun i ↦ hom_ext ?_⟩
  · rw [comp_π, Equiv.apply_symm_apply]
    exact (slice.homEquiv G).property
  · rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id, hG']

end glue

end coslice

namespace slice

/-- A diagram has a limit exactly when its opposite has a colimit. -/
theorem exists_isLimit_iff_exists_isColimit_op (p : K ⟶ C) :
    (∃ c, IsLimit p c) ↔ ∃ c, coslice.IsColimit (opFunctor.map p) c := by
  rw [coslice.exists_isColimit_iff_exists_isLimit_op]
  exact exists_isLimit_iff_of_isIso (q := p) (p := opFunctor.map (opFunctor.map p))
    (opFunctorCompOpFunctorIso.inv.app K) (opFunctorCompOpFunctorIso.hom.app C)
    ((opFunctorCompOpFunctorIso.inv.naturality_assoc p _).symm.trans (by simp))

end slice

end SSet
