/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
public import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Product

/-!
# Uniqueness of coCartesian lifts, and uniqueness and naturality of coCartesian transports

Let `p : X ⟶ S` be a map of simplicial sets. An edge `f : x ⟶ y` of `X` is `p`-coCartesian when
the map of coslices `X_{f/} ⟶ X_{x/} ×_{S_{p x/}} S_{p f/}` is a trivial fibration. Through the
pushout-join description of outer horns, this says that horns `Λ[n + 2, 0] ⟶ X` whose initial
edge is `f` can be filled over every `(n + 2)`-simplex of `S` (HTT Remark 2.4.1.4,
`SSet.Edge.IsCoCartesian.exists_lift_horn_zero`). This file deduces that coCartesian lifts of an
edge, and the functors of fibers associated to an edge, are unique up to equivalence.

* Two coCartesian edges `f : x ⟶ y` and `f' : x ⟶ y'` over the same edge `e : s ⟶ t` of `S` are
  joined by an equivalence `y ⟶ y'` of the fiber `X_t`. Filling a horn `Λ[2, 0]` factors `f'`
  through `f`, and filling horns `Λ[3, 0]` shows that the factor is invertible.
* For an inner fibration `p`, two coCartesian transports along `e`
  (`SSet.CoCartesianTransport`) are joined by an equivalence of the functor quasicategory
  `Fun(X_s, X_t)`. More generally, families of coCartesian lifts parametrized by any
  simplicial set `K` have naturally equivalent final maps when the initial maps coincide
  (`SSet.Homotopy.exists_isEquivalence_of_isCoCartesian`). Their homotopies form a family of
  horns `Λ[2, 0]` parametrized by `K`, which has a filling
  (`SSet.Homotopy.exists_lift_stdSimplex_two_of_isCoCartesian`) by the relative, parametrized
  form of horn filling along coCartesian edges
  (`SSet.exists_lift_ihomOver_pre_horn_zero`), whose case over a point is the parametrized form
  of Joyal's theorem (`SSet.Quasicategory.exists_lift_pre_horn_zero`). The components of the
  resulting natural transformation are equivalences by the first point.

In particular the functors of fibers associated to the inert projections, through which the Segal
condition `SSet.IsSegal` is stated, are unique up to equivalence.

The parametrized uniqueness also gives the naturality of transport: a map over `S` commutes with
coCartesian transport along an edge `e` of `S`, up to natural equivalence, as soon as it preserves
the coCartesian edges lying over `e`. Hence it commutes with the maps to products of fibers defined
by a family of transports. This applies to maps which preserve only some coCartesian edges, such as
lax monoidal functors, and in particular to coCartesian functors.

## Main results

* `SSet.Edge.IsCoCartesian.isEquivalence_of_compStruct`: if two coCartesian edges `f` and `f'`
  with the same source are related by a `2`-simplex `f' = f ≫ g` lying over a degenerate
  `2`-simplex, then `g` is an equivalence of the fiber.
* `SSet.Edge.IsCoCartesian.exists_isEquivalence`: **uniqueness of coCartesian lifts**, two
  coCartesian edges with the same source over the same edge are joined by an equivalence of the
  fiber.
* `SSet.Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι`: an edge of a fiber whose image in `X` is
  `p`-coCartesian is an equivalence of the fiber, for an arbitrary map `p`.
* `SSet.CoCartesianTransport.exists_isEquivalence`: **uniqueness of coCartesian transports**, two
  coCartesian transports along an edge are equivalent in the functor quasicategory of the fibers.
* `SSet.CoCartesianTransport.exists_isEquivalence_piFunctor`: the maps to the product of target
  fibers given by two choices of a family of transports are equivalent in the functor
  quasicategory.
* `SSet.CoCartesianTransport.exists_isEquivalence_fiberMap`: **naturality of coCartesian
  transport**, for a map over the base preserving the coCartesian edges over the given edge.
* `SSet.CoCartesianTransport.exists_isEquivalence_piFunctor_fiberMap`: the same for the maps to
  the product of target fibers given by a family of transports.

## References

* J. Lurie, *Higher Topos Theory*, §2.4.1, Remark 2.4.1.4 and Propositions 2.4.1.5 and 2.4.1.7
  (in the dual form of Remark 2.4.1.9), and §2.4.2 for the functors associated to an edge.
* J. Lurie, *Kerodon*, proof of Theorem 4.4.4.4 (the parametrized horn filling).
* S. Moss, *Another approach to the Kan-Quillen model structure*, J. Homotopy Relat. Struct. 15
  (2020).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

universe u v

namespace SSet

namespace Edge

variable {X S : SSet.{u}} {x y : X _⦋0⦌}

variable {p : X ⟶ S}

/-- A `p`-coCartesian edge `f : x ⟶ y` factors every edge `f' : x ⟶ y'` lying over the same edge
`e` of `S`: there are an edge `g : y ⟶ y'` and a `2`-simplex of `X` exhibiting `f'` as a composite
of `f` and `g`, lying over the degenerate `2`-simplex `s₁ e` of `S`. In particular `g` lies over
the identity of the target of `e`. -/
lemma IsCoCartesian.exists_compStruct {f : Edge x y} (hf : f.IsCoCartesian p) {y' : X _⦋0⦌}
    (f' : Edge x y') (h : p.app _ f'.edge = p.app _ f.edge) :
    ∃ (g : Edge y y') (c : CompStruct f g f'), p.app _ c.simplex = S.σ 1 (p.app _ f.edge) :=
  -- Fill horns `Λ[2, 0]` over `s₁ e`, whose faces `1` and `2` are `e`.
  exists_compStruct_of_exists_lift_horn_zero p _ f f' (δ_comp_σ_succ_apply (1 : Fin 2) _)
    ((δ_comp_σ_self_apply (1 : Fin 2) _).trans h.symm)
    fun σ₀ hσ₀ hτ ↦ hf.exists_lift_horn_zero σ₀ hσ₀ _ hτ

/-- Let `f : x ⟶ y` be `p`-coCartesian, and let `c` and `c'` be `2`-simplices exhibiting
`f' = f ≫ g` and `f = f' ≫ g'`, both lying over the degenerate `2`-simplex `s₁ e` on the image
`e` of `f`. Then `g ≫ g' = id y`, through a `2`-simplex lying over the degenerate `2`-simplex on
the image of `y`. -/
lemma IsCoCartesian.exists_compStruct_id {f : Edge x y} (hf : f.IsCoCartesian p) {y' : X _⦋0⦌}
    {f' : Edge x y'} {g : Edge y y'} {g' : Edge y' y} (c : CompStruct f g f')
    (c' : CompStruct f' g' f) (hc : p.app _ c.simplex = S.σ 1 (p.app _ f.edge))
    (hc' : p.app _ c'.simplex = S.σ 1 (p.app _ f.edge)) :
    ∃ d : CompStruct g g' (id y), p.app _ d.simplex = S.σ 0 (S.σ 0 (p.app _ y)) := by
  -- Fill horns `Λ[3, 0]` over `s₁ s₁ e`, whose faces `1`, `2` and `3` are `s₁ e`.
  obtain ⟨d, hd⟩ := exists_compStruct_of_exists_lift_horn_three_zero p _ c c' (CompStruct.compId f)
    ((δ_comp_σ_self_apply (1 : Fin 3) _).trans hc'.symm)
    ((δ_comp_σ_succ_apply (1 : Fin 3) _).trans (σ_naturality_apply _ _ _).symm)
    ((δ_comp_σ_of_gt'_apply (i := (3 : Fin 4)) (j := (1 : Fin 3)) (by decide) _).trans
      ((congrArg (S.σ 1) (δ_comp_σ_succ_apply (1 : Fin 2) _)).trans hc.symm))
    fun σ₀ hσ₀ hτ ↦ hf.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  refine ⟨d, hd.trans ?_⟩
  rw [δ_zero_σ_one_σ_one, ← δ_naturality_apply, f.tgt_eq]

/-- An edge of the fiber of `p` over `t` has an inverse in the fiber as soon as its image in `X` has
an inverse whose two triangles lie over the degenerate `2`-simplex on `t`. -/
private lemma isEquivalence_of_invStruct_map_fiber_ι {t : S _⦋0⦌} {y y' : (fiber p t : SSet) _⦋0⦌}
    {g : Edge y y'} (I : (g.map (fiber p t).ι).InvStruct)
    (h : p.app _ I.homInvId.simplex = S.σ 0 (S.σ 0 t))
    (h' : p.app _ I.invHomId.simplex = S.σ 0 (S.σ 0 t)) : g.IsEquivalence := by
  have hσσ (z : X _⦋2⦌) (hz : p.app _ z = S.σ 0 (S.σ 0 t)) : z ∈ (fiber p t).obj _ :=
    mem_fiber_of_app_eq_map _ _ z (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0) (by
      rw [hz, op_comp, Functor.map_comp_apply]
      -- `S.σ 0` is `S.map (SimplexCategory.σ 0).op` by definition.
      rfl)
  exact g.isEquivalence_of_invStruct_map_ι I (hσσ _ h) (hσσ _ h')

/-- **CoCartesian lifts are unique up to equivalence: comparison.** Let `f : x ⟶ y` and
`f' : x ⟶ y'` be `p`-coCartesian edges with targets `y` and `y'` in the fiber of `p` over a vertex
`t` of `S`, and let `c` be a `2`-simplex of `X` exhibiting `f'` as a composite of `f` and an edge
`g : y ⟶ y'` of the fiber, lying over the degenerate `2`-simplex `s₁ e` on the image `e` of `f`.
Then `g` is an equivalence of the fiber (dual of HTT Propositions 2.4.1.5 and 2.4.1.7: `g` is
coCartesian, and a coCartesian edge over an identity is an equivalence). -/
theorem IsCoCartesian.isEquivalence_of_compStruct {t : S _⦋0⦌} {y y' : (fiber p t : SSet) _⦋0⦌}
    {f : Edge x y.val} {f' : Edge x y'.val} (hf : f.IsCoCartesian p) (hf' : f'.IsCoCartesian p)
    {g : Edge y y'} (c : CompStruct f (g.map (fiber p t).ι) f')
    (hc : p.app _ c.simplex = S.σ 1 (p.app _ f.edge)) : g.IsEquivalence := by
  -- An inverse `g' : y' ⟶ y` comes from factoring `f` through the coCartesian edge `f'`, and the
  -- two composites are identities by filling horns `Λ[3, 0]` along `f` and along `f'`.
  have h : p.app _ f'.edge = p.app _ f.edge :=
    ((congrArg (p.app _) c.d₁).symm.trans (δ_naturality_apply _ _ _)).trans
      ((congrArg (S.δ 1) hc).trans (δ_comp_σ_self_apply (1 : Fin 2) _))
  -- An inverse `g'`, and the `2`-simplices `d` and `d'` exhibiting `g ≫ g' = id y` and
  -- `g' ≫ g = id y'`, which lie over the degenerate `2`-simplex on `t`.
  obtain ⟨g', c', hc'⟩ := hf'.exists_compStruct f h.symm
  rw [h] at hc'
  obtain ⟨d, hd⟩ := hf.exists_compStruct_id c c' hc hc'
  obtain ⟨d', hd'⟩ := hf'.exists_compStruct_id c' c (hc'.trans (congrArg _ h.symm))
    (hc.trans (congrArg _ h.symm))
  exact isEquivalence_of_invStruct_map_fiber_ι { inv := g', homInvId := d, invHomId := d' }
    (hd.trans (congrArg (fun v ↦ S.σ 0 (S.σ 0 v)) (fiber.app_coe_obj₀ p y)))
    (hd'.trans (congrArg (fun v ↦ S.σ 0 (S.σ 0 v)) (fiber.app_coe_obj₀ p y')))

/-- An edge `g : y ⟶ y'` of the fiber of `p` over `t` whose image in `X` is `p`-coCartesian is an
equivalence of the fiber. The map `p` is arbitrary: filling a horn `Λ[2, 0]` factors the identity of
`y` through `g`, and filling a horn `Λ[3, 0]` shows that the factor is an inverse of `g`. -/
theorem IsCoCartesian.isEquivalence_of_map_fiber_ι {t : S _⦋0⦌} {y y' : (fiber p t : SSet) _⦋0⦌}
    {g : Edge y y'} (hg : (g.map (fiber p t).ι).IsCoCartesian p) : g.IsEquivalence := by
  have hge : p.app _ (g.map (fiber p t).ι).edge = S.σ 0 t := by
    rw [← Edge.map_edge, g.map_map_edge_of_comp_eq (fiber.ι_comp p t), Edge.map_edge,
      const_app_one, Edge.id_edge]
  have hσ : S.σ 1 (S.σ 0 t) = S.σ 0 (S.σ 0 t) := (σ_comp_σ_apply (i := 0) (j := 0) le_rfl t).symm
  obtain ⟨g', c, hc⟩ := hg.exists_compStruct (id _)
    ((σ_naturality_apply p 0 _).trans
      ((congrArg (S.σ 0) (fiber.app_coe_obj₀ p y)).trans hge.symm))
  obtain ⟨d, hd⟩ := hg.exists_compStruct_id c (CompStruct.idComp _) hc
    ((σ_naturality_apply p 0 _).trans
      ((congrArg (S.σ 0) hge).trans (hσ.symm.trans (congrArg (S.σ 1) hge.symm))))
  exact isEquivalence_of_invStruct_map_fiber_ι { inv := g', homInvId := c, invHomId := d }
    (hc.trans ((congrArg (S.σ 1) hge).trans hσ))
    (hd.trans (congrArg (fun v ↦ S.σ 0 (S.σ 0 v)) (fiber.app_coe_obj₀ p y')))

/-- **CoCartesian lifts are unique up to equivalence** (HTT §2.4.1). Two `p`-coCartesian edges
`f : x ⟶ y` and `f' : x ⟶ y'` with the same source, lying over the same edge `e` of `S`, are
joined by an equivalence `g : y ⟶ y'` of the fiber of `p` over the target `t` of `e`, together
with a `2`-simplex of `X` over the degenerate `2`-simplex `s₁ e` exhibiting `f'` as a composite of
`f` and `g`. -/
theorem IsCoCartesian.exists_isEquivalence {t : S _⦋0⦌} {y y' : (fiber p t : SSet) _⦋0⦌}
    {f : Edge x y.val} {f' : Edge x y'.val} (hf : f.IsCoCartesian p) (hf' : f'.IsCoCartesian p)
    (h : p.app _ f'.edge = p.app _ f.edge) :
    ∃ g : Edge y y', g.IsEquivalence ∧
      ∃ c : CompStruct f (g.map (fiber p t).ι) f', p.app _ c.simplex = S.σ 1 (p.app _ f.edge) := by
  obtain ⟨g, c, hc⟩ := hf.exists_compStruct f' h
  have he : S.δ 0 (p.app _ f.edge) = t := by
    rw [← δ_naturality_apply, f.tgt_eq, fiber.app_coe_obj₀]
  have hg : g.edge ∈ (fiber p t).obj _ := by
    rw [← c.d₀]
    exact δ_zero_mem_fiber he _ hc
  exact ⟨g.toSubcomplex (fiber p t) hg, hf.isEquivalence_of_compStruct hf' c hc, c, hc⟩

end Edge

namespace CoCartesianTransport

variable {X S : SSet.{u}} {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t}

/-- Let `H` and `H'` be families of lifts of `e` with the same initial map, which are the faces `2`
and `1` of a family `l` of `2`-simplices over the degenerate `2`-simplex `s₁ e`. If the edges of `H`
and of `H'` at a vertex `x` are both coCartesian, then the component at `x` of the face `0` of `l`
is an equivalence of `X_t`, by uniqueness of coCartesian lifts. -/
private lemma isEquivalence_of_lift {K : SSet.{u}} {f : K ⟶ X}
    {g₀ g₁ : K ⟶ (fiber p t : SSet)}
    (H : Homotopy f (g₀ ≫ (fiber p t).ι)) (H' : Homotopy f (g₁ ≫ (fiber p t).ι)) (x : K _⦋0⦌)
    (hc : (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h))).IsCoCartesian p)
    (hc' : (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H'.h))).IsCoCartesian p)
    {l : K ⊗ Δ[2] ⟶ X} (hl₂ : K ◁ stdSimplex.δ 2 ≫ l = H.h)
    (hl₁ : K ◁ stdSimplex.δ 1 ≫ l = H'.h)
    (hlp : l ≫ p = snd _ _ ≫ yonedaEquiv.symm (S.σ 1 e.edge))
    {g : Edge (g₀.app _ x) (g₁.app _ x)}
    (hg : (g.map (fiber p t).ι).edge =
      yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 0 ≫ l)) :
    g.IsEquivalence := by
  -- The faces of the `2`-simplex of `l` at `x` are the edges at `x` of the faces of `l`.
  have hface (j : Fin 3) : X.δ j (yonedaEquiv (lift (const x) (𝟙 Δ[2]) ≫ l)) =
      yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ j ≫ l) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift_assoc, comp_const, Category.comp_id,
      lift_whiskerLeft_assoc, Category.id_comp]
  -- The edge at `x` of a homotopy ending in the fiber, with its endpoints: it is the evaluation at
  -- `x` of the edge of `Fun(K, X)` given by the homotopy.
  let F {k : K ⟶ (fiber p t : SSet)} (U : Homotopy f (k ≫ (fiber p t).ι)) :
      Edge (f.app _ x) (k.app _ x).val :=
    (((ihomEdgeEquiv _ _).symm U).map (evalAt x X)).ofEq
      (evalAt_app_ihomObj₀Equiv_symm x f) (evalAt_app_ihomObj₀Equiv_symm x _)
  have hF {k : K ⟶ (fiber p t : SSet)} (U : Homotopy f (k ≫ (fiber p t).ι)) :
      (F U).edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ U.h) :=
    ihomEdgeEquiv_symm_map_evalAt_edge K U x
  have hl₂x : X.δ 2 (yonedaEquiv (lift (const x) (𝟙 Δ[2]) ≫ l)) =
      yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h) := by rw [hface, hl₂]
  have hl₁x : X.δ 1 (yonedaEquiv (lift (const x) (𝟙 Δ[2]) ≫ l)) =
      yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H'.h) := by rw [hface, hl₁]
  -- This `2`-simplex lies over `s₁ e`, hence its face `2`, the edge of `H`, lies over `e`.
  have hσ : p.app _ (yonedaEquiv (lift (const x) (𝟙 Δ[2]) ≫ l)) = S.σ 1 e.edge := by
    rw [← yonedaEquiv_comp, Category.assoc, hlp, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  have he : p.app _ (F H).edge = e.edge := by
    rw [hF, ← hl₂x, δ_naturality_apply, hσ]
    exact δ_comp_σ_succ_apply (1 : Fin 2) _
  -- It exhibits `F H'` as a composite of `F H` and `g`.
  exact (hc.of_edge_eq (hF H).symm).isEquivalence_of_compStruct (hc'.of_edge_eq (hF H').symm)
    (.mk _ (hl₂x.trans (hF H).symm) ((hface 0).trans hg.symm) (hl₁x.trans (hF H').symm))
    (hσ.trans (congrArg (S.σ 1) he.symm))

/-- Two families of coCartesian lifts over the same base edge, parametrized by an arbitrary
simplicial set and with the same initial map, have naturally equivalent final maps to the target
fibre. -/
theorem _root_.SSet.Homotopy.exists_isEquivalence_of_isCoCartesian [InnerFibration p]
    {K : SSet.{u}} {f : K ⟶ X}
    {g₀ g₁ : K ⟶ (fiber p t : SSet)}
    (H : Homotopy f (g₀ ≫ (fiber p t).ι)) (H' : Homotopy f (g₁ ≫ (fiber p t).ι))
    (hH : H.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge)
    (hH' : H'.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge)
    (hc : ∀ x : K _⦋0⦌,
      (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h))).IsCoCartesian p)
    (hc' : ∀ x : K _⦋0⦌,
      (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H'.h))).IsCoCartesian p) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm g₀) ((ihomObj₀Equiv _ _).symm g₁),
      α.IsEquivalence := by
  -- The two homotopies are faces of a family `l` of `2`-simplices over `s₁ e`, whose face
  -- opposite to `0` lies over the degenerate edge on `t`, hence in `X_t`: it is a natural
  -- transformation `g' : g₀ ⟶ g₁`.
  obtain ⟨l, hl₂, hl₁, hlp⟩ := H.exists_lift_stdSimplex_two_of_isCoCartesian H'
    (yonedaEquiv.symm (S.σ 1 e.edge))
    (by rw [hH, stdSimplex.δ_comp_yonedaEquiv_symm]
        exact congrArg (fun φ ↦ snd _ _ ≫ yonedaEquiv.symm φ)
          (δ_comp_σ_succ_apply (1 : Fin 2) _).symm)
    (by rw [hH', stdSimplex.δ_comp_yonedaEquiv_symm]
        exact congrArg (fun φ ↦ snd _ _ ≫ yonedaEquiv.symm φ)
          (δ_comp_σ_self_apply (1 : Fin 2) _).symm)
    hc
  have hconst : (yonedaEquiv.symm (S.δ 0 (S.σ 1 e.edge)) : Δ[1] ⟶ S) = const t := by
    rw [Equiv.symm_apply_eq, yonedaEquiv_const_one, Edge.id_edge]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) (Fin.zero_le _) _).trans
      (congrArg (S.σ 0) e.tgt_eq)
  have hl₀ : (K ◁ stdSimplex.δ 0 ≫ l) ≫ p = const t := by
    rw [Category.assoc, hlp, whiskerLeft_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, hconst,
      comp_const]
  let g' := fiber.lift (K ◁ stdSimplex.δ 0 ≫ l) p t hl₀
  have hg' : g' ≫ (fiber p t).ι = K ◁ stdSimplex.δ 0 ≫ l :=
    fiber.lift_ι _ _ _ _
  -- The ends of `g'`, at the vertices `1` and `2` of `Δ[2]`, are `g₀` and `g₁`.
  have hend {k : K ⟶ (fiber p t : SSet)}
      (U : Homotopy f (k ≫ (fiber p t).ι)) (j : Fin 3)
      (hj : K ◁ stdSimplex.δ j ≫ l = U.h) (v : Fin 2)
      (hv : stdSimplex.δ v ≫ stdSimplex.δ 0 = stdSimplex.δ 0 ≫ stdSimplex.δ j) :
      K ◁ stdSimplex.δ v ≫ g' = fst _ _ ≫ k := by
    rw [← cancel_mono (fiber p t).ι, Category.assoc, hg', ← MonoidalCategory.whiskerLeft_comp_assoc,
      hv, MonoidalCategory.whiskerLeft_comp_assoc, hj, whiskerLeft_stdSimplex_δ_zero,
      Category.assoc, U.h₁, Category.assoc]
  let α : Edge ((ihomObj₀Equiv _ _).symm g₀) ((ihomObj₀Equiv _ _).symm g₁) :=
    Edge.mk (yonedaEquiv (curry g'))
      (yonedaEquiv.symm.injective (by
        rw [yonedaEquiv_symm_δ_yonedaEquiv_curry, yonedaEquiv_symm_ihomObj₀Equiv_symm,
          hend H 2 hl₂ 1 (CosimplicialObject.δ_comp_δ _ (i := 0) (j := 1) (by decide)).symm]))
      (yonedaEquiv.symm.injective (by
        rw [yonedaEquiv_symm_δ_yonedaEquiv_curry, yonedaEquiv_symm_ihomObj₀Equiv_symm,
          hend H' 1 hl₁ 0 (CosimplicialObject.δ_comp_δ _ (i := 0) (j := 0) le_rfl).symm]))
  -- Its components are equivalences, by uniqueness of coCartesian lifts.
  refine ⟨α, (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt α).2 fun x ↦ ?_⟩
  rw [← Edge.isEquivalence_ofEq_iff (evalAt_app_ihomObj₀Equiv_symm x g₀)
    (evalAt_app_ihomObj₀Equiv_symm x g₁)]
  refine isEquivalence_of_lift H H' x (hc x) (hc' x) hl₂ hl₁ hlp ?_
  -- Unfold `Edge.map` at the evaluation and fibre inclusion and `Edge.mk` at `α`:
  -- the component is the evaluation of `curry g'` at `x`.
  change (fiber p t).ι.app _ ((evalAt x _).app _ (yonedaEquiv (curry g'))) = _
  rw [← yonedaEquiv_comp, curry_evalAt, ← yonedaEquiv_comp, Category.assoc, hg']

/-- Two coCartesian transports along an edge are equivalent in the functor quasicategory
of its source and target fibres. -/
theorem exists_isEquivalence [InnerFibration p] (T T' : CoCartesianTransport p e) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm T.functor) ((ihomObj₀Equiv _ _).symm T'.functor),
      α.IsEquivalence :=
  Homotopy.exists_isEquivalence_of_isCoCartesian
    (Homotopy.mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy)
    (Homotopy.mk' T'.homotopy T'.ι₀_homotopy T'.ι₁_homotopy)
    T.homotopy_comp T'.homotopy_comp T.isCoCartesian T'.isCoCartesian

/-- **Product maps of two choices of transports are equivalent.** For an inner fibration `p` and
two choices `T` and `T'` of coCartesian transports along a family of edges `e i : s ⟶ r i`, the
maps `X_s ⟶ ∏ᵢ X_{r i}` are joined by an equivalence of the functor quasicategory: its components
are the equivalences `(T i).functor ≃ (T' i).functor` of
`SSet.CoCartesianTransport.exists_isEquivalence`. -/
theorem exists_isEquivalence_piFunctor [InnerFibration p] {ι : Type v} {r : ι → S _⦋0⦌}
    {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)]
    (T T' : ∀ i, CoCartesianTransport p (e i)) :
    ∃ α : Edge ((ihomObj₀Equiv (fiber p s : SSet)
        (∏ᶜ fun i ↦ (fiber p (r i) : SSet))).symm (piFunctor T))
      ((ihomObj₀Equiv (fiber p s : SSet)
        (∏ᶜ fun i ↦ (fiber p (r i) : SSet))).symm (piFunctor T')),
      α.IsEquivalence := by
  apply exists_isEquivalence_of_forall_comp_π (X := fun i ↦ (fiber p (r i) : SSet))
  intro i
  rw [piFunctor_π T i, piFunctor_π T' i]
  exact (T i).exists_isEquivalence (T' i)

/-! ### Naturality of coCartesian transport -/

section Naturality

variable {Y : SSet.{u}} {q : Y ⟶ S}

/-- **Naturality of coCartesian transport.** Let `f : X ⟶ Y` be a map over `S` sending the
`p`-coCartesian edges over `e : s ⟶ t` to `q`-coCartesian edges. The square formed by the maps of
fibres `X_s ⟶ Y_s` and `X_t ⟶ Y_t` and by transports along `e` commutes up to natural
equivalence. -/
theorem exists_isEquivalence_fiberMap [InnerFibration q] (T : CoCartesianTransport p e)
    (U : CoCartesianTransport q e) (f : X ⟶ Y) (hf : f ≫ q = p)
    (hfe : ∀ ⦃x y : X _⦋0⦌⦄ (g : Edge x y), g.IsCoCartesian p → p.app _ g.edge = e.edge →
      (g.map f).IsCoCartesian q) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (T.functor ≫ fiber.map f hf t))
      ((ihomObj₀Equiv _ _).symm (fiber.map f hf s ≫ U.functor)), α.IsEquivalence := by
  let H : Homotopy ((fiber p s).ι ≫ f) ((T.functor ≫ fiber.map f hf t) ≫ (fiber q t).ι) :=
    .mk' (T.homotopy ≫ f) (by simp) (by simp)
  let H' : Homotopy ((fiber p s).ι ≫ f) ((fiber.map f hf s ≫ U.functor) ≫ (fiber q t).ι) :=
    .mk' (fiber.map f hf s ▷ Δ[1] ≫ U.homotopy)
      (by rw [ι₀_comp_assoc, U.ι₀_homotopy, fiber.map_ι])
      (by rw [ι₁_comp_assoc, U.ι₁_homotopy, Category.assoc])
  refine H.exists_isEquivalence_of_isCoCartesian (e := e) H' ?_ ?_ ?_ ?_
  · simp [H, hf]
  · simp [H']
  · intro x
    refine (hfe _ (T.isCoCartesian x) ?_).of_edge_eq ?_
    · rw [Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc, T.homotopy_comp, lift_snd_assoc,
        Category.id_comp, Equiv.apply_symm_apply]
    · rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, Homotopy.mk'_h, ← yonedaEquiv_comp,
        Category.assoc]
  · intro x
    apply (U.isCoCartesian ((fiber.map f hf s).app _ x)).of_edge_eq
    rw [Edge.mk'_edge, Edge.mk'_edge, Homotopy.mk'_h, ← Category.assoc, lift_whiskerRight,
      const_comp]

/-- **Naturality of the product of coCartesian transports.** Let `f : X ⟶ Y` be a map over `S`
sending the `p`-coCartesian edges over each edge `e i : s ⟶ r i` to `q`-coCartesian edges. The
square formed by the map of fibres over `s`, the product of the maps of fibres over the `r i`, and
the product maps of transports along the `e i` commutes up to natural equivalence. -/
theorem exists_isEquivalence_piFunctor_fiberMap [InnerFibration q] {ι : Type v}
    {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)]
    [HasProduct fun i ↦ (fiber q (r i) : SSet)] (T : ∀ i, CoCartesianTransport p (e i))
    (U : ∀ i, CoCartesianTransport q (e i)) (f : X ⟶ Y) (hf : f ≫ q = p)
    (hfe : ∀ i ⦃x y : X _⦋0⦌⦄ (g : Edge x y), g.IsCoCartesian p → p.app _ g.edge = (e i).edge →
      (g.map f).IsCoCartesian q) :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm
      (piFunctor T ≫ Limits.Pi.map fun i ↦ fiber.map f hf (r i)))
      ((ihomObj₀Equiv _ _).symm (fiber.map f hf s ≫ piFunctor U)), α.IsEquivalence := by
  apply exists_isEquivalence_of_forall_comp_π (X := fun i ↦ (fiber q (r i) : SSet))
  intro i
  rw [Category.assoc, Pi.map_π, piFunctor_π_assoc, Category.assoc, piFunctor_π]
  exact (T i).exists_isEquivalence_fiberMap (U i) f hf (hfe i)

end Naturality

end CoCartesianTransport

end SSet
