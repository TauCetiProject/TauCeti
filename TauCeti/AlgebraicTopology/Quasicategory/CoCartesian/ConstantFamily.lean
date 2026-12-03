/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.ConstantFamily
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Pointwise

/-!
# CoCartesian transport and morphisms between constant functors

Let `p : X ⟶ S` be an inner fibration with `Fun(K, S)` strict Segal, for instance with `S` the nerve
of a category. This file studies the morphisms between constant functors in the homotopy category of
`Fun(K, X)`, lying over given morphisms in the homotopy category of `Fun(K, S)`.

The constant edge at a coCartesian edge is strongly coCartesian for the functor of homotopy
categories, and the morphisms over an identity are the morphisms of the fiber. Let `e i : s ⟶ t i`
be edges of `S`, with coCartesian transports `T i : X_s ⟶ X_{t i}` which jointly identify the
morphisms between constant functors `K ⟶ X_s` with the families of morphisms between their images.
Then a morphism from the constant functor at a vertex `x` to the constant functor at a vertex `y`
over `s` is determined by its composites with coCartesian lifts `l i : y ⟶ c i` of the `e i`, and
every compatible family of morphisms to the `c i` arises in this way.

## Main definitions and results

* `SSet.CoCartesianTransport.toHomotopy`: the homotopy underlying a coCartesian transport, whose
  components are coCartesian lifts.
* `SSet.Edge.IsCoCartesian.isStronglyCocartesian_homMk_map_constMaps`: constant edges at coCartesian
  edges are strongly coCartesian in homotopy categories.
* `SSet.HomotopyCategory.existsUnique_mapConstHom_fiber_ι_eq`: the morphisms over an identity come
  from a unique morphism in the fiber.
* `SSet.HomotopyCategory.existsUnique_comp_homMk_eq_of_fiber`,
  `SSet.HomotopyCategory.existsUnique_comp_homMk_eq`: morphisms to `y` are families of morphisms to
  the targets of the lifts, over an identity and over an arbitrary edge.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.4.4.2 and 3.1.2.1.
* J. Lurie, *Higher Algebra*, Proposition 2.1.2.12.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Simplicial
  Functor

namespace SSet

variable {X S K : SSet.{u}} {p : X ⟶ S} {s t : S _⦋0⦌}

namespace CoCartesianTransport

variable {e : Edge s t} (T : CoCartesianTransport p e)

/-- The homotopy from the inclusion of the fiber `X_s` to the transport functor `X_s ⟶ X_t`
underlying a coCartesian transport. -/
noncomputable def toHomotopy : SSet.Homotopy (fiber p s).ι (T.functor ≫ (fiber p t).ι) :=
  .mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy

/-- The component at `a` of the homotopy of a transport is its restriction to `{a} × Δ[1]`. -/
lemma component_toHomotopy_edge (a : (fiber p s : SSet) _⦋0⦌) :
    (T.toHomotopy.component a).edge =
      yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ T.homotopy) := by
  rw [Homotopy.component_edge, yonedaEquiv_comp]
  exact congrArg (T.homotopy.app _) (Prod.ext
    ((verticalEdge_fst a).trans (yonedaEquiv_const_one a).symm)
      ((verticalEdge_snd a).trans stdSimplex.edge_one_zero_one))

/-- The components of the homotopy of a transport are coCartesian. -/
lemma isCoCartesian_component (a : (fiber p s : SSet) _⦋0⦌) :
    (T.toHomotopy.component a).IsCoCartesian p :=
  (T.isCoCartesian a).of_edge_eq ((Edge.mk'_edge _).trans (T.component_toHomotopy_edge a).symm)

/-- The components of the homotopy of a transport along `e` lie over `e`. -/
lemma component_map_edge (a : (fiber p s : SSet) _⦋0⦌) :
    ((T.toHomotopy.component a).map p).edge = e.edge := by
  rw [Edge.map_edge, component_toHomotopy_edge, ← yonedaEquiv_comp, Category.assoc, homotopy_comp,
    lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

end CoCartesianTransport

open HomotopyCategory

/-- Let `f` be a `p`-coCartesian edge over `g`. In the homotopy categories of `Fun(K, X)` and
`Fun(K, S)`, the class of the constant edge at `f` is strongly coCartesian over the class of the
constant edge at `g`. -/
theorem Edge.IsCoCartesian.isStronglyCocartesian_homMk_map_constMaps [InnerFibration p]
    {x y : X _⦋0⦌} {f : Edge x y}
    (hf : f.IsCoCartesian p) {g : Edge s t} (hg : (f.map p).edge = g.edge) (K : SSet.{u})
    [((ihom K).obj S).IsStrictSegal] :
    (mapHomotopyCategory ((ihom K).map p)).IsStronglyCocartesian
      (homMk (g.map (constMaps K S))) (homMk (f.map (constMaps K X))) :=
  have := quasicategory_of_innerFibration ((ihom K).map p)
  (hf.map_constMaps K).isStronglyCocartesian_homMk (by
    simp only [Edge.map_edge, ← NatTrans.comp_app_apply, constMaps_ihom_map] at hg ⊢
    rw [NatTrans.comp_app_apply, hg])

namespace HomotopyCategory

variable (K) in
/-- `Fun(K, X_s)` is the fiber of `Fun(K, X) ⟶ Fun(K, S)` over the constant functor at `s`. -/
private lemma isPullback_ihom_map_fiber_ι (p : X ⟶ S) (s : S _⦋0⦌) :
    IsPullback ((ihom K).map (fiber p s).ι)
      ((ihom K).map (stdSimplex.isTerminalObj₀.from (fiber p s : SSet.{u})))
      ((ihom K).map p) ((ihom K).map (const s)) :=
  (fiber.isPullback p s).map (ihom K)

variable (K) in
/-- The constant functors to the fiber over `s` lie over the constant functor at `s`. -/
private lemma ihom_map_app_fiber_ι_constMaps (a : (fiber p s : SSet) _⦋0⦌) :
    ((ihom K).map p).app _ (((ihom K).map (fiber p s).ι).app _ ((constMaps K _).app _ a)) =
      (constMaps K S).app _ s := by
  rw [ihom_map_app_constMaps_app, ihom_map_app_constMaps_app]
  congr 1
  exact fiber.app_coe_obj₀ p a

/-- The morphisms between constant functors coming from the fiber over `s` lie over the identity. -/
lemma isHomLift_id_mapConstHom_fiber_ι {a b : (fiber p s : SSet) _⦋0⦌}
    (θ : mk ((constMaps K _).app _ a) ⟶ mk ((constMaps K _).app _ b)) :
    (mapHomotopyCategory ((ihom K).map p)).IsHomLift (𝟙 (mk ((constMaps K S).app _ s)))
      (mapConstHom K (fiber p s).ι θ) := by
  rw [← ihom_map_app_fiber_ι_constMaps K a, mapConstHom_eq]
  refine (IsHomLift.comp_eqToHom_lift_iff _ _ _ _).2
    ((IsHomLift.eqToHom_comp_lift_iff _ _ _ _).2 ?_)
  exact isHomLift_id_map (isPullback_ihom_map_fiber_ι K p s).w
    (stdSimplex.isTerminalObj₀.isTerminalObj (ihom K) _) θ

variable [((ihom K).obj S).IsStrictSegal] [InnerFibration p]

/-- A morphism between constant functors at vertices of the fiber over `s` which lies over the
identity comes from a unique morphism in the fiber. -/
theorem existsUnique_mapConstHom_fiber_ι_eq {a b : (fiber p s : SSet) _⦋0⦌}
    (θ : mk ((constMaps K X).app _ ((fiber p s).ι.app _ a)) ⟶
      mk ((constMaps K X).app _ ((fiber p s).ι.app _ b)))
    (hθ : (mapHomotopyCategory ((ihom K).map p)).IsHomLift
      (𝟙 (mk ((constMaps K S).app _ s))) θ) :
    ∃! θ' : mk ((constMaps K _).app _ a) ⟶ mk ((constMaps K _).app _ b),
      mapConstHom K (fiber p s).ι θ' = θ := by
  have := quasicategory_of_innerFibration ((ihom K).map p)
  obtain ⟨e, rfl⟩ := homMk_surjective θ
  let e₀ : Edge (((ihom K).map (fiber p s).ι).app _ ((constMaps K _).app _ a))
      (((ihom K).map (fiber p s).ι).app _ ((constMaps K _).app _ b)) :=
    e.ofEq (ihom_map_app_constMaps_app K _ a).symm (ihom_map_app_constMaps_app K _ b).symm
  simp only [mapConstHom_eq_homMk_iff (fiber p s).ι (e := e₀) (e' := e) rfl]
  refine existsUnique_map_eq_of_isPullback (isPullback_ihom_map_fiber_ι K p s)
    (stdSimplex.isTerminalObj₀.isTerminalObj (ihom K) _) (homMk e₀) ?_
  exact (isHomLift_id_homMk_iff e₀).2 (((isHomLift_id_homMk_iff e).1 hθ).trans
    (congrArg (fun v ↦ (Edge.id v).edge) (ihom_map_app_fiber_ι_constMaps K a).symm))

omit [((ihom K).obj S).IsStrictSegal] [InnerFibration p] in
/-- The part of `SSet.HomotopyCategory.existsUnique_comp_homMk_eq_of_fiber` that only concerns
categories. The morphisms `v i`, `u i` and `l i` are strongly coCartesian over `f i`, and the
morphisms over identities from `A` to `B` and from `M i` to `N i` are parametrized by `Θ`. -/
private lemma existsUnique_comp_eq {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] (P : 𝒳 ⥤ 𝒮)
    {ι : Type*} {R : 𝒮} {T : ι → 𝒮} {f : ∀ i, R ⟶ T i} {A B : 𝒳} {M N C : ι → 𝒳} {v : ∀ i, A ⟶ M i}
    {u : ∀ i, B ⟶ N i} {l : ∀ i, B ⟶ C i} [∀ i, P.IsStronglyCocartesian (f i) (v i)]
    [∀ i, P.IsStronglyCocartesian (f i) (u i)] [∀ i, P.IsStronglyCocartesian (f i) (l i)]
    {Θ : Type*} {Φ : Θ → (A ⟶ B)} (hΦ : ∀ φ, P.IsHomLift (𝟙 R) φ ↔ ∃ θ, Φ θ = φ)
    {τ : Θ → ∀ i, M i ⟶ N i} [hτ : ∀ θ i, P.IsHomLift (𝟙 (T i)) (τ θ i)]
    (hΦτ : ∀ θ i, Φ θ ≫ u i = v i ≫ τ θ i)
    (h : ∀ χ : ∀ i, M i ⟶ N i, (∀ i, P.IsHomLift (𝟙 (T i)) (χ i)) → ∃! θ, τ θ = χ)
    (ψ : ∀ i, A ⟶ C i) [∀ i, P.IsHomLift (f i) (ψ i)] :
    ∃! φ : A ⟶ B, P.IsHomLift (𝟙 R) φ ∧ ∀ i, φ ≫ l i = ψ i := by
  -- The lifts `l i` and `u i` of the same morphism differ by an isomorphism over an identity.
  let j (i : ι) : N i ⟶ C i := IsCocartesian.map P (f i) (u i) (l i)
  let j' (i : ι) : C i ⟶ N i := IsCocartesian.map P (f i) (l i) (u i)
  let χ (i : ι) : M i ⟶ C i := IsCocartesian.map P (f i) (v i) (ψ i)
  obtain ⟨θ, hθ, hθ'⟩ := h (fun i ↦ χ i ≫ j' i) fun i ↦ inferInstance
  have hj (i : ι) : j' i ≫ j i = 𝟙 _ :=
    (IsCocartesian.codomainUniqueUpToIso P (f i) (u i) (l i)).inv_hom_id
  refine ⟨Φ θ, ⟨(hΦ _).2 ⟨θ, rfl⟩, fun i ↦ ?_⟩, ?_⟩
  · rw [← IsCocartesian.fac P (f i) (u i) (l i), reassoc_of% hΦτ θ i, hθ, Category.assoc, hj,
      Category.comp_id, IsCocartesian.fac]
  · rintro φ ⟨hφ, hφl⟩
    obtain ⟨θ', rfl⟩ := (hΦ φ).1 hφ
    rw [hθ' θ' (funext fun i ↦ IsCocartesian.ext P (f i) (v i) _ _ ?_)]
    rw [← hΦτ, IsCocartesian.fac_assoc, ← hφl, Category.assoc, IsCocartesian.fac]

/-- **Morphisms of a fiber into a tuple.** Let `T i : X_s ⟶ X_{t i}` be coCartesian transports along
`e i : s ⟶ t i` which jointly identify the morphisms between the constant functors `K ⟶ X_s` at `a`
and `b` with the families of morphisms between their images. For coCartesian lifts `l i : b ⟶ c i`
of the `e i`, a family of morphisms `ψ i` from the constant functor at `a` to those at the `c i`,
over the `e i`, is the family of composites with the `l i` of a unique morphism over the identity.
-/
theorem existsUnique_comp_homMk_eq_of_fiber {ι : Type*} {t : ι → S _⦋0⦌} {e : ∀ i, Edge s (t i)}
    (T : ∀ i, CoCartesianTransport p (e i)) {a b : (fiber p s : SSet) _⦋0⦌}
    (hT : Function.Bijective fun
      (θ : mk ((constMaps K _).app _ a) ⟶ mk ((constMaps K _).app _ b)) i ↦
        mapConstHom K (T i).functor θ)
    {c : ι → X _⦋0⦌} {l : ∀ i, Edge ((fiber p s).ι.app _ b) (c i)}
    (hl : ∀ i, (l i).IsCoCartesian p) (hle : ∀ i, ((l i).map p).edge = (e i).edge)
    (ψ : ∀ i, mk ((constMaps K X).app _ ((fiber p s).ι.app _ a)) ⟶ mk ((constMaps K X).app _ (c i)))
    [∀ i, (mapHomotopyCategory ((ihom K).map p)).IsHomLift
      (homMk ((e i).map (constMaps K S))) (ψ i)] :
    ∃! φ : mk ((constMaps K X).app _ ((fiber p s).ι.app _ a)) ⟶
        mk ((constMaps K X).app _ ((fiber p s).ι.app _ b)),
      (mapHomotopyCategory ((ihom K).map p)).IsHomLift (𝟙 (mk ((constMaps K S).app _ s))) φ ∧
        ∀ i, φ ≫ homMk ((l i).map (constMaps K X)) = ψ i := by
  have hu (i : ι) := ((T i).isCoCartesian_component b).isStronglyCocartesian_homMk_map_constMaps
    ((T i).component_map_edge b) K
  have hv (i : ι) := ((T i).isCoCartesian_component a).isStronglyCocartesian_homMk_map_constMaps
    ((T i).component_map_edge a) K
  have hl' (i : ι) := (hl i).isStronglyCocartesian_homMk_map_constMaps (hle i) K
  refine existsUnique_comp_eq (mapHomotopyCategory ((ihom K).map p))
    (f := fun i ↦ homMk ((e i).map (constMaps K S)))
    (v := fun i ↦ homMk (((T i).toHomotopy.component a).map (constMaps K X)))
    (u := fun i ↦ homMk (((T i).toHomotopy.component b).map (constMaps K X)))
    (Φ := mapConstHom K (fiber p s).ι)
    (τ := fun θ i ↦ mapConstHom K (fiber p (t i)).ι (mapConstHom K (T i).functor θ))
    (hτ := fun θ i ↦ isHomLift_id_mapConstHom_fiber_ι (p := p) (mapConstHom K (T i).functor θ))
    (fun φ ↦ ⟨fun hφ ↦ (existsUnique_mapConstHom_fiber_ι_eq φ hφ).exists, ?_⟩)
    (fun θ i ↦ ?_) (fun χ hχ ↦ ?_) ψ
  · rintro ⟨θ, rfl⟩
    exact isHomLift_id_mapConstHom_fiber_ι θ
  · rw [mapConstHom_mapConstHom]
    exact mapConstHom_comp_homMk_component (T i).toHomotopy θ
  · choose χ' hχ' hχ'' using fun i ↦ existsUnique_mapConstHom_fiber_ι_eq (χ i) (hχ i)
    obtain ⟨θ, hθ⟩ := hT.2 χ'
    refine ⟨θ, funext fun i ↦ ?_, fun θ' hθ' ↦ hT.1 (funext fun i ↦ ?_)⟩
    · exact (congrArg _ (congrFun hθ i)).trans (hχ' i)
    · exact (hχ'' i _ (congrFun hθ' i)).trans (congrFun hθ i).symm

/-- **Morphisms into a tuple.** Let `T i : X_s ⟶ X_{t i}` be coCartesian transports along
`e i : s ⟶ t i` which jointly identify the morphisms between constant functors `K ⟶ X_s` with the
families of morphisms between their images. Let `l i : y ⟶ c i` be coCartesian lifts of the `e i`,
and `x` the source of a coCartesian lift of an edge `g : r ⟶ s`. A family of morphisms `ψ i` from
the constant functor at `x` to those at the `c i`, over the composites of `g` and `e i`, is the
family of composites with the `l i` of a unique morphism over `g`. -/
theorem existsUnique_comp_homMk_eq {ι : Type*} {t : ι → S _⦋0⦌} {e : ∀ i, Edge s (t i)}
    (T : ∀ i, CoCartesianTransport p (e i))
    (hT : ∀ a b : (fiber p s : SSet) _⦋0⦌, Function.Bijective fun
      (θ : mk ((constMaps K _).app _ a) ⟶ mk ((constMaps K _).app _ b)) i ↦
        mapConstHom K (T i).functor θ)
    {x x' y : X _⦋0⦌} {f : Edge x x'} (hf : f.IsCoCartesian p) (hy : p.app _ y = s)
    {r : S _⦋0⦌} {g : Edge r s} (hfg : (f.map p).edge = g.edge)
    {c : ι → X _⦋0⦌} {l : ∀ i, Edge y (c i)}
    (hl : ∀ i, (l i).IsCoCartesian p) (hle : ∀ i, ((l i).map p).edge = (e i).edge)
    (ψ : ∀ i, mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ (c i)))
    [hψ : ∀ i, (mapHomotopyCategory ((ihom K).map p)).IsHomLift
      (homMk (g.map (constMaps K S)) ≫ homMk ((e i).map (constMaps K S))) (ψ i)] :
    ∃! φ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y),
      (mapHomotopyCategory ((ihom K).map p)).IsHomLift (homMk (g.map (constMaps K S))) φ ∧
        ∀ i, φ ≫ homMk ((l i).map (constMaps K X)) = ψ i := by
  have hx' : p.app _ x' = s := by rw [← g.tgt_eq, ← hfg, Edge.tgt_eq]
  obtain ⟨a, rfl⟩ : ∃ a : (fiber p s : SSet) _⦋0⦌, (fiber p s).ι.app _ a = x' :=
    ⟨fiber.basePoint p hx', by simp⟩
  obtain ⟨b, rfl⟩ : ∃ b : (fiber p s : SSet) _⦋0⦌, (fiber p s).ι.app _ b = y :=
    ⟨fiber.basePoint p hy, by simp⟩
  have hf' := hf.isStronglyCocartesian_homMk_map_constMaps hfg K
  let P := mapHomotopyCategory ((ihom K).map p)
  let F : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ ((fiber p s).ι.app _ a)) :=
    homMk (f.map (constMaps K X))
  choose χ hχ hχ' using fun i ↦ IsStronglyCocartesian.universal_property P
    (homMk (g.map (constMaps K S))) F (homMk ((e i).map (constMaps K S))) _ rfl (ψ i)
  have (i : ι) := (hχ i).1
  obtain ⟨φ, ⟨hφ, hφl⟩, hφ'⟩ := existsUnique_comp_homMk_eq_of_fiber T (hT a b) hl hle χ
  refine ⟨F ≫ φ, ⟨inferInstance, fun i ↦ ?_⟩, ?_⟩
  · rw [Category.assoc]
    exact (congrArg _ (hφl i)).trans (hχ i).2
  · rintro φ₁ ⟨hφ₁, hφ₁l⟩
    obtain ⟨φ₂, ⟨hφ₂, rfl⟩, -⟩ := IsStronglyCocartesian.universal_property P
      (homMk (g.map (constMaps K S))) F (𝟙 _) _ (Category.comp_id _).symm φ₁
    have hl' (i : ι) := (hl i).isStronglyCocartesian_homMk_map_constMaps (hle i) K
    have hφ₂l (i : ι) := hχ' i (φ₂ ≫ homMk ((l i).map (constMaps K X)))
      ⟨inferInstance, (Category.assoc _ _ _).symm.trans (hφ₁l i)⟩
    exact congrArg (F ≫ ·) (hφ' φ₂ ⟨hφ₂, hφ₂l⟩)

end HomotopyCategory

end SSet
