/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Parametrized
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Equivalences in functor quasicategories are detected pointwise

Let `C` be a quasicategory and `K` a simplicial set. An edge `α : F ⟶ G` of the functor
quasicategory `Fun(K, C) = (ihom K).obj C` is a natural transformation between two maps `K ⟶ C`,
and its component at a vertex `x` of `K` is its image under evaluation at `x`
(`SSet.evalAt x C`). The main result of this file is that `α` is an equivalence of `Fun(K, C)`
exactly when all of its components are equivalences of `C`. This is the input for treating
natural transformations with invertible components as equivalences of functors, as needed for
mapping spaces of functor quasicategories and for the comparison of categorical equivalences with
fully faithful and essentially surjective maps. In particular, the edge of `Fun(N A, X)` induced
by a natural transformation of functors `A ⥤ B` and a map `N B ⟶ X` is an equivalence exactly when
the map sends the components of the natural transformation to equivalences.

The proof uses Joyal's characterization of equivalences by special outer horns
(`SSet.Edge.isEquivalence_iff_hornFilling_zero`): a horn `Λ[m + 2, 0] ⟶ Fun(K, C)` with initial
edge `α` is a family of horns of `C` parametrized by `K`, and the initial edge of the horn at `x`
is the component of `α` at `x`. Such families can be filled when every member has an invertible
initial edge, by the parametrized form of Joyal's theorem
(`SSet.Quasicategory.exists_lift_pre_horn_zero`).

## Main results

* `SSet.Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt`: an edge of `Fun(K, C)` is an
  equivalence exactly when its components at all vertices of `K` are.
* `CategoryTheory.NatTrans.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff`: the edge
  of `Fun(N A, X)` induced by a natural transformation `θ` and a map `L : N B ⟶ X` is an
  equivalence exactly when `L` sends every component of `θ` to an equivalence.
* `CategoryTheory.NatTrans.exists_isEquivalence_nerveMap_comp_comp`: a natural transformation
  `ι ⋙ Q ⟶ 𝟭` with components inverted by `L₀` turns an equivalence `L ≫ h ≃ nerveMap Q ≫ L₀`
  into an equivalence `nerveMap ι ≫ L ≫ h ≃ L₀`.

## References

* J. Lurie, *Kerodon*, Theorem 4.4.4.4.
* A. Joyal, *Quasi-categories and Kan complexes*, J. Pure Appl. Algebra 175 (2002).
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

variable {C : SSet.{u}}

namespace Edge

/-- **Equivalences of functors are detected pointwise** (Kerodon Theorem 4.4.4.4). Let `C` be a
quasicategory and `K` a simplicial set. An edge `α` of the functor quasicategory `Fun(K, C)`, that
is a natural transformation between maps `K ⟶ C`, is an equivalence exactly when its component
at every vertex `x` of `K`, its image under evaluation at `x`, is an equivalence of `C`. -/
theorem isEquivalence_iff_forall_isEquivalence_map_evalAt [Quasicategory C] {K : SSet.{u}}
    {F G : ((ihom K).obj C) _⦋0⦌} (α : Edge F G) :
    α.IsEquivalence ↔ ∀ x : K _⦋0⦌, (α.map (evalAt x C)).IsEquivalence := by
  refine ⟨fun h x ↦ h.map _, fun h ↦ (isEquivalence_iff_hornFilling_zero α).2 fun m σ₀ hσ₀ ↦ ?_⟩
  -- The horn `σ₀` of `Fun(K, C)` is a family of horns of `C` parametrized by `K`; the horn at a
  -- vertex `x` is `σ₀` followed by evaluation at `x`, whose initial edge is `α` at `x`.
  let φ : K ⟶ (ihom (Λ[m + 2, 0] : SSet.{u})).obj C := ihomSwapEquiv _ _ _ σ₀
  obtain ⟨l, -, hl⟩ := Quasicategory.exists_lift_pre_horn_zero (initial.to K) (initial.to _) φ
    (initial.hom_ext _ _) fun x ↦ (isEquivalence_iff_of_edge_eq (e := Edge.mk' _)
      (e' := α.map (evalAt x C)) (by
        rw [ihomObj₀Equiv_ihomSwapEquiv_app]; exact congrArg ((evalAt x C).app _) hσ₀)).2 (h x)
  refine ⟨ihomSwapEquiv _ _ _ l, ?_⟩
  rw [← ihomSwapEquiv_comp_pre_app, hl, ← ihomSwapEquiv_symm, Equiv.symm_apply_apply]

end Edge

end SSet

namespace CategoryTheory.NatTrans

open SSet

section

variable {A B : Type u} [Category.{v} A] [Category.{v} B] {F G : A ⥤ B}

/-- The edge of the functor quasicategory `Fun(N A, X)` from `nerveMap F ≫ L` to `nerveMap G ≫ L`
induced by a natural transformation `θ : F ⟶ G` and a map `L : N B ⟶ X` to a quasicategory is an
equivalence exactly when `L` sends every component of `θ` to an equivalence of `X`. -/
theorem isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff (θ : F ⟶ G)
    {X : SSet.{max u v}} [Quasicategory X] (L : nerve B ⟶ X) :
    ((ihomEdgeEquiv _ _).symm (θ.nerveHomotopy.postcomp L)).IsEquivalence ↔
      ∀ a, ((nerve.edgeMk (θ.app a)).map L).IsEquivalence := by
  -- The component at a vertex `x` is the image under `L` of the vertical edge over `x`.
  have hx (x : (nerve A) _⦋0⦌) :
      (((ihomEdgeEquiv _ _).symm (θ.nerveHomotopy.postcomp L)).map (evalAt x X)).edge =
        L.app _ (θ.nerveHomotopy.h.app _ (verticalEdge x)) := by
    rw [ihomEdgeEquiv_symm_map_evalAt_edge, Homotopy.postcomp_h, ← yonedaEquiv_lift_const_id]
    -- `yonedaEquiv_comp`, twice, which holds by `rfl`.
    rfl
  rw [Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt]
  refine (nerveEquiv.symm.forall_congr fun a ↦ Edge.isEquivalence_iff_of_edge_eq ?_).symm
  exact (Edge.map_edge _ _).trans
    ((congrArg (L.app _) (nerveHomotopy_h_app_verticalEdge θ a)).symm.trans (hx _).symm)

end

variable {D₀ D : Type u} [Category.{v} D₀] [Category.{v} D] {X₀ X : SSet.{max u v}}
  {L₀ : nerve D₀ ⟶ X₀} {L : nerve D ⟶ X}

/-- Let `ι : D₀ ⥤ D` and `Q : D ⥤ D₀` be functors and `η : ι ⋙ Q ⟶ 𝟭 D₀` a natural transformation
whose components a map `L₀ : N D₀ ⟶ X₀` to a quasicategory sends to equivalences. If `L ≫ h` is
equivalent to `nerveMap Q ≫ L₀` in `Fun(N D, X₀)`, then `nerveMap ι ≫ L ≫ h` is equivalent to `L₀`
in `Fun(N D₀, X₀)`. -/
theorem exists_isEquivalence_nerveMap_comp_comp [Quasicategory X₀] {ι : D₀ ⥤ D}
    {Q : D ⥤ D₀} (η : ι ⋙ Q ⟶ 𝟭 D₀) (hη : ∀ a, ((nerve.edgeMk (η.app a)).map L₀).IsEquivalence)
    {h : X ⟶ X₀}
    (β : Edge ((ihomObj₀Equiv _ _).symm (L ≫ h)) ((ihomObj₀Equiv _ _).symm (nerveMap Q ≫ L₀)))
    (hβ : β.IsEquivalence) :
    ∃ β' : Edge ((ihomObj₀Equiv _ _).symm ((nerveMap ι ≫ L) ≫ h)) ((ihomObj₀Equiv _ _).symm L₀),
      β'.IsEquivalence := by
  obtain ⟨i⟩ := HomotopyCategory.nonempty_iso_mk_iff.2
    ⟨β.map ((pre (nerveMap ι)).app X₀), hβ.map _⟩
  obtain ⟨j⟩ := HomotopyCategory.nonempty_iso_mk_iff.2
    ⟨_, (η.isEquivalence_ihomEdgeEquiv_symm_nerveHomotopy_postcomp_iff L₀).2 hη⟩
  simp only [pre_app_app_ihomObj₀Equiv_symm] at i
  simp only [Functor.nerveMap_comp, TauCeti.nerveMap_id, Category.assoc, Category.id_comp] at j
  exact HomotopyCategory.nonempty_iso_mk_iff.1 ⟨eqToIso (by rw [Category.assoc]) ≪≫ i ≪≫ j⟩

end CategoryTheory.NatTrans
