/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.Isom
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.JoinVertex
import TauCeti.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Composing coCartesian edges with equivalences

Let `p : X ⟶ S` be a map from a quasicategory to a strict Segal simplicial set, such as the nerve of
a category. A composite of a `p`-coCartesian edge `f` with an equivalence `g` is `p`-coCartesian.
The target of a coCartesian lift may thus be replaced by any vertex equivalent to it.

A composition triangle for `f` and `g` is a family of equivalences from `f` to the composite `f'`.
Families of equivalences extend along monomorphisms (`SSet.isom.rlp_evalAt`), so a horn with initial
edge `f'` is equivalent to a horn with initial edge `f`, and a filling of the latter gives one of
the former. Over the strict Segal base, the lifting problem is transported along the same family.

## Main results

* `SSet.Edge.IsCoCartesian.of_compStruct_of_isEquivalence`: a composite of a coCartesian edge with
  an equivalence is coCartesian.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.4.1.5 and 2.4.1.7 (in the dual form of
  Remark 2.4.1.9).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory MorphismProperty
  Opposite Simplicial

namespace SSet

variable {X S : SSet.{u}}

/-- Evaluation `Fun(Δ[1], S) ⟶ S` at the vertex `i` of `Δ[1]`. -/
private noncomputable abbrev ev (S : SSet.{u}) (i : Fin 2) : (ihom Δ[1]).obj S ⟶ S :=
  evalAt (stdSimplex.obj₀Equiv.symm i) S

/-- The tautological homotopy between the two evaluations `Fun(Δ[1], S) ⟶ S`. -/
private noncomputable def evHomotopy (S : SSet.{u}) : SSet.Homotopy (ev S 0) (ev S 1) :=
  .mk' ((β_ _ _).hom ≫ (ihom.ev Δ[1]).app S)
    (by rw [ι₀, lift_braiding_hom_assoc, ev, evalAt_eq])
    (by rw [ι₁, lift_braiding_hom_assoc, ev, evalAt_eq])

private lemma component_evHomotopy_edge (v : ((ihom Δ[1]).obj S) _⦋0⦌) :
    ((evHomotopy S).component v).edge =
      (ihomObj₀Equiv _ S v).app _ (stdSimplex.edge 1 0 1 (Fin.zero_le _)) := by
  -- The homotopy is constructed from this map.
  have h : (evHomotopy S).h = (β_ _ _).hom ≫ (ihom.ev Δ[1]).app S := rfl
  rw [Homotopy.component_edge, ihomObj₀Equiv_apply, h, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply]
  -- Both sides evaluate the degenerate edge at `v` on the edge of `Δ[1]`.
  refine congrArg (((ihom.ev Δ[1]).app S).app _) (Prod.ext ?_ ?_)
  · exact verticalEdge_snd v
  · exact (verticalEdge_fst v).trans
      (const_app_one (W := Δ[1]) v (stdSimplex.edge 1 0 1 (Fin.zero_le _))).symm

open HomotopyCategory in
/-- Let `E` and `E'` be edges of `Fun(Δ[1], S)` with the same endpoints, for `S` strict Segal. If
their source is an equivalence and their first evaluations agree, so do their second evaluations. -/
private lemma δ_zero_eq [S.IsStrictSegal] {v w : ((ihom Δ[1]).obj S) _⦋0⦌} (E E' : Edge v w)
    (hv : v ∈ (isom S).obj _) (h : (ev S 0).app _ E.edge = (ev S 0).app _ E'.edge) :
    (ev S 1).app _ E.edge = (ev S 1).app _ E'.edge := by
  have hc : IsIso (homMk ((evHomotopy S).component v)) := by
    rwa [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, Edge.isEquivalence_iff_of_edge_eq
      ((component_evHomotopy_edge v).trans (Edge.mk'_edge _).symm), ← mem_isom_obj_zero_iff]
  have h' : E.map (ev S 0) = E'.map (ev S 0) := Edge.ext h
  have key := ((evHomotopy S).homMk_map_comp_homMk_component E).symm.trans
    ((congrArg (fun e ↦ homMk e ≫ _) h').trans
      ((evHomotopy S).homMk_map_comp_homMk_component E'))
  exact congrArg Edge.edge (homMk_injective_of_isStrictSegal ((cancel_epi _).1 key))

/-- Let `U` and `V` be simplices of `Fun(Δ[1], S)` agreeing on the horn at `0`, for `S` strict
Segal. If `U` is a family of equivalences and the first evaluations agree, so do the second ones. -/
private lemma comp_ev_one_eq [S.IsStrictSegal] {n : ℕ} {U V : Δ[n + 2] ⟶ (ihom Δ[1]).obj S}
    (hU : Subcomplex.range U ≤ isom S) (hΛ : Λ[n + 2, 0].ι ≫ U = Λ[n + 2, 0].ι ≫ V)
    (h : U ≫ ev S 0 = V ≫ ev S 0) : U ≫ ev S 1 = V ≫ ev S 1 := by
  obtain _ | n := n
  · -- In dimension `2`, only the face opposite to the vertex `0` is missing from the horn.
    have hδ (j : Fin 3) (hj : j ≠ 0) : ((ihom Δ[1]).obj S).δ j (yonedaEquiv U) =
        ((ihom Δ[1]).obj S).δ j (yonedaEquiv V) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 0 j hj,
        Category.assoc, hΛ, Category.assoc]
    refine yonedaEquiv.injective (IsStrictSegal.ext_of_δ_zero_of_δ_last ?_ ?_)
    · let E := Edge.mk' (((ihom Δ[1]).obj S).δ 0 (yonedaEquiv U))
      let E' : Edge _ _ := Edge.mk (x₀ := ((ihom Δ[1]).obj S).δ 1 E.edge)
        (x₁ := ((ihom Δ[1]).obj S).δ 0 E.edge) (((ihom Δ[1]).obj S).δ 0 (yonedaEquiv V))
        ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) _).symm.trans
          ((congrArg _ (hδ 2 (by decide)).symm).trans
            (δ_comp_δ_apply (i := 0) (j := 1) (by decide) _)))
        ((δ_comp_δ_apply (i := 0) (j := 0) (by decide) _).symm.trans
          ((congrArg _ (hδ 1 (by decide)).symm).trans
            (δ_comp_δ_apply (i := 0) (j := 0) (by decide) _)))
      rw [yonedaEquiv_comp, yonedaEquiv_comp, ← δ_naturality_apply, ← δ_naturality_apply]
      refine δ_zero_eq E E' ((isom S).map _ ((isom S).map _ (hU _ ⟨_, rfl⟩))) ?_
      have := congrArg (fun k ↦ S.δ 0 (yonedaEquiv k)) h
      simp only [yonedaEquiv_comp, ← δ_naturality_apply] at this
      exact this
    · rw [yonedaEquiv_comp, yonedaEquiv_comp, ← δ_naturality_apply, ← δ_naturality_apply]
      exact congrArg _ (hδ 2 (by decide))
  · exact IsStrictSegal.hom_ext_of_horn 0 (by rw [reassoc_of% hΛ])

/-- The four sides of the square `Δ[1] ⊗ Δ[1]` are sent by the collapse
`SSet.prodStdSimplex.toVertexJoin` to the edges `0 ⟶ 1`, `0 ⟶ 2` and `1 ⟶ 2` of `Δ[2]` and to the
degenerate edge at `0`. -/
private lemma lift_toVertexJoin_one :
    lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ prodStdSimplex.toVertexJoin.{u} 1 =
        stdSimplex.δ 2 ∧
      lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ prodStdSimplex.toVertexJoin.{u} 1 =
        stdSimplex.δ 1 ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ prodStdSimplex.toVertexJoin.{u} 1 =
        const (stdSimplex.obj₀Equiv.symm 0) ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ prodStdSimplex.toVertexJoin.{u} 1 =
        stdSimplex.δ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun i ↦ ?_
    rw [yonedaEquiv_comp]
    refine (prodStdSimplex.toVertexJoin_app_apply _ _ _).trans ?_
    rw [prodStdSimplex.toVertexJoinOrderHom_apply]
    fin_cases i <;> rfl

open Edge in
/-- For a composite `f'` of `f` and an equivalence `g`, the square with sides `f`, `f'`, the
degenerate edge at the source and `g` is a family of equivalences from `f` to `f'`. -/
private lemma exists_family_isom {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {f' : Edge x z}
    (hg : g.IsEquivalence) (c : CompStruct f g f') :
    ∃ Φ : Δ[1] ⟶ (ihom Δ[1]).obj X, Subcomplex.range Φ ≤ isom X ∧
      Φ ≫ ev X 0 = yonedaEquiv.symm f.edge ∧ Φ ≫ ev X 1 = yonedaEquiv.symm f'.edge := by
  refine ⟨curry ((β_ _ _).hom ≫ prodStdSimplex.toVertexJoin 1 ≫ yonedaEquiv.symm c.simplex),
    (range_le_isom_iff _).2 fun v ↦ ?_, ?_, ?_⟩
  · rw [ihomObj₀Equiv_app, uncurry_curry, lift_braiding_hom_assoc,
      stdSimplex.edge_one_zero_one, ← yonedaEquiv_comp,
      Category.id_comp]
    obtain ⟨j : Fin 2, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [reassoc_of% lift_toVertexJoin_one.2.2.1, const_comp, yonedaEquiv_const_one]
      exact (isEquivalence_iff_of_edge_eq (mk'_edge _)).2 (isEquivalence_id _)
    · rw [reassoc_of% lift_toVertexJoin_one.2.2.2]
      exact (isEquivalence_iff_of_edge_eq (by simp)).2 hg
  · rw [curry_evalAt, lift_braiding_hom_assoc, reassoc_of% lift_toVertexJoin_one.1]
    simp
  · rw [curry_evalAt, lift_braiding_hom_assoc, reassoc_of% lift_toVertexJoin_one.2.1]
    simp

/-- Families of equivalences extend along monomorphisms, with a given extension of their sources or
of their targets. -/
private lemma exists_lift_isom [Quasicategory X] {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (j : Fin 2)
    {a : A ⟶ (ihom Δ[1]).obj X} (ha : Subcomplex.range a ≤ isom X) (b : B ⟶ X)
    (w : a ≫ ev X j = i ≫ b) :
    ∃ l : B ⟶ (ihom Δ[1]).obj X, Subcomplex.range l ≤ isom X ∧ i ≫ l = a ∧ l ≫ ev X j = b := by
  have := isom.rlp_evalAt (C := X) j i (monomorphisms.infer_property i)
  have sq : CommSq (Subcomplex.lift a ha) i ((isom X).ι ≫ ev X j) b :=
    ⟨by rw [Subcomplex.lift_ι_assoc, w]⟩
  exact ⟨sq.lift ≫ (isom X).ι, (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le,
    by rw [sq.fac_left_assoc, Subcomplex.lift_ι], by rw [Category.assoc, sq.fac_right]⟩

/-- A map of simplicial sets preserves families of equivalences. -/
private lemma range_comp_ihom_map_le_isom (p : X ⟶ S) {Z : SSet.{u}} {a : Z ⟶ (ihom Δ[1]).obj X}
    (ha : Subcomplex.range a ≤ isom X) : Subcomplex.range (a ≫ (ihom Δ[1]).map p) ≤ isom S := by
  rw [range_le_isom_iff] at ha ⊢
  intro z
  rw [NatTrans.comp_app_apply, ihomObj₀Equiv_ihom_map_app, NatTrans.comp_app_apply]
  exact (Edge.isEquivalence_iff_of_edge_eq (by simp)).2 ((ha z).map p)

/-- The initial edge of the horn at `0` is a monomorphism `Δ[1] ⟶ Λ[n + 2, 0]`. -/
private lemma mono_hornEdge (n : ℕ) : Mono (yonedaEquiv.symm
    (horn.edge.{u} (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) : Δ[1] ⟶ Λ[n + 2, 0]) := by
  refine Nonsingular.mono' _ ((nonDegenerate_iff_of_mono Λ[n + 2, 0].ι _).1
    ((stdSimplex.mem_nonDegenerate_iff_strictMono _).2 (Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_)))
  obtain rfl := Subsingleton.elim i 0
  exact Fin.zero_lt_one

namespace Edge

/-- **A composite of a coCartesian edge with an equivalence is coCartesian.** Let `p : X ⟶ S` be a
map from a quasicategory to a strict Segal simplicial set, `f` a `p`-coCartesian edge and `g` an
equivalence of `X`. Every composite `f'` of `f` and `g` is `p`-coCartesian. -/
theorem IsCoCartesian.of_compStruct_of_isEquivalence [Quasicategory X] [S.IsStrictSegal]
    {p : X ⟶ S} {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {f' : Edge x z}
    (hf : f.IsCoCartesian p) (hg : g.IsEquivalence) (c : CompStruct f g f') :
    f'.IsCoCartesian p := by
  obtain ⟨Φ, hΦ, hΦ₀, hΦ₁⟩ := exists_family_isom hg c
  refine isCoCartesian_of_hornFilling_zero f' p fun n σ₀ τ hσ₀ hτ ↦ ?_
  have := mono_hornEdge.{u} n
  -- Extend the family `Φ` to a family of equivalences along the horn, with targets `σ₀`.
  have hcard : Finset.card {0, 0, (1 : Fin (n + 3))} ≤ n + 2 := by simp
  obtain ⟨Ψ, hΨ, heΨ, hΨ₁⟩ := exists_lift_isom (yonedaEquiv.symm
    (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) hcard) : Δ[1] ⟶ Λ[n + 2, 0]) 1 hΦ σ₀
    (by rw [hΦ₁, yonedaEquiv_symm_comp, hσ₀])
  obtain ⟨T, -, hΛT, hT₁⟩ := exists_lift_isom Λ[n + 2, 0].ι 1
    (range_comp_ihom_map_le_isom p hΨ) τ
    (by rw [Category.assoc, ihom_map_evalAt, reassoc_of% hΨ₁, hτ])
  -- Fill the horn of sources along `f`, and extend the family over the filler.
  obtain ⟨R₀, hR₀, hR₀p⟩ := hf.exists_lift_horn_zero (Ψ ≫ ev X 0) (by
      rw [← yonedaEquiv.symm.injective.eq_iff, ← yonedaEquiv_symm_comp, reassoc_of% heΨ, hΦ₀])
    (T ≫ ev S 0) (by rw [reassoc_of% hΛT, ihom_map_evalAt, Category.assoc])
  obtain ⟨R, hR, hΛR, hRev⟩ := exists_lift_isom Λ[n + 2, 0].ι 0 hΨ R₀ hR₀.symm
  refine ⟨R ≫ ev X 1, by rw [reassoc_of% hΛR, hΨ₁], ?_⟩
  rw [Category.assoc, ← ihom_map_evalAt, ← Category.assoc, ← hT₁]
  exact comp_ev_one_eq (range_comp_ihom_map_le_isom p hR) (by rw [reassoc_of% hΛR, hΛT])
    (by rw [Category.assoc, ihom_map_evalAt, reassoc_of% hRev, hR₀p])

end Edge

end SSet
