/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Existence of coCartesian transports

Let `p : X ⟶ S` be a coCartesian fibration, `β` an edge of `S` and `g : K ⟶ X` a family of vertices
of `X` over the source of `β`. Then the coCartesian lifts of `β` with sources `g k` can be chosen
compatibly: there is a homotopy `K ⊗ Δ[1] ⟶ X` over `β`, starting at `g`, whose edge at every vertex
of `K` is `p`-coCartesian. Over the vertices of `K` these are coCartesian lifts. A cell `Δ[n + 1]`
of `K` is treated by lifting along a prism whose edge at the vertex `0` is coCartesian
(`SSet.prodStdSimplex.exists_lift_unionProd_horn_zero`).

For the inclusion of the fibre over the source of `β`, this is the existence of a functor of fibres
associated to `β` (`SSet.CoCartesianTransport`).

## Main results

* `SSet.CoCartesianFibration.exists_homotopy_isCoCartesian`: coCartesian lifts in families.
* `SSet.CoCartesianFibration.nonempty_coCartesianTransport`: every edge of the base of a coCartesian
  fibration has a coCartesian transport.

## References

* J. Lurie, *Higher Topos Theory*, Section 2.1.1 and Proposition 3.1.2.1 (coCartesian dual).
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ S}

namespace CoCartesianFibration

/-- Lifting a cell of positive dimension: a family over the boundary of coCartesian lifts of `β`
extends to the simplex, with given start. -/
private lemma exists_lift_boundary_pre [InnerFibration p] (β : Δ[1] ⟶ S) (n : ℕ)
    (t₀ : (∂Δ[n + 1] : SSet.{u}) ⟶ ihomOver p β) (b₀ : Δ[n + 1] ⟶ ihomOver p (Λ[1, 0].ι ≫ β))
    (w₀ : t₀ ≫ ihomOver.pre Λ[1, 0].ι = ∂Δ[n + 1].ι ≫ b₀)
    (h₀ : ∀ z : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv (t₀.app _ z)).val)).IsCoCartesian p) :
    ∃ l : Δ[n + 1] ⟶ ihomOver p β, ∂Δ[n + 1].ι ≫ l = t₀ ∧ l ≫ ihomOver.pre Λ[1, 0].ι = b₀ := by
  have hw : Λ[1, 0].ι ▷ _ ≫ (ihomOver.homEquiv t₀).val =
      _ ◁ ∂Δ[n + 1].ι ≫ (ihomOver.homEquiv b₀).val := by
    rw [← ihomOver.homEquiv_comp_pre_coe, w₀, ihomOver.homEquiv_comp_coe]
  have hpush := Subcomplex.unionProd.isPushout Λ[1, 0] ∂Δ[n + 1]
  let a := hpush.desc (ihomOver.homEquiv t₀).val (ihomOver.homEquiv b₀).val hw
  have he : (Subcomplex.unionProd.ι₁ Λ[1, 0] ∂Δ[n + 1]).app _
      (stdSimplex.edge 1 0 1 (Fin.zero_le _), boundary.edgeZero n) =
        ⟨(stdSimplex.edge 1 0 1 (Fin.zero_le _), stdSimplex.const (n + 1) 0 _), by
          rw [← boundary.edgeZero_val n]
          exact ((Subcomplex.unionProd.ι₁ _ _).app _
            (stdSimplex.edge 1 0 1 (Fin.zero_le _), boundary.edgeZero n)).property⟩ :=
    Subtype.ext (Prod.ext rfl (boundary.edgeZero_val n))
  obtain ⟨L, hL₁, hL₂⟩ := prodStdSimplex.exists_lift_unionProd_horn_zero p a (fst _ _ ≫ β)
    (hpush.hom_ext (by simp [a, (ihomOver.homEquiv t₀).property])
      (by simp [a, (ihomOver.homEquiv b₀).property])) _ (by
      -- The vertical edge at `0` is the edge of the family `t₀` at the vertex `0` of `∂Δ[n + 1]`.
      let z : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm 0, by simp [boundary_obj_eq_univ]⟩
      have hz := h₀ z
      rw [ihomOver.obj₀Equiv_app_coe, yonedaEquiv_comp] at hz
      have h₁ : yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (const z)) =
          (stdSimplex.edge 1 0 1 (Fin.zero_le _), boundary.edgeZero n) :=
        Prod.ext (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> rfl)
          (Subtype.ext (stdSimplex.ext _ _ fun _ ↦ by rw [boundary.edgeZero_val]; rfl))
      refine hz.of_edge_eq ?_
      rw [h₁, Edge.mk'_edge, Edge.mk'_edge, ← he]
      exact congrArg (fun f ↦ f.app _ (stdSimplex.edge 1 0 1 (Fin.zero_le _),
        boundary.edgeZero n)) (hpush.inl_desc _ _ hw).symm)
  refine ⟨ihomOver.homEquiv.symm ⟨L, hL₂⟩, ihomOver.homEquiv.injective (Subtype.ext ?_),
    ihomOver.homEquiv.injective (Subtype.ext ?_)⟩
  · rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, ← Subcomplex.unionProd.ι₁_ι,
      Category.assoc, hL₁, hpush.inl_desc]
  · rw [ihomOver.homEquiv_comp_pre_coe, Equiv.apply_symm_apply, ← Subcomplex.unionProd.ι₂_ι,
      Category.assoc, hL₁, hpush.inr_desc]

/-- **CoCartesian lifts in families.** Let `p : X ⟶ S` be a coCartesian fibration, `e : s ⟶ t` an
edge of `S` and `g : K ⟶ X` a map lying over `s`. There is a homotopy `K ⊗ Δ[1] ⟶ X` over `e`
which starts at `g` and whose edge at every vertex of `K` is `p`-coCartesian. -/
theorem exists_homotopy_isCoCartesian (p : X ⟶ S) [CoCartesianFibration p] {s t : S _⦋0⦌}
    (e : Edge s t) {K : SSet.{u}} (g : K ⟶ X) (hg : g ≫ p = const s) :
    ∃ H : K ⊗ Δ[1] ⟶ X, ι₀ ≫ H = g ∧ H ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge ∧
      ∀ k : K _⦋0⦌, (Edge.mk' (yonedaEquiv
        (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p := by
  let β : Δ[1] ⟶ S := yonedaEquiv.symm e.edge
  have hβ : Λ[1, 0].ι ≫ β = const s := by
    rw [horn_one_ι_eq_const, const_comp, e.yonedaEquiv_symm_edge_app_zero]
  let b : K ⟶ ihomOver p (Λ[1, 0].ι ≫ β) :=
    ihomOver.homEquiv.symm ⟨snd _ _ ≫ g, by rw [Category.assoc, hg, hβ, comp_const, comp_const]⟩
  obtain ⟨l, -, hl, hQ⟩ := exists_lift_of_forall_boundary_succ (ihomOver.pre Λ[1, 0].ι)
    (fun v ↦ (Edge.mk' (yonedaEquiv (ihomOver.obj₀Equiv v).val)).IsCoCartesian p)
    (exists_lift_boundary_pre β) (Subcomplex.ι (⊥ : K.Subcomplex))
    (Subcomplex.isInitialBot.to _) b (Subcomplex.isInitialBot.hom_ext _ _)
    (fun y ↦ y.property.elim) fun k ↦ by
      have hk : p.app _ (g.app _ k) = s := by
        rw [← NatTrans.comp_app_apply, hg]
        simp [SimplexCategory.const_eq_id]
      obtain ⟨y, f, hf, hfe⟩ := exists_isCoCartesian_lift (p := p) (e.ofEq hk.symm rfl)
      refine ⟨ihomOver.obj₀Equiv.symm ⟨yonedaEquiv.symm f.edge, ?_⟩, ?_, ?_⟩
      · rw [yonedaEquiv_symm_comp]
        exact congrArg yonedaEquiv.symm hfe
      · rw [Equiv.apply_symm_apply]
        exact hf.of_edge_eq (Equiv.apply_symm_apply _ _).symm
      · refine ihomOver.obj₀Equiv.injective (Subtype.ext ?_)
        rw [ihomOver.obj₀Equiv_pre_app_coe, Equiv.apply_symm_apply, ihomOver.obj₀Equiv_app_coe,
          Equiv.apply_symm_apply, lift_snd_assoc, const_comp]
        have h : Λ[1, 0].ι ≫ yonedaEquiv.symm f.edge = const (g.app _ k) := by
          rw [horn_one_ι_eq_const, const_comp, f.yonedaEquiv_symm_edge_app_zero]
        exact h
  refine ⟨(β_ _ _).hom ≫ (ihomOver.homEquiv l).val, ?_, ?_, fun k ↦ ?_⟩
  · have h : ι₀ ≫ (β_ _ _).hom = CartesianMonoidalCategory.lift
        (stdSimplex.isTerminalObj₀.from _ ≫ horn.ι 0 1 (by decide)) (𝟙 _) ≫ Λ[1, 0].ι ▷ K :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp [horn_one_ι_eq_const]) (by simp)
    rw [reassoc_of% h, ← ihomOver.homEquiv_comp_pre_coe, hl, Equiv.apply_symm_apply,
      lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, (ihomOver.homEquiv l).property, braiding_hom_fst_assoc]
  · refine (hQ k).of_edge_eq (congrArg yonedaEquiv ?_)
    rw [ihomOver.obj₀Equiv_app_coe, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- Every edge of the base of a coCartesian fibration has a coCartesian transport of the fibres. -/
theorem nonempty_coCartesianTransport (p : X ⟶ S) [CoCartesianFibration p] {s t : S _⦋0⦌}
    (e : Edge s t) : Nonempty (CoCartesianTransport p e) := by
  obtain ⟨H, h₀, hp, hc⟩ := exists_homotopy_isCoCartesian p e (fiber p s).ι (fiber.ι_comp _ _)
  exact ⟨{
    functor := fiber.lift (ι₁ ≫ H) p t (by
      rw [Category.assoc, hp, SSet.Edge.ι₁_snd_yonedaEquiv_symm_edge])
    homotopy := H
    ι₀_homotopy := h₀
    ι₁_homotopy := (fiber.lift_ι _ _ _ _).symm
    homotopy_comp := hp
    isCoCartesian := hc }⟩

end CoCartesianFibration

end SSet
