/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Extension
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Horn filling along coCartesian edges

Let `p : X ⟶ S` be a map of simplicial sets. An edge `f : x ⟶ y` of `X` is `p`-coCartesian when
the map of coslices `X_{f/} ⟶ X_{x/} ×_{S_{p x/}} S_{p f/}` is a trivial fibration. Through the
pushout-join description of outer horns, this says that horns `Λ[n + 2, 0] ⟶ X` whose initial
edge is `f` can be filled over every `(n + 2)`-simplex of `S` (HTT Remark 2.4.1.4).

This file proves this horn filling and its form for prisms: for an inner fibration `p`, maps
`(Λ[m + 1, 0] ⊗ Δ[n]) ∪ (Δ[m + 1] ⊗ ∂Δ[n]) ⟶ X` which are defined on the vertical edge
`(0, 0) ⟶ (1, 0)` and send it to a `p`-coCartesian edge lift to `Δ[m + 1] ⊗ Δ[n]`. Mathlib's
regular pairing of Moss for this inclusion attaches inner horns, which lift along the inner
fibration `p`, and horns `Λ[d + 2, 0]` whose initial edge is this vertical edge
(`SSet.prodStdSimplex.pairingCore.Type₁.map_edge_of_index_eq_zero`), which lift along coCartesian
edges. Over a point, the coCartesian edges of a quasicategory are its
equivalences, and this is the prism form of Joyal's theorem on special outer horns
(`SSet.prodStdSimplex.exists_ext_unionProd_horn_zero`).

The prism form gives the parametrized form of horn filling: families of horns `Λ[m + 2, 0] ⟶ X`
over a family of simplices of `S`, parametrized by a simplicial set, whose initial edges are
`p`-coCartesian, can be filled over that family compatibly with a filling given over a simplicial
subset of the parameter space. By Mathlib's description of the trivial fibrations as the maps
lifting against boundary inclusions (`SSet.rlp_monomorphisms`), it suffices to treat the families
parametrized by `Δ[n]` with given filling over `∂Δ[n]`, which is lifting along the prism
`(Λ[m + 2, 0] ⊗ Δ[n]) ∪ (Δ[m + 2] ⊗ ∂Δ[n]) ⟶ Δ[m + 2] ⊗ Δ[n]`. Its case over a point is the
parametrized form of Joyal's theorem, `SSet.Quasicategory.exists_lift_pre_horn_zero`.

## Main results

* `SSet.Edge.IsCoCartesian.exists_lift_horn_zero`: horns `Λ[n + 2, 0]` whose initial edge is
  `p`-coCartesian lift along `p`.
* `SSet.Edge.IsCoCartesian.of_map_fullEnhancedSubcategory_ι`: an edge of a full enhanced
  subcategory whose image is `p`-coCartesian is coCartesian for the restriction of `p`.
* `SSet.Edge.isEquivalence_iff_isCoCartesian`: the edges of a quasicategory which are coCartesian
  over a point are its equivalences.
* `SSet.prodStdSimplex.exists_lift_unionProd_horn_zero`: lifting along the prism
  `(Λ[m + 1, 0] ⊗ Δ[n]) ∪ (Δ[m + 1] ⊗ ∂Δ[n]) ⟶ Δ[m + 1] ⊗ Δ[n]` against an inner fibration,
  when the vertical edge `(0, 0) ⟶ (1, 0)` lies in the domain and is sent to a coCartesian edge.
* `SSet.exists_lift_ihom_pre_horn_zero`: for an inner fibration `p : X ⟶ S`, over the horns whose
  initial edge is `p`-coCartesian, the map
  `Fun(Δ[m + 2], X) ⟶ Fun(Λ[m + 2, 0], X) ×_{Fun(Λ[m + 2, 0], S)} Fun(Δ[m + 2], S)` has the right
  lifting property with respect to monomorphisms.
* `SSet.exists_lift_ihomOver_pre_horn_zero`: for an inner fibration `p : X ⟶ S` and
  `β : Δ[m + 2] ⟶ S`, over the horns whose initial edge is `p`-coCartesian, restriction
  `Fun_S(Δ[m + 2], X) ⟶ Fun_S(Λ[m + 2, 0], X)` of functors over `β` has the right lifting property
  with respect to monomorphisms.
* `SSet.exists_lift_tensor_horn_zero`: families of horns `Λ[m + 2, 0]` with coCartesian initial
  edges, parametrized by a simplicial set, lift along an inner fibration.
* `SSet.Homotopy.exists_lift_stdSimplex_two_of_isCoCartesian`: a family of lifts parametrized by a
  simplicial set factors through a family of coCartesian lifts with the same initial map.

## References

* J. Lurie, *Higher Topos Theory*, Remark 2.4.1.4 and Proposition 2.4.1.5 (in the dual form of
  Remark 2.4.1.9).
* J. Lurie, *Kerodon*, proof of Theorem 4.4.4.4 (the parametrized horn filling).
* S. Moss, *Another approach to the Kan-Quillen model structure*, J. Homotopy Relat. Struct. 15
  (2020).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

universe u

namespace SSet

namespace Edge

variable {X S : SSet.{u}} {x y : X _⦋0⦌}

/-- **Horn filling along a coCartesian edge** (HTT Remark 2.4.1.4). Let `f` be a `p`-coCartesian
edge for `p : X ⟶ S`. A horn `Λ[n + 2, 0] ⟶ X` whose initial edge, from `0` to `1`, is `f`, lying
over an `(n + 2)`-simplex `τ` of `S`, extends to an `(n + 2)`-simplex of `X` over `τ`. -/
theorem IsCoCartesian.exists_lift_horn_zero {f : Edge x y} {p : X ⟶ S} (hf : f.IsCoCartesian p)
    {n : ℕ} (σ₀ : (Λ[n + 2, 0] : SSet) ⟶ X)
    (hσ₀ : σ₀.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) = f.edge)
    (τ : Δ[n + 2] ⟶ S) (hτ : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ τ) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  -- Reversing the vertices, this is horn filling along the Cartesian edge of `Xᵒᵖ` reversing
  -- `f` (`SSet.Edge.IsCartesian.exists_lift_horn_last`).
  -- Reversal identifies the opposite of `Λ[n + 2, 0]` with `Λ[n + 2, Fin.last (n + 2)]`.
  let ε : (Λ[n + 2, Fin.rev 0] : SSet.{u}) ≅ Λ[n + 2, Fin.last (n + 2)] :=
    Subcomplex.eqToIso (by rw [Fin.rev_zero])
  have hε : ε.inv ≫ Λ[n + 2, Fin.rev 0].ι = Λ[n + 2, Fin.last (n + 2)].ι := by simp [ε]
  have hε' : Λ[n + 2, Fin.rev 0].ι = ε.hom ≫ Λ[n + 2, Fin.last (n + 2)].ι := by simp [ε]
  have hedge : ε.inv.app _ (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
      (Fin.last (n + 2)) (Fin.le_last _) (by simp)) =
      horn.edge (n + 2) (Fin.rev 0) (Fin.rev 1) (Fin.rev 0) (Fin.rev_anti (Fin.zero_le _))
        (by simpa using Finset.card_le_two.trans (by omega)) :=
    -- Both are the edge of `Δ[n + 2]` from `n + 1` to `n + 2`: `Fin.rev 1` and `Fin.rev 0` are
    -- `n + 1` and `n + 2` by definition.
    Subtype.ext rfl
  obtain ⟨σ', hσ', hσ'p⟩ := ((isCoCartesian_iff_isCartesian_opEquiv f p).1 hf).exists_lift_horn_last
    (ε.inv ≫ (horn.opIso (n + 2) 0).inv ≫ opFunctor.map σ₀) (by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hedge,
        horn.opIso_inv_app_edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)]
      simp [opFunctor_map, hσ₀])
    ((stdSimplex.opIso ⦋n + 2⦌).inv ≫ opFunctor.map τ) (by
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, hτ, Functor.map_comp,
        horn.opIso_inv_opFunctor_map_ι_assoc, reassoc_of% hε])
  refine ⟨opFunctor.preimage ((stdSimplex.opIso ⦋n + 2⦌).hom ≫ σ'), opFunctor.map_injective ?_,
    opFunctor.map_injective ?_⟩
  · rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, ← horn.opIso_hom_ι,
      Category.assoc, hε', Category.assoc, hσ', Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  · rw [Functor.map_comp, Functor.map_preimage, Category.assoc, hσ'p, Iso.hom_inv_id_assoc]

/-- An edge of a full enhanced subcategory of `X` is coCartesian for the restriction of
`q : X ⟶ S` as soon as its image in `X` is `q`-coCartesian: a horn `Λ[n + 2, 0]` of the
subcategory is filled in `X`, and the filler has all its vertices in the subcategory. -/
lemma IsCoCartesian.of_map_fullEnhancedSubcategory_ι {P : X _⦋0⦌ → Prop} {q : X ⟶ S}
    {a b : (X.fullEnhancedSubcategory P : SSet) _⦋0⦌} {f : Edge a b}
    (hf : (f.map (X.fullEnhancedSubcategory P).ι).IsCoCartesian q) :
    f.IsCoCartesian ((X.fullEnhancedSubcategory P).ι ≫ q) := by
  refine isCoCartesian_of_hornFilling_zero f _ fun n σ₀ τ hσ₀ hτ ↦ ?_
  obtain ⟨σ, hσ, hστ⟩ := hf.exists_lift_horn_zero (σ₀ ≫ (X.fullEnhancedSubcategory P).ι)
    (by simp [hσ₀]) τ (by simpa using hτ)
  -- Every vertex of `Δ[n + 2]` lies in the horn, so the filler factors through the subcategory.
  have sq : CommSq σ₀ Λ[n + 2, 0].ι (X.fullEnhancedSubcategory P).ι σ := ⟨hσ.symm⟩
  have := hasLiftingProperty_fullEnhancedSubcategory_ι P Λ[n + 2, 0].ι
    fun y ↦ ⟨⟨y, by simp⟩, rfl⟩
  exact ⟨sq.lift, sq.fac_left, by rw [← Category.assoc, sq.fac_right, hστ]⟩


/-- **An edge of a quasicategory is an equivalence exactly when it is coCartesian over a point**
(HTT Proposition 2.4.1.5 over a point, in the dual form of Remark 2.4.1.9): for the map `p` to a
terminal simplicial set, the `p`-coCartesian edges are the equivalences. -/
theorem isEquivalence_iff_isCoCartesian [Quasicategory X] (f : Edge x y) (p : X ⟶ S)
    (hS : IsTerminal S) : f.IsEquivalence ↔ f.IsCoCartesian p := by
  rw [isCoCartesian_iff_isCartesian_opEquiv, ← isEquivalence_iff_isCartesian _ _
    (hS.isTerminalObj opFunctor), isEquivalence_opEquiv_iff]

end Edge

namespace prodStdSimplex

open Subcomplex

variable {X S : SSet.{u}}

/-- **Lifting along a prism with a coCartesian initial vertical edge.** Let `p : X ⟶ S` be an
inner fibration. A map `(Λ[m + 1, 0] ⊗ Δ[n]) ∪ (Δ[m + 1] ⊗ ∂Δ[n]) ⟶ X` over
`b : Δ[m + 1] ⊗ Δ[n] ⟶ S` lifts to a map `Δ[m + 1] ⊗ Δ[n] ⟶ X` over `b` provided that the vertical
edge `(0, 0) ⟶ (1, 0)` lies in its domain and is sent to a `p`-coCartesian edge. The edge lies in
`Λ[m + 1, 0] ⊗ Δ[n]` when `1 ≤ m` and in `Δ[m + 1] ⊗ ∂Δ[n]` when `1 ≤ n`. -/
theorem exists_lift_unionProd_horn_zero (p : X ⟶ S) [InnerFibration p] {m n : ℕ}
    (a : (unionProd Λ[m + 1, 0] ∂Δ[n] : SSet.{u}) ⟶ X) (b : Δ[m + 1] ⊗ Δ[n] ⟶ S)
    (hab : a ≫ p = (unionProd Λ[m + 1, 0] ∂Δ[n]).ι ≫ b)
    (hmem : (stdSimplex.edge (m + 1) 0 1 (Fin.zero_le _), stdSimplex.const n 0 _) ∈
      (unionProd Λ[m + 1, 0] ∂Δ[n]).obj (Opposite.op ⦋1⦌))
    (ha : (Edge.mk' (a.app _ ⟨_, hmem⟩)).IsCoCartesian p) :
    ∃ l : Δ[m + 1] ⊗ Δ[n] ⟶ X, (unionProd Λ[m + 1, 0] ∂Δ[n]).ι ≫ l = a ∧ l ≫ p = b := by
  -- Moss's regular pairing for the inclusion attaches inner horns, which lift along the inner
  -- fibration `p`, and horns `Λ[d + 2, 0]` whose initial edge is the vertical edge
  -- `(0, 0) ⟶ (1, 0)`, which lift along coCartesian edges.
  refine (pairingCore (0 : Fin (m + 1)) n).exists_lift_of_hornFilling p a b hab
    fun s B hB g hg hgp σ₀ hσ₀ ↦ ?_
  have hτ : (σ₀ ≫ g) ≫ p = Λ[(pairingCore (0 : Fin (m + 1)) n).dim s + 1,
      (pairingCore (0 : Fin (m + 1)) n).index s].ι ≫
        yonedaEquiv.symm ((pairingCore (0 : Fin (m + 1)) n).simplex s) ≫ b := by
    rw [Category.assoc, hgp, ← Category.assoc σ₀, hσ₀, Category.assoc]
  by_cases hs : s.index = 0
  · -- The type (I) simplex starts with the vertical edge `(0, 0) ⟶ (1, 0)`, and it has
    -- dimension at least `2`.
    obtain ⟨d, hd⟩ := s.exists_dim_eq_add_one hmem
    -- The initial edge of the horn is the vertical edge `(0, 0) ⟶ (1, 0)` of the prism, which
    -- lies in the domain of `a`, where `g` is `a`.
    have hedge (H) : (σ₀ ≫ g).app _ (horn.edge (s.d + 1) _ 0 1 (Fin.zero_le _) H) =
        a.app _ ⟨_, hmem⟩ := by
      have he : σ₀.app _ (horn.edge (s.d + 1) _ 0 1 (Fin.zero_le _) H) =
          (Subcomplex.homOfLE hB).app _ ⟨_, hmem⟩ := by
        apply Subtype.ext
        exact (congrArg (fun f ↦ f.app _ (horn.edge (s.d + 1) _ 0 1 (Fin.zero_le _) H))
          hσ₀).trans (s.map_edge_of_index_eq_zero hs)
      exact (congrArg (g.app _) he).trans (congrArg (fun f ↦ f.app _
        (⟨_, hmem⟩ : (unionProd Λ[m + 1, 0] ∂Δ[n] : SSet.{u}) _⦋1⦌)) hg)
    -- The horn of the pairing has dimension `s.d + 1` and index `s.index.castSucc`, which are
    -- `d + 2` and `0` only propositionally; `key` generalizes them so that substituting `hd` and
    -- `hs` puts the horn in the form `Λ[d + 2, 0]` required by `exists_lift_horn_zero`.
    have key : ∀ (N : ℕ) (i : Fin (N + 2)) (_ : N = d + 1) (_ : i = 0)
        (φ : (Λ[N + 1, i] : SSet) ⟶ X) (τ : Δ[N + 1] ⟶ S), φ ≫ p = Λ[N + 1, i].ι ≫ τ →
        (∀ H, (Edge.mk' (φ.app _ (horn.edge (N + 1) i 0 1 (Fin.zero_le _) H))).IsCoCartesian p) →
        ∃ σ : Δ[N + 1] ⟶ X, Λ[N + 1, i].ι ≫ σ = φ ∧ σ ≫ p = τ := by
      rintro N i rfl rfl φ τ hφ H
      exact (H (by simp)).exists_lift_horn_zero φ rfl τ hφ
    exact key s.d s.index.castSucc hd (by simp [hs]) (σ₀ ≫ g) _ hτ fun H ↦
      ha.of_edge_eq (hedge H).symm
  · -- An inner horn lifts along the inner fibration `p`.
    have h0 : 0 < s.index.castSucc := by
      rw [Fin.pos_iff_ne_zero, Ne, Fin.castSucc_eq_zero_iff]
      exact hs
    have := (mem_innerFibrations p) _
      (horn_ι_mem_innerHornInclusions h0 (Fin.castSucc_lt_last s.index))
    let sq : CommSq (σ₀ ≫ g) Λ[s.d + 1, s.index.castSucc].ι p
      (yonedaEquiv.symm (s.x.cast s.hd).simplex ≫ b) := ⟨hτ⟩
    obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (this.sq_hasLift sq).exists_lift
    exact ⟨l, hl₁, hl₂⟩

end prodStdSimplex

section relative

variable {X S : SSet.{u}} (p : X ⟶ S) {m : ℕ}

/-- The boundary case of `SSet.exists_lift_ihom_pre_horn_zero`, in uncurried form: maps `t₀` on
`Δ[m + 2] ⊗ ∂Δ[n]` and `b₀` on `Λ[m + 2, 0] ⊗ Δ[n]` which agree on the intersection and lie over
`τ₀` extend to a map `Δ[m + 2] ⊗ Δ[n] ⟶ X` over `τ₀`. This is the lifting problem along the
inclusion of `(Λ[m + 2, 0] ⊗ Δ[n]) ∪ (Δ[m + 2] ⊗ ∂Δ[n])` in the prism. -/
private lemma exists_lift_boundary_pre_horn_zero [InnerFibration p] {n : ℕ}
    (t₀ : Δ[m + 2] ⊗ (∂Δ[n] : SSet.{u}) ⟶ X) (b₀ : (Λ[m + 2, 0] : SSet.{u}) ⊗ Δ[n] ⟶ X)
    (τ₀ : Δ[m + 2] ⊗ Δ[n] ⟶ S) (hw : Λ[m + 2, 0].ι ▷ _ ≫ t₀ = _ ◁ ∂Δ[n].ι ≫ b₀)
    (ht₀ : t₀ ≫ p = _ ◁ ∂Δ[n].ι ≫ τ₀) (hb₀ : b₀ ≫ p = Λ[m + 2, 0].ι ▷ _ ≫ τ₀)
    (hv : (Edge.mk' ((lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ b₀).app _
      (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsCoCartesian p) :
    ∃ L : Δ[m + 2] ⊗ Δ[n] ⟶ X, _ ◁ ∂Δ[n].ι ≫ L = t₀ ∧ Λ[m + 2, 0].ι ▷ _ ≫ L = b₀ ∧
      L ≫ p = τ₀ := by
  have hpush := Subcomplex.unionProd.isPushout Λ[m + 2, 0] ∂Δ[n]
  obtain ⟨L, hL₁, hL₂⟩ := prodStdSimplex.exists_lift_unionProd_horn_zero p (hpush.desc t₀ b₀ hw) τ₀
    (hpush.hom_ext (by simp [ht₀]) (by simp [hb₀]))
    ((Subcomplex.unionProd.ι₂ _ _).app _
      (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp), stdSimplex.const n 0 _)).property (by
      have h₁ : (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0))).app _
          (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
          (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp), stdSimplex.const n 0 _) := by
        rw [lift_id_const_app_one, Edge.id_edge, SimplicialObject.σ_def,
          stdSimplex.obj₀Equiv_symm_apply, stdSimplex.map_const]
      exact hv.of_edge_eq ((congrArg (b₀.app _) h₁).trans
        (congrArg (fun (f : (Λ[m + 2, 0] : SSet.{u}) ⊗ Δ[n] ⟶ X) ↦ f.app _
          (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp), stdSimplex.const n 0 _))
            (hpush.inr_desc t₀ b₀ hw)).symm))
  refine ⟨L, ?_, ?_, hL₂⟩
  · rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hL₁, hpush.inl_desc]
  · rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, hL₁, hpush.inr_desc]

/-- **Lifting along horns with coCartesian initial edges, parametrized.** Let `p : X ⟶ S` be an
inner fibration. Over the horns `Λ[m + 2, 0] ⟶ X` whose initial edge is `p`-coCartesian, the map
`Fun(Δ[m + 2], X) ⟶ Fun(Λ[m + 2, 0], X) ×_{Fun(Λ[m + 2, 0], S)} Fun(Δ[m + 2], S)` has the right
lifting property with respect to every monomorphism `i : Y ⟶ Z`: a family `b` of such horns
parametrized by `Z`, lying over a family `τ` of simplices of `S`, whose restriction to `Y` is filled
over `τ`, has a filling over `τ` extending the given one. -/
theorem exists_lift_ihom_pre_horn_zero [InnerFibration p] {Y Z : SSet.{u}} (i : Y ⟶ Z)
    [Mono i] (t : Y ⟶ (ihom Δ[m + 2]).obj X) (b : Z ⟶ (ihom (Λ[m + 2, 0] : SSet.{u})).obj X)
    (τ : Z ⟶ (ihom Δ[m + 2]).obj S) (w : t ≫ (pre Λ[m + 2, 0].ι).app X = i ≫ b)
    (ht : t ≫ (ihom _).map p = i ≫ τ) (hb : b ≫ (ihom _).map p = τ ≫ (pre Λ[m + 2, 0].ι).app S)
    (hZ : ∀ z : Z _⦋0⦌, (Edge.mk' ((ihomObj₀Equiv _ X (b.app _ z)).app _
      (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsCoCartesian p) :
    ∃ l : Z ⟶ (ihom Δ[m + 2]).obj X, i ≫ l = t ∧ l ≫ (pre Λ[m + 2, 0].ι).app X = b ∧
      l ≫ (ihom _).map p = τ := by
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_forall_boundary
    (pullback.lift ((pre Λ[m + 2, 0].ι).app X) ((ihom Δ[m + 2]).map p)
      ((pre Λ[m + 2, 0].ι).naturality p).symm)
    (fun v ↦ (Edge.mk' ((ihomObj₀Equiv _ X ((pullback.fst ((ihom (Λ[m + 2, 0] : SSet.{u})).map p)
      ((pre Λ[m + 2, 0].ι).app S)).app _ v)).app _
      (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsCoCartesian p)
    (fun n t₀ b₀ w₀ hb₀ ↦ by
      have w₁ : t₀ ≫ (pre Λ[m + 2, 0].ι).app X = ∂Δ[n].ι ≫ b₀ ≫ pullback.fst _ _ := by
        simpa using w₀ =≫ pullback.fst _ _
      have w₂ : t₀ ≫ (ihom _).map p = ∂Δ[n].ι ≫ b₀ ≫ pullback.snd _ _ := by
        simpa using w₀ =≫ pullback.snd _ _
      obtain ⟨L, hL₁, hL₂, hL₃⟩ := exists_lift_boundary_pre_horn_zero p (uncurry t₀)
        (uncurry (b₀ ≫ pullback.fst _ _)) (uncurry (b₀ ≫ pullback.snd _ _))
        (by rw [← uncurry_pre_app, w₁, uncurry_natural_left])
        (by rw [← uncurry_natural_right, w₂, uncurry_natural_left])
        (by rw [← uncurry_natural_right, ← uncurry_pre_app, Category.assoc, pullback.condition,
          Category.assoc])
        (by
          rw [← ihomObj₀Equiv_app]
          exact hb₀ (stdSimplex.obj₀Equiv.symm 0))
      refine ⟨curry L, ?_, pullback.hom_ext ?_ ?_⟩
      · rw [← curry_natural_left, hL₁, curry_uncurry]
      · rw [Category.assoc, pullback.lift_fst, curry_pre_app, hL₂, curry_uncurry]
      · rw [Category.assoc, pullback.lift_snd, ← curry_natural_right, hL₃, curry_uncurry])
    i t (pullback.lift b τ hb)
    (pullback.hom_ext (by simpa using w) (by simpa using ht))
    (fun z ↦ by
      rw [← NatTrans.comp_app_apply, pullback.lift_fst]
      exact hZ z)
  exact ⟨l, hl, by simpa using hl' =≫ pullback.fst _ _, by simpa using hl' =≫ pullback.snd _ _⟩

/-- **Lifting along horns with coCartesian initial edges, over a fixed simplex.** Let `p : X ⟶ S` be
an inner fibration and `β : Δ[m + 2] ⟶ S`. Over the horns `Λ[m + 2, 0] ⟶ X` over `β` whose initial
edge is `p`-coCartesian, restriction `Fun_S(Δ[m + 2], X) ⟶ Fun_S(Λ[m + 2, 0], X)` of functors over
`β` has the right lifting property with respect to every monomorphism `i : Y ⟶ Z`. This is
`SSet.exists_lift_ihom_pre_horn_zero` for the constant family of simplices of `S` at `β`. -/
theorem exists_lift_ihomOver_pre_horn_zero [InnerFibration p] (β : Δ[m + 2] ⟶ S) {Y Z : SSet.{u}}
    (i : Y ⟶ Z) [Mono i] (t : Y ⟶ ihomOver p β) (b : Z ⟶ ihomOver p (Λ[m + 2, 0].ι ≫ β))
    (w : t ≫ ihomOver.pre Λ[m + 2, 0].ι = i ≫ b)
    (hb : ∀ z : Z _⦋0⦌, (Edge.mk' ((ihomOver.obj₀Equiv (b.app _ z)).val.app _
      (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsCoCartesian p) :
    ∃ l : Z ⟶ ihomOver p β, i ≫ l = t ∧ l ≫ ihomOver.pre Λ[m + 2, 0].ι = b := by
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_ihom_pre_horn_zero p i
    (curry (ihomOver.homEquiv t).val) (curry (ihomOver.homEquiv b).val) (curry (fst _ _ ≫ β))
    (by rw [curry_pre_app, ← ihomOver.homEquiv_comp_pre_coe, w, ihomOver.homEquiv_comp_coe,
      curry_natural_left])
    (by rw [← curry_natural_right, (ihomOver.homEquiv t).property, ← curry_natural_left,
      whiskerLeft_fst_assoc])
    (by rw [← curry_natural_right, (ihomOver.homEquiv b).property, curry_pre_app,
      whiskerRight_fst_assoc])
    (fun z ↦ by
      rw [ihomObj₀Equiv_app, uncurry_curry, ← ihomOver.obj₀Equiv_app_coe]
      exact hb z)
  refine ⟨ihomOver.homEquiv.symm ⟨uncurry l, ?_⟩, ihomOver.homEquiv.injective (Subtype.ext ?_),
    ihomOver.homEquiv.injective (Subtype.ext ?_)⟩
  · rw [← uncurry_natural_right, hl₃, uncurry_curry]
  · rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply, ← uncurry_natural_left, hl₁,
      uncurry_curry]
  · rw [ihomOver.homEquiv_comp_pre_coe, Equiv.apply_symm_apply, ← uncurry_pre_app, hl₂,
      uncurry_curry]

/-- **Lifting families of horns with coCartesian initial edges.** Let `p : X ⟶ S` be an inner
fibration. A family `b : Z ⊗ Λ[m + 2, 0] ⟶ X` of horns, parametrized by a simplicial set `Z`, whose
initial edges `(z, 0 ⟶ 1)` are all `p`-coCartesian, lying over a family `τ : Z ⊗ Δ[m + 2] ⟶ S` of
simplices, extends to a family `Z ⊗ Δ[m + 2] ⟶ X` of simplices over `τ`. This is the case of the
empty simplicial subset of `Z` in `SSet.exists_lift_ihom_pre_horn_zero`. -/
theorem exists_lift_tensor_horn_zero [InnerFibration p] {Z : SSet.{u}} (τ : Z ⊗ Δ[m + 2] ⟶ S)
    (b : Z ⊗ (Λ[m + 2, 0] : SSet) ⟶ X) (hb : b ≫ p = Z ◁ Λ[m + 2, 0].ι ≫ τ)
    (hZ : ∀ z : Z _⦋0⦌, (Edge.mk' (b.app _
      (Z.σ 0 z, horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsCoCartesian p) :
    ∃ l : Z ⊗ Δ[m + 2] ⟶ X, Z ◁ Λ[m + 2, 0].ι ≫ l = b ∧ l ≫ p = τ := by
  -- By adjunction, this is a lifting problem along `∅ ⟶ Z` for the braided family
  -- `Λ[m + 2, 0] ⊗ Z ⟶ X`, as a map `Z ⟶ Fun(Λ[m + 2, 0], X)`.
  obtain ⟨l, -, hl₁, hl₂⟩ := exists_lift_ihom_pre_horn_zero p (initial.to Z) (initial.to _)
    (curry ((β_ _ _).hom ≫ b)) (curry ((β_ _ _).hom ≫ τ)) (initial.hom_ext _ _)
    (initial.hom_ext _ _)
    (by rw [← curry_natural_right, Category.assoc, hb, curry_pre_app,
      BraidedCategory.braiding_naturality_left_assoc])
    fun z ↦ by
      rw [ihomObj₀Equiv_app, uncurry_curry]
      have hz : (lift (𝟙 _) (const z)).app _ (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
          (horn.edge (m + 2) 0 0 1 (Fin.zero_le _) (by simp), Z.σ 0 z) :=
        lift_id_const_app_one z _
      exact (hZ z).of_edge_eq (congrArg (fun q ↦ b.app _ ((β_ (Λ[m + 2, 0] : SSet) Z).hom.app _ q))
        hz.symm)
  refine ⟨(β_ _ _).hom ≫ uncurry l, ?_, ?_⟩
  · rw [BraidedCategory.braiding_naturality_right_assoc, ← uncurry_pre_app, hl₁, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  · rw [Category.assoc, ← uncurry_natural_right, hl₂, uncurry_curry,
      SymmetricCategory.symmetry_assoc]

end relative

/-- **Factorization through a family of coCartesian lifts.** Let `p : X ⟶ S` be an inner fibration
and `τ` a `2`-simplex of `S`. Let `H` and `H'` be homotopies `K ⊗ Δ[1] ⟶ X` with the same initial
map, lying over the faces `2` and `1` of `τ`, such that the edges `{x} × Δ[1]` of `H` are
`p`-coCartesian. Then `H` and `H'` are the faces `2` and `1` of a family `K ⊗ Δ[2] ⟶ X` of
`2`-simplices over `τ`. Its face `0` factors `H'` through `H`. No condition is imposed on the
edges of `H'`. -/
theorem _root_.SSet.Homotopy.exists_lift_stdSimplex_two_of_isCoCartesian {X S K : SSet.{u}}
    {p : X ⟶ S} [InnerFibration p] {f g g' : K ⟶ X} (H : Homotopy f g) (H' : Homotopy f g')
    (τ : Δ[2] ⟶ S)
    (hH : H.h ≫ p = snd _ _ ≫ stdSimplex.δ 2 ≫ τ)
    (hH' : H'.h ≫ p = snd _ _ ≫ stdSimplex.δ 1 ≫ τ)
    (hc : ∀ x : K _⦋0⦌,
      (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H.h))).IsCoCartesian p) :
    ∃ l : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ 2 ≫ l = H.h ∧ K ◁ stdSimplex.δ 1 ≫ l = H'.h ∧
      l ≫ p = snd _ _ ≫ τ := by
  -- The family of horns `Λ[2, 0]` with faces the two homotopies, over `τ`.
  let σ : (Λ[2, 0] : SSet) ⟶ (ihom K).obj X :=
    horn₂₀.isPushout.desc (curry H.h) (curry H'.h) (by
      rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_stdSimplex_δ_one,
        Category.assoc, Category.assoc, H.h₀, H'.h₀])
  have hσ₀₁ : horn₂₀.ι₀₁ ≫ σ = curry H.h := horn₂₀.isPushout.inl_desc _ _ _
  have hσ₀₂ : horn₂₀.ι₀₂ ≫ σ = curry H'.h := horn₂₀.isPushout.inr_desc _ _ _
  have hσp : σ ≫ (ihom K).map p = curry (snd _ _ ≫ Λ[2, 0].ι ≫ τ) := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [reassoc_of% hσ₀₁, ← curry_natural_right, ← curry_natural_left, hH,
        whiskerLeft_snd_assoc, horn.ι_ι_assoc]
    · rw [reassoc_of% hσ₀₂, ← curry_natural_right, ← curry_natural_left, hH',
        whiskerLeft_snd_assoc, horn.ι_ι_assoc]
  have hface₀₁ : K ◁ horn₂₀.ι₀₁ ≫ uncurry σ = H.h := by
    rw [← uncurry_natural_left, hσ₀₁, uncurry_curry]
  have hface₀₂ : K ◁ horn₂₀.ι₀₂ ≫ uncurry σ = H'.h := by
    rw [← uncurry_natural_left, hσ₀₂, uncurry_curry]
  -- Its initial edges are the coCartesian edges of `H`.
  obtain ⟨l, hl, hlp⟩ := exists_lift_tensor_horn_zero p (snd _ _ ≫ τ) (uncurry σ)
    (by rw [← uncurry_natural_right, hσp, uncurry_curry, whiskerLeft_snd_assoc]) fun z ↦ by
      refine (hc z).of_edge_eq ?_
      rw [Edge.mk'_edge, Edge.mk'_edge, horn.edge_two_zero_eq_ι_app,
        ← Category.id_comp (lift (const z) (𝟙 Δ[1])), Category.assoc, yonedaEquiv_comp]
      -- Both sides are `H.h` applied to the `1`-simplex `(s₀ z, 𝟙)` of `K ⊗ Δ[1]`.
      change H.h.app _ ((lift (const z) (𝟙 Δ[1])).app _ _) =
        (K ◁ horn₂₀.ι₀₁ ≫ uncurry σ).app _ (K.σ 0 z, yonedaEquiv (𝟙 Δ[1]))
      rw [hface₀₁]
      exact congrArg (H.h.app _) (lift_const_id_app_one z _)
  refine ⟨l, ?_, ?_, hlp⟩
  · rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), MonoidalCategory.whiskerLeft_comp_assoc, hl,
      hface₀₁]
  · rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), MonoidalCategory.whiskerLeft_comp_assoc, hl,
      hface₀₂]

end SSet
