/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.ElementaryExtensionPair
public import TauCeti.ModelTheory.QuantifierElimination
import TauCeti.ModelTheory.Complexity
import TauCeti.ModelTheory.QuantifierElimination.Embeddings
import TauCeti.ModelTheory.QuantifierElimination.Models
import TauCeti.ModelTheory.Saturation.Existence
import TauCeti.ModelTheory.Semantics

/-!
# Elementary extension-pair criteria for quantifier elimination

A theory `T` eliminates quantifiers if every pair of nonempty models of `T` satisfies the
`< κ`-generated elementary extension-pair property for some infinite cardinal `κ`
(`hasQuantifierElimination_of_isElementaryExtensionPairCardinalLTGenerated`), and in particular if
every pair satisfies the finitely generated or full elementary extension-pair property
(`hasQuantifierElimination_of_isElementaryExtensionPairFG`,
`hasQuantifierElimination_of_isElementaryExtensionPair`).

The proof reduces to the witness-transfer criterion
`FirstOrder.Language.Theory.hasQuantifierElimination_of_exists_realize_of_embeddings` (Marker,
Theorem 3.1.6; Tent–Ziegler, Theorem 3.2.5): given a finite tuple from a common substructure `A`
embedded into models `M` and `N`, form the `< κ`-generated partial equivalence on the closure of
its image, extend it along an elementary embedding `e : N ↪ₑ[L] N'` to include the witness in `M`,
transport the quantifier-free formula along the extension, and pull the existential statement back
along `e`.

Conversely, if `T` has quantifier elimination, then every pair `(M, N)` of models of `T` with `N`
nonempty is a full elementary extension pair (`HasQuantifierElimination.isElementaryExtensionPair`):
take an elementary extension `N'` of `N` realizing every finitely satisfiable one-type over `N`,
and realize the type of the new element over the image of the partial isomorphism's domain.

The extension-pair criteria follow leanprover-community/mathlib4#41115 (Yagiz Kaan Aydogdu,
Yusuf Demir, Salih Erdem Kocak; advised by Ayhan Günaydın and Metin Ersin Arıcan), formalizing
the implication from condition (2) to condition (1) in van den Dries and Henson, *Model Theory*,
Theorem 7.11.
-/

public section

universe u v w w'

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory}

/-- Transport a realization of a quantifier-free formula with a witness `b ∈ q.dom` along a
partial equivalence `q : M ≃ₚ[L] N'` that extends `p₀ : M ≃ₚ[L] N` along `e : N ↪ₑ[L] N'`. -/
private theorem exists_realize_of_extendsAlong {α : Type} {φ : L.Formula (α ⊕ Fin 1)}
    (hφ : φ.IsQF) {M N N' A : Type (max u v)} [L.Structure M] [L.Structure N]
    [L.Structure N'] [L.Structure A] (p₀ : M ≃ₚ[L] N) (e : N ↪ₑ[L] N') (q : M ≃ₚ[L] N')
    (hpq : p₀.ExtendsAlong e.toEmbedding q) (f : A ↪[L] M) (g : A ↪[L] N) (a : α → A)
    (b : M) (hp_dom : ∀ i, f (a i) ∈ p₀.dom)
    (hp_apply : ∀ i, (p₀.toEquiv ⟨f (a i), hp_dom i⟩ : N) = g (a i)) (hbq : b ∈ q.dom)
    (hb : φ.Realize (Sum.elim (f ∘ a) (Fin.snoc default b))) :
    ∃ b' : N', φ.Realize (Sum.elim (e ∘ g ∘ a) (Fin.snoc default b')) := by
  let v : α ⊕ Fin 1 → q.dom := Sum.elim
    (fun i => ⟨f (a i), hpq.dom_le_dom (hp_dom i)⟩)
    (fun _ => ⟨b, hbq⟩)
  have hdom : Subtype.val ∘ v = Sum.elim (f ∘ a) (Fin.snoc default b) := by
    rw [Fin.snoc_zero]
    ext (i | _) <;> rfl
  have hcod : q.toEmbedding ∘ v = Sum.elim (e ∘ g ∘ a) (Fin.snoc default (q.toEquiv ⟨b, hbq⟩)) := by
    rw [Fin.snoc_zero]
    ext (i | _)
    · simp only [Function.comp_apply, PartialEquiv.toEmbedding_apply, v, Sum.elim_inl]
      rw [hpq.toEquiv_apply (hp_dom i), hp_apply i, ElementaryEmbedding.coe_toEmbedding]
    · simp only [Function.comp_apply, PartialEquiv.toEmbedding_apply, v, Sum.elim_inr]
  have hq : φ.Realize (q.toEmbedding ∘ v) := by
    rw [Formula.Realize, Subsingleton.elim (default : Fin 0 → N') (q.toEmbedding ∘ default)]
    refine (q.realize_boundedFormula_of_isQF hφ v default).1 ?_
    rwa [Subsingleton.elim (Subtype.val ∘ default) (default : Fin 0 → M), hdom]
  exact ⟨q.toEquiv ⟨b, hbq⟩, hcod ▸ hq⟩

/-- **Quantifier elimination from `< κ`-generated elementary extension pairs.** If `κ` is an
infinite cardinal and every pair of nonempty models of `T` satisfies
`IsElementaryExtensionPairCardinalLTGenerated κ`, then `T` eliminates quantifiers. -/
theorem hasQuantifierElimination_of_isElementaryExtensionPairCardinalLTGenerated
    {κ : Cardinal.{w'}} (hκ : Cardinal.aleph0 ≤ κ)
    (h : ∀ ⦃M N : Type (max u v)⦄ [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
      [Nonempty M] [Nonempty N], L.IsElementaryExtensionPairCardinalLTGenerated κ M N) :
    HasQuantifierElimination.{w} T := by
  refine hasQuantifierElimination_of_exists_realize_of_embeddings
    fun {α} _ φ hφ M N A _ _ _ _ _ _ _ f g a ⟨b, hb⟩ => ?_
  obtain ⟨p₀, hp_dom, _, hp_apply⟩ :=
    exists_cardinalLTEquiv_of_embeddings (hasCardinalLT_of_finite α κ hκ) f g a
  obtain ⟨N', hN', e, q₀, hbq, hpq⟩ :=
    isElementaryExtensionPairCardinalLTGenerated_iff.1 (h (M := M) (N := N)) p₀ b
  let : L.Structure N' := hN'
  obtain ⟨b', hb'⟩ := exists_realize_of_extendsAlong hφ p₀.val e q₀.val hpq f g a b
    hp_dom hp_apply hbq hb
  have hN'ex : (φ.iExs (Fin 1)).Realize (e ∘ g ∘ a) :=
    Formula.realize_iExs.2 ⟨Fin.snoc default b', hb'⟩
  obtain ⟨c, hc⟩ := Formula.realize_iExs.1 ((e.map_formula (φ.iExs (Fin 1)) (g ∘ a)).1 hN'ex)
  refine ⟨c 0, ?_⟩
  rwa [Fin.snoc_zero, show (fun _ => c 0) = c from
    funext fun i => congrArg c (Subsingleton.elim (α := Fin 1) _ _)]

/-- **Quantifier elimination from finitely generated elementary extension pairs.** If every pair
of nonempty models of `T` satisfies `IsElementaryExtensionPairFG`, then `T` eliminates
quantifiers. -/
theorem hasQuantifierElimination_of_isElementaryExtensionPairFG
    (h : ∀ ⦃M N : Type (max u v)⦄ [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
      [Nonempty M] [Nonempty N], L.IsElementaryExtensionPairFG M N) :
    HasQuantifierElimination.{w} T :=
  hasQuantifierElimination_of_isElementaryExtensionPairCardinalLTGenerated
    (κ := Cardinal.aleph0.{0}) le_rfl
    fun ⦃M N⦄ _ _ _ _ _ _ =>
      isElementaryExtensionPairCardinalLTGenerated_aleph0_iff.2 (h (M := M) (N := N))

/-- **Quantifier elimination from elementary extension pairs.** If every pair of nonempty models
of `T` satisfies `IsElementaryExtensionPair`, then `T` eliminates quantifiers. -/
theorem hasQuantifierElimination_of_isElementaryExtensionPair
    (h : ∀ ⦃M N : Type (max u v)⦄ [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T]
      [Nonempty M] [Nonempty N], L.IsElementaryExtensionPair M N) :
    HasQuantifierElimination.{w} T :=
  hasQuantifierElimination_of_isElementaryExtensionPairFG
    fun ⦃M N⦄ _ _ _ _ _ _ => (h (M := M) (N := N)).fg

/-- Over a theory with quantifier elimination, every pair `(M, N)` of models of `T` with `N`
nonempty is a full elementary extension pair. -/
theorem HasQuantifierElimination.isElementaryExtensionPair (h : HasQuantifierElimination.{w} T)
    (M N : Type (max u v)) [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty N] :
    L.IsElementaryExtensionPair M N := by
  classical
  rw [isElementaryExtensionPair_iff]
  intro f a
  have : Nonempty M := ⟨a⟩
  obtain ⟨N', _, e, hN'⟩ := exists_elementaryEmbedding_forall_realize (L := L) N
  let v : f.dom ⊕ Unit → M := Sum.elim f.dom.subtype fun _ => a
  let Φ : Set (L.Formula (N ⊕ Unit)) :=
    Formula.relabel (Sum.map f.toEmbedding id) '' {ψ : L.Formula (f.dom ⊕ Unit) | ψ.Realize v}
  -- Quantifier elimination makes the type of `a` over `f.dom` finitely satisfiable over `f.cod`.
  obtain ⟨b', hb'⟩ := hN' Φ fun s hs => by
    obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
    obtain ⟨y, hy⟩ := Formula.exists_forall_realize_of_forall_realize_imp
      (fun φ => (h.realize_comp_iff_realize_comp f.dom.subtype f.toEmbedding φ id).1) t
      ⟨fun _ => a, fun ψ hψ => ht hψ⟩
    refine ⟨y (), fun φ hφ => ?_⟩
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hφ
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    exact hy ψ hψ
  let w : f.dom ⊕ Unit → N' := Sum.elim (e ∘ f.toEmbedding) fun _ => b'
  have hrel (ψ : L.Formula (f.dom ⊕ Unit)) : ψ.Realize v → ψ.Realize w := fun hψ => by
    have hsat := hb' (ψ.relabel (Sum.map f.toEmbedding id)) ⟨ψ, hψ, rfl⟩
    rw [Formula.realize_relabel, Sum.elim_comp_map] at hsat
    exact hsat
  have hvw (ψ : L.Formula (f.dom ⊕ Unit)) (_ : ψ.IsAtomic) : ψ.Realize v ↔ ψ.Realize w :=
    ⟨hrel ψ, fun hψ => by_contra fun hψ' =>
      Formula.realize_not.1 (hrel ψ.not (Formula.realize_not.2 hψ')) hψ⟩
  obtain ⟨g₀, hg₀⟩ := Substructure.exists_embedding_closure_range_of_isAtomic_realize_iff hvw
  let g : M ≃ₚ[L] N' :=
    { dom := Substructure.closure L (Set.range v)
      cod := g₀.toHom.range
      toEquiv := g₀.equivRange }
  refine ⟨N', inferInstance, e, g, Substructure.subset_closure ⟨Sum.inr (), rfl⟩, ?_⟩
  have hdom_le : (f.codMap e.toEmbedding).dom ≤ g.dom := by
    rw [PartialEquiv.dom_codMap]
    exact fun x hx => Substructure.subset_closure ⟨Sum.inl ⟨x, hx⟩, rfl⟩
  rw [PartialEquiv.extendsAlong_iff]
  refine (PartialEquiv.le_def _ _).2 ⟨hdom_le, Embedding.ext fun x => ?_⟩
  have hfx : (x : M) ∈ f.dom := (PartialEquiv.dom_codMap f e.toEmbedding).le x.property
  simp only [Embedding.comp_apply, Equiv.coe_toEmbedding, Substructure.coe_subtype,
    PartialEquiv.codMap_apply]
  have hx_eq : Substructure.inclusion hdom_le x =
      ⟨v (Sum.inl ⟨x, hfx⟩), Substructure.subset_closure ⟨Sum.inl ⟨x, hfx⟩, rfl⟩⟩ := rfl
  dsimp only [g]
  rw [hx_eq, Embedding.equivRange_apply, hg₀]
  rfl

end FirstOrder.Language.Theory
