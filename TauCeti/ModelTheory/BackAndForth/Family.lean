/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.PartialEquiv

/-!
# Back-and-forth families of partial isomorphisms

A back-and-forth family between first-order structures `M` and `N`, in an arbitrary language, is
a nonempty set of partial isomorphisms `M ≃ₚ[L] N` in which every member extends, inside the
family, to a partial isomorphism defined at any prescribed element of `M` (forth) and to one whose
image contains any prescribed element of `N` (back). No size condition is put on the domains, so
such families can be built from saturation, as in the Ax–Kochen–Ershov arguments, where the
members are isomorphisms between small substructures.

Every member of a back-and-forth family preserves all first-order formulas with parameters in its
domain, by induction on the formula: the forth condition proves the universal step in one
direction and the back condition in the other. Consequently structures linked by a
back-and-forth family are elementarily equivalent, a member defined on all of `M` is an elementary
embedding, and a member that matches two namings of constants gives elementary equivalence in the
language with those constants.

## Main definitions

* `TauCeti.IsBackAndForth`: a back-and-forth family of partial isomorphisms.
* `TauCeti.IsBackAndForth.toElementaryEmbedding`: a member of a back-and-forth family defined on
  all of `M`, as an elementary embedding.

## Main results

* `TauCeti.IsBackAndForth.realize_boundedFormula_iff`, `TauCeti.IsBackAndForth.realize_formula_iff`:
  every member of a back-and-forth family preserves all formulas.
* `TauCeti.IsBackAndForth.elementarilyEquivalent`: structures linked by a back-and-forth family
  are elementarily equivalent.
* `TauCeti.IsBackAndForth.elementarilyEquivalent_withConstants`: the relative form, for constants
  named in `M` and in `N` and matched by a member of the family.
* `FirstOrder.Language.IsExtensionPair.isBackAndForth`: when each of `M`, `N` is an extension pair
  for the other, the finitely generated partial isomorphisms form a back-and-forth family.

## References

* D. Marker, *Model Theory: An Introduction*, GTM 217, Springer, 2002, §2.4 (back-and-forth).
* K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge, 2012, §1.3 (partial
  isomorphisms and back-and-forth systems).
-/

public section

universe u v w w'

namespace TauCeti

open FirstOrder FirstOrder.Language Structure

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- A back-and-forth family of partial isomorphisms from `M` to `N`: a nonempty set of partial
isomorphisms in which every member extends, within the set, to a partial isomorphism defined at
any element of `M`, and to one whose image contains any element of `N`. -/
structure IsBackAndForth (F : Set (M ≃ₚ[L] N)) : Prop where
  /-- The family is nonempty. -/
  nonempty : F.Nonempty
  /-- Every member extends, within the family, to a member defined at a given element of `M`. -/
  forth : ∀ f ∈ F, ∀ m : M, ∃ g ∈ F, f ≤ g ∧ m ∈ g.dom
  /-- Every member extends, within the family, to a member whose image contains a given element
  of `N`. -/
  back : ∀ f ∈ F, ∀ n : N, ∃ g ∈ F, f ≤ g ∧ n ∈ g.cod

namespace IsBackAndForth

variable {F : Set (M ≃ₚ[L] N)}

/-- The inverses of the members of a back-and-forth family form a back-and-forth family in the
other direction. -/
theorem symm (hF : IsBackAndForth F) : IsBackAndForth (PartialEquiv.symm ⁻¹' F) where
  nonempty := hF.nonempty.elim fun f hf => ⟨f.symm, by rwa [Set.mem_preimage, f.symm_symm]⟩
  forth g hg n := by
    obtain ⟨k, hk, hgk, hn⟩ := hF.back g.symm hg n
    exact ⟨k.symm, by rwa [Set.mem_preimage, k.symm_symm], PartialEquiv.symm_le_iff.1 hgk, hn⟩
  back g hg m := by
    obtain ⟨k, hk, hgk, hm⟩ := hF.forth g.symm hg m
    exact ⟨k.symm, by rwa [Set.mem_preimage, k.symm_symm], PartialEquiv.symm_le_iff.1 hgk, hm⟩

/-- Every member of a back-and-forth family preserves all bounded formulas with parameters and
bound variables in its domain. -/
theorem realize_boundedFormula_iff (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F)
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) (v : α → f.dom) (xs : Fin n → f.dom) :
    φ.Realize (f.toEmbedding ∘ v) (f.toEmbedding ∘ xs) ↔
      φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) := by
  induction φ generalizing f with
  | falsum => rfl
  | equal t₁ t₂ =>
    -- Atomic formulas are preserved by both embeddings `f.dom ↪[L] N` and `f.dom ↪[L] M`.
    have h := (BoundedFormula.IsAtomic.equal t₁ t₂).isQF
    rw [← Substructure.coe_subtype]
    exact (h.realize_embedding f.toEmbedding).trans (h.realize_embedding f.dom.subtype).symm
  | rel R ts =>
    have h := (BoundedFormula.IsAtomic.rel R ts).isQF
    rw [← Substructure.coe_subtype]
    exact (h.realize_embedding f.toEmbedding).trans (h.realize_embedding f.dom.subtype).symm
  | imp φ ψ ihφ ihψ => simp only [BoundedFormula.realize_imp, ihφ hf, ihψ hf]
  | all φ ih =>
    -- Along an extension `g` of `f`, the inductive hypothesis for `g` at a new point `x` of
    -- `g.dom` compares `M` at `x` with `N` at `g x`.
    have key {g : M ≃ₚ[L] N} (hg : g ∈ F) (hfg : f ≤ g) (x : g.dom) :
        φ.Realize (f.toEmbedding ∘ v) (Fin.snoc (f.toEmbedding ∘ xs) (g.toEmbedding x)) ↔
          φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) (x : M)) := by
      let ι := Substructure.inclusion (PartialEquiv.dom_le_dom hfg)
      have hι : g.toEmbedding ∘ ι = f.toEmbedding :=
        funext fun y => PartialEquiv.toEquiv_apply_of_le hfg y.property
      have hval : Subtype.val ∘ ι = Subtype.val := funext fun y => by simp [ι]
      have := ih hg (ι ∘ v) (Fin.snoc (ι ∘ xs) x)
      rwa [Fin.comp_snoc, Fin.comp_snoc, ← Function.comp_assoc, ← Function.comp_assoc, hι,
        ← Function.comp_assoc, ← Function.comp_assoc, hval] at this
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h m
      obtain ⟨g, hg, hfg, hm⟩ := hF.forth f hf m
      exact (key hg hfg ⟨m, hm⟩).1 (h _)
    · intro h n
      obtain ⟨g, hg, hfg, hn⟩ := hF.back f hf n
      have hx : g.toEmbedding (g.toEquiv.symm ⟨n, hn⟩) = n := by simp
      simpa only [hx] using (key hg hfg (g.toEquiv.symm ⟨n, hn⟩)).2 (h _)

/-- Every member of a back-and-forth family is partial elementary: it preserves all formulas with
parameters in its domain. -/
theorem realize_formula_iff (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F) {α : Type*}
    (φ : L.Formula α) (v : α → f.dom) :
    φ.Realize (f.toEmbedding ∘ v) ↔ φ.Realize (Subtype.val ∘ v) := by
  have h := hF.realize_boundedFormula_iff hf φ v default
  rw [Unique.eq_default (f.toEmbedding ∘ default), Unique.eq_default (Subtype.val ∘ default)] at h
  exact h

/-- Structures linked by a back-and-forth family are elementarily equivalent. -/
theorem elementarilyEquivalent (hF : IsBackAndForth F) : M ≅[L] N := by
  obtain ⟨f, hf⟩ := hF.nonempty
  refine elementarilyEquivalent_iff.2 fun φ => ?_
  have h := hF.realize_formula_iff hf φ default
  rw [Unique.eq_default (f.toEmbedding ∘ default), Unique.eq_default (Subtype.val ∘ default)] at h
  exact h.symm

/-- The relative form of `IsBackAndForth.elementarilyEquivalent`: if constants indexed by `α` are
named in `M` and in `N`, and a member of a back-and-forth family sends each constant of `M` to the
same constant of `N`, then `M` and `N` satisfy the same sentences with these constants. -/
theorem elementarilyEquivalent_withConstants (hF : IsBackAndForth F) {α : Type*}
    [L[[α]].Structure M] [(L.lhomWithConstants α).IsExpansionOn M]
    [L[[α]].Structure N] [(L.lhomWithConstants α).IsExpansionOn N]
    {f : M ≃ₚ[L] N} (hf : f ∈ F) (hdom : ∀ a : α, (L.con a : M) ∈ f.dom)
    (hcon : ∀ a : α, (f.toEquiv ⟨L.con a, hdom a⟩ : N) = L.con a) : M ≅[L[[α]]] N := by
  refine elementarilyEquivalent_iff.2 fun ψ => ?_
  have hv : (fun a : α => (L.con a : N)) = f.toEmbedding ∘ fun a => ⟨L.con a, hdom a⟩ :=
    funext fun a => (hcon a).symm
  rw [← Formula.realize_equivSentence_symm_con M ψ, ← Formula.realize_equivSentence_symm_con N ψ,
    hv, hF.realize_formula_iff hf, Function.comp_def]

/-- A member of a back-and-forth family defined on all of `M`, as an elementary embedding. -/
def toElementaryEmbedding (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F)
    (htop : f.dom = ⊤) : M ↪ₑ[L] N where
  toFun := f.toEmbeddingOfEqTop htop
  map_formula' n φ x := by
    have h := hF.realize_formula_iff hf φ fun i => ⟨x i, htop ▸ Substructure.mem_top (x i)⟩
    have hx : f.toEmbeddingOfEqTop htop ∘ x =
        f.toEmbedding ∘ fun i => ⟨x i, htop ▸ Substructure.mem_top (x i)⟩ :=
      funext fun i => PartialEquiv.toEmbeddingOfEqTop_apply htop (x i)
    rw [hx, h, Function.comp_def]

/-- `IsBackAndForth.toElementaryEmbedding` applies `PartialEquiv.toEmbeddingOfEqTop`. -/
@[simp]
theorem toElementaryEmbedding_apply (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F)
    (htop : f.dom = ⊤) (m : M) :
    hF.toElementaryEmbedding hf htop m = f.toEmbeddingOfEqTop htop m :=
  (rfl)

/-- The embedding underlying `IsBackAndForth.toElementaryEmbedding` is
`PartialEquiv.toEmbeddingOfEqTop`. -/
@[simp]
theorem toEmbedding_toElementaryEmbedding (hF : IsBackAndForth F) {f : M ≃ₚ[L] N} (hf : f ∈ F)
    (htop : f.dom = ⊤) :
    (hF.toElementaryEmbedding hf htop).toEmbedding = f.toEmbeddingOfEqTop htop :=
  (rfl)

end IsBackAndForth

/-- If each of `M` and `N` is an extension pair for the other, and some finitely generated partial
isomorphism from `M` to `N` exists, then the finitely generated partial isomorphisms from `M` to
`N` form a back-and-forth family. -/
theorem _root_.FirstOrder.Language.IsExtensionPair.isBackAndForth (hMN : L.IsExtensionPair M N)
    (hNM : L.IsExtensionPair N M) (hne : Nonempty (L.FGEquiv M N)) :
    IsBackAndForth {f : M ≃ₚ[L] N | f.dom.FG} where
  nonempty := hne.elim fun f => ⟨f.val, f.property⟩
  forth f hf m := by
    obtain ⟨g, hm, hfg⟩ := hMN ⟨f, hf⟩ m
    exact ⟨g.val, g.property, hfg, hm⟩
  back f hf n := by
    obtain ⟨g, hn, hfg⟩ := isExtensionPair_iff_cod.1 hNM ⟨f, hf⟩ n
    exact ⟨g.val, g.property, hfg, hn⟩

end TauCeti
