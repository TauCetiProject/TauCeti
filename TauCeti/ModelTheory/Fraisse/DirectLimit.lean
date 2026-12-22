/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Fraisse.ExtensionRich
public import TauCeti.ModelTheory.Fraisse.Representative

/-!
# Chains serving extension requests

For a sequence of embeddings `f i j : G i ↪ G j` and a family `F : κ → Bundled L.Structure` of
representatives, this file gives conditions on the sequence under which its direct limit is a
Fraïssé limit of the isomorphism closure `representativeClass F`. They are the three properties
that a Fraïssé construction arranges stage by stage:

* *stage membership*: every stage `G i` is isomorphic to a representative;
* *serving the extension requests* (`FirstOrder.Language.ServesExtensionRequests`): an extension
  request is a stage `G i` together with an embedding `e : G i ↪ F k` into a representative, and it
  is served when some later stage `G j` receives an embedding `g : F k ↪ G j` with
  `g ∘ e = f i j`;
* *covering the representatives* (`FirstOrder.Language.CoversRepresentatives`): every
  representative embeds into some stage.

If the isomorphism closure is hereditary and has amalgamation, a sequence with the first two
properties also serves requests over finitely generated substructures of a stage, by amalgamating
the stage and the target over the substructure
(`FirstOrder.Language.ServesExtensionRequests.extend_embedding_stage`). Factoring embeddings of
finitely generated structures through a stage (`FirstOrder.Language.DirectLimit.exists_of_comp_eq`)
then gives the direct limit the finite extension property for the class
(`FirstOrder.Language.ServesExtensionRequests.extend_embedding`). So the images of the stages form
an extension-rich family, and the direct limit is ultrahomogeneous. With coverage, its age is the
isomorphism closure, and it is a Fraïssé limit
(`FirstOrder.Language.ServesExtensionRequests.isFraisseLimit`).

Stage membership cannot be dropped. A stage that embeds into no member of the class serves every
request on it vacuously: for the class of finite graphs, the constant sequence at an infinite graph
serves all requests.

The sequences are indexed by `ℕ`, so that the direct limit lives in the universe of its stages and
of the class. The facts about the stage images and the factorization through a stage hold for any
directed system, and are stated in that generality. No countability of the language is used
except to state the Fraïssé limit, and the direct limit may be finite or empty.

## Main definitions

* `FirstOrder.Language.ServesExtensionRequests`: every extension request over the representatives
  is served at a later stage.
* `FirstOrder.Language.CoversRepresentatives`: every representative embeds into some stage.

## Main results

* `FirstOrder.Language.DirectLimit.exists_of_comp_eq`: an embedding of a finitely generated
  structure into a direct limit factors through the canonical map of a stage.
* `FirstOrder.Language.DirectLimit.fgCofinal_range_of`: every finitely generated substructure of a
  direct limit lies in the image of a stage.
* `FirstOrder.Language.ServesExtensionRequests.extend_embedding_stage`: requests over finitely
  generated substructures of a stage are served.
* `FirstOrder.Language.ServesExtensionRequests.extend_embedding`: the finite extension property of
  the direct limit.
* `FirstOrder.Language.ServesExtensionRequests.isUltrahomogeneous`: the direct limit is
  ultrahomogeneous.
* `FirstOrder.Language.age_directLimit_eq_representativeClass`: its age is the isomorphism
  closure.
* `FirstOrder.Language.ServesExtensionRequests.isFraisseLimit`: it is a Fraïssé limit.

## References

* W. Hodges, *Model Theory*, Cambridge University Press, 1993, §7.1: Lemma 7.1.6 and condition
  (1.8), pp. 328–329, build a Fraïssé limit as the union of a chain in which every such request is
  served.
* Compare `cameronfreer/computable-model-theory`,
  `ComputableModelTheory/ModelTheory/ExtensionRichDirectLimit.lean`, which treats extension squares,
  stage factorization and direct-limit criteria.
-/

public section

universe u v w z

namespace FirstOrder.Language

open Structure CategoryTheory

variable {L : Language.{u, v}}

namespace DirectLimit

variable {ι : Type*} [Preorder ι] {G : ι → Type w} [∀ i, L.Structure (G i)]
  {f : ∀ i j, i ≤ j → G i ↪[L] G j} [IsDirectedOrder ι] [DirectedSystem G fun i j h => f i j h]
  [Nonempty ι]

/-- The canonical map of a stage, composed with a transition map into it, is the canonical map of
the earlier stage. This is `FirstOrder.Language.DirectLimit.of_f` as an equation of embeddings. -/
theorem of_comp_f {i j : ι} (hij : i ≤ j) : (of L ι G f j).comp (f i j hij) = of L ι G f i :=
  Embedding.ext fun _ => of_f

/-- Every finitely generated substructure of the direct limit lies in the image of a stage: the
images of the stages form a cofinal family, in the sense of `FirstOrder.Language.FGCofinal`. This
restates `FirstOrder.Language.DirectLimit.exists_fg_substructure_in_Sigma` for that predicate. -/
theorem fgCofinal_range_of : FGCofinal fun i => (of L ι G f i).toHom.range :=
  fgCofinal_iff.2 fun S hS =>
    let ⟨i, _, hT⟩ := exists_fg_substructure_in_Sigma S hS
    ⟨i, hT ▸ Hom.map_le_range⟩

/-- **Factorization through a stage.** An embedding of a finitely generated structure into the
direct limit is the composite of an embedding into some stage with the canonical map of that
stage. -/
theorem exists_of_comp_eq {A : Type*} [L.Structure A] (hA : FG L A)
    (e : A ↪[L] DirectLimit G f) : ∃ i, ∃ g : A ↪[L] G i, (of L ι G f i).comp g = e := by
  obtain ⟨i, hi⟩ := fgCofinal_iff.1 (fgCofinal_range_of (f := f)) _ (hA.range e.toHom)
  refine ⟨i, (of L ι G f i).equivRange.symm.toEmbedding.comp
    (Embedding.codRestrict _ e fun x => hi ⟨x, rfl⟩), ?_⟩
  ext x
  rw [Embedding.comp_apply, Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
    ← Embedding.equivRange_apply, Language.Equiv.apply_symm_apply, Embedding.codRestrict_apply]

/-- The direct limit of a countable system of countable structures is countable. -/
instance [Countable ι] [∀ i, Countable (G i)] : Countable (DirectLimit G f) :=
  Function.Surjective.countable (f := fun x : Σ i, G i => of L ι G f x.1 x.2) fun z =>
    let ⟨i, x, h⟩ := exists_of z
    ⟨⟨i, x⟩, h⟩

end DirectLimit

/-! ### Extension requests -/

section Requests

variable {κ : Type z} {F : κ → Bundled.{w} L.Structure}
  {G : ℕ → Type w} [∀ i, L.Structure (G i)] {f : ∀ i j, i ≤ j → G i ↪[L] G j}

variable (F f) in
/-- A sequence of embeddings `f i j : G i ↪ G j` **serves the extension requests** over the
representatives `F` when every embedding `e : G i ↪ F k` of a stage into a representative is undone
at a later stage: some `g : F k ↪ G j` with `j ≥ i` satisfies `g ∘ e = f i j`. -/
def ServesExtensionRequests : Prop :=
  ∀ (i : ℕ) (k : κ) (e : G i ↪[L] F k), ∃ (j : ℕ) (hij : i ≤ j) (g : F k ↪[L] G j),
    g.comp e = f i j hij

variable (F G) in
/-- A sequence of structures `G` **covers the representatives** `F` when every representative
embeds into some stage. -/
def CoversRepresentatives : Prop :=
  ∀ k, ∃ i, Nonempty (F k ↪[L] G i)

/-- Unfolding lemma for `FirstOrder.Language.ServesExtensionRequests`. -/
theorem servesExtensionRequests_iff :
    ServesExtensionRequests F f ↔ ∀ (i : ℕ) (k : κ) (e : G i ↪[L] F k),
      ∃ (j : ℕ) (hij : i ≤ j) (g : F k ↪[L] G j), g.comp e = f i j hij :=
  Iff.rfl

/-- Unfolding lemma for `FirstOrder.Language.CoversRepresentatives`. -/
theorem coversRepresentatives_iff :
    CoversRepresentatives F G ↔ ∀ k, ∃ i, Nonempty (F k ↪[L] G i) :=
  Iff.rfl

/-- **Requests over a finitely generated substructure of a stage.** Suppose the isomorphism closure
of `F` is hereditary with amalgamation, the stage `G i` lies in it, and the sequence serves the
extension requests over `F`. Let `a : A ↪ G i` embed a finitely generated structure into a stage
and `e : A ↪ B` embed it into a member of the class. Then `B` embeds into a later stage `G j`
compatibly: `g ∘ e = f i j ∘ a`. -/
theorem ServesExtensionRequests.extend_embedding_stage (hserve : ServesExtensionRequests F f)
    (hHP : Hereditary (representativeClass F)) (hAP : Amalgamation (representativeClass F))
    {i : ℕ} (hGi : (Bundled.of (G i) : Bundled.{w} L.Structure) ∈ representativeClass F)
    {A : Type*} [L.Structure A] (hA : FG L A) (a : A ↪[L] G i)
    {B : Type w} [L.Structure B]
    (hB : (Bundled.of B : Bundled.{w} L.Structure) ∈ representativeClass F) (e : A ↪[L] B) :
    ∃ (j : ℕ) (hij : i ≤ j) (g : B ↪[L] G j), g.comp e = (f i j hij).comp a := by
  -- amalgamate the stage and `B` over the image of `a`, then serve the request for the amalgam
  let A' := a.toHom.range
  have hA' : (Bundled.of A' : Bundled.{w} L.Structure) ∈ representativeClass F :=
    hHP _ hGi ⟨(Substructure.fg_iff_structure_fg _).1 (hA.range a.toHom), ⟨A'.subtype⟩⟩
  obtain ⟨Q, u, v, hQ, huv⟩ := hAP (Bundled.of A') (Bundled.of (G i)) (Bundled.of B) A'.subtype
    (e.comp a.equivRange.symm.toEmbedding) hA' hGi hB
  obtain ⟨k, ⟨φ⟩⟩ := mem_representativeClass_iff.1 hQ
  obtain ⟨j, hij, g, hg⟩ := hserve i k (φ.toEmbedding.comp u)
  refine ⟨j, hij, g.comp (φ.toEmbedding.comp v), ?_⟩
  ext x
  have hx : u (a x) = v (e x) := by
    simpa only [Embedding.comp_apply, Substructure.subtype_apply, Embedding.equivRange_apply,
      Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using DFunLike.congr_fun huv (a.equivRange x)
  have := DFunLike.congr_fun hg (a x)
  simp only [Embedding.comp_apply] at this ⊢
  rw [← hx, this]

end Requests

/-! ### The direct limit of a chain serving the requests -/

section Limit

variable {κ : Type z} {F : κ → Bundled.{w} L.Structure}
  {G : ℕ → Type w} [∀ i, L.Structure (G i)] {f : ∀ i j, i ≤ j → G i ↪[L] G j}
  [DirectedSystem G fun i j h => f i j h]

/-- **The finite extension property of the direct limit.** If the stages lie in a hereditary
class with amalgamation, the isomorphism closure of `F`, and the sequence serves the extension
requests over `F`, then every embedding `a` of a finitely generated structure `A` into the direct
limit extends along every embedding `e` of `A` into a member of the class. -/
theorem ServesExtensionRequests.extend_embedding (hserve : ServesExtensionRequests F f)
    (hHP : Hereditary (representativeClass F)) (hAP : Amalgamation (representativeClass F))
    (hmem : ∀ i, (Bundled.of (G i) : Bundled.{w} L.Structure) ∈ representativeClass F)
    {A : Type*} [L.Structure A] (hA : FG L A) (a : A ↪[L] DirectLimit G f)
    {B : Type w} [L.Structure B]
    (hB : (Bundled.of B : Bundled.{w} L.Structure) ∈ representativeClass F)
    (e : A ↪[L] B) : ∃ g : B ↪[L] DirectLimit G f, g.comp e = a := by
  obtain ⟨i, a, rfl⟩ := DirectLimit.exists_of_comp_eq hA a
  obtain ⟨j, hij, g, hg⟩ := hserve.extend_embedding_stage hHP hAP (hmem i) hA a hB e
  refine ⟨(DirectLimit.of L ℕ G f j).comp g, ?_⟩
  rw [Embedding.comp_assoc, hg, ← Embedding.comp_assoc, DirectLimit.of_comp_f]

/-- **Extension richness of the stage images.** Under the hypotheses of
`FirstOrder.Language.ServesExtensionRequests.extend_embedding`, the images of the stages in the
direct limit form an extension-rich family. -/
theorem ServesExtensionRequests.extensionRich (hserve : ServesExtensionRequests F f)
    (hHP : Hereditary (representativeClass F)) (hAP : Amalgamation (representativeClass F))
    (hmem : ∀ i, (Bundled.of (G i) : Bundled.{w} L.Structure) ∈ representativeClass F) :
    ExtensionRich fun i => (DirectLimit.of L ℕ G f i).toHom.range := by
  refine extensionRich_iff.2 fun i S T hS hT hST hTi a => ?_
  -- `T` lies in the class, since it embeds into the stage `G i`
  have hTmem : (Bundled.of T : Bundled.{w} L.Structure) ∈ representativeClass F :=
    hHP _ (hmem i) ⟨(Substructure.fg_iff_structure_fg _).1 hT,
      ⟨(DirectLimit.of L ℕ G f i).equivRange.symm.toEmbedding.comp
        (Substructure.inclusion hTi)⟩⟩
  obtain ⟨g, hg⟩ := hserve.extend_embedding hHP hAP hmem
    ((Substructure.fg_iff_structure_fg _).1 hS) (Substructure.subtype _ |>.comp a) hTmem
    (Substructure.inclusion hST)
  obtain ⟨j, hj⟩ := fgCofinal_iff.1 DirectLimit.fgCofinal_range_of _
    ((Substructure.fg_iff_structure_fg _).1 hT |>.range g.toHom)
  exact ⟨j, Embedding.codRestrict _ g fun x => hj ⟨x, rfl⟩, fun x => DFunLike.congr_fun hg x⟩

/-- **Ultrahomogeneity of the direct limit.** Under the hypotheses of
`FirstOrder.Language.ServesExtensionRequests.extend_embedding`, the direct limit of countably
generated stages is ultrahomogeneous. -/
theorem ServesExtensionRequests.isUltrahomogeneous (hserve : ServesExtensionRequests F f)
    (hHP : Hereditary (representativeClass F)) (hAP : Amalgamation (representativeClass F))
    (hmem : ∀ i, (Bundled.of (G i) : Bundled.{w} L.Structure) ∈ representativeClass F)
    (hCG : ∀ i, CG L (G i)) : L.IsUltrahomogeneous (DirectLimit G f) :=
  isUltrahomogeneous_of_extensionRich (DirectLimit.cg f hCG) DirectLimit.fgCofinal_range_of
    (hserve.extensionRich hHP hAP hmem)

/-- **The age of the direct limit.** If the representatives are finitely generated, the stages lie
in a hereditary isomorphism closure of `F`, and every representative embeds into some stage, then
the age of the direct limit is exactly the isomorphism closure. -/
theorem age_directLimit_eq_representativeClass (hfg : ∀ k, FG L (F k))
    (hHP : Hereditary (representativeClass F))
    (hmem : ∀ i, (Bundled.of (G i) : Bundled.{w} L.Structure) ∈ representativeClass F)
    (hcov : CoversRepresentatives F G) : L.age (DirectLimit G f) = representativeClass F := by
  rw [age_directLimit]
  refine (Set.iUnion_subset fun i => hHP _ (hmem i)).antisymm ?_
  intro M hM
  obtain ⟨k, ⟨φ⟩⟩ := mem_representativeClass_iff.1 hM
  obtain ⟨i, ⟨g⟩⟩ := hcov k
  exact Set.mem_iUnion.2 ⟨i, φ.fg_iff.2 (hfg k), ⟨g.comp φ.toEmbedding⟩⟩

/-- **The direct limit is a Fraïssé limit.** If the representatives are finitely generated, their
isomorphism closure is hereditary with amalgamation and contains the stages, every representative
embeds into some stage, and the sequence serves the extension requests over `F`, then the countable
direct limit is a Fraïssé limit of the isomorphism closure. -/
theorem ServesExtensionRequests.isFraisseLimit [Countable (Σ l, L.Functions l)]
    [Countable (DirectLimit G f)] (hserve : ServesExtensionRequests F f)
    (hfg : ∀ k, FG L (F k)) (hHP : Hereditary (representativeClass F))
    (hAP : Amalgamation (representativeClass F))
    (hmem : ∀ i, (Bundled.of (G i) : Bundled.{w} L.Structure) ∈ representativeClass F)
    (hcov : CoversRepresentatives F G) :
    IsFraisseLimit (representativeClass F) (DirectLimit G f) where
  ultrahomogeneous := hserve.isUltrahomogeneous hHP hAP hmem fun i =>
    let ⟨k, ⟨φ⟩⟩ := mem_representativeClass_iff.1 (hmem i)
    (φ.fg_iff.2 (hfg k)).cg
  age := age_directLimit_eq_representativeClass hfg hHP hmem hcov

end Limit

end FirstOrder.Language
