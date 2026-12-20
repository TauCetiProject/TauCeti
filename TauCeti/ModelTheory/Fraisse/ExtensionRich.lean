/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Fraisse

/-!
# Extension-rich families of substructures

A criterion for ultrahomogeneity and for being a Fraïssé limit, phrased for a family
`U : I → L.Substructure M` of substructures of one structure `M`:

* `FirstOrder.Language.FGCofinal U`: every finitely generated substructure lies in some member of
  the family;
* `FirstOrder.Language.ExtensionRich U`: an embedding into `U i` of a finitely generated
  substructure `S` of a finitely generated `T ≤ U i` extends along `S ≤ T` to an embedding of `T`
  into some member `U j`, the square commuting in `M`.

Under cofinality, extension richness is equivalent to ultrahomogeneity of a countably generated `M`
(`FirstOrder.Language.extensionRich_iff_isUltrahomogeneous`). The forward half gives `M` the
extension property against itself with no countability at all. The age of `M` is the union of the
ages of the members, and is identified with any hereditary class that contains the members and
embeds each of its own elements into some member. Together these give a Fraïssé limit
(`FirstOrder.Language.isFraisseLimit_of_extensionRich`).

This is the criterion through which the stage images of a direct limit of structures are shown to
form a Fraïssé limit: there the members are the images of the stages, which need not be
finitely generated, and a request is served at a later stage.

No order on `I` is assumed, and the member receiving an extension need not contain the original
one. The members need not be finitely generated, and the carrier may be empty. The forward
direction goes through Mathlib's `isExtensionPair_iff_exists_embedding_closure_singleton_sup` and
`isUltrahomogeneous_iff_IsExtensionPair`; the converse restricts an automorphism.

## Main definitions

* `FirstOrder.Language.FGCofinal`: every finitely generated substructure lies in a member.
* `FirstOrder.Language.ExtensionRich`: finite partial embeddings into members extend to members.

## Main results

* `FirstOrder.Language.isExtensionPair_of_extensionRich`: a cofinal extension-rich family makes
  `M` an extension pair with itself.
* `FirstOrder.Language.extensionRich_iff_isUltrahomogeneous`: under cofinality and countable
  generation, extension richness is ultrahomogeneity.
* `FirstOrder.Language.fgCofinal_of_directed`: a directed family covering `M`, over a nonempty
  index type, is cofinal.
* `FirstOrder.Language.age_eq_iUnion_of_fgCofinal` and `FirstOrder.Language.age_eq_of_fgCofinal`:
  the age of `M` is the union of the ages of the members, and equals a hereditary class containing
  the members and covered by them.
* `FirstOrder.Language.isFraisseLimit_of_extensionRich`: the resulting Fraïssé limit.

## References

* Ported from `cameronfreer/computable-model-theory` at commit
  `5d5f65cef1e47776f0e3e60b3bacfda507f00aed`,
  `ComputableModelTheory/ModelTheory/ExtensionRichFamily.lean`.
-/

public section

universe u v w z

namespace FirstOrder.Language

open Substructure CategoryTheory

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {I : Type z}

section Family

variable (U : I → L.Substructure M)

/-- **Finite cofinality**: every finitely generated substructure lies in some member. -/
def FGCofinal : Prop :=
  ∀ S : L.Substructure M, S.FG → ∃ i, S ≤ U i

/-- **Extension richness**: an embedding into `U i` of a finitely generated `S ≤ T`, for a finitely
generated `T ≤ U i`, extends along `S ≤ T` to an embedding of `T` into some member `U j`, the
square commuting in `M`. -/
def ExtensionRich : Prop :=
  ∀ (i : I) (S T : L.Substructure M), S.FG → T.FG →
    ∀ (hST : S ≤ T), T ≤ U i → ∀ f : S ↪[L] U i,
      ∃ (j : I) (g : T ↪[L] U j),
        ∀ a : S, (g (Substructure.inclusion hST a) : M) = (f a : M)

variable {U}

/-- Unfolding lemma for `FirstOrder.Language.FGCofinal`. -/
theorem fgCofinal_iff : FGCofinal U ↔ ∀ S : L.Substructure M, S.FG → ∃ i, S ≤ U i :=
  Iff.rfl

/-- Unfolding lemma for `FirstOrder.Language.ExtensionRich`. -/
theorem extensionRich_iff :
    ExtensionRich U ↔ ∀ (i : I) (S T : L.Substructure M), S.FG → T.FG →
      ∀ (hST : S ≤ T), T ≤ U i → ∀ f : S ↪[L] U i,
        ∃ (j : I) (g : T ↪[L] U j),
          ∀ a : S, (g (Substructure.inclusion hST a) : M) = (f a : M) :=
  Iff.rfl

/-- **The self-extension pair.** A cofinal extension-rich family makes `M` an extension pair with
itself, with no countability and no nonemptiness. -/
theorem isExtensionPair_of_extensionRich (hcof : FGCofinal U) (hrich : ExtensionRich U) :
    L.IsExtensionPair M M := by
  refine isExtensionPair_iff_exists_embedding_closure_singleton_sup.2 fun S hS f m ↦ ?_
  -- place `S`, the new point and the image of `f` inside one member, and extend there
  have hT : (closure L {m} ⊔ S).FG := (fg_closure_singleton m).sup hS
  obtain ⟨i, hi⟩ := hcof _ (hT.sup (((S.fg_iff_structure_fg).1 hS).range f.toHom))
  have hTi : closure L {m} ⊔ S ≤ U i := le_sup_left.trans hi
  have hfi : ∀ x, f x ∈ U i := fun x ↦ hi (le_sup_right (a := closure L {m} ⊔ S) ⟨x, rfl⟩)
  obtain ⟨j, g, hg⟩ := hrich i S _ hS hT le_sup_right hTi (Embedding.codRestrict (U i) f hfi)
  refine ⟨(U j).subtype.comp g, ?_⟩
  ext x
  exact (hg x).symm

/-- **Ultrahomogeneity** of a countably generated structure from a cofinal extension-rich family. -/
theorem isUltrahomogeneous_of_extensionRich (hCG : Structure.CG L M) (hcof : FGCofinal U)
    (hrich : ExtensionRich U) : L.IsUltrahomogeneous M :=
  (isUltrahomogeneous_iff_IsExtensionPair hCG).2 (isExtensionPair_of_extensionRich hcof hrich)

/-- **The converse**: under cofinality, ultrahomogeneity gives extension richness. No countable
generation is needed: extend to an automorphism, restrict it to `T`, and place its finitely
generated image in a member. -/
theorem extensionRich_of_isUltrahomogeneous (hcof : FGCofinal U)
    (hU : L.IsUltrahomogeneous M) : ExtensionRich U := by
  intro i S T hS hT hST _ f
  obtain ⟨σ, hσ⟩ := hU S hS ((U i).subtype.comp f)
  obtain ⟨j, hj⟩ := hcof _ (Substructure.FG.map σ.toHom hT)
  have hmem : ∀ x : T, σ.toEmbedding.comp T.subtype x ∈ U j := fun x ↦ hj ⟨x, x.property, rfl⟩
  refine ⟨j, Embedding.codRestrict (U j) (σ.toEmbedding.comp T.subtype) hmem, fun a ↦ ?_⟩
  exact (DFunLike.congr_fun hσ a).symm

/-- **Extension richness is ultrahomogeneity**, under cofinality and countable generation. -/
theorem extensionRich_iff_isUltrahomogeneous (hcof : FGCofinal U) (hCG : Structure.CG L M) :
    ExtensionRich U ↔ L.IsUltrahomogeneous M :=
  ⟨isUltrahomogeneous_of_extensionRich hCG hcof, extensionRich_of_isUltrahomogeneous hcof⟩

/-- **Directed exhaustion gives cofinality**, over a nonempty index type. The index type must be
nonempty: on an empty carrier, the empty family is directed and covers every point. -/
theorem fgCofinal_of_directed [Nonempty I] (hdir : Directed (· ≤ ·) U)
    (hcov : ∀ x : M, ∃ i, x ∈ U i) : FGCofinal U := by
  classical
  intro S hS
  obtain ⟨s, hs, rfl⟩ := Substructure.fg_def.1 hS
  choose idx hidx using hcov
  obtain ⟨k, hk⟩ := hdir.finset_le (hs.toFinset.image idx)
  refine ⟨k, closure_le.2 fun x hx ↦ hk (idx x) ?_ (hidx x)⟩
  exact Finset.mem_image.2 ⟨x, hs.mem_toFinset.2 hx, rfl⟩

/-- **The age is the union of the members' ages**, under cofinality. -/
theorem age_eq_iUnion_of_fgCofinal (hcof : FGCofinal U) :
    L.age M = ⋃ i, L.age (U i) := by
  ext N
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨hN, ⟨e⟩⟩
    obtain ⟨i, hi⟩ := hcof _ (hN.range e.toHom)
    exact ⟨i, hN, ⟨Embedding.codRestrict (U i) e fun x ↦ hi ⟨x, rfl⟩⟩⟩
  · rintro ⟨i, hN, ⟨e⟩⟩
    exact ⟨hN, ⟨(U i).subtype.comp e⟩⟩

/-- **The age, identified with a class**: under cofinality, the age of `M` is any hereditary class
of finitely generated structures that contains every member and embeds each of its elements into
some member. -/
theorem age_eq_of_fgCofinal (K : Set (Bundled.{w} L.Structure)) (hK : Hereditary K)
    (hstage : ∀ i, Bundled.of (c := L.Structure) (U i) ∈ K)
    (hcov : ∀ N ∈ K, ∃ i, Nonempty (N ↪[L] U i))
    (hfg : ∀ N ∈ K, Structure.FG L N) (hcof : FGCofinal U) : L.age M = K := by
  rw [age_eq_iUnion_of_fgCofinal hcof]
  ext N
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hN⟩
    exact hK _ (hstage i) hN
  · intro hN
    obtain ⟨i, he⟩ := hcov N hN
    exact ⟨i, hfg N hN, he⟩

/-- **A Fraïssé limit** from a cofinal extension-rich family whose members lie in a hereditary
class of finitely generated structures and cover it. -/
theorem isFraisseLimit_of_extensionRich [Countable (Σ n, L.Functions n)] [Countable M]
    (K : Set (Bundled.{w} L.Structure)) (hcof : FGCofinal U) (hrich : ExtensionRich U)
    (hK : Hereditary K) (hstage : ∀ i, Bundled.of (c := L.Structure) (U i) ∈ K)
    (hcov : ∀ N ∈ K, ∃ i, Nonempty (N ↪[L] U i)) (hfg : ∀ N ∈ K, Structure.FG L N) :
    L.IsFraisseLimit K M :=
  ⟨isUltrahomogeneous_of_extensionRich Structure.cg_of_countable hcof hrich,
    age_eq_of_fgCofinal K hK hstage hcov hfg hcof⟩

end Family

end FirstOrder.Language
