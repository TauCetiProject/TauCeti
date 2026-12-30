/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.FinitelyGenerated
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Perm
public import TauCeti.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.MulAction

/-!
# Automorphism groups of first-order structures

For a first-order language `L` and an `L`-structure `M`, the automorphism group
`FirstOrder.Language.autGroup L M` is the subgroup of `Equiv.Perm M` formed by the underlying
permutations of the automorphisms `M ≃[L] M`. Seeing it inside `Equiv.Perm M` gives it the
subspace topology of the topology of pointwise convergence. With the discrete topology on `M`,
this is the topology in which automorphism groups of countable structures are Polish groups, as
used in the topological dynamics of automorphism groups.

A permutation is an automorphism exactly when it commutes with the function symbols and preserves
every relation in both directions. For a relational language this says that the permutation fixes
the relational configuration of `M` under the logic action, so the automorphism group is a
stabilizer of the logic action (`FirstOrder.Language.autGroup_eq_stabilizer`, in
`TauCeti.ModelTheory.RelationalConfiguration.Isomorphism`). With the discrete topology on `M` it
is a closed subgroup for every language, hence a Polish group when `M` is countable. Its pointwise
stabilizers of finite sets are open and form a neighbourhood basis at the identity
(`Subgroup.hasBasis_nhds_one_fixingSubgroup` and `Subgroup.isOpen_fixingSubgroup`, applied to
`L.autGroup M`). In a language without symbols, such as `Language.empty`, every permutation is an
automorphism.

The automorphism group acts on the embeddings `A ↪[L] M` of another structure `A` by composition.
The stabilizer of an embedding is the pointwise stabilizer of its range, or of the image of any
generating set. So for finitely generated `A` and the discrete topology on `M` the action on the
discrete space `A ↪[L] M` is continuous.

## Main definitions

* `FirstOrder.Language.autGroup L M` — the automorphism group of `M` as a subgroup of
  `Equiv.Perm M`;
* `FirstOrder.Language.autGroupEquiv L M` — its elements are the automorphisms `M ≃[L] M`;
* `FirstOrder.Language.autGroupEquivPerm L M` — in a language without symbols, the automorphism
  group is all of `Equiv.Perm M`, as a topological group;
* `FirstOrder.Language.autGroup.instMulActionEmbedding` — the action of `L.autGroup M` on
  `A ↪[L] M` by composition.

## Main results

* `FirstOrder.Language.mem_autGroup_iff` — a permutation is an automorphism exactly when it
  commutes with the functions and preserves and reflects the relations;
* `FirstOrder.Language.mem_autGroup_iff_forall_relMap` — the relational case;
* `FirstOrder.Language.autGroup_sum` — the automorphisms for the sum of two languages are the common
  automorphisms;
* `FirstOrder.Language.isClosed_autGroup` — with the discrete topology on `M`, the automorphism
  group is closed, so it is Polish when `M` is countable;
* `FirstOrder.Language.autGroup_eq_top` — in a language without symbols every permutation is an
  automorphism;
* `FirstOrder.Language.autGroup.stabilizer_embedding` — the stabilizer of an embedding is the
  pointwise stabilizer of its range;
* `FirstOrder.Language.autGroup.continuousSMul_embedding` — the action on the embeddings of a
  finitely generated structure is continuous for the discrete topologies.

## References

* A. S. Kechris, V. G. Pestov and S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005) (automorphism groups of
  countable structures as closed subgroups of `S∞`).
* Su Gao, *Invariant Descriptive Set Theory* (the logic action and its stabilizers).
-/

public section

universe u v w

namespace FirstOrder.Language

open Structure

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- The **automorphism group** of an `L`-structure `M`: the subgroup of `Equiv.Perm M` formed by
the underlying permutations of the automorphisms `M ≃[L] M`. -/
def autGroup : Subgroup (Equiv.Perm M) where
  carrier := Set.range fun e : M ≃[L] M => e.toEquiv
  one_mem' := ⟨Equiv.refl L M, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨e, rfl⟩ ⟨f, rfl⟩
    exact ⟨e.comp f, rfl⟩
  inv_mem' := by
    rintro _ ⟨e, rfl⟩
    exact ⟨e.symm, rfl⟩

variable {L M}

/-- A permutation lies in the automorphism group exactly when it underlies an automorphism. -/
theorem mem_autGroup_iff_exists {σ : Equiv.Perm M} :
    σ ∈ L.autGroup M ↔ ∃ e : M ≃[L] M, e.toEquiv = σ :=
  Iff.rfl

/-- The underlying permutation of an automorphism lies in the automorphism group. -/
@[simp]
theorem Equiv.toEquiv_mem_autGroup (e : M ≃[L] M) : e.toEquiv ∈ L.autGroup M :=
  ⟨e, rfl⟩

/-- A permutation is an automorphism exactly when it commutes with every function symbol and
preserves every relation in both directions. -/
theorem mem_autGroup_iff {σ : Equiv.Perm M} :
    σ ∈ L.autGroup M ↔
      (∀ {n} (f : L.Functions n) (x : Fin n → M), σ (funMap f x) = funMap f (σ ∘ x)) ∧
        ∀ {n} (R : L.Relations n) (x : Fin n → M), RelMap R (σ ∘ x) ↔ RelMap R x := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨fun f x => e.map_fun f x, fun R x => e.map_rel R x⟩
  · rintro ⟨hf, hR⟩
    exact ⟨⟨σ, hf, hR⟩, rfl⟩

/-- In a relational language, a permutation is an automorphism exactly when it preserves every
relation in both directions. -/
theorem mem_autGroup_iff_forall_relMap [L.IsRelational] {σ : Equiv.Perm M} :
    σ ∈ L.autGroup M ↔ ∀ {n} (R : L.Relations n) (x : Fin n → M), RelMap R (σ ∘ x) ↔ RelMap R x :=
  mem_autGroup_iff.trans (and_iff_right fun f => isEmptyElim f)

/-! ### Elements of the automorphism group as automorphisms -/

variable (L M) in
/-- The elements of the automorphism group are the automorphisms `M ≃[L] M`. -/
def autGroupEquiv : L.autGroup M ≃ (M ≃[L] M) where
  toFun σ := ⟨σ, (mem_autGroup_iff.1 σ.property).1, (mem_autGroup_iff.1 σ.property).2⟩
  invFun e := ⟨e.toEquiv, e.toEquiv_mem_autGroup⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The automorphism attached to an element of the automorphism group acts as that permutation. -/
@[simp]
theorem coe_autGroupEquiv (σ : L.autGroup M) : ⇑(autGroupEquiv L M σ) = ⇑(σ : Equiv.Perm M) :=
  (rfl)

/-- The underlying permutation of the automorphism attached to `σ` is `σ`. -/
@[simp]
theorem toEquiv_autGroupEquiv (σ : L.autGroup M) :
    (autGroupEquiv L M σ).toEquiv = (σ : Equiv.Perm M) :=
  (rfl)

/-- An automorphism, seen in the automorphism group, is its underlying permutation. -/
@[simp]
theorem coe_autGroupEquiv_symm_apply (e : M ≃[L] M) :
    ((autGroupEquiv L M).symm e : Equiv.Perm M) = e.toEquiv :=
  (rfl)

/-- The identity of the automorphism group is the identity automorphism. -/
@[simp]
theorem autGroupEquiv_one : autGroupEquiv L M 1 = Equiv.refl L M :=
  (rfl)

/-- Multiplication in the automorphism group is composition of automorphisms. -/
@[simp]
theorem autGroupEquiv_mul (σ τ : L.autGroup M) :
    autGroupEquiv L M (σ * τ) = (autGroupEquiv L M σ).comp (autGroupEquiv L M τ) :=
  (rfl)

/-- Inversion in the automorphism group is the inverse automorphism. -/
@[simp]
theorem autGroupEquiv_inv (σ : L.autGroup M) :
    autGroupEquiv L M σ⁻¹ = (autGroupEquiv L M σ).symm :=
  (rfl)

/-! ### Expansions -/

/-- The automorphisms of a structure in the sum of two languages are the permutations that are
automorphisms for both languages. -/
theorem autGroup_sum {L' : Language} [L'.Structure M] :
    (L.sum L').autGroup M = L.autGroup M ⊓ L'.autGroup M := by
  ext σ
  simp only [Subgroup.mem_inf, mem_autGroup_iff]
  refine ⟨fun h => ⟨⟨fun f => ?_, fun R => ?_⟩, ⟨fun f => ?_, fun R => ?_⟩⟩,
    fun h => ⟨fun f => ?_, fun R => ?_⟩⟩
  · simpa only [funMap_sumInl] using h.1 (.inl f)
  · simpa only [relMap_sumInl] using h.2 (.inl R)
  · simpa only [funMap_sumInr] using h.1 (.inr f)
  · simpa only [relMap_sumInr] using h.2 (.inr R)
  · rcases f with f | f
    · simpa only [funMap_sumInl] using h.1.1 f
    · simpa only [funMap_sumInr] using h.2.1 f
  · rcases R with R | R
    · simpa only [relMap_sumInl] using h.1.2 R
    · simpa only [relMap_sumInr] using h.2.2 R

/-! ### Languages without symbols -/

/-- In a language with neither function nor relation symbols, such as `Language.empty`, every
permutation is an automorphism. -/
@[simp]
theorem autGroup_eq_top [L.IsRelational] [L.IsAlgebraic] : L.autGroup M = ⊤ :=
  eq_top_iff.2 fun _ _ => mem_autGroup_iff.2 ⟨fun f => isEmptyElim f, fun R => isEmptyElim R⟩

variable (L M) in
/-- In a language with neither function nor relation symbols, such as `Language.empty`, the
automorphism group is the whole permutation group, as a topological group. -/
def autGroupEquivPerm [TopologicalSpace M] [L.IsRelational] [L.IsAlgebraic] :
    L.autGroup M ≃ₜ* Equiv.Perm M :=
  ((ContinuousMulEquiv.refl _).ofSubgroups _ ⊤ (by
    rw [autGroup_eq_top]
    exact Subgroup.map_top_of_surjective _ (ContinuousMulEquiv.refl _).surjective)).trans
    Subgroup.topContinuousMulEquiv

/-- The identification with `Equiv.Perm M` forgets membership in the automorphism group. -/
@[simp]
theorem autGroupEquivPerm_apply [TopologicalSpace M] [L.IsRelational] [L.IsAlgebraic]
    (σ : L.autGroup M) : autGroupEquivPerm L M σ = σ := by
  simp [autGroupEquivPerm]

/-- Every permutation, seen in the automorphism group, is itself. -/
@[simp]
theorem coe_autGroupEquivPerm_symm_apply [TopologicalSpace M] [L.IsRelational] [L.IsAlgebraic]
    (σ : Equiv.Perm M) : ((autGroupEquivPerm L M).symm σ : Equiv.Perm M) = σ := by
  simp [autGroupEquivPerm, ContinuousMulEquiv.symm_apply_eq]

/-! ### The action on embeddings -/

namespace autGroup

variable {A : Type*} [L.Structure A]

/-- An element of the automorphism group of `M` acts on the embeddings of `A` into `M` by
composition with the corresponding automorphism. -/
instance instSMulEmbedding : SMul (L.autGroup M) (A ↪[L] M) where
  smul σ f := (autGroupEquiv L M σ).toEmbedding.comp f

/-- An element of the automorphism group acts on embeddings by composition with the
corresponding automorphism. -/
theorem smul_embedding_def (σ : L.autGroup M) (f : A ↪[L] M) :
    σ • f = (autGroupEquiv L M σ).toEmbedding.comp f :=
  (rfl)

/-- The action of the automorphism group on embeddings is pointwise. -/
@[simp]
theorem smul_embedding_apply (σ : L.autGroup M) (f : A ↪[L] M) (a : A) :
    (σ • f) a = σ • f a := by
  simp [smul_embedding_def, Subgroup.smul_def]

/-- The automorphism group of `M` acts on the embeddings of `A` into `M` by composition. -/
instance instMulActionEmbedding : MulAction (L.autGroup M) (A ↪[L] M) where
  one_smul f := Embedding.ext fun a => by rw [smul_embedding_apply, one_smul]
  mul_smul σ τ f := Embedding.ext fun a => by simp only [smul_embedding_apply, mul_smul]

/-- The action of the automorphism group commutes with precomposition. -/
@[simp]
theorem smul_embedding_comp {B : Type*} [L.Structure B] (σ : L.autGroup M) (f : B ↪[L] M)
    (e : A ↪[L] B) : (σ • f).comp e = σ • f.comp e := by
  rw [smul_embedding_def, smul_embedding_def, Embedding.comp_assoc]

/-- An automorphism that fixes a set pointwise fixes the substructure generated by it pointwise. -/
@[simp]
theorem fixingSubgroup_closure (s : Set M) :
    fixingSubgroup (L.autGroup M) (Substructure.closure L s : Set M) =
      fixingSubgroup (L.autGroup M) s := by
  refine le_antisymm (fixingSubgroup_antitone _ _ Substructure.subset_closure) fun σ hσ => ?_
  rw [mem_fixingSubgroup_iff] at hσ ⊢
  have := Hom.eqOn_closure (f := (autGroupEquiv L M σ).toHom) (g := Hom.id L M) (s := s)
    fun x hx => by simpa [Subgroup.smul_def] using hσ x hx
  exact fun x hx => by simpa [Subgroup.smul_def] using this hx

/-- The stabilizer of an embedding is the pointwise stabilizer of its range. -/
theorem stabilizer_embedding (f : A ↪[L] M) :
    MulAction.stabilizer (L.autGroup M) f = fixingSubgroup (L.autGroup M) (Set.range f) := by
  ext σ
  simp [mem_fixingSubgroup_iff, Embedding.ext_iff]

end autGroup

/-! ### Topology -/

variable [TopologicalSpace M] [DiscreteTopology M]

variable (L M) in
/-- With the discrete topology on `M`, the automorphism group is a closed subgroup of
`Equiv.Perm M`, for every language. -/
theorem isClosed_autGroup : IsClosed (L.autGroup M : Set (Equiv.Perm M)) := by
  have hc : ∀ {n} (x : Fin n → M), Continuous fun σ : Equiv.Perm M => σ ∘ x :=
    fun x => continuous_pi fun i => Equiv.Perm.continuous_apply (x i)
  have h : (L.autGroup M : Set (Equiv.Perm M)) =
      (⋂ (n) (f : L.Functions n) (x : Fin n → M),
          {σ : Equiv.Perm M | σ (funMap f x) = funMap f (σ ∘ x)}) ∩
        ⋂ (n) (R : L.Relations n) (x : Fin n → M),
          {σ : Equiv.Perm M | RelMap R (σ ∘ x) ↔ RelMap R x} := by
    ext σ
    simp only [SetLike.mem_coe, mem_autGroup_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [h]
  refine (isClosed_iInter fun n => isClosed_iInter fun f => isClosed_iInter fun x => ?_).inter
    (isClosed_iInter fun n => isClosed_iInter fun R => isClosed_iInter fun x => ?_)
  · exact isClosed_eq (Equiv.Perm.continuous_apply _) (continuous_of_discreteTopology.comp (hc x))
  · exact (isClopen_discrete {y : Fin n → M | RelMap R y ↔ RelMap R x}).isClosed.preimage (hc x)

/-- The automorphism group of a countable structure, with the discrete topology on its carrier, is
a Polish group. -/
instance instPolishSpaceAutGroup [Countable M] : PolishSpace (L.autGroup M) :=
  (isClosed_autGroup L M).polishSpace

/-- With the discrete topology on `M`, the automorphism group of `M` acts continuously on the
discrete space of embeddings of a finitely generated structure into `M`. -/
theorem autGroup.continuousSMul_embedding {A : Type*} [L.Structure A]
    [TopologicalSpace (A ↪[L] M)] [DiscreteTopology (A ↪[L] M)] (hA : FG L A) :
    ContinuousSMul (L.autGroup M) (A ↪[L] M) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun f => ?_
  obtain ⟨s, hs, hsf⟩ := Substructure.fg_def.1 (hA.range f.toHom)
  rw [stabilizer_embedding, ← Embedding.coe_toHom, ← Hom.range_coe, ← hsf, fixingSubgroup_closure]
  exact (L.autGroup M).isOpen_fixingSubgroup hs

end FirstOrder.Language
