/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.DirectLimit
public import Mathlib.ModelTheory.ElementaryMaps
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding

/-!
# Stages of a direct limit of structures

General facts about Mathlib's direct limit `FirstOrder.Language.DirectLimit G f` of a directed
system of embeddings `f i j : G i ↪ G j`, relating it to its stages:

* `FirstOrder.Language.DirectLimit.of_comp_f`: the canonical maps of the stages commute with the
  transition maps, as an equation of embeddings;
* `FirstOrder.Language.DirectLimit.exists_of_comp_eq`: an embedding of a finitely generated
  structure into the direct limit factors through the canonical map of a stage;
* `FirstOrder.Language.DirectLimit.elementaryLift`: a compatible family of elementary embeddings
  from the stages into a structure `P` induces an elementary embedding of the direct limit into
  `P`.
* `FirstOrder.Language.DirectLimit.elementaryEmbedding_ext`: two elementary embeddings out of the
  direct limit agree when they agree on every stage.
* `FirstOrder.Language.DirectLimit.liftEquivOfSurjective`: a jointly surjective compatible family
  of embeddings induces an isomorphism from the direct limit onto the target structure.
* the direct limit of countably many countable stages is countable.

For a chain of embeddings indexed by `ℕ`, the composites
`FirstOrder.Language.DirectedSystem.natLERec` are computed one step at a time
(`FirstOrder.Language.DirectedSystem.natLERec_succ`), propagate compatible sequences of stage
elements (`FirstOrder.Language.DirectedSystem.natLERec_apply_of_step`), and are elementary when
every step is (`FirstOrder.Language.DirectedSystem.realize_natLERec`).

## Main results

* `FirstOrder.Language.DirectLimit.exists_of_comp_eq`: factorization through a stage.
* `FirstOrder.Language.DirectLimit.elementaryLift`: universal property for elementary embeddings.
* `FirstOrder.Language.DirectLimit.liftEquivOfSurjective`: isomorphism from a jointly surjective
  compatible family of embeddings.
-/

public section

universe w

namespace FirstOrder.Language

open Structure

variable {L : Language}

namespace DirectedSystem

variable {G' : ℕ → Type w} [∀ n, L.Structure (G' n)] (f' : ∀ n, G' n ↪[L] G' (n + 1))

/-- The composite of a chain of embeddings from a stage to itself is the identity. -/
@[simp]
theorem natLERec_self (n : ℕ) (h : n ≤ n) : natLERec f' n n h = Embedding.refl L (G' n) :=
  Nat.leRecOn_self _

/-- The composite of a chain of embeddings up to the stage after `n` is the step at `n` after the
composite up to `n`. -/
theorem natLERec_succ {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) :
    natLERec f' m (n + 1) h' = (f' n).comp (natLERec f' m n h) :=
  Nat.leRecOn_succ h _

/-- The composite of a chain of embeddings from a stage to the next one is the step at that
stage. -/
@[simp]
theorem natLERec_self_succ (n : ℕ) (h : n ≤ n + 1) : natLERec f' n (n + 1) h = f' n := by
  rw [natLERec_succ f' le_rfl, natLERec_self, Embedding.comp_refl]

/-- If a sequence of elements `x k` for `k ≥ m` is preserved by each adjacent transition embedding
`f' k`, then the composite embedding `natLERec f' m n h` carries `x m` to `x n`. -/
theorem natLERec_apply_of_step {m : ℕ} (x : ∀ k, m ≤ k → G' k)
    (hx : ∀ k (h : m ≤ k), f' k (x k h) = x (k + 1) (h.trans k.le_succ))
    {n : ℕ} (h : m ≤ n) :
    natLERec f' m n h (x m le_rfl) = x n h := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [natLERec_succ f' h, Embedding.comp_apply, ih]
    exact hx n h

/-- The composites of a chain of elementary embeddings indexed by `ℕ` are elementary. -/
theorem realize_natLERec (e : ∀ n, G' n ↪ₑ[L] G' (n + 1)) {m n : ℕ} (h : m ≤ n) {α : Type*}
    (φ : L.Formula α) (x : α → G' m) :
    φ.Realize (natLERec (fun k => (e k).toEmbedding) m n h ∘ x) ↔ φ.Realize x := by
  induction n, h using Nat.le_induction with
  | base => simp [Function.comp_def]
  | succ n h ih =>
    have hcomp : ⇑(natLERec (fun k => (e k).toEmbedding) m (n + 1) (h.trans n.le_succ)) ∘ x =
        e n ∘ (natLERec (fun k => (e k).toEmbedding) m n h ∘ x) :=
      funext fun _ => by simp [natLERec_succ _ h]
    rw [hcomp, ElementaryEmbedding.map_formula, ih]

end DirectedSystem

namespace DirectLimit

variable {ι : Type*} [Preorder ι] {G : ι → Type w} [∀ i, L.Structure (G i)]
  {f : ∀ i j, i ≤ j → G i ↪[L] G j} [IsDirectedOrder ι] [DirectedSystem G fun i j h => f i j h]
  [Nonempty ι]

/-- The canonical map of a stage, composed with a transition map into it, is the canonical map of
the earlier stage. This is `FirstOrder.Language.DirectLimit.of_f` as an equation of embeddings. -/
theorem of_comp_f {i j : ι} (hij : i ≤ j) : (of L ι G f j).comp (f i j hij) = of L ι G f i :=
  Embedding.ext fun _ => of_f

/-- **Factorization through a stage.** An embedding of a finitely generated structure into the
direct limit is the composite of an embedding into some stage with the canonical map of that
stage. -/
theorem exists_of_comp_eq {A : Type*} [L.Structure A] (hA : FG L A)
    (e : A ↪[L] DirectLimit G f) : ∃ i, ∃ g : A ↪[L] G i, (of L ι G f i).comp g = e := by
  obtain ⟨i, T, hT⟩ := exists_fg_substructure_in_Sigma _ (hA.range e.toHom)
  have hi : e.toHom.range ≤ (of L ι G f i).toHom.range := hT ▸ Hom.map_le_range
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

/-- A jointly surjective compatible family of embeddings from the stages of a directed system
into a structure `P` induces an isomorphism from the direct limit onto `P`. -/
noncomputable def liftEquivOfSurjective {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hsurj : ∀ z : P, ∃ i x, g i x = z) :
    DirectLimit G f ≃[L] P :=
  let k := lift L ι G f g hg
  { toEquiv := Equiv.ofBijective k ⟨k.injective, fun z => by
      obtain ⟨i, x, rfl⟩ := hsurj z
      exact ⟨of L ι G f i x, lift_of g hg x⟩⟩
    map_fun' := k.map_fun'
    map_rel' := k.map_rel' }

/-- The underlying function of `DirectLimit.liftEquivOfSurjective` is that of
`DirectLimit.lift`. -/
@[simp]
theorem coe_liftEquivOfSurjective {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hsurj : ∀ z : P, ∃ i x, g i x = z) :
    ⇑(liftEquivOfSurjective g hg hsurj) = lift L ι G f g hg :=
  (rfl)

/-- The underlying embedding of `DirectLimit.liftEquivOfSurjective` is `DirectLimit.lift`. -/
@[simp]
theorem liftEquivOfSurjective_toEmbedding {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hsurj : ∀ z : P, ∃ i x, g i x = z) :
    (liftEquivOfSurjective g hg hsurj).toEmbedding = lift L ι G f g hg :=
  Embedding.ext fun _ => rfl

/-- On each stage, `DirectLimit.liftEquivOfSurjective` agrees with the given embedding. -/
theorem liftEquivOfSurjective_of {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hsurj : ∀ z : P, ∃ i x, g i x = z) {i : ι} (x : G i) :
    liftEquivOfSurjective g hg hsurj (of L ι G f i x) = g i x :=
  lift_of g hg x

/-- Applying `DirectLimit.lift` after the inverse of `DirectLimit.liftEquivOfSurjective` is the
identity. -/
@[simp]
theorem lift_liftEquivOfSurjective_symm {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hsurj : ∀ z : P, ∃ i x, g i x = z) (z : P) :
    lift L ι G f g hg ((liftEquivOfSurjective g hg hsurj).symm z) = z :=
  (liftEquivOfSurjective g hg hsurj).apply_symm_apply z

/-- Applying the inverse of `DirectLimit.liftEquivOfSurjective` after `DirectLimit.lift` is the
identity. -/
@[simp]
theorem liftEquivOfSurjective_symm_lift {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hsurj : ∀ z : P, ∃ i x, g i x = z) (z : DirectLimit G f) :
    (liftEquivOfSurjective g hg hsurj).symm (lift L ι G f g hg z) = z :=
  (liftEquivOfSurjective g hg hsurj).symm_apply_apply z

/-- The inverse of `DirectLimit.liftEquivOfSurjective` sends each stage image `g i x` back to
`DirectLimit.of L ι G f i x`. -/
@[simp]
theorem liftEquivOfSurjective_symm_apply {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hsurj : ∀ z : P, ∃ i x, g i x = z) {i : ι} (x : G i) :
    (liftEquivOfSurjective g hg hsurj).symm (g i x) = of L ι G f i x := by
  rw [← lift_of g hg x, liftEquivOfSurjective_symm_lift]

/-- Two elementary embeddings out of a direct limit agree when they agree on every stage. -/
theorem elementaryEmbedding_ext {P : Type*} [L.Structure P]
    {F₁ F₂ : DirectLimit G f ↪ₑ[L] P}
    (h : ∀ i x, F₁ (of L ι G f i x) = F₂ (of L ι G f i x)) : F₁ = F₂ :=
  ElementaryEmbedding.ext fun z => DirectLimit.inductionOn z h

/-- A compatible family of elementary embeddings from the stages of a directed system into a
structure `P` induces an elementary embedding of the direct limit into `P`. Compatibility forces
every transition map to be elementary, so the canonical maps into the direct limit are elementary
by Tarski's elementary chain lemma (`FirstOrder.Language.DirectLimit.elementaryOf`). -/
noncomputable def elementaryLift {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪ₑ[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x) :
    DirectLimit G f ↪ₑ[L] P where
  toFun := lift L ι G f (fun i => (g i).toEmbedding) hg
  map_formula' n φ x := by
    have hf : ∀ i j hij ⦃m : ℕ⦄ (ψ : L.Formula (Fin m)) (y : Fin m → G i),
        ψ.Realize (f i j hij ∘ y) ↔ ψ.Realize y := fun i j hij =>
      aElementary_firstOrder_iff.1 <| (g j).aElementary_firstOrder.of_comp <| by
        rw [show (g j).toEmbedding.comp (f i j hij) = (g i).toEmbedding from
          Embedding.ext (hg i j hij)]
        exact (g i).aElementary_firstOrder
    obtain ⟨i, y, rfl⟩ := exists_quotient_mk'_sigma_mk'_eq G f x
    have h1 : ⇑(lift L ι G f (fun j => (g j).toEmbedding) hg) ∘
        (fun a => (⟦Structure.Sigma.mk f i (y a)⟧ : DirectLimit G f)) = ⇑(g i) ∘ y :=
      funext fun a => lift_quotient_mk'_sigma_mk' (fun j => (g j).toEmbedding) hg (y a)
    have h2 : (fun a => (⟦Structure.Sigma.mk f i (y a)⟧ : DirectLimit G f)) =
        ⇑(elementaryOf hf i) ∘ y :=
      funext fun a => by simp [of_apply]
    rw [h1, (g i).map_formula φ y, h2, (elementaryOf hf i).map_formula φ y]

/-- The underlying function of `DirectLimit.elementaryLift` is that of `DirectLimit.lift`. -/
@[simp]
theorem coe_elementaryLift {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪ₑ[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x) :
    ⇑(elementaryLift g hg) = lift L ι G f (fun i => (g i).toEmbedding) hg :=
  (rfl)

/-- The underlying embedding of `DirectLimit.elementaryLift` is `DirectLimit.lift`. -/
@[simp]
theorem elementaryLift_toEmbedding {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪ₑ[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x) :
    (elementaryLift g hg).toEmbedding = lift L ι G f (fun i => (g i).toEmbedding) hg :=
  Embedding.ext fun _ => rfl

/-- On each stage, `DirectLimit.elementaryLift` agrees with the given elementary embedding. -/
theorem elementaryLift_of {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪ₑ[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    {i : ι} (x : G i) :
    elementaryLift g hg (of L ι G f i x) = g i x :=
  lift_of (fun i => (g i).toEmbedding) hg x

/-- Uniqueness of `DirectLimit.elementaryLift`: an elementary embedding out of the direct limit
that agrees with a compatible family on every stage equals its lift. -/
theorem elementaryLift_unique {P : Type*} [L.Structure P]
    (g : ∀ i, G i ↪ₑ[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (F : DirectLimit G f ↪ₑ[L] P) (hF : ∀ i x, F (of L ι G f i x) = g i x) :
    F = elementaryLift g hg :=
  elementaryEmbedding_ext fun i x => (hF i x).trans (elementaryLift_of g hg x).symm

end DirectLimit

end FirstOrder.Language
