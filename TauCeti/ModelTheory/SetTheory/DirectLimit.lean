/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.DirectLimit
public import TauCeti.ModelTheory.SetTheory.ZFC
import TauCeti.ModelTheory.Basic

/-!
# Membership properties of direct limits for the language of set theory

For a nonempty directed system of structures `G i` for the first-order language of set theory
`FirstOrder.Language.set` with transition embeddings `f i k : G i ↪[Language.set] G k`, the
direct limit `FirstOrder.Language.DirectLimit G f` inherits the basic structural properties of
its membership relation from the stages:

* membership is extensional whenever membership in every stage is extensional, so a direct limit
  of models of Extensionality satisfies Extensionality;
* membership is `u`-set-like whenever the index preorder is `u`-small and membership in every
  stage is `u`-set-like;
* membership is well-founded whenever some compatible family of embeddings maps the system into
  a structure whose membership relation is well-founded.

## Main declarations

* `FirstOrder.Language.DirectLimit.eq_of_forall_relMap_mem_iff`,
  `FirstOrder.Language.DirectLimit.realize_extensionality`: extensionality of membership in a
  direct limit of extensional structures for `Language.set`.
* `FirstOrder.Language.DirectLimit.small_relMap_mem`: membership in a direct limit of a small
  directed system of set-like structures is set-like.
* `FirstOrder.Language.DirectLimit.wellFounded_relMap_mem_of_lift`: well-foundedness from a
  compatible family of embeddings into a well-founded structure.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 17 (direct
  limits of transitive models).
* Akihiro Kanamori, *The Higher Infinite*, 2nd ed., Springer (2009), §5 (elementary embeddings
  and direct limits).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language Structure

namespace FirstOrder.Language.DirectLimit

variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {G : ι → Type w} [∀ i, Language.set.Structure (G i)]
  {f : ∀ i k, i ≤ k → G i ↪[Language.set] G k}
  [DirectedSystem G fun i k h ↦ f i k h]

/-- Membership in a direct limit of structures for `Language.set` is extensional whenever
membership in every stage is extensional. -/
theorem eq_of_forall_relMap_mem_iff
    (hext : ∀ i (a b : G i),
      (∀ c, RelMap Language.mem ![c, a] ↔ RelMap Language.mem ![c, b]) → a = b)
    {x y : DirectLimit G f}
    (h : ∀ z, RelMap Language.mem ![z, x] ↔ RelMap Language.mem ![z, y]) : x = y := by
  obtain ⟨i, a, rfl⟩ := exists_of x
  obtain ⟨j, b, rfl⟩ := exists_of y
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  rw [← of_f (hij := hik), ← of_f (hij := hjk)] at h ⊢
  refine congrArg (of Language.set ι G f k) (hext k _ _ fun c ↦ ?_)
  simpa only [StrongHomClass.relMap_pair_iff] using h (of Language.set ι G f k c)

/-- A direct limit of models of Extensionality satisfies Extensionality. -/
theorem realize_extensionality (hext : ∀ i, G i ⊨ set.extensionality) :
    DirectLimit G f ⊨ set.extensionality :=
  set.realize_extensionality.2 fun _ _ ↦
    eq_of_forall_relMap_mem_iff fun i ↦ set.realize_extensionality.1 (hext i)

/-- Membership in a direct limit of a `u`-small directed system of `u`-set-like structures for
`Language.set` is `u`-set-like. -/
theorem small_relMap_mem [Small.{u} ι]
    (hsmall : ∀ i (a : G i), Small.{u} {b : G i // RelMap Language.mem ![b, a]})
    (x : DirectLimit G f) :
    Small.{u} {y : DirectLimit G f // RelMap Language.mem ![y, x]} := by
  induction x using DirectLimit.inductionOn with
  | ih i a =>
    have : ∀ k : {k : ι // i ≤ k},
        Small.{u} {b : G k.val // RelMap Language.mem ![b, f i k.val k.property a]} :=
      fun k ↦ hsmall k.val (f i k.val k.property a)
    let φ : (Σ k : {k : ι // i ≤ k},
        {b : G k.val // RelMap Language.mem ![b, f i k.val k.property a]}) →
        DirectLimit G f := fun ⟨k, b⟩ ↦ of Language.set ι G f k.val b.val
    refine small_subset (s := Set.range φ)
      (t := {y : DirectLimit G f | RelMap Language.mem ![y, of Language.set ι G f i a]})
      fun y hy ↦ ?_
    obtain ⟨l, b, rfl⟩ := exists_of y
    obtain ⟨k, hik, hlk⟩ := directed_of (· ≤ ·) i l
    rw [← of_f (hij := hik), ← of_f (hij := hlk)] at hy
    have hrel := (StrongHomClass.relMap_pair_iff (of Language.set ι G f k) Language.mem _ _).1 hy
    exact ⟨⟨⟨k, hik⟩, ⟨f l k hlk b, hrel⟩⟩, of_f⟩

/-- Membership in a direct limit is well-founded whenever a compatible family of embeddings maps
the system into a structure whose membership relation is well-founded. -/
theorem wellFounded_relMap_mem_of_lift {P : Type*} [Language.set.Structure P]
    (hwf : WellFounded fun a b : P ↦ RelMap Language.mem ![a, b])
    (k : ∀ i, G i ↪[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x) :
    WellFounded fun x y : DirectLimit G f ↦ RelMap Language.mem ![x, y] :=
  let g := DirectLimit.lift Language.set ι G f k hk
  Subrelation.wf (fun {_ _} hxy ↦ (StrongHomClass.relMap_pair_iff g Language.mem _ _).2 hxy)
    (InvImage.wf g hwf)

end FirstOrder.Language.DirectLimit
