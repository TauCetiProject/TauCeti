/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Geometry.Hodge.DolbeaultComplex.Deligne.Basic

/-!
# Exactness of the Deligne functor

A short exact sequence `0 → A' → A → A'' → 0` of real Dolbeault complexes induces, for every
integer `p`, a short exact sequence `0 → D(A', p) → D(A, p) → D(A'', p) → 0` of Deligne
complexes. The terms of `D(A, p)` are the vectors of a real twist `A_ℝ(q)` lying in a sum of type
pieces, for a set of types stable under exchanging the two indices; since morphisms of real
Dolbeault complexes commute with conjugation and with the type projections, an injective morphism
reflects these conditions, and a surjective one maps the terms onto each other: a preimage of a
vector of `D(A'', p)` is corrected to one in `D(A, p)` by projecting it to the types and to the
real twist.

## Main results

* `TauCeti.Hodge.DolbeaultComplex.Hom.map_mem_delignePiece_iff`: an injective morphism reflects
  membership in the Deligne terms.
* `TauCeti.Hodge.DolbeaultComplex.Hom.exists_mem_delignePiece`: a surjective morphism maps each
  Deligne term onto the corresponding one.
* `TauCeti.Hodge.DolbeaultComplex.shortExact_deligneMap`: the Deligne functor `D(·, p)` is exact.

## References

* J. I. Burgos Gil, J. Kramer, U. Kühn, *Cohomological arithmetic Chow rings*, J. Inst. Math.
  Jussieu 6 (2007), Definition 5.10 and Remark 5.11.
-/

public section

open CategoryTheory TauCeti.DirectSum

namespace TauCeti.Hodge

namespace DolbeaultComplex

section Hom

variable {A : Type*} [AddCommGroup A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  [DirectSum.Decomposition 𝒜] {X : DolbeaultComplex 𝒜}
  {B : Type*} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  [DirectSum.Decomposition ℬ] {Y : DolbeaultComplex ℬ}

/-- A morphism of real Dolbeault complexes carries the projection of `x` to the types in `S` and
then to the real twist `A_ℝ(q)` to `f x`, when `f x` lies in the sum of the type pieces indexed by
`S` and in `B_ℝ(q)`. -/
private theorem Hom.map_twistProj_supportedProj_eq (f : Hom X Y) {S : Set (ℤ × ℤ)} {q : ℤ}
    {x : A} (hS : f x ∈ ⨆ i : S, ℬ i) (hq : f x ∈ Y.conj.twist q) :
    f (X.conj.twistProj q (supportedProj 𝒜 S x)) = f x := by
  rw [X.conj.map_twistProj Y.conj (fun y ↦ (f.map_conj y).symm), f.map_supportedProj,
    supportedProj_eq_self hS, Y.conj.twistProj_of_mem hq]

/-- An injective morphism of real Dolbeault complexes reflects membership in the Deligne terms. -/
theorem Hom.map_mem_delignePiece_iff (f : Hom X Y) (hf : Function.Injective f) {p a : ℤ}
    {x : A} : f x ∈ Y.delignePiece p a ↔ x ∈ X.delignePiece p a := by
  have hc : ∀ y, Y.conj.toEquiv (f y) = f (X.conj.toEquiv y) := fun y ↦ (f.map_conj y).symm
  rcases lt_or_ge a (2 * p) with h | h
  · rw [mem_delignePiece_of_lt h, mem_delignePiece_of_lt h, f.map_mem_iSup_iff hf,
      X.conj.map_mem_twist_iff Y.conj hc hf]
  · rw [mem_delignePiece_of_le h, mem_delignePiece_of_le h, f.map_mem_iSup_iff hf,
      X.conj.map_mem_twist_iff Y.conj hc hf]

/-- A surjective morphism of real Dolbeault complexes maps each Deligne term onto the
corresponding one: a preimage of a vector of a Deligne term is corrected into the Deligne term by
projecting it to the types of that term and then to its real twist. -/
theorem Hom.exists_mem_delignePiece (f : Hom X Y) (hf : Function.Surjective f) {p a : ℤ} {y : B}
    (hy : y ∈ Y.delignePiece p a) : ∃ x ∈ X.delignePiece p a, f x = y := by
  obtain ⟨x, rfl⟩ := hf y
  -- In both ranges of degrees the term is the part of a real twist in a sum of type pieces
  -- indexed by a set stable under exchanging the two indices.
  rcases lt_or_ge a (2 * p) with h | h <;>
    simp only [mem_delignePiece_of_lt, mem_delignePiece_of_le, h] at hy ⊢ <;>
    exact ⟨_, ⟨X.twistProj_mem_iSup (fun i hi ↦ by
      simp only [Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap] at hi ⊢; omega) _
      (supportedProj_mem_iSup 𝒜 _ x), X.conj.twistProj_mem _ _⟩,
      f.map_twistProj_supportedProj_eq hy.1 hy.2⟩

end Hom

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A] {𝒜 : ℤ × ℤ → Submodule ℂ A}
  [DirectSum.Decomposition 𝒜] {X : DolbeaultComplex 𝒜}
  {B : Type u} [AddCommGroup B] [Module ℂ B] {ℬ : ℤ × ℤ → Submodule ℂ B}
  [DirectSum.Decomposition ℬ] {Y : DolbeaultComplex ℬ}
  {C : Type u} [AddCommGroup C] [Module ℂ C] {𝒞 : ℤ × ℤ → Submodule ℂ C}
  [DirectSum.Decomposition 𝒞] {Z : DolbeaultComplex 𝒞}

/-- Morphisms of real Dolbeault complexes with zero composite induce maps of Deligne complexes
with zero composite. -/
theorem deligneMap_comp_deligneMap_eq_zero {f : Hom X Y} {g : Hom Y Z} (h : ∀ x, g (f x) = 0)
    (p : ℤ) : deligneMap f p ≫ deligneMap g p = 0 := by
  ext a x
  exact Subtype.ext (by simp [h])

/-- **The Deligne functor is exact.** A short exact sequence `0 → A' → A → A'' → 0` of real
Dolbeault complexes induces, for every integer `p`, a short exact sequence
`0 → D(A', p) → D(A, p) → D(A'', p) → 0` of Deligne complexes. -/
theorem shortExact_deligneMap {f : Hom X Y} {g : Hom Y Z} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (p : ℤ) :
    (ShortComplex.mk (deligneMap f p) (deligneMap g p)
      (deligneMap_comp_deligneMap_eq_zero hfg.apply_apply_eq_zero p)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun a ↦
    ModuleCat.shortComplex_shortExact _ (fun y ↦ ⟨fun hy ↦ ?_, ?_⟩) (fun x x' hxx' ↦ ?_)
      (fun z ↦ ?_)
  · have hy' : g (Subtype.val (p := (· ∈ Y.delignePiece p a)) y) = 0 := by
      simpa using congrArg (Subtype.val (p := (· ∈ Z.delignePiece p a))) hy
    obtain ⟨x, hx⟩ := (hfg _).1 hy'
    exact ⟨⟨x, (f.map_mem_delignePiece_iff hf).1 (hx ▸ y.property)⟩,
      Subtype.ext ((deligneMap_f_apply f p a _).trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact ShortComplex.moduleCat_zero_apply _ x
  · refine Subtype.ext (hf ?_)
    simpa using congrArg (Subtype.val (p := (· ∈ Y.delignePiece p a))) hxx'
  · obtain ⟨y, hy, hyz⟩ := g.exists_mem_delignePiece hg z.property
    exact ⟨⟨y, hy⟩, Subtype.ext ((deligneMap_f_apply g p a _).trans hyz)⟩

end DolbeaultComplex

end TauCeti.Hodge
