/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.LongExactSequence
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# Vanishing of cohomology for filtered comodules

Let `H` be a flat bialgebra over `R`. This file proves that the vanishing of the Hochschild
cohomology in positive degrees passes from the graded pieces of an exhaustive ascending filtration
of a comodule to the comodule. The proof uses two facts.

* Vanishing passes from the two ends of a short exact sequence to the middle term.
* The same holds for a directed union of subcomodules, because a cochain has coefficients in one
  member of the family.

A rational representation of a reductive group has a good filtration if it has an exhaustive
ascending filtration whose successive quotients are direct sums of induced modules `∇_λ`. Hence a
representation with a good filtration has no higher rational cohomology, as soon as the modules
`∇_λ` have none.

## Main results

* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_directed`: directed unions.
* `TauCeti.Comodule.Cohomology.isZero_cohomology_succ_of_filtration`: exhaustive filtrations.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.4.17 and II.4.16.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, VIII.5.1.
-/

public section

open scoped TensorProduct
open CategoryTheory

namespace TauCeti.Comodule.Cohomology

universe u v w

variable {R : Type u} [CommRing R] {H : Type v}

section Flat

variable [Semiring H] [Bialgebra R H] [Module.Flat R H]

variable {M : Type (max v w)} [AddCommGroup M] [Module R M] [Comodule R H M]

/-- A Hochschild cochain of a directed union of subcomodules is a cochain of one of them. -/
private theorem exists_cochainsMap_subtype_eq {ι : Type*} (F : ι → Subcomodule R H M)
    (hF : Directed (· ≤ ·) F) (hM : ∀ m : M, ∃ i, m ∈ F i) (n : ℕ)
    (c : hochschildCochains.{u, v, max v w} R H M n) :
    ∃ i, ∃ c' : hochschildCochains.{u, v, max v w} R H (F i) n,
      cochainsMap.{u, v, w} (F i).subtype n c' = c := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := hM c
    exact ⟨i, (⟨c, hi⟩ : F i), (cochainsMap_zero_apply _ _).trans ((F i).subtype_apply _)⟩
  | succ n ih =>
    simp only [cochainsMap_succ]
    induction c using TensorProduct.inductionOn with
    | add c d hc hd =>
      obtain ⟨i, c', hc'⟩ := hc
      obtain ⟨j, d', hd'⟩ := hd
      obtain ⟨k, hik, hjk⟩ := hF i j
      have key {l : ι} (hl : F l ≤ F k)
          (x : hochschildCochains.{u, v, max v w} R H (F l) (n + 1)) :
          (cochainsMap.{u, v, w} (F k).subtype n).rTensor H
              ((cochainsMap.{u, v, w} (Subcomodule.inclusion hl) n).rTensor H x) =
            (cochainsMap.{u, v, w} (F l).subtype n).rTensor H x := by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← cochainsMap_comp]
        exact congrArg (fun f ↦ (cochainsMap.{u, v, w} f n).rTensor H x)
          (Hom.ext fun m ↦ ((F k).subtype_apply _).trans
            ((Subcomodule.coe_inclusion_apply hl m).trans ((F l).subtype_apply m).symm))
      refine ⟨k, (cochainsMap.{u, v, w} (Subcomodule.inclusion hik) n).rTensor H c' +
        (cochainsMap.{u, v, w} (Subcomodule.inclusion hjk) n).rTensor H d', ?_⟩
      rw [map_add, key, key, hc', hd']
    | tmul c x =>
      obtain ⟨i, c', hc'⟩ := ih c
      exact ⟨i, c' ⊗ₜ[R] x, congrArg (· ⊗ₜ[R] x) hc'⟩

/-- **A directed union of subcomodules without cohomology in degree `n + 1` has no cohomology in
this degree.** -/
theorem isZero_cohomology_succ_of_directed {ι : Type*} (F : ι → Subcomodule R H M)
    (hF : Directed (· ≤ ·) F) (hM : ∀ m : M, ∃ i, m ∈ F i) (n : ℕ)
    (h : ∀ i, Limits.IsZero (cohomology.{u, v, w} R H (F i) (n + 1))) :
    Limits.IsZero (cohomology.{u, v, w} R H M (n + 1)) := by
  refine (isZero_cohomology_succ_iff n).mpr fun z hz ↦ ?_
  obtain ⟨i, z', rfl⟩ := exists_cochainsMap_subtype_eq F hF hM (n + 1) z
  have hz' : hochschildDifferential.{u, v, max v w} R H (F i) (n + 1) z' = 0 := by
    refine cochainsMap_injective (F i).subtype_injective (n + 2) ?_
    rw [map_zero, ← hz, hochschildDifferential_cochainsMap_apply]
  obtain ⟨c, rfl⟩ := (isZero_cohomology_succ_iff n).mp (h i) z' hz'
  exact ⟨cochainsMap.{u, v, w} (F i).subtype n c,
    hochschildDifferential_cochainsMap_apply (F i).subtype n c⟩

/-- **A comodule with an exhaustive filtration has no cohomology in degree `n + 1` if the graded
pieces have none.** The filtration is `0 = F 0 ≤ F 1 ≤ ⋯`, and the comodule `Q i` is the quotient
of `F (i + 1)` by `F i` through the morphism `q i`. -/
theorem isZero_cohomology_succ_of_filtration (F : ℕ → Subcomodule R H M) (hF : Monotone F)
    (h0 : ∀ m ∈ F 0, m = 0) (hM : ∀ m : M, ∃ i, m ∈ F i)
    (Q : ℕ → Type (max v w)) [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)]
    [∀ i, Comodule R H (Q i)] (q : ∀ i, Hom R H (F (i + 1)) (Q i))
    (hq : ∀ i, Function.Surjective (q i)) (hker : ∀ i m, q i m = 0 ↔ (m : M) ∈ F i) (n : ℕ)
    (h : ∀ i, Limits.IsZero (cohomology.{u, v, w} R H (Q i) (n + 1))) :
    Limits.IsZero (cohomology.{u, v, w} R H M (n + 1)) := by
  refine isZero_cohomology_succ_of_directed F hF.directed_le hM n fun i ↦ ?_
  induction i with
  | zero =>
    refine (isZero_cohomology_succ_iff n).mpr fun z _ ↦ ⟨0, ?_⟩
    have : Subsingleton (F 0) :=
      ⟨fun a b ↦ Subtype.ext ((h0 _ a.property).trans (h0 _ b.property).symm)⟩
    exact Subsingleton.elim _ _
  | succ i ih =>
    let f : Hom R H (F i) (F (i + 1)) := Subcomodule.inclusion (hF i.le_succ)
    have hf (m : F i) : (f m : M) = m := Subcomodule.coe_inclusion_apply _ m
    have hfq : Function.Exact f (q i) := fun m ↦ (hker i m).trans
      ⟨fun hm ↦ ⟨⟨m, hm⟩, Subtype.ext (hf _)⟩, by rintro ⟨x, rfl⟩; exact (hf x).symm ▸ x.property⟩
    exact isZero_cohomology_succ_of_exact (f := f) (g := q i)
      (fun a b hab ↦ Subtype.ext ((hf a).symm.trans ((congrArg Subtype.val hab).trans (hf b))))
      hfq (hq i) n ih (h i)

end Flat

end TauCeti.Comodule.Cohomology
