/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Cartesianization.Projection

/-!
# Interpolation in the cartesianization shape

Interpolation combines the first projected coordinate of one upper set with the
second projected coordinate of another. Its formula uses only joins, meets, and
principal upper sets, and is natural under monotone reindexings of chains.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Construction 5.28.
-/

public section

universe u v

namespace CategoryTheory.Cartesianization.Shape

section

variable {P : Type u} [Lattice P] [OrderTop P] [OrderBot P] [Finite P]

/-- Interpolate two upper sets with cutoffs `p` and `q` in the respective coordinates. -/
@[expose]
noncomputable def interpolate (p q : P) (x y : Shape (P × P)) : Shape (P × P) :=
  ((x ⊔ principal _ (⊥, q ⊔ (π _ y).2)) ⊓ (y ⊔ principal _ (p ⊔ (π _ x).1, ⊥))) ⊓ (x ⊔ y)

lemma interpolate_mono {p p' q q' : P} {x x' y y' : Shape (P × P)}
    (hp : p ≤ p') (hq : q ≤ q') (hx : x ≤ x') (hy : y ≤ y') :
    interpolate p q x y ≤ interpolate p' q' x' y' :=
  inf_le_inf (inf_le_inf
    (sup_le_sup hx ((principal _).monotone ⟨le_rfl, sup_le_sup hq ((π _).monotone hy).2⟩))
    (sup_le_sup hy ((principal _).monotone ⟨sup_le_sup hp ((π _).monotone hx).1, le_rfl⟩)))
    (sup_le_sup hx hy)

@[simp]
lemma interpolate_self (p q : P) (x : Shape (P × P)) : interpolate p q x x = x := by
  rw [interpolate, sup_idem, inf_eq_right.mpr (le_inf le_sup_left le_sup_left)]

end

/-- Interpolation projects to the mixed corner of the two projected points. -/
@[simp]
lemma π_interpolate {P : Type u} [DistribLattice P] [OrderTop P] [OrderBot P] [Finite P]
    (p q : P) (x y : Shape (P × P)) :
    π _ (interpolate p q x y) = ((π _ x).1, (π _ y).2) := by
  simp only [interpolate, π_inf, π_sup, π_principal]
  apply Prod.ext
  · simp only [Prod.fst_inf, Prod.fst_sup, sup_bot_eq]
    rw [inf_eq_left.mpr (inf_le_left.trans le_sup_left),
      inf_eq_left.mpr (le_sup_of_le_right le_sup_right)]
  · simp only [Prod.snd_inf, Prod.snd_sup, sup_bot_eq]
    rw [inf_eq_left.mpr (inf_le_right.trans le_sup_right),
      inf_eq_right.mpr (le_sup_of_le_right le_sup_right)]

-- Joining a principal upper set to x absorbs every lower bound of x.
private lemma sup_principal_eq_of_sup_π_eq {P : Type u} [Lattice P] [OrderTop P] [Finite P]
    (x : Shape P) {a b : P} (h : π P x ⊔ a = π P x ⊔ b) :
    x ⊔ principal P a = x ⊔ principal P b := by
  simpa only [principal_sup, ← sup_assoc, sup_eq_left.mpr (principal_π_le x)] using
    congrArg (fun z ↦ x ⊔ principal P z) h

/-- Interpolation commutes with reindexing, including when the map moves the bottom element. -/
lemma map_interpolate {P : Type u} [LinearOrder P] [OrderTop P] [OrderBot P] [Finite P]
    {R : Type v} [Lattice R] [OrderTop R] [OrderBot R] [Finite R] (d : P →o R)
    (p q : P) (x y : Shape (P × P)) :
    map (d.prodMap d) (interpolate p q x y) =
      interpolate (d p) (d q) (map (d.prodMap d) x) (map (d.prodMap d) y) := by
  have hi (a b : P × P) : d.prodMap d (a ⊓ b) = d.prodMap d a ⊓ d.prodMap d b :=
    Prod.ext (d.monotone.map_inf _ _) (d.monotone.map_inf _ _)
  have hs (a b : P × P) : d.prodMap d (a ⊔ b) = d.prodMap d a ⊔ d.prodMap d b :=
    Prod.ext (d.monotone.map_sup _ _) (d.monotone.map_sup _ _)
  simp only [interpolate, map_inf, map_sup _ hs, map_principal, π_map _ hi]
  refine congrArg (· ⊓ _) (congrArg₂ (· ⊓ ·) ?_ ?_)
  · apply sup_principal_eq_of_sup_π_eq
    rw [π_map _ hi]
    apply Prod.ext
    · change d (π _ x).1 ⊔ d ⊥ = d (π _ x).1 ⊔ ⊥
      rw [sup_eq_left.mpr (d.monotone bot_le), sup_bot_eq]
    · exact congrArg (d (π _ x).2 ⊔ ·) (d.monotone.map_sup q (π _ y).2)
  · apply sup_principal_eq_of_sup_π_eq
    rw [π_map _ hi]
    apply Prod.ext
    · exact congrArg (d (π _ y).1 ⊔ ·) (d.monotone.map_sup p (π _ x).1)
    · change d (π _ y).2 ⊔ d ⊥ = d (π _ y).2 ⊔ ⊥
      rw [sup_eq_left.mpr (d.monotone bot_le), sup_bot_eq]

end CategoryTheory.Cartesianization.Shape
