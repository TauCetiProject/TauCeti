/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.GaloisConnection.Basic
public import TauCeti.CategoryTheory.Cartesianization.Shape
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic

/-!
# Projection from the cartesianization shape

For a finite meet semilattice with top, the infimum of a nonempty upper set is right
adjoint to the principal embedding. This projection commutes with maps preserving binary
meets. It also preserves joins when the lattice is distributive. On a product of finite
chains the projection gives the two coordinatewise minima.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, (5.23).
-/

public section

universe u v

namespace CategoryTheory.Cartesianization.Shape

variable {P : Type u} [SemilatticeInf P] [OrderTop P] [Finite P]

/-- The projection sending a nonempty upper set to its infimum. -/
noncomputable def π (P : Type u) [SemilatticeInf P] [OrderTop P] [Finite P] : Shape P →o P where
  toFun U := (Set.toFinite (U.val : Set P)).toFinset.inf'
    (Set.Finite.toFinset_nonempty _ |>.mpr ⟨⊤, top_mem U⟩) id
  monotone' _ _ h := Finset.inf'_mono id (Set.Finite.toFinset_mono h) _

/-- Binary meet preservation suffices since the upper set is nonempty. -/
lemma le_apply_π_iff {R : Type v} [SemilatticeInf R] (f : P → R)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) {U : Shape P} {z : R} :
    z ≤ f (π P U) ↔ ∀ x ∈ U.val, z ≤ f x := by
  simp only [π, OrderHom.coe_mk, Finset.apply_inf'_eq_inf'_comp _ f hf,
    Finset.le_inf'_iff, Set.Finite.mem_toFinset, SetLike.mem_coe, Function.comp_apply, id_eq]

/-- A lower bound of a projected upper set is a lower bound of all its members. -/
lemma le_π_iff {x : P} {U : Shape P} : x ≤ π P U ↔ ∀ y ∈ U.val, x ≤ y :=
  le_apply_π_iff id (fun _ _ ↦ rfl)

lemma π_le_of_mem {x : P} {U : Shape P} (hx : x ∈ U.val) : π P U ≤ x :=
  le_π_iff.mp le_rfl x hx

lemma principal_le_iff {x : P} {U : Shape P} : principal P x ≤ U ↔ x ≤ π P U := by
  rw [le_π_iff]
  change (U.val : Set P) ⊆ Set.Ici x ↔ _
  rw [Set.subset_def]
  rfl

/-- The projection is right adjoint to the principal embedding. -/
lemma gc_principal_π (P : Type u) [SemilatticeInf P] [OrderTop P] [Finite P] :
    GaloisConnection (principal P) (π P) :=
  fun _ _ ↦ principal_le_iff

@[simp]
lemma π_principal (x : P) : π P (principal P x) = x :=
  (gc_principal_π P).u_eq.mpr fun _ ↦ (principal P).le_iff_le.symm

lemma principal_π_le (U : Shape P) : principal P (π P U) ≤ U :=
  (gc_principal_π P).l_u_le U

@[simp]
lemma π_top : π P ⊤ = ⊤ :=
  (gc_principal_π P).u_top

@[simp]
lemma π_inf (U V : Shape P) : π P (U ⊓ V) = π P U ⊓ π P V :=
  (gc_principal_π P).u_inf

/-- The projection commutes with direct image along maps preserving binary meets. -/
lemma π_map {R : Type v} [SemilatticeInf R] [OrderTop R] [Finite R] (f : P →o R)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) (U : Shape P) : π R (map f U) = f (π P U) := by
  induction U using Shape.induction with
  | pr x => rw [map_principal, π_principal, π_principal]
  | step U V hU hV _ => rw [map_inf, π_inf, hU, hV, π_inf, hf]

/-- In a distributive lattice, projection sends intersection to join. -/
@[simp]
lemma π_sup {P : Type u} [DistribLattice P] [OrderTop P] [Finite P] (U V : Shape P) :
    π P (U ⊔ V) = π P U ⊔ π P V := by
  refine le_antisymm ?_ ((π P).monotone.le_map_sup U V)
  apply (le_apply_π_iff (fun x ↦ x ⊔ π P V) (fun x y ↦ sup_inf_right x y _)).mpr
  intro x hx
  apply (le_apply_π_iff (fun y ↦ x ⊔ y) (sup_inf_left x)).mpr
  intro y hy
  exact π_le_of_mem ⟨U.val.upper le_sup_left hx, V.val.upper le_sup_right hy⟩

/-- A meet-preserving function into a chain attains its minimum on the upper set. -/
lemma apply_π_le_iff {R : Type v} [LinearOrder R] (f : P → R)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) {U : Shape P} {z : R} :
    f (π P U) ≤ z ↔ ∃ x ∈ U.val, f x ≤ z := by
  simp only [π, OrderHom.coe_mk, Finset.apply_inf'_eq_inf'_comp _ f hf,
    Finset.inf'_le_iff, Set.Finite.mem_toFinset, SetLike.mem_coe, Function.comp_apply, id_eq]

variable {R : Type v} [LinearOrder R] [OrderTop R] [Finite R]

/-- The first coordinate of the projection is the minimum first coordinate. -/
lemma mem_top_iff_π_fst_le {U : Shape (R × P)} {x : R} :
    (x, ⊤) ∈ U.val ↔ (π _ U).1 ≤ x := by
  rw [apply_π_le_iff Prod.fst (Prod.fst_inf R P)]
  exact ⟨fun h ↦ ⟨_, h, le_rfl⟩, fun ⟨y, hy, h⟩ ↦ U.val.upper (Prod.le_def.mpr ⟨h, le_top⟩) hy⟩

/-- The second coordinate of the projection is the minimum second coordinate. -/
lemma top_mem_iff_π_snd_le {U : Shape (P × R)} {y : R} :
    (⊤, y) ∈ U.val ↔ (π _ U).2 ≤ y := by
  rw [apply_π_le_iff Prod.snd (Prod.snd_inf P R)]
  exact ⟨fun h ↦ ⟨_, h, le_rfl⟩, fun ⟨x, hx, h⟩ ↦ U.val.upper (Prod.le_def.mpr ⟨le_top, h⟩) hx⟩

end CategoryTheory.Cartesianization.Shape
