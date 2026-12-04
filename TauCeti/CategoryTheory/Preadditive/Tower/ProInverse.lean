/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Tower.Lim
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.PartialSups
import TauCeti.CategoryTheory.Limits.Shapes.Kernels
import TauCeti.CategoryTheory.Functor.InverseSystem

/-!
# Invariance of `lim` and `lim¹` of towers under pro-isomorphisms and cofinal subsequences

Let `α : F ⟶ G` be a morphism of towers in a preadditive category. A *pro-inverse* of `α` with
offset `σ` (`CategoryTheory.Functor.TowerProInverse`) consists of morphisms `β n : G_{σ n} ⟶ F_n`,
for some `σ` with `n ≤ σ n`, such that `β n ≫ αₙ` and `α_{σ n} ≫ β n` are the transitions of `G`
and of `F`. Such data makes `α` an isomorphism of
pro-objects, and we show that it makes `α` induce isomorphisms on `lim` and on `lim¹`, the kernel
and the cokernel of the product–difference maps (`TauCeti.CategoryTheory.Preadditive.Tower.Lim`).
No exactness of products, and no abelian structure, is needed.

The proof is a homotopy equivalence of two-term complexes. The products of `α` and of the `β n`
give morphisms between the product–difference maps `∏ₙ Fₙ ⟶ ∏ₙ Fₙ` and `∏ₙ Gₙ ⟶ ∏ₙ Gₙ` in both
directions. For this the `β n` are first made compatible with the transitions, after replacing
`σ` by its monotone majorant `τ n = max_{k ≤ n} σ k` and then by `τ ∘ τ`; the compatibility is
not assumed. Both composites then differ from the identity by a homotopy whose `n`-th component is
a finite sum `∑_{n ≤ k < τ (τ n)} πₖ ≫ (Fₖ ⟶ Fₙ)`. A morphism of arrows that is a homotopy
equivalence induces isomorphisms of kernels and of cokernels
(`CategoryTheory.Limits.kernel.mapIsoOfHomotopy`,
`CategoryTheory.Limits.cokernel.mapIsoOfHomotopy`).

A cofinal subsequence `k ↦ F_{φ k}` of a tower, for a monotone `φ` with `k ≤ φ k` (for instance a
strictly monotone `φ`), maps to the tower by the transitions `F_{φ k} ⟶ F_k`, and the identities
`F_{φ k} ⟶ F_{φ k}` form a pro-inverse with offset `φ`. Hence passing to a cofinal subsequence
does not change `lim` and `lim¹`.

## Main declarations

* `CategoryTheory.Functor.TowerProInverse`: a levelwise pro-inverse of a morphism of towers.
* `CategoryTheory.Functor.TowerProInverse.towerLimIso`,
  `CategoryTheory.Functor.TowerProInverse.towerLimOneIso`,
  `CategoryTheory.Functor.TowerProInverse.isIso_towerLimMap`,
  `CategoryTheory.Functor.TowerProInverse.isIso_towerLimOneMap`: a morphism of towers with a
  pro-inverse induces isomorphisms on `lim` and on `lim¹`.
* `CategoryTheory.Functor.towerSubsequenceHom`: the morphism from a cofinal subsequence of a tower
  to the tower, and `CategoryTheory.Functor.towerSubsequenceProInverse`, its pro-inverse.
* `CategoryTheory.Functor.towerLimSubsequenceIso`,
  `CategoryTheory.Functor.towerLimOneSubsequenceIso`: a cofinal subsequence has the same `lim` and
  `lim¹`.

## References

* C. A. Weibel, *An introduction to homological algebra*, §3.5.
-/

public section

noncomputable section

namespace CategoryTheory

open Limits Opposite

universe v u

variable {C : Type u} [Category.{v} C]

namespace Functor

section Sum

variable [Preadditive C] (F : ℕᵒᵖ ⥤ C)

/-- The transition `Fₖ ⟶ Fₙ` of a tower when `n ≤ k`, and `0` otherwise. -/
private def towerTransition (n k : ℕ) : F.obj (op k) ⟶ F.obj (op n) :=
  if h : n ≤ k then F.map (homOfLE h).op else 0

private lemma towerTransition_of_le {n k : ℕ} (h : n ≤ k) :
    F.towerTransition n k = F.map (homOfLE h).op := by
  simp [towerTransition, h]

private lemma towerTransition_comp {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    F.towerTransition m k ≫ F.towerTransition n m = F.towerTransition n k := by
  rw [towerTransition_of_le F hnm, towerTransition_of_le F hmk,
    towerTransition_of_le F (hnm.trans hmk), map_homOfLE_op_comp_map_homOfLE_op]

variable [HasProduct fun n : ℕ ↦ F.obj (op n)]

/-- The finite sum `∑_{a ≤ k < b} πₖ ≫ (Fₖ ⟶ Fₙ)`, for `n ≤ a`. -/
private def towerSum (n a b : ℕ) : (∏ᶜ fun n : ℕ ↦ F.obj (op n)) ⟶ F.obj (op n) :=
  ∑ k ∈ Finset.Ico a b, Pi.π _ k ≫ F.towerTransition n k

/-- The product–difference map telescopes the sums `towerSum`. -/
@[reassoc]
private lemma towerDifference_comp_towerSum {n a b : ℕ} (hna : n ≤ a) (hab : a ≤ b) :
    F.towerDifference ≫ F.towerSum n a b =
      Pi.π _ a ≫ F.towerTransition n a - Pi.π _ b ≫ F.towerTransition n b := by
  induction b, hab using Nat.le_induction with
  | base => simp [towerSum]
  | succ b hab ih =>
    have hnb : n ≤ b := hna.trans hab
    rw [towerSum, Finset.sum_Ico_succ_top hab, ← towerSum, Preadditive.comp_add, ih,
      towerDifference_π_assoc, Preadditive.sub_comp, Category.assoc,
      ← towerTransition_of_le F (Nat.le_succ b), towerTransition_comp F hnb (Nat.le_succ b)]
    abel

private lemma towerSum_add {n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    F.towerSum n a b + F.towerSum n b c = F.towerSum n a c :=
  Finset.sum_Ico_consecutive _ hab hbc

private lemma towerSum_comp {n m a b : ℕ} (hnm : n ≤ m) (hma : m ≤ a) :
    F.towerSum m a b ≫ F.towerTransition n m = F.towerSum n a b := by
  rw [towerSum, towerSum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Category.assoc, towerTransition_comp F hnm (hma.trans (Finset.mem_Ico.1 hk).1)]

private lemma towerSum_self_succ (n : ℕ) : F.towerSum n n (n + 1) = Pi.π _ n := by
  simp [towerSum, towerTransition_of_le F le_rfl]

/-- Splitting `∑_{n ≤ k < b}` at `n + 1` and at `a`. -/
private lemma towerSum_sub_towerSum_comp {n a b : ℕ} (hna : n ≤ a) (hab : a ≤ b)
    (hnb : n + 1 ≤ b) :
    F.towerSum n n a - F.towerSum (n + 1) (n + 1) b ≫ F.map (homOfLE (Nat.le_succ n)).op =
      Pi.π _ n - F.towerSum a a b ≫ F.map (homOfLE hna).op := by
  have hsplit₁ := F.towerSum_add (n := n) (Nat.le_succ n) hnb
  have hsplit₂ := F.towerSum_add (n := n) hna hab
  rw [towerSum_self_succ, ← F.towerSum_comp (Nat.le_succ n) le_rfl,
    towerTransition_of_le F (Nat.le_succ n)] at hsplit₁
  rw [← F.towerSum_comp hna le_rfl, towerTransition_of_le F hna] at hsplit₂
  rw [sub_eq_sub_iff_add_eq_add, hsplit₁, ← hsplit₂]

variable {F} in
@[reassoc]
private lemma map_comp_towerSum {G : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ G.obj (op n)]
    (α : F ⟶ G) {n a b : ℕ} (hna : n ≤ a) :
    Limits.Pi.map (fun n ↦ α.app (op n)) ≫ G.towerSum n a b =
      F.towerSum n a b ≫ α.app (op n) := by
  rw [towerSum, towerSum, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnk : n ≤ k := hna.trans (Finset.mem_Ico.1 hk).1
  simp [towerTransition_of_le _ hnk]

end Sum

/-- A *pro-inverse* with offset `σ` of a morphism of towers `α : F ⟶ G`: morphisms
`β n : G_{σ n} ⟶ Fₙ`, for some `σ` with `n ≤ σ n`, such that `β n ≫ αₙ` and `α_{σ n} ≫ β n` are
the transitions `G_{σ n} ⟶ Gₙ` and `F_{σ n} ⟶ Fₙ`. No compatibility of the `β n` with the
transitions is asked for. A pro-inverse makes `α` an isomorphism of pro-objects, and `α` then
induces isomorphisms on `lim` (`TowerProInverse.isIso_towerLimMap`) and on `lim¹`
(`TowerProInverse.isIso_towerLimOneMap`). -/
structure TowerProInverse {F G : ℕᵒᵖ ⥤ C} (α : F ⟶ G) where
  /-- The offset of the pro-inverse. -/
  σ : ℕ → ℕ
  le_σ : ∀ n, n ≤ σ n
  /-- The components of the pro-inverse. -/
  β : ∀ n, G.obj (op (σ n)) ⟶ F.obj (op n)
  β_comp_app : ∀ n, β n ≫ α.app (op n) = G.map (homOfLE (le_σ n)).op
  app_comp_β : ∀ n, α.app (op (σ n)) ≫ β n = F.map (homOfLE (le_σ n)).op

namespace TowerProInverse

section Compatible

variable {F G : ℕᵒᵖ ⥤ C} {α : F ⟶ G} (e : TowerProInverse α)

/-! The proofs first replace `σ` by the monotone majorant `partialSups σ`, `n ↦ max_{k ≤ n} σ k`,
and `β n` by its composite with the transition `G_{max_{k ≤ n} σ k} ⟶ G_{σ n}`. -/

/-- The pro-inverse with the monotone offset `partialSups σ`, `n ↦ max_{k ≤ n} σ k`. -/
private def toMonotone : TowerProInverse α where
  σ := partialSups e.σ
  le_σ n := (e.le_σ n).trans (le_partialSups e.σ n)
  β n := G.map (homOfLE (le_partialSups e.σ n)).op ≫ e.β n
  β_comp_app n := by
    rw [Category.assoc, e.β_comp_app, map_homOfLE_op_comp_map_homOfLE_op]
  app_comp_β n := by
    rw [← α.naturality_assoc, e.app_comp_β, map_homOfLE_op_comp_map_homOfLE_op]

/-! Then they use the pro-inverse `G_{σ (σ n)} ⟶ G_{σ n} ⟶ Fₙ` with offset `σ ∘ σ`, for the
monotone `σ`, which is also compatible with the transitions. -/

private abbrev σ₂ (n : ℕ) : ℕ := e.toMonotone.σ (e.toMonotone.σ n)

private lemma le_σ₂ (n : ℕ) : n ≤ e.σ₂ n :=
  (e.toMonotone.le_σ n).trans (e.toMonotone.le_σ (e.toMonotone.σ n))

private lemma monotone_σ₂ : Monotone e.σ₂ :=
  (partialSups e.σ).monotone.comp (partialSups e.σ).monotone

private def β₂ (n : ℕ) : G.obj (op (e.σ₂ n)) ⟶ F.obj (op n) :=
  G.map (homOfLE (e.toMonotone.le_σ (e.toMonotone.σ n))).op ≫ e.toMonotone.β n

private lemma β₂_comp_app (n : ℕ) :
    e.β₂ n ≫ α.app (op n) = G.map (homOfLE (e.le_σ₂ n)).op := by
  rw [β₂, Category.assoc, e.toMonotone.β_comp_app, map_homOfLE_op_comp_map_homOfLE_op]

private lemma app_comp_β₂ (n : ℕ) :
    α.app (op (e.σ₂ n)) ≫ e.β₂ n = F.map (homOfLE (e.le_σ₂ n)).op := by
  rw [β₂, ← α.naturality_assoc, e.toMonotone.app_comp_β, map_homOfLE_op_comp_map_homOfLE_op]

/-- `β₂` is compatible with the transitions: both sides are `β_{σ (n + 1)}` followed by the
transition `F_{σ (n + 1)} ⟶ Fₙ`, since the transition `G_{σ (σ (n + 1))} ⟶ G_{σ (n + 1)}` is
`β_{σ (n + 1)} ≫ α_{σ (n + 1)}`. -/
private lemma β₂_comp_map (n : ℕ) :
    e.β₂ (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op =
      G.map (homOfLE (e.monotone_σ₂ (Nat.le_succ n))).op ≫ e.β₂ n := by
  have h₂ : e.toMonotone.σ n ≤ e.toMonotone.σ (n + 1) :=
    (partialSups e.σ).monotone (Nat.le_succ n)
  have h₃ := e.toMonotone.le_σ (e.toMonotone.σ (n + 1))
  have key : G.map (homOfLE h₃).op =
      e.toMonotone.β (e.toMonotone.σ (n + 1)) ≫ α.app (op (e.toMonotone.σ (n + 1))) :=
    (e.toMonotone.β_comp_app _).symm
  simp only [β₂, Category.assoc, map_homOfLE_op_comp_map_homOfLE_op_assoc]
  rw [← G.map_homOfLE_op_comp_map_homOfLE_op_assoc h₂ h₃, key, Category.assoc, Category.assoc,
    reassoc_of% e.toMonotone.app_comp_β, ← α.naturality_assoc, e.toMonotone.app_comp_β,
    map_homOfLE_op_comp_map_homOfLE_op, map_homOfLE_op_comp_map_homOfLE_op]

end Compatible

variable [Preadditive C] {F G : ℕᵒᵖ ⥤ C} [HasProduct fun n : ℕ ↦ F.obj (op n)]
  [HasProduct fun n : ℕ ↦ G.obj (op n)] {α : F ⟶ G} (e : TowerProInverse α)

/-- The product of the components of the pro-inverse, `∏ₙ Gₙ ⟶ ∏ₙ Fₙ`. -/
private def piβ : (∏ᶜ fun n : ℕ ↦ G.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n) :=
  Pi.lift fun n ↦ Pi.π _ (e.σ₂ n) ≫ e.β₂ n

/-- The morphism `∏ₙ Gₙ ⟶ ∏ₙ Fₙ` on the codomains of the product–difference maps. -/
private def piβ' : (∏ᶜ fun n : ℕ ↦ G.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ F.obj (op n) :=
  Pi.lift fun n ↦ G.towerSum (e.σ₂ n) (e.σ₂ n) (e.σ₂ (n + 1)) ≫ e.β₂ n

/-- The homotopy `∏ₙ Hₙ ⟶ ∏ₙ Hₙ`, with components `∑_{n ≤ k < σ₂ n} πₖ ≫ (Hₖ ⟶ Hₙ)`. -/
private def homotopy (H : ℕᵒᵖ ⥤ C) [HasProduct fun n : ℕ ↦ H.obj (op n)] :
    (∏ᶜ fun n : ℕ ↦ H.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ H.obj (op n) :=
  Pi.lift fun n ↦ H.towerSum n n (e.σ₂ n)

private lemma towerDifference_comp_piβ' :
    G.towerDifference ≫ e.piβ' = e.piβ ≫ F.towerDifference := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  have hσ := e.monotone_σ₂ (Nat.le_succ n)
  simp only [piβ', piβ, Category.assoc, Pi.lift_comp_π,
    towerDifference_comp_towerSum_assoc G le_rfl hσ, towerDifference_π, Preadditive.comp_sub,
    Pi.lift_comp_π_assoc, Preadditive.sub_comp, e.β₂_comp_map, towerTransition_of_le G le_rfl,
    towerTransition_of_le G hσ]
  simp

/-- On the side of `F`: `(1 - s) ≫ h = 1 - α ≫ β`. -/
private lemma towerDifference_comp_homotopy_left :
    F.towerDifference ≫ e.homotopy F = 𝟙 _ - Limits.Pi.map (fun n ↦ α.app (op n)) ≫ e.piβ := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp [homotopy, piβ, towerDifference_comp_towerSum F le_rfl (e.le_σ₂ n),
    towerTransition_of_le F le_rfl, towerTransition_of_le F (e.le_σ₂ n), ← e.app_comp_β₂,
    Preadditive.sub_comp]

/-- On the side of `G`: `(1 - s) ≫ h = 1 - β ≫ α`. -/
private lemma towerDifference_comp_homotopy_right :
    G.towerDifference ≫ e.homotopy G = 𝟙 _ - e.piβ ≫ Limits.Pi.map (fun n ↦ α.app (op n)) := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp [homotopy, piβ, towerDifference_comp_towerSum G le_rfl (e.le_σ₂ n),
    towerTransition_of_le G le_rfl, towerTransition_of_le G (e.le_σ₂ n), ← e.β₂_comp_app,
    Preadditive.sub_comp]

/-- On the side of `F`: `h ≫ (1 - s) = 1 - α ≫ β'`. -/
private lemma homotopy_comp_towerDifference_left :
    e.homotopy F ≫ F.towerDifference =
      𝟙 _ - Limits.Pi.map (fun n ↦ α.app (op n)) ≫ e.piβ' := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp only [homotopy, piβ', Category.assoc, towerDifference_π, Preadditive.comp_sub,
    Pi.lift_comp_π_assoc, Pi.lift_comp_π, Preadditive.sub_comp, Category.id_comp,
    map_comp_towerSum_assoc α le_rfl, e.app_comp_β₂]
  exact F.towerSum_sub_towerSum_comp (e.le_σ₂ n) (e.monotone_σ₂ (Nat.le_succ n)) (e.le_σ₂ (n + 1))

/-- On the side of `G`: `h ≫ (1 - s) = 1 - β' ≫ α`. -/
private lemma homotopy_comp_towerDifference_right :
    e.homotopy G ≫ G.towerDifference =
      𝟙 _ - e.piβ' ≫ Limits.Pi.map (fun n ↦ α.app (op n)) := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp only [homotopy, piβ', Category.assoc, towerDifference_π, Preadditive.comp_sub,
    Pi.lift_comp_π_assoc, Pi.lift_comp_π, Preadditive.sub_comp, Category.id_comp, Limits.Pi.map_π,
    e.β₂_comp_app]
  exact G.towerSum_sub_towerSum_comp (e.le_σ₂ n) (e.monotone_σ₂ (Nat.le_succ n)) (e.le_σ₂ (n + 1))

/-- A morphism of towers with a pro-inverse induces an isomorphism `lim F ≅ lim G`. -/
def towerLimIso [HasKernel F.towerDifference] [HasKernel G.towerDifference] :
    F.towerLim ≅ G.towerLim :=
  kernel.mapIsoOfHomotopy (towerDifference_naturality α) e.towerDifference_comp_piβ'
    (e.homotopy F) e.towerDifference_comp_homotopy_left (e.homotopy G)
    e.towerDifference_comp_homotopy_right

@[simp]
lemma towerLimIso_hom [HasKernel F.towerDifference] [HasKernel G.towerDifference] :
    e.towerLimIso.hom = towerLimMap α := by
  simp only [towerLimIso, kernel.mapIsoOfHomotopy_hom]

include e in
/-- A morphism of towers with a pro-inverse induces an isomorphism on `lim`. -/
theorem isIso_towerLimMap [HasKernel F.towerDifference] [HasKernel G.towerDifference] :
    IsIso (towerLimMap α) := by
  rw [← e.towerLimIso_hom]
  infer_instance

/-- A morphism of towers with a pro-inverse induces an isomorphism `lim¹ F ≅ lim¹ G`. -/
def towerLimOneIso [HasCokernel F.towerDifference] [HasCokernel G.towerDifference] :
    F.towerLimOne ≅ G.towerLimOne :=
  cokernel.mapIsoOfHomotopy (towerDifference_naturality α).symm
    e.towerDifference_comp_piβ'.symm (e.homotopy F) e.homotopy_comp_towerDifference_left
    (e.homotopy G) e.homotopy_comp_towerDifference_right

@[simp]
lemma towerLimOneIso_hom [HasCokernel F.towerDifference] [HasCokernel G.towerDifference] :
    e.towerLimOneIso.hom = towerLimOneMap α := by
  simp only [towerLimOneIso, cokernel.mapIsoOfHomotopy_hom]

include e in
/-- A morphism of towers with a pro-inverse induces an isomorphism on `lim¹`. -/
theorem isIso_towerLimOneMap [HasCokernel F.towerDifference] [HasCokernel G.towerDifference] :
    IsIso (towerLimOneMap α) := by
  rw [← e.towerLimOneIso_hom]
  infer_instance

end TowerProInverse

section Subsequence

variable (F : ℕᵒᵖ ⥤ C) {φ : ℕ → ℕ} (hφ : Monotone φ) (hle : ∀ k, k ≤ φ k)

/-- The morphism from the subsequence `k ↦ F_{φ k}` of a tower, for a monotone `φ` with
`k ≤ φ k`, to the tower, by the transitions `F_{φ k} ⟶ F_k`. -/
@[expose, simps]
def towerSubsequenceHom : hφ.functor.op ⋙ F ⟶ F where
  app k := F.map (homOfLE (hle k.unop)).op
  naturality _ _ _ := by
    simp only [Functor.comp_map, ← F.map_comp]
    -- Morphisms of `ℕᵒᵖ` with the same source and target are equal (a subsingleton).
    congr 1

/-- The identities `F_{φ k} ⟶ F_{φ k}` form a pro-inverse with offset `φ` of the morphism from a
cofinal subsequence of a tower to the tower. -/
def towerSubsequenceProInverse : TowerProInverse (F.towerSubsequenceHom hφ hle) where
  σ := φ
  le_σ := hle
  β k := 𝟙 (F.obj (op (φ k)))
  β_comp_app _ := Category.id_comp _
  app_comp_β _ := Category.comp_id _

variable [Preadditive C]

/-- A cofinal subsequence `k ↦ F_{φ k}` of a tower has the same `lim`, through the transitions
`F_{φ k} ⟶ F_k`. -/
def towerLimSubsequenceIso [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun k : ℕ ↦ (hφ.functor.op ⋙ F).obj (op k)] [HasKernel F.towerDifference]
    [HasKernel (hφ.functor.op ⋙ F).towerDifference] :
    (hφ.functor.op ⋙ F).towerLim ≅ F.towerLim :=
  (F.towerSubsequenceProInverse hφ hle).towerLimIso

@[simp]
lemma towerLimSubsequenceIso_hom [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun k : ℕ ↦ (hφ.functor.op ⋙ F).obj (op k)] [HasKernel F.towerDifference]
    [HasKernel (hφ.functor.op ⋙ F).towerDifference] :
    (F.towerLimSubsequenceIso hφ hle).hom = towerLimMap (F.towerSubsequenceHom hφ hle) := by
  simp only [towerLimSubsequenceIso, TowerProInverse.towerLimIso_hom]

/-- A cofinal subsequence `k ↦ F_{φ k}` of a tower has the same `lim¹`, through the transitions
`F_{φ k} ⟶ F_k`. -/
def towerLimOneSubsequenceIso [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun k : ℕ ↦ (hφ.functor.op ⋙ F).obj (op k)] [HasCokernel F.towerDifference]
    [HasCokernel (hφ.functor.op ⋙ F).towerDifference] :
    (hφ.functor.op ⋙ F).towerLimOne ≅ F.towerLimOne :=
  (F.towerSubsequenceProInverse hφ hle).towerLimOneIso

@[simp]
lemma towerLimOneSubsequenceIso_hom [HasProduct fun n : ℕ ↦ F.obj (op n)]
    [HasProduct fun k : ℕ ↦ (hφ.functor.op ⋙ F).obj (op k)] [HasCokernel F.towerDifference]
    [HasCokernel (hφ.functor.op ⋙ F).towerDifference] :
    (F.towerLimOneSubsequenceIso hφ hle).hom =
      towerLimOneMap (F.towerSubsequenceHom hφ hle) := by
  simp only [towerLimOneSubsequenceIso, TowerProInverse.towerLimOneIso_hom]

end Subsequence

end Functor

end CategoryTheory
