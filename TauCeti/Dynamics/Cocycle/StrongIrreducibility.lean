/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Strong irreducibility of sets of linear operators

A set `S` of continuous linear endomorphisms of a topological module `E` is *strongly irreducible*
if no nonempty finite family of proper nonzero submodules of `E` is preserved by every invertible
element of `S`. Noninvertible elements are ignored.

## Main definitions

* `TauCeti.IsStronglyIrreducible`: strong irreducibility of a set of continuous linear operators.

## Main results

* `TauCeti.isStronglyIrreducible_equiv_conj_iff`: invariance under continuous linear equivalences.
* `TauCeti.map_inv_mem_of_forall_map_mem`: an invertible operator preserving a finite family of
  submodules permutes it, so its inverse also preserves the family.
* `TauCeti.isStronglyIrreducible_singleton_iff`: a single invertible operator is strongly
  irreducible if and only if no proper nonzero submodule is periodic under its positive powers.
* `TauCeti.isStronglyIrreducible_iff_equal_finrank`,
  `TauCeti.isStronglyIrreducible_iff_pairwise_disjoint`,
  `TauCeti.isStronglyIrreducible_iff_exists_not_image_biUnion_subset`: finite-dimensional
  characterizations over a division ring.
* `TauCeti.isStronglyIrreducible_subsemigroupClosure`, `TauCeti.isStronglyIrreducible_closure`,
  `TauCeti.isStronglyIrreducible_closure_subsemigroupClosure`: invariance under taking the
  generated semigroup and its topological closure.
* `TauCeti.isStronglyIrreducible_singleton_rotation_iff`: on an oriented two-dimensional real inner
  product space, rotation by `θ` is strongly irreducible if and only if `θ / π` is irrational.

## References

* Y. Benoist and J.-F. Quint, *Random Walks on Reductive Groups*, Springer, 2016, Section 4.7,
  p. 70.
* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge Studies in Advanced Mathematics 145,
  Cambridge University Press, 2014, Chapter 6.
-/

public section

open Module Set
open scoped RealInnerProductSpace

namespace TauCeti

/-! ### Definition and general algebraic properties -/

section Semiring

variable {𝕜 E : Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- A set of continuous linear operators is *strongly irreducible* if no nonempty finite family of
proper nonzero submodules is preserved by every invertible element of `S`. Noninvertible elements
are ignored. -/
def IsStronglyIrreducible (S : Set (E →L[𝕜] E)) : Prop :=
  ∀ F : Finset (Submodule 𝕜 E), F.Nonempty → (∀ W ∈ F, W ≠ ⊥ ∧ W ≠ ⊤) →
    ∃ g ∈ S, IsUnit g ∧ ∃ W ∈ F, W.map (g : E →ₗ[𝕜] E) ∉ F

/-- Negation of strong irreducibility: there exists a nonempty finite family of proper nonzero
submodules preserved by every invertible element of `S`. -/
theorem not_isStronglyIrreducible_iff {S : Set (E →L[𝕜] E)} :
    ¬ IsStronglyIrreducible S ↔
      ∃ F : Finset (Submodule 𝕜 E), F.Nonempty ∧ (∀ W ∈ F, W ≠ ⊥ ∧ W ≠ ⊤) ∧
        ∀ g ∈ S, IsUnit g → ∀ W ∈ F, W.map (g : E →ₗ[𝕜] E) ∈ F := by
  unfold IsStronglyIrreducible; push Not; rfl

/-- Strong irreducibility is monotone under inclusion of operator sets. -/
theorem IsStronglyIrreducible.mono {S T : Set (E →L[𝕜] E)} (hS : IsStronglyIrreducible S)
    (hST : S ⊆ T) : IsStronglyIrreducible T := fun F hF hprop ↦
  let ⟨g, hgS, hgu, W, hWF, hW⟩ := hS F hF hprop; ⟨g, hST hgS, hgu, W, hWF, hW⟩

/-- Restricting a set of operators to its invertible elements does not change strong
irreducibility. -/
theorem isStronglyIrreducible_inter_isUnit (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible (S ∩ {g | IsUnit g}) ↔ IsStronglyIrreducible S :=
  ⟨fun h ↦ h.mono inter_subset_left, fun h F hF hprop ↦
    let ⟨g, hgS, hgu, W, hWF, hW⟩ := h F hF hprop; ⟨g, ⟨hgS, hgu⟩, hgu, W, hWF, hW⟩⟩

/-- Strong irreducibility implies irreducibility: no proper nonzero submodule is invariant under
every invertible element of `S`. -/
theorem IsStronglyIrreducible.exists_map_ne {S : Set (E →L[𝕜] E)} (hS : IsStronglyIrreducible S)
    {W : Submodule 𝕜 E} (hW₀ : W ≠ ⊥) (hW₁ : W ≠ ⊤) :
    ∃ g ∈ S, IsUnit g ∧ W.map (g : E →ₗ[𝕜] E) ≠ W := by
  obtain ⟨g, hgS, hgu, W', hW', hnot⟩ := hS {W} (Finset.singleton_nonempty W) (by simp [hW₀, hW₁])
  rw [Finset.mem_singleton] at hW' hnot; exact ⟨g, hgS, hgu, hW' ▸ hnot⟩

/-- If `E` has no proper nonzero submodules, then every set of operators on `E` is vacuously
strongly irreducible. -/
theorem isStronglyIrreducible_of_forall_eq_bot_or_top
    (hE : ∀ W : Submodule 𝕜 E, W = ⊥ ∨ W = ⊤) (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible S := fun _ ⟨W, hWF⟩ hprop ↦
  (hE W).elim (fun h ↦ ((hprop W hWF).left h).elim) (fun h ↦ ((hprop W hWF).right h).elim)

/-- The empty set of operators is not strongly irreducible whenever `E` admits a proper nonzero
submodule. -/
theorem not_isStronglyIrreducible_empty {W : Submodule 𝕜 E} (hW₀ : W ≠ ⊥) (hW₁ : W ≠ ⊤) :
    ¬ IsStronglyIrreducible (∅ : Set (E →L[𝕜] E)) :=
  not_isStronglyIrreducible_iff.mpr ⟨{W}, Finset.singleton_nonempty W, by simp [hW₀, hW₁], by simp⟩

private theorem map_one_clm (W : Submodule 𝕜 E) :
    W.map ((1 : E →L[𝕜] E) : E →ₗ[𝕜] E) = W := Submodule.map_id W

private theorem map_mul_clm (g h : E →L[𝕜] E) (W : Submodule 𝕜 E) :
    W.map ((g * h : E →L[𝕜] E) : E →ₗ[𝕜] E) = (W.map (h : E →ₗ[𝕜] E)).map (g : E →ₗ[𝕜] E) :=
  Submodule.map_comp (h : E →ₗ[𝕜] E) (g : E →ₗ[𝕜] E) W

private theorem map_unit_inv_map (u : (E →L[𝕜] E)ˣ) (W : Submodule 𝕜 E) :
    (W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E)).map ((↑u⁻¹ : E →L[𝕜] E) : E →ₗ[𝕜] E) = W := by
  rw [← map_mul_clm, Units.inv_mul, map_one_clm]

private theorem map_unit_injective (u : (E →L[𝕜] E)ˣ) :
    Function.Injective (fun W : Submodule 𝕜 E ↦ W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E)) :=
  Function.LeftInverse.injective (map_unit_inv_map u)

private theorem unit_injective (u : (E →L[𝕜] E)ˣ) :
    Function.Injective ((u : E →L[𝕜] E) : E →ₗ[𝕜] E) := fun x y hxy ↦ by
  simpa using congrArg (fun v ↦ (↑u⁻¹ : E →L[𝕜] E) v) hxy
    |> (show ((↑u⁻¹ * (u : E →L[𝕜] E)) x = (↑u⁻¹ * (u : E →L[𝕜] E)) y) → _ from id)

private theorem map_unit_ne_bot (u : (E →L[𝕜] E)ˣ) {W : Submodule 𝕜 E} (hW₀ : W ≠ ⊥) :
    W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E) ≠ ⊥ := fun h ↦ hW₀ <| by
  simpa [map_unit_inv_map] using
    congrArg (fun V : Submodule 𝕜 E ↦ V.map ((↑u⁻¹ : E →L[𝕜] E) : E →ₗ[𝕜] E)) h

private theorem map_unit_ne_bot_and_ne_top (u : (E →L[𝕜] E)ˣ) {W : Submodule 𝕜 E}
    (hW₀ : W ≠ ⊥) (hW₁ : W ≠ ⊤) :
    W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E) ≠ ⊥ ∧ W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E) ≠ ⊤ := by
  refine ⟨map_unit_ne_bot u hW₀, fun h ↦ hW₁ ?_⟩
  have htop : (⊤ : Submodule 𝕜 E).map ((↑u⁻¹ : E →L[𝕜] E) : E →ₗ[𝕜] E) = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact fun y ↦ ⟨(u : E →L[𝕜] E) y, by change ((↑u⁻¹ * (u : E →L[𝕜] E)) y) = y; simp⟩
  simpa [map_unit_inv_map, htop] using
    congrArg (fun V : Submodule 𝕜 E ↦ V.map ((↑u⁻¹ : E →L[𝕜] E) : E →ₗ[𝕜] E)) h

private theorem map_finset_inf_unit (u : (E →L[𝕜] E)ˣ) {G : Finset (Submodule 𝕜 E)}
    (hG : G.Nonempty) :
    (G.inf id).map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      G.inf (fun W ↦ W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E)) := by
  induction hG using Finset.Nonempty.cons_induction with
  | singleton W => simp
  | cons W s _ _ ih =>
    rw [Finset.inf_cons, Finset.inf_cons, Submodule.map_inf _ (unit_injective u), ih]; rfl

/-- If an invertible operator maps a finite family of submodules into itself, then it permutes the
family and its inverse also maps the family into itself. -/
theorem map_inv_mem_of_forall_map_mem {F : Finset (Submodule 𝕜 E)} {u : (E →L[𝕜] E)ˣ}
    (hF : ∀ W ∈ F, W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E) ∈ F) {W : Submodule 𝕜 E} (hW : W ∈ F) :
    W.map ((↑u⁻¹ : E →L[𝕜] E) : E →ₗ[𝕜] E) ∈ F := by
  classical
  have heq : F.image (fun V ↦ V.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E)) = F :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hF)
      (le_of_eq (Finset.card_image_of_injective F (map_unit_injective u)).symm)
  rcases Finset.mem_image.mp (heq.symm ▸ hW) with ⟨V, hVF, hVW⟩
  rwa [show W.map ((↑u⁻¹ : E →L[𝕜] E) : E →ₗ[𝕜] E) = V by rw [← hVW, map_unit_inv_map]]

private theorem isUnit_conj_equiv {F' : Type*} [AddCommMonoid F'] [Module 𝕜 F']
    [TopologicalSpace F'] (e : E ≃L[𝕜] F') {g : E →L[𝕜] E} (hg : IsUnit g) :
    IsUnit ((e : E →L[𝕜] F').comp (g.comp (e.symm : F' →L[𝕜] E))) := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨⟨(e : E →L[𝕜] F').comp ((u : E →L[𝕜] E).comp (e.symm : F' →L[𝕜] E)),
    (e : E →L[𝕜] F').comp ((↑u⁻¹ : E →L[𝕜] E).comp (e.symm : F' →L[𝕜] E)), ?_, ?_⟩, rfl⟩ <;> ext x
  · have h1 : (u : E →L[𝕜] E) ((↑u⁻¹ : E →L[𝕜] E) (e.symm x)) = e.symm x :=
      congrArg (fun f : E →L[𝕜] E ↦ f (e.symm x)) u.mul_inv
    simpa using congrArg e h1
  · have h1 : (↑u⁻¹ : E →L[𝕜] E) ((u : E →L[𝕜] E) (e.symm x)) = e.symm x :=
      congrArg (fun f : E →L[𝕜] E ↦ f (e.symm x)) u.inv_mul
    simpa using congrArg e h1

private theorem isStronglyIrreducible_equiv_conj_imp {F' : Type*} [AddCommMonoid F']
    [Module 𝕜 F'] [TopologicalSpace F'] (e : E ≃L[𝕜] F') {S : Set (E →L[𝕜] E)}
    (hS : IsStronglyIrreducible S) :
    IsStronglyIrreducible
      ((fun g : E →L[𝕜] E ↦ (e : E →L[𝕜] F').comp (g.comp (e.symm : F' →L[𝕜] E))) '' S) := by
  classical
  intro G hG hprop
  let F := G.image (fun W ↦ W.map (e.symm : F' →ₗ[𝕜] E))
  have hcomp_id : (e : E →ₗ[𝕜] F').comp (e.symm : F' →ₗ[𝕜] E) = LinearMap.id := by ext x; simp
  have hFprop : ∀ W ∈ F, W ≠ ⊥ ∧ W ≠ ⊤ := fun W hW ↦ by
    rcases Finset.mem_image.mp hW with ⟨V, hV, rfl⟩
    refine ⟨fun h ↦ (hprop V hV).left ?_, fun h ↦ (hprop V hV).right ?_⟩ <;>
      have := congrArg (fun U : Submodule 𝕜 E ↦ U.map (e : E →ₗ[𝕜] F')) h
    · rw [← Submodule.map_comp, hcomp_id, Submodule.map_id] at this; simpa using this
    · rw [← Submodule.map_comp, hcomp_id, Submodule.map_id, Submodule.map_top,
        LinearMap.range_eq_top.mpr e.surjective] at this; exact this
  obtain ⟨g, hgS, hgu, W, hWF, hWnot⟩ := hS F (hG.image _) hFprop
  rcases Finset.mem_image.mp hWF with ⟨V, hVG, rfl⟩
  let g' : F' →L[𝕜] F' := (e : E →L[𝕜] F').comp (g.comp (e.symm : F' →L[𝕜] E))
  refine ⟨g', ⟨g, hgS, rfl⟩, isUnit_conj_equiv e hgu, V, hVG, fun hmem ↦ hWnot ?_⟩
  rw [← show (V.map (g' : F' →ₗ[𝕜] F')).map (e.symm : F' →ₗ[𝕜] E) =
      (V.map (e.symm : F' →ₗ[𝕜] E)).map (g : E →ₗ[𝕜] E) by
    rw [← Submodule.map_comp, ← Submodule.map_comp]; congr 1; ext x; simp [g']]
  exact Finset.mem_image_of_mem _ hmem

/-- Strong irreducibility is invariant under conjugation by a continuous linear equivalence. -/
theorem isStronglyIrreducible_equiv_conj_iff {F' : Type*} [AddCommMonoid F'] [Module 𝕜 F']
    [TopologicalSpace F'] (e : E ≃L[𝕜] F') (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible
        ((fun g : E →L[𝕜] E ↦ (e : E →L[𝕜] F').comp (g.comp (e.symm : F' →L[𝕜] E))) '' S) ↔
      IsStronglyIrreducible S := by
  refine ⟨fun h ↦ ?_, isStronglyIrreducible_equiv_conj_imp e⟩
  have hback := isStronglyIrreducible_equiv_conj_imp e.symm h
  rwa [show ((fun g : F' →L[𝕜] F' ↦ (e.symm : F' →L[𝕜] E).comp (g.comp (e.symm.symm : E →L[𝕜] F')))
      '' ((fun g : E →L[𝕜] E ↦ (e : E →L[𝕜] F').comp (g.comp (e.symm : F' →L[𝕜] E))) '' S)) = S by
    ext g; simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨g₀, hg₀, hEq⟩ ↦ hEq ▸ (by convert hg₀ using 1; ext x; simp),
      fun hg ↦ ⟨g, hg, by ext x; simp⟩⟩] at hback

private theorem isStronglyIrreducible_iff_of_subset {S T : Set (E →L[𝕜] E)} (hST : S ⊆ T)
    (h : ∀ F : Finset (Submodule 𝕜 E),
      (∀ g ∈ S, IsUnit g → ∀ W ∈ F, W.map (g : E →ₗ[𝕜] E) ∈ F) →
      ∀ g ∈ T, IsUnit g → ∀ W ∈ F, W.map (g : E →ₗ[𝕜] E) ∈ F) :
    IsStronglyIrreducible T ↔ IsStronglyIrreducible S := by
  refine ⟨fun hT ↦ ?_, fun hS ↦ hS.mono hST⟩
  contrapose hT; rw [not_isStronglyIrreducible_iff] at hT ⊢
  obtain ⟨F, hF, hprop, hinv⟩ := hT; exact ⟨F, hF, hprop, h F hinv⟩

/-- For a set `S` of invertible operators, strong irreducibility is unchanged by taking the
generated subsemigroup. -/
theorem isStronglyIrreducible_subsemigroupClosure_of_forall_isUnit {S : Set (E →L[𝕜] E)}
    (hS : ∀ g ∈ S, IsUnit g) :
    IsStronglyIrreducible (Subsemigroup.closure S : Set (E →L[𝕜] E)) ↔
      IsStronglyIrreducible S :=
  isStronglyIrreducible_iff_of_subset Subsemigroup.subset_closure fun _ hinv g hg _ ↦
    Subsemigroup.closure_induction (fun y hy ↦ hinv y hy (hS y hy))
      (fun _ _ _ _ ihx ihy W hW ↦ by rw [map_mul_clm]; exact ihx _ (ihy W hW)) hg

/-- For a set `S` of invertible operators, strong irreducibility is unchanged by taking the
generated submonoid. -/
theorem isStronglyIrreducible_submonoidClosure_of_forall_isUnit {S : Set (E →L[𝕜] E)}
    (hS : ∀ g ∈ S, IsUnit g) :
    IsStronglyIrreducible (Submonoid.closure S : Set (E →L[𝕜] E)) ↔
      IsStronglyIrreducible S :=
  isStronglyIrreducible_iff_of_subset Submonoid.subset_closure fun _ hinv g hg _ ↦
    Submonoid.closure_induction (fun y hy ↦ hinv y hy (hS y hy))
      (fun W hW ↦ by rwa [map_one_clm])
      (fun _ _ _ _ ihx ihy W hW ↦ by rw [map_mul_clm]; exact ihx _ (ihy W hW)) hg

/-- For a subset `U` of the unit group `(E →L[𝕜] E)ˣ`, strong irreducibility is unchanged by taking
the generated subgroup. -/
theorem isStronglyIrreducible_subgroupClosure (U : Set (E →L[𝕜] E)ˣ) :
    IsStronglyIrreducible
        (((↑) : (E →L[𝕜] E)ˣ → E →L[𝕜] E) '' (Subgroup.closure U : Set (E →L[𝕜] E)ˣ)) ↔
      IsStronglyIrreducible (((↑) : (E →L[𝕜] E)ˣ → E →L[𝕜] E) '' U) :=
  isStronglyIrreducible_iff_of_subset (image_mono Subgroup.subset_closure) fun _ hinv ↦ by
    rintro _ ⟨u, hu, rfl⟩ _
    exact Subgroup.closure_induction (fun y hy ↦ hinv _ ⟨y, hy, rfl⟩ y.isUnit)
      (fun W hW ↦ by rw [Units.val_one, map_one_clm]; exact hW)
      (fun _ _ _ _ ihx ihy W hW ↦ by rw [Units.val_mul, map_mul_clm]; exact ihx _ (ihy W hW))
      (fun _ _ ihx W hW ↦ map_inv_mem_of_forall_map_mem ihx hW) hu

private theorem map_pow_unit_eq (u : (E →L[𝕜] E)ˣ) (W : Submodule 𝕜 E) (n : ℕ) :
    W.map (((u : E →L[𝕜] E) ^ n : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      (fun V : Submodule 𝕜 E ↦ V.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E))^[n] W := by
  induction n with
  | zero => rw [pow_zero, map_one_clm, Function.iterate_zero_apply]
  | succ n ih => rw [pow_succ', map_mul_clm, ih, Function.iterate_succ_apply']

private theorem exists_periodic_of_not_isStronglyIrreducible_singleton (u : (E →L[𝕜] E)ˣ)
    (h : ¬ IsStronglyIrreducible ({(u : E →L[𝕜] E)} : Set (E →L[𝕜] E))) :
    ∃ W : Submodule 𝕜 E, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∃ n : ℕ, 0 < n ∧
      W.map (((u : E →L[𝕜] E) ^ n : E →L[𝕜] E) : E →ₗ[𝕜] E) = W := by
  obtain ⟨F, ⟨W, hWF⟩, hprop, hinv⟩ := not_isStronglyIrreducible_iff.mp h
  let f : Fin (F.card + 1) → Submodule 𝕜 E :=
    fun k ↦ W.map (((u : E →L[𝕜] E) ^ (k : ℕ) : E →L[𝕜] E) : E →ₗ[𝕜] E)
  have hpow : ∀ k : ℕ, W.map (((u : E →L[𝕜] E) ^ k : E →L[𝕜] E) : E →ₗ[𝕜] E) ∈ F := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, map_one_clm]; exact hWF
    | succ k ih => rw [pow_succ', map_mul_clm]; exact hinv _ rfl u.isUnit _ ih
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin (F.card + 1)))) (t := F) (f := f) (by simp) (fun k _ ↦ hpow k)
  obtain ⟨a, b, hlt, hab⟩ : ∃ a b : Fin (F.card + 1), (a : ℕ) < (b : ℕ) ∧ f a = f b :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim (⟨i, j, ·, heq⟩) (⟨j, i, ·, heq.symm⟩)
  refine ⟨W, (hprop W hWF).left, (hprop W hWF).right, (b : ℕ) - (a : ℕ), Nat.sub_pos_of_lt hlt,
    (map_unit_injective u).iterate a ?_⟩
  rw [← map_pow_unit_eq, ← map_pow_unit_eq, ← map_mul_clm, ← pow_add, Nat.add_sub_of_le hlt.le]
  exact hab.symm

private theorem not_isStronglyIrreducible_singleton_of_periodic (u : (E →L[𝕜] E)ˣ)
    {W : Submodule 𝕜 E} (hW₀ : W ≠ ⊥) (hW₁ : W ≠ ⊤) {n : ℕ} (hn : 0 < n)
    (hWn : W.map (((u : E →L[𝕜] E) ^ n : E →L[𝕜] E) : E →ₗ[𝕜] E) = W) :
    ¬ IsStronglyIrreducible ({(u : E →L[𝕜] E)} : Set (E →L[𝕜] E)) := by
  classical
  let F : Finset (Submodule 𝕜 E) :=
    (Finset.range n).image (fun k ↦ W.map (((u : E →L[𝕜] E) ^ k : E →L[𝕜] E) : E →ₗ[𝕜] E))
  have h0 : W ∈ F :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, by rw [pow_zero, map_one_clm]⟩
  refine not_isStronglyIrreducible_iff.mpr ⟨F, ⟨W, h0⟩, fun V hV ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hV with ⟨k, _, rfl⟩; exact map_unit_ne_bot_and_ne_top (u ^ k) hW₀ hW₁
  · rintro _ rfl _ V hV
    rcases Finset.mem_image.mp hV with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk; rw [← map_mul_clm, ← pow_succ']
    by_cases hkn : k + 1 < n
    · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hkn, rfl⟩
    · rwa [le_antisymm hk (not_lt.mp hkn), hWn]

/-- A single invertible operator generates a strongly irreducible singleton set if and only if no
proper nonzero submodule is periodic under its positive powers. -/
theorem isStronglyIrreducible_singleton_iff {g : E →L[𝕜] E} (hg : IsUnit g) :
    IsStronglyIrreducible ({g} : Set (E →L[𝕜] E)) ↔
      ∀ W : Submodule 𝕜 E, W ≠ ⊥ → W ≠ ⊤ → ∀ n : ℕ, 0 < n →
        W.map ((g ^ n : E →L[𝕜] E) : E →ₗ[𝕜] E) ≠ W := by
  obtain ⟨u, rfl⟩ := hg
  rw [← not_iff_not]; push Not
  exact ⟨exists_periodic_of_not_isStronglyIrreducible_singleton u,
    fun ⟨_, hW₀, hW₁, _, hn, hWn⟩ ↦
      not_isStronglyIrreducible_singleton_of_periodic u hW₀ hW₁ hn hWn⟩

end Semiring

/-! ### Finite-dimensional characterizations over a division ring -/

section FiniteDimensional

variable {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [FiniteDimensional 𝕜 E]

private theorem isUnit_of_isUnit_mul {g h : E →L[𝕜] E} (hgh : IsUnit (g * h)) :
    IsUnit g ∧ IsUnit h := by
  obtain ⟨u, hu⟩ := hgh
  let k : E →L[𝕜] E := (↑u⁻¹ : E →L[𝕜] E) * g
  have hkh : k * h = 1 := by rw [mul_assoc, ← hu, Units.inv_mul]
  have hkh_apply : ∀ x : E, k (h x) = x := fun x ↦ by change (k * h) x = x; rw [hkh]; rfl
  have hhk : h * k = 1 := by
    ext y
    obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective
      (f := (h : E →ₗ[𝕜] E)) (fun x y hxy ↦ by simpa [hkh_apply] using congrArg k hxy) y
    change h (k (h x)) = h x; rw [hkh_apply]
  exact ⟨(show g = (u : E →L[𝕜] E) * k by rw [hu, mul_assoc, hhk, mul_one]) ▸
    u.isUnit.mul ⟨⟨k, h, hkh, hhk⟩, rfl⟩, ⟨⟨h, k, hhk, hkh⟩, rfl⟩⟩

omit [FiniteDimensional 𝕜 E] in
private theorem finrank_map_unit (u : (E →L[𝕜] E)ˣ) (W : Submodule 𝕜 E) :
    finrank 𝕜 (W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E)) = finrank 𝕜 W :=
  LinearEquiv.finrank_map_eq
    (LinearEquiv.ofLinearMap ((u : E →L[𝕜] E) : E →ₗ[𝕜] E) ((↑u⁻¹ : E →L[𝕜] E) : E →ₗ[𝕜] E)
      (by ext x; change ((u : E →L[𝕜] E) * (↑u⁻¹ : E →L[𝕜] E)) x = x; simp)
      (by ext x; change ((↑u⁻¹ : E →L[𝕜] E) * (u : E →L[𝕜] E)) x = x; simp)) W

omit [TopologicalSpace E] in
private theorem proper_nonzero_iff_finrank {W : Submodule 𝕜 E} :
    (W ≠ ⊥ ∧ W ≠ ⊤) ↔ 0 < finrank 𝕜 W ∧ finrank 𝕜 W < finrank 𝕜 E := by
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨Nat.pos_of_ne_zero fun h ↦ h0 (Submodule.finrank_eq_zero.mp h),
    Submodule.finrank_lt h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨fun h ↦ by subst h; simp at h0, fun h ↦ by subst h; simp at h1⟩⟩

omit [FiniteDimensional 𝕜 E] in
private theorem map_span_singleton_of_apply_eq_smul (g : E →L[𝕜] E) {v w : E} {c : 𝕜}
    (hc : c ≠ 0) (hgv : g v = c • w) : (𝕜 ∙ v).map (g : E →ₗ[𝕜] E) = 𝕜 ∙ w := by
  rw [Submodule.map_span, Set.image_singleton]
  change (𝕜 ∙ g v) = 𝕜 ∙ w
  rw [hgv, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

omit [TopologicalSpace E] in
private theorem exists_eq_span_singleton_of_finrank_two (hE : finrank 𝕜 E = 2)
    {W : Submodule 𝕜 E} (hW₀ : W ≠ ⊥) (hW₁ : W ≠ ⊤) : ∃ v ∈ W, v ≠ 0 ∧ W = 𝕜 ∙ v := by
  have hWdim : finrank 𝕜 W = 1 := by
    have ⟨h0, h1⟩ := proper_nonzero_iff_finrank.mp ⟨hW₀, hW₁⟩; omega
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀
  exact ⟨v, hvW, hv0, (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem v W).mpr hvW)
    ((finrank_span_singleton hv0).trans hWdim.symm)).symm⟩

/-- In dimension at most `1`, every set of operators is vacuously strongly irreducible. -/
theorem isStronglyIrreducible_of_finrank_le_one (hE : finrank 𝕜 E ≤ 1) (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible S :=
  isStronglyIrreducible_of_forall_eq_bot_or_top (fun W ↦ by
    by_contra h; push Not at h; have ⟨h0, h1⟩ := proper_nonzero_iff_finrank.mp h; omega) S

/-- Over a finite division ring, no set of operators on a space of dimension at least `2` is
strongly irreducible. -/
theorem not_isStronglyIrreducible_of_finite [Finite 𝕜] (hE : 2 ≤ finrank 𝕜 E)
    (S : Set (E →L[𝕜] E)) : ¬ IsStronglyIrreducible S := by
  classical
  have : Finite E := Module.finite_of_finite 𝕜
  let F : Finset (Submodule 𝕜 E) := (Set.toFinite {W : Submodule 𝕜 E | W ≠ ⊥ ∧ W ≠ ⊤}).toFinset
  have hne : F.Nonempty := by
    let b := Module.finBasis 𝕜 E; have h0 : 0 < finrank 𝕜 E := by omega
    refine ⟨𝕜 ∙ b ⟨0, h0⟩, (Set.Finite.mem_toFinset _).mpr ?_⟩
    exact proper_nonzero_iff_finrank.mpr
      (by rw [finrank_span_singleton (b.ne_zero ⟨0, h0⟩)]; omega)
  refine not_isStronglyIrreducible_iff.mpr
    ⟨F, hne, fun _ hW ↦ (Set.Finite.mem_toFinset _).mp hW, fun _ _ ⟨u, hu⟩ _ hW ↦ by
      subst hu; have hp := (Set.Finite.mem_toFinset _).mp hW
      exact (Set.Finite.mem_toFinset _).mpr (map_unit_ne_bot_and_ne_top u hp.left hp.right)⟩

/-- In finite dimensions, passing to the generated subsemigroup preserves strong irreducibility
without requiring all elements of `S` to be invertible. -/
theorem isStronglyIrreducible_subsemigroupClosure (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible (Subsemigroup.closure S : Set (E →L[𝕜] E)) ↔
      IsStronglyIrreducible S :=
  isStronglyIrreducible_iff_of_subset Subsemigroup.subset_closure fun _ hinv g hg hgu ↦
    Subsemigroup.closure_induction hinv
      (fun _ _ _ _ ihx ihy hxy W hW ↦ by
        obtain ⟨hx, hy⟩ := isUnit_of_isUnit_mul hxy; rw [map_mul_clm]; exact ihx hx _ (ihy hy W hW))
      hg hgu

/-- In finite dimensions, passing to the generated submonoid preserves strong irreducibility
without requiring all elements of `S` to be invertible. -/
theorem isStronglyIrreducible_submonoidClosure (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible (Submonoid.closure S : Set (E →L[𝕜] E)) ↔
      IsStronglyIrreducible S :=
  isStronglyIrreducible_iff_of_subset Submonoid.subset_closure fun _ hinv g hg hgu ↦
    Submonoid.closure_induction hinv (fun _ W hW ↦ by rwa [map_one_clm])
      (fun _ _ _ _ ihx ihy hxy W hW ↦ by
        obtain ⟨hx, hy⟩ := isUnit_of_isUnit_mul hxy; rw [map_mul_clm]; exact ihx hx _ (ihy hy W hW))
      hg hgu

/-- In finite dimensions, strong irreducibility can be tested on nonempty finite families of
proper nonzero subspaces all having the same dimension. -/
theorem isStronglyIrreducible_iff_equal_finrank (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible S ↔
      ∀ d : ℕ, 0 < d → d < finrank 𝕜 E →
        ∀ F : Finset (Submodule 𝕜 E), F.Nonempty → (∀ W ∈ F, finrank 𝕜 W = d) →
          ∃ g ∈ S, IsUnit g ∧ ∃ W ∈ F, W.map (g : E →ₗ[𝕜] E) ∉ F := by
  classical
  refine ⟨fun h d hd0 hdE F hF hdim ↦ h F hF fun W hW ↦
    proper_nonzero_iff_finrank.mpr (hdim W hW ▸ ⟨hd0, hdE⟩), fun h F hF hprop ↦ ?_⟩
  obtain ⟨W₀, hW₀F, _⟩ := F.exists_min_image (fun W : Submodule 𝕜 E ↦ finrank 𝕜 W) hF
  have ⟨hd0, hdE⟩ := proper_nonzero_iff_finrank.mp (hprop W₀ hW₀F)
  obtain ⟨g, hgS, ⟨u, hu⟩, W, hWF', hWnot⟩ := h (finrank 𝕜 W₀) hd0 hdE
    (F.filter (fun W : Submodule 𝕜 E ↦ finrank 𝕜 W = finrank 𝕜 W₀))
    ⟨W₀, Finset.mem_filter.mpr ⟨hW₀F, rfl⟩⟩ (fun _ hW ↦ (Finset.mem_filter.mp hW).right)
  exact ⟨g, hgS, ⟨u, hu⟩, W, (Finset.mem_filter.mp hWF').left, fun hmem ↦ hWnot
    (Finset.mem_filter.mpr
      ⟨hmem, by rw [← hu, finrank_map_unit, (Finset.mem_filter.mp hWF').right]⟩)⟩

/-- In dimension `2`, strong irreducibility is equivalent to having no nonempty finite invariant
family of one-dimensional subspaces. -/
theorem isStronglyIrreducible_iff_finrank_one (hE : finrank 𝕜 E = 2) (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible S ↔
      ∀ F : Finset (Submodule 𝕜 E), F.Nonempty → (∀ W ∈ F, finrank 𝕜 W = 1) →
        ∃ g ∈ S, IsUnit g ∧ ∃ W ∈ F, W.map (g : E →ₗ[𝕜] E) ∉ F := by
  rw [isStronglyIrreducible_iff_equal_finrank]
  exact ⟨fun h F hF hdim ↦ h 1 one_pos (by omega) F hF hdim,
    fun h d hd0 hdE F hF hdim ↦ h F hF ((show d = 1 by omega) ▸ hdim)⟩

open scoped Classical in
private noncomputable def nonzeroInters (F : Finset (Submodule 𝕜 E)) : Finset (Submodule 𝕜 E) :=
  ((F.powerset.filter Finset.Nonempty).image (fun G ↦ G.inf id)).filter (· ≠ ⊥)

omit [TopologicalSpace E] [FiniteDimensional 𝕜 E] in
private theorem nonzeroInters_props {F : Finset (Submodule 𝕜 E)} (hF : F.Nonempty)
    (hprop : ∀ W ∈ F, W ≠ ⊥ ∧ W ≠ ⊤) :
    (nonzeroInters F).Nonempty ∧ (∀ W ∈ nonzeroInters F, W ≠ ⊥ ∧ W ≠ ⊤) ∧
      (∀ W₁ ∈ nonzeroInters F, ∀ W₂ ∈ nonzeroInters F,
        W₁ ⊓ W₂ ≠ ⊥ → W₁ ⊓ W₂ ∈ nonzeroInters F) := by
  classical
  obtain ⟨W₀, hW₀F⟩ := hF
  refine ⟨⟨W₀, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨{W₀}, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hW₀F),
      Finset.singleton_nonempty W₀⟩, by simp⟩, (hprop W₀ hW₀F).left⟩⟩, fun W hW ↦ ?_, ?_⟩
  · rcases Finset.mem_filter.mp hW with ⟨himg, hne0⟩
    rcases Finset.mem_image.mp himg with ⟨G, hG, rfl⟩
    rcases Finset.mem_filter.mp hG with ⟨hGsub, ⟨V, hVG⟩⟩
    exact ⟨hne0, fun ht ↦ (hprop V (Finset.mem_powerset.mp hGsub hVG)).right
      (top_unique (ht ▸ Finset.inf_le hVG))⟩
  · intro W₁ hW₁ W₂ hW₂ hne0
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hW₁).left with ⟨G₁, hG₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hW₂).left with ⟨G₂, hG₂, rfl⟩
    rcases Finset.mem_filter.mp hG₁ with ⟨h1s, h1n⟩; rcases Finset.mem_filter.mp hG₂ with ⟨h2s, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨G₁ ∪ G₂, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp h1s)
        (Finset.mem_powerset.mp h2s)), h1n.mono Finset.subset_union_left⟩, Finset.inf_union⟩, hne0⟩

omit [FiniteDimensional 𝕜 E] in
private theorem map_mem_nonzeroInters {F : Finset (Submodule 𝕜 E)} {u : (E →L[𝕜] E)ˣ}
    (hinv : ∀ W ∈ F, W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E) ∈ F) {W : Submodule 𝕜 E}
    (hW : W ∈ nonzeroInters F) :
    W.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E) ∈ nonzeroInters F := by
  classical
  rcases Finset.mem_filter.mp hW with ⟨himg, hW0⟩
  rcases Finset.mem_image.mp himg with ⟨G, hG, rfl⟩
  rcases Finset.mem_filter.mp hG with ⟨hGsub, hGne⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨G.image (fun V ↦ V.map ((u : E →L[𝕜] E) : E →ₗ[𝕜] E)), Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (fun V hV ↦ by
        rcases Finset.mem_image.mp hV with ⟨V', hV', rfl⟩
        exact hinv V' (Finset.mem_powerset.mp hGsub hV')), hGne.image _⟩,
      by rw [Finset.inf_image, map_finset_inf_unit u hGne]; rfl⟩, map_unit_ne_bot u hW0⟩

omit [TopologicalSpace E] in
private theorem pairwiseDisjoint_of_min_inter {F : Finset (Submodule 𝕜 E)}
    (hF : F.Nonempty) (hprop : ∀ W ∈ F, W ≠ ⊥ ∧ W ≠ ⊤)
    (hclosed : ∀ W₁ ∈ F, ∀ W₂ ∈ F, W₁ ⊓ W₂ ≠ ⊥ → W₁ ⊓ W₂ ∈ F) :
    ∃ d : ℕ, 0 < d ∧ d < finrank 𝕜 E ∧
      let Fmin : Finset (Submodule 𝕜 E) := F.filter (fun W : Submodule 𝕜 E ↦ finrank 𝕜 W = d)
      Fmin.Nonempty ∧ (Fmin : Set (Submodule 𝕜 E)).PairwiseDisjoint id := by
  classical
  obtain ⟨W₀, hW₀F, hmin⟩ := F.exists_min_image (fun W : Submodule 𝕜 E ↦ finrank 𝕜 W) hF
  refine ⟨finrank 𝕜 W₀, (proper_nonzero_iff_finrank.mp (hprop W₀ hW₀F)).left,
    (proper_nonzero_iff_finrank.mp (hprop W₀ hW₀F)).right,
    ⟨W₀, Finset.mem_filter.mpr ⟨hW₀F, rfl⟩⟩, fun W₁ hW₁ W₂ hW₂ hne ↦ ?_⟩
  rcases Finset.mem_filter.mp (Finset.mem_coe.mp hW₁) with ⟨hW₁F, hdim₁⟩
  rcases Finset.mem_filter.mp (Finset.mem_coe.mp hW₂) with ⟨hW₂F, hdim₂⟩
  rw [Function.onFun, id, id, disjoint_iff]; by_contra hinf
  have hlt : W₁ ⊓ W₂ < W₁ := lt_of_le_of_ne inf_le_left fun heq ↦
    hne (Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right) (hdim₁.trans hdim₂.symm))
  have hdim_lt : finrank 𝕜 ↥(W₁ ⊓ W₂) < finrank 𝕜 W₁ := Submodule.finrank_lt_finrank_of_lt hlt
  have hle : finrank 𝕜 W₀ ≤ finrank 𝕜 ↥(W₁ ⊓ W₂) := hmin _ (hclosed W₁ hW₁F W₂ hW₂F hinf)
  omega

/-- In finite dimensions, strong irreducibility is equivalent to having no nonempty finite
invariant family of equal-dimensional, pairwise trivially intersecting proper nonzero subspaces. -/
theorem isStronglyIrreducible_iff_pairwise_disjoint (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible S ↔
      ∀ d : ℕ, 0 < d → d < finrank 𝕜 E →
        ∀ F : Finset (Submodule 𝕜 E), F.Nonempty → (∀ W ∈ F, finrank 𝕜 W = d) →
          (F : Set (Submodule 𝕜 E)).PairwiseDisjoint id →
          ∃ g ∈ S, IsUnit g ∧ ∃ W ∈ F, W.map (g : E →ₗ[𝕜] E) ∉ F := by
  classical
  refine ⟨fun h d hd0 hdE F hF hdim _ ↦ (isStronglyIrreducible_iff_equal_finrank S).mp h
    d hd0 hdE F hF hdim, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨F, hFne, hprop, hinv⟩ := not_isStronglyIrreducible_iff.mp hnot
  obtain ⟨hF'ne, hF'prop, hF'closed⟩ := nonzeroInters_props hFne hprop
  obtain ⟨d, hd0, hdE, hmin_ne, hdisj⟩ := pairwiseDisjoint_of_min_inter hF'ne hF'prop hF'closed
  obtain ⟨g, hgS, ⟨u, rfl⟩, W, hWmin, hWnot⟩ :=
    h d hd0 hdE _ hmin_ne (fun _ hW ↦ (Finset.mem_filter.mp hW).right) hdisj
  rcases Finset.mem_filter.mp hWmin with ⟨hWF', hWdim⟩
  exact hWnot (Finset.mem_filter.mpr
    ⟨map_mem_nonzeroInters (hinv u hgS u.isUnit) hWF', by rw [finrank_map_unit, hWdim]⟩)

omit [TopologicalSpace E] [FiniteDimensional 𝕜 E] in
private theorem le_of_subset_biUnion_finset [Infinite 𝕜] {V : Submodule 𝕜 E}
    {F : Finset (Submodule 𝕜 E)} (hsub : (V : Set E) ⊆ ⋃ W ∈ F, (W : Set E)) :
    ∃ W ∈ F, V ≤ W := by
  classical
  induction F using Finset.induction_on with
  | empty => exfalso; have := hsub V.zero_mem; simp at this
  | @insert W₀ s _ ih =>
    by_cases h0 : V ≤ W₀
    · exact ⟨W₀, Finset.mem_insert_self W₀ s, h0⟩
    by_cases hs : (V : Set E) ⊆ ⋃ W ∈ s, (W : Set E)
    · obtain ⟨W, hWs, hVW⟩ := ih hs; exact ⟨W, Finset.mem_insert_of_mem hWs, hVW⟩
    exfalso
    obtain ⟨x, hxV, hxW₀⟩ := not_le_iff_exists_mem_notMem.mp h0
    obtain ⟨y, hyV, hys⟩ := Set.not_subset.mp hs
    have hcard : ∀ W ∈ insert W₀ s, Set.Subsingleton {c : 𝕜 | x + c • y ∈ W} := by
      intro W hW c₁ hc₁ c₂ hc₂; by_contra hne
      have hyW : y ∈ W := by
        have hd : (c₁ - c₂) • y ∈ W := by simpa [sub_smul] using sub_mem hc₁ hc₂
        have := W.smul_mem (c₁ - c₂)⁻¹ hd
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
      exact (Finset.mem_insert.mp hW).elim
        (fun h ↦ hxW₀ (by simpa [h] using sub_mem hc₁ (Submodule.smul_mem W c₁ hyW)))
        (fun hWs ↦ hys (Set.mem_biUnion hWs hyW))
    obtain ⟨c, hc⟩ :=
      ((insert W₀ s).finite_toSet.biUnion fun W hW ↦ (hcard W hW).finite).exists_notMem
    rcases Set.mem_iUnion₂.mp (hsub (V.add_mem hxV (V.smul_mem c hyV))) with ⟨W, hW, hxyW⟩
    exact hc (Set.mem_iUnion₂.mpr ⟨W, hW, hxyW⟩)

/-- In finite dimensions, strong irreducibility is equivalent to having no nonempty finite union
of proper nonzero subspaces mapped into itself by every invertible element of `S`. -/
theorem isStronglyIrreducible_iff_exists_not_image_biUnion_subset (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible S ↔
      ∀ F : Finset (Submodule 𝕜 E), F.Nonempty → (∀ W ∈ F, W ≠ ⊥ ∧ W ≠ ⊤) →
        ∃ g ∈ S, IsUnit g ∧ ¬ (g '' (⋃ W ∈ F, (W : Set E)) ⊆ ⋃ W ∈ F, (W : Set E)) := by
  classical
  refine ⟨fun hS F hF hprop ↦ ?_, fun h F hF hprop ↦ ?_⟩
  · rcases finite_or_infinite 𝕜 with hfin | hinf
    · by_cases hdim : finrank 𝕜 E ≤ 1
      · obtain ⟨W, hWF⟩ := hF; have ⟨h0, h1⟩ := proper_nonzero_iff_finrank.mp (hprop W hWF); omega
      · exact (not_isStronglyIrreducible_of_finite (by omega) S hS).elim
    · obtain ⟨W₀, hW₀F, hmax⟩ := F.exists_max_image (fun W : Submodule 𝕜 E ↦ finrank 𝕜 W) hF
      let FD : Finset (Submodule 𝕜 E) :=
        F.filter (fun W : Submodule 𝕜 E ↦ finrank 𝕜 W = finrank 𝕜 W₀)
      obtain ⟨g, hgS, ⟨u, hu⟩, W, hWFD, hWnot⟩ := hS FD ⟨W₀, Finset.mem_filter.mpr ⟨hW₀F, rfl⟩⟩
        fun W hW ↦ hprop W (Finset.mem_filter.mp hW).left
      refine ⟨g, hgS, ⟨u, hu⟩, fun hsub ↦ hWnot ?_⟩
      obtain ⟨W', hW'F, hle⟩ := le_of_subset_biUnion_finset (V := W.map (g : E →ₗ[𝕜] E)) <| by
        rintro _ ⟨v, hv, rfl⟩
        exact hsub ⟨v, Set.mem_biUnion (Finset.mem_filter.mp hWFD).left hv, rfl⟩
      have hd : finrank 𝕜 (W.map (g : E →ₗ[𝕜] E)) = finrank 𝕜 W₀ := by
        rw [← hu, finrank_map_unit, (Finset.mem_filter.mp hWFD).right]
      have hW'd : finrank 𝕜 W' = finrank 𝕜 W₀ :=
        le_antisymm (hmax W' hW'F) (hd ▸ Submodule.finrank_mono hle)
      rw [Submodule.eq_of_le_of_finrank_eq hle (hd.trans hW'd.symm)]
      exact Finset.mem_filter.mpr ⟨hW'F, hW'd⟩
  · obtain ⟨g, hgS, hgu, hnot⟩ := h F hF hprop
    refine ⟨g, hgS, hgu, ?_⟩
    by_contra hall; push Not at hall
    refine hnot ?_
    rintro _ ⟨v, hv, rfl⟩
    rcases Set.mem_iUnion₂.mp hv with ⟨W, hWF, hvW⟩
    exact Set.mem_biUnion (hall W hWF) ⟨v, hvW, rfl⟩

end FiniteDimensional

/-! ### Topological closure in finite-dimensional normed spaces -/

section NormedFiniteDimensional

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

private theorem isClosed_setOf_map_le (W W' : Submodule 𝕜 E) :
    IsClosed {g : E →L[𝕜] E | W.map (g : E →ₗ[𝕜] E) ≤ W'} := by
  rw [show {g : E →L[𝕜] E | W.map (g : E →ₗ[𝕜] E) ≤ W'} =
      ⋂ v ∈ (W : Set E), (fun g : E →L[𝕜] E ↦ g v) ⁻¹' (W' : Set E) by
    ext g; simp [IsMemLE.le_iff_mem_imp_mem]]
  exact isClosed_biInter fun _ _ ↦ W'.isClosed_of_finiteDimensional.preimage (by fun_prop)

private theorem isClosed_setOf_forall_exists_finrank_map_le (F : Finset (Submodule 𝕜 E)) :
    IsClosed {g : E →L[𝕜] E | ∀ W ∈ F, ∃ W' ∈ F,
      finrank 𝕜 W' = finrank 𝕜 W ∧ W.map (g : E →ₗ[𝕜] E) ≤ W'} := by
  classical
  rw [show {g : E →L[𝕜] E | ∀ W ∈ F, ∃ W' ∈ F,
      finrank 𝕜 W' = finrank 𝕜 W ∧ W.map (g : E →ₗ[𝕜] E) ≤ W'} =
      ⋂ W ∈ F, ⋃ W' ∈ F.filter (fun W' : Submodule 𝕜 E ↦ finrank 𝕜 W' = finrank 𝕜 W),
        {g : E →L[𝕜] E | W.map (g : E →ₗ[𝕜] E) ≤ W'} by
    ext g; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Finset.mem_filter]
    exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ by tauto]
  exact isClosed_biInter fun W _ ↦ (F.filter _).finite_toSet.isClosed_biUnion fun W' _ ↦
    isClosed_setOf_map_le W W'

/-- If every invertible element of `S` preserves a finite family of subspaces `F`, then every
invertible element of `closure S` also preserves `F`. -/
theorem forall_map_mem_closure {S : Set (E →L[𝕜] E)} {F : Finset (Submodule 𝕜 E)}
    (hS : ∀ g ∈ S, IsUnit g → ∀ W ∈ F, W.map (g : E →ₗ[𝕜] E) ∈ F) :
    ∀ g ∈ closure S, IsUnit g → ∀ W ∈ F, W.map (g : E →ₗ[𝕜] E) ∈ F := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have hclo : closure (S ∩ {g | IsUnit g}) ⊆ {g : E →L[𝕜] E | ∀ W ∈ F, ∃ W' ∈ F,
      finrank 𝕜 W' = finrank 𝕜 W ∧ W.map (g : E →ₗ[𝕜] E) ≤ W'} :=
    closure_minimal (by rintro g ⟨hgS, ⟨u, rfl⟩⟩ W hW; exact ⟨_, hS u hgS u.isUnit W hW,
      finrank_map_unit u W, le_rfl⟩) (isClosed_setOf_forall_exists_finrank_map_le F)
  intro g hg hgu W hW
  obtain ⟨W', hW'F, hdim, hle⟩ := hclo (Units.isOpen.closure_inter ⟨hg, hgu⟩) W hW
  obtain ⟨u, rfl⟩ := hgu
  rwa [Submodule.eq_of_le_of_finrank_eq hle ((finrank_map_unit u W).trans hdim.symm)]

/-- Strong irreducibility is unchanged by taking topological closure in a finite-dimensional
normed space over a complete nontrivially normed field. -/
theorem isStronglyIrreducible_closure (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible (closure S) ↔ IsStronglyIrreducible S :=
  isStronglyIrreducible_iff_of_subset subset_closure fun _ ↦ forall_map_mem_closure

/-- Strong irreducibility is unchanged by passing to the closed semigroup generated by `S` in a
finite-dimensional normed space over a complete nontrivially normed field. -/
theorem isStronglyIrreducible_closure_subsemigroupClosure (S : Set (E →L[𝕜] E)) :
    IsStronglyIrreducible (closure (Subsemigroup.closure S : Set (E →L[𝕜] E))) ↔
      IsStronglyIrreducible S := by
  rw [isStronglyIrreducible_closure, isStronglyIrreducible_subsemigroupClosure]

end NormedFiniteDimensional

/-! ### Two-dimensional rotations -/

section Rotation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)]

private theorem rotation_pow_eq (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle) (n : ℕ) :
    ((o.rotation θ).toLinearIsometry.toContinuousLinearMap) ^ n =
      (o.rotation (n • θ)).toLinearIsometry.toContinuousLinearMap := by
  induction n with
  | zero => ext x; simp
  | succ n ih => rw [pow_succ, ih, add_smul, one_smul]; ext x; exact o.rotation_rotation _ θ x

private theorem rotation_apply_eq_smul_iff (o : Orientation ℝ V (Fin 2)) (θ : Real.Angle)
    {v : V} (hv : v ≠ 0) : (∃ c : ℝ, o.rotation θ v = c • v) ↔ θ.sin = 0 := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hsin ↦ ⟨θ.cos, by rw [o.rotation_apply, hsin, zero_smul, add_zero]⟩⟩
  have h1 : ⟪o.rightAngleRotation v, o.rotation θ v⟫ = θ.sin * ‖v‖ ^ 2 := by
    rw [o.rotation_apply, inner_add_right, inner_smul_right, inner_smul_right,
      o.inner_rightAngleRotation_self, mul_zero, zero_add,
      LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq]
  rw [hc, inner_smul_right, o.inner_rightAngleRotation_self, mul_zero] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))

private theorem sin_natAbs_mul_eq_zero {θ : ℝ} {a b : ℤ} (hb : b ≠ 0)
    (hab : θ / Real.pi = (a : ℝ) / (b : ℝ)) : Real.sin ((b.natAbs : ℕ) * θ) = 0 := by
  have hmul : (b : ℝ) * θ = (a : ℝ) * Real.pi := by
    have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    field_simp [hb', Real.pi_ne_zero] at hab; linarith
  rcases Int.natAbs_eq b with hbpos | hbneg
  · rw [← Int.cast_natCast, ← hbpos, hmul, Real.sin_int_mul_pi]
  · have hcast : ((b.natAbs : ℕ) : ℝ) = -(b : ℝ) := by
      rw [← Int.cast_natCast]
      simpa using (congrArg (Int.cast : ℤ → ℝ) (neg_eq_iff_eq_neg.mpr hbneg)).symm
    rw [show ((b.natAbs : ℕ) : ℝ) * θ = ((-a : ℤ) : ℝ) * Real.pi by
      rw [hcast, Int.cast_neg]; linarith, Real.sin_int_mul_pi]

private theorem rotation_irrational_of_no_periodic (o : Orientation ℝ V (Fin 2)) (θ : ℝ)
    (h : ∀ W : Submodule ℝ V, W ≠ ⊥ → W ≠ ⊤ → ∀ n : ℕ, 0 < n →
      W.map ((((o.rotation (θ : Real.Angle)).toLinearIsometry.toContinuousLinearMap) ^ n :
        V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ W) : Irrational (θ / Real.pi) := by
  have hdim : finrank ℝ V = 2 := Fact.out
  have : Nontrivial V := nontrivial_of_finrank_eq_succ hdim
  rw [irrational_iff_ne_rational]; intro a b hb hab
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hW1 : (ℝ ∙ v) ≠ ⊤ := fun htop ↦ by
    have h1 := finrank_span_singleton (K := ℝ) hv; rw [htop, finrank_top, hdim] at h1; omega
  refine h (ℝ ∙ v) (by simp [hv]) hW1 b.natAbs (Int.natAbs_pos.mpr hb) ?_
  rw [rotation_pow_eq]
  obtain ⟨c, hc⟩ := (rotation_apply_eq_smul_iff o (b.natAbs • (θ : Real.Angle)) hv).mpr <| by
    rw [← Real.Angle.coe_nsmul, nsmul_eq_mul, Real.Angle.sin_coe, sin_natAbs_mul_eq_zero hb hab]
  exact map_span_singleton_of_apply_eq_smul _
    (fun hc0 ↦ hv ((o.rotation (b.natAbs • (θ : Real.Angle))).injective (by simpa [hc0] using hc)))
    hc

private theorem rotation_no_periodic_of_irrational (o : Orientation ℝ V (Fin 2)) {θ : ℝ}
    (hirr : Irrational (θ / Real.pi)) (W : Submodule ℝ V) (hW0 : W ≠ ⊥) (hW1 : W ≠ ⊤)
    (n : ℕ) (hn : 0 < n) :
    W.map ((((o.rotation (θ : Real.Angle)).toLinearIsometry.toContinuousLinearMap) ^ n :
      V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ W := by
  intro hmap
  have hdim : finrank ℝ V = 2 := Fact.out
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨v, hvW, hv0, hWspan⟩ := exists_eq_span_singleton_of_finrank_two hdim hW0 hW1
  have hmem : o.rotation (n • (θ : Real.Angle)) v ∈ ℝ ∙ v := by
    have h1 := Submodule.mem_map_of_mem (f := (((o.rotation
      (θ : Real.Angle)).toLinearIsometry.toContinuousLinearMap ^ n : V →L[ℝ] V) : V →ₗ[ℝ] V)) hvW
    rw [hmap, hWspan] at h1; simpa [rotation_pow_eq] using h1
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hsin : Real.sin (n * θ) = 0 := by
    have h1 := (rotation_apply_eq_smul_iff o (n • (θ : Real.Angle)) hv0).mp ⟨c, hc.symm⟩
    rwa [← Real.Angle.coe_nsmul, nsmul_eq_mul, Real.Angle.sin_coe] at h1
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  rw [irrational_iff_ne_rational] at hirr
  refine hirr k n (Nat.cast_ne_zero.mpr hn.ne') ?_
  have hn' : ((n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn', Real.pi_ne_zero]; push_cast; linarith

/-- On an oriented two-dimensional real inner product space, the singleton consisting of a
rotation by angle `θ` is strongly irreducible if and only if `θ / π` is irrational. -/
theorem isStronglyIrreducible_singleton_rotation_iff (o : Orientation ℝ V (Fin 2)) (θ : ℝ) :
    IsStronglyIrreducible
        ({(o.rotation (θ : Real.Angle)).toLinearIsometry.toContinuousLinearMap} :
          Set (V →L[ℝ] V)) ↔
      Irrational (θ / Real.pi) := by
  have hunit : IsUnit (o.rotation (θ : Real.Angle)).toLinearIsometry.toContinuousLinearMap :=
    ⟨(ContinuousLinearEquiv.unitsEquiv ℝ V).symm
      (o.rotation (θ : Real.Angle)).toContinuousLinearEquiv, rfl⟩
  rw [isStronglyIrreducible_singleton_iff hunit]
  exact ⟨rotation_irrational_of_no_periodic o θ, rotation_no_periodic_of_irrational o⟩

end Rotation

/-! ### Concrete checks and sharpness examples -/

noncomputable section Examples

attribute [local instance] Complex.finrank_real_complex_fact

private def diagTwoHalf : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![(2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2),
    (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)]

private def quarterTurn : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2),
    -ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)]

private def axis0 : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ (![1, 0] : Fin 2 → ℝ)
private def axis1 : Submodule ℝ (Fin 2 → ℝ) := ℝ ∙ (![0, 1] : Fin 2 → ℝ)

private theorem axis0_ne_axis1 : axis0 ≠ axis1 := fun h ↦ by
  have hmem : (![1, 0] : Fin 2 → ℝ) ∈ axis1 := h ▸ Submodule.mem_span_singleton_self _
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  simpa using congrFun hc 0

private theorem axes_proper_nonzero : (axis0 ≠ ⊥ ∧ axis0 ≠ ⊤) ∧ (axis1 ≠ ⊥ ∧ axis1 ≠ ⊤) := by
  have hv0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hv1 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  simp only [proper_nonzero_iff_finrank, axis0, axis1, finrank_span_singleton hv0,
    finrank_span_singleton hv1, Module.finrank_fin_fun]; omega

private theorem map_axes :
    axis0.map (diagTwoHalf : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = axis0 ∧
      axis1.map (diagTwoHalf : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = axis1 ∧
      axis0.map (quarterTurn : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = axis1 ∧
      axis1.map (quarterTurn : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = axis0 :=
  ⟨map_span_singleton_of_apply_eq_smul diagTwoHalf (by norm_num : (2 : ℝ) ≠ 0)
      (by ext i; fin_cases i <;> simp [diagTwoHalf]),
    map_span_singleton_of_apply_eq_smul diagTwoHalf (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (by ext i; fin_cases i <;> simp [diagTwoHalf]),
    map_span_singleton_of_apply_eq_smul quarterTurn (by norm_num : (-1 : ℝ) ≠ 0)
      (by ext i; fin_cases i <;> simp [quarterTurn]),
    map_span_singleton_of_apply_eq_smul quarterTurn one_ne_zero
      (by ext i; fin_cases i <;> simp [quarterTurn])⟩

/-- `{diag(2, 1/2), [[0, 1], [-1, 0]]}` is not strongly irreducible: both operators preserve the
two-element family of coordinate axes. -/
example : ¬ IsStronglyIrreducible ({diagTwoHalf, quarterTurn} :
    Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) := by
  classical
  refine not_isStronglyIrreducible_iff.mpr ⟨{axis0, axis1}, Finset.insert_nonempty _ _,
    fun W hW ↦ (Finset.mem_insert.mp hW).elim (· ▸ axes_proper_nonzero.left)
      (fun h ↦ (Finset.mem_singleton.mp h) ▸ axes_proper_nonzero.right), fun g hg _ W hW ↦ ?_⟩
  rcases hg with rfl | rfl <;> rcases Finset.mem_insert.mp hW with rfl | hW
  · simp [map_axes.left]
  · simp [Finset.mem_singleton.mp hW, map_axes.right.left]
  · simp [map_axes.right.right.left]
  · simp [Finset.mem_singleton.mp hW, map_axes.right.right.right]

private theorem diagTwoHalf_invariant_eq_axis {W : Submodule ℝ (Fin 2 → ℝ)}
    (hW₀ : W ≠ ⊥) (hW₁ : W ≠ ⊤)
    (hD : W.map (diagTwoHalf : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = W) : W = axis0 ∨ W = axis1 := by
  obtain ⟨v, hvW, hv0, hWspan⟩ :=
    exists_eq_span_singleton_of_finrank_two (Module.finrank_fin_fun ℝ) hW₀ hW₁
  have hmem : diagTwoHalf v ∈ ℝ ∙ v := by
    rw [← hWspan, ← hD]
    exact Submodule.mem_map_of_mem (f := (diagTwoHalf : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))) hvW
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hprod : v 0 = 0 ∨ v 1 = 0 := by
    by_contra hne; push Not at hne
    have h0 : c = 2 := mul_right_cancel₀ hne.left (by simpa [diagTwoHalf] using congrFun hc 0)
    have h1 : c = 1 / 2 := mul_right_cancel₀ hne.right (by simpa [diagTwoHalf] using congrFun hc 1)
    linarith
  rcases hprod with hv0' | hv1'
  · right; have hv1ne : v 1 ≠ 0 := fun hv1' ↦ hv0 (by ext i; fin_cases i <;> assumption)
    rw [hWspan, show v = (v 1) • (![0, 1] : Fin 2 → ℝ) by ext i; fin_cases i <;> simp [hv0'],
      axis1, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hv1ne)]
  · left; have hv0ne : v 0 ≠ 0 := fun hv0' ↦ hv0 (by ext i; fin_cases i <;> assumption)
    rw [hWspan, show v = (v 0) • (![1, 0] : Fin 2 → ℝ) by ext i; fin_cases i <;> simp [hv1'],
      axis0, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hv0ne)]

/-- `{diag(2, 1/2), [[0, 1], [-1, 0]]}` is irreducible: no proper nonzero subspace is invariant
under both operators. This separates irreducibility from strong irreducibility. -/
example (W : Submodule ℝ (Fin 2 → ℝ)) (hW₀ : W ≠ ⊥) (hW₁ : W ≠ ⊤) :
    ∃ g ∈ ({diagTwoHalf, quarterTurn} : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))),
      IsUnit g ∧ W.map (g : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ≠ W := by
  by_cases hD : W.map (diagTwoHalf : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = W
  · refine ⟨quarterTurn, Or.inr rfl, ⟨⟨quarterTurn, -quarterTurn, ?_, ?_⟩, rfl⟩, ?_⟩
    · ext x i; fin_cases i <;> simp [quarterTurn]
    · ext x i; fin_cases i <;> simp [quarterTurn]
    · rcases diagTwoHalf_invariant_eq_axis hW₀ hW₁ hD with rfl | rfl
      · rw [map_axes.right.right.left]; exact axis0_ne_axis1.symm
      · rw [map_axes.right.right.right]; exact axis0_ne_axis1
  · let inv : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi
      ![(1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2),
        (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)]
    refine ⟨diagTwoHalf, Or.inl rfl, ⟨⟨diagTwoHalf, inv, ?_, ?_⟩, rfl⟩, hD⟩ <;>
      ext x i <;> fin_cases i <;> simp [diagTwoHalf, inv]

/-- In dimension `2`, rotation by the irrational multiple `√2 * π` of `π` is strongly
irreducible. -/
example : IsStronglyIrreducible ({(Complex.orientation.rotation
    ((√2 * Real.pi : ℝ) : Real.Angle)).toLinearIsometry.toContinuousLinearMap} :
    Set (ℂ →L[ℝ] ℂ)) := by
  rw [isStronglyIrreducible_singleton_rotation_iff]
  simpa [mul_div_cancel_right₀ _ Real.pi_ne_zero] using irrational_sqrt_two

/-- Sharpness of `Irrational (θ / Real.pi)`: rotation by `π / 2` is not strongly irreducible. -/
example : ¬ IsStronglyIrreducible ({(Complex.orientation.rotation
    ((Real.pi / 2 : ℝ) : Real.Angle)).toLinearIsometry.toContinuousLinearMap} :
    Set (ℂ →L[ℝ] ℂ)) := by
  rw [isStronglyIrreducible_singleton_rotation_iff,
    show (Real.pi / 2) / Real.pi = ((1 / 2 : ℚ) : ℝ) by field_simp [Real.pi_ne_zero]; norm_num]
  exact Rat.not_irrational (1 / 2 : ℚ)

/-- Sharpness of dimension: in dimension `1`, even the empty set is strongly irreducible, whereas
in dimension `2` it is not. -/
example : IsStronglyIrreducible (∅ : Set (ℝ →L[ℝ] ℝ)) ∧
    ¬ IsStronglyIrreducible (∅ : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) :=
  ⟨isStronglyIrreducible_of_finrank_le_one (by simp) ∅,
    not_isStronglyIrreducible_empty axes_proper_nonzero.left.left axes_proper_nonzero.left.right⟩

/-- Sharpness of `IsUnit g` in `isStronglyIrreducible_singleton_iff`: `{0}` on `ℝ²` is not
strongly irreducible even though `0^n` maps every proper nonzero subspace strictly to `⊥`. -/
example : ¬ IsStronglyIrreducible ({0} : Set ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) ∧
    ∀ W : Submodule ℝ (Fin 2 → ℝ), W ≠ ⊥ → W ≠ ⊤ → ∀ n : ℕ, 0 < n →
      W.map (((0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ^ n : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
        (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ≠ W := by
  refine ⟨?_, fun W hW₀ _ n hn ↦ by rw [zero_pow hn.ne']; simpa using hW₀.symm⟩
  rw [← isStronglyIrreducible_inter_isUnit, show ({0} ∩
      {g : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) | IsUnit g}) = ∅ by
    ext g; simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and]; rintro rfl; exact not_isUnit_zero]
  exact not_isStronglyIrreducible_empty axes_proper_nonzero.left.left axes_proper_nonzero.left.right

end Examples

end TauCeti
