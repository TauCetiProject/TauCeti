/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FreeGroup.Nielsen.Generators
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Pointwise.Stabilizer

/-!
# Elementary Nielsen transformations

A finite sequence of moves on a tuple in any group amounts to precomposing its lift
by an element of the elementary Nielsen subgroup. Conversely, every element of that
subgroup acts by a finite sequence of moves, even for an infinite index type
(`TauCeti.FreeGroup.reflTransGen_nielsenStep_iff_exists_mem_elementaryNielsenSubgroup`).
In particular, the moves preserve the generated subgroup.

Inversion and right multiplication are the transformations (T1) and (T2) of Lyndon and Schupp,
*Combinatorial Group Theory*, Chapter I, §2. We also take arbitrary permutations as primitive
moves and omit deletion of trivial entries (T3), since the index type stays fixed.
-/

public section

namespace TauCeti.FreeGroup

open _root_.FreeGroup Relation

variable {G ι : Type*} [Group G] [DecidableEq ι]

/-- The **elementary Nielsen transformations** of a tuple `t : ι → G`: permuting the
entries, inverting one entry, and replacing an entry `t i` by `t i * t j` for `j ≠ i`. -/
inductive NielsenStep : (ι → G) → (ι → G) → Prop
  /-- Permute the entries. -/
  | perm (t : ι → G) (σ : Equiv.Perm ι) : NielsenStep t (t ∘ σ)
  /-- Invert the entry `t i`. -/
  | inv (t : ι → G) (i : ι) : NielsenStep t (Function.update t i (t i)⁻¹)
  /-- Replace the entry `t i` by `t i * t j`. -/
  | mul (t : ι → G) {i j : ι} (hij : i ≠ j) :
      NielsenStep t (Function.update t i (t i * t j))

/-- An elementary Nielsen transformation composes `FreeGroup.lift` of the tuple with an
element of the elementary Nielsen subgroup. -/
theorem NielsenStep.exists_mem_elementaryNielsenSubgroup {t t' : ι → G}
    (h : NielsenStep t t') :
    ∃ δ ∈ elementaryNielsenSubgroup ι, (lift t).comp δ.toMonoidHom = lift t' := by
  cases h with
  | perm σ => exact ⟨_, permAut_mem_elementaryNielsenSubgroup σ, lift_comp_permAut t σ⟩
  | inv i => exact ⟨_, invertAut_mem_elementaryNielsenSubgroup i, lift_comp_invertAut t i⟩
  | mul hij =>
    exact ⟨_, nielsenMul_mem_elementaryNielsenSubgroup hij 1, by
      simpa using lift_comp_nielsenMul t hij 1⟩

/-- A finite sequence of elementary Nielsen transformations composes `FreeGroup.lift` of the
tuple with an element of `elementaryNielsenSubgroup ι`. -/
private theorem exists_mem_elementaryNielsenSubgroup_of_reflTransGen {t t' : ι → G}
    (h : Relation.ReflTransGen NielsenStep t t') :
    ∃ δ ∈ elementaryNielsenSubgroup ι, (lift t).comp δ.toMonoidHom = lift t' := by
  induction h with
  | refl => exact ⟨1, one_mem _, by ext; simp⟩
  | tail _ h ih =>
    obtain ⟨δ, hδ, hδt⟩ := ih
    obtain ⟨η, hη, hηt⟩ := h.exists_mem_elementaryNielsenSubgroup
    refine ⟨δ * η, mul_mem hδ hη, ?_⟩
    rw [← hηt, ← hδt]
    ext
    simp

/-- Conjugating by an inversion: transformations of the tuple with the entry `t j` inverted,
followed by inverting the entry `j` back, are transformations of `t`. -/
theorem NielsenStep.reflTransGen_update_inv_of_reflTransGen_update_inv (t : ι → G)
    (j : ι) {s : ι → G}
    (h : Relation.ReflTransGen NielsenStep (Function.update t j (t j)⁻¹) s) :
    Relation.ReflTransGen NielsenStep t (Function.update s j (s j)⁻¹) :=
  (Relation.ReflTransGen.single (NielsenStep.inv t j)).trans (h.tail (.inv s j))

/-- Replacing `t i` by `t i * (t j)⁻¹`, for `j ≠ i`, is a composite of elementary Nielsen
transformations. -/
theorem NielsenStep.reflTransGen_update_mul_inv (t : ι → G) {i j : ι} (hij : i ≠ j) :
    Relation.ReflTransGen NielsenStep t (Function.update t i (t i * (t j)⁻¹)) := by
  convert NielsenStep.reflTransGen_update_inv_of_reflTransGen_update_inv t j
    (.single (.mul _ hij)) using 1
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- Each move can be undone by forward moves. In particular a right multiplication
can be undone without adding inverse multiplication as a primitive move. -/
theorem NielsenStep.reflTransGen_symm {t u : ι → G} (h : NielsenStep t u) :
    ReflTransGen NielsenStep u t := by
  cases h with
  | perm σ => simpa [Function.comp_def] using ReflTransGen.single (NielsenStep.perm (t ∘ σ) σ.symm)
  | inv i => simpa using ReflTransGen.single (NielsenStep.inv (Function.update t i (t i)⁻¹) i)
  | mul hij =>
    rename_i i j
    simpa [Function.update_of_ne hij.symm] using
      NielsenStep.reflTransGen_update_mul_inv (Function.update t i (t i * t j)) hij

/-- Reachability by elementary Nielsen transformations is symmetric. -/
theorem _root_.Relation.ReflTransGen.nielsenStep_symm {t u : ι → G}
    (h : ReflTransGen NielsenStep t u) :
    ReflTransGen NielsenStep u t := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact step.reflTransGen_symm.trans ih

/-- Elementary Nielsen transformations preserve the subgroup generated by the entries. -/
theorem _root_.Relation.ReflTransGen.closure_range_eq_of_nielsenStep {t u : ι → G}
    (h : ReflTransGen NielsenStep t u) :
    Subgroup.closure (Set.range t) = Subgroup.closure (Set.range u) := by
  obtain ⟨δ, _, hδ⟩ := exists_mem_elementaryNielsenSubgroup_of_reflTransGen h
  rw [← range_lift_eq_closure, ← range_lift_eq_closure, ← hδ,
    MonoidHom.range_comp_of_surjective _ _ δ.surjective]

open scoped Pointwise in
/-- A tuple can be reached by elementary moves exactly when its lift can be obtained by
precomposition with an elementary Nielsen subgroup element. -/
theorem reflTransGen_nielsenStep_iff_exists_mem_elementaryNielsenSubgroup {t u : ι → G} :
    ReflTransGen NielsenStep t u ↔
      ∃ δ ∈ elementaryNielsenSubgroup ι, (lift t).comp δ.toMonoidHom = lift u := by
  refine ⟨exists_mem_elementaryNielsenSubgroup_of_reflTransGen, ?_⟩
  let S := {ρ : FreeGroup ι →* G | ReflTransGen NielsenStep t (lift.symm ρ)}
  -- The inverse acts by precomposition with the generator itself.
  have stabilizes (δ : MulAut (FreeGroup ι))
      (step : ∀ v : ι → G, NielsenStep v (lift.symm ((lift v).comp δ.toMonoidHom))) :
      δ ∈ MulAction.stabilizer (MulAut (FreeGroup ι)) S := by
    apply inv_mem_iff.mp
    refine MulAction.mem_stabilizer_set.mpr fun ρ ↦ ?_
    have h := step (lift.symm ρ)
    rw [lift.apply_symm_apply] at h
    rw [MonoidHom.mulAut_smul_eq_comp_inv, inv_inv]
    exact ⟨fun p ↦ p.trans h.reflTransGen_symm, fun p ↦ p.tail h⟩
  have hle : elementaryNielsenSubgroup ι ≤ MulAction.stabilizer (MulAut (FreeGroup ι)) S := by
    refine elementaryNielsenSubgroup_le_iff.2 ⟨fun σ ↦ stabilizes _ ?_,
      fun i ↦ stabilizes _ ?_, fun i j hij ↦ stabilizes _ ?_⟩
    · intro v
      rw [lift_comp_permAut, lift.symm_apply_apply]
      exact .perm v σ
    · intro v
      rw [lift_comp_invertAut, lift.symm_apply_apply]
      exact .inv v i
    · intro v
      rw [lift_comp_nielsenMul, zpow_one, lift.symm_apply_apply]
      exact .mul v hij
  rintro ⟨δ, hδ, h⟩
  have ht : lift t ∈ S := by simp [S, ReflTransGen.refl]
  have hu := (MulAction.mem_stabilizer_set.mp (hle (inv_mem hδ)) (lift t)).mpr ht
  simpa only [S, Set.mem_ofPred_eq, MonoidHom.mulAut_smul_eq_comp_inv, inv_inv, h,
    lift.symm_apply_apply] using hu

end TauCeti.FreeGroup
