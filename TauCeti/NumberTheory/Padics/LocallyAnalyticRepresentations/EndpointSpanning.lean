/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.NumberTheory.Padics.LocallyAnalyticRepresentations.ParabolicCharacter
public import TauCeti.NumberTheory.Padics.LocallyAnalyticRepresentations.Refinement
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.Algebra.Pointwise.Stabilizer

/-!
# Endpoint spanning modulo block transport

Consider the direct sum of one copy of the torus parameter space `Fin n → M` for each
refinement `w`. A permutation `σ` within the two blocks of a cut fixes every block tuple `ψ`.
The difference between placing `ψ` in summand `w` and in summand `σ * w` is therefore a
relation for any family of maps respecting parabolic Weyl transport.

`iSup_range_lof_endpoint_sup_blockTransportRelations` shows that these differences and the
summands placing the last parameter first or last span the whole direct sum. The permutation
moving `w` to an endpoint may depend on the cut. In particular there is no need to decompose
the character space as a *direct* sum of the block spaces, as written in Ding (3.43).

In the comparison argument one uses character coordinates on each deformation summand via
`κ_w`. The maps to compare on the direct sum then have components `τ_D ∘ ζ_w` and
`a_w ∘ κ_w⁻¹`. The endpoint criterion below separates the linear algebra from the two
transport identities needed for these components.

## References

* Yiwen Ding, *p-adic Hodge parameters in the crystabelline representations of GL_n*,
  Publ. Math. IHÉS 142 (2025), proof of Theorem 3.21, (3.42)–(3.43), pp. 49–50.
-/

public section

namespace TauCeti

open DirectSum
open Equiv (Perm)

section Parameters

variable (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- Relations identifying the copies of a block tuple at refinements differing by a
permutation within its two blocks. Only cuts with both blocks nonempty are used. -/
def blockTransportRelations (n : ℕ) : Submodule R (⨁ _ : Perm (Fin n), Fin n → M) :=
  ⨆ j ∈ Set.Ioo 0 n, ⨆ w, ⨆ σ ∈ fiberSubgroup (fun i : Fin n ↦ decide (i.val < j)),
    (LinearMap.range (blockTuple R M n j)).map
      (lof R _ (fun _ ↦ Fin n → M) w - lof R _ (fun _ ↦ Fin n → M) (σ * w))

/-- The relation space is the sum of the images of the block spaces under differences
of summand inclusions. -/
theorem blockTransportRelations_def (n : ℕ) :
    blockTransportRelations R M n =
      ⨆ j ∈ Set.Ioo 0 n, ⨆ w, ⨆ σ ∈ fiberSubgroup (fun i : Fin n ↦ decide (i.val < j)),
        (LinearMap.range (blockTuple R M n j)).map
          (lof R _ (fun _ ↦ Fin n → M) w - lof R _ (fun _ ↦ Fin n → M) (σ * w)) :=
  (rfl)

variable {R M} {n : ℕ}

/-- To contain the block transport relations is to contain each difference of copies
of the same block tuple. -/
theorem blockTransportRelations_le_iff {S : Submodule R (⨁ _ : Perm (Fin n), Fin n → M)} :
    blockTransportRelations R M n ≤ S ↔
      ∀ j ∈ Set.Ioo 0 n, ∀ w, ∀ σ ∈ fiberSubgroup (fun i : Fin n ↦ decide (i.val < j)),
        ∀ ψ ∈ LinearMap.range (blockTuple R M n j),
          lof R _ (fun _ ↦ Fin n → M) w ψ - lof R _ (fun _ ↦ Fin n → M) (σ * w) ψ ∈ S := by
  simp only [blockTransportRelations_def, iSup_le_iff, Submodule.map_le_iff_le_comap]
  simp only [IsMemLE.le_iff_mem_imp_mem, Submodule.mem_comap, LinearMap.sub_apply]

/-- Moving a block tuple between refinements by a permutation within its two blocks
produces a block transport relation. -/
theorem lof_sub_lof_mem_blockTransportRelations {j : ℕ} {w σ : Perm (Fin n)} {ψ : Fin n → M}
    (hj : j ∈ Set.Ioo 0 n) (hσ : σ ∈ fiberSubgroup (fun i : Fin n ↦ decide (i.val < j)))
    (hψ : ψ ∈ LinearMap.range (blockTuple R M n j)) :
    lof R _ (fun _ ↦ Fin n → M) w ψ - lof R _ (fun _ ↦ Fin n → M) (σ * w) ψ ∈
      blockTransportRelations R M n :=
  blockTransportRelations_le_iff.mp le_rfl j hj w σ hσ ψ hψ

variable (R M) in
/-- The endpoint summands generate the refinement parameter sum modulo block transport.
In rank one there are no cuts, but the only summand is already an endpoint. -/
theorem iSup_range_lof_endpoint_sup_blockTransportRelations (n : ℕ) :
    (⨆ w ∈ (endFamily n : Set (Perm (Fin (n + 1)))) ∪ startFamily n,
      LinearMap.range (lof R _ (fun _ ↦ Fin (n + 1) → M) w)) ⊔
        blockTransportRelations R M (n + 1) = ⊤ := by
  let ι := lof R (Perm (Fin (n + 1))) (fun _ ↦ Fin (n + 1) → M)
  have htop : ⨆ w, LinearMap.range (ι w) = ⊤ := DFinsupp.iSup_range_lsingle
  refine eq_top_iff.mpr (htop.ge.trans (iSup_le fun w ↦ ?_))
  by_cases hn : n = 0
  · have hw : w ∈ endFamily n := by
      subst n
      simp [Fin.eq_zero]
    exact le_sup_of_le_left (le_iSup₂_of_le w (Or.inl hw) le_rfl)
  rw [LinearMap.range_le_iff_comap, eq_top_iff, ← range_const_sup_iSup_range_blockTuple R]
  -- In rank at least two even the constant tuples occur at the first proper cut.
  suffices ∀ j ∈ Set.Ioo 0 (n + 1), LinearMap.range (blockTuple R M (n + 1) j) ≤ _ by
    exact sup_le (range_const_le_range_blockTuple.trans (this 1 (by simp; omega)))
      (iSup₂_le this)
  intro j hj ψ hψ
  obtain ⟨σ, hσ, he⟩ := exists_mem_stabilizer_mul_mem_endFamily_union_startFamily j w
  have hσ' : σ ∈ fiberSubgroup (fun i : Fin (n + 1) ↦ decide (i.val < j)) := by
    simpa only [mem_fiberSubgroup, decide_eq_decide, MulAction.mem_stabilizer_set,
      Perm.smul_def, Set.mem_ofPred_eq] using hσ
  have hd := lof_sub_lof_mem_blockTransportRelations (w := w) hj hσ' hψ
  rw [Submodule.mem_comap]
  exact Submodule.mem_sup.mpr ⟨ι (σ * w) ψ,
    Submodule.mem_iSup_of_mem (σ * w) (Submodule.mem_iSup_of_mem he
      (LinearMap.mem_range_self _ ψ)), _, hd, by simp [ι]⟩

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- A map out of the refinement sum kills the block relations exactly when the component
maps agree on block tuples under within-block changes of refinement. -/
theorem blockTransportRelations_le_ker_toModule_iff
    {f : Perm (Fin n) → (Fin n → M) →ₗ[R] N} :
    blockTransportRelations R M n ≤ LinearMap.ker (toModule R _ N f) ↔
      ∀ j ∈ Set.Ioo 0 n, ∀ w, ∀ σ ∈ fiberSubgroup (fun i : Fin n ↦ decide (i.val < j)),
        ∀ ψ ∈ LinearMap.range (blockTuple R M n j), f w ψ = f (σ * w) ψ := by
  -- Use the additive kernel criterion: the target need not admit subtraction.
  have h (x y) : x - y ∈ LinearMap.ker (toModule R _ N f) ↔
      toModule R _ N f x = toModule R _ N f y :=
    (toModule R _ N f).toAddMonoidHom.sub_mem_ker_iff
  simp only [blockTransportRelations_le_iff, h, toModule_lof]

/-- **Endpoint criterion.** Two linear maps killing the block relations agree if and only
if they agree on the end and start summands. -/
theorem eq_iff_of_blockTransportRelations_le_ker
    {f g : (⨁ _ : Perm (Fin (n + 1)), Fin (n + 1) → M) →ₗ[R] N}
    (hf : blockTransportRelations R M (n + 1) ≤ LinearMap.ker f)
    (hg : blockTransportRelations R M (n + 1) ≤ LinearMap.ker g) :
    f = g ↔ ∀ w ∈ (endFamily n : Set (Perm (Fin (n + 1)))) ∪ startFamily n,
      ∀ ψ, f (lof R _ (fun _ ↦ Fin (n + 1) → M) w ψ) =
        g (lof R _ (fun _ ↦ Fin (n + 1) → M) w ψ) := by
  refine ⟨by rintro rfl; simp, fun h ↦ ?_⟩
  rw [← LinearMap.eqLocus_eq_top, eq_top_iff,
    ← iSup_range_lof_endpoint_sup_blockTransportRelations R M n]
  refine sup_le (iSup₂_le fun w hw ↦ ?_) ?_
  · rintro _ ⟨ψ, rfl⟩
    exact LinearMap.mem_eqLocus.mpr (h w hw ψ)
  · intro x hx
    exact LinearMap.mem_eqLocus.mpr
      ((LinearMap.mem_ker.mp (hf hx)).trans (LinearMap.mem_ker.mp (hg hx)).symm)

end Parameters

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
  {n : ℕ}

/-- Parabolic Weyl transport on characters smooth up to block determinant twists implies
vanishing on the block relations. The action on a general character tuple is by precomposition
with the inverse permutation, but on a block tuple this action is trivial. -/
theorem blockTransportRelations_le_ker_toModule_of_parabolicAddHom
    {G : Type*} [Monoid G] [TopologicalSpace G]
    [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M]
    {f : Perm (Fin n) → (Fin n → continuousAddHom (Additive G) R M) →ₗ[R] N}
    (hf : ∀ j ∈ Set.Ioo 0 n, ∀ w, ∀ σ ∈ fiberSubgroup (fun i : Fin n ↦ decide (i.val < j)),
      ∀ ψ ∈ parabolicAddHom G R M (fun i : Fin n ↦ decide (i.val < j)),
        f w ψ = f (σ * w) (ψ ∘ σ.symm)) :
    blockTransportRelations R (continuousAddHom (Additive G) R M) n ≤
      LinearMap.ker (toModule R _ N f) := by
  refine blockTransportRelations_le_ker_toModule_iff.mpr fun j hj w σ hσ ψ hψ ↦ ?_
  have h := hf j hj w σ hσ ψ (range_blockTuple_le_parabolicAddHom n j hψ)
  rwa [← Perm.inv_def, mem_range_blockTuple_iff.mp hψ σ⁻¹ ((fiberSubgroup _).inv_mem hσ)] at h

end TauCeti
