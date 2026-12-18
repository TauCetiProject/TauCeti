/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ

/-!
# Matrix germs in the holomorphic structure sheaf

This module lifts the scalar germ comparison `TauCeti.holomorphicStructureSheaf.toFilterGerm` to
matrices of holomorphic germs:

* `TauCeti.holomorphicStructureSheaf.toFilterGerm_matrix_mul`: passing to germs along `l ≤ 𝓝 x`
  turns a product of stalk matrices into the pointwise product of representatives.
* `TauCeti.holomorphicStructureSheaf.exists_analyticAt_matrix_of_stalk`: on a complex normed
  space, every matrix of holomorphic germs at `p` is represented by an analytic matrix-valued
  function near `p` whose value at `p` is the entrywise evaluation.
* `TauCeti.holomorphicStructureSheaf.exists_stalk_matrix_of_analyticAt`: conversely, every
  matrix-valued function analytic at `p` is represented by a matrix of holomorphic germs at `p`.
-/

public noncomputable section

open CategoryTheory Filter Matrix
open scoped Manifold Topology

namespace TauCeti.holomorphicStructureSheaf

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- Passing to germs along a filter `l ≤ 𝓝 x` turns a product of stalk matrices into the
pointwise product of representatives. -/
theorem toFilterGerm_matrix_mul {m n p : Type*} [Fintype n] {x : X} {l : Filter X}
    (hl : l ≤ 𝓝 x)
    {A : Matrix m n ↑((holomorphicStructureSheaf I X).presheaf.stalk x)}
    {B : Matrix n p ↑((holomorphicStructureSheaf I X).presheaf.stalk x)}
    {F : X → Matrix m n ℂ} {G : X → Matrix n p ℂ}
    (hF : ∀ i j, toFilterGerm I X x l hl (A i j) = (fun z ↦ F z i j))
    (hG : ∀ i j, toFilterGerm I X x l hl (B i j) = (fun z ↦ G z i j))
    (i : m) (j : p) :
    toFilterGerm I X x l hl ((A * B) i j) = (fun z ↦ (F z * G z) i j) := by
  rw [Matrix.mul_apply, map_sum]
  have hsum :
      (∑ k : n, toFilterGerm I X x l hl (A i k * B k j)) =
        Germ.coeRingHom l (∑ k : n, fun z ↦ F z i k * G z k j) := by
    rw [map_sum (Germ.coeRingHom l)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, hF i k, hG k j]
    -- The product of the germs of two functions is by definition the germ of their product.
    rfl
  refine hsum.trans ?_
  rw [Germ.coe_coeRingHom, Germ.coe_eq]
  exact .of_forall fun z ↦ by simp [Matrix.mul_apply]

end Manifold

section NormedSpace

open scoped Matrix.Norms.Operator

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Every matrix of holomorphic germs at a point `p` of a complex normed space has a matrix
representative analytic at `p`, simultaneously along every filter finer than `𝓝 p`, whose value
at `p` equals the entrywise evaluation of the stalk matrix. -/
theorem exists_analyticAt_matrix_of_stalk {m n : Type*} [Fintype m] [Fintype n] (p : V)
    (M : Matrix m n ↑((holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk p)) :
    ∃ F : V → Matrix m n ℂ, AnalyticAt ℂ F p ∧
      (∀ i j (l : Filter V) (hl : l ≤ 𝓝 p),
        toFilterGerm 𝓘(ℂ, V) V p l hl (M i j) = (fun z ↦ F z i j)) ∧
      F p = M.map (eval 𝓘(ℂ, V) V p) := by
  classical
  choose f hf hfs using fun i j ↦ exists_analyticAt_toFilterGerm_eq p (M i j)
  let F (z : V) : Matrix m n ℂ := ∑ i, ∑ j, f i j z • Matrix.single i j (1 : ℂ)
  have hFentry (z : V) (i : m) (j : n) : F z i j = f i j z := by
    simp [F, Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hFan : AnalyticAt ℂ F p :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
      (hf i j).smul analyticAt_const
  refine ⟨F, hFan, fun i j l hl ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · simpa only [hFentry] using hfs i j l hl
  · rw [hFentry, Matrix.map_apply, eval_eq_of_toFilterGerm_eq (hfs i j (𝓝 p) le_rfl)]

/-- Every matrix-valued function analytic at a point `p` of a complex normed space is represented
by a matrix of holomorphic germs at `p`, simultaneously along every filter finer than `𝓝 p`,
whose entrywise evaluation at `p` recovers `H p`. -/
theorem exists_stalk_matrix_of_analyticAt {m n : Type*} [Fintype m] [Fintype n] {p : V}
    {H : V → Matrix m n ℂ} (hH : AnalyticAt ℂ H p) :
    ∃ M : Matrix m n ↑((holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk p),
      (∀ i j (l : Filter V) (hl : l ≤ 𝓝 p),
        toFilterGerm 𝓘(ℂ, V) V p l hl (M i j) = (fun z ↦ H z i j)) ∧
      M.map (eval 𝓘(ℂ, V) V p) = H p := by
  let entry (i : m) (j : n) : Matrix m n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h_entryAn (i : m) (j : n) : AnalyticAt ℂ (fun z ↦ H z i j) p :=
    (entry i j).mkContinuous 1 (fun M ↦ by
      dsimp only [entry]
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm M i j) |>.analyticAt (H p) |>.comp hH
  choose m hm using fun i j ↦ exists_toFilterGerm_eq_of_analyticAt (h_entryAn i j)
  refine ⟨Matrix.of m, fun i j l hl ↦ hm i j l hl, Matrix.ext fun i j ↦ ?_⟩
  exact eval_eq_of_toFilterGerm_eq (hm i j (𝓝 p) le_rfl)

end NormedSpace

end TauCeti.holomorphicStructureSheaf
