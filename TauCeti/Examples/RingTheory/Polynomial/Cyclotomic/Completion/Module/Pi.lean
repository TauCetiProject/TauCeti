/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module.Pi

/-!
# Products and direct sums of completed polynomial modules: checks

The product comparison `(∏ k, M k)[q]^S ≃ ∏ k, M k[q]^S` works componentwise on polynomial vectors.
For two factors `ℤ` it sends the constant vector `(2, 3)` to the constants `2` and `3`, the
degree-one vector `(1, -1) q` to `q` and `-q`, and the degree-two vector `(5, 0) q²` to `5 q²` and
`0`.

For infinitely many factors `ℤ` and the single order `1` it is not a homeomorphism. The multiples of
`q - 1` form an open submodule of the completion of the product, but their image in the product of
the completions is not open.

The direct sum comparison `⨁ k, M k[q]^S → (⨁ k, M k)[q]^S` is not surjective for infinitely many
summands: over `ℤ`, for the set of all positive orders, the completed vector `∑ P_n • e_n` is not in
the image, because its component at every `n` is the nonzero vector `P_n`.
-/

open Polynomial PolynomialModule TauCeti TauCeti.PolyFamilyLimitModule
open scoped DirectSum

/-- The product comparison sends the constant vector `(2, 3)` to the constants `2` and `3`. -/
example (S : Set ℕ) :
    CycloCompletionModule.piEquiv ℤ S (fun _ : Fin 2 ↦ ℤ) (of _ _ (single ℤ 0 ![2, 3])) =
      ![of _ _ (single ℤ 0 2), of _ _ (single ℤ 0 3)] := by
  ext1 k
  fin_cases k <;> simp

/-- The product comparison sends the degree-one vector `(1, -1) q` to `q` and `-q`. -/
example (S : Set ℕ) :
    CycloCompletionModule.piEquiv ℤ S (fun _ : Fin 2 ↦ ℤ) (of _ _ (single ℤ 1 ![1, -1])) =
      ![of _ _ (single ℤ 1 1), of _ _ (single ℤ 1 (-1))] := by
  ext1 k
  fin_cases k <;> simp

/-- The product comparison sends the degree-two vector `(5, 0) q²` to `5 q²` and `0`. -/
example (S : Set ℕ) :
    CycloCompletionModule.piEquiv ℤ S (fun _ : Fin 2 ↦ ℤ) (of _ _ (single ℤ 2 ![5, 0])) =
      ![of _ _ (single ℤ 2 5), 0] := by
  ext1 k
  fin_cases k <;> simp

/-- For infinitely many factors `ℤ`, the inverse of the product comparison is not continuous. -/
example : ¬Continuous (CycloCompletionModule.piEquiv ℤ {1} fun _ : ℕ ↦ ℤ).symm := by
  rw [CycloCompletionModule.continuous_piEquiv_symm_iff ⟨1, rfl, one_pos⟩]
  rw [show {_k : ℕ | Nontrivial ℤ} = Set.univ from Set.eq_univ_of_forall fun _ ↦ inferInstance]
  exact Set.infinite_univ

/-- For infinitely many factors `ℤ`, the image under the product comparison of the open submodule
of multiples of `q - 1` is not open. -/
example :
    let U : Set (CycloCompletionModule ℤ {1} (ℕ → ℤ)) :=
      {x | proj ⟨cyclotomic 1 ℤ, cyclotomic_mem_cycloIndex (Set.mem_singleton 1)⟩ x = 0}
    IsOpen U ∧ ¬IsOpen (CycloCompletionModule.piEquiv ℤ {1} (fun _ : ℕ ↦ ℤ) '' U) := by
  refine ⟨isOpen_ker_proj _, fun h ↦ ?_⟩
  have h0 := h.mem_nhds ⟨0, map_zero _, map_zero _⟩
  rw [nhds_pi, Filter.mem_pi] at h0
  obtain ⟨I, hI, t, ht, hsub⟩ := h0
  -- A family concentrated at a coordinate `k` outside `I`, with the value `1` there.
  obtain ⟨k, hk⟩ := hI.infinite_compl.nonempty
  obtain ⟨x, hx, hxk⟩ := hsub (a := Pi.single k (of _ _ (single ℤ 0 1))) fun l hl ↦ by
    rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hl hk)]
    exact mem_of_mem_nhds (ht l)
  have h1 := congrArg
    (proj ⟨cyclotomic 1 ℤ, cyclotomic_mem_cycloIndex (Set.mem_singleton 1)⟩) (congrFun hxk k)
  rw [CycloCompletionModule.piEquiv_apply, CycloCompletionModule.proj_map, hx.out, map_zero,
    Pi.single_eq_same, proj_of, eq_comm, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton_smul_top_iff] at h1
  obtain ⟨y, hy⟩ := h1
  simpa using congrArg (fun v ↦ (equivPolynomialSelf v).eval 1) hy

/-- The completed vector `∑ P_n • e_n` is not in the image of `⨁ n, ℤ[q]^{n > 0}`. -/
example : ∃ x : CycloCompletionModule ℤ {n | 0 < n} (⨁ _ : ℕ, ℤ),
    HasSum (fun n ↦ of _ _ (factorialPoly ℤ n • single ℤ 0 (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) n 1))) x ∧
      x ∉ LinearMap.range
        (ofDirectSum (fun f : cycloIndex ℤ {n | 0 < n} ↦ (f : ℤ[X])) fun _ : ℕ ↦ ℤ) := by
  obtain ⟨x, hx⟩ := CycloCompletionModule.summable_factorialPoly_smul (R := ℤ) (S := {n | 0 < n})
    fun n ↦ single ℤ 0 (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) n 1)
  refine ⟨x, hx, fun h ↦ Set.infinite_univ (α := ℕ) ?_⟩
  refine (CycloCompletionModule.mem_range_ofDirectSum_iff.1 h).subset fun k _ ↦ ?_
  -- The component at `k` is the image of the vector `P_k`.
  have hk : CycloCompletionModule.map (DirectSum.component ℤ ℕ (fun _ ↦ ℤ) k) x =
      of _ _ (factorialPoly ℤ k • single ℤ 0 1) := by
    refine (hx.map (CycloCompletionModule.map _) (by
      rw [CycloCompletionModule.map_def]; exact continuous_map _)).unique ?_
    convert hasSum_single k fun n hn ↦ ?_ using 1
    · simp
    · simp [DirectSum.component.of, hn]
  rw [Set.mem_ofPred_eq, hk]
  -- It is nonzero, as the polynomial `P_k` is nonzero in the ring completion.
  rw [← CycloCompletionModule.scalarEquiv.map_ne_zero_iff, CycloCompletionModule.scalarEquiv_of]
  simpa using (map_ne_zero_iff _ (CycloCompletion.fromPoly_injective (R := ℤ) (S := {n | 0 < n})
    (n := 1) Nat.one_pos Nat.one_pos)).2 (factorialPoly_ne_zero (R := ℤ) k)
