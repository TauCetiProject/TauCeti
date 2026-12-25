/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.LinearAlgebra.Basis.ExtendedIdeal

/-!
# Independent families modulo the span of a subfamily or modulo an ideal

Let `v : ι → M` be linearly independent on a set `A` of indices and let `s ⊆ A`. A linear map
`φ : M → M'` whose kernel lies in the span of `v '' s`, for instance the quotient map
`M → M ⧸ span (v '' s)`, sends the remaining vectors `v j`, `j ∈ A \ s`, to a linearly independent
family (`LinearIndepOn.comp_sdiff_of_ker_le_span`). If moreover `v '' A` spans `M` and `φ` is
onto, their images span `M'` (`Submodule.span_image_comp_sdiff_eq_top`). So the images of the
vectors of a basis outside a subfamily form a basis of the quotient by the span of that subfamily.

Over `ℤ` this is how a sublattice spanned by part of a lattice basis has a free quotient lattice,
with an explicit basis. For a basis indexed by `Fin (n + 1)` and the line spanned by its first
vector, the images of the other vectors form a basis indexed by `Fin n`
(`Module.Basis.exists_basis_apply_eq_apply_succ`).

For a two-sided ideal `I` of a ring `R`, the classes of a family in `M ⧸ I M` are linearly
independent over `R ⧸ I` if and only if every combination of the family that lies in `I M` has all
its coefficients in `I` (`Module.linearIndependent_mk_smul_top_iff`). For a family in a submodule
`L` of `M` this condition can be stated in `M`, with `I • L` in place of `I M`
(`Submodule.linearIndependent_mk_smul_top_iff`).

## Main results

* `LinearIndepOn.comp_sdiff_of_ker_le_span`: the images of the remaining vectors are independent.
* `Submodule.span_image_comp_sdiff_eq_top`: the images of the remaining vectors span.
* `Module.Basis.exists_basis_apply_eq_apply_succ`: modulo the line of the first vector of a basis,
  the images of the other vectors form a basis.
* `Module.linearIndependent_mk_smul_top_iff`: independence modulo an ideal, in terms of
  coefficients.
* `Submodule.linearIndependent_mk_smul_top_iff`: the criterion for a family in a submodule.
-/

public section

open Set Submodule

variable {R M M' ι : Type*} {v : ι → M} {s A : Set ι}

section Ring

variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {φ : M →ₗ[R] M'}

/-- Let `v` be linearly independent on `A` and `s ⊆ A`. A linear map whose kernel lies in the span
of `v '' s` is injective on the span of the remaining vectors: their images `φ (v j)`,
`j ∈ A \ s`, are linearly independent. -/
theorem LinearIndepOn.comp_sdiff_of_ker_le_span (hv : LinearIndepOn R v A) (hsA : s ⊆ A)
    (hφ : LinearMap.ker φ ≤ span R (v '' s)) : LinearIndepOn R (φ ∘ v) (A \ s) := by
  -- The remaining vectors are independent, and their span meets the span of `v '' s`, which
  -- contains the kernel of `φ`, only in `0`.
  obtain ⟨-, hli, hdj⟩ := (linearIndepOn_union_iff (s := s) (t := A \ s) disjoint_sdiff_right).1
    (by rwa [union_sdiff_cancel hsA])
  exact hli.map_injOn φ (LinearMap.injOn_of_disjoint_ker le_rfl (hdj.symm.mono_right hφ))

end Ring

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  {φ : M →ₗ[R] M'}

/-- If `v '' A` spans `M` and the onto linear map `φ` kills `v j` for `j ∈ s`, the images of the
remaining vectors `φ (v j)`, `j ∈ A \ s`, span `M'`. -/
theorem Submodule.span_image_comp_sdiff_eq_top (hA : span R (v '' A) = ⊤)
    (hφ : Function.Surjective φ) (hφs : ∀ j ∈ s, φ (v j) = 0) :
    span R ((φ ∘ v) '' (A \ s)) = ⊤ := by
  have htop : span R ((φ ∘ v) '' A) = ⊤ := by
    rw [image_comp, ← map_span, hA, map_top, LinearMap.range_eq_top.2 hφ]
  refine eq_top_iff.2 (htop.ge.trans (span_le.2 ?_))
  rintro _ ⟨j, hj, rfl⟩
  by_cases hjs : j ∈ s
  · simp [hφs j hjs]
  · exact subset_span ⟨j, ⟨hj, hjs⟩, rfl⟩

end Semiring

/-- **A basis modulo the line of its first vector.** Let `b` be a basis of `M` indexed by
`Fin (n + 1)` and `φ : M →ₗ[R] M'` an onto linear map whose kernel is the line spanned by `b 0`,
for instance the quotient map by that line. Then the images `φ (b (k + 1))` form a basis of `M'`. -/
theorem Module.Basis.exists_basis_apply_eq_apply_succ {R M M' : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] {n : ℕ} (b : Basis (Fin (n + 1)) R M)
    {φ : M →ₗ[R] M'} (hφ : LinearMap.ker φ = R ∙ b 0) (hφs : Function.Surjective φ) :
    ∃ b' : Basis (Fin n) R M', ∀ k, b' k = φ (b k.succ) := by
  have hli := (b.linearIndependent.linearIndepOn (s := univ)).comp_sdiff_of_ker_le_span
    (subset_univ {0}) (by rw [hφ, image_singleton])
  rw [← compl_eq_univ_sdiff, ← Fin.range_succ] at hli
  have hsp := span_image_comp_sdiff_eq_top (v := ⇑b) (s := {0}) (A := univ)
    (by rw [image_univ, b.span_eq]) hφs fun l hl ↦ by
      rw [mem_singleton_iff.1 hl, ← LinearMap.mem_ker, hφ]
      exact mem_span_singleton_self _
  rw [← compl_eq_univ_sdiff, ← Fin.range_succ, ← range_comp] at hsp
  exact ⟨Basis.mk ((linearIndepOn_range_iff (Fin.succ_injective n) _).1 hli) hsp.ge,
    fun k ↦ Basis.mk_apply _ _ k⟩

section Ideal

variable {R M ι : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided] [AddCommGroup M] [Module R M]
  {v : ι → M}

/-- Let `I` be a two-sided ideal. The classes of the `v i` modulo `I • ⊤` are linearly independent
over `R ⧸ I` if and only if every combination of the `v i` that lies in `I • ⊤` has all its
coefficients in `I`. -/
theorem Module.linearIndependent_mk_smul_top_iff :
    LinearIndependent (R ⧸ I) (fun i =>
      (Submodule.Quotient.mk (v i) : M ⧸ (I • ⊤ : Submodule R M))) ↔
      ∀ c : ι →₀ R, (c.sum fun i a => a • v i) ∈ (I • ⊤ : Submodule R M) → ∀ i, c i ∈ I := by
  have key (c : ι →₀ R) : Finsupp.linearCombination (R ⧸ I)
      (fun i => (Submodule.Quotient.mk (v i) : M ⧸ (I • ⊤ : Submodule R M)))
        (c.mapRange (Ideal.Quotient.mk I) (map_zero _)) = 0 ↔
      (c.sum fun i a => a • v i) ∈ (I • ⊤ : Submodule R M) := by
    rw [← Submodule.Quotient.mk_linearCombination_eq_linearCombination_mapRange (J := I) (v := v)
      (fun _ => rfl), Submodule.Quotient.mk_eq_zero, Finsupp.linearCombination_apply]
  rw [linearIndependent_iff]
  refine ⟨fun h c hc i => ?_, fun h l hl => ?_⟩
  · simpa [Ideal.Quotient.eq_zero_iff_mem] using DFunLike.congr_fun (h _ ((key c).mpr hc)) i
  · obtain ⟨c, rfl⟩ := Finsupp.mapRange_surjective _ (map_zero _) Ideal.Quotient.mk_surjective l
    ext i
    simpa [Ideal.Quotient.eq_zero_iff_mem] using h c ((key c).mp hl) i

/-- Let `I` be a two-sided ideal, `L` a submodule of `M`, and `v i ∈ L`. The classes of the `v i` in
`L ⧸ I L` are linearly independent over `R ⧸ I` if and only if every combination of the `v i` that
lies in `I • L` has all its coefficients in `I`. -/
theorem Submodule.linearIndependent_mk_smul_top_iff {L : Submodule R M} (hv : ∀ i, v i ∈ L) :
    LinearIndependent (R ⧸ I)
        (fun i => (Quotient.mk (⟨v i, hv i⟩ : L) : L ⧸ (I • ⊤ : Submodule R L))) ↔
      ∀ c : ι →₀ R, (c.sum fun i a => a • v i) ∈ I • L → ∀ i, c i ∈ I := by
  refine Module.linearIndependent_mk_smul_top_iff.trans (forall_congr' fun c => ?_)
  rw [mem_smul_top_iff, ← L.subtype_apply, map_finsuppSum]
  simp only [map_smul, subtype_apply]

end Ideal
