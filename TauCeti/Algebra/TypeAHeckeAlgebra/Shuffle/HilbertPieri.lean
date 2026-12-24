/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.InnerProduct
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Pieri
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Reverse
import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Reverse
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Orthogonal Pieri decomposition on the Hilbert shuffle

The central Young idempotents of a split real Hecke algebra act by symmetric operators on the
orthonormal-mask shuffle of a representation with symmetric generators. Their ranges give an
orthogonal decomposition with the inner products inherited from that carrier.

For a rest module realizing a seminormal simple, the positive-real Pieri dimensions identify
the nonzero ranges with the horizontal strips, each with one copy of its simple module.

## References

* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988), 349–383,
  Section 2.
-/

public section

open YoungDiagram
open scoped InnerProductSpace

namespace TauCeti.TypeAHeckeAlgebra

variable {q : ℝˣ} {k l : ℕ}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {ρ : TypeAHeckeAlgebra ℝ q l →ₐ[ℝ] Module.End ℝ U}

/-- On a real Hilbert shuffle with symmetric rest generators, a central Young idempotent acts
as the orthogonal projection onto its range. -/
theorem isSymmetricProjection_shuffleHilbertRep_seminormalCentralIdempotent
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric) (Λ : (k + l).Partition) :
    (shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ)).IsSymmetricProjection := by
  classical
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, seminormalCentralIdempotent_mul, ite_eq_left rfl]
  let : Fact (IsSelfAdjoint (q : ℝ)) := ⟨IsSelfAdjoint.all _⟩
  have hstar : star (seminormalCentralIdempotent hn Λ) = seminormalCentralIdempotent hn Λ := by
    rw [star_eq_reverse]
    calc
      _ = reverse q (∑ t, seminormalPathIdempotent hn ⟨Λ, t⟩) :=
        congrArg (reverse q) (sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent hn Λ).symm
      _ = _ := by
        rw [map_sum]
        simp_rw [reverse_seminormalPathIdempotent,
          sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent]
  intro f g
  simpa only [hstar] using inner_shuffleHilbertRep_star k ρ hρ
    (seminormalCentralIdempotent hn Λ) f g

/-- Distinct central Young projectors on the Hilbert shuffle have orthogonal ranges. -/
theorem orthogonalFamily_range_shuffleHilbertRep_seminormalCentralIdempotent
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric) :
    OrthogonalFamily ℝ
      (fun Λ => LinearMap.range (shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ)))
      (fun Λ => Submodule.subtypeₗᵢ _) := by
  classical
  apply OrthogonalFamily.of_pairwise
  intro Λ Μ hΛΜ
  simp only [Function.onFun, Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
  rw [(isSymmetricProjection_shuffleHilbertRep_seminormalCentralIdempotent hn hρ Λ).isSymmetric]
  simp only [← mul_apply_eq_comp, ← map_mul, seminormalCentralIdempotent_mul, ite_eq_right hΛΜ,
    map_zero, LinearMap.zero_apply, inner_zero_right]

open scoped Classical in
/-- The Young summands of a positive-real Hilbert shuffle of a seminormal simple have dimension
`f^Λ` on horizontal strips and zero otherwise. The rest carrier can be any inner-product space
linearly identified with that simple representation. -/
theorem finrank_range_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra ℝ q l →ₐ[ℝ] Module.End ℝ U}
    (hq : 0 < (q : ℝ)) (ν : l.Partition) (Λ : (k + l).Partition)
    (e : (StandardYoungTableau (ofPartition ν) → ℝ) ≃ₗ[ℝ] U)
    (he : ∀ i, e.toLinearMap ∘ₗ seminormalBlockRep (additiveContent_sq_ne_zero hq) ν (T q i) =
      ρ (T q i) ∘ₗ e.toLinearMap) :
    Module.finrank ℝ (LinearMap.range
      (shuffleHilbertRep k ρ (seminormalCentralIdempotent (additiveContent_sq_ne_zero hq) Λ))) =
      if (ofPartition Λ).InterlacedBy (ofPartition ν) then standardCount (ofPartition Λ)
      else 0 := by
  let z := seminormalCentralIdempotent (additiveContent_sq_ne_zero hq) Λ
  let e' := (LinearEquiv.piCongrRight (fun _ : ShuffleMask k l => e)).trans
    (WithLp.linearEquiv 2 ℝ (ShuffleMask k l → U)).symm
  have hinter := compLeft_comp_shuffleRep (k := k) e.toLinearMap he z
  have hcomp : shuffleHilbertRep k ρ z ∘ₗ e'.toLinearMap =
      e'.toLinearMap ∘ₗ shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero hq) ν) z := by
    apply LinearMap.ext
    intro f
    apply PiLp.ext
    intro S
    have hmask : e.toLinearMap.compLeft (ShuffleMask k l) f =
        LinearEquiv.piCongrRight (fun _ => e) f := by
      funext M
      simp [LinearMap.compLeft_apply]
    simpa [e', hmask, shuffleHilbertRep_apply] using
      (congrFun (LinearMap.congr_fun hinter f) S).symm
  rw [LinearMap.finrank_range_eq_of_comp_eq _ e' e'.surjective hcomp]
  exact finrank_range_shuffleRep_seminormalCentralIdempotent q hq ν Λ

open scoped Classical in
/-- **Orthogonal parabolic Pieri decomposition.** For a positive real parameter and a symmetric
rest representation of shape `ν`, the ranges of the Young projectors
indexed by horizontal strips over `ν` form an internal direct sum of the Hilbert shuffle.
These ranges are pairwise orthogonal and have the Pieri dimensions. -/
theorem isInternal_range_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra ℝ q l →ₐ[ℝ] Module.End ℝ U}
    (hq : 0 < (q : ℝ)) (ν : l.Partition)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric)
    (e : (StandardYoungTableau (ofPartition ν) → ℝ) ≃ₗ[ℝ] U)
    (he : ∀ i, e.toLinearMap ∘ₗ seminormalBlockRep (additiveContent_sq_ne_zero hq) ν (T q i) =
      ρ (T q i) ∘ₗ e.toLinearMap) :
    DirectSum.IsInternal (fun Λ :
      {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)} =>
        LinearMap.range (shuffleHilbertRep k ρ
          (seminormalCentralIdempotent (additiveContent_sq_ne_zero hq) Λ.val))) := by
  let : FiniteDimensional ℝ U := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  let p (Λ : (k + l).Partition) :=
    LinearMap.range (shuffleHilbertRep k ρ
      (seminormalCentralIdempotent (additiveContent_sq_ne_zero hq) Λ))
  let I := {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)}
  have ho : OrthogonalFamily ℝ (fun Λ : I => p Λ.val) (fun _ => Submodule.subtypeₗᵢ _) :=
    (orthogonalFamily_range_shuffleHilbertRep_seminormalCentralIdempotent
      (additiveContent_sq_ne_zero hq) hρ).comp Subtype.val_injective
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨ho.independent, eq_top_iff.mpr fun f _ => ?_⟩
  rw [← one_apply_eq_self (F := Module.End ℝ _) f, ← map_one (shuffleHilbertRep k ρ),
    ← sum_seminormalCentralIdempotent (additiveContent_sq_ne_zero hq), map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun Λ _ => ?_
  by_cases hΛ : (ofPartition Λ).InterlacedBy (ofPartition ν)
  · exact le_iSup (fun Λ : I => p Λ.val) ⟨Λ, hΛ⟩ (LinearMap.mem_range_self _ f)
  · have hd := finrank_range_shuffleHilbertRep_seminormalCentralIdempotent (k := k) hq ν Λ e he
    rw [ite_eq_right hΛ, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hd
    simp [hd]

open scoped Classical in
/-- The orthogonal Pieri isometry sends a shuffle vector to its projections onto the horizontal
strip summands. Each summand has the norm inherited from the orthonormal-mask space. -/
theorem exists_linearIsometryEquiv_pi_range_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra ℝ q l →ₐ[ℝ] Module.End ℝ U}
    (hq : 0 < (q : ℝ)) (ν : l.Partition)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric)
    (e : (StandardYoungTableau (ofPartition ν) → ℝ) ≃ₗ[ℝ] U)
    (he : ∀ i, e.toLinearMap ∘ₗ seminormalBlockRep (additiveContent_sq_ne_zero hq) ν (T q i) =
      ρ (T q i) ∘ₗ e.toLinearMap) :
    ∃ E : (PiLp 2 fun _ : ShuffleMask k l => U) ≃ₗᵢ[ℝ]
      (PiLp 2 fun Λ :
        {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)} =>
          LinearMap.range (shuffleHilbertRep k ρ
            (seminormalCentralIdempotent (additiveContent_sq_ne_zero hq) Λ.val))),
      ∀ f Λ, (E f Λ).val = shuffleHilbertRep k ρ
        (seminormalCentralIdempotent (additiveContent_sq_ne_zero hq) Λ.val) f := by
  let hn := additiveContent_sq_ne_zero (m := k + l) hq
  let I := {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)}
  let P (Λ : I) := shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ.val)
  have hI := isInternal_range_shuffleHilbertRep_seminormalCentralIdempotent (k := k) hq ν hρ e he
  have ho : OrthogonalFamily ℝ (fun Λ : I => LinearMap.range (P Λ))
      (fun _ => Submodule.subtypeₗᵢ _) :=
    (orthogonalFamily_range_shuffleHilbertRep_seminormalCentralIdempotent hn hρ).comp
      Subtype.val_injective
  let E := hI.isometryL2OfOrthogonalFamily ho
  refine ⟨E, fun f Λ => ?_⟩
  have hsum : f = ∑ Μ : I, (E f Μ).val := by
    conv_lhs => rw [← E.symm_apply_apply f]
    exact DirectSum.IsInternal.isometryL2OfOrthogonalFamily_symm_apply hI ho (E f)
  suffices h : P Λ f = (E f Λ).val by exact h.symm
  conv_lhs => rw [hsum]
  rw [map_sum, Finset.sum_eq_single Λ _ (by simp)]
  · obtain ⟨g, hg⟩ := (E f Λ).property
    rw [← hg]
    simp [P, ← mul_apply_eq_comp, ← map_mul]
  · intro Μ _ hΜ
    obtain ⟨g, hg⟩ := (E f Μ).property
    rw [← hg]
    have hval : Λ.val ≠ Μ.val := Subtype.val_injective.ne hΜ.symm
    simp [P, ← mul_apply_eq_comp, ← map_mul, hval]

end TauCeti.TypeAHeckeAlgebra
