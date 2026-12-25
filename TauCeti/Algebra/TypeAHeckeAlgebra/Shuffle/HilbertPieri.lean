/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.InnerProduct
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Pieri
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Star
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.Algebra.DirectSum.Component

/-!
# Orthogonal Pieri decomposition on the Hilbert shuffle

The central Young idempotents of a split Hecke algebra with a self-adjoint parameter act by
symmetric operators on the orthonormal-mask shuffle of a representation with symmetric generators.
Their ranges give an orthogonal decomposition with the inner products inherited from that carrier.

For a rest module realizing a seminormal simple, the positive-real Pieri dimensions identify
the nonzero ranges with the horizontal strips: each such range has dimension `f^Λ`.

## References

* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988), 349–383,
  Section 2.
-/

public section

open YoungDiagram
open scoped InnerProductSpace

namespace TauCeti.TypeAHeckeAlgebra

variable {𝕜 : Type*} [RCLike 𝕜] {q : 𝕜ˣ} {k l : ℕ}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  {ρ : TypeAHeckeAlgebra 𝕜 q l →ₐ[𝕜] Module.End 𝕜 U}

/-- On a Hilbert shuffle with symmetric rest generators, a central Young idempotent acts
as the orthogonal projection onto its range. -/
theorem isSymmetricProjection_shuffleHilbertRep_seminormalCentralIdempotent
    [Fact (IsSelfAdjoint (q : 𝕜))]
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric) (Λ : (k + l).Partition) :
    (shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ)).IsSymmetricProjection := by
  classical
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, seminormalCentralIdempotent_mul, ite_eq_left rfl]
  intro f g
  simpa only [star_seminormalCentralIdempotent] using inner_shuffleHilbertRep_star k ρ hρ
    (seminormalCentralIdempotent hn Λ) f g

/-- Distinct central Young projectors on the Hilbert shuffle have orthogonal ranges. -/
theorem orthogonalFamily_range_shuffleHilbertRep_seminormalCentralIdempotent
    [Fact (IsSelfAdjoint (q : 𝕜))]
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric) :
    OrthogonalFamily 𝕜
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
linearly identified with that simple representation over `𝕜`, where the parameter is the image
of a positive real unit `r`. The witness `hn` specifies the Young projectors and may be obtained
by transporting `additiveContent_sq_ne_zero hq` along `h`. -/
theorem finrank_range_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra 𝕜 q l →ₐ[𝕜] Module.End 𝕜 U}
    {r : ℝˣ} (hq : 0 < (r : ℝ)) (h : algebraMap ℝ 𝕜 r = q)
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (ν : l.Partition) (Λ : (k + l).Partition)
    (e : (StandardYoungTableau (ofPartition ν) → 𝕜) ≃ₗ[𝕜] U)
    (he : ∀ i, e.toLinearMap ∘ₗ
      seminormalBlockRep (fun d hd hdl => hn d hd (hdl.trans (Nat.le_add_left l k))) ν (T q i) =
        ρ (T q i) ∘ₗ e.toLinearMap) :
    Module.finrank 𝕜 (LinearMap.range
      (shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ))) =
      if (ofPartition Λ).InterlacedBy (ofPartition ν) then standardCount (ofPartition Λ)
      else 0 := by
  let z := seminormalCentralIdempotent hn Λ
  let e' := (LinearEquiv.piCongrRight (fun _ : ShuffleMask k l => e)).trans
    (WithLp.linearEquiv 2 𝕜 (ShuffleMask k l → U)).symm
  have hinter := compLeft_comp_shuffleRep (k := k) e.toLinearMap he z
  have hcomp : shuffleHilbertRep k ρ z ∘ₗ e'.toLinearMap =
      e'.toLinearMap ∘ₗ shuffleRep k
        (seminormalBlockRep (fun d hd hdl => hn d hd (hdl.trans (Nat.le_add_left l k))) ν) z := by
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
  rw [finrank_range_shuffleRep_seminormalCentralIdempotent_map h ν Λ
    (additiveContent_sq_ne_zero hq)]
  exact finrank_range_shuffleRep_seminormalCentralIdempotent r hq ν Λ

open scoped Classical in
private theorem sum_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra 𝕜 q l →ₐ[𝕜] Module.End 𝕜 U}
    {r : ℝˣ} (hq : 0 < (r : ℝ)) (h : algebraMap ℝ 𝕜 r = q)
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (ν : l.Partition)
    (e : (StandardYoungTableau (ofPartition ν) → 𝕜) ≃ₗ[𝕜] U)
    (he : ∀ i, e.toLinearMap ∘ₗ
      seminormalBlockRep (fun d hd hdl => hn d hd (hdl.trans (Nat.le_add_left l k))) ν (T q i) =
        ρ (T q i) ∘ₗ e.toLinearMap) (f : PiLp 2 fun _ : ShuffleMask k l => U) :
    ∑ Λ : {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)},
      shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ.val) f = f := by
  classical
  let : FiniteDimensional 𝕜 U := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have hzero (Λ : (k + l).Partition) (hΛ : ¬ (ofPartition Λ).InterlacedBy (ofPartition ν)) :
      shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ) = 0 := by
    have hd := finrank_range_shuffleHilbertRep_seminormalCentralIdempotent hq h hn ν Λ e he
    rw [ite_eq_right hΛ, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hd
    exact hd
  calc
    _ = ∑ Λ : (k + l).Partition,
        shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ) f := by
      have hc : ∑ Λ : {Λ : (k + l).Partition //
          ¬ (ofPartition Λ).InterlacedBy (ofPartition ν)},
          shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ.val) f = 0 := by
        apply Finset.sum_eq_zero
        intro Λ _
        rw [hzero Λ.val Λ.property, LinearMap.zero_apply]
      have hs := Fintype.sum_subtype_add_sum_subtype
        (fun Λ : (k + l).Partition => (ofPartition Λ).InterlacedBy (ofPartition ν))
        (fun Λ => shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ) f)
      simpa only [hc, add_zero] using hs
    _ = f := by
      rw [← LinearMap.sum_apply, ← map_sum, sum_seminormalCentralIdempotent, map_one,
        one_apply_eq_self]

open scoped Classical in
/-- The horizontal-strip Young ranges form an internal direct sum of the Hilbert shuffle.
Orthogonality and dimensions are given separately by
`orthogonalFamily_range_shuffleHilbertRep_seminormalCentralIdempotent` and
`finrank_range_shuffleHilbertRep_seminormalCentralIdempotent`. -/
theorem isInternal_range_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra 𝕜 q l →ₐ[𝕜] Module.End 𝕜 U}
    {r : ℝˣ} (hq : 0 < (r : ℝ)) (h : algebraMap ℝ 𝕜 r = q)
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (ν : l.Partition)
    (e : (StandardYoungTableau (ofPartition ν) → 𝕜) ≃ₗ[𝕜] U)
    (he : ∀ i, e.toLinearMap ∘ₗ
      seminormalBlockRep (fun d hd hdl => hn d hd (hdl.trans (Nat.le_add_left l k))) ν (T q i) =
        ρ (T q i) ∘ₗ e.toLinearMap) :
    DirectSum.IsInternal (fun Λ :
      {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)} =>
        LinearMap.range (shuffleHilbertRep k ρ
          (seminormalCentralIdempotent hn Λ.val))) := by
  classical
  apply TauCeti.DirectSum.isInternal_range_of_sum_eq Finset.univ
  · intro Λ f
    simp [← mul_apply_eq_comp, ← map_mul]
  · intro Λ Μ hΛΜ f
    have hval : Λ.val ≠ Μ.val := Subtype.val_injective.ne hΛΜ
    simp [← mul_apply_eq_comp, ← map_mul, seminormalCentralIdempotent_mul, hval]
  · intro f
    simpa using sum_shuffleHilbertRep_seminormalCentralIdempotent hq h hn ν e he f

open scoped Classical in
/-- The orthogonal Pieri isometry sends a shuffle vector to its projections onto the horizontal
strip summands. Each summand has the norm inherited from the orthonormal-mask space. -/
theorem exists_linearIsometryEquiv_pi_range_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra 𝕜 q l →ₐ[𝕜] Module.End 𝕜 U}
    {r : ℝˣ} (hq : 0 < (r : ℝ)) (h : algebraMap ℝ 𝕜 r = q)
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (ν : l.Partition)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric)
    (e : (StandardYoungTableau (ofPartition ν) → 𝕜) ≃ₗ[𝕜] U)
    (he : ∀ i, e.toLinearMap ∘ₗ
      seminormalBlockRep (fun d hd hdl => hn d hd (hdl.trans (Nat.le_add_left l k))) ν (T q i) =
        ρ (T q i) ∘ₗ e.toLinearMap) :
    ∃ E : (PiLp 2 fun _ : ShuffleMask k l => U) ≃ₗᵢ[𝕜]
      (PiLp 2 fun Λ :
        {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)} =>
          LinearMap.range (shuffleHilbertRep k ρ
            (seminormalCentralIdempotent hn Λ.val))),
      ∀ f Λ, (E f Λ).val = shuffleHilbertRep k ρ
        (seminormalCentralIdempotent hn Λ.val) f := by
  let : Fact (IsSelfAdjoint (q : 𝕜)) := ⟨by
    rw [← h]
    exact IsSelfAdjoint.algebraMap 𝕜 (IsSelfAdjoint.all _)⟩
  let I := {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)}
  let P (Λ : I) := shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ.val)
  have hI := isInternal_range_shuffleHilbertRep_seminormalCentralIdempotent (k := k) hq h hn ν e he
  have ho : OrthogonalFamily 𝕜 (fun Λ : I => LinearMap.range (P Λ))
      (fun _ => Submodule.subtypeₗᵢ _) :=
    (orthogonalFamily_range_shuffleHilbertRep_seminormalCentralIdempotent hn hρ).comp
      Subtype.val_injective
  let E := hI.isometryL2OfOrthogonalFamily ho
  have hcoord (f) : E f = WithLp.toLp 2 (fun Λ =>
      ⟨P Λ f, LinearMap.mem_range_self _ f⟩) := by
    apply E.symm.injective
    rw [E.symm_apply_apply,
      DirectSum.IsInternal.isometryL2OfOrthogonalFamily_symm_apply]
    exact (sum_shuffleHilbertRep_seminormalCentralIdempotent hq h hn ν e he f).symm
  exact ⟨E, fun f Λ => by rw [hcoord]⟩

end TauCeti.TypeAHeckeAlgebra
