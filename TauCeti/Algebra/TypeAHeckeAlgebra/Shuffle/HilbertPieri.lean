/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.InnerProduct
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Pieri
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.HilbertDecomposition
import TauCeti.LinearAlgebra.LinearMap.Range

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
    (shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ)).IsSymmetricProjection :=
  isSymmetricProjection_rep_seminormalCentralIdempotent hn
    (isSymmetric_shuffleHilbertRep_T k ρ (IsSelfAdjoint.star_eq Fact.out) hρ) Λ

/-- Distinct central Young projectors on the Hilbert shuffle have orthogonal ranges. -/
theorem orthogonalFamily_range_shuffleHilbertRep_seminormalCentralIdempotent
    [Fact (IsSelfAdjoint (q : 𝕜))]
    (hn : ∀ d : ℕ, 0 < d → d ≤ k + l → additiveContent ((q : 𝕜) ^ 2) d ≠ 0)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric) :
    OrthogonalFamily 𝕜
      (fun Λ => LinearMap.range (shuffleHilbertRep k ρ (seminormalCentralIdempotent hn Λ)))
      (fun _ => Submodule.subtypeₗᵢ _) :=
  orthogonalFamily_range_rep_seminormalCentralIdempotent hn
    (isSymmetric_shuffleHilbertRep_T k ρ (IsSelfAdjoint.star_eq Fact.out) hρ)

/-- At the image of a positive real parameter, the additive contents in the
seminormal splitting criterion are nonzero. -/
theorem additiveContent_sq_ne_zero_of_pos_real {r : ℝˣ}
    (hq : 0 < (r : ℝ)) (h : algebraMap ℝ 𝕜 r = q) {n : ℕ} :
    ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : 𝕜) ^ 2) d ≠ 0 := by
  intro d hd hdn
  simpa only [map_additiveContent, map_pow, h] using
    (map_ne_zero (algebraMap ℝ 𝕜)).mpr (additiveContent_sq_ne_zero hq d hd hdn)

open scoped Classical in
/-- The Young summands of a positive-real Hilbert shuffle of a seminormal simple have dimension
`f^Λ` on horizontal strips and zero otherwise. The rest carrier can be any inner-product space
linearly identified with that simple representation over `𝕜`, where the parameter is the image
of a positive real unit `r`. -/
theorem finrank_range_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra 𝕜 q l →ₐ[𝕜] Module.End 𝕜 U}
    {r : ℝˣ} (hq : 0 < (r : ℝ)) (h : algebraMap ℝ 𝕜 r = q)
    (ν : l.Partition) (Λ : (k + l).Partition)
    (e : (StandardYoungTableau (ofPartition ν) → 𝕜) ≃ₗ[𝕜] U)
    (he : ∀ i, e.toLinearMap ∘ₗ
      seminormalBlockRep (additiveContent_sq_ne_zero_of_pos_real hq h) ν (T q i) =
        ρ (T q i) ∘ₗ e.toLinearMap) :
    Module.finrank 𝕜 (LinearMap.range
      (shuffleHilbertRep k ρ
        (seminormalCentralIdempotent (additiveContent_sq_ne_zero_of_pos_real hq h) Λ))) =
      if (ofPartition Λ).InterlacedBy (ofPartition ν) then standardCount (ofPartition Λ)
      else 0 := by
  let z := seminormalCentralIdempotent (additiveContent_sq_ne_zero_of_pos_real hq h) Λ
  let e' := (LinearEquiv.piCongrRight (fun _ : ShuffleMask k l => e)).trans
    (WithLp.linearEquiv 2 𝕜 (ShuffleMask k l → U)).symm
  have hinter := compLeft_comp_shuffleRep (k := k) e.toLinearMap he z
  have hcomp : shuffleHilbertRep k ρ z ∘ₗ e'.toLinearMap =
      e'.toLinearMap ∘ₗ shuffleRep k
        (seminormalBlockRep (additiveContent_sq_ne_zero_of_pos_real hq h) ν) z := by
    have hact (g : ShuffleMask k l → U) :
        shuffleHilbertRep k ρ z (WithLp.toLp 2 g) = WithLp.toLp 2 (shuffleRep k ρ z g) := by
      exact PiLp.ext fun S => shuffleHilbertRep_apply k ρ z (WithLp.toLp 2 g) S
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e',
      LinearEquiv.trans_apply, WithLp.coe_symm_linearEquiv, hact]
    -- The pointwise equivalence acts by compLeft on the underlying functions.
    exact congrArg (WithLp.toLp 2) (LinearMap.congr_fun hinter f).symm
  rw [LinearMap.finrank_range_eq_of_comp_eq _ e' e'.surjective hcomp]
  rw [finrank_range_shuffleRep_seminormalCentralIdempotent_map h ν Λ
    (additiveContent_sq_ne_zero hq)]
  exact finrank_range_shuffleRep_seminormalCentralIdempotent r hq ν Λ

open scoped Classical in
private theorem shuffleHilbertRep_seminormalCentralIdempotent_eq_zero_of_not_interlacedBy
    {ρ : TypeAHeckeAlgebra 𝕜 q l →ₐ[𝕜] Module.End 𝕜 U}
    {r : ℝˣ} (hq : 0 < (r : ℝ)) (h : algebraMap ℝ 𝕜 r = q)
    (ν : l.Partition)
    (e : (StandardYoungTableau (ofPartition ν) → 𝕜) ≃ₗ[𝕜] U)
    (he : ∀ i, e.toLinearMap ∘ₗ
      seminormalBlockRep (additiveContent_sq_ne_zero_of_pos_real hq h) ν (T q i) =
        ρ (T q i) ∘ₗ e.toLinearMap) (Λ : (k + l).Partition)
    (hΛ : ¬ (ofPartition Λ).InterlacedBy (ofPartition ν)) :
    shuffleHilbertRep k ρ
      (seminormalCentralIdempotent (additiveContent_sq_ne_zero_of_pos_real hq h) Λ) = 0 := by
  let : FiniteDimensional 𝕜 U := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have hd := finrank_range_shuffleHilbertRep_seminormalCentralIdempotent hq h ν Λ e he
  rw [ite_eq_right hΛ, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hd
  exact hd

open scoped Classical in
/-- The horizontal-strip Young ranges form an internal direct sum of the Hilbert shuffle.
Orthogonality and dimensions are given separately by
`orthogonalFamily_range_shuffleHilbertRep_seminormalCentralIdempotent` and
`finrank_range_shuffleHilbertRep_seminormalCentralIdempotent`. -/
theorem isInternal_range_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra 𝕜 q l →ₐ[𝕜] Module.End 𝕜 U}
    {r : ℝˣ} (hq : 0 < (r : ℝ)) (h : algebraMap ℝ 𝕜 r = q)
    (ν : l.Partition)
    (e : (StandardYoungTableau (ofPartition ν) → 𝕜) ≃ₗ[𝕜] U)
    (he : ∀ i, e.toLinearMap ∘ₗ
      seminormalBlockRep (additiveContent_sq_ne_zero_of_pos_real hq h) ν (T q i) =
        ρ (T q i) ∘ₗ e.toLinearMap) :
    DirectSum.IsInternal (fun Λ :
      {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)} =>
        LinearMap.range (shuffleHilbertRep k ρ
          (seminormalCentralIdempotent (additiveContent_sq_ne_zero_of_pos_real hq h) Λ.val))) :=
  isInternal_range_rep_seminormalCentralIdempotent
    (additiveContent_sq_ne_zero_of_pos_real hq h) (shuffleHilbertRep k ρ) _
    (shuffleHilbertRep_seminormalCentralIdempotent_eq_zero_of_not_interlacedBy hq h ν e he)

open scoped Classical in
/-- The orthogonal Pieri isometry sends a shuffle vector to its projections onto the horizontal
strip summands. Each summand has the norm inherited from the orthonormal-mask space. -/
theorem exists_linearIsometryEquiv_piLp_range_shuffleHilbertRep_seminormalCentralIdempotent
    {ρ : TypeAHeckeAlgebra 𝕜 q l →ₐ[𝕜] Module.End 𝕜 U}
    {r : ℝˣ} (hq : 0 < (r : ℝ)) (h : algebraMap ℝ 𝕜 r = q)
    (ν : l.Partition)
    (hρ : ∀ i, (ρ (T q i)).IsSymmetric)
    (e : (StandardYoungTableau (ofPartition ν) → 𝕜) ≃ₗ[𝕜] U)
    (he : ∀ i, e.toLinearMap ∘ₗ
      seminormalBlockRep (additiveContent_sq_ne_zero_of_pos_real hq h) ν (T q i) =
        ρ (T q i) ∘ₗ e.toLinearMap) :
    ∃ E : (PiLp 2 fun _ : ShuffleMask k l => U) ≃ₗᵢ[𝕜]
      (PiLp 2 fun Λ :
        {Λ : (k + l).Partition // (ofPartition Λ).InterlacedBy (ofPartition ν)} =>
          LinearMap.range (shuffleHilbertRep k ρ
            (seminormalCentralIdempotent (additiveContent_sq_ne_zero_of_pos_real hq h) Λ.val))),
      ∀ f Λ, (E f Λ).val = shuffleHilbertRep k ρ
        (seminormalCentralIdempotent (additiveContent_sq_ne_zero_of_pos_real hq h) Λ.val) f := by
  let : Fact (IsSelfAdjoint (q : 𝕜)) := ⟨by
    rw [← h]
    exact IsSelfAdjoint.algebraMap 𝕜 (IsSelfAdjoint.all _)⟩
  exact exists_linearIsometryEquiv_piLp_range_rep_seminormalCentralIdempotent
    (additiveContent_sq_ne_zero_of_pos_real hq h)
    (isSymmetric_shuffleHilbertRep_T k ρ (IsSelfAdjoint.star_eq Fact.out) hρ) _
    (shuffleHilbertRep_seminormalCentralIdempotent_eq_zero_of_not_interlacedBy hq h ν e he)

end TauCeti.TypeAHeckeAlgebra
