/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.CompletionBound
import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Completion

/-!
# Lower bounds for nearly spanning families in twisted lattices

A nearly spanning independent family can be completed to a basis using short auxiliary
vectors. The bound on the missing dimension limits the cost of their lengths and denominators.
A height bound on the ratio of lift determinants then gives a lower bound for the original
family's logarithmic squared covolume plus twice its index.

The comparison follows `New.Data.integral_forms_long`, and the completion budget comes from
`New.Data.mul_completion_cost_le`, both in `grh/src/New/Determinant/Twist/LongForms.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

namespace TauCeti.TwistedLattice

open Module PrimePadicIso Set
open scoped ComplexOrder

/-- Let `d` be the complex dimension of `V`. Suppose an independent family misses at most
`4 / b²` of this dimension and the auxiliary vectors span modulo the family. Their conjugated
squared lengths are at most `exp (2 * x₁² * b²)`. For each embedding `ι`, scaling by `γ ι`
makes them integral under the chosen lift at both `ι` and `ι.conj`. The family of inverse
squared scaling norms has height at most `b`. The distinguished and chosen lifts are
injective, and the family of ratios of the distinguished squared norm determinant to the
chosen squared norm determinant has height at most `d * (b + E - H)`.

If the per-dimension completion cost `(4 / b²) * (2 * x₁² * b² + b)` is at most `b` and
`0 ≤ b ≤ E`, the original family's covolume budget plus twice its index budget is at least
`d * (H - 3 * E)`. In the theta-lift application, `H` is the main amount and `E` is
`f * a * (log b)^4`. -/
theorem covolume_add_two_mul_index_ge_of_near_spanning {T C V I : Type*} [One T] [Fintype C]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Fintype I] [DecidableEq I] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) {y : I → V} (hy : LinearIndependent ℂ y)
    {c δ b x₁ E H : ℝ} (hb : 0 ≤ b) (hcost : 4 / b ^ 2 * (2 * x₁ ^ 2 * b ^ 2 + b) ≤ b)
    (hE : b ≤ E) (hnear : (1 - 4 / b ^ 2) * (finrank ℂ V : ℝ) ≤ Fintype.card I)
    (hc : L.CovolumeLE y c) (hindex : IndexLe L.integralVectors y δ)
    (t : PrimePadicIso → T) (ht : ∀ ι, L.allowed (t ι) ι.primeIndex)
    (γ : PrimePadicIso → ℂˣ) (href : Function.Injective (L.lift 1))
    (hinj : ∀ ι, Function.Injective (L.lift (t ι)))
    {A : Set V} (hspan : Submodule.span ℂ (range y ∪ A) = ⊤)
    (hconj : ∀ v ∈ A, ∀ ι,
      L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι.conj (by simpa using ht ι))
    (hint : ∀ v ∈ A, ∀ ι, L.lift (t ι) ((γ ι : ℂ) • v) ∈ L.integral (t ι) ι (ht ι))
    (hshort : ∀ v ∈ A, ∀ σ : ℂ ≃+* ℂ, L.normSqAt σ v ≤ Real.exp (2 * x₁ ^ 2 * b ^ 2))
    (hdenom : HeightLe (fun ι ↦ ((‖(γ ι : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) b)
    (hratio : HeightLe (fun ι ↦ (((L.lift 1).normDet ^ 2 / (L.lift (t ι)).normDet ^ 2 : ℝ) : ℂ))
      (finrank ℂ V * (b + E - H))) :
    finrank ℂ V * (H - 3 * E) ≤ c + 2 * δ := by
  classical
  let k := finrank ℂ V - Fintype.card I
  obtain ⟨e, he, hA, -⟩ := hy.exists_basis_completion_of_covolumeLE
    (h := 2 * x₁ ^ 2 * b ^ 2) hspan
    (fun v i ↦ L.coord (L.lift 1 v) i) L.posDef_gram.posSemidef
    (by
      convert L.covolumeLE_iff.mp hc using 1
      ext i j
      simp only [Matrix.of_apply, liftCoordMatrix_apply])
    (fun v hv σ ↦ by
      rw [← Complex.re_eq_norm.mpr (L.posDef_gram.posSemidef.dotProduct_mulVec_nonneg _)]
      simpa only [L.normSqAt_def, Function.comp_def] using hshort v hv σ)
  have hleft : e ∘ Sum.inl = y := funext he
  have hprod := CovolumeLE.add_two_mul_index_nonneg (hleft.symm ▸ hc) (hleft.symm ▸ hindex)
    t ht γ href hinj (fun ι j ↦ hconj _ (hA j) ι) (fun ι j ↦ hint _ (hA j) ι)
    (fun σ j ↦ hshort _ (hA j) σ) hdenom hratio
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hprod
  have hd : (finrank ℂ V : ℝ) = Fintype.card I + k := by
    rw [← Fintype.card_fin k, ← Nat.cast_add, ← Fintype.card_sum, ← finrank_eq_card_basis e]
  have hmissing : (k : ℝ) ≤ 4 / b ^ 2 * finrank ℂ V := by
    linarith only [hnear, hd]
  have hbudget : (k : ℝ) * (2 * x₁ ^ 2 * b ^ 2 + b) ≤ finrank ℂ V * E := calc
    _ ≤ (4 / b ^ 2 * finrank ℂ V) * (2 * x₁ ^ 2 * b ^ 2 + b) :=
      mul_le_mul_of_nonneg_right hmissing (by positivity)
    _ = (4 / b ^ 2 * (2 * x₁ ^ 2 * b ^ 2 + b)) * finrank ℂ V := by ring
    _ ≤ E * finrank ℂ V := mul_le_mul_of_nonneg_right (hcost.trans hE) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _
  nlinarith only [hprod, hbudget,
    mul_nonneg (Nat.cast_nonneg (finrank ℂ V)) (sub_nonneg.mpr hE)]

end TauCeti.TwistedLattice
