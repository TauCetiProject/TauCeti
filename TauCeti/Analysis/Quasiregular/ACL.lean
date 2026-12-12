/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ACL.OfWeakDeriv
public import TauCeti.Analysis.Quasiregular.Euclidean

/-!
# Quasiregular maps are the `ACLⁿ` maps of Martio, Rickman and Väisälä

Let `Ω ⊆ ℝⁿ` be open, with `ℝⁿ = EuclideanSpace ℝ (Fin n)`, and let `K` be real. Martio, Rickman
and Väisälä define a `K`-quasiregular map (with outer dilatation at most `K`) to be a map that is
`ACLⁿ` on `Ω` (`TauCeti.IsACLpOn`) with `‖f'(x)‖ⁿ ≤ K det f'(x)` for almost every `x ∈ Ω`, where
`f'` is the formal derivative (`TauCeti.formalDeriv`), the matrix of partial derivatives. This
file proves that for `K ≥ 1` this is exactly the Sobolev definition `TauCeti.IsQuasiregularOn`,
which asks for a weak derivative `Du` with `‖Du‖ⁿ` locally integrable and
`‖Du(x)‖ⁿ ≤ K det Du(x)` almost everywhere.

## Main statements

* `TauCeti.IsQuasiregularOn.isACLpOn`: a quasiregular map is `ACLⁿ`.
* `TauCeti.IsQuasiregularOn.ae_norm_formalDeriv_pow_le_mul_det`: a `K`-quasiregular map satisfies
  the distortion inequality for its formal derivative.
* `TauCeti.IsACLpOn.isQuasiregularOn`: conversely, for `K ≥ 1` an `ACLⁿ` map satisfying the
  distortion inequality for its formal derivative is `K`-quasiregular.
* `TauCeti.isQuasiregularOn_iff_isACLpOn`: the two definitions agree.

The hypothesis `1 ≤ K` of the converse is needed: for `n ≥ 1` a constant map is `ACLⁿ` with
`‖f'‖ⁿ = 0 ≤ 0 · det f'`, but no map is `0`-quasiregular. The proof rests on the identification of
continuous Sobolev maps with `ACL^p` maps: a weak derivative of a continuous map agrees almost
everywhere with its formal derivative (`TauCeti.HasWeakFDerivOn.ae_eq_formalDeriv`), and the
formal derivative of an `ACL^p` map, `1 ≤ p`, is a weak derivative
(`TauCeti.IsACLpOn.hasWeakFDerivOn_formalDeriv`). In dimension `0` the exponent `n` is `0`, outside
the range of the latter, and there the formal derivative is `0`.

## References

* O. Martio, S. Rickman, J. Väisälä, *Definitions for quasiregular mappings*, Ann. Acad. Sci.
  Fenn. Ser. A I 448 (1969), Definition 2.20 and (2.21).
* S. Rickman, *Quasiregular Mappings*, Ergebnisse der Mathematik und ihrer Grenzgebiete 26,
  Springer, 1993, Chapter I.
-/

public section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {K : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- **Quasiregular maps are `ACLⁿ`.** A quasiregular map of an open set `Ω ⊆ ℝⁿ` is `ACLⁿ` on
`Ω`: it is absolutely continuous on almost every coordinate segment of every closed box in `Ω`,
and its formal derivative lies in `Lⁿ` on every compact subset of `Ω`. -/
theorem IsQuasiregularOn.isACLpOn (hf : IsQuasiregularOn K Ω f) : IsACLpOn f n Ω := by
  obtain ⟨Du, hDu⟩ := hf.exists_hasWeakFDerivOn
  have hint := hf.locallyIntegrableOn_norm_pow hDu
  simp only [finrank_euclideanSpace_fin] at hint
  refine hDu.isACLpOn hf.continuousOn fun L hLΩ hL ↦ ?_
  have hm : AEStronglyMeasurable Du (volume.restrict L) :=
    (hDu.locallyIntegrableOn_deriv.integrableOn_compact_subset hLΩ hL).aestronglyMeasurable
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.2 hL.measure_lt_top.ne
    exact_mod_cast memLp_zero_iff.2 ⟨hm, measure_lt_top _ _⟩
  refine (integrable_norm_rpow_iff hm (by simpa using hn) (by simp)).1 ?_
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using
    (hint.integrableOn_compact_subset hLΩ hL).integrable

/-- **The distortion inequality for the formal derivative.** A `K`-quasiregular map `f` of an
open set `Ω ⊆ ℝⁿ` satisfies `‖f'(x)‖ⁿ ≤ K det f'(x)` for almost every `x ∈ Ω`, where `f'` is its
formal derivative, the matrix of its partial derivatives. -/
theorem IsQuasiregularOn.ae_norm_formalDeriv_pow_le_mul_det (hf : IsQuasiregularOn K Ω f) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖formalDeriv f x‖ ^ n ≤
        K * LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
  obtain ⟨Du, hDu⟩ := hf.exists_hasWeakFDerivOn
  filter_upwards [hf.ae_norm_pow_le_mul_det hDu, hDu.ae_eq_formalDeriv hf.continuousOn]
    with x hx hD
  rwa [finrank_euclideanSpace_fin, hD] at hx

/-- **`ACLⁿ` maps with bounded distortion are quasiregular.** For `1 ≤ K`, a map `f` that is
`ACLⁿ` on an open set `Ω ⊆ ℝⁿ` and whose formal derivative satisfies `‖f'(x)‖ⁿ ≤ K det f'(x)` for
almost every `x ∈ Ω` is `K`-quasiregular on `Ω`. -/
theorem IsACLpOn.isQuasiregularOn (hK : 1 ≤ K) (hf : IsACLpOn f n Ω)
    (hle : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖formalDeriv f x‖ ^ n ≤
        K * LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _)) :
    IsQuasiregularOn K Ω f := by
  have hDu : HasWeakFDerivOn volume Ω f (formalDeriv f) := by
    rcases eq_or_ne n 0 with rfl | hn
    · -- In dimension `0` the formal derivative is `0`, so it is locally integrable.
      have h0 : formalDeriv f = 0 := Subsingleton.elim _ _
      exact hf.isACLOn.hasWeakFDerivOn_formalDeriv (by rw [h0]; exact locallyIntegrableOn_const 0)
    · exact hf.hasWeakFDerivOn_formalDeriv (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
  refine (isQuasiregularOn_iff hDu).2 ⟨hK, hf.isACLOn.continuousOn, ?_, ?_⟩
  · simp only [finrank_euclideanSpace_fin]
    refine (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun L hLΩ hL ↦ ?_
    have : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.2 hL.measure_ne_top
    exact (hf.memLp_formalDeriv L hLΩ hL).integrable_norm_pow'
  · simpa only [finrank_euclideanSpace_fin] using hle

/-- **Agreement with Martio, Rickman and Väisälä.** A map `f` of an open set `Ω ⊆ ℝⁿ` is
`K`-quasiregular on `Ω` exactly when `1 ≤ K`, `f` is `ACLⁿ` on `Ω`, and its formal derivative `f'`
satisfies `‖f'(x)‖ⁿ ≤ K det f'(x)` for almost every `x ∈ Ω`. For `K ≥ 1` the right-hand side is the
analytic definition of a quasiregular map with outer dilatation at most `K` in Martio, Rickman and
Väisälä. -/
theorem isQuasiregularOn_iff_isACLpOn :
    IsQuasiregularOn K Ω f ↔ 1 ≤ K ∧ IsACLpOn f n Ω ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖formalDeriv f x‖ ^ n ≤
          K * LinearMap.det (formalDeriv f x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) :=
  ⟨fun hf ↦ ⟨hf.one_le, hf.isACLpOn, hf.ae_norm_formalDeriv_pow_le_mul_det⟩,
    fun ⟨hK, hf, hle⟩ ↦ hf.isQuasiregularOn hK hle⟩

end TauCeti
