/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Approximate inverses and residual bounds for continuous linear maps

An *approximate inverse* `R` of an operator `A` has a small defect `1 - R ∘L A`.
If `‖1 - R ∘L A‖ < 1`, every solution `y` of `A y = b` satisfies
`‖y - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖1 - R ∘L A‖)` for any approximate solution `x`.
No completeness or invertibility is needed for this residual bound.

The same norm bound implies invertibility of `A` if `R` is a continuous linear equivalence
and geometric series of endomorphisms of norm less than one converge on the domain.

On a finite-dimensional normed space, the norm condition also makes `A` and `R` invertible,
so the bound applies to `y = A⁻¹ b`. For arbitrary `R`, finite dimension matters. On `ℓ²` the
right shift `A` and the left shift `R` satisfy `R A = I` while `A` is not invertible.
In infinite dimensions the defect must also be small on the other side: if both `1 - R ∘ A` and
`1 - A ∘ R` have norm less than one, then `A` is invertible, with `‖A⁻¹‖` bounded by
`‖R‖ / (1 - ‖1 - R ∘ A‖)`. This is how an operator is inverted from an explicit approximate
inverse, such as the compression of the inverse of an operator that nearly commutes with an
idempotent (`ContinuousLinearMap.isInvertible_compress_self`).

A defect bounded at every vector, `‖v - T (S v)‖ ≤ η ‖v‖` with `η < 1`, already forces `S` to be
injective. Neither map needs to be continuous, and `S` only needs to be additive. With `S` a finite
sample or coefficient map on a space of functions and `T` a reconstruction, this bounds the
dimension of the space by the number of samples.

Applied to a vector `x`, the defect is controlled by a bound on `A x` alone:
`‖x - R (A x)‖ ≤ (1 + C b) ‖x‖` when `‖R‖ ≤ C` and `‖A x‖ ≤ b ‖x‖`. Gluing theorems use this
for the component `ξ - Q (D ξ)` of `ξ` along the kernel of `D`, with `Q` a right inverse of `D`.

## Main results

* `ContinuousLinearMap.norm_sub_le_of_norm_one_sub_comp_lt_one`: the residual bound for any
  solution, between seminormed spaces.
* `ContinuousLinearMap.norm_sub_apply_le_of_opNorm_le_of_norm_le`: the bound on the defect at a
  vector.
* `ContinuousLinearMap.isInvertible_of_norm_symm_comp_sub_id_lt_one` gives invertibility
  when the approximate inverse is an equivalence and the Neumann series converges;
  `TauCeti.exists_frame_apply_eq_of_norm_sub_one_lt` applies it to a family of equivalences
  `φ₀ i` perturbed by endomorphisms `T i` within `1` of the identity.
* `ContinuousLinearMap.isInvertible_of_norm_one_sub_comp_lt_one` gives invertibility when the
  approximate inverse is approximate on both sides, with
  `ContinuousLinearMap.norm_inverse_le_of_norm_one_sub_comp_lt_one` and
  `ContinuousLinearMap.norm_inverse_sub_le_of_norm_one_sub_comp_lt_one` bounding the inverse and
  its distance to the approximate inverse.
* `ContinuousLinearMap.isUnit_and_norm_inverse_sub_le`: invertibility and the residual bound
  on a finite-dimensional normed space.
* `TauCeti.injective_of_norm_sub_le_mul`: an additive map `S` with an approximate left inverse
  `T`, `‖v - T (S v)‖ ≤ η ‖v‖` with `η < 1` on the whole space, is injective.

The matrix forms are in `TauCeti.Analysis.Matrix.ApproximateInverse`.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica **19** (2010), 287–449, Theorem 10.2, p. 339.
* The residual bound is adapted from `NASC.norm_sub_le_of_norm_one_sub_comp_lt_one` in
  `NASC/VerifiedComputation.lean` of https://github.com/bjbraams/lean-NASC at commit
  `92a6dbabd2a62bc8ba107c8959ee0b90a54f70e0`.
-/

public section

namespace ContinuousLinearMap

/-- **Residual bound for an approximate inverse.** If `R ∘ A` differs from the identity by an
operator of norm less than `1`, then every solution `y` of `A y = b` lies within
`‖R (b - A x)‖ / (1 - ‖1 - R ∘ A‖)` of any `x`. No completeness or invertibility is needed. -/
theorem norm_sub_le_of_norm_one_sub_comp_lt_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A : E →L[𝕜] F) (R : F →L[𝕜] E) {b : F} {x y : E} (hy : A y = b)
    (h : ‖(1 : E →L[𝕜] E) - R ∘L A‖ < 1) :
    ‖y - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖(1 : E →L[𝕜] E) - R ∘L A‖) := by
  have hsplit : y - x = R (b - A x) + ((1 : E →L[𝕜] E) - R ∘L A) (y - x) := by
    subst b
    simp only [map_sub, sub_apply, comp_apply, one_apply_eq_self]
    abel
  have hbound := ((1 : E →L[𝕜] E) - R ∘L A).le_opNorm (y - x)
  have htri := norm_add_le (R (b - A x)) (((1 : E →L[𝕜] E) - R ∘L A) (y - x))
  rw [← hsplit] at htri
  rw [le_div_iff₀ (sub_pos.mpr h)]
  nlinarith only [htri, hbound]

/-- **The defect at a vector.** If `‖R‖ ≤ C` and `‖y‖ ≤ b ‖x‖`, then
`‖x - R y‖ ≤ (1 + C b) ‖x‖`. For `y = A x` this bounds `(1 - R ∘ A) x` through a bound on `A x`
alone; for a right inverse `R` of `A`, `x - R (A x)` is the component of `x` along the kernel of
`A`. -/
theorem norm_sub_apply_le_of_opNorm_le_of_norm_le {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (R : F →L[𝕜] E) {b C : ℝ} (hR : ‖R‖ ≤ C) {x : E} {y : F} (hy : ‖y‖ ≤ b * ‖x‖) :
    ‖x - R y‖ ≤ (1 + C * b) * ‖x‖ := by
  calc _ ≤ ‖x‖ + C * (b * ‖x‖) :=
        (norm_sub_le _ _).trans (add_le_add_right (R.le_of_opNorm_le_of_le hR hy) _)
    _ = (1 + C * b) * ‖x‖ := by ring

/-- Suppose geometric series of endomorphisms of norm less than one converge on `E`.
If `A` is a continuous linear equivalence and `A⁻¹ ∘ T` differs from the identity by an
operator of norm less than one, then `T` is invertible. The codomain needs no norm. -/
theorem isInvertible_of_norm_symm_comp_sub_id_lt_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasSummableGeomSeries (E →L[𝕜] E)]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] {A : E ≃L[𝕜] F} {T : E →L[𝕜] F}
    (h : ‖(A.symm : F →L[𝕜] E) ∘L T - .id 𝕜 E‖ < 1) : T.IsInvertible := by
  rw [← isInvertible_equiv_comp (e := A.symm), isInvertible_iff_isUnit]
  rw [← ContinuousLinearMap.one_def, norm_sub_rev] at h
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h

/-- **Two-sided approximate inverses.** Suppose geometric series of endomorphisms of norm less
than one converge on `E` and on `F`. If `R ∘ A` and `A ∘ R` both differ from the identity by
operators of norm less than one, then `A` is invertible. Neither `A` nor `R` needs to be given
as an equivalence (contrast `isInvertible_of_norm_symm_comp_sub_id_lt_one`). -/
theorem isInvertible_of_norm_one_sub_comp_lt_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [HasSummableGeomSeries (E →L[𝕜] E)]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [HasSummableGeomSeries (F →L[𝕜] F)]
    {A : E →L[𝕜] F} {R : F →L[𝕜] E} (hl : ‖(1 : E →L[𝕜] E) - R ∘L A‖ < 1)
    (hr : ‖(1 : F →L[𝕜] F) - A ∘L R‖ < 1) : A.IsInvertible := by
  obtain ⟨u, hu⟩ : IsUnit (R ∘L A) := by simpa using isUnit_one_sub_of_norm_lt_one hl
  obtain ⟨v, hv⟩ : IsUnit (A ∘L R) := by simpa using isUnit_one_sub_of_norm_lt_one hr
  -- `R v⁻¹` is a right inverse of `A`, and it is also the left inverse `u⁻¹ R`.
  have hright : A ∘L (R ∘L (↑v⁻¹ : F →L[𝕜] F)) = .id 𝕜 F := by
    rw [← comp_assoc, ← hv, ← mul_def, Units.mul_inv, one_def]
  have hleft : (↑u⁻¹ : E →L[𝕜] E) ∘L R ∘L A = .id 𝕜 E := by
    rw [← hu, ← mul_def, Units.inv_mul, one_def]
  refine IsInvertible.of_inverse hright ?_
  calc R ∘L (↑v⁻¹ : F →L[𝕜] F) ∘L A
      = ((↑u⁻¹ : E →L[𝕜] E) ∘L R ∘L A) ∘L R ∘L (↑v⁻¹ : F →L[𝕜] F) ∘L A := by
        rw [hleft, id_comp]
    _ = (↑u⁻¹ : E →L[𝕜] E) ∘L R ∘L (A ∘L R ∘L (↑v⁻¹ : F →L[𝕜] F)) ∘L A := by
        simp only [comp_assoc]
    _ = .id 𝕜 E := by rw [hright, id_comp, hleft]

/-- **The inverse of an operator with a left approximate inverse.** If `A` is invertible and
`‖1 - R ∘ A‖ < 1`, then `‖A⁻¹‖ ≤ ‖R‖ / (1 - ‖1 - R ∘ A‖)`. -/
theorem norm_inverse_le_of_norm_one_sub_comp_lt_one {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {A : E →L[𝕜] F} (hA : A.IsInvertible) (R : F →L[𝕜] E)
    (h : ‖(1 : E →L[𝕜] E) - R ∘L A‖ < 1) :
    ‖A.inverse‖ ≤ ‖R‖ / (1 - ‖(1 : E →L[𝕜] E) - R ∘L A‖) := by
  have hpos : 0 < 1 - ‖(1 : E →L[𝕜] E) - R ∘L A‖ := sub_pos.2 h
  refine opNorm_le_bound _ (div_nonneg (norm_nonneg _) hpos.le) fun b ↦ ?_
  have hb := norm_sub_le_of_norm_one_sub_comp_lt_one A R (x := 0) (hA.self_apply_inverse b) h
  rw [sub_zero, map_zero, sub_zero] at hb
  calc ‖A.inverse b‖ ≤ ‖R b‖ / (1 - ‖(1 : E →L[𝕜] E) - R ∘L A‖) := hb
    _ ≤ ‖R‖ * ‖b‖ / (1 - ‖(1 : E →L[𝕜] E) - R ∘L A‖) :=
        div_le_div_of_nonneg_right (R.le_opNorm b) hpos.le
    _ = ‖R‖ / (1 - ‖(1 : E →L[𝕜] E) - R ∘L A‖) * ‖b‖ := by ring

/-- **A left approximate inverse approximates the inverse.** If `A` is invertible and
`‖1 - R ∘ A‖ < 1`, then `R` is within `‖1 - R ∘ A‖ ‖R‖ / (1 - ‖1 - R ∘ A‖)` of `A⁻¹`, since
`A⁻¹ - R = (1 - R ∘ A) ∘ A⁻¹`. -/
theorem norm_inverse_sub_le_of_norm_one_sub_comp_lt_one {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {A : E →L[𝕜] F} (hA : A.IsInvertible)
    (R : F →L[𝕜] E) (h : ‖(1 : E →L[𝕜] E) - R ∘L A‖ < 1) :
    ‖A.inverse - R‖ ≤
      ‖(1 : E →L[𝕜] E) - R ∘L A‖ * ‖R‖ / (1 - ‖(1 : E →L[𝕜] E) - R ∘L A‖) := by
  have heq : A.inverse - R = ((1 : E →L[𝕜] E) - R ∘L A) ∘L A.inverse := by
    rw [sub_comp, one_def, id_comp, comp_assoc, hA.self_comp_inverse, comp_id]
  rw [heq, mul_div_assoc]
  exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (norm_inverse_le_of_norm_one_sub_comp_lt_one hA R h) (norm_nonneg _))

/-- **Residual bound in an induced norm.** Let `A` and `R` be continuous linear maps on a
finite-dimensional normed space with `‖1 - R A‖ < 1`. Then `A` and `R` are invertible, and for
all `b` and `x`, `‖A⁻¹ b - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖1 - R A‖)`. -/
theorem isUnit_and_norm_inverse_sub_le {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (A R : E →L[𝕜] E)
    (h : ‖1 - R * A‖ < 1) :
    IsUnit A ∧ IsUnit R ∧
      ∀ b x : E, ‖Ring.inverse A b - x‖ ≤ ‖R (b - A x)‖ / (1 - ‖1 - R * A‖) := by
  -- `R A` is injective: the residual bound for `R A` with the approximate inverse `1`.
  have hinj (v : E) (hv : (R * A) v = 0) : v = 0 := by
    have hv' := norm_sub_le_of_norm_one_sub_comp_lt_one (R * A) 1 (x := 0) hv
      (by simpa only [← mul_def, one_mul] using h)
    simpa only [sub_zero, map_zero, norm_zero, zero_div, norm_le_zero_iff] using hv'
  have hRA : IsUnit (R * A) := isUnit_of_isUnit_toLinearMap_of_finiteDimensional
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 hinj))
  -- The continuous endomorphisms form a finite-dimensional, hence Dedekind-finite, algebra.
  have := IsArtinianRing.of_finite 𝕜 (E →L[𝕜] E)
  have hA := isUnit_of_mul_isUnit_right hRA
  refine ⟨hA, isUnit_of_mul_isUnit_left hRA, fun b x ↦ ?_⟩
  refine norm_sub_le_of_norm_one_sub_comp_lt_one A R ?_ h
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A hA, one_apply_eq_self]

end ContinuousLinearMap

namespace TauCeti

/-- **A global contraction certifies injectivity.** Let `S : V → W` be additive, for instance
linear, and let `T : W → V` be any map; no continuity and no norm on `W` are assumed. If
`‖v - T (S v)‖ ≤ η ‖v‖` for every `v` in the normed group `V`, with `η < 1`, then `S` is
injective.

The bound must hold on all of `V`. With `S` a linear map to a finite-dimensional space, such as
finitely many samples or coefficients of a function, this makes `V` finite-dimensional of
dimension at most that of `W` (`FiniteDimensional.of_injective`,
`LinearMap.finrank_le_finrank_of_injective`). -/
theorem injective_of_norm_sub_le_mul {V W F : Type*} [NormedAddCommGroup V] [AddZeroClass W]
    [FunLike F V W] [AddMonoidHomClass F V W] {S : F} {T : W → V} {η : ℝ} (hη : η < 1)
    (h : ∀ v, ‖v - T (S v)‖ ≤ η * ‖v‖) : Function.Injective S := by
  have hT : T 0 = 0 := by simpa using h 0
  refine (injective_iff_map_eq_zero S).2 fun v hv ↦ norm_le_zero_iff.1 ?_
  have hv' : ‖v‖ ≤ η * ‖v‖ := by simpa [hv, hT] using h v
  nlinarith [norm_nonneg v]

/-- **Frames near a given frame.** Suppose geometric series of endomorphisms of norm less than one
converge on `G`. Let `φ₀ i : G ≃ V i` be a family of isomorphisms and let `T i` be endomorphisms
of `G` within `1` of the identity. Then the maps `φ₀ i ∘ T i` are again isomorphisms `φ i`, whose
comparison with `φ₀` is `φ₀(i)⁻¹ ∘ φ(i) = T i`. -/
theorem exists_frame_apply_eq_of_norm_sub_one_lt {𝕜 G ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [HasSummableGeomSeries (G →L[𝕜] G)]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module 𝕜 (V i)]
    [∀ i, TopologicalSpace (V i)] {φ₀ : ∀ i, G ≃L[𝕜] V i} {T : ι → G →L[𝕜] G}
    (hT : ∀ i, ‖T i - 1‖ < 1) :
    ∃ φ : ∀ i, G ≃L[𝕜] V i, (∀ i v, φ i v = φ₀ i (T i v)) ∧
      ∀ i, ((φ i).trans (φ₀ i).symm : G →L[𝕜] G) = T i := by
  have hsymm (i : ι) : ((φ₀ i).symm : V i →L[𝕜] G) ∘L ((φ₀ i : G →L[𝕜] V i) ∘L T i) = T i := by
    ext v
    simp
  choose φ hφ using fun i ↦ ContinuousLinearMap.isInvertible_of_norm_symm_comp_sub_id_lt_one
    (A := φ₀ i) (by rw [hsymm]; exact hT i)
  refine ⟨φ, fun i v ↦ by rw [← ContinuousLinearEquiv.coe_coe, hφ i]; rfl, fun i ↦ ?_⟩
  rw [← hsymm i, ← hφ i, ContinuousLinearEquiv.comp_coe]

end TauCeti
