/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlbertAlgebra.Compact.CayleyPlane
public import TauCeti.Analysis.AlbertAlgebra.AutomorphismGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Cayley plane is compact

The Cayley plane `𝕆P² = TauCeti.CompactAlbertAlgebra.cayleyPlane ℝ` is the set of idempotents of
trace one in the compact Albert algebra `J = CompactAlbertAlgebra ℝ`, the 27-dimensional Euclidean
space of Hermitian `3 × 3` matrices over the real octonions with the trace form
`⟪A, B⟫ = T(A ∘ B)` as inner product. An idempotent `A` has `‖A‖² = T(A ∘ A) = T(A)`, so every
point of `𝕆P²` lies on the unit sphere of `J`. The Cayley plane is cut out of `J` by the
continuous equations `A ∘ A = A` and `T(A) = 1`, so it is a closed subset of the unit sphere, and
hence compact.

The automorphism group `F₄ = TauCeti.automorphismGroup ℝ J` is a compact topological group acting
continuously on `J` by isometries (`TauCeti/Analysis/AlbertAlgebra/AutomorphismGroup.lean`), so it
also acts continuously and by isometries on `𝕆P²`. For transitivity over any real closed field,
see `TauCeti/Algebra/AlbertAlgebra/Compact/Transitivity.lean`.

## Main results

* `TauCeti.CompactAlbertAlgebra.norm_eq_one_of_mem_cayleyPlane` and
  `TauCeti.CompactAlbertAlgebra.cayleyPlane_subset_sphere`: the Cayley plane lies on the unit
  sphere.
* `TauCeti.CompactAlbertAlgebra.isClosed_cayleyPlane` and
  `TauCeti.CompactAlbertAlgebra.isCompact_cayleyPlane`: **the Cayley plane is compact**, with the
  corresponding `CompactSpace` instance.
* The `IsIsometricSMul` and `ContinuousSMul` instances: `F₄` acts continuously and by isometries
  on `𝕆P²`.

## References

* J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), 145–205, §4.2: `𝕆P²` as the
  trace-one projections in `h₃(𝕆)`, with `F₄` as its group of symmetries.
* H. Freudenthal, *Oktaven, Ausnahmegruppen und Oktavengeometrie*, Geom. Dedicata **19** (1985),
  7–63.
-/

public section

open Metric

namespace TauCeti

namespace CompactAlbertAlgebra

/-! ### Compactness of the Cayley plane -/

/-- **A point of the Cayley plane has norm one**: `‖A‖² = T(A ∘ A) = T(A) = 1`. -/
theorem norm_eq_one_of_mem_cayleyPlane {A : CompactAlbertAlgebra ℝ} (hA : A ∈ cayleyPlane ℝ) :
    ‖A‖ = 1 := by
  have h := norm_sq_eq_trace_of_isIdempotentElem (isIdempotentElem_of_mem_cayleyPlane hA)
  rw [trace_eq_one_of_mem_cayleyPlane hA, pow_eq_one_iff_of_nonneg (norm_nonneg A) two_ne_zero] at h
  exact h

/-- **The Cayley plane lies on the unit sphere** of the compact Albert algebra. -/
theorem cayleyPlane_subset_sphere : cayleyPlane ℝ ⊆ sphere (0 : CompactAlbertAlgebra ℝ) 1 :=
  fun _ hA => mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_mem_cayleyPlane hA)

/-- **The Cayley plane is closed**: it is cut out by the continuous equations `A ∘ A = A` and
`T(A) = 1`. -/
theorem isClosed_cayleyPlane : IsClosed (cayleyPlane ℝ) := by
  have : cayleyPlane ℝ = {A | A * A = A} ∩ {A | trace A = 1} := Set.ext fun _ => mem_cayleyPlane
  rw [this]
  exact (isClosed_eq (continuous_id.mul continuous_id) continuous_id).inter
    (isClosed_eq (contDiff_trace (n := 0)).continuous continuous_const)

/-- **The Cayley plane is compact**: it is a closed subset of the unit sphere of the
finite-dimensional space `CompactAlbertAlgebra ℝ`. -/
theorem isCompact_cayleyPlane : IsCompact (cayleyPlane ℝ) :=
  (isCompact_sphere 0 1).of_isClosed_subset isClosed_cayleyPlane cayleyPlane_subset_sphere

/-- The Cayley plane, with the subspace topology, is a compact space. -/
instance : CompactSpace (cayleyPlane ℝ) :=
  isCompact_iff_compactSpace.mp isCompact_cayleyPlane

/-! ### The action of `F₄` -/

/-- **`F₄` acts on the Cayley plane by isometries.** -/
instance : IsIsometricSMul (automorphismGroup ℝ (CompactAlbertAlgebra ℝ)) (cayleyPlane ℝ) :=
  ⟨fun g => Isometry.of_dist_eq fun A B => by
    rw [Subtype.dist_eq, Subtype.dist_eq, coe_smul_cayleyPlane, coe_smul_cayleyPlane]
    exact dist_smul g (A : CompactAlbertAlgebra ℝ) B⟩

/-- **`F₄` acts continuously on the Cayley plane.** -/
instance : ContinuousSMul (automorphismGroup ℝ (CompactAlbertAlgebra ℝ)) (cayleyPlane ℝ) :=
  ⟨continuous_induced_rng.mpr <| by
    simp_rw [Function.comp_def, coe_smul_cayleyPlane]
    exact continuous_smul.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩

end CompactAlbertAlgebra

end TauCeti
