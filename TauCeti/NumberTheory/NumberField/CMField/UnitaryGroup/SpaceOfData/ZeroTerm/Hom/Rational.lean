/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom

/-!
# Rational Heisenberg translations of matrix slices

For a splitting `D = (k, l, ι)` of `V` over `V₀`, the theta value of a rational matrix slice of
a datum on `Hom(V, T)` transforms by translation of its index. The action of a rational matrix
`Y` shifts the index by `Y k`. In particular the rational maps `Z (c (k | ι))ᴴ J` used in the
decay argument for theta terms preserve each such value.

The proof works directly with the defining integral of the zero term. Only lattice invariance
of the original form is needed, for any measure and any bounded form on the core.

## Attribution

The invariance for `Y k = 0` and the frame specialization come from
`New.Space.Splitting.theta_homSlice_rho_ratMap` and
`New.Space.Splitting.theta_homSlice_rho_ratMap_frame` in `src/Lib/Weil/DualPair/ThetaIntegrals.lean`
of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean). Here we compute the shift for arbitrary `Y`.
-/

public section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)

/-- A rational Heisenberg translation by `y` shifts the theta values of the rational slices by
`kᴴ J y`. The component of `y` in the span of `k` and the core commutes with the operators in
the zero-term integral and is absorbed by the lattice-invariant form `θ`. -/
theorem apply_slice_rationalVectors_dataHeisenbergRep
    (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
      (FramedHermitianSpace.standard E p).rationalVectors.range))
    {θ : W.spaceOfData s →L[ℂ] ℂ} (θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ)
    (hθ : IsLatticeInvariant V.rationalVectors θ) (ξ : p → E) (y : n → E)
    (f : W.spaceOfData s) :
    θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ)
      (W.dataHeisenbergRep s (V.rationalVectors y) f)) =
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors
        (ξ + D.lCoord *ᵥ y)) f) := by
  let z := D.k *ᵥ (D.kCoord *ᵥ y) + D.ι *ᵥ (D.ιCoord *ᵥ y)
  have hz : V.rationalVectors z =
      D.kVec ((FramedHermitianSpace.standard E p).rationalVectors (D.kCoord *ᵥ y)) +
        D.coreVec (V₀.rationalVectors (D.ιCoord *ᵥ y)) := by
    rw [kVec_rationalVectors, coreVec_rationalVectors, ← map_add]
  have hzero (u : W.spaceOfData s) :
      θ₀ (D.zeroTerm W μ θ θ₀ (W.dataHeisenbergRep s (V.rationalVectors z) u)) =
        θ₀ (D.zeroTerm W μ θ θ₀ u) := by
    by_cases h : ∃ L, D.HasZeroTermValues W μ θ θ₀ L
    · have he (v : W.spaceOfData s) := D.apply_dataHeisenbergRep_zeroTerm_of_exists W μ h v 0
      simp only [HeisenbergDatum.Representation.zero_apply, map_zero, zero_add] at he
      rw [he, he]
      refine integral_congr_ae (.of_forall fun q ↦ ?_)
      dsimp only
      rw [HeisenbergDatum.Representation.apply_apply_comm, hz, HeisenbergDatum.map_add_right,
        adelicHeisenbergDatum_kVec_kVec, adelicHeisenbergDatum_kVec_coreVec, one_mul, one_pow,
        one_smul, ← hz, dataHeisenbergRep_eq]
      exact hθ.apply_heisenbergRep _ _
    · simp [D.zeroTerm_eq_zero_of_not_exists W μ h]
  have hadd : D.l *ᵥ ξ + y = z + D.l *ᵥ (ξ + D.lCoord *ᵥ y) := by
    rw [mulVec_add, add_left_comm z, show z + D.l *ᵥ (D.lCoord *ᵥ y) = y from
      D.k_mulVec_kCoord_mulVec_add_ι_mulVec_ιCoord_mulVec_add_l_mulVec_lCoord_mulVec y]
  have hβ := (W.isSelfDualLattice_rationalVectors V).apply_eq_one
  rw [slice_apply, slice_apply, lVec_rationalVectors, lVec_rationalVectors,
    HeisenbergDatum.Representation.apply_apply, hβ, one_smul, ← map_add, hadd,
    map_add V.rationalVectors, HeisenbergDatum.Representation.apply_add_of_apply_eq_one _
      (hβ _ _), hzero]

variable (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- Translating by a rational map `Y : V → T` sends the theta value of the matrix slice at
`x_T⁻¹ ξ` to that at `x_T⁻¹ (ξ + Y k)`. In particular a map killing `k` fixes every such value. -/
theorem apply_homSlice_dataHeisenbergRep_rationalVectors (ξ : Matrix n' p E) (Y : Matrix n' n E)
    (f : W.spaceOfData (pairSigns s' s)) :
    θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
      (W.dataHeisenbergRep (pairSigns s' s) ((V.hom T).rationalVectors (vec Yᵀ)) f)) =
    θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * (ξ + Y * D.k).map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * (ξ + Y * D.k).map (algebraMap E _)) f) := by
  rw [homSlice_inv_frame_mul_map, homSlice_inv_frame_mul_map,
    (D.homSource T).apply_slice_rationalVectors_dataHeisenbergRep W μ θ₀ hθ,
    homSource_lCoord, ← vec_mul_eq_mulVec, transpose_add, transpose_mul, vec_add]

include hθ in
/-- The translations by the rational maps `Z (c (k | ι))ᴴ J` used in the decay argument for
theta terms fix the theta values of all rational matrix slices. -/
theorem apply_homSlice_dataHeisenbergRep_rationalVectors_frame (ξ : Matrix n' p E) (c : E)
    (Z : Matrix n' (p ⊕ n₀) E) (f : W.spaceOfData (pairSigns s' s)) :
    θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
      (W.dataHeisenbergRep (pairSigns s' s) ((V.hom T).rationalVectors
        (vec (Z * (c • D.k.fromCols D.ι)ᴴ * V.gram)ᵀ)) f)) =
    θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _)) f) := by
  have hk : (D.k.fromCols D.ι)ᴴ * V.gram * D.k = 0 := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul, D.gram_kk,
      D.gram_ιk, fromRows_zero]
  rw [D.apply_homSlice_dataHeisenbergRep_rationalVectors T W μ θ₀ hθ, conjTranspose_smul,
    Matrix.mul_assoc Z, Matrix.mul_assoc Z, Matrix.smul_mul, Matrix.smul_mul, hk, smul_zero,
    Matrix.mul_zero, add_zero]

end TauCeti.IsotropicSplitting
