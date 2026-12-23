/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.Continuous
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.SquareIntegrable
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman.Nonzero
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries.KType
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.InnerProductSpace.Projection.Scalar
import TauCeti.RepresentationTheory.Continuous.InvariantComplement

/-!
# Irreducibility of the holomorphic discrete series

Let `π_n` be the weight-`n` action of `SL(2, ℝ)` on the weighted Bergman space `A²_n` of the upper
half-plane (`TauCeti.holomorphicDiscreteSeries`). Every closed subspace of `A²_n` invariant under
`π_n` is `⊥` or `⊤` (`TauCeti.eq_bot_or_eq_top_of_holomorphicDiscreteSeries_mem`), so for
`n ≥ 2`, where `A²_n ≠ 0`, the representation is topologically irreducible
(`TauCeti.isTopologicallyIrreducible_holomorphicDiscreteSeriesContRepresentation`).

The proof uses the rotations `k_θ = rotation θ` fixing `i` and the reproducing kernel vector
`K_i` of the point `i` (`TauCeti.discreteSeriesKernelI`), with `⟪K_i, u⟫ = u(i)`.

* **Lowest `K`-type.** Since `j(k_θ, i) = e^{-iθ}`, the kernel vector is an eigenvector,
  `π_n(k_θ) K_i = e^{-inθ} K_i`. If `w` satisfies the same equations, then `w` has the highest
  weight `-n` of `A²_n`, so `w(z) (z + i) ^ n` is constant
  (`TauCeti.exists_representative_mul_add_I_pow_eq` in `DiscreteSeries/KType.lean`):
  `w(z) = w(i) (2 i) ^ n (z + i) ^ (-n)`
  (`TauCeti.representative_mul_add_I_pow_eq_of_forall_rotation`). So the eigenvectors are the
  multiples of `K_i`.
* **Schur's argument.** For a closed invariant subspace `V`, the orthogonal projection `P` onto
  `V` commutes with `π_n` (unitary operators preserving `V` also preserve `Vᗮ`). So `P K_i` is
  again an eigenvector, `P K_i = c K_i`, and then `⟪K_i, π_n(g) (P u - conj c u)⟫ = 0` for all `g`.
  Since `⟪K_i, π_n(g) x⟫ = j(g⁻¹, i) ^ (-n) x(g⁻¹ • i)` and `SL(2, ℝ)` is transitive on `ℍ`,
  this forces `P = conj c`, so `V = 0` or `V = A²_n`
  (`Submodule.eq_bot_or_eq_top_of_starProjection_eq_smul`).

## Main results

* `TauCeti.representative_mul_add_I_pow_eq_of_forall_rotation`: every vector `w` of `A²_n` with
  `π_n(k_θ) w = e^{-inθ} w` for all `θ` is a multiple of `(z + i) ^ (-n)`.
* `TauCeti.holomorphicDiscreteSeries_rotation_discreteSeriesKernelI`:
  `π_n(k_θ) K_i = e^{-inθ} K_i`.
* `TauCeti.eq_zero_of_forall_inner_discreteSeriesKernelI`: a vector `x` with
  `⟪K_i, π_n(g) x⟫ = 0` for all `g` is zero.
* `TauCeti.eq_bot_or_eq_top_of_holomorphicDiscreteSeries_mem`: closed invariant subspaces of
  `A²_n` are trivial.
* `TauCeti.isTopologicallyIrreducible_holomorphicDiscreteSeriesContRepresentation`: the
  `ContRepresentation` `TauCeti.holomorphicDiscreteSeriesContRepresentation n` (from
  `DiscreteSeries/Continuous.lean`) is topologically irreducible for `n ≥ 2`.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open Complex Set Matrix.SpecialLinearGroup Filter
open UpperHalfPlane (denom denom_ne_zero)
open TauCeti.UpperHalfPlane (denom_rotation_I)
open scoped InnerProductSpace ComplexConjugate MatrixGroups

namespace TauCeti

variable {n : ℕ}

/-! ### The lowest `K`-type -/

/-- **The lowest `K`-type of `π_n`.** If `π_n(k_θ) w = e^{-inθ} w` for every rotation `k_θ` about
`i`, then `w(z) (z + i) ^ n` is constant on the upper half-plane: `w` is a multiple of
`(z + i) ^ (-n)`. -/
theorem representative_mul_add_I_pow_eq_of_forall_rotation (w : discreteSeriesSpace n)
    (hw : ∀ θ : ℝ, holomorphicDiscreteSeries n (rotation θ) w = exp (-(n * θ * I)) • w)
    {z : ℂ} (hz : 0 < z.im) :
    WeightedBergmanSpace.representative w z * (z + I) ^ n =
      WeightedBergmanSpace.representative w I * (2 * I) ^ n := by
  obtain ⟨c, hc⟩ := exists_representative_mul_add_I_pow_eq (j := 0) (u := w) <|
    ContRepresentation.mem_rotationWeightSpace.2 fun θ ↦ by simpa [neg_mul] using hw θ
  rw [hc z hz, two_mul, hc I (by simp), pow_zero, pow_zero]

/-! ### The kernel vector of `i` -/

/-- A vector whose matrix coefficients against `K_i` all vanish is zero, since `SL(2, ℝ)` is
transitive on the upper half-plane. -/
theorem eq_zero_of_forall_inner_discreteSeriesKernelI {x : discreteSeriesSpace n}
    (hx : ∀ g : SL(2, ℝ), ⟪discreteSeriesKernelI n, holomorphicDiscreteSeries n g x⟫_ℂ = 0) :
    x = 0 := by
  refine WeightedBergmanSpace.ext_upperHalfPlane fun τ ↦ ?_
  rw [WeightedBergmanSpace.representative_zero (mem_upperHalfPlaneOpens.2 τ.im_pos)]
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I τ
  have h0 := hx h⁻¹
  rw [inner_discreteSeriesKernelI_holomorphicDiscreteSeries, inv_inv, hh] at h0
  have hd : denom (mapGL ℝ h) I ≠ 0 := by
    simpa using denom_ne_zero (mapGL ℝ h) UpperHalfPlane.I
  exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (pow_ne_zero n hd))

/-- `K_i` spans the lowest `K`-type: `π_n(k_θ) K_i = e^{-inθ} K_i`. -/
theorem holomorphicDiscreteSeries_rotation_discreteSeriesKernelI (θ : ℝ) :
    holomorphicDiscreteSeries n (rotation θ) (discreteSeriesKernelI n) =
      exp (-(n * θ * I)) • discreteSeriesKernelI n := by
  refine ext_inner_right ℂ fun u ↦ ?_
  have hsymm : (holomorphicDiscreteSeries n (rotation θ)).symm =
      holomorphicDiscreteSeries n (rotation θ)⁻¹ := by
    rw [map_inv, LinearIsometryEquiv.inv_def]
  have hconj : conj (-(n * θ * I) : ℂ) = -(n * -(θ * I)) := by
    simp only [map_neg, map_mul, map_natCast, conj_ofReal, conj_I]
    ring
  have hexp : (exp (-(θ * I)) ^ n)⁻¹ = conj (exp (-(n * θ * I))) := by
    rw [← exp_conj, hconj, ← exp_natCast_mul, exp_neg]
  rw [LinearIsometryEquiv.inner_map_eq_flip, hsymm, inner_smul_left (E := discreteSeriesSpace n),
    inner_discreteSeriesKernelI_holomorphicDiscreteSeries, inv_inv, UpperHalfPlane.rotation_smul_I,
    denom_rotation_I, inner_discreteSeriesKernelI, hexp, UpperHalfPlane.coe_I]

/-! ### Irreducibility -/

/-- The orthogonal projection onto a closed invariant subspace commutes with `π_n`, by
`ContRepresentation.IsUnitary.starProjection_apply_comm`. -/
private theorem starProjection_holomorphicDiscreteSeries (V : Submodule ℂ (discreteSeriesSpace n))
    [V.HasOrthogonalProjection]
    (hinv : ∀ g : SL(2, ℝ), ∀ v ∈ V, holomorphicDiscreteSeries n g v ∈ V) (g : SL(2, ℝ))
    (x : discreteSeriesSpace n) :
    V.starProjection (holomorphicDiscreteSeries n g x) =
      holomorphicDiscreteSeries n g (V.starProjection x) := by
  simpa using
    isUnitary_holomorphicDiscreteSeriesContRepresentation.starProjection_apply_comm (W := V)
      (fun g v hv ↦ by simpa using hinv g v hv) g x

/-- If the orthogonal projection `P` onto a closed invariant subspace maps `K_i` to `c K_i`, then
`P` is the scalar `conj c`. -/
private theorem starProjection_eq_smul_of_discreteSeriesKernelI
    (V : Submodule ℂ (discreteSeriesSpace n)) [V.HasOrthogonalProjection]
    (hinv : ∀ g : SL(2, ℝ), ∀ v ∈ V, holomorphicDiscreteSeries n g v ∈ V) {c : ℂ}
    (hc : V.starProjection (discreteSeriesKernelI n) = c • discreteSeriesKernelI n)
    (u : discreteSeriesSpace n) :
    V.starProjection u = conj c • u := by
  refine sub_eq_zero.1 (eq_zero_of_forall_inner_discreteSeriesKernelI fun g ↦ ?_)
  rw [map_sub, map_smul, inner_sub_right, inner_smul_right (E := discreteSeriesSpace n),
    ← starProjection_holomorphicDiscreteSeries V hinv,
    ← Submodule.inner_starProjection_left_eq_right, hc,
    inner_smul_left (E := discreteSeriesSpace n), sub_self]

/-- The orthogonal projection onto a closed invariant subspace maps `K_i` to a multiple of `K_i`,
by the lowest `K`-type. -/
private theorem exists_starProjection_discreteSeriesKernelI_eq_smul
    (V : Submodule ℂ (discreteSeriesSpace n)) [V.HasOrthogonalProjection]
    (hinv : ∀ g : SL(2, ℝ), ∀ v ∈ V, holomorphicDiscreteSeries n g v ∈ V)
    (hK : discreteSeriesKernelI n ≠ 0) :
    ∃ c : ℂ, V.starProjection (discreteSeriesKernelI n) = c • discreteSeriesKernelI n := by
  -- both vectors have weight `-n`, and `K_i` spans the vectors of this weight
  have hker : discreteSeriesKernelI n ∈
      (holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace (-(n + 2 * (0 : ℕ))) :=
    ContRepresentation.mem_rotationWeightSpace.2 fun θ ↦ by
      simpa [neg_mul] using holomorphicDiscreteSeries_rotation_discreteSeriesKernelI (n := n) θ
  have hproj : V.starProjection (discreteSeriesKernelI n) ∈
      (holomorphicDiscreteSeriesContRepresentation n).rotationWeightSpace (-(n + 2 * (0 : ℕ))) :=
    ContRepresentation.mem_rotationWeightSpace.2 fun θ ↦ by
      rw [holomorphicDiscreteSeriesContRepresentation_apply,
        ← starProjection_holomorphicDiscreteSeries V hinv,
        ← holomorphicDiscreteSeriesContRepresentation_apply,
        ContRepresentation.mem_rotationWeightSpace.1 hker θ, map_smul]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (rotationWeightSpace_holomorphicDiscreteSeries_le_span_singleton hker hK hproj)
  exact ⟨c, hc.symm⟩

/-- **Irreducibility of the holomorphic discrete series.** Every closed subspace of `A²_n`
invariant under the weight-`n` action `π_n` of `SL(2, ℝ)` is `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_of_holomorphicDiscreteSeries_mem
    (V : Submodule ℂ (discreteSeriesSpace n))
    (hV : IsClosed (V : Set (discreteSeriesSpace n)))
    (hinv : ∀ g : SL(2, ℝ), ∀ v ∈ V, holomorphicDiscreteSeries n g v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have : CompleteSpace V := hV.completeSpace_coe
  by_cases hK : discreteSeriesKernelI n = 0
  · -- then every vector vanishes
    left
    refine (Submodule.eq_bot_iff V).2 fun x _ ↦
      eq_zero_of_forall_inner_discreteSeriesKernelI fun g ↦ ?_
    rw [hK, inner_zero_left]
  obtain ⟨c, hc⟩ := exists_starProjection_discreteSeriesKernelI_eq_smul V hinv hK
  exact Submodule.eq_bot_or_eq_top_of_starProjection_eq_smul
    (starProjection_eq_smul_of_discreteSeriesKernelI V hinv hc)

/-- **The holomorphic discrete series is topologically irreducible** for `n ≥ 2`. -/
theorem isTopologicallyIrreducible_holomorphicDiscreteSeriesContRepresentation (hn : 2 ≤ n) :
    (holomorphicDiscreteSeriesContRepresentation n).IsTopologicallyIrreducible := by
  rw [ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant]
  refine ⟨Submodule.nontrivial_iff_ne_bot.2
    (weightedBergmanSpace_upperHalfPlaneWeightedMeasure_natCast_sub_two_ne_bot ℂ hn),
    fun V hV hinv ↦ eq_bot_or_eq_top_of_holomorphicDiscreteSeries_mem V hV
      fun g v hv ↦ ?_⟩
  simpa using hinv g v hv

end TauCeti
