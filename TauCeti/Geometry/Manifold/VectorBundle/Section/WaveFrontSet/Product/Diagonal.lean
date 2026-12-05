/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ScalarTensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# The product of distributions on a manifold as a pullback along the diagonal

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, and let `S` and `T` be scalar distributions on `M` with no opposite covectors: if
`(x, ξ) ∈ WF(S)` then `(x, -ξ) ∉ WF(T)`. Their product `S T`
(`TauCeti.BundleDistribution.product`) is the pullback of their tensor product `S ⊗ T`
(`TauCeti.BundleDistribution.tensorProduct`), a scalar distribution on `M × M`, along the diagonal
`Δ : x ↦ (x, x)` (`TauCeti.diagonalWithLp`):

`S T = Δ^* (S ⊗ T)`

(`TauCeti.BundleDistribution.pullback_diagonalWithLp_tensorProduct_eq_product`). This is how
Hörmander defines the product of distributions (Hörmander I, Theorem 8.2.10), here on a manifold.
The product `S T` was defined chart by chart from Euclidean products of readings, so the theorem
says that this definition agrees with Hörmander's.

The pullback exists because `S ⊗ T` satisfies Hörmander's pullback condition along `Δ`
(`TauCeti.BundleDistribution.NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero`): no covector
`ζ` of `WF(S ⊗ T)` at `(x, x)` satisfies `ζ ∘ D Δ(x) = 0`. Read in the preferred chart at `(x, x)`,
which is the product of the preferred charts `c_x` at `x`
(`TauCeti.scalarDensityChart_prodWithLp_eqOnSource`), such a covector would be a covector of the
wave front set of the Euclidean tensor product of the readings of `S` and `T` at `c_x x` killed by
the transposed derivative of the diagonal `y ↦ (y, y)` of `E`, since the coordinate expression of
`Δ` is that diagonal and the transposed derivative of a coordinate expression transports readings
of covectors (`TauCeti.BundleDistribution.adjoint_fderiv_toDual_symm_comp_mfderiv_symm_chart`). The
Euclidean criterion `Distribution.adjoint_fderiv_diagonal_apply_ne_zero` excludes this.

The identity itself is read in the preferred chart `c_x` at each `x`. The reading of `Δ^* (S ⊗ T)`
is the Euclidean pullback, along the diagonal of `E`, of the reading of `S ⊗ T` at `(x, x)`, scaled
by `c_E / c_W` (`TauCeti.BundleDistribution.restrictCLM_chartReading_pullback_of_le`), where
`μ_X = c_X • volume` for the Haar measure `μ_X` of `Module.finBasis ℝ X` and
`W = WithLp 2 (E × E)`. The reading of `S ⊗ T` is the Euclidean tensor product `S_x ⊗ T_x` of the
readings scaled by `c_W / c_E²` (`TauCeti.BundleDistribution.chartReading_tensorProduct`), and the
Euclidean pullback of `S_x ⊗ T_x` along the diagonal is `S_x T_x`
(`Distribution.pullback_diagonal_transportCLM_tensorProduct_eq_product`). This gives
`c_E⁻¹ S_x T_x`, the reading of `S T` (`TauCeti.BundleDistribution.chartReading_product`).

## Main declarations

* `TauCeti.BundleDistribution.NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero`: the
  tensor product of distributions with no opposite covectors can be pulled back along the
  diagonal.
* `TauCeti.BundleDistribution.pullback_diagonalWithLp_tensorProduct_eq_product`: the product is the
  pullback of the tensor product along the diagonal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions as a pullback of their tensor
  product) and §8.2 after Theorem 8.2.4 (wave front sets and operations on manifolds).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 6.1.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace WithLp InnerProductSpace OpenPartialHomeomorph Distribution
  MeasureTheory
open scoped Manifold ContDiff Distributions

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace BundleDistribution

variable [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E]
  {S T : BundleDistribution I M ℝ (Trivial M ℝ)}

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] in
/-- The coordinate expression `c_{(x, x)} ∘ Δ ∘ c_x⁻¹` of the diagonal in the preferred charts is
the diagonal `y ↦ (y, y)` of the model on the target of `c_x`. -/
private theorem eqOn_scalarDensityChart_comp_diagonalWithLp (x : M) :
    EqOn (scalarDensityChart (I.prodWithLp I) (x, x) ∘ diagonalWithLp I M ∘
      (scalarDensityChart I x).symm) (fun y : E ↦ toLp 2 (y, y))
      (scalarDensityChart I x).target := fun y hy ↦ by
  simp [(scalarDensityChart I x).right_inv hy]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Euclidean diagonal criterion for the tensor product of the readings of `S` and `T` at `x`:
no covector of its wave front set over a diagonal point `(y, y)` is killed by the transposed
derivative of the diagonal of the model. -/
private theorem adjoint_fderiv_diagonal_apply_ne_zero_chartReading (h : NoOppositeCovectors S T)
    (x : M) :
    ∀ y ∈ (⟨(scalarDensityChart I x).target, (scalarDensityChart I x).open_target⟩ : Opens E),
      ∀ η, (toLp 2 (y, y), η) ∈ (transportCLM (prodContinuousLinearEquiv 2 ℝ E E)
        (Ω' := ⟨(scalarDensityChart (I.prodWithLp I) (x, x)).target,
          (scalarDensityChart (I.prodWithLp I) (x, x)).open_target⟩)
        (mapsTo_scalarDensityChart_prodWithLp_target (I := I) (J := I) (x, x))
        ((S.chartReading (x, x).1).tensorProduct (T.chartReading (x, x).2)
          (Opens.coe_prod _ _).subset)).waveFrontSet →
      (fderiv ℝ (fun y : E ↦ toLp 2 (y, y)) y).adjoint η ≠ 0 :=
  adjoint_fderiv_diagonal_apply_ne_zero (Opens.coe_prod _ _)
    (W := ⟨(scalarDensityChart (I.prodWithLp I) (x, x)).target,
      (scalarDensityChart (I.prodWithLp I) (x, x)).open_target⟩)
    (mapsTo_scalarDensityChart_prodWithLp_target (x, x))
    (fun z ↦ noOppositeCovectorsOn_chartReading h x z)

/-- **The tensor product can be pulled back along the diagonal.** If `S` and `T` have no opposite
covectors, then no covector `ζ` of the wave front set of `S ⊗ T` at a point `(x, x)` of the diagonal
satisfies `ζ ∘ D Δ(x) = 0`: the wave front set of `S ⊗ T` misses the normal set of the diagonal
`Δ`. -/
theorem NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero (h : NoOppositeCovectors S T) :
    ∀ p ∈ BundleTest.waveFrontSet (I.prodWithLp I) (S.tensorProduct T), ∀ x,
      diagonalWithLp I M x = p.proj →
        p.snd ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x ≠ 0 := by
  rintro ⟨q, ζ⟩ hp x rfl hζ
  obtain ⟨hζ0, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  have hx : x ∈ (scalarDensityChart I x).source := mem_baseSetChart_source _ x
  have hΔx : diagonalWithLp I M x ∈ (scalarDensityChart (I.prodWithLp I) (x, x)).source :=
    diagonalWithLp_apply (I := I) x ▸ mem_baseSetChart_source _ _
  rw [isMicrolocallySmoothAt_iff_chartReading _ (x, x) hΔx, chartReading_tensorProduct] at hns
  -- The covector `ζ`, read in the preferred chart at `(x, x)`, is nonzero.
  have hv := mt
    ((scalarDensityChart (I.prodWithLp I) (x, x)).toDual_symm_comp_mfderiv_symm_eq_zero_iff
      (contMDiffOn_baseSetChart _ _) (contMDiffOn_baseSetChart_symm _ _) hΔx).1 hζ0
  -- So it lies in the wave front set of the tensor product of the readings of `S` and `T` at `x`,
  -- and the Euclidean criterion says that it is not killed by the transposed derivative of the
  -- diagonal of the model.
  have hE := adjoint_fderiv_diagonal_apply_ne_zero_chartReading h x _
    (mem_baseSetChart_source _ x |> (scalarDensityChart I x).map_source) _
    (Distribution.mem_waveFrontSet_iff.2
      ⟨by simpa using (scalarDensityChart (I.prodWithLp I) (x, x)).map_source hΔx, hv,
        fun hX ↦ hns (by simpa using hX.real_smul _)⟩)
  -- But the transposed derivative of the coordinate expression of the diagonal sends the reading
  -- of `ζ` to the reading of `ζ ∘ D Δ(x) = 0`, and that coordinate expression is the diagonal of
  -- the model near `c x`.
  have hκ := adjoint_fderiv_toDual_symm_comp_mfderiv_symm_chart (f := diagonalWithLp I M) hx hΔx ζ
  -- `D c⁻¹` takes values in the tangent spaces at `c⁻¹ (c x)`, so `ContinuousLinearMap.zero_comp`
  -- does not apply after rewriting with `hζ`; the composite vanishes at every vector.
  have hκ0 : (toDual ℝ E).symm ((ζ ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x) ∘L
      mfderiv 𝓘(ℝ, E) I (scalarDensityChart I x).symm (scalarDensityChart I x x)) = 0 := by
    rw [LinearIsometryEquiv.map_eq_zero_iff]
    ext v
    exact congrArg (fun L ↦ L (mfderiv 𝓘(ℝ, E) I (scalarDensityChart I x).symm
      (scalarDensityChart I x x) v)) hζ
  rw [hκ0] at hκ
  have hfd : fderiv ℝ (scalarDensityChart (I.prodWithLp I) (x, x) ∘ diagonalWithLp I M ∘
      (scalarDensityChart I x).symm) (scalarDensityChart I x x) =
      fderiv ℝ (fun y : E ↦ toLp 2 (y, y)) (scalarDensityChart I x x) :=
    (Filter.eventuallyEq_of_mem
      ((scalarDensityChart I x).open_target.mem_nhds ((scalarDensityChart I x).map_source hx))
      (eqOn_scalarDensityChart_comp_diagonalWithLp x)).fderiv_eq
  exact hE (by rw [← hfd]; exact hκ)

/-- **The product is the pullback of the tensor product along the diagonal** (Hörmander I,
Theorem 8.2.10). If the scalar distributions `S` and `T` on `M` have no opposite covectors, then
`S ⊗ T` has a pullback along the diagonal `Δ : M → M × M`
(`TauCeti.BundleDistribution.NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero`), and

`Δ^* (S ⊗ T) = S T`. -/
theorem pullback_diagonalWithLp_tensorProduct_eq_product (h : NoOppositeCovectors S T) :
    (S.tensorProduct T).pullback (diagonalWithLp I M)
        h.comp_mfderiv_diagonalWithLp_ne_zero = S.product T h := by
  refine (eq_product_iff h).2 fun x ↦ ?_
  have hW : (⟨(scalarDensityChart I x).target, (scalarDensityChart I x).open_target⟩ : Opens E) ≤
      (diagonalWithLp I M).chartPreimage (scalarDensityChart I x)
        (scalarDensityChart (I.prodWithLp I) (diagonalWithLp I M x)) := fun y hy ↦ by
    refine (diagonalWithLp I M).mem_chartPreimage.2 ⟨hy, ?_⟩
    rw [diagonalWithLp_apply, diagonalWithLp_apply,
      (scalarDensityChart_prodWithLp_eqOnSource (x, x)).source_eq, prodWithLp_source]
    exact ⟨(scalarDensityChart I x).map_target hy, (scalarDensityChart I x).map_target hy⟩
  have hΔ : MapsTo (fun y : E ↦ toLp 2 (y, y)) (scalarDensityChart I x).target
      (scalarDensityChart (I.prodWithLp I) (x, x)).target := fun y hy ↦ by
    rw [scalarDensityChart_prodWithLp_target]
    exact ⟨hy, hy⟩
  have hread := restrictCLM_chartReading_pullback_of_le h.comp_mfderiv_diagonalWithLp_ne_zero x hW
  -- Read the chart at `diagonalWithLp I M x` as the chart at `(x, x)`.
  generalize hq : diagonalWithLp I M x = q at hW hread
  obtain rfl : q = (x, x) := hq.symm.trans (diagonalWithLp_apply x)
  rw [Distribution.restrictCLM_self] at hread
  rw [hread]
  have hX := chartReading_tensorProduct S T (x, x)
  rw [← Complex.coe_smul (E := 𝓓'(_, ℂ))] at hX
  have hEuc := adjoint_fderiv_diagonal_apply_ne_zero_chartReading h x
  have hR : ∀ y ∈ (⟨(scalarDensityChart I x).target, (scalarDensityChart I x).open_target⟩ :
      Opens E), ∀ η, (toLp 2 (y, y), η) ∈ ((S.tensorProduct T).chartReading (x, x)).waveFrontSet →
      (fderiv ℝ (fun y : E ↦ toLp 2 (y, y)) y).adjoint η ≠ 0 := fun y hy η hη ↦
    hEuc y hy η (waveFrontSet_smul_subset _ _ (hX ▸ hη))
  -- Along the coordinate expression of the diagonal, which is the diagonal of the model, the
  -- pullback of the reading of `S ⊗ T` is the scaled Euclidean product of the readings. The chain
  -- is assembled with `Eq.trans`, since the rewrites under the hypotheses of the pullbacks would
  -- not typecheck.
  refine (congrArg (_ • ·) ((Distribution.pullback_congr (contDiff_toLp_diag ℝ E).contDiffOn hΔ
    (eqOn_scalarDensityChart_comp_diagonalWithLp x).symm hR).trans
    ((Distribution.pullback_congr_left hX
      (hT := fun y hy η hη ↦ hEuc y hy η (waveFrontSet_smul_subset _ _ hη))).trans
    ((Distribution.pullback_smul (contDiff_toLp_diag ℝ E).contDiffOn hΔ _ hEuc).trans
      (congrArg _ (pullback_diagonal_transportCLM_tensorProduct_eq_product (Opens.coe_prod _ _)
        _ (fun z ↦ noOppositeCovectorsOn_chartReading h x z) hΔ)))))).trans ?_
  -- The constants: `c_E / c_W * (c_W / (c_E * c_E)) = c_E⁻¹`.
  have hE := Measure.coe_addHaarScalarFactor_ne_zero (Module.finBasis ℝ E).addHaar volume
  have hW := Measure.coe_addHaarScalarFactor_ne_zero
    (Module.finBasis ℝ (WithLp 2 (E × E))).addHaar volume
  rw [Complex.coe_smul (E := 𝓓'(_, ℂ)), smul_smul, tensorProductScale_def]
  congr 1
  field_simp

end BundleDistribution

end TauCeti
