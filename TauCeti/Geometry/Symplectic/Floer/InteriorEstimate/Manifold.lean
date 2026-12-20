/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.Chart
public import TauCeti.Geometry.Symplectic.Floer.InteriorEstimate

/-!
# The `L²` estimate of the linearized Floer operator on compact parts of a manifold domain

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, such as a closed
symplectic manifold, and let `u` solve the Floer equation

`∂_s u - X_{K_s}(u) + J(z, u) (∂_t u - X_{K_t}(u)) = 0`

for domain-dependent Floer data `(J, K_s, K_t)`, as a Floer cylinder, pair of pants or member of
one of their families does. Let `D_u` be the covariant linearization of the Floer operator at `u`
for a torsion-free connection (`TauCeti.SmoothTwoForm.floerLinearization`). This file proves the
`L²` estimate of `D_u` on compact parts of the domain whose image lies in a Darboux chart: the
manifold counterpart of the estimate of `TauCeti.Geometry.Symplectic.Floer.InteriorEstimate` on a
symplectic vector space.

The chart is a smooth partial diffeomorphism `φ` from `M` onto an open subset of a
finite-dimensional normed space `V` with a constant symplectic form `ω₀`, pulling `ω₀` back to `ω`
on its source, as a Darboux chart
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_of_symplecticForm`) does. Near the points
`u z`, the Hamiltonians are read in the chart as `K_s(z, ·) = K'_s(z, ·) ∘ φ` and
`K_t(z, ·) = K'_t(z, ·) ∘ φ`, and the endomorphisms as `dφ ∘ J(z, ·) = J'(z, φ ·) ∘ dφ`, for
functions `K'_s`, `K'_t` of `(z, y) ∈ (ℝ × ℝ) × V` that are `C²` at the points `(z, φ (u z))` and a
family `J'` of almost complex structures on `V` that is `C¹` there and compatible with `ω₀` along
`φ ∘ u`. A vector field `ξ` along `u` is read in the chart as `Ξ = dφ ξ`.

* **Compactly supported fields**
  (`exists_forall_setIntegral_norm_fderiv_sq_le_mul_setIntegral_mvfderiv_floerLinearization`, in
  the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`): for a compact set `K` of the domain
  there is `C ≥ 0` such that every vector field `ξ` along `u` whose reading `Ξ` is `C²` with support
  in `K` satisfies

  `∫_K (‖∂_s Ξ‖² + ‖∂_t Ξ‖²) ≤ C ∫_K (‖dφ (D_u ξ)‖² + ‖Ξ‖²)`.

* **Discs** (in the same namespace,
  `exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_lt_of_tsupport_subset`):
  for discs `‖w‖ ≤ a < b` inside a set `U` on which `u` solves the equation in the chart, every `ξ`
  whose reading `Ξ` is `C²` with compact support in `U` satisfies

  `∫_{‖w‖ ≤ a} (‖∂_s Ξ‖² + ‖∂_t Ξ‖² + ‖Ξ‖²) ≤ C (∫_U ‖dφ (D_u ξ)‖² + ∫_{‖w‖ ≤ b} ‖Ξ‖²)`.

The left-hand side of the first estimate is the squared `L²` norm of the first derivatives of `ξ` in
the metric of the chart, and that of the disc estimate the squared `W^{1,2}` norm of `ξ` on the
smaller disc; `‖dφ (D_u ξ)‖` is the norm of `D_u ξ` in that metric. Both estimates are read
through the chart: on its source the covariant linearization at a solution is carried by `dφ` to
the linearization of the coordinate Floer operator
(`IsNondegenerate.floerLinearization_comp_of_partialDiffeomorph_of_contDiffAt_uncurry`, in the
namespace `TauCeti.SmoothTwoForm`), to which the vector-space estimates apply. In particular the
constants `C` do not depend on the torsion-free connection, as the linearization at a solution does
not. These are the local estimates on the compact part of the domain in the semi-Fredholm estimate
of `D_u` along Floer solutions in a manifold, which bounds the `W^{1,2}` norm of a section by the
`L²` norms of `D_u ξ` and of `ξ` on a compact set; on the cylindrical ends the stationary cylinder
estimates control `ξ` as well.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications 52, 2012, Section 3.1 (the linearized operator) and Appendix B (elliptic estimates).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti.Manifold
open scoped Manifold Topology

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V}
  {J : ℝ × ℝ → ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ V] in
/-- A map `u` that is `C²` at `z` with `u z` in the source of a smooth partial diffeomorphism `φ`
reads as a `C²` map `φ ∘ u` at `z`. -/
private theorem contDiffAt_comp_of_mem_source (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {z : ℝ × ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z) (huφ : u z ∈ φ.source) :
    ContDiffAt ℝ 2 (φ ∘ u) z :=
  contMDiffAt_iff_contDiffAt.1 ((((φ.contMDiffOn (u z) huφ).contMDiffAt
    (φ.open_source.mem_nhds huφ)).of_le (by simp)).comp z hu)

open SymplecticForm in
/-- **The `L²` estimate of the linearized Floer operator on a compact part of a manifold domain.**
Let `φ` be a smooth partial diffeomorphism from `M` onto an open subset of `V` pulling `ω₀` back to
`ω` on its source, and `K ⊆ ℝ × ℝ` a compact set. Suppose that at every `z ∈ K` the map `u` is `C²`,
`u z` lies in the source of `φ`, and `u` solves the Floer equation for the data `(J, K_s, K_t)`,
which near `u z` are read in the chart as `C²` Hamiltonians `K'_s`, `K'_t` and a `C¹` family `J'`
of almost complex structures with `J'(z, φ (u z))` compatible with `ω₀`. Then there is a constant
`C ≥ 0`, independent of the connection, such that for every torsion-free connection, every vector
field `ξ` along `u` whose reading `Ξ = dφ ξ` near `K` is `C²` with support in `K` satisfies

`∫_K (‖∂_s Ξ‖² + ‖∂_t Ξ‖²) ≤ C ∫_K (‖dφ (D_u ξ)‖² + ‖Ξ‖²)`

for the covariant linearization `D_u`, with respect to an additive Haar measure. -/
theorem exists_forall_setIntegral_norm_fderiv_sq_le_mul_setIntegral_mvfderiv_floerLinearization
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {K : Set (ℝ × ℝ)} {μ : Measure (ℝ × ℝ)} [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hu : ∀ z ∈ K, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z) (huφ : ∀ z ∈ K, u z ∈ φ.source)
    (hJJ' : ∀ z ∈ K, ∀ᶠ y in 𝓝 (u z), ∀ v,
      mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v))
    (hKs : ∀ z ∈ K, Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : ∀ z ∈ K, Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hJ : ∀ z ∈ K, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u z))
    (hJ' : ∀ z ∈ K, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) (z, φ (u z)))
    (hKs' : ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry Ks') (z, φ (u z)))
    (hKt' : ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry Kt') (z, φ (u z)))
    (hc : ∀ z ∈ K, ω₀.Compatible (J' z (φ (u z))))
    (hF : ∀ z ∈ K, ω.floerOperator J Ks Kt u z = 0) :
    ∃ C, 0 ≤ C ∧ ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)),
      cov.IsTorsionFree → ∀ ⦃ξ : ∀ w, TangentSpace I (u w)⦄ ⦃Ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 Ξ →
      tsupport Ξ ⊆ K → (∀ z ∈ K, ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w) →
      ∫ z in K, (‖fderiv ℝ Ξ z stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ Ξ z stdComplexLineImag‖ ^ 2) ∂μ ≤
        C * ∫ z in K, (‖mvfderiv I φ (u z) (ω.floerLinearization cov J Ks Kt u ξ z)‖ ^ 2 +
          ‖Ξ z‖ ^ 2) ∂μ := by
  obtain ⟨C, hC, h⟩ :=
   exists_forall_setIntegral_norm_fderiv_sq_le_mul_setIntegral_floerLinearization_of_tsupport_subset
      ω₀ (u := φ ∘ u) (μ := μ) hK hJ' hKs' hKt'
      (fun z hz ↦ (contDiffAt_comp_of_mem_source φ (hu z hz) (huφ z hz)).of_le one_le_two) hc
  refine ⟨C, hC, fun cov htor ξ Ξ hΞ hΞK hξ ↦ (h hΞ hΞK).trans_eq ?_⟩
  -- On `K` the coordinate linearization of `Ξ` is the reading of `D_u ξ` in the chart.
  congr 1
  refine setIntegral_congr_fun hK.measurableSet fun z hz ↦ ?_
  rw [hω.floerLinearization_comp_of_partialDiffeomorph_of_contDiffAt_uncurry cov htor φ hform
    (J' := fun w y ↦ (J' w y).toLinearMap.toContinuousLinearMap) (hu z hz) (huφ z hz)
    hΞ.contDiffAt (hξ z hz) (hJJ' z hz) (hKs z hz) (hKt z hz) (hJ z hz)
    ((hJ' z hz).differentiableAt one_ne_zero) (hKs' z hz) (hKt' z hz) (hF z hz)]

/-- **The estimate of the linearized Floer operator on a disc of a manifold domain.** Let `φ` be a
smooth partial diffeomorphism from `M` onto an open subset of `V` pulling `ω₀` back to `ω` on its
source, and `U ⊆ ℝ × ℝ` a measurable set containing the disc `‖w‖ ≤ b`. Suppose that at every
`z ∈ U` the map `u` is `C²`, `u z` lies in the source of `φ`, and `u` solves the Floer equation for
the data `(J, K_s, K_t)`, which near `u z` are read in the chart as `C²` Hamiltonians `K'_s`, `K'_t`
and a `C¹` family `J'` of almost complex structures, with `J'(z, φ (u z))` compatible with `ω₀` on
the disc `‖w‖ ≤ b`. Let `a < b`. Then there is a constant `C ≥ 0`, independent of the connection,
such that for every torsion-free connection, every vector field `ξ` along `u` whose reading
`Ξ = dφ ξ` near `U` is `C²` with compact support in `U` satisfies

`∫_{‖w‖ ≤ a} (‖∂_s Ξ‖² + ‖∂_t Ξ‖² + ‖Ξ‖²) ≤ C (∫_U ‖dφ (D_u ξ)‖² + ∫_{‖w‖ ≤ b} ‖Ξ‖²)`

for the covariant linearization `D_u`, the discs read in real coordinates. -/
theorem exists_forall_setIntegral_le_mul_setIntegral_floerLinearization_add_of_lt_of_tsupport_subset
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hform : ∀ y ∈ φ.source, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {U : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    (hu : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 u z) (huφ : ∀ z ∈ U, u z ∈ φ.source)
    (hJJ' : ∀ z ∈ U, ∀ᶠ y in 𝓝 (u z), ∀ v,
      mvfderiv I φ y (J z y v) = J' z (φ y) (mvfderiv I φ y v))
    (hKs : ∀ z ∈ U, Ks z =ᶠ[𝓝 (u z)] Ks' z ∘ φ) (hKt : ∀ z ∈ U, Kt z =ᶠ[𝓝 (u z)] Kt' z ∘ φ)
    (hJ : ∀ z ∈ U, MDiffAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (J z x)) (u z))
    (hJ' : ∀ z ∈ U, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) (z, φ (u z)))
    (hKs' : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Ks') (z, φ (u z)))
    (hKt' : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry Kt') (z, φ (u z)))
    (hF : ∀ z ∈ U, ω.floerOperator J Ks Kt u z = 0)
    {a b : ℝ} (hbU : {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ b} ⊆ U)
    (hc : ∀ z, ‖Complex.equivRealProdCLM.symm z‖ ≤ b → ω₀.Compatible (J' z (φ (u z))))
    (hab : a < b) :
    ∃ C, 0 ≤ C ∧ ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)),
      cov.IsTorsionFree → ∀ ⦃ξ : ∀ w, TangentSpace I (u w)⦄ ⦃Ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 Ξ →
      HasCompactSupport Ξ → tsupport Ξ ⊆ U →
      (∀ z ∈ U, ∀ᶠ w in 𝓝 z, mvfderiv I φ (u w) (ξ w) = Ξ w) →
      ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ a},
          (‖fderiv ℝ Ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ Ξ z stdComplexLineImag‖ ^ 2 +
            ‖Ξ z‖ ^ 2) ≤
        C * ((∫ z in U, ‖mvfderiv I φ (u z) (ω.floerLinearization cov J Ks Kt u ξ z)‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ b}, ‖Ξ z‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ :=
    ω₀.exists_forall_setIntegral_le_mul_integral_floerLinearization_add_of_lt_of_tsupport_subset
      (u := φ ∘ u) hJ' hKs' hKt'
      (fun z hz ↦ (contDiffAt_comp_of_mem_source φ (hu z hz) (huφ z hz)).of_le one_le_two) hbU hc
      hab
  refine ⟨C, hC, fun cov htor ξ Ξ hΞ hΞc hΞU hξ ↦ (h hΞ hΞc hΞU).trans_eq ?_⟩
  set J'' : ℝ × ℝ → V → V →L[ℝ] V := fun w y ↦ (J' w y).toLinearMap.toContinuousLinearMap
  -- The coordinate linearization of `Ξ` vanishes off `U`, and on `U` it is the reading of `D_u ξ`.
  have hD : ∫ z, ‖ω₀.floerLinearization J'' Ks' Kt' (φ ∘ u) Ξ z‖ ^ 2 =
      ∫ z in U, ‖mvfderiv I φ (u z) (ω.floerLinearization cov J Ks Kt u ξ z)‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [ω₀.floerLinearization_of_notMem_tsupport J'' Ks' Kt' _ fun h ↦ hz (hΞU h),
        norm_zero, zero_pow two_ne_zero]]
    refine setIntegral_congr_fun hU fun z hz ↦ ?_
    rw [hω.floerLinearization_comp_of_partialDiffeomorph_of_contDiffAt_uncurry cov htor φ hform
      (J' := J'') (hu z hz) (huφ z hz) hΞ.contDiffAt (hξ z hz) (hJJ' z hz) (hKs z hz) (hKt z hz)
      (hJ z hz) ((hJ' z hz).differentiableAt one_ne_zero) (hKs' z hz) (hKt' z hz) (hF z hz)]
  rw [hD]

end TauCeti.SmoothTwoForm.IsNondegenerate
