/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Linearization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.BandChart
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Quadratic

/-!
# The quadratic estimate for Floer pairs of pants

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `ρ` be the
cylindrical weight, let `K` be a perturbation which is `H_q(t) dt` far out on every end `q`, and let
`J(z, x)` be almost complex structures which far out on every end depend only on `t` and `x`. Let
`v` be a solution of the Floer equation `(du - X_K)^{0,1} = 0` in a compact set `B`, with bounded
derivative in the cylindrical metric, and `D_v` its linearized operator. This file proves that there
are `δ > 0` and `A` such that for every other solution `w` in `B`, of any energy and with any
actions at the ends, and `ξ = w - v`,

`‖D_v ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖` at every `z ∈ S` with `‖ξ(z)‖ ≤ δ`

(`TauCeti.SymplecticForm.exists_pos_forall_mem_floerPairsOfPants_norm_floerLinearization_le`). For
solutions `w` that converge to `v` uniformly on `S`, it gives the hypothesis on the error under
which regular rigid solutions are isolated in `W^{1,2}`
(`TauCeti.SymplecticForm.eventually_eq_and_eqOn_of_injective_floerConformalSobolevOperator_coprod`,
over a one-point space of parameters).

The constants are uniform over the noncompact surface `S`. On the compact core this is the quadratic
estimate on compact sets. On an end, the maps read in the end chart solve the Floer equation of data
that do not depend on `s`, so the estimate there only involves the compact set `[0, 1] × B` of pairs
`(t, x)`; and the end chart is conformal, with scale comparable to `ρ^(-1/2)`, so the estimate is
the one above when it is read on `S`. No bound on `J` or `K` outside `B` is needed.

## Main results

* `TauCeti.SymplecticForm.exists_pos_forall_notMem_truncation_norm_floerLinearization_le`: the
  quadratic estimate on the ends, uniform over the solutions for all data with these ends.
* `TauCeti.SymplecticForm.exists_pos_forall_mem_floerPairsOfPants_norm_floerLinearization_le`: the
  quadratic estimate.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Proposition 3.5.3, on the quadratic estimate.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Floer equation on surfaces with cylindrical ends.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **The linearized operator in an end chart.** Let `ζ` lie at height at least `T₀` and `2`, let
`v` solve the Floer equation at `φ'_r(ζ)`, and let `ξ` be differentiable there. Then the linearized
operator of the end datum along `v ∘ φ'_r` sends `ξ ∘ φ'_r` to `a D_v ξ - b J D_v ξ` at `ζ`, for
`(a, b) = dφ'_r(ζ)(1, 0)`. -/
private theorem floerLinearization_comp_positiveEndChart_eq_sub {r : Puncture}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H r t))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2) {v ξ : ℝ × ℝ → V}
    {ζ : ℝ × ℝ} (hζ : max T₀ 2 ≤ ζ.1) (hv : DifferentiableAt ℝ v (positiveEndChart r ζ))
    (hξ : DifferentiableAt ℝ ξ (positiveEndChart r ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart r ζ) (v (positiveEndChart r ζ)))
      (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v (positiveEndChart r ζ) :
          ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerLinearization (fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ ↦ positiveEndHamiltonian H r ζ.2) (v ∘ positiveEndChart r)
        (ξ ∘ positiveEndChart r) ζ =
      (fderiv ℝ (positiveEndChart r) ζ stdComplexLineReal).1 •
          ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ξ
            (positiveEndChart r ζ) -
        (fderiv ℝ (positiveEndChart r) ζ stdComplexLineReal).2 •
          Je ζ.2 (v (positiveEndChart r ζ))
            (ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v ξ
              (positiveEndChart r ζ)) := by
  have hJζ := hJeq ζ ((le_max_left _ _).trans hζ)
  have hKz : K (Complex.equivRealProdCLM.symm (positiveEndChart r ζ)) =
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm (positiveEndChart r ζ)) :=
    eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm hKH
      (by rwa [fst_positiveEndCoord_positiveEndChart])
  have hD := ω.floerLinearization_comp_positiveEndChart hH hHs (J := J)
    ((le_max_right _ _).trans hζ) hv hξ (by
      rw [ω.perturbedFDeriv_congr v (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
        (by simp only [hKz]) (by simp only [hKz])]
      exact hfl)
  rwa [ω.floerLinearization_congr_data
      (J' := fun ζ y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
      (Ks' := fun _ _ ↦ 0) (Kt' := fun ζ ↦ positiveEndHamiltonian H r ζ.2) _ _
      (by simp only [hJζ]) rfl rfl,
    ω.floerLinearization_congr_data v ξ
      (J' := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (Ks' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) rfl
      (by simp only [hKz]) (by simp only [hKz]), hJζ] at hD

/-- **The quadratic estimate on an end.** Let `(K_c, J_c)` be data indexed by a set of `c`, with the
same end `r`: beyond `T₀` every `K_c` is equal to `H_r(t) dt` there, and the structures `J_c(z, x)`
read in the positive end chart `φ'_r` are `J_r(t, x)`. Beyond the heights `T₀` and `2` of the end
`r`, and for the angular coordinate in `[0, 1]`, the error of the linearized operator at a solution
`v` for `(K_{c₀}, J_{c₀})` with bounded derivative in the cylindrical metric is quadratic, uniformly
along the end and over all solutions `w` for all the data `(K_c, J_c)`, whatever their energy and
actions. This is
`TauCeti.SymplecticForm.exists_pos_forall_norm_le_mul_norm_mul_norm_jet_of_floerOperator_eq_zero`
for the end chart. -/
private theorem exists_pos_forall_positiveEndChart_norm_floerLinearization_le {Q : Type*}
    {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V} {r : Puncture}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K c w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ContDiff ℝ 3 (uncurry (H r))) (hB : IsCompact B)
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (positiveEndChart r ζ) = Je ζ.2)
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {E : ℝ} {a : Puncture → ℝ} {c₀ : Q} {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerPairsOfPants (K c₀) (J c₀) H B E a) {C : ℝ}
    (hC : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) :
    ∃ δ > 0, ∃ A ≥ 0, ∀ c E' b, ∀ w ∈ ω.floerPairsOfPants (K c) (J c) H B E' b,
      ∀ ζ : ℝ × ℝ, max T₀ 2 ≤ ζ.1 → ζ.2 ∈ Icc 0 1 → ‖(w - v) (positiveEndChart r ζ)‖ ≤ δ →
        ‖ω.floerLinearization (fun z y ↦ (J c₀ z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v (w - v)
          (positiveEndChart r ζ)‖ ≤ A * ‖(w - v) (positiveEndChart r ζ)‖ *
            ‖jet cylindricalWeight (w - v) (positiveEndChart r ζ)‖ := by
  have hHt (t : ℝ) : ContDiff ℝ 2 (H r t) :=
    (hHs.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨δ, hδ, A, hA, h⟩ :=
    ω.exists_pos_forall_norm_le_mul_norm_mul_norm_jet_of_floerOperator_eq_zero hB hJe
      (contDiff_uncurry_positiveEndHamiltonian hHs) C (5 * Real.pi)
  refine ⟨δ, hδ, A, hA, fun c E' b w hw ζ hζ hζt hξ ↦ ?_⟩
  have hζ₂ : 0 < ζ.1 := two_pos.trans_le ((le_max_right _ _).trans hζ)
  have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := r) hζ₂
  have hd {c} {f : ℝ × ℝ → V} {E a} (hf : f ∈ ω.floerPairsOfPants (K c) (J c) H B E a) :
      DifferentiableAt ℝ f (positiveEndChart r ζ) :=
    differentiableAt_of_mem_floerPairsOfPants hf hz
  -- Read in the end chart, the maps solve the Floer equation of the end datum.
  have hF {c} {f : ℝ × ℝ → V} {E a} (hf : f ∈ ω.floerPairsOfPants (K c) (J c) H B E a) :=
    (ω.floerOperator_eq_zero_iff (fun ζ ↦ Je ζ.2) _ _ _ ζ).2
      (isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_mem_floerPairsOfPants (hKH c)
        (hH r) (fun t ↦ (hHt t).differentiable (by norm_num)) (hJeq c) hf
          ((le_max_left _ _).trans hζ) hζ₂)
  have h1 := one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight r ζ
  have h2 := positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi r hζ₂.le
  have h := fun D ↦ h (positiveEndBandChart r) (ρ := cylindricalWeight) (v := v) (w := w) (D := D)
    hζt h1 h2
  rw [positiveEndBandChart_chart] at h
  exact h _ (hd hv) (hd hw) (mapsTo_of_mem_floerPairsOfPants hv hz) (hC _ hz) hξ (hF hv) (hF hw)
    (floerLinearization_comp_positiveEndChart_eq_sub (hKH c₀) hH hHt (hJeq c₀) hζ
      (hd hv) ((hd hw).sub (hd hv)) (isComplexLinearMap_of_mem_floerPairsOfPants hv hz))

/-- **The quadratic estimate on the ends.** Let `(K_c, J_c)` be data indexed by a set of `c`, with
the same ends: beyond `T₀` every `K_c` is equal to `H_q(t) dt` on each end `q`, for `1`-periodic
Hamiltonians `H_q`, and the structures `J_c(z, x)` read in the positive end chart `φ'_r` of every
end are `J_r(t, x)`. Let `v` be a Floer pair of pants for `(K_{c₀}, J_{c₀})` in the compact set `B`
whose derivative is bounded by `C` in the cylindrical metric, with the perturbation `C³` and `J`
of class `C²` at `c₀`.

Then there are `δ > 0` and `A` such that for every `c`, every Floer pair of pants `w` for
`(K_c, J_c)` in `B`, of any energy and with any actions at the ends, and every `z ∈ S` off the
compact core of heights at most `max T₀ 2`, one has
`‖D_v ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖` if `‖ξ(z)‖ ≤ δ`, where `ξ = w - v`. -/
theorem exists_pos_forall_notMem_truncation_norm_floerLinearization_le {Q : Type*}
    {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K c w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ c r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (positiveEndChart r ζ) = Je r ζ.2) {c₀ : Q}
    (hKs : ContDiffOn ℝ 3 (uncurry fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J c₀ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerPairsOfPants (K c₀) (J c₀) H B E a) {C : ℝ}
    (hC : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) :
    ∃ δ > 0, ∃ A, ∀ c E' b, ∀ w ∈ ω.floerPairsOfPants (K c) (J c) H B E' b,
      ∀ z ∈ thricePuncturedSphereReal,
        z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2) → ‖(w - v) z‖ ≤ δ →
          ‖ω.floerLinearization (fun z y ↦ (J c₀ z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K c₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v (w - v) z‖ ≤
              A * ‖(w - v) z‖ * ‖jet cylindricalWeight (w - v) z‖ := by
  choose δ hδ A _ h using fun r ↦ exists_pos_forall_positiveEndChart_norm_floerLinearization_le
    (c₀ := c₀) (fun c ↦ hKH c r) hH
    (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH c₀ r) (hH r) hKs hKt) hB
    (fun c ↦ hJeq c r)
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ (hJeq c₀ r)) hv hC
  obtain ⟨A₁, hA₁⟩ := (finite_range A).bddAbove
  have : Nonempty Puncture := ⟨inf⟩
  obtain ⟨r₀, hr₀⟩ := Finite.exists_min δ
  refine ⟨δ r₀, hδ r₀, A₁, fun c E' b w hw z hz hzT hξ ↦ ?_⟩
  -- Off the core, `z` is read in an end chart.
  obtain ⟨r, hr⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
  have hzζ : positiveEndChart r (endBandCoord r z) = z :=
    positiveEndChart_endBandCoord r (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)
  have hend := h r c E' b w hw (endBandCoord r z) (by rw [endBandCoord_apply]; exact hr.le)
    (Ico_subset_Icc_self (endBandCoord_mem r z).2)
  rw [hzζ] at hend
  refine (hend (hξ.trans (hr₀ r))).trans ?_
  gcongr
  exact hA₁ ⟨r, rfl⟩

/-- **The quadratic estimate for Floer pairs of pants.** Let `K` be equal to `H_q(t) dt` beyond `T₀`
on each end `q`, for `1`-periodic Hamiltonians `H_q`, let the perturbation be `C³` and `J(z, x)` be
`C²` on `S × V`, for `S = ℂ ∖ {0, 1}`, and suppose that beyond `T₀` the structures `J(z, x)` read in
the positive end chart `φ'_r` of every end are `J_r(t, x)`. Let `v` be a Floer pair of pants in the
compact set `B` whose derivative is bounded by `C` in the cylindrical metric.

Then there are `δ > 0` and `A` such that for every Floer pair of pants `w` in `B`, of any energy and
with any actions at the ends, and every `z ∈ S` with `‖ξ(z)‖ ≤ δ`, where `ξ = w - v`, one has
`‖D_v ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖`. -/
theorem exists_pos_forall_mem_floerPairsOfPants_norm_floerLinearization_le
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a) {C : ℝ}
    (hC : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) :
    ∃ δ > 0, ∃ A, ∀ E' b, ∀ w ∈ ω.floerPairsOfPants K J H B E' b,
      ∀ z ∈ thricePuncturedSphereReal, ‖(w - v) z‖ ≤ δ →
        ‖ω.floerLinearization (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v (w - v) z‖ ≤
            A * ‖(w - v) z‖ * ‖jet cylindricalWeight (w - v) z‖ := by
  have hF {f : ℝ × ℝ → V} {E a} (hf : f ∈ ω.floerPairsOfPants K J H B E a) (z : ℝ × ℝ)
      (hz : z ∈ thricePuncturedSphereReal) := (ω.floerOperator_eq_zero_iff J _ _ f z).2
    (isComplexLinearMap_of_mem_floerPairsOfPants hf hz)
  have hcore := preimage_truncation_subset_thricePuncturedSphereReal (max T₀ 2)
  -- On the compact core this is the quadratic estimate on compact sets.
  obtain ⟨δ₀, hδ₀, A₀, -, h₀⟩ := exists_pos_forall_mem_norm_floerLinearization_le_mul_norm_jet
    isWeight_cylindricalWeight (isCompact_preimage_truncation (max T₀ 2)) hcore hJ hKs hKt
    (contDiffOn_one_of_mem_floerPairsOfPants hv) fun z hz ↦ hF hv z (hcore hz)
  obtain ⟨δ₁, hδ₁, A₁, h₁⟩ := exists_pos_forall_notMem_truncation_norm_floerLinearization_le
    (K := fun _ : Unit ↦ K) (J := fun _ ↦ J) (c₀ := ()) (fun _ ↦ hKH) hH hB (fun _ ↦ hJeq) hKs hKt
    hJ hv hC
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, max A₀ A₁, fun E' b w hw z hz hξ ↦ ?_⟩
  by_cases hzT : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)
  · refine (h₀ w (contDiffOn_one_of_mem_floerPairsOfPants hw) (fun z hz ↦ hF hw z (hcore hz)) z
      hzT (hξ.trans (min_le_left _ _))).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (h₁ () E' b w hw z hz hzT (hξ.trans (min_le_right _ _))).trans ?_
    gcongr
    exact le_max_right _ _

end TauCeti.SymplecticForm
