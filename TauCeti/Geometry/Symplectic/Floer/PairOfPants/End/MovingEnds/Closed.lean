/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
import TauCeti.Topology.Separation.Basic

/-!
# Convergence along the whole ends of spheres with moving input ends

A sphere with moving input ends has input ends with centres `c` and nonzero scales `a`, read
through their end lifts `z ↦ c + a φ₀(z)`, and an output end at `∞`, read through `φ_∞`. In a
closed manifold `M`, a finite-energy Floer solution defined along one of these ends breaks off a
`1`-periodic orbit there along some sequence of heights `σ_n → ∞`
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.MovingEnds`). This file proves that when the
`1`-periodic orbits of the end Hamiltonian are nondegenerate, the end loops converge to a single
orbit along the whole end, as the height tends to `∞`, for a `C¹` solution whose data are `C³` in
the charts of `M`. Such solutions are the limits of sequences of Floer solutions along a family of
spheres with moving input ends, such as the associativity family, off their bubbling points and
the centres; the theorem gives these limit configurations well-defined asymptotic orbits.

Let `v` be a `C¹` solution of the Floer equation on an open set `U` containing the part `s > T` of
an end, of finite energy on `U`, for data cylindrical beyond `T` on that end, structures uniformly
tame with respect to an injective immersion `e : M → F` on compact subsets of `U`, and structures
and Hamiltonian vector fields `C³` in the charts of `M` over `U`.

* By elliptic regularity
  (`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`) `v` is `C³` on
  `U`.
* Read through its affine map `A(w) = c + a w` (`A = id` on the output end), `v` is a `C³`
  finite-energy solution on the end of `0`, respectively `∞`, of the pair of pants
  (`TauCeti.Floer.mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul`,
  `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul`,
  `TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_realChart_add_mul`).
* The end structures are those of one circle of the end, a compact subset of `U`, so they are
  uniformly tame and `C³` in the charts of `M`
  (`exists_pos_forall_mul_norm_mvfderiv_sq_le_of_realChart_add_mul_endChart`,
  `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart`).
* The whole-end theorem for a cylindrical end of the pair of pants in a closed manifold
  (`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen`,
  in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Closed`) then applies to the reading.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop`: a finite-energy
  solution defined along the end of a puncture `q` read through an affine map `A(w) = c + a w`,
  `a ≠ 0`, in a closed manifold, converges along the whole end to a nondegenerate orbit.
* `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_atTop` and
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_atTop`: the same along an input
  end, respectively the output end, of a sphere with moving input ends.
* `exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_movingEnds`: a finite-energy
  solution on a sphere with moving input ends minus a finite set, such as the bubbling points of a
  limit, converges along each of its ends to a nondegenerate orbit.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  nondegenerate orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving input ends and the associativity of the pair-of-pants
  product.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ⊤ M]

/-- **Structures cylindrical on an end read through an affine map are as regular as the
structures.** Let `A(w) = c + a w` send the part `s > T` of the positive end chart of `q` into a set
`U`, and let `J(z, x)` be structures which are `C^n` in the charts of `M` over `U`. If beyond `T` on
the end read through `A` they are end structures `J_q(t, x)`, then the end structures are `C^n` in
the charts of `M`. -/
theorem contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart {n : WithTop ℕ∞}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {U : Set (ℝ × ℝ)}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    {q : Puncture} {c a : ℂ} {T : ℝ}
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s →
      J (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t))) x = Jq t x) (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target) := by
  -- The end structures are the structures on the circle `s = T + 1` of the end, along `g`.
  set g : ℝ × ℝ → ℝ × ℝ := fun z ↦ realChart (fun w ↦ c + a * w)
    (endChart q (q.endSign * (T + 1), z.2))
  have hgJ : (fun z ↦ J (g z)) = fun z : ℝ × ℝ ↦ Jq z.2 :=
    funext fun z ↦ funext fun x ↦ hJq _ z.2 x (by linarith)
  rw [← hgJ]
  refine ((hJ α).comp (((TauCeti.Complex.contDiff_realChart (by fun_prop)).comp
    ((contDiff_endChart q n).comp (contDiff_const.prodMk contDiff_snd))).comp contDiff_fst
    |>.prodMk contDiff_snd).contDiffOn (s := univ ×ˢ (extChartAt I α).target)
    fun w hw ↦ ⟨?_, hw.2⟩).congr fun w _ ↦ almostComplexInChartAt_comp g w
  simp only [comp_apply, endChart_eq_positiveEndChart]
  exact hUq _ (by simp)

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [FiniteDimensional ℝ F] in
/-- **Structures cylindrical on an end read through an affine map are uniformly tame there.** Let
`A(w) = c + a w` send the part `s > T` of the positive end chart of `q` into a set `U`, and let
`J(z, x)` be structures uniformly tame with respect to `e : M → F` on every compact subset `Q` of
`U`: `κ ‖d e v‖² ≤ ω(v, J(z, x) v)` for `z ∈ Q`, with `κ > 0` depending on `Q`. If beyond `T` on the
end read through `A` they are end structures `J_q(t, x)`, then the end structures are uniformly tame
for all `t`. -/
theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_of_realChart_add_mul_endChart
    (hω : ω.IsNondegenerate) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {U : Set (ℝ × ℝ)}
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {q : Puncture} {c a : ℂ} {T : ℝ}
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s →
      J (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t))) x = Jq t x) :
    ∃ κ > 0, ∀ t x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (Jq t x w) := by
  -- The end structures are the structures on the circle `s = T + 1` of the end, a compact subset
  -- of `U`, along the map `g`, which has period one in `t`.
  set g : ℝ → ℝ × ℝ := fun t ↦ realChart (fun w ↦ c + a * w) (endChart q (q.endSign * (T + 1), t))
  have hgU (t : ℝ) : g t ∈ U := by
    have h := hUq (T + 1, q.endSign * t) (by simp)
    rwa [← endChart_eq_positiveEndChart] at h
  have hg : Continuous g :=
    (TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous.comp
      ((contDiff_endChart q 0).continuous.comp (continuous_const.prodMk continuous_id))
  have hgper : Periodic g 1 := fun t ↦ by simp only [g, endChart_add_one]
  obtain ⟨κ, hκ, hκQ⟩ := hJc _ (by rintro _ ⟨t, -, rfl⟩; exact hgU t) (isCompact_Icc.image hg)
  have hgJ (t : ℝ) (x : M) : J (g t) x = Jq t x := hJq _ t x (by linarith)
  refine ⟨κ, hκ, fun t x w ↦ ?_⟩
  have h := hκQ _ ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩ x w
  rwa [hgper.apply_fract t, hgJ] at h

/-- **An end read through an affine map converges along the whole end to a nondegenerate orbit.**
Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `A(w) = c + a w` with `a ≠ 0`, let
the datum `w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T` on the end of `q`, for a `1`-periodic `C³`
Hamiltonian `H_q` all of whose `1`-periodic orbits are nondegenerate, and let `A` send the part
`s > T` of the positive end chart of `q` into an open set `U`. Let the structures `J` and the
Hamiltonian vector fields of `K` be `C³` in the charts of `M` over `U`, let `J` be uniformly tame
with respect to an injective `C¹` immersion `e : M → F` on compact subsets of `U`, and on the end
read through `A` let `J` be a structure `J_q(t, x)` beyond `T`. Let `v` be a `C¹` solution of the
Floer equation for `K` and `J` on `U`, of finite energy there. Then there is a `1`-periodic orbit
`y` of `H_q` such that the loops `t ↦ v(A(φ_q(±s, t)))` converge to `y` as `s → ∞`, pointwise in
`M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {q : Puncture}
    {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x 1) (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (U ×ˢ (extChartAt I α).target))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s →
      J (realChart (fun w ↦ c + a * w) (endChart q (q.endSign * s, t))) x = Jq t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (v (realChart (fun w ↦ c + a * w)
        (endChart q (q.endSign * s, t))))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (realChart (fun w ↦ c + a * w)
        (endChart q (q.endSign * s, t)))) atTop (𝓝 (y t)) := by
  set A := realChart fun w ↦ c + a * w
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  -- By elliptic regularity the `C¹` solution is `C³` on `U`, and so is its reading through `A`.
  have hv3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v U :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv hU hJ hXs hXt hv hfl
  obtain ⟨hmaps, hd, hcomp⟩ :=
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul ha hHd hKH hU hUq
      (by norm_num) hv3
  -- The end structures are uniformly tame and `C³` in the charts, as the structures over `U` are.
  obtain ⟨κ, hκ, hJc'⟩ :=
    hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_realChart_add_mul_endChart hJc hUq hJq
  -- The reading `v ∘ A` on the end of `q` has the energy of `v` on its image, at most that on `U`.
  have hEU : ∫⁻ z in endRegion q T, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a) 1)
      (fun z x ↦ (K (c + a * equivRealProdCLM.symm z) x).comp (ContinuousLinearMap.mul ℝ ℂ a)
        Complex.I) (v ∘ A) z) ≠ ⊤ := by
    rw [setLIntegral_floerEnergyDensity_comp_realChart_add_mul ha
      (isOpen_endRegion q T).measurableSet hd]
    exact ne_top_of_le_ne_top hE (lintegral_mono_set hmaps.image_subset)
  -- On the end the reading solves the Floer equation for the datum read through `A`.
  have hfl' (z : ℝ × ℝ) (hz : z ∈ endRegion q T) := by
    obtain ⟨hvz, hK1, hKI⟩ := hd _ (mem_image_of_mem _ hz)
    have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c + a * w) z
    exact isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul hvz
      (by simpa only [hsymm] using hK1) (by simpa only [hsymm] using hKI) (hfl _ (hmaps hz))
  exact
    exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen
      (K := fun w x ↦ (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a)) (T₀ := T)
      (J := fun z ↦ J (A z)) hω q hKH hH hHs hJq
      (fun α ↦ (contDiffOn_almostComplexInChartAt_of_realChart_add_mul_endChart hJ hUq hJq α).of_le
        (by norm_num)) he he_inj hde hκ hJc' hnd
      (isOpen_endRegion q T) hcomp hfl' hEU (a := T)
      fun ζ hζ ↦ positiveEndChart_mem_endRegion q hζ

/-- **A finite-energy Floer solution converges along an input end of a sphere with moving input
ends to a nondegenerate orbit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and
let the datum `K` be `H(t) dt` beyond `T₀` on the input end with centre `c` and scale `a ≠ 0`, read
through its end lift `z ↦ c + a φ₀(z)`, for a period-one `C³` Hamiltonian `H` all of whose
`1`-periodic orbits are nondegenerate. Let `v` be a `C¹` solution of the Floer equation for `K` and
the structures `J` on an open set `U` containing the part `s > T` of that end, of finite energy on
`U`, with `J` and the Hamiltonian vector fields of `K` `C³` in the charts of `M` over `U`. Let
`e : M → F` be an injective `C¹` immersion into a finite-dimensional normed space, let `J` be
uniformly tame with respect to `e` on every compact subset of `U`, and let `J` be a structure
`J_in(t, x)` beyond `T₀` on the end. Then there is a `1`-periodic orbit `y` of `H` such that the
loops `t ↦ v(c + a φ₀(s + i t))` converge to `y` as `s → ∞`, pointwise in `M` and uniformly after
applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_atTop
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a : ℂ} (ha : a ≠ 0) {T₀ : ℝ}
    {Hin : ℝ → M → ℝ}
    (hKH : ∀ z x v, T₀ ≤ z.re →
      K (c + a * Puncture.zero.cylindricalEndLift z) x
          (a * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * Hin z.im x)
    (hH : Periodic Hin 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hin))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hin t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hin t)) 0 1) (y 0))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ ∈ U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x 1) (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (U ×ˢ (extChartAt I α).target))
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s →
      J (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t)) x = Jin t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hin t)) 1,
      TendstoUniformly (fun s t ↦ e (v (realChart
        (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z)
        (s, t))) atTop (𝓝 (y t)) := by
  set T' := max (max T₀ T) 1
  obtain ⟨y, hy, hconv, hpt⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop hω
      (H := fun _ ↦ Hin) (q := .zero) ha (T := T')
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm (fun z x v hz ↦ hKH z x v (by simpa using hz))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        ((le_max_left T₀ T).trans ((le_max_left _ 1).trans hw)) x)
      hH hHs hnd he he_inj hde hU
      (fun ζ hζ ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact hUT ζ (((le_max_right T₀ T).trans (le_max_left _ 1)).trans_lt hζ)) hJ hXs hXt
      (fun s t x hs ↦ by
        rw [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero]
        exact hJe s t x (((le_max_left T₀ T).trans (le_max_left _ 1)).trans hs)) hJc hv hfl hE
  simp only [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero] at hconv hpt
  exact ⟨y, hy, hconv, hpt⟩

/-- **A finite-energy Floer solution converges along the output end of a sphere with moving input
ends to a nondegenerate orbit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and
let the datum `K` be `H(t) dt` beyond `T₀` on the output end, read through its end lift `φ_∞`, for
a period-one `C³` Hamiltonian `H` all of whose `1`-periodic orbits are nondegenerate. Let `v` be a
`C¹` solution of the Floer equation for `K` and the structures `J` on an open set `U` containing
the part `s > T` of the output end, of finite energy on `U`, with `J` and the Hamiltonian vector
fields of `K` `C³` in the charts of `M` over `U`. Let `e : M → F` be an injective `C¹` immersion
into a finite-dimensional normed space, let `J` be uniformly tame with respect to `e` on every
compact subset of `U`, and let `J` be a structure `J_out(t, x)` beyond `T₀` on the output end. Then
there is a `1`-periodic orbit `y` of `H` such that the loops `t ↦ v(φ_∞(-s, t))` converge to `y` as
`s → ∞`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_atTop
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {Hout : ℝ → M → ℝ}
    (hKH : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : Periodic Hout 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hout t)) 0 1) (y 0))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ s t, T < s → endChart .inf (-s, t) ∈ U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J) (U ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x 1) (U ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (U ×ˢ (extChartAt I α).target))
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      TendstoUniformly (fun s t ↦ e (v (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ v (endChart .inf (-s, t))) atTop (𝓝 (y t)) := by
  set T' := max (max T₀ T) 1
  -- The output end is read through the identity `w ↦ 0 + 1 w`.
  have hid (z : ℝ × ℝ) : realChart (fun w : ℂ ↦ 0 + 1 * w) z = z := by simp [realChart_apply]
  have hpos (s t : ℝ) : positiveEndChart .inf (s, t) = endChart .inf (-s, -t) := by
    rw [positiveEndChart_mk, Puncture.endSign_inf, neg_one_mul, neg_one_mul]
  obtain ⟨y, hy, hconv, hpt⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart_atTop hω
      (H := fun _ ↦ Hout) (q := .inf) (c := 0) (a := 1) one_ne_zero (T := T') (Jq := Jout)
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm
        (fun z x v hz ↦ by
          simpa using hKH z x v (by simp only [Puncture.endSign_inf] at hz; linarith))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        ((le_max_left T₀ T).trans ((le_max_left _ 1).trans hw)) x)
      hH hHs hnd he he_inj hde hU
      (fun ⟨s, t⟩ hζ ↦ by
        rw [hid, hpos]
        exact hUT _ _ (((le_max_right T₀ T).trans (le_max_left _ 1)).trans_lt hζ)) hJ hXs hXt
      (fun s t x hs ↦ by
        rw [hid, Puncture.endSign_inf, neg_one_mul]
        exact hJe s t x (((le_max_left T₀ T).trans (le_max_left _ 1)).trans hs)) hJc hv hfl hE
  simp only [Puncture.endSign_inf, neg_one_mul, hid] at hconv hpt
  exact ⟨y, hy, hconv, hpt⟩

/-- **A finite-energy Floer solution on a sphere with moving input ends converges along each whole
end to a nondegenerate orbit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and
let `K` and `J(z, x)` be a perturbation datum and structures on a sphere with input ends of centres
`c i` and nonzero scales `a i` and output end at `∞`, cylindrical on the ends: beyond `T₀` on the
input end `i`, read through its end lift `z ↦ c i + a i φ₀(z)`, `K` is `H_i(t) dt` and `J` is
`J_i(t, x)`, and beyond `T₀` on the output end, read through `φ_∞`, `K` is `H_∞(t) dt` and `J` is
`J_∞(t, x)`, for `1`-periodic `C³` Hamiltonians `H_i` and `H_∞` all of whose `1`-periodic orbits are
nondegenerate. Let `Z` be a finite set, and let `J` and the Hamiltonian vector fields of `K` be `C³`
in the charts of `M` over the plane minus the centres and `Z`. Suppose that `J` is uniformly tame
with respect to `e` over every compact subset of the plane minus the centres and `Z`, for an
injective `C¹` map `e : M → F` into a finite-dimensional normed space with injective differential.
Let `u` be a `C¹` map on the plane minus the centres and `Z`, solving the Floer equation
`(du - X_K)^{0,1} = 0` there for the structures `J(z, u)`, with integrable energy density. Then at
each input end `i` there is a `1`-periodic orbit `y_i` of the Hamiltonian vector field of `H_i`
such that the loops `t ↦ u(c i + a i φ₀(s + i t))` converge to `y_i` as `s → ∞`, and at the output
end there is a `1`-periodic orbit `y_∞` of the Hamiltonian vector field of `H_∞` such that the loops
`t ↦ u(φ_∞(-s + i t))` converge to `y_∞` as `s → ∞`, in both cases pointwise in `M` and uniformly
after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_of_movingEnds
    {ι : Type*} [Finite ι] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a : ι → ℂ}
    (ha : ∀ i, a i ≠ 0) {T₀ : ℝ} {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
    (hKH : ∀ i z x v, T₀ ≤ z.re →
      K (c i + a i * Puncture.zero.cylindricalEndLift z) x
          (a i * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKH' : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry Hout))
    (hnd : ∀ i, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (y 0))
    (hndout : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Hout t)) 0 1) (y 0))
    {Z : Finset (ℝ × ℝ)} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α J)
      (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z) ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z) ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I)
      (({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z) ×ˢ (extChartAt I α).target))
    {Jin : ι → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ i s t x, T₀ ≤ s →
      J (realChart (fun z ↦ c i + a i * Puncture.zero.cylindricalEndLift z) (s, t)) x = Jin i t x)
    (hJe' : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJc : ∀ Q ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z, IsCompact Q →
      ∃ κ > 0, ∀ z ∈ Q, ∀ x w, κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u)
      ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} \ ↑Z)) :
    (∀ i, ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      TendstoUniformly (fun s t ↦ e (u (realChart (fun z ↦ c i + a i *
        Puncture.zero.cylindricalEndLift z) (s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (realChart (fun z ↦ c i + a i *
        Puncture.zero.cylindricalEndLift z) (s, t))) atTop (𝓝 (y t))) ∧
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      TendstoUniformly (fun s t ↦ e (u (endChart .inf (-s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart .inf (-s, t))) atTop (𝓝 (y t)) := by
  set S := {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
  have hSZ : IsOpen (S \ ↑Z) :=
    (isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed
  -- Far out, every end avoids `Z` and the centres.
  have hfar (q : Puncture) {c' a' : ℂ} (ha' : a' ≠ 0) :
      ∃ b : ℝ, ∀ ζ : ℝ × ℝ, b < ζ.1 → realChart (fun w ↦ c' + a' * w) (positiveEndChart q ζ) ∈
        S \ ↑Z := by
    obtain ⟨b, hb⟩ := exists_forall_realChart_add_mul_positiveEndChart_notMem q (c := c') ha'
      (Z.finite_toSet.union (finite_range fun i ↦ equivRealProdCLM (c i)))
    refine ⟨b, fun ζ hζ ↦ ?_⟩
    have h := hb ζ hζ
    simp only [mem_union, mem_range, not_or, not_exists] at h
    exact ⟨fun i hi ↦ h.2 i (by rw [← hi, ContinuousLinearEquiv.apply_symm_apply]), h.1⟩
  have hE' := hE.lintegral_lt_top.ne
  refine ⟨fun i ↦ ?_, ?_⟩
  · -- The input end `i` is the end of `0` read through `w ↦ c i + a i w`.
    obtain ⟨b, hb⟩ := hfar .zero (ha i)
    exact exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_atTop
      hω (ha i) (hKH i) (hH i) (hHs i) (hnd i) he he_inj hde hSZ (T := b)
      (fun ζ hζ ↦ by simpa only [realChart_add_mul_positiveEndChart_zero] using hb ζ hζ) hJ hXs
      hXt (hJe i) hJc hu hfloer hE'
  · -- The output end is the end of `∞` read through the identity.
    obtain ⟨b, hb⟩ := hfar .inf (c' := 0) one_ne_zero
    have hid (z : ℝ × ℝ) : realChart (fun w : ℂ ↦ 0 + 1 * w) z = z := by simp [realChart_apply]
    exact exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_atTop hω hKH' hHout
      hHouts hndout he he_inj hde hSZ (T := b) (fun s t hs ↦ by
        simpa only [hid, positiveEndChart_mk, Puncture.endSign_inf, neg_one_mul, neg_neg] using
          hb (s, -t) hs) hJ hXs hXt hJe' hJc hu hfloer hE'

end TauCeti.SmoothTwoForm.IsNondegenerate
