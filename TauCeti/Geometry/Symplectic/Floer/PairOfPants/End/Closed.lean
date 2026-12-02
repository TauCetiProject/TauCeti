/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold

/-!
# Convergence of the ends of a Floer pair of pants in a closed manifold

Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, such as a closed
symplectic manifold, and let `K` be a Hamiltonian perturbation on the pair of pants
`S = ℂ ∖ {0, 1}` equal to `H_q(t) dt` beyond some height `T₀` on an end `q`, for a `1`-periodic
Hamiltonian `H_q` all of whose `1`-periodic orbits are nondegenerate. Let the almost complex
structures be cylindrical on that end: beyond `T₀` they are end structures `J_q(t, x)`, `C²` in the
charts of `M`. This file proves that the end loops `t ↦ u(φ_q(±s, t))` of every smooth
finite-energy solution `u` of the Floer equation `(du - X_K)^{0,1} = 0` converge, as `s → ∞`, to a
single `1`-periodic orbit of `H_q`
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). This is the asymptotic condition
under which the pairs of pants with ends at given orbits are counted in the pair-of-pants product.

The convergence theorem for the ends of a Floer pair of pants in a manifold
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer`, in the same namespace)
assumes a bound on the derivative of the solution along the end. In the positive end chart
`φ'_q` the end is a finite-energy Floer half-cylinder for the end Hamiltonian `H'_q` and the
structures `J_q(±t)`, which are cylindrical, and on a closed manifold such a half-cylinder has
bounded derivative
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_fderiv_comp_le_of_floer`), so the bound
holds for every smooth finite-energy solution.

Sizes in `M` are measured through a `C¹` map `e : M → F` into a finite-dimensional normed space,
injective and with injective differential, such as a Whitney embedding of `M`
(`TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact`), with respect to which the end
structures are uniformly tame: `c ‖d e v‖² ≤ ω(v, J_q(t, x) v)` with `c > 0`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  nondegenerate orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the asymptotics of the pair-of-pants product.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ}
  {T₀ : ℝ} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The end `q` of a `C³` Floer solution `u` on `S`, read in the positive end chart beyond
`a = max T₀ 0`, is a `C³` finite-energy Floer half-cylinder of period one in `t`, for the end
Hamiltonian `H'_q` and the cylindrical structures `J_q(±t)`. -/
private theorem positiveEndChart_halfCylinder_of_cylindrical (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u ∘ positiveEndChart q) (Ioi (max T₀ 0) ×ˢ univ) ∧
      (∀ s, max T₀ 0 < s → Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      (∀ z ∈ Ioi (max T₀ 0) ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (q.endSign * z.2) ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) ∧
      ∫⁻ z in Ioi (max T₀ 0) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≠ ⊤ := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  have hS (z : ℝ × ℝ) (hz : max T₀ 0 < z.1) : positiveEndChart q z ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hz)
  refine ⟨hu.comp (contDiff_positiveEndChart q 3).contMDiff.contMDiffOn fun z hz ↦ hS z hz.1,
    fun _ _ _ ↦ by simp only [comp_apply, positiveEndChart_add_one], fun z hz ↦ ?_,
    ne_top_of_le_ne_top hE (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen q
      hKH hH hHd isOpen_thricePuncturedSphereReal (hu.mdifferentiableOn (by norm_num))
      (le_max_left T₀ 0) hS)⟩
  have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
    ((le_max_left T₀ 0).trans hz.1.le)
    ((hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds (hS z hz.1))).mdifferentiableAt
      (by norm_num)) (hfloer _ (hS z hz.1))
  -- Beyond `T₀` the structure at `φ'_q(s, t) = φ_q(±s, ±t)` is the end structure `J_q(±t)`.
  have hJz : J (positiveEndChart q z) = Jq (q.endSign * z.2) :=
    eq_comp_positiveEndChart (u := u) (Jq := fun t _ ↦ Jq t)
      (fun s t hs ↦ funext fun x ↦ hJe s t x hs) ((le_max_left T₀ 0).trans hz.1.le)
  rwa [hJz] at h

/-- **Convergence of an end of a Floer pair of pants in a closed manifold to a nondegenerate orbit,
for cylindrical structures.** Let `ω` be a nondegenerate two-form on a compact boundaryless
manifold `M`, `K` equal to `H_q(t) dt` beyond `T₀` on an end `q` for a `1`-periodic `C³`
Hamiltonian `H_q` all of whose `1`-periodic orbits are nondegenerate, and let the structures
`J(z, x)` be end structures beyond `T₀`, `J(φ_q(±s, t), x) = J_q(t, x)` for `s ≥ T₀`, with `J_q`
`C²` in the charts of `M`. Let `e : M → F` be a `C¹` injective map with injective differential into
a finite-dimensional normed space, with the end structures uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_q(t, x) v)` with `c > 0`.

Let `u` be `C³` on `S`, solving `(du - X_K)^{0,1} = 0` for `J(z, u)` with finite energy. Then the
end loops `t ↦ u(φ_q(±s, t))` converge as `s → ∞` to a single `1`-periodic orbit `y` of `H_q`,
uniformly after applying `e` and pointwise in `M`. No bound on the derivative of `u` is assumed. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x)
    (hJq : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    (hnd : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  obtain ⟨hv, hvper, hvfl, hvE⟩ :=
    positiveEndChart_halfCylinder_of_cylindrical q hKH hH (hHs.of_le (by norm_num)) hJe hu hfloer hE
  -- In the positive end chart the data are `H'_q(t) dt` and `J_q(±t)`, read in the charts of `M`.
  have hJ' (α : M) : ContDiffOn ℝ 2
      (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq (q.endSign * z.2))
      (univ ×ˢ (extChartAt I α).target) :=
    ((hJq α).comp (((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_const.mul (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd).contDiffOn
      (s := univ ×ˢ (extChartAt I α).target) fun p hp ↦ ⟨mem_univ _, hp.2⟩).congr fun p _ ↦
        Floer.almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ Jq z.2)
          (fun z : ℝ × ℝ ↦ (z.1, q.endSign * z.2)) p
  have hX' (α : M) : ContDiffOn ℝ 2
      (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ positiveEndHamiltonian H q z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (fun _ _ _ ↦
      ((contMDiff_uncurry_positiveEndHamiltonian hHs).comp
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt) α
  -- So the end has bounded derivative, which is the missing hypothesis of the end theorem.
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_fderiv_comp_le_of_floer
    (contMDiff_uncurry_positiveEndHamiltonian (hHs.of_le (by norm_num)))
    (periodic_positiveEndHamiltonian hH) hJ' hX' he he_inj hde hc
    (fun t ↦ hJc (q.endSign * t)) hv hvper hvfl hvE (lt_add_one (max T₀ 0))
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  refine hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer q hKH hH
    (hHs.of_le (by norm_num)) he he_inj hde (hu.of_le (by norm_num)) (fun z ↦ J z (u z)) hfloer hE
    (b := max T₀ 0 + 1) (fun z hz ↦ hC z (mem_Ioi.1 hz.1).le) hc (fun z hz v ↦ ?_) hnd
  have hJz : J (positiveEndChart q z) = Jq (q.endSign * z.2) :=
    eq_comp_positiveEndChart (u := u) (Jq := fun t _ ↦ Jq t)
      (fun s t hs ↦ funext fun x ↦ hJe s t x hs)
      ((le_max_left T₀ 0).trans (by linarith [hz.1.out] : max T₀ 0 ≤ z.1))
  rw [hJz]
  exact hJc _ _ v

end TauCeti.SmoothTwoForm.IsNondegenerate
