/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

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

Only the part of the domain along the end matters: the same holds for a `C³` solution defined on
an open set containing the part `±s > a` of the end
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen`).
In particular it holds for a `C¹` finite-energy solution on `S` minus a finite set `Z`, with data
`C³` in the charts of `M` over `S \ Z`
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`): such a
solution is `C³` by elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), and beyond the
points of `Z` the end lies in `S \ Z` (`TauCeti.Floer.exists_isOpen_subset_sdiff_forall_lt`). These
are the limits of sequences of Floer pairs of pants off their bubbling points, so the limit
configurations of Gromov–Floer compactness have well-defined asymptotic orbits.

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

namespace TauCeti.Floer

/-- **Structures cylindrical on an end are as regular as the structures on `S`.** Let `J(z, x)` be
structures on the tangent spaces of a manifold `M` which are `C^n` in the charts of `M` over
`S = ℂ ∖ {0, 1}` (read in real coordinates). If beyond `T₀` on the end `q` they are end structures
`J_q(t, x)`, then the end structures are `C^n` in the charts of `M`, as the convergence theorems
below require. -/
theorem contDiffOn_almostComplexInChartAt_of_endChart {E HM M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] {n : WithTop ℕ∞} {T₀ : ℝ}
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    {q : Puncture} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target) := by
  -- The end structures are the structures on the circle `s = max T₀ 0` of the end.
  set f : ℝ × ℝ → ℝ × ℝ := fun z ↦ endChart q (q.endSign * max T₀ 0, z.2)
  have hfJ : (fun z ↦ J (f z)) = fun z : ℝ × ℝ ↦ Jq z.2 :=
    funext fun z ↦ funext fun x ↦ hJe _ z.2 x (le_max_left T₀ 0)
  rw [← hfJ]
  refine ((hJ α).comp (((contDiff_endChart q n).comp (contDiff_const.prodMk
    (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd).contDiffOn
    (s := univ ×ˢ (extChartAt I α).target) fun w hw ↦
      ⟨endChart_mem_thricePuncturedSphereReal (z := (q.endSign * max T₀ 0, w.1.2))
        (by simp [← mul_assoc]), hw.2⟩).congr fun w _ ↦ ?_
  exact almostComplexInChartAt_comp f w

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E HM M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ}
  {T₀ : ℝ} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- Let `u` be a `C³` Floer solution on an open set `U` containing the part `±s > a` of the end
`q`, for some `a ≥ T₀`. Beyond `a`, the end `q` of `u`, read in the positive end chart, is a `C³`
finite-energy Floer half-cylinder of period one in `t`, for the end Hamiltonian `H'_q` and the
cylindrical structures `J_q(±t)`. -/
private theorem positiveEndChart_halfCylinder_of_cylindrical (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry (H q)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {a : ℝ} (haT : T₀ ≤ a) (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u ∘ positiveEndChart q) (Ioi a ×ˢ univ) ∧
      (∀ s, a < s → Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      (∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (q.endSign * z.2) ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) ∧
      ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≠ ⊤ := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  refine ⟨hu.comp (contDiff_positiveEndChart q 3).contMDiff.contMDiffOn fun z hz ↦ haU z hz.1,
    fun _ _ _ ↦ by simp only [comp_apply, positiveEndChart_add_one], fun z hz ↦ ?_,
    ne_top_of_le_ne_top hE (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen q
      hKH hH hHd hU (hu.mdifferentiableOn (by norm_num)) haT haU)⟩
  have hS := haU z hz.1
  have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd
    (haT.trans hz.1.le)
    ((hu.contMDiffAt (hU.mem_nhds hS)).mdifferentiableAt (by norm_num)) (hfloer _ hS)
  -- Beyond `T₀` the structure at `φ'_q(s, t) = φ_q(±s, ±t)` is the end structure `J_q(±t)`.
  have hJz : J (positiveEndChart q z) = Jq (q.endSign * z.2) :=
    eq_comp_positiveEndChart (u := u) (Jq := fun t _ ↦ Jq t)
      (fun s t hs ↦ funext fun x ↦ hJe s t x hs) (haT.trans hz.1.le)
  rwa [hJz] at h

/-- **Convergence of an end of a Floer solution in a closed manifold to a nondegenerate orbit, for
cylindrical structures.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold
`M`, `K` equal to `H_q(t) dt` beyond `T₀` on an end `q` for a `1`-periodic `C³` Hamiltonian `H_q`
all of whose `1`-periodic orbits are nondegenerate, and let the structures `J(z, x)` be end
structures beyond `T₀`, `J(φ_q(±s, t), x) = J_q(t, x)` for `s ≥ T₀`, with `J_q` `C²` in the charts
of `M`. Let `e : M → F` be a `C¹` injective map with injective differential into a
finite-dimensional normed space, with the end structures uniformly tame with respect to `e`,
`c ‖d e v‖² ≤ ω(v, J_q(t, x) v)` with `c > 0`.

Let `u` be `C³` on an open set `U` containing the part `±s > a` of the end `q`, solving
`(du - X_K)^{0,1} = 0` for `J(z, u)` on `U` with finite energy over `U`. Then the end loops
`t ↦ u(φ_q(±s, t))` converge as `s → ∞` to a single `1`-periodic orbit `y` of `H_q`, uniformly
after applying `e` and pointwise in `M`. No bound on the derivative of `u` is assumed. -/
theorem
    exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen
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
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfloer : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {a : ℝ} (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  set a' := max T₀ a
  have haU' (ζ : ℝ × ℝ) (hζ : a' < ζ.1) : positiveEndChart q ζ ∈ U :=
    haU ζ ((le_max_right _ _).trans_lt hζ)
  obtain ⟨hv, hvper, hvfl, hvE⟩ := positiveEndChart_halfCylinder_of_cylindrical q hKH hH
    (hHs.of_le (by norm_num)) hJe hU hu hfloer hE (le_max_left _ _) haU'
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
    (fun t ↦ hJc (q.endSign * t)) hv hvper hvfl hvE (lt_add_one a')
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  -- Beyond `T₀` the structures along the end are the end structures, which are uniformly tame.
  have hJc' (z : ℝ × ℝ) (hz : z ∈ Ioi (a' + 1) ×ˢ Icc 0 1) (v : TangentSpace I _) :
      c * ‖mvfderiv I e (u (positiveEndChart q z)) v‖ ^ 2 ≤
        hω.symplecticFormAt (u (positiveEndChart q z)) v (J (positiveEndChart q z)
          (u (positiveEndChart q z)) v) := by
    have hJz : J (positiveEndChart q z) = Jq (q.endSign * z.2) :=
      eq_comp_positiveEndChart (u := u) (Jq := fun t _ ↦ Jq t)
        (fun s t hs ↦ funext fun x ↦ hJe s t x hs)
        ((le_max_left T₀ a).trans (by linarith [hz.1.out] : a' ≤ z.1))
    rw [hJz]
    exact hJc _ _ v
  obtain ⟨y, hy, -, h⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_isOpen q hKH hH
      (hHs.of_le (by norm_num)) he isCompact_univ he_inj.injOn (fun p _ ↦ hde p) hU
      (hu.of_le (by norm_num)) (fun _ _ ↦ mem_univ _) (fun z ↦ J z (u z)) hfloer hE haU'
      (b := a' + 1) (fun z hz ↦ hC z (mem_Ioi.1 hz.1).le) hc hJc'
      (hω.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq
        (hHs.of_le (by norm_num)) fun y hy _ ↦ hnd y hy)
  exact ⟨y, hy, h⟩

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
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) :=
  exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen hω
    q hKH hH hHs hJe hJq he he_inj hde hc hJc hnd isOpen_thricePuncturedSphereReal hu hfloer hE
    (a := 0) fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ

/-- **A finite-energy Floer solution off finitely many points converges along each cylindrical end
to a nondegenerate orbit.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold
`M`, `K` equal to `H_q(t) dt` beyond `T₀` on an end `q` for a `1`-periodic `C³` Hamiltonian `H_q`
all of whose `1`-periodic orbits are nondegenerate, and let the structures `J(z, x)` be end
structures beyond `T₀`, `J(φ_q(±s, t), x) = J_q(t, x)` for `s ≥ T₀`, with `J_q` `C²` in the charts
of `M` (for instance by `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_endChart`) and
uniformly tame with respect to a `C¹` injective map `e : M → F` with injective
differential into a finite-dimensional normed space, `c ‖d e v‖² ≤ ω(v, J_q(t, x) v)` with `c > 0`.
Let `Z` be a finite set, and suppose that over `S \ Z` the structures `J` and the Hamiltonian vector
fields of `K` are `C³` in the charts of `M`.

Let `u` be `C¹` on `S \ Z`, solving `(du - X_K)^{0,1} = 0` for `J(z, u)` there with finite energy
over `S \ Z`. Then the end loops `t ↦ u(φ_q(±s, t))` converge as `s → ∞` to a single `1`-periodic
orbit `y` of `H_q`, uniformly after applying `e` and pointwise in `M`. Such maps are the limits of
sequences of Floer pairs of pants off their bubbling points: by elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`) the `C¹` solution is
`C³`, and beyond the points of `Z` the end is covered by
`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset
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
    {Z : Finset (ℝ × ℝ)}
    (hJ : ∀ α, ContDiffOn ℝ 3 (Floer.almostComplexInChartAt I α J)
      ((thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      ((thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 3 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      ((thricePuncturedSphereReal \ ↑Z) ×ˢ (extChartAt I α).target))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u (thricePuncturedSphereReal \ ↑Z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal \ ↑Z,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal \ ↑Z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      TendstoUniformly (fun s t ↦ e (u (endChart q (q.endSign * s, t)))) (e ∘ y) atTop ∧
      ∀ t, Tendsto (fun s ↦ u (endChart q (q.endSign * s, t))) atTop (𝓝 (y t)) := by
  have hSZ : IsOpen (thricePuncturedSphereReal \ ↑Z) :=
    isOpen_thricePuncturedSphereReal.sdiff Z.finite_toSet.isClosed
  -- By elliptic regularity the `C¹` solution is `C³` off `Z`.
  have hu3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (thricePuncturedSphereReal \ ↑Z) :=
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv hSZ hJ hXs hXt hu hfloer
  -- Beyond the points of `Z`, the end `q` lies in `S \ Z`.
  obtain ⟨a, -, U, -, hUS, -, haU⟩ := exists_isOpen_subset_sdiff_forall_lt q Z 0
  exact
    exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen
      hω q hKH hH hHs hJe hJq he he_inj hde hc hJc hnd hSZ hu3 hfloer hE fun ζ hζ ↦ hUS (haU ζ hζ)

end TauCeti.SmoothTwoForm.IsNondegenerate
