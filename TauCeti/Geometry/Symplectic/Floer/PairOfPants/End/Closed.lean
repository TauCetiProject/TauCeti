/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Uniform
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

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
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_cylindrical_of_isOpen`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, with `U = S`). This is the asymptotic
condition under which the pairs of pants with ends at given orbits are counted in the pair-of-pants
product.

The convergence theorem for the ends of a Floer pair of pants in a manifold
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer`, in the same namespace)
assumes a bound on the derivative of the solution along the end. In the positive end chart
`φ'_q` the end is a finite-energy Floer half-cylinder for the end Hamiltonian `H'_q` and the
structures `J_q(±t)`, which are cylindrical, and on a closed manifold such a half-cylinder has
bounded derivative
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_fderiv_comp_le_of_floer`), so the bound
holds for every smooth finite-energy solution.

Only the part of the domain along the end matters: the theorem holds for a `C³` solution defined
on any open set `U` containing the part `±s > a` of the end. In particular it holds for a `C¹`
finite-energy solution on `S` minus a finite set `Z`, with data `C³` in the charts of `M` over
`S \ Z`
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`): such a
solution is `C³` by elliptic regularity
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv`), and beyond the
points of `Z` the end lies in `S \ Z` (`TauCeti.Floer.exists_isOpen_subset_sdiff_forall_lt`). These
are the limits of sequences of Floer pairs of pants off their bubbling points, so the limit
configurations of Gromov–Floer compactness have well-defined asymptotic orbits.

For a sequence of Floer solutions `u_k` converging to such a limit `v`, the end `q` may break:
energy may escape along it, and Floer cylinders then break off between the `u_k` and `v`. Suppose
instead that no energy escapes along the end: for every `δ > 0` the energy of `u_k` over the part
`±s > R` of the end is less than `δ` for some `R` and all large `k`. Read in the positive end
chart, the ends of the `u_k` are then Floer half-cylinders without escaping energy
(`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Uniform`), so:

* if the `u_k` converge to `v` locally uniformly beyond the height `R₀` of the end, as off the
  bubbling points of Gromov–Floer compactness, they converge uniformly on the whole part
  `±s ≥ R` of the end for every `R > R₀`
  (`tendstoUniformlyOn_Ici_comp_positiveEndChart_of_floer`);
* if moreover the end loops of each `u_k` converge to an orbit `y_k`, and those of `v` to an orbit
  `y`, then `y_k = y` for all large `k` (`eventually_eq_of_floer_endChart`): the `u_k` and their
  limit have the same asymptotic orbit at `q`.

Both are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`. The case where energy escapes
along the end is not treated here.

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
/-- Let `u` be a `C³` Floer solution on an open set `U` containing the part `±s > a` of the end
`q`, for some `a ≥ T₀`. Beyond `a`, the end `q` of `u`, read in the positive end chart, is a `C³`
Floer half-cylinder of period one in `t`, for the end Hamiltonian `H'_q` and the cylindrical
structures `J_q(±t)`. -/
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
    {a : ℝ} (haT : T₀ ≤ a) (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u ∘ positiveEndChart q) (Ioi a ×ˢ univ) ∧
      (∀ s, a < s → Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1) ∧
      ∀ z ∈ Ioi a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (q.endSign * z.2) ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  refine ⟨hu.comp (contDiff_positiveEndChart q 3).contMDiff.contMDiffOn fun z hz ↦ haU z hz.1,
    fun _ _ _ ↦ by simp only [comp_apply, positiveEndChart_add_one], fun z hz ↦ ?_⟩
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
  obtain ⟨hv, hvper, hvfl⟩ := positiveEndChart_halfCylinder_of_cylindrical q hKH hH
    (hHs.of_le (by norm_num)) hJe hU hu hfloer (le_max_left _ _) haU'
  have hvE := ne_top_of_le_ne_top hE
    (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen q hKH hH
      (fun t ↦ (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num))
      hU (hu.mdifferentiableOn (by norm_num)) (le_max_left _ _) haU')
  -- In the positive end chart the data are `H'_q(t) dt` and `J_q(±t)`, `C²` in the charts of `M`,
  -- so the end has bounded derivative, which is the missing hypothesis of the end theorem.
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_fderiv_comp_le_of_floer
    (contMDiff_uncurry_positiveEndHamiltonian (hHs.of_le (by norm_num)))
    (periodic_positiveEndHamiltonian hH)
    (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_endSign_mul q (hJq α))
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_positiveEndHamiltonian (n := 2) hHs univ)
    he he_inj hde hc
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


/-! ### Sequences of solutions along which no energy escapes -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- If the energy of the solutions `u_k` over the part `±s > R` of the end `q` in `U` is
eventually small for large `R`, then so is their energy along the end read in the positive end
chart, for the end Hamiltonian `H'_q`. -/
private theorem exists_eventually_setLIntegral_comp_positiveEndChart_lt (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u k) U)
    {a : ℝ} (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in U ∩ {z | R < (positiveEndCoord q z).1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u k) z) < ENNReal.ofReal δ) :
    ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi R ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ := by
  intro δ hδ
  obtain ⟨R₁, hR₁⟩ := hE δ hδ
  set R := max R₁ (max T₀ (max a 0))
  -- The part of the end beyond `R` in `U ∩ S`, an open set containing `φ'_q(ζ)` for `ζ.1 > R`.
  set U' := (U ∩ thricePuncturedSphereReal) ∩ (fun z ↦ (positiveEndCoord q z).1) ⁻¹' Ioi R
  have hU' : IsOpen U' := ContinuousOn.isOpen_inter_preimage (fun z hz ↦
    (continuousAt_fst_positiveEndCoord q
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz.2) q)).continuousWithinAt)
    (hU.inter isOpen_thricePuncturedSphereReal) isOpen_Ioi
  have hR₀ : max T₀ (max a 0) ≤ R := le_max_right R₁ _
  have hR : a ≤ R ∧ 0 ≤ R :=
    ⟨(le_max_left a 0).trans ((le_max_right T₀ _).trans hR₀),
      (le_max_right a 0).trans ((le_max_right T₀ _).trans hR₀)⟩
  have haU' (ζ : ℝ × ℝ) (hζ : R < ζ.1) : positiveEndChart q ζ ∈ U' :=
    ⟨⟨haU ζ (hR.1.trans_lt hζ), positiveEndChart_mem_thricePuncturedSphereReal
      (hR.2.trans_lt hζ)⟩, by simpa only [mem_preimage, fst_positiveEndCoord_positiveEndChart]⟩
  refine ⟨R, hR₁.mono fun k hk ↦ lt_of_le_of_lt ?_ hk⟩
  calc _ ≤ ∫⁻ z in U', ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u k) z) :=
        setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_isOpen q hKH hH hHd hU'
          ((hu k).mono fun z hz ↦ hz.1.1) ((le_max_left T₀ _).trans hR₀) haU'
    _ ≤ _ := by
        refine lintegral_mono_set fun z hz ↦ ⟨hz.1.1, ?_⟩
        exact (le_max_left _ _).trans_lt hz.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- The data of `IsNondegenerate.tendstoUniformlyOn_Ici_comp_positiveEndChart_of_floer` read in
the positive end chart: beyond a height, the ends of the `u_k` are Floer half-cylinders for the end
Hamiltonian `H'_q` and the structures `J_q(±t)`, the orbits of `H'_q` are isolated, and no energy
escapes along these half-cylinders. -/
private theorem floer_comp_positiveEndChart_of_cylindrical (q : Puncture)
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x)
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) U)
    (hfloer : ∀ k, ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {a : ℝ} (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in U ∩ {z | R < (positiveEndCoord q z).1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u k) z) < ENNReal.ofReal δ) :
    (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k ∘ positiveEndChart q) (Ioi (max T₀ a) ×ˢ univ) ∧
      (∀ s ∈ Ioi (max T₀ a), Periodic (fun t ↦ (u k ∘ positiveEndChart q) (s, t)) 1) ∧
      ∀ z ∈ Ioi (max T₀ a) ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (q.endSign * z.2) ((u k ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u k ∘ positiveEndChart q) z).toLinearMap) ∧
    (∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1, x' 0 = y → x' = x) ∧
    ∀ δ > 0, ∃ R, ∀ᶠ k in atTop, ∫⁻ z in Ioi R ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have haU' (ζ : ℝ × ℝ) (hζ : max T₀ a < ζ.1) : positiveEndChart q ζ ∈ U :=
    haU ζ ((le_max_right _ _).trans_lt hζ)
  -- The orbits of `H'_q` are those of `H_q` read with the time `±t`, so they are isolated too.
  have hiso' := forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq (B := univ)
    fun y hy _ ↦ (hiso y hy).mono fun _ hp y' hy' _ ↦ hp y' hy'
  refine ⟨fun k ↦ ?_, fun x hx ↦ (hiso' x hx fun _ ↦ mem_univ _).mono fun _ hp x' hx' ↦
      hp x' hx' fun _ ↦ mem_univ _,
    exists_eventually_setLIntegral_comp_positiveEndChart_lt q hKH hH hHd hU
      (fun k ↦ (hu k).mdifferentiableOn (by norm_num)) haU hE⟩
  obtain ⟨h₁, h₂, h₃⟩ := positiveEndChart_halfCylinder_of_cylindrical q hKH hH
    (hHs.of_le (by norm_num)) hJe hU (hu k) (hfloer k) (le_max_left _ _) haU'
  exact ⟨h₁, fun s hs ↦ h₂ s hs, h₃⟩

/-- **Without energy escaping along an end, Floer pairs of pants converge uniformly along it.** Let
`ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, `K` equal to `H_q(t) dt`
beyond `T₀` on an end `q` for a `1`-periodic `C³` Hamiltonian `H_q` all of whose `1`-periodic
orbits `y` are isolated at `t = 0`, as nondegenerate orbits are
(`IsNondegenerate.forall_mem_periodicSolutions_hamiltonianVectorField_eventually_eq`), and let the
structures `J(z, x)` be end structures beyond `T₀`,
`J(φ_q(±s, t), x) = J_q(t, x)` for `s ≥ T₀`, with `J_q` `C²` in the charts of `M` and uniformly
tame with respect to a `C¹` injective map `e : M → F` with injective differential into a
finite-dimensional normed space, `c ‖d e v‖² ≤ ω(v, J_q(t, x) v)` with `c > 0`.

Let `u_k` be `C³` solutions of `(du - X_K)^{0,1} = 0` on an open set `U` containing the part
`±s > a` of the end `q`, such that no energy escapes along the end: for every `δ > 0` there is `R`
such that the energy of `u_k` over the part `±s > R` of the end in `U` is less than `δ` for all
large `k`. Suppose that the maps `e ∘ u_k` converge locally uniformly to `e ∘ v` on a set `V`
containing the part `±s > R₀` of the end, as the solutions of Gromov–Floer compactness do off
their bubbling points, and that the end loops `t ↦ e(v(φ_q(±s, t)))` converge uniformly as
`s → ∞`, as they do for every limit of Floer pairs of pants
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_atTop_of_floer_of_finset`). Then for
every `R > R₀` the maps `e ∘ u_k ∘ φ'_q` converge to `e ∘ v ∘ φ'_q` uniformly on
`[R, ∞) × [0, 1]`, for the positive end chart `φ'_q(s, t) = φ_q(±s, ±t)`. -/
theorem tendstoUniformlyOn_Ici_comp_positiveEndChart_of_floer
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
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) U)
    (hfloer : ∀ k, ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {a : ℝ} (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in U ∩ {z | R < (positiveEndCoord q z).1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u k) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} {V : Set (ℝ × ℝ)}
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop V)
    {R₀ : ℝ} (hV : ∀ ζ : ℝ × ℝ, R₀ < ζ.1 → positiveEndChart q ζ ∈ V)
    {y : ℝ → M}
    (hv : TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop)
    {R : ℝ} (hR : R₀ < R) :
    TendstoUniformlyOn (fun k z ↦ e (u k (positiveEndChart q z)))
      (fun z ↦ e (v (positiveEndChart q z))) atTop (Ici R ×ˢ Icc 0 1) := by
  obtain ⟨hhalf, hiso', hE'⟩ :=
    floer_comp_positiveEndChart_of_cylindrical q hKH hH hHs hJe hiso hU hu hfloer haU hE
  exact tendstoUniformlyOn_Ici_of_floer hω (contMDiff_uncurry_positiveEndHamiltonian
    (hHs.of_le (by norm_num))) (periodic_positiveEndHamiltonian hH)
    (J := fun t ↦ Jq (q.endSign * t))
    (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_endSign_mul q (hJq α))
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_positiveEndHamiltonian (n := 2) hHs univ)
    he he_inj hde hc (fun t ↦ hJc (q.endSign * t)) hiso' (fun k ↦ (hhalf k).1)
    (fun k s hs ↦ (hhalf k).2.1 s hs) (fun k ↦ (hhalf k).2.2) hE'
    (hloc.comp (positiveEndChart q) (fun ζ hζ ↦ hV ζ hζ.1)
      (contDiff_positiveEndChart q 0).continuous.continuousOn)
    (tendstoUniformly_comp_positiveEndChart (u := fun z ↦ e (v z)) hv).tendstoUniformlyOn hR

/-- **Without energy escaping along an end, Floer pairs of pants eventually have the asymptotic
orbit of their limit at that end.** Under the hypotheses of
`IsNondegenerate.tendstoUniformlyOn_Ici_comp_positiveEndChart_of_floer`, let the end loops of the
limit `v` converge to a `1`-periodic orbit `y` of `H_q`, and let the end loops
`t ↦ u_k(φ_q(±s, t))` of each solution converge, as `s → ∞`, to a `1`-periodic orbit `y_k` of
`H_q`, uniformly after applying `e`. Then `y_k = y` for all large `k`: when no energy escapes along
the end, no Floer cylinder breaks off there, and the solutions are pairs of pants with the same
asymptotic orbit at `q` as their limit. -/
theorem eventually_eq_of_floer_endChart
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
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) U)
    (hfloer : ∀ k, ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {a : ℝ} (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (hE : ∀ δ > 0, ∃ R, ∀ᶠ k in atTop,
      ∫⁻ z in U ∩ {z | R < (positiveEndCoord q z).1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (u k) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M} {V : Set (ℝ × ℝ)}
    (hloc : TendstoLocallyUniformlyOn (fun k z ↦ e (u k z)) (fun z ↦ e (v z)) atTop V)
    {R₀ : ℝ} (hV : ∀ ζ : ℝ × ℝ, R₀ < ζ.1 → positiveEndChart q ζ ∈ V)
    {y : ℝ → M}
    (hv : TendstoUniformly (fun s t ↦ e (v (endChart q (q.endSign * s, t)))) (e ∘ y) atTop)
    (hy : y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1)
    {y' : ℕ → ℝ → M}
    (hy' : ∀ k, y' k ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1)
    (huy : ∀ k, TendstoUniformly (fun s t ↦ e (u k (endChart q (q.endSign * s, t)))) (e ∘ y' k)
      atTop) :
    ∀ᶠ k in atTop, y' k = y := by
  obtain ⟨hhalf, hiso', hE'⟩ :=
    floer_comp_positiveEndChart_of_cylindrical q hKH hH hHs hJe hiso hU hu hfloer haU hE
  -- Beyond `R₀` the loops of `e ∘ u_k ∘ φ'_q` converge to those of `e ∘ v ∘ φ'_q` at each height.
  have hloc' : TendstoLocallyUniformlyOn (fun k z ↦ e ((u k ∘ positiveEndChart q) z))
      (fun z ↦ e ((v ∘ positiveEndChart q) z)) atTop (Ioi R₀ ×ˢ univ) :=
    hloc.comp (positiveEndChart q) (fun ζ hζ ↦ hV ζ hζ.1)
      (contDiff_positiveEndChart q 0).continuous.continuousOn
  have hconv : ∃ᶠ s in atTop, TendstoUniformlyOn (fun k t ↦ e ((u k ∘ positiveEndChart q) (s, t)))
      (fun t ↦ e ((v ∘ positiveEndChart q) (s, t))) atTop (Icc 0 1) :=
    ((eventually_gt_atTop R₀).mono fun s hs ↦
      hloc'.tendstoUniformlyOn_slice_right isCompact_Icc fun t _ ↦ ⟨hs, mem_univ t⟩).frequently
  -- In the positive end chart the orbits are read with the time `±t` of the end.
  have hrev (x : ℝ → M) : (fun t ↦ (fun r ↦ x (q.endSign * r)) (q.endSign * t)) = x :=
    funext fun t ↦ by simp only [endSign_mul_endSign_mul]
  have hmem {x : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) :
      (fun t ↦ x (q.endSign * t)) ∈
        periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 :=
    mem_periodicSolutions_positiveEndHamiltonian_iff.2 (by rwa [hrev])
  have h := eventually_eq_of_floer_atTop hω (contMDiff_uncurry_positiveEndHamiltonian
    (hHs.of_le (by norm_num))) (periodic_positiveEndHamiltonian hH)
    (J := fun t ↦ Jq (q.endSign * t))
    (fun α ↦ Floer.contDiffOn_almostComplexInChartAt_endSign_mul q (hJq α))
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_positiveEndHamiltonian (n := 2) hHs univ)
    he he_inj hde hc (fun t ↦ hJc (q.endSign * t)) hiso' (fun k ↦ (hhalf k).1)
    (fun k s hs ↦ (hhalf k).2.1 s hs) (fun k ↦ (hhalf k).2.2) hE' hconv (hmem hy)
    (tendstoUniformly_comp_positiveEndChart (u := fun z ↦ e (v z)) hv).tendstoUniformlyOn
    (fun k ↦ hmem (hy' k))
    (fun k ↦ (tendstoUniformly_comp_positiveEndChart (u := fun z ↦ e (u k z))
      (huy k)).tendstoUniformlyOn)
  refine h.mono fun k hk ↦ ?_
  rw [← hrev (y' k), ← hrev y, hk]

end TauCeti.SmoothTwoForm.IsNondegenerate
