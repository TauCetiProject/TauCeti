/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Breaking
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Topology.Separation.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Matching the levels along the ends of the associativity family with its end orbits

The associativity of the pair-of-pants product compares the two compositions `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through the one-parameter family of Floer data
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`, `τ ∈ ℝ`, on spheres with three
input ends at the moving punctures `c τ i = associativityCenter f τ i`, of scales
`a τ i = associativityScale f τ i`, for the plumbing factor `f = e^{-2πL} / 4`, and output end at
`∞`. Let `uₖ` be Floer solutions for parameters `τₖ` in a closed manifold `M`, whose structures are
end structures beyond a common height `T₀` of an end. Along the ends, energy may escape, and
Floer cylinders break off: read at heights `Rₖ → ∞` of the end, the solutions converge to a level
`g` (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Associativity.Breaking`). For the
limit configuration to be a broken solution, the levels must be joined at orbits. This file proves
the matching conditions along the four ends, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, assuming that every one-periodic orbit of the end
Hamiltonian is nondegenerate.

* **The input ends.** The input end `i` moves with `τ`, and is read through its end lift
  `ψₖ(z) = c τₖ i + a τₖ i φ₀(z)`, in whose coordinates it is a Floer half-cylinder of `H_i(t) dt`
  and of the end structures `J_i(t)` beyond the height `max T₀ 2`. The limit of the solutions along
  the end is therefore a map `v` of the half-cylinder, the limit of the readings `uₖ ∘ ψₖ`.
  - If no energy is lost along the neck between the heights `ρ` and `Rₖ - ρ` and the loops of `v`
    converge to an orbit `x` as `s → ∞`, then the loops of the level `g` at the heights `Rₖ`
    converge to `x` as `s → -∞`
    (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_associativityPerturbation`), and
    conversely
    (`tendstoUniformlyOn_realChart_associativityPerturbation_of_tendstoUniformlyOn_atBot`).
  - If every `uₖ` converges along the end to the same orbit `x`, and no energy is lost beyond the
    heights `Rₖ`, then the loops of `g` converge to `x` as `s → ∞`
    (`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_associativityPerturbation`).
  - If every `uₖ` converges along the end to the same orbit `x`, and no energy is lost along the
    whole end, then the loops of `v` converge to `x`
    (`tendstoUniformlyOn_realChart_associativityPerturbation_of_forall_tendstoUniformlyOn`).
* **The output end.** Read in its positive end chart `φ'_∞(ζ) = φ_∞(-ζ)`, the output end is a
  Floer half-cylinder of the reversed Hamiltonian `-Hout(-t)` and the structures `J_∞(-t)` beyond
  `max T₀ 2`, and the same four conditions hold
  (`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_associativityPerturbation`,
  `tendstoUniformlyOn_endChart_associativityPerturbation_of_tendstoUniformlyOn_atBot`,
  `tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_associativityPerturbation`
  and
  `tendstoUniformlyOn_endChart_associativityPerturbation_of_forall_tendstoUniformlyOn`).

Convergence is uniform in `t ∈ [0, 1]` after applying an injective immersion `e : M → F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to `v` and to `g` is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. These are the matching conditions
for Floer cylinders of `TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`, applied
to the readings of the end. Neither the parameters `τₖ` nor the energies of the solutions need to
be bounded: beyond the height `max T₀ 2` every member of the family is the end datum.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace E' M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

/-! ### Ends read through affine maps -/

omit [FiniteDimensional ℝ F] in
/-- The data `H'(t) dt` and `J_q(t)` of a cylindrical end satisfy the hypotheses of the matching
conditions for Floer cylinders: `H'` is `C²`, the data read on the cylinder are `C²` in the charts
of `M`, the structures are uniformly tame through `e`, and the one-periodic orbits of `H'` are
isolated. -/
private theorem cylinderData (hω : ω.IsNondegenerate)
    {H' : ℝ → M → ℝ} (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H'))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H' t)) 0 1) (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry H') ∧
      (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ H' z.2)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v)) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H' t)) 1,
          x' 0 = y → x' = x := by
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 2)
      hHs hJq α
  -- The structures `J_q(t)` are uniformly tame, by periodicity in `t`.
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos hJqp
    isCompact_univ (fun α _ ↦ (hJq α).continuousOn.mono fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t _ x _ ↦ hJqt t x) he
  -- Nondegenerate orbits are isolated.
  have : T2Space M := .of_injective_continuous he_inj he.continuous
  exact ⟨hHs.of_le (by norm_num), fun α ↦ (hcyl α).1, fun α ↦ (hcyl α).2,
    ⟨c, hc, fun t x v ↦ hJc t x (mem_univ x) v⟩, fun x hx ↦
      hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq
        (hHs.of_le (by norm_num)) hx (hnd x hx)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- An end of `q` read through an affine map `A(w) = c + a w`, `a ≠ 0`, and the positive end chart
`φ'_q`. If the datum `w ↦ K(A w) ∘ (a ·)` is `H_q(t) dt` beyond `T`, `A` sends the part `s > T` of
`φ'_q` into an open set `U`, `u` is a `C³` solution of the Floer equation for `K` and `J` on `U`,
and `J` is `J_q(t)` beyond `T` on the end read through `A`, then the reading `u ∘ A ∘ φ'_q` is `C³`
on `s > T`, of period one in `t`, and solves the Floer equation of the end Hamiltonian `H'_q(t) dt`
and the structures `J_q(t)` there. -/
private theorem reading {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {q : Puncture}
    {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s → J (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) x =
      Jq t x)
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 ((u ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q)
        (Ioi T ×ˢ univ) ∧
      (∀ s, Periodic
        (fun t ↦ ((u ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) (s, t)) 1) ∧
      ∀ z : ℝ × ℝ, T < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 (((u ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          ((u ∘ realChart fun w ↦ c + a * w) ∘ positiveEndChart q) z).toLinearMap := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  obtain ⟨hmaps, hd, hcomp⟩ :=
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul ha hHd hKH hU hUq
      (by norm_num) hu
  refine ⟨hcomp.comp (contDiff_positiveEndChart q 3).contMDiff.contMDiffOn
    fun z hz ↦ positiveEndChart_mem_endRegion q hz.1,
    fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one], fun z hz ↦ ?_⟩
  -- Read through `A`, `u` solves the Floer equation for the datum read through `A` on the end,
  -- and read through the positive end chart, the half-cylinder equation.
  have hmem := positiveEndChart_mem_endRegion q hz
  obtain ⟨hvz, hK1, hKI⟩ := hd _ (mem_image_of_mem _ hmem)
  have hsymm := TauCeti.Complex.equivRealProdCLM_symm_realChart (fun w ↦ c + a * w)
    (positiveEndChart q z)
  have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd hz.le
    ((hcomp.contMDiffAt ((isOpen_endRegion q T).mem_nhds hmem)).mdifferentiableAt
      (by norm_num))
    (isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul hvz
      (by simpa only [hsymm] using hK1) (by simpa only [hsymm] using hKI) (hfl _ (hmaps hmem)))
  have hJz : J (realChart (fun w ↦ c + a * w) (positiveEndChart q z)) = Jq z.2 :=
    funext fun x ↦ by simpa only [Prod.mk.eta] using hJq z.1 z.2 x hz.le
  rwa [hJz] at h

/-! ### The ends of the associativity family -/

variable {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ} {L : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **An input end of the associativity family is a Floer half-cylinder.** Let `L > 2`, let `H_i` be
`C¹` and of period one, and let `u` be a `C³` solution of the Floer equation for `K_τ` and
structures `J` on the plane minus the punctures of `τ`, where `J` is `J_i(t)` beyond `T₀` on the
input end `i` read through its end lift `ψ(z) = c τ i + a τ i φ₀(z)`. Then the reading `u ∘ ψ` is
`C³` on `s > max T₀ 2`, of period one in `t`, and solves there the Floer equation of `H_i(t) dt`
and the structures `J_i(t)`. -/
private theorem inputReading {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hL : 2 < L) (τ : ℝ)
    {T₀ : ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
          x = Jin t x)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun w ↦ u (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) w))
        (Ioi (max T₀ 2) ×ˢ univ) ∧
      (∀ s, Periodic (fun t ↦ u (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
            (s, t))) 1) ∧
      ∀ z : ℝ × ℝ, max T₀ 2 < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jin z.2 (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H i w.2) (fun w ↦ u (realChart (fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) w))
          z).toLinearMap := by
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond `max T₀ 2` the datum is `H_i(t) dt` on the moved end, the structures are those of the
  -- end, and the moved end avoids the punctures.
  have hUq (ζ : ℝ × ℝ) (hζ : max T₀ 2 < ζ.1) :
      realChart (fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * w) (positiveEndChart .zero ζ) ∈
          {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} := by
    rw [realChart_add_mul_positiveEndChart_zero]
    exact equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
      (by linarith [le_max_right T₀ 2])
  have hJq (s t : ℝ) (x : M) (hs : max T₀ 2 ≤ s) :
      J (realChart (fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * w)
          (positiveEndChart .zero (s, t))) x = Jin t x := by
    rw [realChart_add_mul_positiveEndChart_zero]
    exact hJe s t x ((le_max_left T₀ 2).trans hs)
  have h := reading (H := fun _ ↦ H i) (q := .zero) (ha i)
    (fun w x hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm (G := G)
      (G' := G') (Hout := Hout) hL τ hH ((le_max_right T₀ 2).trans hw) x)
    hH hHs (isOpen_forall_ne equivRealProdCLM.symm.continuous) hUq hu hJq hfl
  -- Read through `w ↦ c τ i + a τ i w` and the positive end chart of `0`, the end is read
  -- through its end lift, and the end Hamiltonian of the input end `0` is `H_i`.
  have hF : (u ∘ realChart fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
      associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * w) ∘ positiveEndChart .zero =
        fun w ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) w) :=
    funext fun ζ ↦ by simp only [comp_apply, realChart_add_mul_positiveEndChart_zero]
  rw [hF, positiveEndHamiltonian_of_endSign_eq_one (fun _ ↦ H i) Puncture.endSign_zero] at h
  exact h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- **The output end of the associativity family is a Floer half-cylinder.** Let `L > 2`, let
`Hout` be `C¹` and of period one, and let `u` be a `C³` solution of the Floer equation for `K_τ` and
structures `J` on the plane minus the punctures of `τ`, where `J` is `J_∞(t)` beyond `T₀` on the
output end read through `(s, t) ↦ φ_∞(-s, t)`. Then the reading `ζ ↦ u(φ_∞(-ζ))` in the positive end
chart is `C³` on `s > max T₀ 2`, of period one in `t`, and solves there the
Floer equation of the reversed Hamiltonian `-Hout(-t)` and the structures `J_∞(-t)`. -/
private theorem outputReading (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hL : 2 < L) (τ : ℝ)
    {T₀ : ℝ} {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hfl : ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun w ↦ u (endChart .inf (-w))) (Ioi (max T₀ 2) ×ˢ univ) ∧
      (∀ s, Periodic (fun t ↦ u (endChart .inf (-(s, t)))) 1) ∧
      ∀ z : ℝ × ℝ, max T₀ 2 < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jout (-z.2) (u (endChart .inf (-z))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
          (fun w ↦ u (endChart .inf (-w))) z).toLinearMap := by
  obtain ⟨-, -, hcn⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond `max T₀ 2` the datum is `Hout(t) dt` on the output end, the structures are those of the
  -- end, and the output end avoids the punctures, which lie in the disc of radius `2 e^{2π}`.
  have hUq (ζ : ℝ × ℝ) (hζ : max T₀ 2 < ζ.1) :
      realChart (fun w ↦ 0 + 1 * w) (positiveEndChart .inf ζ) ∈
        {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} := by
    intro j hj
    rw [TauCeti.Complex.realChart_zero_add_one_mul] at hj
    have hne : equivRealProdCLM.symm (positiveEndChart .inf ζ) ≠ 0 := by
      rw [positiveEndChart_apply, ← Puncture.endCenter_inf]
      exact equivRealProdCLM_symm_endChart_ne_endCenter _ _
    have hlt := (lt_fst_positiveEndCoord_inf_iff (r := max T₀ 2) hne).1
      (by rwa [fst_positiveEndCoord_positiveEndChart])
    rw [hj] at hlt
    have hexp : Real.exp (2 * π) ≤ Real.exp (2 * π * max T₀ 2) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, le_max_right T₀ 2])
    linarith [hcn j, norm_nonneg (associativityScale (Real.exp (-(2 * π * L)) / 4) τ j)]
  have hJq (s t : ℝ) (x : M) (hs : max T₀ 2 ≤ s) :
      J (realChart (fun w ↦ 0 + 1 * w) (positiveEndChart .inf (s, t))) x = Jout (-t) x := by
    rw [TauCeti.Complex.realChart_zero_add_one_mul, positiveEndChart_mk, Puncture.endSign_inf,
      neg_one_mul, neg_one_mul]
    exact hJe s (-t) x ((le_max_left T₀ 2).trans hs)
  have h := reading (H := fun _ ↦ Hout) (q := .inf) (c := 0) one_ne_zero
    (fun w x hw ↦ associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf
      (H := H) (G := G) (G' := G') hL τ hHout ((le_max_right T₀ 2).trans hw) x)
    hHout hHouts (isOpen_forall_ne equivRealProdCLM.symm.continuous) hUq hu hJq hfl
  -- Read through the identity, the end is read in its positive end chart, and the end
  -- Hamiltonian of the output end is `-Hout(-t)`.
  have hF : (u ∘ realChart fun w ↦ 0 + 1 * w) ∘ positiveEndChart .inf =
      fun w ↦ u (endChart .inf (-w)) :=
    funext fun ζ ↦ by simp only [comp_apply, TauCeti.Complex.realChart_zero_add_one_mul,
      positiveEndChart_apply, Puncture.endSign_inf, neg_one_smul]
  rw [hF, positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout) Puncture.endSign_inf] at h
  exact h

omit [FiniteDimensional ℝ F] in
/-- The end data `-Hout(-t) dt` and `J_∞(-t)` of the output end, read in its positive end chart,
satisfy the hypotheses of the matching conditions for Floer cylinders, when `Hout` is `C³` and of
period one and `J_∞(t)` is of period one, tamed by `ω` and `C²` in the charts of `M`. -/
private theorem outputCylinderData (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout))
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJper : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0)) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 2 (uncurry fun t y ↦ -Hout (-t) y) ∧
      Periodic (fun t y ↦ -Hout (-t) y) 1 ∧
      (∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jout (-z.2))
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ α, ContDiffOn ℝ 2
        (ω.hamiltonianVectorFieldInChartAt α fun z : ℝ × ℝ ↦ fun y ↦ -Hout (-z.2) y)
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∃ c > 0, ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jout (-t) x v)) ∧
      ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
        ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1, x' 0 = y → x' = x := by
  -- The reversed Hamiltonian is the end Hamiltonian of the output end, and the reversed structures
  -- are the structures `J_∞` composed with `t ↦ -t`.
  obtain ⟨hH₂, hJ, hX, hc, hiso⟩ := cylinderData hω (H' := fun t y ↦ -Hout (-t) y)
    (Jq := fun t ↦ Jout (-t)) (by
      simpa only [positiveEndHamiltonian_of_endSign_eq_neg_one (fun _ ↦ Hout) Puncture.endSign_inf]
        using contMDiff_uncurry_positiveEndHamiltonian (H := fun _ ↦ Hout) (q := .inf) hHouts)
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := fun t : ℝ ↦ -t) (hJout α) contDiff_neg
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJt (-t) x) hJper.comp_neg he he_inj hnd
  exact ⟨hH₂, fun t ↦ funext fun y ↦ by simp only [neg_add, ← sub_eq_add_neg, hHout.sub_eq], hJ,
    hX, hc, hiso⟩

/-! ### The input ends -/

/-- **The first level along an input end of the associativity family starts at the end orbit of
the limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `L > 2`, let `H_i` be
`C³` and of period one, with every one-periodic orbit nondegenerate, and let `J_i(t)` be structures
on the tangent spaces of `M`, of period one, tamed by `ω` and `C²` in the charts of `M`. Let
`e : M → F` be an injective `C¹` map with injective differential into a finite-dimensional normed
space.

Let `uₖ` be `C³` solutions of the Floer equation for `K_{τₖ}` and structures `Jₖ` on the plane
minus the punctures of `τₖ`, where `Jₖ` is `J_i(t)` beyond `T₀` on the input end `i` read through
its end lift `ψₖ(z) = c τₖ i + a τₖ i φ₀(z)`. Let `Rₖ → ∞`, and suppose that no energy is lost
along the necks between the heights `ρ` and `Rₖ - ρ`: for every `δ > 0` there is `ρ` such that the
energy of `uₖ ∘ ψₖ` for the datum `H_i(t) dt` over `(ρ, Rₖ - ρ) × [0, 1]` is eventually less than
`δ`. Let `e(uₖ(ψₖ(s, t))) → e(v(s, t))` for all large `s`, and `e(uₖ(ψₖ(s + Rₖ, t))) → e(g(s, t))`
for all `s` close enough to `-∞`, for `t ∈ [0, 1]`. If the loops of `v` converge uniformly to
`e ∘ x` as `s → ∞`, then the loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_associativityPerturbation
    (hω : ω.IsNondegenerate) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hL : 2 < L)
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJin : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jin) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jin t x)) (hJper : Periodic Jin 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0))
    {τ : ℕ → ℝ} {T₀ : ℝ} {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
          (s, t)) x = Jin t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (fun w ↦
        u k (realChart (fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
              w)) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
            (s, t)))) atTop
        (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
            (s + R k, t)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ := cylinderData hω hHs hJin hJt hJper he he_inj hnd
  have hr (k : ℕ) := inputReading (G := G) (G' := G') hH (hHs.of_le (by norm_num)) hL (τ k)
    (hJe k) (hu k) (hfl k)
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := zero_le_two.trans (le_max_right _ _)
  -- Beyond `T₁` the readings are Floer cylinders of the end data, and the limit along the end is
  -- the level at the constant shift `T₁`.
  refine tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hH hJ hX he he_inj hde hc
    hJc hiso (σ := fun _ ↦ T₁) (σ' := R)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ hs.1) subset_rfl))
    (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z hz.1.1)
    (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
    (g := fun z ↦ v (z.1 + T₁, z.2))
    ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg
    (hvx.comp_tendsto (tendsto_atTop_add_const_right atTop T₁ tendsto_id))
  -- No energy is lost on the neck past the height `T₁`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩

/-- **The limit along an input end of the associativity family ends at the start of the first
level.** Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_associativityPerturbation`, if the loops
of the level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops of the limit `v` of the
readings `uₖ ∘ ψₖ` along the end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_realChart_associativityPerturbation_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hL : 2 < L)
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJin : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jin) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jin t x)) (hJper : Periodic Jin 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0))
    {τ : ℕ → ℝ} {T₀ : ℝ} {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
          (s, t)) x = Jin t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (fun w ↦
        u k (realChart (fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
              w)) z) <
        ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
            (s, t)))) atTop
        (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
            (s + R k, t)))) atTop
        (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ := cylinderData hω hHs hJin hJt hJper he he_inj hnd
  have hr (k : ℕ) := inputReading (G := G) (G' := G') hH (hHs.of_le (by norm_num)) hL (τ k)
    (hJe k) (hu k) (hfl k)
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := zero_le_two.trans (le_max_right _ _)
  -- The limit along the end is the lower level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T₁, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hH hJ hX he he_inj hde
      hc hJc hiso (σ := fun _ ↦ T₁) (σ' := R)
      (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ hs.1) subset_rfl))
      (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z hz.1.1)
      (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
      (g := fun z ↦ v (z.1 + T₁, z.2))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg hgx
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
      (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

/-- **The last level along an input end of the associativity family ends at the end orbit of the
solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_associativityPerturbation`, let `uₖ` be
`C³` solutions whose loops `t ↦ uₖ(ψₖ(s, t))` along the input end `i` all converge uniformly to
`e ∘ x` as `s → ∞`. Let `Rₖ → ∞`, and suppose that no energy is lost beyond the heights `Rₖ`: for
every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ ψₖ` over `(Rₖ + ρ, ∞) × [0, 1]` is
eventually less than `δ`. If `e(uₖ(ψₖ(s + Rₖ, t))) → e(g(s, t))` for all large `s` and
`t ∈ [0, 1]`, then the loops of the level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_associativityPerturbation
    (hω : ω.IsNondegenerate) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hL : 2 < L)
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJin : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jin) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jin t x)) (hJper : Periodic Jin 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0))
    {τ : ℕ → ℝ} {T₀ : ℝ} {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
          (s, t)) x = Jin t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
            (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (fun w ↦
        u k (realChart (fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
              w)) z) <
        ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
            (s + R k, t)))) atTop
        (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ := cylinderData hω hHs hJin hJt hJper he he_inj hnd
  have hr (k : ℕ) := inputReading (G := G) (G' := G') hH (hHs.of_le (by norm_num)) hL (τ k)
    (hJe k) (hu k) (hfl k)
  set T₁ := max T₀ 2
  -- The shifts `max Rₖ T₁` lie beyond the height `T₁`, and are eventually the heights `Rₖ`.
  have hRT : ∀ᶠ k in atTop, max (R k) T₁ = R k := (hR.eventually_ge_atTop T₁).mono fun _ hk ↦
    max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hH hJ hX
    he he_inj hde hc hJc hiso (σ' := fun k ↦ max (R k) T₁)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ (le_max_right _ _).trans_lt hs) subset_rfl))
    (fun k s _ ↦ (hr k).2.1 s)
    (fun k z hz ↦ (hr k).2.2 z ((le_max_right _ _).trans_lt hz.1)) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hRT.mono fun k hk ↦ by simp only [hk]))
  -- No energy is lost beyond the shifts, which are eventually the heights `Rₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hRT).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

/-- **Without breaking along an input end, the limit of the associativity family keeps the end
orbit.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_associativityPerturbation`, let `uₖ` be
`C³` solutions whose loops `t ↦ uₖ(ψₖ(s, t))` along the input end `i` all converge uniformly to
`e ∘ x` as `s → ∞`. Suppose that no energy is lost along the end: for every `δ > 0` there is `ρ`
such that the energy of `uₖ ∘ ψₖ` over `(ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(ψₖ(s, t))) → e(v(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of `v` converge
uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_realChart_associativityPerturbation_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i))) (hL : 2 < L)
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJin : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jin) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jin t x)) (hJper : Periodic Jin 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H i t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H i t)) 0 1) (x 0))
    {τ : ℕ → ℝ} {T₀ : ℝ} {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
          (s, t)) x = Jin t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
            (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H i w.2) (fun w ↦
        u k (realChart (fun z ↦
          associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
              w)) z) <
        ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (fun z ↦
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) (τ k) i * zero.cylindricalEndLift z)
            (s, t)))) atTop
        (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ := cylinderData hω hHs hJin hJt hJper he he_inj hnd
  have hr (k : ℕ) := inputReading (G := G) (G' := G') hH (hHs.of_le (by norm_num)) hL (τ k)
    (hJe k) (hu k) (hfl k)
  set T₁ := max T₀ 2
  -- The limit along the end is the level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T₁, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hH hJ hX
      he he_inj hde hc hJc hiso (σ' := fun _ ↦ T₁) (fun k ↦ (hr k).1)
      (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z hz.1) (fun δ hδ ↦ ?_) hux
      (g' := fun z ↦ v (z.1 + T₁, z.2))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv)
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ - T₁, by simpa only [add_sub_cancel] using hρ⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

/-! ### The output end -/

/-- **The first level along the output end of the associativity family starts at the end orbit of
the limit.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, let `L > 2`, let `Hout`
be `C³` and of period one, with every one-periodic orbit of the reversed Hamiltonian `-Hout(-t)`
nondegenerate, and let `J_∞(t)` be structures on the tangent spaces of `M`, of period one, tamed by
`ω` and `C²` in the charts of `M`. Let `e : M → F` be an injective `C¹` map with injective
differential into a finite-dimensional normed space.

Let `uₖ` be `C³` solutions of the Floer equation for `K_{τₖ}` and structures `Jₖ` on the plane
minus the punctures of `τₖ`, where `Jₖ` is `J_∞(t)` beyond `T₀` on the output end read through
`(s, t) ↦ φ_∞(-s, t)`. Read the output end in its positive end chart `φ'_∞(ζ) = φ_∞(-ζ)`. Let
`Rₖ → ∞`, and suppose that no energy is lost along the necks between the heights `ρ` and `Rₖ - ρ`:
for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_∞` for the datum `-Hout(-t) dt` over
`(ρ, Rₖ - ρ) × [0, 1]` is eventually less than `δ`. Let `e(uₖ(φ'_∞(s, t))) → e(v(s, t))` for all
large `s`, and `e(uₖ(φ'_∞(s + Rₖ, t))) → e(g(s, t))` for all `s` close enough to `-∞`, for
`t ∈ [0, 1]`. If the loops of `v` converge uniformly to `e ∘ x` as `s → ∞`, then the loops of the
level `g` converge uniformly to `e ∘ x` as `s → -∞`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_associativityPerturbation
    (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hL : 2 < L)
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJper : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0))
    {τ : ℕ → ℝ} {T₀ : ℝ} {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jout t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
        (fun w ↦ u k (endChart .inf (-w))) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart .inf (-(s, t))))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart .inf (-(s + R k, t))))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    outputCylinderData hω hHout hHouts hJout hJt hJper he he_inj hnd
  have hr (k : ℕ) := outputReading (H := H) (G := G) (G' := G') hHout (hHouts.of_le (by norm_num))
    hL (τ k) (hJe k) (hu k) (hfl k)
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := zero_le_two.trans (le_max_right _ _)
  -- Beyond `T₁` the readings are Floer cylinders of the end data, and the limit along the end is
  -- the level at the constant shift `T₁`.
  refine tendstoUniformlyOn_atBot_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde hc
    hJc hiso (σ := fun _ ↦ T₁) (σ' := R)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ hs.1) subset_rfl))
    (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z hz.1.1)
    (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
    (g := fun z ↦ v (z.1 + T₁, z.2))
    ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg
    (hvx.comp_tendsto (tendsto_atTop_add_const_right atTop T₁ tendsto_id))
  -- No energy is lost on the neck past the height `T₁`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
    (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩

/-- **The limit along the output end of the associativity family ends at the start of the first
level.** Under the hypotheses of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_associativityPerturbation`, if the
loops of the level `g` converge uniformly to `e ∘ x` as `s → -∞`, then the loops of the limit `v`
of the readings `uₖ ∘ φ'_∞` along the output end converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_endChart_associativityPerturbation_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hL : 2 < L)
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJper : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0))
    {τ : ℕ → ℝ} {T₀ : ℝ} {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jout t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
        (fun w ↦ u k (endChart .inf (-w))) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart .inf (-(s, t))))) atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart .inf (-(s + R k, t))))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    outputCylinderData hω hHout hHouts hJout hJt hJper he he_inj hnd
  have hr (k : ℕ) := outputReading (H := H) (G := G) (G' := G') hHout (hHouts.of_le (by norm_num))
    hL (τ k) (hJe k) (hu k) (hfl k)
  set T₁ := max T₀ 2
  have hT₁0 : 0 ≤ T₁ := zero_le_two.trans (le_max_right _ _)
  -- The limit along the end is the lower level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T₁, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_tendsto_sub_atTop hω hH₂ hHper hJ hX he he_inj hde
      hc hJc hiso (σ := fun _ ↦ T₁) (σ' := R)
      (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ hs.1) subset_rfl))
      (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z hz.1.1)
      (tendsto_atTop_add_const_right atTop (-T₁) hR) (fun δ hδ ↦ ?_)
      (g := fun z ↦ v (z.1 + T₁, z.2))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv) hg hgx
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ, hρ.mono fun k hk ↦ (lintegral_mono_set (prod_mono
      (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)).trans_lt hk⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

/-- **The last level along the output end of the associativity family ends at the end orbit of the
solutions.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_associativityPerturbation`, let
`uₖ` be `C³` solutions whose loops `t ↦ uₖ(φ'_∞(s, t))` along the output end all converge uniformly
to `e ∘ x` as `s → ∞`. Let `Rₖ → ∞`, and suppose that no energy is lost beyond the heights `Rₖ`:
for every `δ > 0` there is `ρ` such that the energy of `uₖ ∘ φ'_∞` over `(Rₖ + ρ, ∞) × [0, 1]` is
eventually less than `δ`. If `e(uₖ(φ'_∞(s + Rₖ, t))) → e(g(s, t))` for all large `s` and
`t ∈ [0, 1]`, then the loops of the level `g` converge uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_endChart_associativityPerturbation
    (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hL : 2 < L)
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJper : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0))
    {τ : ℕ → ℝ} {T₀ : ℝ} {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jout t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (endChart .inf (-(s, t)))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
        (fun w ↦ u k (endChart .inf (-w))) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart .inf (-(s + R k, t))))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    outputCylinderData hω hHout hHouts hJout hJt hJper he he_inj hnd
  have hr (k : ℕ) := outputReading (H := H) (G := G) (G' := G') hHout (hHouts.of_le (by norm_num))
    hL (τ k) (hJe k) (hu k) (hfl k)
  set T₁ := max T₀ 2
  -- The shifts `max Rₖ T₁` lie beyond the height `T₁`, and are eventually the heights `Rₖ`.
  have hRT : ∀ᶠ k in atTop, max (R k) T₁ = R k := (hR.eventually_ge_atTop T₁).mono fun _ hk ↦
    max_eq_left hk
  refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
    he he_inj hde hc hJc hiso (σ' := fun k ↦ max (R k) T₁)
    (fun k ↦ (hr k).1.mono (prod_mono (fun s hs ↦ (le_max_right _ _).trans_lt hs) subset_rfl))
    (fun k s _ ↦ (hr k).2.1 s)
    (fun k z hz ↦ (hr k).2.2 z ((le_max_right _ _).trans_lt hz.1)) (fun δ hδ ↦ ?_) hux
    (hg.mono fun s hs t ht ↦ (hs t ht).congr' (hRT.mono fun k hk ↦ by simp only [hk]))
  -- No energy is lost beyond the shifts, which are eventually the heights `Rₖ`.
  obtain ⟨ρ, hρ⟩ := hE δ hδ
  exact ⟨ρ, (hρ.and hRT).mono fun k hk ↦ by simpa only [hk.2] using hk.1⟩

/-- **Without breaking along the output end, the limit of the associativity family keeps the end
orbit.** Under the hypotheses on the data of
`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_endChart_associativityPerturbation`, let
`uₖ` be `C³` solutions whose loops `t ↦ uₖ(φ'_∞(s, t))` along the output end all converge uniformly
to `e ∘ x` as `s → ∞`. Suppose that no energy is lost along the end: for every `δ > 0` there is `ρ`
such that the energy of `uₖ ∘ φ'_∞` over `(ρ, ∞) × [0, 1]` is eventually less than `δ`. If
`e(uₖ(φ'_∞(s, t))) → e(v(s, t))` for all large `s` and `t ∈ [0, 1]`, then the loops of `v` converge
uniformly to `e ∘ x` as `s → ∞`. -/
theorem tendstoUniformlyOn_endChart_associativityPerturbation_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout)) (hL : 2 < L)
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJout : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jout)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jout t x)) (hJper : Periodic Jout 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y)) 0 1) (x 0))
    {τ : ℕ → ℝ} {T₀ : ℝ} {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart .inf (-s, t)) x = Jout t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | ∀ j,
      equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) (τ k) j},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ associativityPerturbation H Hout G G' L (τ k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (endChart .inf (-(s, t)))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -Hout (-w.2) x)
        (fun w ↦ u k (endChart .inf (-w))) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (endChart .inf (-(s, t))))) atTop (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hH₂, hHper, hJ, hX, ⟨c, hc, hJc⟩, hiso⟩ :=
    outputCylinderData hω hHout hHouts hJout hJt hJper he he_inj hnd
  have hr (k : ℕ) := outputReading (H := H) (G := G) (G' := G') hHout (hHouts.of_le (by norm_num))
    hL (τ k) (hJe k) (hu k) (hfl k)
  set T₁ := max T₀ 2
  -- The limit along the end is the level at the constant shift `T₁`, shifted back.
  have hlev : TendstoUniformlyOn (fun s t ↦ e (v (s + T₁, t))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
    refine tendstoUniformlyOn_atTop_of_floer_of_forall_tendstoUniformlyOn_atTop hω hH₂ hHper hJ hX
      he he_inj hde hc hJc hiso (σ' := fun _ ↦ T₁) (fun k ↦ (hr k).1)
      (fun k s _ ↦ (hr k).2.1 s) (fun k z hz ↦ (hr k).2.2 z hz.1) (fun δ hδ ↦ ?_) hux
      (g' := fun z ↦ v (z.1 + T₁, z.2))
      ((tendsto_atTop_add_const_right atTop T₁ tendsto_id).eventually hv)
    obtain ⟨ρ, hρ⟩ := hE δ hδ
    exact ⟨ρ - T₁, by simpa only [add_sub_cancel] using hρ⟩
  simpa only [comp_def, id_eq, neg_add_cancel_right] using
    hlev.comp_tendsto (tendsto_atTop_add_const_right atTop (-T₁) tendsto_id)

end TauCeti.SmoothTwoForm.IsNondegenerate
