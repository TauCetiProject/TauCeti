/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Closed
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness at the long-neck end of the pair-of-pants continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants `S = ℂ ∖ {0, 1}` with continuation necks on their
ends: the perturbations `K_L = TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with
necks at the positions `L_q` from the inner Hamiltonians `G_q` to the outer ones `H_q`, and the
almost complex structures
`J_L = TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every `L_q → ∞` the surface breaks into the pair of pants with the inner data `G`, `J₁` and a
continuation cylinder on each end. This file proves the interior part of Gromov–Floer compactness
at this end of the family, for a closed manifold `M` with a symplectic form `σ` and a
`σ`-compatible base structure `J₀`, with no condition on where the solutions take their values.
Over a compact window of neck positions it is
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Closed`.

The compactness theorem in a closed manifold,
`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset` in the
namespace `TauCeti.SmoothTwoForm` (`TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`), is for
data over a compact window of parameters, while the neck positions `L_q` are unbounded. On each
piece the solutions are read so that the data no longer depend on `L`:

* **The pair of pants.** On the truncation `S_T`, once `T ≤ L_q` on every end, `K_L` and `J_L` are
  the pair-of-pants data of `G` and `J₁`
  (`TauCeti.Floer.pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_forall_le`,
  and `pairOfPantsContinuationAlmostComplex_eq_pairOfPantsAlmostComplex_of_forall_le` in the
  namespace `TauCeti.SmoothTwoForm.Compatible`), as are the data with every neck at `T` there.
* **The necks.** Let `χ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (L_q - c)` be the
  translation along the end `q` which moves the neck at `L_q` to a fixed position `c ≤ L_q`. At the
  points whose signed longitudinal coordinate on `q` is at least `2`, the pullback of `K_L` along
  `χ` is the datum with every neck at `c`
  (`TauCeti.Floer.perturbationPullback_pairOfPantsContinuationPerturbation_endShift`, from
  `TauCeti.Floer.pairOfPantsContinuationPerturbation_endShift`), and so is the structure
  (`TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex_endShift`). There it is
  the continuation datum `C_q(σ - c, t) dt` from `G_q` to `H_q`. Since `χ` is holomorphic, `u ∘ χ`
  solves the Floer equation of these fixed data
  (`isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift_pantsContinuation` in the namespace
  `TauCeti.SmoothTwoForm`), and its energy over a region `Ω` is the energy of `u` over `χ(Ω)`
  (`TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image_endShift_pantsContinuation`).

If `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`, the Floer energy of a solution over any part of `S`
is at most its topological energy plus `∑ q, (B_q + Δ_q)`, whatever the neck positions
(`IsNondegenerate.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le` in the
namespace `TauCeti.SmoothTwoForm`), so the energy of each piece is bounded uniformly in `L`. As in
`TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`, sizes in `M` are measured through an
injective differentiable map `e : M → F` into a normed space, such as the Whitney embedding, with
the limit structures uniformly tame with respect to `e` and the pushforwards through `e` of the
Hamiltonian vector fields of the limit data bounded.

## Main results

In the namespace `TauCeti.SmoothTwoForm.Compatible`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation`:
  on an open subset of a compact window of the truncation `S_T`, solutions for neck positions
  `L_k q ≥ T` converge off finitely many bubbling points, for the pair-of-pants data of `G`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_pantsContinuation`:
  on an open subset of a compact window of the end `q` beyond its collar, the translated solutions
  `u_k ∘ χ_{q, L_k q - c}` converge off finitely many bubbling points, for the data with every
  neck at `c`.
* `exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_longNeck`:
  a single subsequence along which the solutions converge on the pair of pants and the translated
  solutions converge on all three necks.

In each case the neck positions need not be bounded. The parts of the ends between the
truncation and the translated windows, where Floer cylinders of the inner Hamiltonians break off,
the bubbles at the bubbling points and the regularity of the limits are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 10.9 (gluing and the limits of glued domains).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart realChart_injective
  det_fderiv_realChart_nonneg)

namespace TauCeti.Floer

/-- **The necks of the continuation family in fixed coordinates.** Let
`χ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (L q - c)` be the translation along the end
`q` moving the neck at `L q` to the position `c ≤ L q`. At every point whose signed longitudinal
coordinate on `q` is at least `2`, the pullback along `χ` of the datum with neck positions `L` is
the datum with every neck at `c`. -/
theorem perturbationPullback_pairOfPantsContinuationPerturbation_endShift {M : Type*}
    {G H : Puncture → ℝ → M → ℝ} {L : Puncture → ℝ} {q : Puncture} (hG : Periodic (G q) 1)
    (hH : Periodic (H q) 1) {c : ℝ} (hc : c ≤ L q) {w : ℝ × ℝ}
    (hw : 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) (v : ℝ × ℝ) (x : M) :
    perturbationPullback (realChart (q.endShift (L q - c)))
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (equivRealProdCLM.symm z) x Complex.I) v w x =
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) x
        (equivRealProdCLM.symm v) := by
  rw [perturbationPullback_realChart _ (q.hasDerivAt_endShift _ _)]
  exact pairOfPantsContinuationPerturbation_endShift hG hH hc hw x _

/-- A point of the plane whose signed longitudinal coordinate on an end is at least `2` lies in the
pair of pants `S`, and so does its translate by `ℓ ≥ 0` along that end. -/
private theorem mem_thricePuncturedSphereReal_and_realChart_endShift_mem {q : Puncture} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) {w : ℝ × ℝ} (hw : 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) :
    w ∈ thricePuncturedSphereReal ∧
      realChart (q.endShift ℓ) w ∈ thricePuncturedSphereReal := by
  have hσ : q.endSign * (q.endCoord (equivRealProdCLM.symm (realChart (q.endShift ℓ) w))).re =
      q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re + ℓ := by
    rw [equivRealProdCLM_symm_realChart, q.endSign_mul_re_endCoord_endShift ℓ
      (q.ne_endCenter_of_endSign_mul_re_endCoord_pos (by linarith))]
  exact ⟨q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (by linarith),
    q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (by rw [hσ]; linarith)⟩

/-- On the truncation `S_T`, once every neck is at `T` or beyond, the components of the datum with
continuation necks are those of the pair-of-pants datum of the inner Hamiltonians. -/
private theorem pairOfPantsContinuationPerturbation_components_eq_of_mem_truncation {M : Type*}
    {G H : Puncture → ℝ → M → ℝ} {L : Puncture → ℝ} {T : ℝ} (hL : ∀ q, T ≤ L q) {z : ℝ × ℝ}
    (hz : equivRealProdCLM.symm z ∈ truncation T) (v : ℂ) :
    (fun x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x v) =
      fun x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x v :=
  funext fun x ↦ by
    rw [pairOfPantsContinuationPerturbation_eq_pairOfPantsPerturbation_of_forall_le
      fun q ↦ ((mem_truncation.1 hz).2.2 q).trans (hL q)]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I ⊤ M] {G H : Puncture → ℝ → M → ℝ} {L : Puncture → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ⊤ M] in
/-- At a point of `S`, the components of the datum with continuation necks are differentiable in
the target point, for `C¹` inner and outer Hamiltonians. -/
private theorem mdifferentiableAt_pairOfPantsContinuationPerturbation_target
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (L : Puncture → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : M) (v : ℂ) :
    MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) y v) x :=
  ((contMDiffAt_uncurry_pairOfPantsContinuationPerturbation hG hH hGs hHs L hz x v).comp x
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero

omit [FiniteDimensional ℝ E] in
/-- **The Floer equation on the necks of the continuation family.** Let
`χ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (L q - c)` be the translation moving the
neck at `L q` to the position `c ≤ L q`. At a point `w` whose signed longitudinal coordinate on the
end `q` is at least `2`, if `u : ℝ × ℝ → M` solves the Floer equation of the datum with neck
positions `L` at `χ(w)` for a structure `J`, then `u ∘ χ` solves at `w` the Floer equation of the
datum with every neck at `c`, for the same structure. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift_pantsContinuation
    (ω : SmoothTwoForm I M) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {q : Puncture} {c : ℝ}
    (hc : c ≤ L q) {w : ℝ × ℝ} (hw : 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    {u : ℝ × ℝ → M} (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.endShift (L q - c)) w))
    {J : AlmostComplexStructure (TangentSpace I (u (realChart (q.endShift (L q - c)) w)))}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I)
        u (realChart (q.endShift (L q - c)) w)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (L q - c))) w).toLinearMap := by
  have hχ := (mem_thricePuncturedSphereReal_and_realChart_endShift_mem (sub_nonneg.2 hc) hw).2
  have h' := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    ((q.contDiff_realChart_endShift (L q - c) (n := 1)).differentiable one_ne_zero w) hu
    (mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L hχ _ 1)
    (mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L hχ _ Complex.I)
    (isComplexLinearMap_fderiv_realChart (q.hasDerivAt_endShift _ _)) h
  rwa [ω.perturbedMFDeriv_congr_perturbation (u ∘ realChart (q.endShift (L q - c)))
    (Ks' := fun z x ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x 1)
    (Kt' := fun z x ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x Complex.I)
    (funext fun x ↦ by
      rw [perturbationPullback_pairOfPantsContinuationPerturbation_endShift (hG q) (hH q) hc hw,
        equivRealProdCLM_symm_stdComplexLineReal])
    (funext fun x ↦ by
      rw [perturbationPullback_pairOfPantsContinuationPerturbation_endShift (hG q) (hH q) hc hw,
        equivRealProdCLM_symm_stdComplexLineImag])] at h'

omit [FiniteDimensional ℝ E] in
/-- **The energy on the necks of the continuation family.** Let
`χ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (L q - c)` be the translation moving the
neck at `L q` to the position `c ≤ L q`. On a measurable set `Ω` of points whose signed
longitudinal coordinate on the end `q` is at least `2`, the energy of a map `u : ℝ × ℝ → M` for the
datum with neck positions `L` over `χ(Ω)` is the energy of `u ∘ χ` for the datum with every neck at
`c` over `Ω`. -/
theorem integral_floerEnergyDensity_image_endShift_pantsContinuation (ω : SmoothTwoForm I M)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {q : Puncture} {c : ℝ}
    (hc : c ≤ L q) {Ω : Set (ℝ × ℝ)} (hΩm : MeasurableSet Ω)
    (hΩ : ∀ w ∈ Ω, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) {u : ℝ × ℝ → M}
    (hu : ∀ w ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.endShift (L q - c)) w)) :
    ∫ z in realChart (q.endShift (L q - c)) '' Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ w in Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (L q - c))) w := by
  have hχ (w : ℝ × ℝ) (hw : w ∈ Ω) :=
    (mem_thricePuncturedSphereReal_and_realChart_endShift_mem (sub_nonneg.2 hc) (hΩ w hw)).2
  rw [ω.integral_floerEnergyDensity_image hΩm (realChart_injective (q.endShift_injective _)).injOn
    (fun w _ ↦ (q.contDiff_realChart_endShift (L q - c) (n := 1)).differentiable one_ne_zero w)
    (fun w _ ↦ det_fderiv_realChart_nonneg (q.hasDerivAt_endShift _ _)) hu
    (fun w hw ↦ mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L
      (hχ w hw) _ 1)
    (fun w hw ↦ mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L
      (hχ w hw) _ Complex.I)]
  refine setIntegral_congr_fun hΩm fun w hw ↦ ω.floerEnergyDensity_congr_perturbation _
    (funext fun x ↦ ?_) (funext fun x ↦ ?_)
  · rw [perturbationPullback_pairOfPantsContinuationPerturbation_endShift (hG q) (hH q) hc
      (hΩ w hw), equivRealProdCLM_symm_stdComplexLineReal]
  · rw [perturbationPullback_pairOfPantsContinuationPerturbation_endShift (hG q) (hH q) hc
      (hΩ w hw), equivRealProdCLM_symm_stdComplexLineImag]

omit [FiniteDimensional ℝ E] in
/-- On the truncation `S_T`, once every neck is at `T` or beyond, the energy density for the datum
with continuation necks is the energy density for the pair-of-pants datum of the inner
Hamiltonians. -/
private theorem floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation
    (ω : SmoothTwoForm I M) {T : ℝ} (hL : ∀ q, T ≤ L q) (u : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hz : equivRealProdCLM.symm z ∈ truncation T) :
    ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x
          Complex.I) u z =
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) u z :=
  ω.floerEnergyDensity_congr_perturbation u
    (pairOfPantsContinuationPerturbation_components_eq_of_mem_truncation hL hz 1)
    (pairOfPantsContinuationPerturbation_components_eq_of_mem_truncation hL hz Complex.I)

/-- On a compact window `D` of points whose signed longitudinal coordinate on the end `q` is at
least `2`, the energy density of `u ∘ χ`, for the translation `χ` by `ℓ ≥ 0` along `q`, for the
datum with every neck at `c` is integrable, for a map `u` of class `C¹` on `S`. -/
private theorem integrableOn_floerEnergyDensity_comp_realChart_endShift [I.Boundaryless]
    {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1)
    (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) (c : ℝ) {q : Puncture}
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDq : ∀ w ∈ D, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x
        Complex.I)
      (u ∘ realChart (q.endShift ℓ))) D := by
  -- The Hamiltonian vector fields of the datum are continuous in the charts of `M` over `S`, and
  -- `u ∘ χ` is `C¹` on the open set `χ⁻¹(S) ∩ S`, which contains `D`.
  have hX (v : ℂ) (α : M) : ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0) (fun z hz x ↦
      contMDiffAt_uncurry_pairOfPantsContinuationPerturbation (n := 0 + 1) hG hH hGs hHs _ hz x
        v) α).continuousOn
  have hχ := q.contDiff_realChart_endShift ℓ (n := 1)
  have hU : IsOpen (realChart (q.endShift ℓ) ⁻¹' thricePuncturedSphereReal ∩
      thricePuncturedSphereReal) :=
    (isOpen_thricePuncturedSphereReal.preimage hχ.continuous).inter isOpen_thricePuncturedSphereReal
  exact ((ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hU
    (hu.comp hχ.contMDiff.contMDiffOn fun _ hw ↦ hw.1)
    (fun α ↦ (hX 1 α).mono (prod_mono inter_subset_right subset_rfl))
    (fun α ↦ (hX Complex.I α).mono (prod_mono inter_subset_right subset_rfl))).mono
      fun w hw ↦ (mem_thricePuncturedSphereReal_and_realChart_endShift_mem hℓ (hDq w hw)).symm
    ).integrableOn_compact hD

namespace Compatible

variable {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- The structures of the continuation family in real coordinates, along the translation
`χ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (L q - c)`: at a point `w` whose signed
longitudinal coordinate on the end `q` is at least `2`, the structure with neck positions `L` at
`χ(w)` is the structure with every neck at `c` at `w`. -/
private theorem pairOfPantsContinuationAlmostComplex_realChart_endShift (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) {q : Puncture} {c : ℝ}
    (hc : c ≤ L q) {w : ℝ × ℝ} (hw : 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    (hwS : w ∈ thricePuncturedSphereReal)
    (hχ : realChart (q.endShift (L q - c)) w ∈ thricePuncturedSphereReal) :
    h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm (realChart (q.endShift (L q - c)) w), hχ⟩ =
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
        ⟨equivRealProdCLM.symm w, hwS⟩ := by
  rw [← h₀.pairOfPantsContinuationAlmostComplex_endShift J₁ J₂ hJ₁ hJ₂ hc
    (w := ⟨equivRealProdCLM.symm w, hwS⟩) hw
    (by simpa only [mem_thricePuncturedSphereReal_iff, equivRealProdCLM_symm_realChart] using hχ)]
  exact congrArg _ (Subtype.ext (equivRealProdCLM_symm_realChart _ _))

variable [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- The Floer energy of a solution of the continuation family over a part `Ω` of `S` is at most its
topological energy plus `∑ q, (B_q + Δ_q)`, for the structures of the family. -/
private theorem setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal) {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (hint : IntegrableOn (σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {A : ℝ} (htop : (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L
            (equivRealProdCLM.symm z) x Complex.I) u z ≤
      A + ∑ q, (B q + Δ q) := by
  classical
  -- The structures of the family are defined at the points of `S`; extend them by `J₀`.
  have hω := h₀.isNondegenerate
  exact hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le hG hH hGs hHs hGB
    hHB hΔ hu hx hint harea
    (J := fun z ↦ if hz : z ∈ thricePuncturedSphereReal then
      (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z)
      else J₀.almostComplexStructureAt (u z))
    (fun z hz ↦ by
      rw [dite_eq_left hz]
      exact hω.tames_iff.1 (h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) _)
    (fun z hz ↦ by rw [dite_eq_left hz]; exact hfl z hz) htop hΩ

/-- **Compactness for the continuation family at fixed neck positions.** For neck positions `L₀`,
a compact window `D ⊆ S` and an injective differentiable `e : M → F`, with the structure `J_{L₀}`
uniformly tame with respect to `e` over `D` and the pushforwards through `e` of the Hamiltonian
vector fields of `K_{L₀}` bounded there, there is a threshold `δ > 0` such that solutions of the
Floer equation of `K_{L₀}` and `J_{L₀}` on an open `Ω ⊆ D` with Floer energy at most `E₀` have a
subsequence converging off a finite set `Z` of bubbling points with `#Z * δ ≤ E₀`. -/
private theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_const
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (L₀ : Puncture → ℝ)
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ B : ℝ} (hκ : 0 < κ)
    (hJc : ∀ z (hz : z ∈ D), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀
        ⟨equivRealProdCLM.symm z, hDS hz⟩ x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsContinuationPerturbation G H L₀
          (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤
        B) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) Ω) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal), z ∈ Ω →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L₀
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀
                (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x Complex.I)
        (u k)) Ω) →
      (∀ k, ∫ y in Ω, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x Complex.I)
        (u k) y ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀
              (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A, ∀ n, ∀ y ∈ C, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L₀
              (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A) ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  classical
  have hω := h₀.isNondegenerate
  set S := thricePuncturedSphereReal
  -- The parametric theorem over the one-point window `{L₀}` of neck positions. The structures of
  -- the family are defined at the points of `S`; extend them by `J₀`.
  let Jf : (Puncture → ℝ) × (ℝ × ℝ) → SmoothAlmostComplexStructure I M := fun q ↦
    if hq : q.2 ∈ S then
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ q.1 ⟨equivRealProdCLM.symm q.2, hq⟩
    else J₀
  have hJf {q : (Puncture → ℝ) × (ℝ × ℝ)} (hq : q.2 ∈ S) :
      Jf q = h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ q.1
        ⟨equivRealProdCLM.symm q.2, hq⟩ :=
    dite_eq_left hq
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (Ks := fun p z x ↦ pairOfPantsContinuationPerturbation G H p (equivRealProdCLM.symm z) x 1)
    (Kt := fun p z x ↦ pairOfPantsContinuationPerturbation G H p
        (equivRealProdCLM.symm z) x Complex.I)
    (J := fun p z ↦ (Jf (p, z)).almostComplexStructureAt) (C := {L₀}) he he_inj
    (isOpen_univ.prod isOpen_thricePuncturedSphereReal) isCompact_singleton hD
    (prod_mono (subset_univ _) hDS)
    (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := 2) (J := Jf)
      fun q hq ↦ contMDiffAt_of_eq_pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p
        hJ₂p hJ₁s hJ₂s (L := fun p ↦ p) contDiff_id (fun _ ↦ hJf) hq.2)
    (fun α ↦ hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation hG hH hGs hHs
      (L := fun p ↦ p) contDiff_id 1 α)
    (fun α ↦ hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation hG hH hGs hHs
      (L := fun p ↦ p) contDiff_id Complex.I α)
    (fun p _ z hz x ↦ hω.tames_iff.1
      (by rw [hJf (q := (p, z)) (hDS hz)]
          exact h₀.tames_pairOfPantsContinuationAlmostComplex _ _ _ _ _ _) x)
    hκ
    (fun p hp z hz x v ↦ by
      rw [mem_singleton_iff.1 hp]
      simpa only [hJf (q := (L₀, z)) (hDS hz), IsNondegenerate.symplecticFormAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJc z hz x v)
    (fun p hp ↦ by rw [mem_singleton_iff.1 hp]; exact hBs)
    (fun p hp ↦ by rw [mem_singleton_iff.1 hp]; exact hBt)
  refine ⟨δ, hδ, fun Ω u E₀ hΩ hΩD hu hfl hint hE ↦ ?_⟩
  obtain ⟨φ, hφ, -, -, -, Z, hZΩ, hcard, hZ, hbd, v, hv, hconv', hpt⟩ :=
    hconv (p := fun _ ↦ L₀) hΩ hΩD (fun _ ↦ mem_singleton _) hu
      (fun k z hz ↦ by
        simpa only [hJf (q := (L₀, z)) (hDS (hΩD hz))] using hfl k z (hDS (hΩD hz)) hz)
      hint hE
  exact ⟨φ, hφ, Z, hZΩ, hcard, hZ, hbd, v, hv, hconv', hpt⟩

/-- **Solutions of the continuation family in a closed manifold converge on the pair of pants,
uniformly along the long necks.** Let `σ` be a two-form on a closed manifold `M` compatible with a
smooth almost complex structure `J₀`, let the inner and outer end structures `J₁ q t`, `J₂ q t` be
tamed by `σ`, of period one in `t` and jointly `C²` on `ℝ × M`, and let `G_q`, `H_q` be period-one
`C³` Hamiltonians with `|G_q|, |H_q| ≤ B_q` and `|H_q - G_q| ≤ Δ_q`. Fix a truncation `S_T` of the
pair of pants, a compact window `D ⊆ S_T` and an injective differentiable `e : M → F`. On `D` let
the pair-of-pants structure of `J₁` be uniformly tame with respect to `e`,
`κ ‖d e v‖² ≤ σ(v, J v)` with `κ > 0`, and let the pushforwards through `e` of the Hamiltonian
vector fields of the two components of the pair-of-pants perturbation of `G` be at most `L'`.
There is a threshold `δ > 0` with the following property. Let `uₖ` be `C³` maps from `S` to `M`
solving the Floer equation of the continuation family for neck positions `Lₖ` with `T ≤ Lₖ q` on
every end, for the structures of the family, whose end loops converge pointwise to loops `xₖ q`,
whose Floer energy and symplectic area densities are integrable over `S`, and whose topological
energy `∫_S uₖ^*σ + ∑ q, ±∫₀¹ H_q(t, xₖ q t) dt` is at most `A`, and let `Ω ⊆ D` be open. Then
there are a subsequence `φ` and a finite set `Z ⊆ Ω` with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` such
that, along `φ`, every disc about a point of `Z` eventually carries Floer energy at least `δ` for
the pair-of-pants perturbation of `G`, the energy densities are uniformly bounded on every compact
subset of `Ω \ Z`, and the solutions converge on `Ω \ Z` to a continuous map `v`, locally uniformly
after applying `e` and pointwise in `M`. The neck positions need not be bounded. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (T : ℝ) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ z (hz : z ∈ D), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z,
        preimage_truncation_subset_thricePuncturedSphereReal T (hDT hz)⟩ x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ L')
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ k q, T ≤ L k q) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hDS := hDT.trans (preimage_truncation_subset_thricePuncturedSphereReal T)
  -- On `S_T`, the data with every neck at `T` or beyond are the pair-of-pants data of `G`, `J₁`.
  have hK {L : Puncture → ℝ} (hL : ∀ q, T ≤ L q) {z : ℝ × ℝ} (hz : z ∈ D) :=
    pairOfPantsContinuationPerturbation_components_eq_of_mem_truncation (G := G) (H := H) hL
      (hDT hz)
  have hJ {L : Puncture → ℝ} (hL : ∀ q, T ≤ L q) {z : ℝ × ℝ} (hz : z ∈ D)
      (hz' : z ∈ thricePuncturedSphereReal) :
      h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L ⟨equivRealProdCLM.symm z, hz'⟩ =
        h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z, hz'⟩ :=
    h₀.pairOfPantsContinuationAlmostComplex_eq_pairOfPantsAlmostComplex_of_forall_le J₁ J₂ hJ₁ hJ₂
      fun q ↦ ((mem_truncation.1 (hDT hz)).2.2 q).trans (hL q)
  have hρ {L : Puncture → ℝ} (hL : ∀ q, T ≤ L q) (w : ℝ × ℝ → M) {z : ℝ × ℝ} (hz : z ∈ D) :=
    σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation (G := G)
      (H := H) hL w (hDT hz)
  have hT : ∀ q : Puncture, T ≤ (fun _ ↦ T : Puncture → ℝ) q := fun _ ↦ le_rfl
  -- Compactness for the fixed data with every neck at `T`, which agree with the family on `D`.
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_const h₀
      J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs (fun _ ↦ T) hD hDS he he_inj hκ
      (fun z hz x v ↦ by rw [hJ hT hz (hDS hz)]; exact hJc z hz x v)
      (fun z hz x ↦ by rw [hK hT hz]; exact hLs z hz x)
      (fun z hz x ↦ by rw [hK hT hz]; exact hLt z hz x)
  refine ⟨δ, hδ, fun Ω L u x A hΩ hΩD hL hu hfl hx hint harea htop ↦ ?_⟩
  have hΩS := hΩD.trans hDS
  obtain ⟨φ, hφ, Z, hZΩ, hcard, hZ, hbd, v, hv, hconv', hpt⟩ :=
    hconv (u := u) (E₀ := A + ∑ q, (B q + Δ q)) hΩ hΩD (fun k ↦ (hu k).mono hΩS)
      (fun k z hz hzΩ ↦ by
        have h := hfl k z hz
        rwa [hJ (hL k) (hΩD hzΩ) hz, ← hJ hT (hΩD hzΩ) hz, σ.perturbedMFDeriv_congr_perturbation _
          (Ks' := fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ T)
            (equivRealProdCLM.symm z) x 1)
          (Kt' := fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ T)
            (equivRealProdCLM.symm z) x Complex.I)
          ((hK (hL k) (hΩD hzΩ) 1).trans (hK hT (hΩD hzΩ) 1).symm)
          ((hK (hL k) (hΩD hzΩ) Complex.I).trans (hK hT (hΩD hzΩ) Complex.I).symm)] at h)
      (fun k ↦ ((hint k).mono_set hΩS).congr_fun
        (fun z hz ↦ (hρ (hL k) _ (hΩD hz)).trans (hρ hT _ (hΩD hz)).symm) hΩ.measurableSet)
      (fun k ↦ by
        -- The energy over `Ω` is bounded uniformly in the neck positions.
        rw [setIntegral_congr_fun hΩ.measurableSet fun z hz ↦
          (hρ hT _ (hΩD hz)).trans (hρ (hL k) _ (hΩD hz)).symm]
        exact setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁
          hJ₂ hG hH (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num))
          hGB hHB hΔ ((hu k).of_le (by norm_num)) (hx k) (hint k) (harea k) (hfl k) (htop k) hΩS)
  refine ⟨φ, hφ, Z, hZΩ, hcard, fun z hz ε hε ↦ (hZ z hz ε hε).mono fun n hn ↦ ?_,
    fun C hC hCZ ↦ ?_, v, hv, hconv', hpt⟩
  · rwa [setIntegral_congr_fun (measurableSet_ball.inter hΩ.measurableSet) fun y hy ↦
      hρ hT _ (hΩD hy.2)] at hn
  · obtain ⟨A', hA'⟩ := hbd C hC hCZ
    exact ⟨A', fun n y hy ↦ (hρ hT _ (hΩD (hCZ hy).1)).symm.trans_le (hA' n y hy)⟩

/-- **The translated solutions in a closed manifold converge on the necks of the continuation
family, uniformly along the long necks.** Let `σ`, `J₀`, `J₁`, `J₂`, `G`, `H`, `B` and `Δ` be as
in
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation`.
Fix an end `q`, a position `c` for its neck, a compact window `D ⊆ ℝ × ℝ` of points whose signed
longitudinal coordinate on `q` is at least `2`, and an injective differentiable `e : M → F`. On `D`
let the structure of the family with every neck at `c` be uniformly tame with respect to `e`,
`κ ‖d e v‖² ≤ σ(v, J v)` with `κ > 0`, and let the pushforwards through `e` of the Hamiltonian
vector fields of the two components of the datum with every neck at `c` be at most `L'`. There is
a threshold `δ > 0` with the following property. Let `uₖ` be solutions of the continuation family
for neck positions `Lₖ` with `c ≤ Lₖ q`, as in that theorem, with topological energy at most `A`.
Read them through the translations
`χₖ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Lₖ q - c)`, which move the neck of `q` to
the position `c`, and let `Ω ⊆ D` be open. Then there are a subsequence `φ` and a finite set
`Z ⊆ Ω` with `#Z * δ ≤ A + ∑ q, (B_q + Δ_q)` such that, along `φ`, every disc about a point of `Z`
eventually carries Floer energy of `u_{φ n} ∘ χ_{φ n}` at least `δ` for the datum with every neck at
`c`, these energy densities are uniformly bounded on every compact subset of `Ω \ Z`, and the maps
`u_{φ n} ∘ χ_{φ n}` converge on `Ω \ Z` to a continuous map `v`, locally uniformly after applying
`e` and pointwise in `M`. The neck positions need not be bounded; on `D` the limit datum is the
continuation datum `C_q(σ - c, t) dt` from `G_q` to `H_q`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_pantsContinuation
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (q : Puncture) (c : ℝ) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D)
    (hDq : ∀ w ∈ D, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJc : ∀ w (hw : w ∈ D), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
        ⟨equivRealProdCLM.symm w,
          q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (two_pos.trans_le (hDq w hw))⟩ x v))
    (hLs : ∀ w ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y 1) x)‖ ≤ L')
    (hLt : ∀ w ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y Complex.I)
        x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ k, c ≤ L k q) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c)
            (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))) (e ∘ v) atTop
            (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z,
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) z) atTop
              (𝓝 (v z)) := by
  have hDS : D ⊆ thricePuncturedSphereReal := fun w hw ↦
    (mem_thricePuncturedSphereReal_and_realChart_endShift_mem le_rfl (hDq w hw)).1
  have hGs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G r)) :=
    (hGs r).of_le (by norm_num)
  have hHs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)) :=
    (hHs r).of_le (by norm_num)
  obtain ⟨δ, hδ, hconv⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_const h₀
      J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs (fun _ ↦ c) hD hDS he he_inj hκ hJc hLs hLt
  refine ⟨δ, hδ, fun Ω L u x A hΩ hΩD hcL hu hfl hx hint harea htop ↦ ?_⟩
  -- The translations `χₖ` carry `D` into `S`.
  have hχS (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D) :
      realChart (q.endShift (L k q - c)) w ∈ thricePuncturedSphereReal :=
    (mem_thricePuncturedSphereReal_and_realChart_endShift_mem (sub_nonneg.2 (hcL k))
      (hDq w hw)).2
  have hud (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u k) (realChart (q.endShift (L k q - c)) w) :=
    ((hu k).contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds (hχS k hw))).mdifferentiableAt
      (by norm_num)
  have huχ (k : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k ∘ realChart (q.endShift (L k q - c)))
      (realChart (q.endShift (L k q - c)) ⁻¹' thricePuncturedSphereReal) :=
    (hu k).comp (q.contDiff_realChart_endShift (L k q - c)).contMDiff.contMDiffOn fun _ hw ↦ hw
  -- The energy of the translated map over `Ω` is the energy of the solution over `χₖ(Ω)`.
  have hE (k : ℕ) : ∫ w in Ω, σ.floerEnergyDensity
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm z) x
        Complex.I)
      (u k ∘ realChart (q.endShift (L k q - c))) w ≤ A + ∑ q, (B q + Δ q) := by
    rw [← σ.integral_floerEnergyDensity_image_endShift_pantsContinuation hG hH hGs1 hHs1 (hcL k)
      hΩ.measurableSet (fun w hw ↦ hDq w (hΩD hw)) fun w hw ↦ hud k (hΩD hw)]
    exact setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁ hJ₂
      hG hH hGs1 hHs1 hGB hHB hΔ ((hu k).of_le (by norm_num)) (hx k) (hint k) (harea k) (hfl k)
      (htop k) (image_subset_iff.2 fun w hw ↦ hχS k (hΩD hw))
  exact hconv hΩ hΩD (fun k ↦ (huχ k).mono fun w hw ↦ hχS k (hΩD hw))
    (fun k w hwS hwΩ ↦ by
      -- `uₖ ∘ χₖ` solves the Floer equation of the data with every neck at `c`.
      have h := hfl k _ (hχS k (hΩD hwΩ))
      rw [pairOfPantsContinuationAlmostComplex_realChart_endShift h₀ J₁ J₂ hJ₁ hJ₂ (hcL k)
        (hDq w (hΩD hwΩ)) hwS] at h
      exact σ.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift_pantsContinuation hG hH
        hGs1 hHs1 (hcL k) (hDq w (hΩD hwΩ)) (hud k (hΩD hwΩ)) h)
    (fun k ↦ (integrableOn_floerEnergyDensity_comp_realChart_endShift h₀.isNondegenerate hG hH
      hGs1 hHs1 c (sub_nonneg.2 (hcL k)) hD hDq ((hu k).of_le (by norm_num))).mono_set hΩD) hE

/-- **Compactness at the long-neck end of the continuation family in a closed manifold.** Let `σ`,
`J₀`, `J₁`, `J₂`, `G`, `H`, `B` and `Δ` be as in
`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation`.
Fix a truncation `S_T` of the pair of pants with a compact window `D₀ ⊆ S_T`, a position `c` for
the necks with compact windows `D_q ⊆ ℝ × ℝ` of points whose signed longitudinal coordinate on the
end `q` is at least `2`, and an injective differentiable `e : M → F`. Let the limit structures be
uniformly tame with respect to `e`, `κ ‖d e v‖² ≤ σ(v, J v)` with `κ > 0`: the pair-of-pants
structure of `J₁` on `D₀`, and the structure of the family with every neck at `c` on each `D_q`.
Let the pushforwards through `e` of the Hamiltonian vector fields of the two components of the
limit data be at most `L'`: the pair-of-pants perturbation of `G` on `D₀`, and the datum with every
neck at `c` on each `D_q`. There is a threshold `δ > 0` with the following property. Let `uₖ` be
solutions of the continuation family for neck positions `Lₖ` with `T ≤ Lₖ q` and `c ≤ Lₖ q` on
every end, as in that theorem, with topological energy at most `A`. Let `Ω ⊆ D₀` and
`Ω'_q ⊆ D_q` be open. Then along a single subsequence `φ` the maps `u_{φ n}` converge on the pair of
pants `Ω` off a finite set `Z`, and for each end `q` the translated maps `u_{φ n} ∘ χ_{q, φ n}`,
for the translations `χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Lₖ q - c)`,
converge on the neck `Ω'_q` off a finite set `Z'_q`, where `#Z * δ` and every `#Z'_q * δ` are at
most `A + ∑ q, (B_q + Δ_q)`. The limits are continuous, and the convergence is locally uniform after
applying `e` and pointwise in `M`. As every `Lₖ q → ∞` the surface breaks into the pair of pants
with the inner data and a continuation cylinder on each end; between the truncation and the
translated windows Floer cylinders of the inner Hamiltonians may break off, and these parts are not
covered. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_longNeck
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1) (hJ₂p : ∀ q, Periodic (J₂ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (T c : ℝ) {D₀ : Set (ℝ × ℝ)}
    {D : Puncture → Set (ℝ × ℝ)} (hD₀ : IsCompact D₀)
    (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T) (hD : ∀ q, IsCompact (D q))
    (hDq : ∀ q, ∀ w ∈ D q, 2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L' : ℝ} (hκ : 0 < κ)
    (hJcT : ∀ z (hz : z ∈ D₀), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsAlmostComplex J₁ hJ₁ ⟨equivRealProdCLM.symm z,
        preimage_truncation_subset_thricePuncturedSphereReal T (hD₀T hz)⟩ x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ L')
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L')
    (hJc : ∀ q, ∀ w (hw : w ∈ D q), ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (fun _ ↦ c)
        ⟨equivRealProdCLM.symm w,
          q.ne_zero_and_ne_one_of_endSign_mul_re_endCoord_pos (two_pos.trans_le (hDq q w hw))⟩
        x v))
    (hLs : ∀ q, ∀ w ∈ D q, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y 1) x)‖ ≤ L')
    (hLt : ∀ q, ∀ w ∈ D q, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField (fun y ↦
      pairOfPantsContinuationPerturbation G H (fun _ ↦ c) (equivRealProdCLM.symm w) y Complex.I)
        x)‖ ≤ L') :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃L : ℕ → Puncture → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ →
      (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) → (∀ k q, T ≤ L k q) → (∀ k q, c ≤ L k q) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k)) thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (Z' : Puncture → Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (v' : Puncture → ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧ ContinuousOn v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        ∀ q, ↑(Z' q) ⊆ Ω' q ∧ (Z' q).card * δ ≤ A + ∑ q, (B q + Δ q) ∧
          ContinuousOn (v' q) (Ω' q \ ↑(Z' q)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c)))) (e ∘ v' q) atTop
            (Ω' q \ ↑(Z' q)) ∧
          ∀ z ∈ Ω' q \ ↑(Z' q),
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (L (φ n) q - c))) z) atTop
              (𝓝 (v' q z)) := by
  obtain ⟨δc, hδc, hcore⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ T hD₀ hD₀T he he_inj hκ hJcT
      hLsT hLtT
  choose δp hδp hneck using fun q ↦
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_pantsContinuation
      h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hJ₁s hJ₂s hG hH hGs hHs hGB hHB hΔ q c (hD q) (hDq q) he he_inj
      hκ (hJc q) (hLs q) (hLt q)
  set δ := min δc (min (δp .zero) (min (δp .one) (δp .inf)))
  refine ⟨δ, lt_min hδc (lt_min (hδp _) (lt_min (hδp _) (hδp _))),
    fun Ω Ω' L u x A hΩ hΩD hΩ' hΩ'D hLT hLc hu hfl hx hint harea htop ↦ ?_⟩
  have hcard {δ' : ℝ} (hδ' : δ ≤ δ') {Z₀ : Finset (ℝ × ℝ)}
      (h : Z₀.card * δ' ≤ A + ∑ q, (B q + Δ q)) : Z₀.card * δ ≤ A + ∑ q, (B q + Δ q) :=
    (mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg _)).trans h
  -- Compactness on the pair of pants, then on the three necks along further subsequences.
  obtain ⟨φ₀, hφ₀, Z, hZ, hZE, -, -, v, hvc, hv, hvp⟩ :=
    hcore hΩ hΩD hLT hu hfl hx hint harea htop
  obtain ⟨φ₁, hφ₁, Z₀, hZ₀, hZ₀E, -, -, v₀, hv₀c, hv₀, hv₀p⟩ :=
    hneck .zero (hΩ' .zero) (hΩ'D .zero) (fun k ↦ hLc (φ₀ k) .zero) (fun k ↦ hu (φ₀ k))
      (fun k ↦ hfl (φ₀ k)) (fun k ↦ hx (φ₀ k)) (fun k ↦ hint (φ₀ k)) (fun k ↦ harea (φ₀ k))
      (fun k ↦ htop (φ₀ k))
  obtain ⟨φ₂, hφ₂, Z₁, hZ₁, hZ₁E, -, -, v₁, hv₁c, hv₁, hv₁p⟩ :=
    hneck .one (hΩ' .one) (hΩ'D .one) (fun k ↦ hLc (φ₀ (φ₁ k)) .one) (fun k ↦ hu (φ₀ (φ₁ k)))
      (fun k ↦ hfl (φ₀ (φ₁ k))) (fun k ↦ hx (φ₀ (φ₁ k))) (fun k ↦ hint (φ₀ (φ₁ k)))
      (fun k ↦ harea (φ₀ (φ₁ k))) (fun k ↦ htop (φ₀ (φ₁ k)))
  obtain ⟨φ₃, hφ₃, Z₂, hZ₂, hZ₂E, -, -, v₂, hv₂c, hv₂, hv₂p⟩ :=
    hneck .inf (hΩ' .inf) (hΩ'D .inf) (fun k ↦ hLc (φ₀ (φ₁ (φ₂ k))) .inf)
      (fun k ↦ hu (φ₀ (φ₁ (φ₂ k)))) (fun k ↦ hfl (φ₀ (φ₁ (φ₂ k))))
      (fun k ↦ hx (φ₀ (φ₁ (φ₂ k)))) (fun k ↦ hint (φ₀ (φ₁ (φ₂ k))))
      (fun k ↦ harea (φ₀ (φ₁ (φ₂ k)))) (fun k ↦ htop (φ₀ (φ₁ (φ₂ k))))
  have h₁₂₃ := (hφ₁.comp (hφ₂.comp hφ₃)).tendsto_atTop
  have h₂₃ := (hφ₂.comp hφ₃).tendsto_atTop
  refine ⟨φ₀ ∘ φ₁ ∘ φ₂ ∘ φ₃, Z, fun q ↦ match q with | .zero => Z₀ | .one => Z₁ | .inf => Z₂, v,
    fun q ↦ match q with | .zero => v₀ | .one => v₁ | .inf => v₂,
    hφ₀.comp (hφ₁.comp (hφ₂.comp hφ₃)), hZ, hcard (min_le_left _ _) hZE, hvc,
    (hv.comp_tendsto h₁₂₃ :), fun z hz ↦ (hvp z hz).comp h₁₂₃, ?_⟩
  rintro (_ | _ | _)
  · exact ⟨hZ₀, hcard ((min_le_right _ _).trans (min_le_left _ _)) hZ₀E, hv₀c,
      (hv₀.comp_tendsto h₂₃ :), fun z hz ↦ (hv₀p z hz).comp h₂₃⟩
  · exact ⟨hZ₁, hcard ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      hZ₁E, hv₁c, (hv₁.comp_tendsto hφ₃.tendsto_atTop :),
      fun z hz ↦ (hv₁p z hz).comp hφ₃.tendsto_atTop⟩
  · exact ⟨hZ₂, hcard ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      hZ₂E, hv₂c, hv₂, hv₂p⟩

end Compatible

end TauCeti.SmoothTwoForm
