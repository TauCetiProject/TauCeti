/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
public import TauCeti.Geometry.Symplectic.Floer.Manifold.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import Mathlib.Algebra.Order.Field.Pi
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.Separation.Basic
import TauCeti.Topology.Separation.Hausdorff
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Compactness of spheres with moving input ends on the whole domain

The associativity of the pair-of-pants product compares the two compositions `(x₁ x₂) x₃` and
`x₁ (x₂ x₃)` through a family of spheres with three input punctures that move with the parameter.
Gromov–Floer compactness for such families is known on one compact window of the domain at a
time (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.MovingEnds.Closed`). This file
proves it on the whole domain, in a closed manifold `M`, for families of Floer data on spheres with
input ends of centres `c p i` and nonzero scales `a p i`, depending continuously on a parameter
`p` of a compact window `C`, with the discs `‖w - c p i‖ < ‖a p i‖ / 2` pairwise disjoint, and
output end at `∞`: a sequence of solutions of energy at most `E` on the plane minus the centres of
`pₖ ∈ C` has a subsequence whose parameters converge to some `p₀ ∈ C` and which converges on the
plane minus the centres of `p₀` off a finite set `Z` of bubbling points, with `#Z * δ ≤ E` for a
threshold `δ > 0` that depends only on the data
(`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_movingEnds` in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). The data are cylindrical on the ends with data
independent of `p`: beyond a height `T₀` they are `H_i(t) dt` and `J_i(t)` on the input end `i`,
read through its end lift `z ↦ c p i + a p i φ₀(z)`, and `H_∞(t) dt` and `J_∞(t)` on the output end.

The proof follows the whole-domain theorem for a fixed domain with a recentred output end
(`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_recentered`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global`), with two new features, both
due to the moving domain.

* **Ends read through affine maps.** Once the parameters converge to `p₀`, the end `i` is covered
  by the images of the end windows under `y ↦ A₀(φ'₀(y + (m, 0)))`, for the affine map
  `A₀(w) = c p₀ i + a p₀ i w`. The solutions are read through the affine maps
  `Aₖ(w) = c pₖ i + a pₖ i w`: the readings `uₖ ∘ Aₖ` solve the Floer equation for the datum
  `w ↦ K_{pₖ}(Aₖ w) ∘ (a pₖ i ·)`, which is `H_i(t) dt` on the end of `0` of the pair of pants,
  with energy density `|a pₖ i|²` times that of `uₖ` and the same energy
  (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul`,
  `TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_realChart_add_mul`). The
  compactness theorem on the translated windows of a cylindrical end, whose threshold depends only
  on the end data
  (`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_comp_positiveEndChart`),
  applies to the readings, and convergence, concentration of energy and bounds on the energy
  densities move back along the converging affine maps
  (`TauCeti.SmoothTwoForm.eventually_le_withDensity_of_tendsto_realChart_add_mul`,
  `TauCeti.SmoothTwoForm.exists_mem_nhds_forall_floerEnergyDensity_le_of_tendsto_realChart_add_mul`,
  and for the convergence `TendstoLocallyUniformlyOn.comp_of_tendsto`). The output end is read
  through the identity.
* **A uniform core threshold.** The core of the domain, the points away from the ends, moves with
  `p₀`. Each `p ∈ C` has a compact window of parameters, containing a neighbourhood of `p` in `C`,
  and a compact window of the domain avoiding the centres of all its configurations and containing
  their cores. Finitely many of these cover `C`, and the threshold is the least of the thresholds of
  the compactness theorem over these compact windows
  (`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`)
  and of the end windows.

The windows are glued by the diagonal argument
(`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le`) for the energy measures
of the solutions on their own domains. Near a point off the centres of `p₀` the solutions are
eventually defined and continuous, since the centres converge, so the limit is continuous there and
is read back in `M` through `e`.

**Asymptotic orbits at the ends.** The same affine readings show that a finite-energy solution on
a sphere with moving input ends, such as the limit of such a compactness argument once it is known
to be a `C¹` solution of finite energy off `Z` and the centres, breaks off a `1`-periodic orbit at
each end. Let `v` be a `C¹` solution of the Floer equation on an open set `U` containing the part
`s > T` of an end, of finite energy on `U`, for data cylindrical beyond `T₀` on that end and
structures uniformly tame with respect to an injective immersion `e : M → F` on compact subsets of
`U`. Read through its affine map, `v` is a finite-energy solution on the end of `0`, respectively
`∞`, of the pair of pants, and the end theorem there
(`exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold`) gives a `1`-periodic orbit `y` of the
end Hamiltonian and `σ_n → ∞` along which the end loops of `v` converge to `y`, pointwise in `M` and
uniformly after applying `e`. The structures are uniformly tame on the whole end because they are
those of one compact circle of the end.

The bubbles at the points of `Z`, the regularity of the limit, the Floer cylinders that break off
along the ends between the solutions and the limit, and the convergence of the end loops of the
limit along the whole end are not treated here.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_movingEnds`:
  whole-domain compactness off finitely many bubbling points for families on spheres with moving
  input ends in a closed manifold.
* `exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_of_floer` and
  `exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_of_floer`: a finite-energy solution
  defined along an input end, respectively the output end, of a sphere with moving input ends in a
  closed manifold breaks off a `1`-periodic orbit there.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold
open TauCeti.Complex (realChart realChart_apply realChart_add_mul_realChart_sub_div
  realChart_sub_div_realChart_add_mul realChart_add_mul_injective isOpenMap_realChart_add_mul
  tendsto_realChart_sub_div)

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M}

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- If the datum `w ↦ K(c + a w) ∘ (a ·)` at `w` is `H(t) R` for a target-differentiable `H(t)`,
then the components of `K` at `c + a w` are target-differentiable. -/
private theorem mdifferentiableAt_apply_of_comp_mul_eq {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a w : ℂ}
    (ha : a ≠ 0) {Hq : ℝ → M → ℝ} {t : ℝ} (hHd : MDifferentiable I 𝓘(ℝ) (Hq t))
    {R : ℂ →L[ℝ] ℝ} (h : ∀ x, (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) = Hq t x • R)
    (v : ℂ) (x : M) : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (c + a * w) x v) x := by
  have heq : (fun x ↦ K (c + a * w) x v) = fun x ↦ Hq t x * R (a⁻¹ * v) := funext fun x ↦ by
    simpa [mul_inv_cancel_left₀ ha] using congrArg (fun L ↦ L (a⁻¹ * v)) (h x)
  rw [heq]
  exact (hHd x).mul mdifferentiableAt_const

end TauCeti.SmoothTwoForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I ⊤ M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}

/-- The part `s > T` of the end of `q` in real coordinates: the points off the centre of `q`
whose positive longitudinal coordinate exceeds `T`. -/
private def endRegion (q : Puncture) (T : ℝ) : Set (ℝ × ℝ) :=
  {z | equivRealProdCLM.symm z ≠ q.endCenter ∧ T < (positiveEndCoord q z).1}

private theorem isOpen_endRegion (q : Puncture) (T : ℝ) : IsOpen (endRegion q T) :=
  isOpen_iff_mem_nhds.2 fun _ hz ↦
    (equivRealProdCLM.symm.continuous.continuousAt.eventually_ne hz.1).and
      (continuousAt_const.eventually_lt (continuousAt_fst_positiveEndCoord q hz.1) hz.2)

private theorem positiveEndChart_mem_endRegion (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T < ζ.1) : positiveEndChart q ζ ∈ endRegion q T := by
  refine ⟨?_, ?_⟩
  · rw [positiveEndChart_apply]
    exact equivRealProdCLM_symm_endChart_ne_endCenter q _
  · rwa [fst_positiveEndCoord_positiveEndChart]

/-- If an affine map sends the part `s > T` of the positive end chart of `q` into `U`, it sends the
part `s > T` of the end of `q` into `U`. -/
private theorem mapsTo_realChart_endRegion {q : Puncture} {c a : ℂ} {T : ℝ} {U : Set (ℝ × ℝ)}
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U) :
    MapsTo (realChart fun w ↦ c + a * w) (endRegion q T) U := fun z hz ↦ by
  simpa only [positiveEndChart_positiveEndCoord q hz.1] using hUq _ hz.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M] in
/-- On the image of the part `s > T` of the end of `q` under `A(w) = c + a w`, a map `C¹` on an
open set containing it is differentiable, and so are the components of a datum `K` which, read
through `A`, is `H_q(t) dt` beyond `T`. -/
private theorem forall_mem_image_endRegion_mdifferentiableAt {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} (hU : IsOpen U)
    (hmaps : MapsTo (realChart fun w ↦ c + a * w) (endRegion q T) U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) :
    ∀ z ∈ (realChart fun w ↦ c + a * w) '' endRegion q T,
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x 1) (u z) ∧
      MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u z) := by
  rintro _ ⟨w, hw, rfl⟩
  have hKw (x : M) :=
    hKH (equivRealProdCLM.symm w) x (by rw [← fst_positiveEndCoord]; exact hw.2.le)
  rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
  exact ⟨(hu.contMDiffAt (hU.mem_nhds (hmaps hw))).mdifferentiableAt one_ne_zero,
    mdifferentiableAt_apply_of_comp_mul_eq ha (hHd _) hKw _ _,
    mdifferentiableAt_apply_of_comp_mul_eq ha (hHd _) hKw _ _⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M] in
/-- **Solutions read through an affine map on an end.** Let `A(w) = c + a w`, `a ≠ 0`, send the
part `s > T` of the positive end chart of `q` into an open set `U`, let the datum
`w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T`, and let `u` be `Cⁿ`, `n ≥ 1`, on `U`. Then `A` sends
the part `s > T` of the end of `q` into `U`, on its image `u` and the components of `K` are
differentiable, and the reading `u ∘ A` is `Cⁿ` on it. -/
private theorem mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul
    {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0)
    {T : ℝ} (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t))
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u U) :
    MapsTo (realChart fun w ↦ c + a * w) (endRegion q T) U ∧
      (∀ z ∈ (realChart fun w ↦ c + a * w) '' endRegion q T,
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z ∧
        MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x 1) (u z) ∧
        MDifferentiableAt I 𝓘(ℝ) (fun x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u z)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (u ∘ realChart fun w ↦ c + a * w) (endRegion q T) := by
  have hmaps := mapsTo_realChart_endRegion hUq
  exact ⟨hmaps, forall_mem_image_endRegion_mdifferentiableAt ha hHd hKH hU hmaps (hu.of_le hn),
    hu.comp (TauCeti.Complex.contDiff_realChart (by fun_prop)).contMDiff.contMDiffOn hmaps⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- **A window of an end moved by converging affine maps, read on the domain.** Let
`Aₖ(w) = cₖ + aₖ w` with `c_{φ n} → c₀`, `a_{φ n} → a₀ ≠ 0`, `aₖ ≠ 0`, map the part `s > T ≥ 0` of
the end of `q` into open sets `Uₖ`, let the data `w ↦ Kₖ(Aₖ w) ∘ (aₖ ·)` be `H_q(t) dt` beyond
`T`, and let `uₖ` be `C¹` on `Uₖ`. Let `g(y) = φ'_q(y + (m, 0))`. If along `φ` the readings
`y ↦ uₖ(Aₖ(g y))`, read through `e`, converge locally uniformly on the end window off a finite set
`Z`, at each point of which the energy `δ` of the readings concentrates, and their energy densities
are uniformly bounded on every compact subset of the end window off `Z`, then the solutions read
through `e` converge locally uniformly on the window `A₀(g(endWindow))` off `A₀(g(Z))`, every
neighbourhood of a point of `A₀(g(Z))` eventually carries energy at least `δ` for the energy
measure of `uₖ` on `Uₖ`, and the energy densities of the `uₖ` are eventually bounded near every
point of the window off `A₀(g(Z))`. -/
private theorem concentration_and_tendstoLocallyUniformlyOn_window_realChart_add_mul
    {H : Puncture → ℝ → M → ℝ} {q : Puncture} (hH : Periodic (H q) 1)
    (hHd : ∀ t, MDifferentiable I 𝓘(ℝ) (H q t)) (he : Continuous e) {T : ℝ} (hT : 0 ≤ T)
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {U : ℕ → Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → M} {c a : ℕ → ℂ}
    {c₀ a₀ : ℂ} {φ : ℕ → ℕ} (hc : Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀))
    (ha : Tendsto (fun n ↦ a (φ n)) atTop (𝓝 a₀)) (ha₀ : a₀ ≠ 0) (hak : ∀ k, a k ≠ 0)
    (hKH : ∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
      (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hU : ∀ k, IsOpen (U k))
    (hUq : ∀ k (ζ : ℝ × ℝ), T < ζ.1 →
      realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) (U k)) (m : ℕ) (b : Bool) {δ : ℝ}
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ endWindow T b)
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ endWindow T b,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ (u (φ n) ∘ realChart fun w ↦ c (φ n) + a (φ n) * w)
          (positiveEndChart q (z + ((m : ℝ), 0)))) y)
    (hbd : ∀ C, IsCompact C → C ⊆ endWindow T b \ ↑Z → ∃ A, ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
      (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ (u (φ n) ∘ realChart fun w ↦ c (φ n) + a (φ n) * w)
        (positiveEndChart q (z + ((m : ℝ), 0)))) y ≤ A)
    {v : ℝ × ℝ → F}
    (hv : TendstoLocallyUniformlyOn (fun n z ↦ e ((u (φ n) ∘ realChart fun w ↦ c (φ n) +
      a (φ n) * w) (positiveEndChart q (z + ((m : ℝ), 0))))) v atTop (endWindow T b \ ↑Z)) :
    ∃ Z' : Set (ℝ × ℝ),
      (∀ z ∈ Z', ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
        (volume.restrict (U (φ n))).withDensity (fun y ↦ ENNReal.ofReal
          (ω.floerEnergyDensity (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) N) ∧
      (∀ y ∈ (fun y ↦ realChart (fun w ↦ c₀ + a₀ * w) (positiveEndChart q (y + ((m : ℝ), 0)))) ''
          endWindow T b \ Z',
        ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, ω.floerEnergyDensity
          (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) x ≤ A) ∧
      ∃ v' : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) v' atTop
        ((fun y ↦ realChart (fun w ↦ c₀ + a₀ * w) (positiveEndChart q (y + ((m : ℝ), 0)))) ''
          endWindow T b \ Z') := by
  set A : ℕ → ℝ × ℝ → ℝ × ℝ := fun k ↦ realChart fun w ↦ c k + a k * w
  set g : ℝ × ℝ → ℝ × ℝ := fun y ↦ positiveEndChart q (y + ((m : ℝ), 0))
  set A₀ : ℝ × ℝ → ℝ × ℝ := realChart fun w ↦ c₀ + a₀ * w
  set B₀ : ℝ × ℝ → ℝ × ℝ := realChart fun w ↦ (w - c₀) / a₀
  choose hmaps hd hû using fun k ↦
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul (hak k) hHd (hKH k) (hU k)
      (hUq k) le_rfl (hu k)
  have hÛq (ζ : ℝ × ℝ) (hζ : max T 0 < ζ.1) : positiveEndChart q ζ ∈ endRegion q T :=
    positiveEndChart_mem_endRegion q ((le_max_left _ _).trans_lt hζ)
  have hΩT (y : ℝ × ℝ) (hy : y ∈ endWindow T b) :=
    endWindow_add_mem_Ioi_prod_Ioo (max_le le_rfl hT) (Nat.cast_nonneg m) hy
  have hgΩ : g '' endWindow T b ⊆ endRegion q T := by
    rintro _ ⟨y, hy, rfl⟩
    exact hÛq _ (hΩT y hy).1
  have hA₀ : A₀ '' (g '' endWindow T b \ g '' ↑Z) = B₀ ⁻¹' (g '' endWindow T b \ g '' ↑Z) :=
    congrFun (image_eq_preimage_of_inverse (realChart_sub_div_realChart_add_mul (c := c₀) ha₀)
      (realChart_add_mul_realChart_sub_div ha₀)) _
  have hset : (fun y ↦ A₀ (g y)) '' endWindow T b \ (fun y ↦ A₀ (g y)) '' ↑Z =
      A₀ '' (g '' endWindow T b \ g '' ↑Z) := by
    rw [image_sdiff (realChart_add_mul_injective ha₀), image_image, image_image]
  refine ⟨(fun y ↦ A₀ (g y)) '' ↑Z, ?_, ?_, ?_⟩
  · -- The concentration of the readings moves to the solutions along the affine maps.
    rintro _ ⟨z, hz, rfl⟩
    exact eventually_le_withDensity_of_tendsto_realChart_add_mul (K := fun n ↦ K (φ n))
      (u := fun n ↦ u (φ n)) hc ha (fun n ↦ hak _) (isOpen_endRegion q T) (fun n ↦ hmaps _)
      (fun n ↦ hd _)
      (eventually_ofReal_le_withDensity_image_positiveEndChart_add
        (K := fun k w x ↦ (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)))
        (q := q) hKH hH hHd (U := fun _ ↦ endRegion q T) (fun _ ↦ isOpen_endRegion q T) le_rfl
        (fun _ ↦ hÛq)
        (fun k ↦ (hû k).mdifferentiableOn one_ne_zero) (isOpen_endWindow T b) hΩT (φ := φ)
        hconc _ (mem_image_of_mem _ hz))
  · -- So do the bounds on the energy densities of the readings.
    rw [hset]
    rintro _ ⟨y, hy, rfl⟩
    exact exists_mem_nhds_forall_floerEnergyDensity_le_of_tendsto_realChart_add_mul
      (K := fun n ↦ K (φ n)) (u := fun n ↦ u (φ n)) hc ha ha₀ (fun n ↦ hak _)
      (isOpen_endRegion q T) (fun n ↦ hd _) (hgΩ hy.1)
      (exists_mem_nhds_forall_floerEnergyDensity_le_image_positiveEndChart_add
        (K := fun k w x ↦ (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)))
        (q := q) hKH hH hHd (U := fun _ ↦ endRegion q T) (fun _ ↦ isOpen_endRegion q T) le_rfl
        (fun _ ↦ hÛq)
        (fun k ↦ (hû k).mdifferentiableOn one_ne_zero) (isOpen_endWindow T b) hΩT (φ := φ) hbd
        y hy)
  · -- The readings converge on `g(endWindow) \ g(Z)`, and the solutions are the readings moved
    -- back by the inverse affine maps.
    obtain ⟨v', hv'⟩ := exists_tendstoLocallyUniformlyOn_image_positiveEndChart_add
      (isOpen_endWindow T b) hΩT hZ (f := fun n ↦ e ∘ (u (φ n) ∘ A (φ n))) hv
    have hopen : IsOpen (g '' endWindow T b \ g '' ↑Z) :=
      (((isOpenMap_positiveEndChart q).comp (Homeomorph.addRight _).isOpenMap) _
        (isOpen_endWindow T b)).sdiff (Z.finite_toSet.image g).isClosed
    have hcont := hv'.continuousOn (Eventually.of_forall fun n ↦
      he.comp_continuousOn ((hû (φ n)).continuousOn.mono (sdiff_subset.trans hgΩ))).frequently
    have hB₀ : Continuous B₀ :=
      (TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous
    rw [hset, hA₀]
    refine ⟨v' ∘ B₀, (hv'.comp_of_tendsto hopen hcont (hopen.preimage hB₀) hB₀.continuousOn
      (g := fun n ↦ realChart fun w ↦ (w - c (φ n)) / a (φ n)) (fun _ hx ↦ hx)
      fun x _ ↦ tendsto_realChart_sub_div hc ha ha₀ x).congr fun n y _ ↦ ?_⟩
    simp only [comp_apply, A, realChart_add_mul_realChart_sub_div (hak _)]

/-- **The windows of an end moved by converging affine maps, with one threshold.** Let `H_q` be a
period-one `C³` Hamiltonian and `J_q(t, x)` structures on the tangent spaces of `M`, tame, `C²`
read in the chart at every point of `M` and uniformly tame with respect to an injective `C¹` map
`e : M → F`, with the pushforwards through `e` of the Hamiltonian vector fields of `H'_q` bounded.
There is a threshold `δ > 0` with the following property. Let `Aₖ(w) = cₖ + aₖ w` be affine maps
with `cₖ → c₀`, `aₖ → a₀ ≠ 0`, `aₖ ≠ 0`, and `Kₖ`, `Jₖ` data such that beyond `T ≥ 0` on the end
`q`, read through `Aₖ`, the datum `w ↦ Kₖ(Aₖ w) ∘ (aₖ ·)` is `H_q(t) dt` and `Jₖ` is `J_q(t)`, and
let `Aₖ` map the part `s > T` of the end into open sets `Uₖ`. Then every sequence of `C³`
solutions `uₖ` on `Uₖ` of energy at most `E` has, for each `m ∈ ℕ`, a subsequence converging, read
through `e`, locally uniformly on the window `A₀(g(endWindow))`, for `g(y) = φ'_q(y + (m, 0))`, off
a set at each point of which the energy measure on `Uₖ` of every neighbourhood is eventually at
least `δ`, and near every other point of the window the energy densities are eventually bounded. -/
private theorem exists_pos_forall_subseq_window_realChart_add_mul (hω : ω.IsNondegenerate)
    {H : ThricePuncturedSphere.Puncture → ℝ → M → ℝ} {q : ThricePuncturedSphere.Puncture}
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {κ L : ℝ} (hκ : 0 < κ)
    (hJc : ∀ t x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq t x v))
    (hL : ∀ t x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) x)‖ ≤ L)
    {T : ℝ} (hT : 0 ≤ T) (b : Bool) :
    ∃ δ > 0, ∀ ⦃K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄
      ⦃U : ℕ → Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃c a : ℕ → ℂ⦄ ⦃c₀ a₀ : ℂ⦄,
      Tendsto c atTop (𝓝 c₀) → Tendsto a atTop (𝓝 a₀) → a₀ ≠ 0 → (∀ k, a k ≠ 0) →
      (∀ k w x, T ≤ q.endSign * (q.endCoord w).re →
        (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)) =
          H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ k s t x, T ≤ s →
        J k (realChart (fun w ↦ c k + a k * w) (endChart q (q.endSign * s, t))) x = Jq t x) →
      (∀ k, IsOpen (U k)) →
      (∀ k (ζ : ℝ × ℝ), T < ζ.1 → realChart (fun w ↦ c k + a k * w) (positiveEndChart q ζ) ∈ U k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) (U k)) →
      (∀ k, ∀ z ∈ U k,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z in U k, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E) →
      ∀ m : ℕ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
          (volume.restrict (U (φ n))).withDensity (fun y ↦ ENNReal.ofReal
            (ω.floerEnergyDensity (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)) N) ∧
        (∀ y ∈ (fun y ↦ realChart (fun w ↦ c₀ + a₀ * w) (positiveEndChart q (y + ((m : ℝ), 0)))) ''
            endWindow T b \ Z,
          ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N, ω.floerEnergyDensity
            (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (φ n) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) x ≤ A) ∧
        ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) v atTop
          ((fun y ↦ realChart (fun w ↦ c₀ + a₀ * w) (positiveEndChart q (y + ((m : ℝ), 0)))) ''
            endWindow T b \ Z) := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_comp_positiveEndChart
      (T₀ := T) hH hHs hJq hJt (he.mdifferentiable one_ne_zero) he_inj hκ hJc hL
      (D := Icc (T + 1) (T + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
        ((bif b then 1 / 2 else 0) + 2 / 5)) (isCompact_Icc.prod isCompact_Icc)
      (t₀ := (bif b then 1 / 2 else 0) - 1 / 2)
      (endWindow_closed_subset_Ioi_prod_Ioo (max_le le_rfl hT) b)
  refine ⟨δ, hδ, fun K J U u E c a c₀ a₀ hc ha ha₀ hak hKH hJe hU hUq hu hfl hE0 hE m ↦ ?_⟩
  -- Read the solutions through the affine maps `Aₖ` on the part `s > T` of the end.
  set A : ℕ → ℝ × ℝ → ℝ × ℝ := fun k ↦ realChart fun w ↦ c k + a k * w
  choose hmaps hd hû using fun k ↦
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul (hak k) hHd (hKH k) (hU k)
      (hUq k) (by norm_num) (hu k)
  obtain ⟨φ, hφ, Z, hZΩ, -, hconc, hbd, v, -, hv, -⟩ := hconv
    (K := fun k w x ↦ (K k (c k + a k * w) x).comp (ContinuousLinearMap.mul ℝ ℂ (a k)))
    (J := fun k z ↦ J k (A k z)) (Ω := endWindow T b) (U := fun _ ↦ endRegion q T)
    (u := fun k ↦ u k ∘ A k) (R := fun _ ↦ (m : ℝ)) hKH hJe (isOpen_endWindow T b)
    (endWindow_subset_Icc_prod_Icc T b) (fun _ ↦ Nat.cast_nonneg m) (fun _ ↦ isOpen_endRegion q T)
    (fun _ ζ hζ ↦ positiveEndChart_mem_endRegion q ((le_max_left _ _).trans_lt hζ)) hû
    (fun k z hz ↦ by
      obtain ⟨hu', hK1, hKI⟩ := hd k _ (mem_image_of_mem _ hz)
      rw [TauCeti.Complex.equivRealProdCLM_symm_realChart] at hK1 hKI
      exact isComplexLinearMap_perturbedMFDeriv_comp_realChart_add_mul hu' hK1 hKI
        (hfl k _ (hmaps k hz))) hE0
    (fun k ↦ by
      rw [setLIntegral_floerEnergyDensity_comp_realChart_add_mul (hak k)
        (isOpen_endRegion q T).measurableSet (hd k)]
      exact (lintegral_mono_set (image_subset_iff.2 (hmaps k))).trans (hE k))
  -- Move the convergence, the concentration and the bounds back along the affine maps.
  exact ⟨φ, hφ, concentration_and_tendstoLocallyUniformlyOn_window_realChart_add_mul (c := c)
    (a := a) (φ := φ) hH hHd he.continuous hT (hc.comp hφ.tendsto_atTop)
    (ha.comp hφ.tendsto_atTop) ha₀ hak hKH hU hUq (fun k ↦ (hu k).of_le (by norm_num)) m b hZΩ
    hconc hbd hv⟩

omit [TopologicalSpace M] [CompactSpace M] in
/-- **From end lifts to angular forms.** Let `q` be a puncture and `A(w) = c + a w`, `a ≠ 0`. If the
pullback of `K` along `A ∘ φ_q` is `H(t) dt` for `±s ≥ T₀`, then for `w` off the centre of `q`
with `±s(w) ≥ T₀` the datum `K(A w) ∘ (a ·)` is `H(t(w))` times the angular form of `q`. -/
private theorem comp_mul_eq_smul_endAngularForm {K : ℂ → M → ℂ →L[ℝ] ℝ} {q : Puncture} {c a : ℂ}
    {Hq : ℝ → M → ℝ} {T₀ : ℝ}
    (h : ∀ z x v, T₀ ≤ q.endSign * z.re →
      K (c + a * q.cylindricalEndLift z) x (a * (deriv q.cylindricalEndLift z * v)) =
        v.im * Hq z.im x)
    {w : ℂ} (hw0 : w ≠ q.endCenter) (hw : T₀ ≤ q.endSign * (q.endCoord w).re) (x : M) :
    (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
      Hq (q.endCoord w).im x • q.endAngularForm w := by
  have hwz : q.cylindricalEndLift (q.endCoord w) = w := q.cylindricalEndLift_endCoord hw0
  have hd := q.deriv_cylindricalEndLift_ne_zero (q.endCoord w)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨v, rfl⟩ : ∃ v', v = deriv q.cylindricalEndLift (q.endCoord w) * v' :=
    ⟨v / deriv q.cylindricalEndLift (q.endCoord w), (mul_div_cancel₀ v hd).symm⟩
  have hK := h (q.endCoord w) x v hw
  rw [hwz] at hK
  have hA := q.endAngularForm_cylindricalEndLift (q.endCoord w) v
  rw [hwz] at hA
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', hK,
    smul_apply, smul_eq_mul, hA, mul_comm]

/-! ### The windows of a sphere with moving input ends -/

variable {ι : Type*}

/-- The puncture whose end chart reads the end `j` of a sphere with moving input ends: the end of
`0` for an input end `j = some i`, and the end at `∞` for the output end `j = none`. -/
private def endPuncture : Option ι → Puncture := fun j ↦ j.elim .inf fun _ ↦ .zero

/-- The centre of the affine map reading the end `j`: `c i` on the input end `i`, `0` on the
output end. -/
private def endCentre (c : ι → ℂ) : Option ι → ℂ := fun j ↦ j.elim 0 c

/-- The scale of the affine map reading the end `j`: `a i` on the input end `i`, `1` on the
output end. -/
private def endScale (a : ι → ℂ) : Option ι → ℂ := fun j ↦ j.elim 1 a

/-- The output end is read in the end chart of `∞`. -/
@[simp] private theorem endPuncture_none : endPuncture (none : Option ι) = .inf := rfl

/-- An input end is read in the end chart of `0`. -/
@[simp] private theorem endPuncture_some (i : ι) : endPuncture (some i) = .zero := rfl

/-- The affine map reading the output end has centre `0`. -/
@[simp] private theorem endCentre_none (c : ι → ℂ) : endCentre c none = 0 := rfl

/-- The affine map reading the input end `i` has centre `c i`. -/
@[simp] private theorem endCentre_some (c : ι → ℂ) (i : ι) : endCentre c (some i) = c i := rfl

/-- The affine map reading the output end has scale `1`. -/
@[simp] private theorem endScale_none (a : ι → ℂ) : endScale a none = 1 := rfl

/-- The affine map reading the input end `i` has scale `a i`. -/
@[simp] private theorem endScale_some (a : ι → ℂ) (i : ι) : endScale a (some i) = a i := rfl

/-- The windows covering a sphere with input ends of centres `c i` and scales `a i`: the core, the
points at distance more than `‖a i‖ exp (-2π (T + 2)) / 2` from every centre and less than
`2 exp (2π (T + 2))` from `0`, and on each end `j` the images of the end windows under
`y ↦ A_j(φ'_j(y + (m, 0)))`, for `m ∈ ℕ`, where `A_j(w) = c i + a i w` on the input end `i` and
`A_j = id` on the output end. -/
private noncomputable def movingWindow (T : ℝ) (c a : ι → ℂ) :
    Option (Option ι × ℕ × Bool) → Set (ℝ × ℝ)
  | none => {z | (∀ i, ‖a i‖ * Real.exp (-(2 * Real.pi * (T + 2))) / 2 <
      ‖equivRealProdCLM.symm z - c i‖) ∧
      ‖equivRealProdCLM.symm z‖ < 2 * Real.exp (2 * Real.pi * (T + 2))}
  | some (j, m, b) => (fun y ↦ realChart (fun w ↦ endCentre c j + endScale a j * w)
      (positiveEndChart (endPuncture j) (y + ((m : ℝ), 0)))) '' endWindow T b

/-- The end chart of `0` moved by `w ↦ c + a w` is the end lift `z ↦ c + a φ₀(z)` of the input end
with centre `c` and scale `a`. -/
private theorem realChart_add_mul_endChart_zero (c a : ℂ) (z : ℝ × ℝ) :
    realChart (fun w ↦ c + a * w) (endChart .zero z) =
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) z := by
  rw [realChart_apply, realChart_apply, equivRealProdCLM_symm_endChart]

/-- The positive end chart of `0` moved by `w ↦ c + a w` is the end lift `z ↦ c + a φ₀(z)` of the
input end with centre `c` and scale `a`. -/
private theorem realChart_add_mul_positiveEndChart_zero (c a : ℂ) (ζ : ℝ × ℝ) :
    realChart (fun w ↦ c + a * w) (positiveEndChart .zero ζ) =
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ := by
  rw [positiveEndChart_apply, Puncture.endSign_zero, one_smul, realChart_add_mul_endChart_zero]

/-- **The ends lie in the sphere.** If the scales are nonzero, the discs `‖w - c i‖ < ‖a i‖ / 2` are
pairwise disjoint and the centres lie in the disc `‖w‖ ≤ 2 exp (2πT)`, `T ≥ 0`, then the part
`s > T` of every end, read through its affine map, avoids the centres. -/
private theorem realChart_positiveEndChart_endPuncture_mem {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {T : ℝ} (hT : 0 ≤ T)
    (hcT : ∀ i, ‖c i‖ ≤ 2 * Real.exp (2 * Real.pi * T)) (j : Option ι) {ζ : ℝ × ℝ}
    (hζ : T < ζ.1) :
    realChart (fun w ↦ endCentre c j + endScale a j * w) (positiveEndChart (endPuncture j) ζ) ∈
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} := by
  rcases j with _ | i
  · intro i hi
    have hne : equivRealProdCLM.symm (positiveEndChart .inf ζ) ≠ 0 := by
      rw [positiveEndChart_apply, ← Puncture.endCenter_inf]
      exact equivRealProdCLM_symm_endChart_ne_endCenter _ _
    have hlt := (lt_fst_positiveEndCoord_inf_iff (r := T) hne).1
      (by rwa [fst_positiveEndCoord_positiveEndChart])
    simp only [endCentre_none, endScale_none, endPuncture_none, zero_add, one_mul, realChart_apply,
      ContinuousLinearEquiv.apply_symm_apply] at hi
    rw [hi] at hlt
    linarith [hcT i]
  · intro k
    simp only [endCentre_some, endScale_some, endPuncture_some]
    rw [realChart_add_mul_positiveEndChart_zero]
    exact ThricePuncturedSphere.equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep
      (ha i)
      (hT.trans_lt hζ) k

/-- The output end is read through the identity. -/
private theorem realChart_endCentre_none (c a : ι → ℂ) (z : ℝ × ℝ) :
    realChart (fun w ↦ endCentre c none + endScale a none * w) z = z := by
  simp [realChart_apply]

/-- The scales of the affine maps reading the ends are nonzero. -/
private theorem endScale_ne_zero {a : ι → ℂ} (ha : ∀ i, a i ≠ 0) (j : Option ι) :
    endScale a j ≠ 0 := by
  rcases j with _ | i
  · exact one_ne_zero
  · exact ha i

/-- The windows of a sphere with moving input ends are open. -/
private theorem isOpen_movingWindow [Finite ι] (T : ℝ) {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (k : Option (Option ι × ℕ × Bool)) : IsOpen (movingWindow T c a k) := by
  rcases k with _ | ⟨j, m, b⟩
  · refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    have hcont : Continuous fun z : ℝ × ℝ ↦ equivRealProdCLM.symm z :=
      equivRealProdCLM.symm.continuous
    exact (eventually_all.2 fun i ↦ continuousAt_const.eventually_lt
      ((hcont.sub continuous_const).norm.continuousAt) (hz.1 i)).and
      (hcont.norm.continuousAt.eventually_lt continuousAt_const hz.2)
  · exact ((isOpenMap_realChart_add_mul (endScale_ne_zero ha j)).comp
      ((isOpenMap_positiveEndChart _).comp (Homeomorph.addRight _).isOpenMap)) _
      (isOpen_endWindow T b)

/-- **The windows cover the sphere.** Under the hypotheses of
`realChart_positiveEndChart_endPuncture_mem`, the windows of a sphere with moving input ends cover
the plane minus the centres, and lie in it. -/
private theorem iUnion_movingWindow {c a : ι → ℂ} (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {T : ℝ} (hT : 0 ≤ T)
    (hcT : ∀ i, ‖c i‖ ≤ 2 * Real.exp (2 * Real.pi * T)) :
    ⋃ k, movingWindow T c a k = {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} := by
  refine subset_antisymm (iUnion_subset fun k ↦ ?_) fun z hz ↦ ?_
  · rcases k with _ | ⟨j, m, b⟩
    · intro z hz i hi
      have := hz.1 i
      rw [hi, sub_self, norm_zero] at this
      exact (this.trans_le' (by positivity)).false
    · rintro _ ⟨y, hy, rfl⟩
      exact realChart_positiveEndChart_endPuncture_mem ha hsep hT hcT j
        (endWindow_add_mem_Ioi_prod_Ioo le_rfl (Nat.cast_nonneg m) hy).1
  by_cases hc : (∀ i, ‖a i‖ * Real.exp (-(2 * Real.pi * (T + 2))) / 2 <
      ‖equivRealProdCLM.symm z - c i‖) ∧
      ‖equivRealProdCLM.symm z‖ < 2 * Real.exp (2 * Real.pi * (T + 2))
  · exact mem_iUnion.2 ⟨none, hc⟩
  by_cases hin : ∃ i, ‖equivRealProdCLM.symm z - c i‖ ≤
      ‖a i‖ * Real.exp (-(2 * Real.pi * (T + 2))) / 2
  · -- Close to a centre, so far out on that input end.
    obtain ⟨i, hi⟩ := hin
    set z' := realChart (fun w ↦ (w - c i) / a i) z
    have hz' : equivRealProdCLM.symm z' = (equivRealProdCLM.symm z - c i) / a i :=
      TauCeti.Complex.equivRealProdCLM_symm_realChart _ z
    have hapos := norm_pos_iff.2 (ha i)
    have hne : equivRealProdCLM.symm z' ≠ Puncture.zero.endCenter := by
      rw [hz', Puncture.endCenter_zero]
      exact div_ne_zero (sub_ne_zero.2 (hz i)) (ha i)
    have hs : T + 2 ≤ (positiveEndCoord .zero z').1 := by
      rw [fst_positiveEndCoord, Puncture.endSign_zero, one_mul]
      refine Puncture.le_re_endCoord_of_norm_sub_endCenter_le (by decide) hne ?_
      rw [Puncture.endCenter_zero, sub_zero, hz', norm_div, div_le_iff₀ hapos]
      linarith
    obtain ⟨m, b, y, hy, hyz⟩ := exists_mem_image_positiveEndChart_add hne hs
    refine mem_iUnion.2 ⟨some (some i, m, b), y, hy, ?_⟩
    simp only [endCentre_some, endScale_some, endPuncture_some] at hyz ⊢
    rw [hyz, realChart_add_mul_realChart_sub_div (ha i)]
  · -- Far from `0`, so far out on the output end.
    simp only [not_exists, not_le] at hin
    have hfar : 2 * Real.exp (2 * Real.pi * (T + 2)) ≤ ‖equivRealProdCLM.symm z‖ :=
      not_lt.1 fun h ↦ hc ⟨hin, h⟩
    have h0 : equivRealProdCLM.symm z ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hfar
      linarith [Real.exp_pos (2 * Real.pi * (T + 2))]
    have hs : T + 2 ≤ (positiveEndCoord .inf z).1 := le_of_forall_lt fun r hr ↦
      (lt_fst_positiveEndCoord_inf_iff h0).2 ((mul_lt_mul_of_pos_left
        (Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])) two_pos).trans_le hfar)
    obtain ⟨m, b, y, hy, hyz⟩ :=
      exists_mem_image_positiveEndChart_add (by rwa [Puncture.endCenter_inf]) hs
    exact mem_iUnion.2 ⟨some (none, m, b), y, hy, by
      simpa only [realChart_endCentre_none, endPuncture_none] using hyz⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
/-- **Uniform core windows near a configuration.** Let `p ↦ (c p, a p)` be continuous on a compact
set `C` of parameters, with nonzero scales. Every `p ∈ C` has an open neighbourhood `O` and a
compact window `C' ⊆ C` of parameters containing `O ∩ C`, with a compact set `D` of the domain
that avoids the centres of every configuration of `C'` and contains the core window of every
configuration of `C'`. -/
private theorem exists_isCompact_movingWindow_none_subset [Finite ι] {C : Set P}
    (hC : IsCompact C) {c a : P → ι → ℂ} (hc : ContinuousOn c C) (ha : ContinuousOn a C)
    (ha0 : ∀ p ∈ C, ∀ i, a p i ≠ 0) (T : ℝ) {p : P} (hp : p ∈ C) :
    ∃ O : Set P, IsOpen O ∧ p ∈ O ∧ ∃ C' : Set P, IsCompact C' ∧ C' ⊆ C ∧ O ∩ C ⊆ C' ∧
      ∃ D : Set (ℝ × ℝ), IsCompact D ∧
        (∀ p' ∈ C', D ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p' i}) ∧
        ∀ p' ∈ C', movingWindow T (c p') (a p') none ⊆ D := by
  set ε := Real.exp (-(2 * Real.pi * (T + 2)))
  obtain ⟨r, hr, hri⟩ := Pi.exists_forall_pos_add_lt (x := 0) (y := fun i ↦ ‖a p i‖ * ε / 8)
    fun i ↦ by have := norm_pos_iff.2 (ha0 p hp i); rw [Pi.zero_apply]; positivity
  simp only [Pi.zero_apply, zero_add] at hri
  -- Near `p` within `C`, the centres move by less than `r / 2` and the scales do not halve.
  have hev : ∀ᶠ p' in 𝓝[C] p, ∀ i, ‖c p' i - c p i‖ < r / 2 ∧ ‖a p i‖ < 2 * ‖a p' i‖ := by
    refine eventually_all.2 fun i ↦ ?_
    have hci : ContinuousWithinAt (fun p' ↦ c p' i) C p :=
      (continuous_apply i).continuousAt.comp_continuousWithinAt (hc p hp)
    have hai : ContinuousWithinAt (fun p' ↦ ‖a p' i‖) C p :=
      ((continuous_apply i).continuousAt.comp_continuousWithinAt (ha p hp)).norm
    filter_upwards [hci.eventually (Metric.ball_mem_nhds _ (half_pos hr)),
      hai.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 (ha0 p hp i))))] with p' h₁ h₂
    exact ⟨by simpa [dist_eq_norm] using h₁, by linarith⟩
  obtain ⟨O, hO, hpO, hOC⟩ := mem_nhdsWithin.1 hev
  set C' := C ∩ (fun p' ↦ (c p', a p')) ⁻¹'
    {x : (ι → ℂ) × (ι → ℂ) | ∀ i, ‖x.1 i - c p i‖ ≤ r / 2 ∧ ‖a p i‖ ≤ 2 * ‖x.2 i‖}
  have hC'c : IsClosed C' := (hc.prodMk ha).preimage_isClosed_of_isClosed hC.isClosed <| by
    simp only [ofPred_forall, ofPred_and]
    exact isClosed_iInter fun i ↦
      (isClosed_le (f := fun x : (ι → ℂ) × (ι → ℂ) ↦ ‖x.1 i - c p i‖) (by fun_prop)
        continuous_const).inter
      (isClosed_le (g := fun x : (ι → ℂ) × (ι → ℂ) ↦ 2 * ‖x.2 i‖) continuous_const (by fun_prop))
  set D := equivRealProdCLM.symm ⁻¹' {w : ℂ | (∀ i, r ≤ ‖w - c p i‖) ∧
    ‖w‖ ≤ 2 * Real.exp (2 * Real.pi * (T + 2))}
  have hDc : IsCompact D := equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 <|
    (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset (by
      simp only [ofPred_and, ofPred_forall]
      exact (isClosed_iInter fun i ↦
        isClosed_le (g := fun w : ℂ ↦ ‖w - c p i‖) continuous_const (by fun_prop)).inter
        (isClosed_le (f := fun w : ℂ ↦ ‖w‖) (by fun_prop) continuous_const))
      fun w hw ↦ mem_closedBall_zero_iff.2 hw.2
  refine ⟨O, hO, hpO, C', hC.of_isClosed_subset hC'c inter_subset_left, inter_subset_left,
    fun p' hp' ↦ ⟨hp'.2, fun i ↦ ⟨(hOC hp' i).1.le, (hOC hp' i).2.le⟩⟩, D, hDc, ?_, ?_⟩
  · -- `D` keeps the distance `r / 2` from the centres of every configuration of `C'`.
    intro p' hp' z hz i hi
    have h₁ := hz.1 i
    have h₂ : ‖c p' i - c p i‖ ≤ r / 2 := (hp'.2 i).1
    rw [hi] at h₁
    linarith
  · -- The core window of `p'` keeps the distance `2 r` from the centres of `p'`.
    intro p' hp' z hz
    refine ⟨fun i ↦ ?_, hz.2.le⟩
    have h₁ := hz.1 i
    have h₂ := hp'.2 i
    have h₃ := hri i
    have htri := norm_sub_le_norm_sub_add_norm_sub (equivRealProdCLM.symm z) (c p i) (c p' i)
    rw [norm_sub_rev (c p i) (c p' i)] at htri
    have hε : 0 < ε := Real.exp_pos _
    nlinarith

omit [I.Boundaryless] in
/-- **The data of the ends of a family.** Let `J_p` be structures on spheres with moving input ends,
`C²` read in the charts of `M` on `W ⊇ {(p, z) | p ∈ C, z ∉ {c p i}}`, tame there, and uniformly
tame with respect to `e` over compact parts of that set, and cylindrical on the ends: beyond `T ≥ 0`
on the end `j`, read through its affine map, `J_p` is `J_j(t)`. For `p₀ ∈ C` whose centres lie in
the disc `‖w‖ ≤ 2 exp (2πT)`, there is `κ > 0` such that every `J_j` is `C²` in the charts of `M`,
tame and uniformly tame with constant `κ`, and the pushforwards of the Hamiltonian vector fields of
the end Hamiltonians `H'_j` are bounded. These are properties of `J_{p₀}` on the circles of height
`T + 1` of the ends. -/
private theorem exists_pos_movingEnd_data [Finite ι] (hω : ω.IsNondegenerate)
    {Hj : Option ι → ℝ → M → ℝ} (hH : ∀ j, Periodic (Hj j) 1)
    (hHs : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hj j)))
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} {c a : P → ι → ℂ}
    (hCW : ∀ p ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p i}, (p, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p i}, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ Q : Set (P × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠ c q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    {T : ℝ} (hT : 0 ≤ T) {Jq : Option ι → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ j s t x, T ≤ s → J p (realChart (fun w ↦ endCentre (c p) j +
      endScale (a p) j * w) (endChart (endPuncture j) ((endPuncture j).endSign * s, t))) x =
        Jq j t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {p₀ : P} (hp₀ : p₀ ∈ C) (ha : ∀ i, a p₀ i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a p₀ i‖ / 2 + ‖a p₀ j‖ / 2 ≤ ‖c p₀ i - c p₀ j‖)
    (hcT : ∀ i, ‖c p₀ i‖ ≤ 2 * Real.exp (2 * Real.pi * T)) :
    ∃ κ > 0, ∀ j, (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (Jq j))
          (univ ×ˢ (extChartAt I α).target)) ∧
        (∀ t x, (hω.symplecticFormAt x).Tames (Jq j t x)) ∧
        (∀ t x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jq j t x v)) ∧
        ∃ L, ∀ t x, ‖mvfderiv I e x (ω.hamiltonianVectorField
          (positiveEndHamiltonian (fun _ ↦ Hj j) (endPuncture j) t) x)‖ ≤ L := by
  -- On the end `j` the structures are those of `J_{p₀}` on the circle of height `T + 1`.
  set A : Option ι → ℝ × ℝ → ℝ × ℝ := fun j ↦ realChart fun w ↦ endCentre (c p₀) j +
    endScale (a p₀) j * w
  set γ : Option ι → ℝ → ℝ × ℝ := fun j t ↦
    A j (endChart (endPuncture j) ((endPuncture j).endSign * (T + 1), t))
  have hmem (j : Option ι) (t : ℝ) :
      γ j t ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p₀ i} := by
    simp only [γ, endChart_eq_positiveEndChart]
    exact realChart_positiveEndChart_endPuncture_mem ha hsep hT hcT j (by simp)
  have hJq (j : Option ι) : Jq j = fun t ↦ J p₀ (γ j t) :=
    funext fun t ↦ funext fun x ↦ (hJe p₀ hp₀ j (T + 1) t x (by linarith)).symm
  have hA (j : Option ι) : ContDiff ℝ 2 (A j) :=
    TauCeti.Complex.contDiff_realChart (by fun_prop)
  have hγ (j : Option ι) : ContDiff ℝ 2 (γ j) :=
    (hA j).comp ((contDiff_endChart _ 2).comp (contDiff_const.prodMk contDiff_id))
  have hJqs (j : Option ι) (α : M) : ContDiffOn ℝ 2 (almostComplexInChartAt I α (Jq j))
      (univ ×ˢ (extChartAt I α).target) := by
    have h := (hJ α).comp (s := univ ×ˢ (extChartAt I α).target)
      (f := fun p : ℝ × E ↦ ((p₀, γ j p.1), p.2))
      ((contDiff_const.prodMk ((hγ j).comp contDiff_fst)).prodMk contDiff_snd).contDiffOn
      fun p hp ↦ ⟨hCW p₀ hp₀ _ (hmem j p.1), hp.2⟩
    rw [hJq]
    exact h.congr fun p _ ↦ almostComplexInChartAt_comp (J := uncurry J) (fun t ↦ (p₀, γ j t)) p
  -- One tameness constant serves the circles `γ j` over `0 ≤ t ≤ 1`.
  obtain ⟨κ, hκ, hJcQ⟩ := hJc ({p₀} ×ˢ ⋃ j, γ j '' Icc 0 1)
    (isCompact_singleton.prod (isCompact_iUnion fun j ↦ isCompact_Icc.image (hγ j).continuous))
    (by
      rintro ⟨p, z⟩ ⟨hp, hz⟩
      rw [mem_singleton_iff] at hp
      subst hp
      obtain ⟨j, t, -, hzt⟩ := mem_iUnion.1 hz
      exact ⟨hp₀, hzt ▸ hmem j t⟩)
  refine ⟨κ, hκ, fun j ↦ ⟨hJqs j, fun t x ↦ ?_, fun t x v ↦ ?_,
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le
      (contMDiff_uncurry_positiveEndHamiltonian (hHs j)) (periodic_positiveEndHamiltonian (hH j))
      he⟩⟩
  · rw [hJq]
    exact hJt p₀ hp₀ _ (hmem j t) x
  · -- The end chart is `1`-periodic in `t`, so `γ j t` lies on the arc of `γ j` over `[0, 1)`.
    obtain ⟨t', ht', heq⟩ := (periodic_comp_endChart (endPuncture j) (A j)
      ((endPuncture j).endSign * (T + 1))).exists_mem_Ico₀ one_pos t
    have hγt : γ j t = γ j t' := heq
    have h := hJcQ (p₀, γ j t') ⟨rfl, mem_iUnion.2 ⟨j, t', Ico_subset_Icc_self ht', rfl⟩⟩ x v
    simpa only [hJq, hγt] using h

/-- An end window is the image of an end window of the cylinder under the positive end chart of
its puncture moved by the affine map of the end. -/
private theorem movingWindow_some (T : ℝ) (c a : ι → ℂ) (j : Option ι) (m : ℕ) (b : Bool) :
    movingWindow T c a (some (j, m, b)) =
      (fun y ↦ realChart (fun w ↦ endCentre c j + endScale a j * w)
        (positiveEndChart (endPuncture j) (y + ((m : ℝ), 0)))) '' endWindow T b :=
  (rfl)

omit [NormedSpace ℝ P] in
/-- Along parameters converging within `C`, the centres and scales of the affine map reading an end
converge, for configurations continuous on `C`. -/
private theorem tendsto_endCentre_endScale {C : Set P} {c a : P → ι → ℂ} (hc : ContinuousOn c C)
    (ha : ContinuousOn a C) {p : ℕ → P} (hpC : ∀ k, p k ∈ C) {p₀ : P} (hp₀ : p₀ ∈ C)
    (hp : Tendsto p atTop (𝓝 p₀)) (j : Option ι) :
    Tendsto (fun k ↦ endCentre (c (p k)) j) atTop (𝓝 (endCentre (c p₀) j)) ∧
      Tendsto (fun k ↦ endScale (a (p k)) j) atTop (𝓝 (endScale (a p₀) j)) := by
  have hpw : Tendsto p atTop (𝓝[C] p₀) := tendsto_nhdsWithin_iff.2 ⟨hp, .of_forall hpC⟩
  rcases j with _ | i
  · exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · exact ⟨((continuous_apply i).tendsto _).comp ((hc p₀ hp₀).tendsto.comp hpw),
      ((continuous_apply i).tendsto _).comp ((ha p₀ hp₀).tendsto.comp hpw)⟩

/-- **The windows of a family, with one threshold.** Under the hypotheses of the main theorem
below, with the end data read through the affine maps of the ends beyond a height `T ≥ 0` beyond
which the centres lie in the disc `‖w‖ ≤ 2 exp (2πT)`, there is a threshold `δ > 0` such that on
every window for the configuration of a limit `p₀` of the parameters, every subsequence of a
sequence of solutions with energy at most `E` has a further subsequence along which the solutions
read through `e` converge off a set at each point of which the energy measure of every
neighbourhood is eventually at least `δ`, and near every other point of the window the energy
densities are eventually bounded. -/
private theorem exists_pos_forall_movingWindow [Finite ι] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate)
    {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C) (hCne : C.Nonempty)
    {c a : P → ι → ℂ} (hc : ContinuousOn c C) (ha : ContinuousOn a C)
    (ha0 : ∀ p ∈ C, ∀ i, a p i ≠ 0)
    (hsep : ∀ p ∈ C, Pairwise fun i j ↦ ‖a p i‖ / 2 + ‖a p j‖ / 2 ≤ ‖c p i - c p j‖)
    {T : ℝ} (hT : 0 ≤ T) (hcT : ∀ p ∈ C, ∀ i, ‖c p i‖ ≤ 2 * Real.exp (2 * Real.pi * T))
    (hCW : ∀ p ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p i}, (p, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p i}, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ Q : Set (P × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠ c q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ Q : Set (P × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠ c q.1 i) →
      ∃ B, ∀ q ∈ Q, ∀ x,
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ B ∧
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y Complex.I) x)‖ ≤ B)
    {Hj : Option ι → ℝ → M → ℝ} (hH : ∀ j, Periodic (Hj j) 1)
    (hHs : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hj j)))
    {Jq : Option ι → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hKj : ∀ p ∈ C, ∀ j w x,
      T ≤ (endPuncture j).endSign * ((endPuncture j).endCoord w).re →
      (K p (endCentre (c p) j + endScale (a p) j * w) x).comp
          (ContinuousLinearMap.mul ℝ ℂ (endScale (a p) j)) =
        Hj j ((endPuncture j).endCoord w).im x • (endPuncture j).endAngularForm w)
    (hJj : ∀ p ∈ C, ∀ j s t x, T ≤ s → J p (realChart (fun w ↦ endCentre (c p) j +
      endScale (a p) j * w) (endChart (endPuncture j) ((endPuncture j).endSign * s, t))) x =
        Jq j t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃p₀ : P⦄, (∀ k, p k ∈ C) → p₀ ∈ C →
      Tendsto p atTop (𝓝 p₀) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k)
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i},
        0 ≤ ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i}) →
      0 ≤ E →
      (∀ k, ∫⁻ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i},
        ENNReal.ofReal (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
          ENNReal.ofReal E) →
      (∀ k, ∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i}, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∀ i ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
        (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
          (volume.restrict
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p (ψ (φ n))) i}).withDensity
            (fun y ↦ ENNReal.ofReal
              (ω.floerEnergyDensity (fun z x ↦ K (p (ψ (φ n))) (equivRealProdCLM.symm z) x 1)
                (fun z x ↦ K (p (ψ (φ n))) (equivRealProdCLM.symm z) x Complex.I)
                (u (ψ (φ n))) y)) N) ∧
        (∀ y ∈ movingWindow T (c p₀) (a p₀) i \ Z, ∃ N ∈ 𝓝 y, ∃ A, ∀ᶠ n in atTop, ∀ x ∈ N,
          ω.floerEnergyDensity (fun z x ↦ K (p (ψ (φ n))) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (ψ (φ n))) (equivRealProdCLM.symm z) x Complex.I) (u (ψ (φ n))) x ≤
              A) ∧
        ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (ψ (φ n))) v atTop
          (movingWindow T (c p₀) (a p₀) i \ Z) := by
  obtain ⟨p₁, hp₁⟩ := hCne
  -- The thresholds of the two windows of each end, uniform in the affine maps.
  obtain ⟨κ, hκ, hq⟩ := exists_pos_movingEnd_data hω hH (fun j ↦ (hHs j).of_le (by norm_num)) hCW
    hJ hJt hJc hT hJj he hp₁ (ha0 p₁ hp₁) (hsep p₁ hp₁) (hcT p₁ hp₁)
  choose δe hδe hconve using fun j b ↦ exists_pos_forall_subseq_window_realChart_add_mul hω
    (H := fun _ ↦ Hj j) (q := endPuncture j) (hH j) (hHs j) (hq j).1 (hq j).2.1 he he_inj hκ
    (hq j).2.2.1 (hq j).2.2.2.choose_spec hT b
  -- The thresholds of the core windows of finitely many compact windows of parameters covering `C`.
  have hcore (p : C) := exists_isCompact_movingWindow_none_subset hC hc ha ha0 T p.property
  choose O hO hpO C' hC' hC'C hOC' D hD hDS hcoreD using hcore
  have hQ (p : C) : ∀ q ∈ C' p ×ˢ D p, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠ c q.1 i :=
    fun q hq ↦ ⟨hC'C p hq.1, hDS p q.1 hq.1 hq.2⟩
  choose κc hκc hJcc using fun p : C ↦ hJc _ ((hC' p).prod (hD p)) (hQ p)
  choose Bc hBc using fun p : C ↦ hB _ ((hC' p).prod (hD p)) (hQ p)
  choose δc hδc hconvc using fun r : C ↦
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
      (Ks := fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I)
      (he.mdifferentiable one_ne_zero) he_inj hW (hC' r) (hD r)
      (fun q hq ↦ hCW _ (hQ r q hq).1 _ (hQ r q hq).2) hJ hXs hXt
      (fun p' hp' z hz x ↦ hJt _ (hC'C r hp') z (hDS r p' hp' hz) x) (hκc r)
      (fun p' hp' z hz ↦ hJcc r (p', z) ⟨hp', hz⟩)
      (fun p' hp' z hz x ↦ (hBc r (p', z) ⟨hp', hz⟩ x).1)
      fun p' hp' z hz x ↦ (hBc r (p', z) ⟨hp', hz⟩ x).2
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun p : C ↦ O p) (fun p ↦ hO p)
    fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hpO _⟩
  obtain ⟨δ, hδ, hδle⟩ := Pi.exists_forall_pos_add_lt (ι := {p // p ∈ t} ⊕ (Option ι × Bool))
    (x := 0) (y := Sum.elim (fun p ↦ δc p.val) fun jb ↦ δe jb.1 jb.2)
    fun x ↦ by rcases x with p | jb <;> simp [hδc, hδe]
  simp only [Pi.zero_apply, zero_add] at hδle
  refine ⟨δ, hδ, fun p u E p₀ hpC hp₀ hp hu hfl h0 hint hE0 hEl hE i ψ hψ ↦ ?_⟩
  rcases i with _ | ⟨j, m, b⟩
  · -- The core window lies in the compact window `D q` of a member `q` of the cover.
    obtain ⟨q, hqt, hp₀q⟩ : ∃ q ∈ t, p₀ ∈ O q := by
      simpa only [mem_iUnion, exists_prop] using ht hp₀
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually ((hO q).mem_nhds hp₀q))
    have hpC' (k : ℕ) : p (ψ (k + N)) ∈ C' q :=
      hOC' q ⟨hN _ ((Nat.le_add_left N k).trans (hψ.id_le _)), hpC _⟩
    have hΩD := hcoreD q p₀ (hOC' q ⟨hp₀q, hp₀⟩)
    have hΩS (k : ℕ) := hΩD.trans (hDS q _ (hpC' k))
    have hΩo := isOpen_movingWindow T (c := c p₀) (ha0 p₀ hp₀) none
    obtain ⟨φ, hφ, -, -, -, Z, -, -, hconc, hbd, v, -, hv, -⟩ := hconvc q (Ω := movingWindow T
      (c p₀) (a p₀) none) (p := fun k ↦ p (ψ (k + N))) (u := fun k ↦ u (ψ (k + N))) hΩo hΩD hpC'
      (fun k ↦ (hu _).mono (hΩS k)) (fun k z hz ↦ hfl _ z (hΩS k hz))
      (fun k ↦ (hint _).mono_set (hΩS k))
      fun k ↦ (setIntegral_mono_set (hint _) (ae_restrict_of_forall_mem
        (isOpen_forall_ne equivRealProdCLM.symm.continuous).measurableSet (h0 _))
        (ae_of_all _ (hΩS k))).trans (hE _)
    refine ⟨fun n ↦ φ n + N, fun n n' h ↦ Nat.add_lt_add_right (hφ h) N, ↑Z, ?_, ?_, e ∘ v, hv⟩
    · -- The energy over the discs about the bubbling points is energy over the domain.
      intro z hz N' hN'
      obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN'
      filter_upwards [hconc z hz ε hε] with n hn
      exact TauCeti.MeasureTheory.ofReal_le_withDensity_of_le_setIntegral
        (measurableSet_ball.inter hΩo.measurableSet) (inter_subset_right.trans (hΩS (φ n)))
        (inter_subset_left.trans hεN) ((hδle (.inl ⟨q, hqt⟩)).le.trans hn)
    · -- A compact neighbourhood of a point off the bubbling points carries a bound.
      exact forall_exists_mem_nhds_eventually_forall_le_of_isCompact
        (hΩo.sdiff Z.finite_toSet.isClosed) fun L hLc hLΩ ↦
          (hbd L hLc hLΩ).imp fun _ hA ↦ .of_forall hA
  · -- Read the end `j` through its affine maps at the parameters.
    obtain ⟨hcj, haj⟩ := tendsto_endCentre_endScale hc ha (fun k ↦ hpC (ψ k)) hp₀
      (hp.comp hψ.tendsto_atTop) j
    obtain ⟨φ, hφ, Z, hconc, hbd, v, hv⟩ := hconve j b (K := fun k ↦ K (p (ψ k)))
      (J := fun k ↦ J (p (ψ k)))
      (U := fun k ↦ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p (ψ k)) i}) (u := u ∘ ψ)
      hcj haj (endScale_ne_zero (ha0 p₀ hp₀) j) (fun k ↦ endScale_ne_zero (ha0 _ (hpC _)) j)
      (fun k w x hw ↦ hKj _ (hpC _) j w x hw) (fun k s t x hs ↦ hJj _ (hpC _) j s t x hs)
      (fun k ↦ isOpen_forall_ne equivRealProdCLM.symm.continuous)
      (fun k ζ hζ ↦ realChart_positiveEndChart_endPuncture_mem (ha0 _ (hpC _)) (hsep _ (hpC _)) hT
        (hcT _ (hpC _)) j hζ)
      (fun k ↦ hu _) (fun k ↦ hfl _) hE0 (fun k ↦ hEl _) m
    rw [movingWindow_some]
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hconc z hz N hN).mono fun n hn ↦
      (ENNReal.ofReal_le_ofReal (hδle (.inr (j, b))).le).trans hn, hbd, v, hv⟩

omit [NormedSpace ℝ P] in
/-- For centres continuous on a compact set `C`, beyond every `T₀` there is a height `T > 0` such
that the centres lie in the disc `‖w‖ ≤ 2 exp (2πT)`. -/
private theorem exists_pos_le_and_norm_le_two_mul_exp [Finite ι] {C : Set P} (hC : IsCompact C)
    {c : P → ι → ℂ} (hc : ContinuousOn c C) (T₀ : ℝ) :
    ∃ T, 0 < T ∧ T₀ ≤ T ∧ ∀ p ∈ C, ∀ i, ‖c p i‖ ≤ 2 * Real.exp (2 * Real.pi * T) := by
  choose Ri hRi using fun i ↦ hC.exists_bound_of_continuousOn
    ((continuous_apply i).comp_continuousOn hc)
  obtain ⟨R, hR⟩ := (Set.finite_range Ri).bddAbove
  refine ⟨max T₀ 0 + 1 + max R 0, by positivity, by linarith [le_max_left T₀ 0, le_max_right R 0],
    fun p hp i ↦ ?_⟩
  have h1 : ‖c p i‖ ≤ R := (hRi i p hp).trans (hR (mem_range_self i))
  have h2 := Real.add_one_le_exp (2 * Real.pi * (max T₀ 0 + 1 + max R 0))
  nlinarith [Real.two_le_pi, le_max_left R 0, le_max_right T₀ 0, le_max_right R 0]

omit [TopologicalSpace M] [CompactSpace M] in
/-- **The data of the ends, read through their affine maps.** If the pullback of `K` along the end
lift `z ↦ c i + a i φ₀(z)` of every input end is `H_i(t) dt` for `s ≥ T₀`, and its pullback along
`φ_∞` is `H_∞(t) dt` for `s ≤ -T₀`, then beyond every `T ≥ T₀`, `T > 0`, the datum
`w ↦ K(A_j w) ∘ (a_j ·)` read through the affine map `A_j` of every end `j` is `H_j(t)` times the
angular form of its puncture. -/
private theorem comp_mul_eq_smul_endAngularForm_endPuncture {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {c a : ι → ℂ} {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ} {T₀ : ℝ}
    (hKH : ∀ i z x v, T₀ ≤ z.re →
      K (c i + a i * Puncture.zero.cylindricalEndLift z) x
          (a i * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKH' : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    {T : ℝ} (hT : 0 < T) (hT₀ : T₀ ≤ T) (j : Option ι) (w : ℂ) (x : M)
    (hw : T ≤ (endPuncture j).endSign * ((endPuncture j).endCoord w).re) :
    (K (endCentre c j + endScale a j * w) x).comp
        (ContinuousLinearMap.mul ℝ ℂ (endScale a j)) =
      j.elim Hout H ((endPuncture j).endCoord w).im x • (endPuncture j).endAngularForm w := by
  have hw0 : w ≠ (endPuncture j).endCenter := by
    rintro rfl
    rw [Puncture.re_endCoord_endCenter, mul_zero] at hw
    linarith
  rcases j with _ | i
  · exact comp_mul_eq_smul_endAngularForm (fun z x v hz ↦ by
      simpa using hKH' z x v (by
        simp only [endPuncture_none, Puncture.endSign_inf] at hz; linarith))
      hw0 (hT₀.trans hw) x
  · exact comp_mul_eq_smul_endAngularForm (fun z x v hz ↦ hKH i z x v
      (by simpa using hz)) hw0 (hT₀.trans hw) x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ⊤ M] [CompactSpace M] in
/-- **The structures on the ends, read through their affine maps.** If `J` is `J_i(t)` beyond
`T₀` on the input end `i`, read through its end lift `z ↦ c i + a i φ₀(z)`, and `J_∞(t)` beyond
`T₀` on the output end, read through `φ_∞`, then beyond every `T ≥ T₀` it is `J_j(t)` on every end
`j`, read through the end chart of its puncture moved by its affine map. -/
private theorem eq_of_realChart_endChart_endPuncture
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {c a : ι → ℂ} {T₀ : ℝ}
    {Jin : ι → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ i s t x, T₀ ≤ s → J (realChart (fun z ↦ c i + a i *
      Puncture.zero.cylindricalEndLift z) (s, t)) x = Jin i t x)
    (hJe' : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    {T : ℝ} (hT₀ : T₀ ≤ T) (j : Option ι) (s t : ℝ) (x : M) (hs : T ≤ s) :
    J (realChart (fun w ↦ endCentre c j + endScale a j * w)
      (endChart (endPuncture j) ((endPuncture j).endSign * s, t))) x = j.elim Jout Jin t x := by
  rcases j with _ | i
  · rw [realChart_endCentre_none]
    simpa using hJe' s t x (hT₀.trans hs)
  · simp only [endPuncture_some, endCentre_some, endScale_some, Puncture.endSign_zero, one_mul]
    rw [realChart_add_mul_endChart_zero]
    exact hJe i s t x (hT₀.trans hs)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Continuity of the limit off the limit centres.** Let the centres `cₙ` converge to `c₀`, and
let `fₙ` be continuous on the plane minus the centres `cₙ`. If the `fₙ` converge locally uniformly
on an open set `s` avoiding the centres `c₀`, their limit is continuous on `s`: near every point of
`s` the `fₙ` are eventually continuous, since the centres `cₙ` eventually stay away from it. -/
private theorem continuousOn_of_tendstoLocallyUniformlyOn_of_tendsto_centre [Finite ι]
    {X : Type*} [UniformSpace X] {c : ℕ → ι → ℂ} {c₀ : ι → ℂ} {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    (hsc : s ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c₀ i})
    (hc : ∀ i, Tendsto (fun n ↦ c n i) atTop (𝓝 (c₀ i))) {f : ℕ → ℝ × ℝ → X}
    (hf : ∀ n, ContinuousOn (f n) {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c n i})
    {g : ℝ × ℝ → X} (h : TendstoLocallyUniformlyOn f g atTop s) : ContinuousOn g s := by
  intro z hz
  -- Near `z`, the plane minus the centres `cₙ` eventually contains a neighbourhood of `z`.
  obtain ⟨N, hN, hNc⟩ := exists_mem_nhds_eventually_subset_setOf_forall_ne
    equivRealProdCLM.symm.continuous (tendsto_pi_nhds.2 hc) (hsc hz)
  have hNo : IsOpen (interior N ∩ s) := isOpen_interior.inter hs
  refine (((h.mono inter_subset_right).continuousOn (hNc.mono fun n hn ↦
    (hf n).mono (inter_subset_left.trans (interior_subset.trans hn))).frequently
    ).continuousAt (hNo.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hN, hz⟩)).continuousWithinAt

/-- **Families of spheres with moving input ends in a closed manifold converge off finitely many
bubbling points on the whole domain.** Let `ω` be a nondegenerate two-form on a closed manifold
`M`, and let `K_p` and `J_p(z, x)` be perturbations and structures on spheres with input ends of
centres `c p i` and nonzero scales `a p i` and output end at `∞`, depending on a parameter `p` of a
finite-dimensional real normed space `P`, with `p ↦ (c p, a p)` continuous on a compact window `C`
and the discs `‖w - c p i‖ < ‖a p i‖ / 2` pairwise disjoint for `p ∈ C`. Suppose that, read in the
chart at every point of `M`, the structures and the Hamiltonian vector fields of the two components
of `K_p` are `C²` jointly in `(p, z, y)` on `W × (chart target)` for an open `W` containing the
points `(p, z)` with `p ∈ C` and `z` off the centres of `p`, that `J_p` is tamed by `ω` there and,
over every compact part of that set, uniformly tame with respect to `e` with the pushforwards
through `e` of the Hamiltonian vector fields of `K_p` bounded, and that the data are cylindrical on
the ends with data independent of `p`: beyond `T₀` on the input end `i`, read through its end lift
`z ↦ c p i + a p i φ₀(z)`, `K_p` is `H_i(t) dt` and `J_p` is `J_i(t, x)`, and beyond `T₀` on the
output end, read through `φ_∞`, `K_p` is `H_∞(t) dt` and `J_p` is `J_∞(t, x)`. Here the `H_i` and
`H_∞` are period-one `C³` Hamiltonians, and `e : M → F` is an injective `C¹` map into a normed
space, such as the Whitney embedding. There is a threshold `δ > 0` with the following property.
Let `uₖ` be `C³` solutions of `(du - X_{K_{pₖ}})^{0,1} = 0` for `J_{pₖ}(z, u)` on the plane minus
the centres of `pₖ ∈ C`, with integrable energy density and Floer energy at most `E` there. Then
there are a subsequence `φ`, a limit `p₀ ∈ C` of the parameters `p_{φ n}`, a finite set `Z` off the
centres of `p₀` with `#Z * δ ≤ E` and a map `v`, continuous off `Z` and the centres of `p₀`, such
that along `φ` every disc about a point of `Z` eventually carries energy at least `δ`, the energy
densities are eventually bounded near every other point off the centres of `p₀`, and the solutions
converge to `v` there, locally uniformly after applying `e` and pointwise in `M`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_movingEnds
    [Finite ι] [FiniteDimensional ℝ P] (hω : ω.IsNondegenerate) {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    {c a : P → ι → ℂ} (hc : ContinuousOn c C) (ha : ContinuousOn a C)
    (ha0 : ∀ p ∈ C, ∀ i, a p i ≠ 0)
    (hsep : ∀ p ∈ C, Pairwise fun i j ↦ ‖a p i‖ / 2 + ‖a p j‖ / 2 ≤ ‖c p i - c p j‖)
    (hCW : ∀ p ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p i}, (p, z) ∈ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x 1)) (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (equivRealProdCLM.symm z) x Complex.I))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p i}, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ Q : Set (P × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠ c q.1 i) →
      ∃ κ > 0, ∀ q ∈ Q, ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ Q : Set (P × (ℝ × ℝ)), IsCompact Q →
      (∀ q ∈ Q, q.1 ∈ C ∧ ∀ i, equivRealProdCLM.symm q.2 ≠ c q.1 i) →
      ∃ B, ∀ q ∈ Q, ∀ x,
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y 1) x)‖ ≤ B ∧
        ‖mvfderiv I e x (ω.hamiltonianVectorField
          (fun y ↦ K q.1 (equivRealProdCLM.symm q.2) y Complex.I) x)‖ ≤ B)
    {T₀ : ℝ} {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ}
    (hKH : ∀ p ∈ C, ∀ i z x v, T₀ ≤ z.re →
      K p (c p i + a p i * Puncture.zero.cylindricalEndLift z) x
          (a p i * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKH' : ∀ p ∈ C, ∀ z x v, z.re ≤ -T₀ →
      K p (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hout))
    {Jin : ι → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ i s t x, T₀ ≤ s → J p (realChart (fun z ↦ c p i + a p i *
      Puncture.zero.cylindricalEndLift z) (s, t)) x = Jin i t x)
    (hJe' : ∀ p ∈ C, ∀ s t x, T₀ ≤ s → J p (endChart .inf (-s, t)) x = Jout t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k)
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i}) →
      (∀ k, ∫ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i}, ω.floerEnergyDensity
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M),
        ↑Z ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p₀ i} ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩
            {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p (φ n)) i},
          ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ y ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p₀ i} \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A,
          ∀ᶠ n in atTop, ∀ w ∈ N,
            ω.floerEnergyDensity (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ K (p (φ n)) (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) w ≤ A) ∧
        ContinuousOn v ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p₀ i} \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          ({z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p₀ i} \ ↑Z) ∧
        ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p₀ i} \ ↑Z,
          Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- Without parameters there are no sequences of solutions.
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨1, one_pos, fun p _ _ hpC ↦ absurd (hpC 0) (notMem_empty _)⟩
  -- A height `T > 0` beyond `T₀` such that the centres lie in the disc `‖w‖ ≤ 2 exp (2πT)`, and
  -- the data of each end read through its affine map beyond `T`.
  obtain ⟨T, hT0, hT₀, hcT⟩ := exists_pos_le_and_norm_le_two_mul_exp hC hc T₀
  have hHj (j : Option ι) : Periodic (j.elim Hout H) 1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (j.elim Hout H)) := by
    rcases j with _ | i
    · exact ⟨hHout, hHouts⟩
    · exact ⟨hH i, hHs i⟩
  obtain ⟨δ, hδ, hwin⟩ := exists_pos_forall_movingWindow hω hW hC hCne hc ha ha0 hsep hT0.le hcT
    hCW hJ hXs hXt hJt hJc hB (fun j ↦ (hHj j).1) (fun j ↦ (hHj j).2)
    (fun p hp ↦ comp_mul_eq_smul_endAngularForm_endPuncture (hKH p hp) (hKH' p hp) hT0 hT₀)
    (fun p hp ↦ eq_of_realChart_endChart_endPuncture (hJe p hp) (hJe' p hp) hT₀) he he_inj
  refine ⟨δ, hδ, fun p u E hpC hu hfl hint hE ↦ ?_⟩
  have hS (k : ℕ) : IsOpen {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i} :=
    isOpen_forall_ne equivRealProdCLM.symm.continuous
  -- The energy densities are nonnegative, so the energies bound the energy measures.
  have h0 (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i}) :=
    floerEnergyDensity_nonneg hω (hJt _ (hpC k) z hz _) (hfl k z hz)
  have hE0 : 0 ≤ E := (setIntegral_nonneg (hS 0).measurableSet (h0 0)).trans (hE 0)
  have hEl (k : ℕ) : ∫⁻ z in {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p k) i},
      ENNReal.ofReal (ω.floerEnergyDensity (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p k) (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint k)
      (ae_restrict_of_forall_mem (hS k).measurableSet (h0 k))]
    exact ENNReal.ofReal_le_ofReal (hE k)
  -- First make the parameters converge.
  obtain ⟨p₀, hp₀, ψ, hψ, hpψ⟩ := hC.tendsto_subseq hpC
  -- Assemble the windows of the limit configuration by the diagonal argument.
  obtain ⟨φ, Z, g, hφ, hZ, hcard, hconc, hbd, hconv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le
      (isOpen_movingWindow T (c := c p₀) (ha0 p₀ hp₀))
      (F := fun k ↦ e ∘ u (ψ k)) (G := fun k ↦ ω.floerEnergyDensity
        (fun z x ↦ K (p (ψ k)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (p (ψ k)) (equivRealProdCLM.symm z) x Complex.I) (u (ψ k)))
      (μ := fun k ↦ (volume.restrict
        {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c (p (ψ k)) i}).withDensity fun y ↦
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ K (p (ψ k)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (p (ψ k)) (equivRealProdCLM.symm z) x Complex.I) (u (ψ k)) y))
      (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
      (fun k ↦ (measure_mono (subset_univ _)).trans (by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact hEl (ψ k)))
      (hwin (p := p ∘ ψ) (u := u ∘ ψ) (fun k ↦ hpC _) hp₀ hpψ (fun k ↦ hu _) (fun k ↦ hfl _)
        (fun k ↦ h0 _) (fun k ↦ hint _) hE0 (fun k ↦ hEl _) fun k ↦ hE _)
  rw [iUnion_movingWindow (ha0 p₀ hp₀) (hsep p₀ hp₀) hT0.le (hcT p₀ hp₀)] at hZ hbd hconv
  set S₀ := {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c p₀ i}
  have hS₀ : IsOpen (S₀ \ ↑Z) :=
    (isOpen_forall_ne equivRealProdCLM.symm.continuous).sdiff Z.finite_toSet.isClosed
  -- The limit is continuous: near a point off the centres of `p₀`, the solutions are eventually
  -- defined, since the centres of the parameters converge to those of `p₀`.
  have hgc : ContinuousOn g (S₀ \ ↑Z) :=
    continuousOn_of_tendstoLocallyUniformlyOn_of_tendsto_centre hS₀ sdiff_subset
      (fun i ↦ ((continuous_apply i).tendsto _).comp ((hc p₀ hp₀).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hpψ.comp hφ.tendsto_atTop, .of_forall fun n ↦ hpC _⟩)))
      (fun n ↦ he.continuous.comp_continuousOn (hu _).continuousOn) hconv
  -- The limit is read back in `M` through the embedding `e`.
  obtain ⟨v, hv, -, hev, hpt⟩ := isCompact_univ.exists_tendsto_of_tendsto_comp
    he.continuous.continuousOn he_inj.injOn (fun _ _ ↦ .of_forall fun _ ↦ mem_univ _) hgc
    fun z hz ↦ hconv.tendsto_at hz
  refine ⟨ψ ∘ φ, hψ.comp hφ, p₀, hp₀, hpψ.comp hφ.tendsto_atTop, Z, v, hZ,
    (ENNReal.natCast_mul_ofReal_le_ofReal_iff hE0).1 hcard, fun z hz ε hε ↦ ?_, hbd, hv,
    hconv.congr_right fun y hy ↦ (hev hy).symm, hpt⟩
  -- The energy measure of a disc is the energy over its part in the domain.
  filter_upwards [hconc z hz _ (ball_mem_nhds z hε)] with n hn
  exact TauCeti.MeasureTheory.le_setIntegral_of_ofReal_le_withDensity measurableSet_ball
    (hS _).measurableSet ((hint _).mono_set inter_subset_right) (fun y hy ↦ h0 _ y hy.2) hn

/-! ### Asymptotic orbits at the ends -/

omit [I.Boundaryless] in
/-- **An end read through an affine map breaks off an orbit.** Let `A(w) = c + a w`, `a ≠ 0`, let
the datum `w ↦ K(A w) ∘ (a ·)` be `H_q(t) dt` beyond `T` on the end of `q`, and let `A` send the
part `s > T` of the positive end chart of `q` into an open set `U`. Let `v` be a `C¹` solution of
the Floer equation for `K` and `J` on `U`, of finite energy there, with `J` uniformly tame with
respect to `e` on compact subsets of `U`, and on the end read through `A` let `J` be a structure
`J_q(t, x)` beyond `T`. Then there are a `1`-periodic orbit `y` of `H_q` and `σ_n → ∞` such that
the loops `t ↦ v(A(φ_q(±σ_n, t)))` converge to `y`. -/
private theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ}
    {H : Puncture → ℝ → M → ℝ} {q : Puncture} {c a : ℂ} (ha : a ≠ 0) {T : ℝ}
    (hKH : ∀ w x, T ≤ q.endSign * (q.endCoord w).re →
      (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a) =
        H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, T < ζ.1 → realChart (fun w ↦ c + a * w) (positiveEndChart q ζ) ∈ U)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ s t x, T ≤ s → J (realChart (fun w ↦ c + a * w) (positiveEndChart q (s, t))) x =
      Jq t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (realChart (fun w ↦ c + a * w)
          (endChart q (q.endSign * σ n, t))))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (realChart (fun w ↦ c + a * w)
          (endChart q (q.endSign * σ n, t)))) atTop (𝓝 (y t)) := by
  set A := realChart fun w ↦ c + a * w
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  obtain ⟨hmaps, hd, hcomp⟩ :=
    mapsTo_and_mdifferentiableAt_and_contMDiffOn_comp_realChart_add_mul ha hHd hKH hU hUq le_rfl hv
  -- One circle `s = T + 1` of the end, a compact subset of `U`, carries every structure of the end.
  have hcirc : Continuous fun t : ℝ ↦ A (positiveEndChart q (T + 1, t)) :=
    (TauCeti.Complex.contDiff_realChart (n := 0) (by fun_prop)).continuous.comp
      ((contDiff_positiveEndChart q 0).continuous.comp (by fun_prop))
  obtain ⟨κ, hκ, hκQ⟩ := hJc _ (by rintro _ ⟨t, -, rfl⟩; exact hUq _ (by simp))
    (isCompact_Icc.image hcirc)
  have hJqper : Periodic Jq 1 := fun t ↦ funext fun x ↦ by
    rw [← hJq (T + 1) (t + 1) x (by linarith), ← hJq (T + 1) t x (by linarith),
      positiveEndChart_add_one]
  have htame (z : ℝ × ℝ) (hz : z ∈ endRegion q T) (x : M) (w : TangentSpace I x) :
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J (A z) x w) := by
    set t := (positiveEndCoord q z).2
    have hz' : J (A z) x = Jq t x := by
      have h := hJq (positiveEndCoord q z).1 t x hz.2.le
      rwa [Prod.mk.eta, positiveEndChart_positiveEndCoord q hz.1] at h
    rw [hz', ← hJqper.apply_fract t, ← hJq (T + 1) _ x (by linarith)]
    exact hκQ _ ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩ x w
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
  obtain ⟨y, hy, -, σ, hσ, hconv, hpt⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_endChart_of_floer_of_isOpen
      (K := fun w x ↦ (K (c + a * w) x).comp (ContinuousLinearMap.mul ℝ ℂ a)) q hKH hH hHs he
      isCompact_univ he_inj.injOn (fun p _ ↦ hde p) (isOpen_endRegion q T) hcomp
      (fun _ _ ↦ mem_univ _) (fun z ↦ J (A z) (v (A z))) hκ (fun z hz w ↦ htame z hz _ w) hfl'
      hEU (a := T) fun ζ hζ ↦ positiveEndChart_mem_endRegion q hζ
  exact ⟨y, hy, σ, hσ, hconv, hpt⟩

omit [I.Boundaryless] in
/-- **A finite-energy Floer solution breaks off an orbit along an input end of a sphere with moving
input ends.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let the datum `K` be
`H(t) dt` beyond `T₀` on the input end with centre `c` and scale `a ≠ 0`, read through its end lift
`z ↦ c + a φ₀(z)`, for a period-one `C¹` Hamiltonian `H`. Let `v` be a `C¹` solution of the Floer
equation for `K` and the structures `J` on an open set `U` containing the part `s > T` of that end,
of finite energy on `U`. Let `e : M → F` be an injective `C¹` immersion into a finite-dimensional
normed space, such as the Whitney embedding, let `J` be uniformly tame with respect to `e` on every
compact subset of `U`, and let `J` be a structure `J_in(t, x)` beyond `T₀` on the end. Then there
are a `1`-periodic orbit `y` of `H` and `σ_n → ∞` such that the loops
`t ↦ v(c + a φ₀(σ_n + i t))` converge to `y`, pointwise in `M` and uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_cylindricalEndLift_of_floer
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {c a : ℂ}
    (ha : a ≠ 0) {T₀ : ℝ} {Hin : ℝ → M → ℝ}
    (hKH : ∀ z x v, T₀ ≤ z.re →
      K (c + a * Puncture.zero.cylindricalEndLift z) x
          (a * (deriv Puncture.zero.cylindricalEndLift z * v)) = v.im * Hin z.im x)
    (hH : Periodic Hin 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hin))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ ζ : ℝ × ℝ, T < ζ.1 →
      realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) ζ ∈ U)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jin : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s →
      J (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (s, t)) x = Jin t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hin t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (realChart
          (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z) (σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (realChart (fun z ↦ c + a * Puncture.zero.cylindricalEndLift z)
          (σ n, t))) atTop (𝓝 (y t)) := by
  set T' := max (max T₀ T) 1
  obtain ⟨y, hy, σ, hσ, hconv, hpt⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart hω
      (H := fun _ ↦ Hin) (q := .zero) ha (T := T')
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm (fun z x v hz ↦ hKH z x v (by simpa using hz))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        ((le_max_left T₀ T).trans ((le_max_left _ 1).trans hw)) x)
      hH hHs he he_inj hde hU
      (fun ζ hζ ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact hUT ζ (((le_max_right T₀ T).trans (le_max_left _ 1)).trans_lt hζ)) hv
      (fun s t x hs ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact hJe s t x (((le_max_left T₀ T).trans (le_max_left _ 1)).trans hs)) hJc hfl hE
  simp only [Puncture.endSign_zero, one_mul, realChart_add_mul_endChart_zero] at hconv hpt
  exact ⟨y, hy, σ, hσ, hconv, hpt⟩

omit [I.Boundaryless] in
/-- **A finite-energy Floer solution breaks off an orbit along the output end of a sphere with
moving input ends.** Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let the datum
`K` be `H(t) dt` beyond `T₀` on the output end, read through its end lift `φ_∞`, for a period-one
`C¹` Hamiltonian `H`. Let `v` be a `C¹` solution of the Floer equation for `K` and the structures
`J` on an open set `U` containing the part `s > T` of the output end, of finite energy on `U`. Let
`e : M → F` be an injective `C¹` immersion into a finite-dimensional normed space, let `J` be
uniformly tame with respect to `e` on every compact subset of `U`, and let `J` be a structure
`J_out(t, x)` beyond `T₀` on the output end. Then there are a `1`-periodic orbit `y` of `H` and
`σ_n → ∞` such that the loops `t ↦ v(φ_∞(-σ_n, t))` converge to `y`, pointwise in `M` and
uniformly after applying `e`. -/
theorem exists_mem_periodicSolutions_tendstoUniformly_endChart_inf_of_floer
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ}
    {Hout : ℝ → M → ℝ}
    (hKH : ∀ z x v, z.re ≤ -T₀ →
      K (Puncture.inf.cylindricalEndLift z) x (deriv Puncture.inf.cylindricalEndLift z * v) =
        v.im * Hout z.im x)
    (hH : Periodic Hout 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {T : ℝ}
    (hUT : ∀ s t, T < s → endChart .inf (-s, t) ∈ U)
    {v : ℝ × ℝ → M} (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v U)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jout : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart .inf (-s, t)) x = Jout t x)
    (hJc : ∀ Q ⊆ U, IsCompact Q → ∃ κ > 0, ∀ z ∈ Q, ∀ x w,
      κ * ‖mvfderiv I e x w‖ ^ 2 ≤ hω.symplecticFormAt x w (J z x w))
    (hfl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z).toLinearMap)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) v z) ≠ ⊤) :
    ∃ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Hout t)) 1,
      ∃ σ : ℕ → ℝ, Tendsto σ atTop atTop ∧
        TendstoUniformly (fun n t ↦ e (v (endChart .inf (-σ n, t)))) (e ∘ y) atTop ∧
        ∀ t, Tendsto (fun n ↦ v (endChart .inf (-σ n, t))) atTop (𝓝 (y t)) := by
  set T' := max (max T₀ T) 1
  -- The output end is read through the identity `w ↦ 0 + 1 w`.
  have hid (z : ℝ × ℝ) : realChart (fun w : ℂ ↦ 0 + 1 * w) z = z := by simp [realChart_apply]
  have hpos (ζ : ℝ × ℝ) : positiveEndChart .inf ζ = endChart .inf (-ζ.1, -ζ.2) := by
    rw [positiveEndChart_apply, Puncture.endSign_inf, neg_one_smul]
    rfl
  obtain ⟨y, hy, σ, hσ, hconv, hpt⟩ :=
    exists_mem_periodicSolutions_tendstoUniformly_realChart_add_mul_endChart hω
      (H := fun _ ↦ Hout) (q := .inf) (c := 0) (a := 1) one_ne_zero (T := T')
      (Jq := fun t ↦ Jout (-t))
      (fun w x hw ↦ comp_mul_eq_smul_endAngularForm
        (fun z x v hz ↦ by
          simpa using hKH z x v (by simp only [Puncture.endSign_inf] at hz; linarith))
        (fun hw0 ↦ by
          rw [hw0, Puncture.re_endCoord_endCenter, mul_zero] at hw
          linarith [le_max_right (max T₀ T) 1])
        ((le_max_left T₀ T).trans ((le_max_left _ 1).trans hw)) x)
      hH hHs he he_inj hde hU
      (fun ζ hζ ↦ by
        rw [hid, hpos]
        exact hUT _ _ (((le_max_right T₀ T).trans (le_max_left _ 1)).trans_lt hζ)) hv
      (fun s t x hs ↦ by
        rw [hid, hpos]
        exact hJe s (-t) x (((le_max_left T₀ T).trans (le_max_left _ 1)).trans hs)) hJc hfl hE
  simp only [Puncture.endSign_inf, neg_one_mul, hid] at hconv hpt
  exact ⟨y, hy, σ, hσ, hconv, hpt⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
