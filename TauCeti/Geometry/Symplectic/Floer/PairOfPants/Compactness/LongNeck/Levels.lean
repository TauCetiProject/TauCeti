/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Neck
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Neck.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Chains of levels with bubble trees along the necks of the comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles `0`, `1` and `∞`. Its one-parameter family of Floer data is
`K_R = TauCeti.Floer.cappedComparisonPerturbation H R`, with the almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. For `R ≥ 2`,
read in the positive end chart `φ'_q` (`TauCeti.Floer.positiveEndChart`) of an end `q`, the band
`2 ≤ s ≤ R + 1` is a neck of length `R - 1`, on which these data are the cylindrical data
`H'_q(t) dt` and `J_q(±t)` of the end Hamiltonian `H'_q = TauCeti.Floer.positiveEndHamiltonian H q`
(`isComplexLinearMap_and_integrableOn_and_setIntegral_le_cappedComparison_neck`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).
As `R → ∞` the sphere breaks into the pair of pants, three PSS planes and the Floer cylinders that
the necks carry between them. A single Floer cylinder read at chosen heights along a neck is in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Neck`; this file finds the
whole chain of them along every neck at once, with no energy concentrating elsewhere in the neck:
every window of length `ℓ` away from the heights carries energy less than `δ`.

* `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedComparison_neck`: for
  solutions `uₖ` of the family for parameters `Rₖ → ∞`, of symplectic area at most `A`, the
  readings `uₖ ∘ φ'_q` along the neck of an end `q` converge along a subsequence to a chain of
  Floer cylinders of `H'_q(t) dt` and `J_q(±t)`, with sphere bubbles allowed: heights in the neck
  at which the energy concentrates, drifting apart and away from both ends of the neck, with no
  energy concentrating elsewhere in the neck away from them; levels at these heights, joined at
  one-periodic orbits. Every bubbling point of every level carries a mass, the energy lost there,
  and a bubble tree of that mass (`TauCeti.SmoothTwoForm.IsBubbleTree`) for the structure
  `J_q(±t)` frozen there; the energy of a level and its masses are together at most
  `A + 2 (B₀ + B₁ + B_∞)`. The chain starts at the end orbit of any limit of the solutions on the
  pair of pants, read far out along the end `q`, and ends at the end orbit of any limit of the
  solutions on the PSS plane piece of the end, read in its coordinates
  `z ↦ uₖ(φ'_q(z + (Rₖ + 3, 0)))`; without levels these two orbits agree.
* `exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_cappedComparison_neck`: one
  subsequence carries the chains along the three necks, with their masses and bubble trees, and so
  does every further subsequence, so that the chains survive the further extractions of
  Gromov–Floer compactness on the pieces.

The chain along one neck is the theorem on long necks with bubble trees
(`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioo`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`) applied to the readings `uₖ ∘ φ'_q` on the open bands
`2 < s < Rₖ + 1`, which solve the Floer equation of the end data with energy at most
`A + 2 (B₀ + B₁ + B_∞)` there, the energy identity bound of the family. The end structures
`J_q(±t)` are smooth almost complex structures, so the bubble trees need no hypothesis beyond
those of the chain. The top of the bands is the height `-2` of the PSS plane piece, whose
coordinates are shifted by `Rₖ + 3`, so the limit read from the top of the bands is the plane limit
shifted by `-2`, with the same end orbit. A chain along one neck, with its masses and trees,
persists along every further subsequence, with its heights read along it, so the three necks are
extracted one after the other. The constants of each chain depend only on the data of its end, not
on the parameters or the solutions. The energy carried by the necks between the levels is not
treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 and the proof of Theorem 5.3.1 (the bubble
  tree).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- **The open neck of a solution of the comparison family is a Floer band.** For `R ≥ 2`, let `u`
be a `C¹` map of the plane chart of the three-pole sphere solving the Floer equation of the
comparison family, with integrable symplectic area density and area at most `A`. Read at the
height `0` of the positive end chart `φ'_q`, it solves on the open band `2 < s < R + 1` the Floer
equation of `H'_q(t) dt` and `J_q(±t)`, with integrable energy density and energy at most
`A + 2 (B₀ + B₁ + B_∞)` over `(2, R + 1) × [0, 1)`. This is the closed band of
`isComplexLinearMap_and_integrableOn_and_setIntegral_le_cappedComparison_neck` at the height `0`,
which differs from the open one by a null set. -/
private theorem floerBand_cappedComparison_neck (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture) (hJp : Periodic (J q) 1)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R A : ℝ} (hR : 2 ≤ R) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (harea : ∫ z, (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    (∀ z ∈ Ioo 2 (R + 1) ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((J q (q.endSign * z.2)).almostComplexStructureAt ((u ∘ positiveEndChart q) z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q) z).toLinearMap) ∧
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
      (u ∘ positiveEndChart q)) (Ioo 2 (R + 1) ×ˢ Ico 0 1) ∧
    ∫ z in Ioo 2 (R + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z ≤ A + 2 * ∑ q, B q := by
  have hband := isComplexLinearMap_and_integrableOn_and_setIntegral_le_cappedComparison_neck hω h₀
    hJ q hJp hH hHs hB (ρ := 0) hR hu hfl hA harea
  have h0 (z : ℝ × ℝ) : z + ((0 : ℝ), (0 : ℝ)) = z := by rw [Prod.mk_zero_zero, add_zero]
  have hu0 : (fun w ↦ u (positiveEndChart q (w + ((0 : ℝ), (0 : ℝ))))) = u ∘ positiveEndChart q :=
    funext fun w ↦ by rw [h0, comp_apply]
  rw [sub_zero, sub_zero, hu0] at hband
  -- The open band differs from the closed one by a null set.
  have hae : Ioo 2 (R + 1) ×ˢ Ico (0 : ℝ) 1 =ᵐ[volume] Icc 2 (R + 1) ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Filter.EventuallyEqSet.rfl
  refine ⟨fun z hz ↦ ?_, hband.2.1.congr_set_ae hae,
    (setIntegral_congr_set hae).le.trans hband.2.2⟩
  have h := hband.1 z ⟨hz.1.1.le, hz.1.2.le⟩
  rwa [h0 z] at h

/-- **Solutions of the comparison family converge to a chain of levels along a neck, with a bubble
tree at every bubbling point of every level.** Let `ω` be a nondegenerate two-form on a closed
manifold `M`, let `J₀` be `ω`-compatible, let `J_q(t)` be `ω`-tame end structures, and let `H_q` be
period-one `C¹` Hamiltonians with `|H_q| ≤ B_q`. Fix an end `q`, whose end structures `J_q(t)` have
period one and are `C³` on `ℝ × M` and whose Hamiltonian `H_q` is `C⁴`, such that all `1`-periodic
orbits of the end Hamiltonian `H'_q = positiveEndHamiltonian H q` are nondegenerate. Let
`e : M → F` be a `C¹` injective map with injective differential into a finite-dimensional normed
space, such as a Whitney embedding. Then there are `δ > 0`, `ℓ > 0` and `κ > 0` with the following
property.

Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving
the Floer equation of the comparison family for parameters `Rₖ ≥ 2` with `Rₖ → ∞`, with
integrable symplectic area density and area `∫ uₖ^* ω ≤ A`, and write `E₀ = A + 2 (B₀ + B₁ + B_∞)`.
Then along a subsequence `φ` there are heights `σ i n`, `i < m`, in the neck `2 ≤ s ≤ R + 1` of the
end `q`, such that:

* the heights drift apart, `σ j n - σ i n → ∞` for `i < j`, and move away from both ends of the
  neck, `σ i n → ∞` and `R_(φ n) - σ i n → ∞`, with `2 < σ i n` and `σ i n + ℓ < R_(φ n) + 1`;
* every window `(σ i n, σ i n + ℓ)` of `u_(φ n) ∘ φ'_q` carries energy at least `δ` for the datum
  `H'_q(t) dt`, and for some `D` every window `(s, s + ℓ)` with `2 + D ≤ s`, `s + D ≤ R_(φ n) + 1`
  and `s` more than `D` from every height carries energy less than `δ`;

and there are orbits `γ 0, …, γ m`, finite sets `Z i` of the strip `ℝ × [0, 1)` with
`#(Z i) * κ ≤ E₀`, levels `v i` of period one in `t` and masses `μ i` such that, when `m > 0`, every
`γ j` is a `1`-periodic orbit of `H'_q`, and, writing `G i` for the complement of the translates
`Z i + (0, n)`:

* `v i` is `C¹` on `G i` and solves there the Floer equation of `H'_q(t) dt` and `J_q(±t)`, with
  energy density integrable over the strip;
* the readings `z ↦ u_(φ n)(φ'_q(z + (σ i n, 0)))` converge to `v i` on `G i`, locally uniformly
  after applying `e`;
* every point `z ∈ Z i` carries a mass `μ i z ≥ κ`: for small `ε > 0` the energies of the readings
  over `B_ε(z)` converge to `μ i z` plus the energy of `v i` over the punctured disc, and
  `∫_{ℝ × [0, 1)} ρ(v i) + ∑ μ i z ≤ E₀`;
* every point `z = (s, t) ∈ Z i` carries a bubble tree of mass `μ i z` along the readings, for the
  structure `J_q(±t)` frozen at `z`, with a mass gap `η > 0`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`);
* the loops `t ↦ v i (s, t)` converge to `γ i` as `s → -∞` and to `γ (i + 1)` as `s → ∞`,
  pointwise in `M` and uniformly after applying `e`;
* the chain runs from the pair-of-pants limit to the plane limit: along every further subsequence
  `χ`, let `e(u_(φ (χ n))(φ'_q(s, 0)))` converge to `e(g(φ'_q(s, 0)))` for all large `s`, with
  `e(g(φ'_q(s, 0))) → e(x(0))` as `s → ∞`, and let
  `e(u_(φ (χ n))(φ'_q((s, 0) + (R_(φ (χ n)) + 3, 0))))` converge to `e(w(s, 0))` for all `s` close
  enough to `-∞`, with `e(w(s, 0)) → e(x'(0))` as `s → -∞`, for `1`-periodic orbits `x` and `x'`
  of `H'_q`. Then, with levels, `γ 0 = x` and `γ m = x'`; without levels, `x = x'`.

A level may be stationary, the energy concentrating at its height having gone into the bubble trees
at the points of `Z i`. -/
theorem exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedComparison_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (q : Puncture) (hJp : Periodic (J q) 1)
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ R (φ n) - σ i n) atTop atTop) ∧
        (∀ i n, 2 < σ i n ∧ σ i n + ℓ < R (φ n) + 1) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 2 + D ≤ s → s + D ≤ R (φ n) + 1 → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          (0 < m → ∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ A + 2 * ∑ q, B q ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                ((J q (q.endSign * y.2)).almostComplexStructureAt (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (fun w ↦ u (φ n) (positiveEndChart q (w + (σ i n, 0)))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤
                A + 2 * ∑ q, B q ∧
            (∀ z ∈ Z i, ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
              (fun _ w ↦ positiveEndHamiltonian H q w.2) (J q (q.endSign * z.2)) e η
              (fun n w ↦ u (φ n) (positiveEndChart q (w + (σ i n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1) z
              (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g w : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
            (∀ᶠ s in atBot, Tendsto
              (fun n ↦ e (u (φ (χ n)) (positiveEndChart q ((s, 0) + (R (φ (χ n)) + 3, 0)))))
              atTop (𝓝 (e (w (s, 0))))) →
            ∀ ⦃x x' : ℝ → M⦄,
            x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            x' ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (w (s, 0))) atBot (𝓝 (e (x' 0))) →
            (0 < m → γ 0 = x ∧ γ (Fin.last m) = x') ∧ (m = 0 → x = x') := by
  -- The end structures `t ↦ J_q(±t)` are `C³`, of period one, and read `C³` in the charts of `M`.
  have hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q (q.endSign * p.1)).toEndomorphism p.2)) :=
    contMDiff_toEndomorphism_endSign_mul q hJs
  have hJqp := periodic_comp_endSign_mul (q := q) hJp
  have hJt (α : M) : ContDiffOn ℝ 3
      (Floer.almostComplexInChartAt I α fun t ↦ (J q (q.endSign * t)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (fun _ _ _ ↦ hJqs.contMDiffAt) α
  -- The theorem on long necks with bubble trees for the end data `H'_q(t) dt` and `J_q(±t)`,
  -- whose structures are the smooth almost complex structures `J_q(±t)` themselves.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlev⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_of_floer_Ioo
      (contMDiff_uncurry_positiveEndHamiltonian hHqs) (periodic_positiveEndHamiltonian (hH q))
      hJt (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJqp t))
      (fun t ↦ ⟨J q (q.endSign * t), (J q _).almostComplexStructureAt_apply⟩) he he_inj hde
      (fun t x ↦ hω.tames_iff.1 (hJ q _) x) hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun R u A hR hR2 hu hfl hA harea ↦ ?_⟩
  -- Each solution, read at the height `0`, is a Floer band over the open neck `(2, Rₖ + 1)`.
  have hband (k : ℕ) := floerBand_cappedComparison_neck hω h₀ hJ q hJp hH hHs hB (hR2 k)
    ((hu k).of_le (by norm_num)) (hfl k) (hA k) (harea k)
  obtain ⟨φ, hφ, m, σ, hσ, htop, hbot, hab, hheavy, hlight, γ, Z, v, μ, hγ, hv, hmatch⟩ :=
    hlev (a := 2) (b := fun k ↦ R k + 1) (u := fun k ↦ u k ∘ positiveEndChart q)
      (tendsto_atTop_add_const_right _ 1 hR)
      (fun k ↦ ((hu k).comp (contDiff_positiveEndChart q (⊤ : ℕ∞)).contMDiff).contMDiffOn)
      (fun k s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
      (fun k ↦ (hband k).1) (fun k ↦ (hband k).2.1) (fun k ↦ (hband k).2.2)
  refine ⟨φ, hφ, m, σ, hσ, htop,
    fun i ↦ (tendsto_atTop_add_const_right _ (-1) (hbot i)).congr fun n ↦ by ring, hab, hheavy,
    hlight, γ, Z, v, μ, hγ, fun i ↦ ?_, fun χ hχ g w hg hw x x' hx hx' hgx hwx' ↦ ?_⟩
  · -- The structure frozen at a bubbling point `(s, t)` is `J_q(±t)` itself.
    obtain ⟨hZ, hcard, hvC1, hvper, hconv, hvfl, hint, hκμ, hμ, hμE, htree, hends⟩ := hv i
    refine ⟨hZ, hcard, hvC1, hvper, hconv, hvfl, hint, hκμ, hμ, hμE, fun z hz ↦ ?_, hends⟩
    obtain ⟨J₁, hJ₁, htz⟩ := htree z hz
    obtain rfl : J q (q.endSign * z.2) = J₁ := SmoothAlmostComplexStructure.ext fun x v ↦
      ((J q _).almostComplexStructureAt_apply x v).symm.trans (hJ₁ x v)
    exact htz
  -- The top of the bands is the height `-2` of the PSS plane piece, read with the shift
  -- `s ↦ s - 2`.
  have hshift := tendsto_atBot_add_const_right atBot (-2 : ℝ) tendsto_id
  have hpt (r s : ℝ) : (s + -2, (0 : ℝ)) + (r + 3, 0) = (s + (r + 1), 0) := by
    simp only [Prod.mk_add_mk, add_zero]; congr 1; ring
  exact hmatch hχ (g := fun z ↦ g (positiveEndChart q z)) (g' := fun z ↦ w (z.1 + -2, z.2)) hg
    ((hshift.eventually hw).mono fun s hs ↦ by
      simp only [id_eq] at hs
      simpa only [comp_apply, hpt] using hs) hx hx' hgx
    (hwx'.comp hshift)

/-- The chain of levels along the neck of the end `q` of the solutions `u` of the comparison family
for the parameters `R`, along the extraction `φ`, with the constants `δ`, `ℓ`, `κ` and the energy
bound `E₀`, together with the masses and bubble trees at the bubbling points of its levels, as in
the conclusion of
`exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedComparison_neck`. -/
private def IsNeckChain (ω : SmoothTwoForm I M) (H : Puncture → ℝ → M → ℝ)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (e : M → F) (q : Puncture)
    (δ ℓ κ E₀ : ℝ) (R : ℕ → ℝ) (u : ℕ → ℝ × ℝ → M) (φ : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
    (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
    (∀ i, Tendsto (σ i) atTop atTop) ∧
    (∀ i, Tendsto (fun n ↦ R (φ n) - σ i n) atTop atTop) ∧
    (∀ i n, 2 < σ i n ∧ σ i n + ℓ < R (φ n) + 1) ∧
    (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
    (∃ D : ℝ, ∀ n s, 2 + D ≤ s → s + D ≤ R (φ n) + 1 → (∀ i, D < |s - σ i n|) →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
        ENNReal.ofReal δ) ∧
    ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
      (μ : Fin m → ℝ × ℝ → ℝ),
      (0 < m → ∀ j, γ j ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
      (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((J q (q.endSign * y.2)).almostComplexStructureAt (v i y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
              (v i) y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
        (∀ z ∈ Z i, κ ≤ μ i z) ∧
        (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
              (fun w ↦ u (φ n) (positiveEndChart q (w + (σ i n, 0)))) y) atTop
          (𝓝 (μ i z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y))) ∧
        (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤ E₀ ∧
        (∀ z ∈ Z i, ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
          (fun _ w ↦ positiveEndHamiltonian H q w.2) (J q (q.endSign * z.2)) e η
          (fun n w ↦ u (φ n) (positiveEndChart q (w + (σ i n, 0)))) (fun _ ↦ 0) (fun _ ↦ 1) z
          (μ i z)) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g w : ℝ × ℝ → M⦄,
        (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
          (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
        (∀ᶠ s in atBot, Tendsto
          (fun n ↦ e (u (φ (χ n)) (positiveEndChart q ((s, 0) + (R (φ (χ n)) + 3, 0)))))
          atTop (𝓝 (e (w (s, 0))))) →
        ∀ ⦃x x' : ℝ → M⦄,
        x ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
        x' ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
        Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
        Tendsto (fun s ↦ e (w (s, 0))) atBot (𝓝 (e (x' 0))) →
        (0 < m → γ 0 = x ∧ γ (Fin.last m) = x') ∧ (m = 0 → x = x')

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- A chain of levels along a neck, with its masses and bubble trees, persists along every further
subsequence `ψ`, with the heights `σ i (ψ n)`. -/
private theorem IsNeckChain.comp {q : Puncture} {δ ℓ κ E₀ : ℝ} {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {φ : ℕ → ℕ} (h : IsNeckChain ω H J e q δ ℓ κ E₀ R u φ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsNeckChain ω H J e q δ ℓ κ E₀ R u (φ ∘ ψ) := by
  obtain ⟨m, σ, hσ, htop, hbot, hab, hheavy, ⟨D, hlight⟩, γ, Z, v, μ, hγ, hlev, hmatch⟩ := h
  refine ⟨m, fun i n ↦ σ i (ψ n), fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop,
    fun i ↦ (htop i).comp hψ.tendsto_atTop, fun i ↦ (hbot i).comp hψ.tendsto_atTop,
    fun i n ↦ hab i (ψ n), fun i n ↦ hheavy i (ψ n),
    ⟨D, fun n s hs hs' ↦ hlight (ψ n) s hs hs'⟩, γ, Z, v, μ, hγ, fun i ↦ ?_,
    fun χ hχ g w hg hw x x' hx hx' hgx hwx' ↦ hmatch (hψ.comp hχ) hg hw hx hx' hgx hwx'⟩
  obtain ⟨hZ, hcard, hvC1, hvper, hconv, hvfl, hint, hκμ, hμ, hμE, htree, hends⟩ := hlev i
  exact ⟨hZ, hcard, hvC1, hvper, hconv.comp_tendsto hψ.tendsto_atTop, hvfl, hint, hκμ,
    fun z hz ↦ (hμ z hz).mono fun _ h ↦ h.comp hψ.tendsto_atTop, hμE,
    fun z hz ↦ (htree z hz).imp fun _ ⟨hη, hT⟩ ↦ ⟨hη, hT.comp_strictMono hψ⟩, hends⟩

/-- **Solutions of the comparison family converge to chains of levels along the three necks at
once, with a bubble tree at every bubbling point of every level.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`, let `J₀` be `ω`-compatible, let `J_q(t)` be `ω`-tame end
structures of period one, `C³` on `ℝ × M`, and let `H_q` be period-one `C⁴` Hamiltonians with
`|H_q| ≤ B_q`, such that at each end `q` all `1`-periodic orbits of the end Hamiltonian
`H'_q = positiveEndHamiltonian H q` are nondegenerate. Let `e : M → F` be a `C¹` injective map with
injective differential into a finite-dimensional normed space. Then there are constants `δ q > 0`,
`ℓ q > 0` and `κ q > 0`, depending only on the data of the end `q`, with the following property.

Let `uₖ` be smooth maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving
the Floer equation of the comparison family for parameters `Rₖ ≥ 2` with `Rₖ → ∞`, with
integrable symplectic area density and area `∫ uₖ^* ω ≤ A`. Then there is a subsequence `φ` such
that along `φ ∘ ψ`, for every further subsequence `ψ`, the readings of the solutions along the neck
of each end `q` converge to a chain of levels running from the pair-of-pants limit to the limit on
the PSS plane piece of `q`, with a mass and a bubble tree at every bubbling point of every level,
with the constants `δ q`, `ℓ q`, `κ q`, the energy bound `A + 2 (B₀ + B₁ + B_∞)` and every property
listed in `exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedComparison_neck`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_and_isBubbleTree_cappedComparison_neck
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hnd : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Puncture → ℝ, (∀ q, 0 < δ q) ∧ (∀ q, 0 < ℓ q) ∧ (∀ q, 0 < κ q) ∧
      ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      Tendsto R atTop atTop → (∀ k, 2 ≤ R k) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ q,
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧
        (∀ i, Tendsto (fun n ↦ R (φ (ψ n)) - σ i n) atTop atTop) ∧
        (∀ i n, 2 < σ i n ∧ σ i n + ℓ q < R (φ (ψ n)) + 1) ∧
        (∀ i n, ENNReal.ofReal (δ q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, 2 + D ≤ s → s + D ≤ R (φ (ψ n)) + 1 → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z) <
            ENNReal.ofReal (δ q)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M)
          (μ : Fin m → ℝ × ℝ → ℝ),
          (0 < m → ∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ q ≤ A + 2 * ∑ q, B q ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                ((J q (q.endSign * y.2)).almostComplexStructureAt (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            (∀ z ∈ Z i, κ q ≤ μ i z) ∧
            (∀ z ∈ Z i, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε,
                ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                  (fun w ↦ u (φ (ψ n)) (positiveEndChart q (w + (σ i n, 0)))) y) atTop
              (𝓝 (μ i z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y))) ∧
            (∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (v i) y) + ∑ z ∈ Z i, μ i z ≤
                A + 2 * ∑ q, B q ∧
            (∀ z ∈ Z i, ∃ η > 0, IsBubbleTree ω (fun _ _ _ ↦ 0)
              (fun _ w ↦ positiveEndHamiltonian H q w.2) (J q (q.endSign * z.2)) e η
              (fun n w ↦ u (φ (ψ n)) (positiveEndChart q (w + (σ i n, 0)))) (fun _ ↦ 0)
              (fun _ ↦ 1) z (μ i z)) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃g w : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto
              (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (g (positiveEndChart q (s, 0)))))) →
            (∀ᶠ s in atBot, Tendsto
              (fun n ↦ e (u (φ (ψ (χ n)))
                (positiveEndChart q ((s, 0) + (R (φ (ψ (χ n))) + 3, 0)))))
              atTop (𝓝 (e (w (s, 0))))) →
            ∀ ⦃x x' : ℝ → M⦄,
            x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            x' ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 →
            Tendsto (fun s ↦ e (g (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
            Tendsto (fun s ↦ e (w (s, 0))) atBot (𝓝 (e (x' 0))) →
            (0 < m → γ 0 = x ∧ γ (Fin.last m) = x') ∧ (m = 0 → x = x') := by
  -- The constants of the chain along each neck depend only on the data of its end.
  choose δ hδ ℓ hℓ κ hκ hlev using fun q ↦
    exists_pos_forall_exists_strictMono_levels_and_isBubbleTree_cappedComparison_neck hω h₀ hJ q
      (hJp q) (hJs q) hH (fun r ↦ (hHs r).of_le (by norm_num)) (hHs q) hB he he_inj hde (hnd q)
  refine ⟨δ, ℓ, κ, hδ, hℓ, hκ, fun R u A hR hR2 hu hfl hA harea ↦ ?_⟩
  -- The necks are extracted one after the other: first the neck of the end at `0` along `φ₀`,
  -- then that of the end at `1` along a further `φ₁`, then that of the end at `∞` along `φ₂`.
  obtain ⟨φ₀, hφ₀, hc₀⟩ := hlev zero hR hR2 hu hfl hA harea
  obtain ⟨φ₁, hφ₁, hc₁⟩ := hlev one (R := fun n ↦ R (φ₀ n)) (u := fun n ↦ u (φ₀ n))
    (hR.comp hφ₀.tendsto_atTop) (fun _ ↦ hR2 _) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hA _)
    (fun _ ↦ harea _)
  obtain ⟨φ₂, hφ₂, hc₂⟩ := hlev inf (R := fun n ↦ R (φ₀ (φ₁ n))) (u := fun n ↦ u (φ₀ (φ₁ n)))
    ((hR.comp hφ₀.tendsto_atTop).comp hφ₁.tendsto_atTop) (fun _ ↦ hR2 _) (fun _ ↦ hu _)
    (fun _ ↦ hfl _) (fun _ ↦ hA _) (fun _ ↦ harea _)
  -- The three conclusions are the chain property `IsNeckChain`, unfolded, of the solutions
  -- reindexed along the earlier extractions; each persists along every further subsequence.
  have hc₀' : IsNeckChain ω H J e zero (δ zero) (ℓ zero) (κ zero) (A + 2 * ∑ q, B q) R u φ₀ := hc₀
  have hc₁' : IsNeckChain ω H J e one (δ one) (ℓ one) (κ one) (A + 2 * ∑ q, B q)
    (fun n ↦ R (φ₀ n)) (fun n ↦ u (φ₀ n)) φ₁ := hc₁
  have hc₂' : IsNeckChain ω H J e inf (δ inf) (ℓ inf) (κ inf) (A + 2 * ∑ q, B q)
    (fun n ↦ R (φ₀ (φ₁ n))) (fun n ↦ u (φ₀ (φ₁ n))) φ₂ := hc₂
  refine ⟨φ₀ ∘ φ₁ ∘ φ₂, hφ₀.comp (hφ₁.comp hφ₂), fun ψ hψ q ↦ ?_⟩
  cases q
  · exact hc₀'.comp (hφ₁.comp (hφ₂.comp hψ))
  · exact hc₁'.comp (hφ₂.comp hψ)
  · exact hc₂'.comp hψ

end TauCeti.SmoothTwoForm.IsNondegenerate
