/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Energy
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# Bubble trees on the four pieces at the long-neck end of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and the
structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. As
`R → ∞` the necks of length `R - 1` along the three ends stretch, and the sphere breaks into four
pieces: the pair of pants and the three PSS planes. In a closed manifold `M`, solutions of bounded
symplectic area converge along one subsequence in `C¹` off finite sets of bubbling points: on a
window `Ω` of the truncation `S_T` of the pair of pants to a Floer solution `v` of the pair-of-pants
data, and, read through the translations
`χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)` by the neck lengths, on a
window `Ω'_q` of the cap of each PSS plane to a Floer solution `v'_q` of the data with no neck.
Every bubbling point carries a mass, the energy lost there, and the energies of the four limits and
all the masses together are at most `A + 2 (B₀ + B₁ + B_∞)`
(`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Energy`). A single bubble at
each of these bubbling points is
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_cappedComparison_longNeck`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Bubble`.

This file proves that a further subsequence carries at every bubbling point of each of the four
pieces a bubble tree of the mass lost there (`TauCeti.SmoothTwoForm.IsBubbleTree`): a finite tree
of spheres of finite area, holomorphic for the capped structure frozen at that point, found by
rescaling the solutions at the point level by level, with a mass gap
(`exists_pos_forall_exists_isBubbleTree_cappedComparison_longNeck`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`). The frozen structures are the capped structures
`TauCeti.SmoothTwoForm.Compatible.cappedAlmostComplex` at a fixed point of the domain, which are
smooth almost complex structures, so no further hypothesis on the data is needed.

* **On the pair of pants.** On the truncation `S_T` the comparison datum of parameter `R ≥ 2`
  with `T ≤ R + 1` is the pair-of-pants datum of `H`, for the capped structure of neck length `T`
  (in the namespace `TauCeti.SmoothTwoForm`,
  `isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation`), so the trees
  on `Ω` are those of a sequence of Floer pairs of pants with fixed data on an open set
  (`exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree`).
* **On the caps of the PSS planes.** On the points of the plane that are the center of the end `q`
  or have signed longitudinal coordinate at least `2` on it, the translated maps `uₖ ∘ χ_{q,k}`
  solve the Floer equation of the datum `TauCeti.Floer.cappedPerturbation 1 0 H` with no neck, for
  the capped structure with no neck
  (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift`). That
  datum is smooth on the whole plane, so the trees on `Ω'_q` are those of a sequence of Floer
  solutions with fixed data on an open set of the plane
  (`exists_strictMono_forall_mem_exists_isBubbleTree`, in
  `TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`).

The trees of the four pieces are found along successive subsequences, and a bubble tree along a
sequence is one along every subsequence (`TauCeti.SmoothTwoForm.IsBubbleTree.comp_strictMono`), so
all of them, and all the conclusions of the energy theorem, hold along a single subsequence.

Given instead the `C¹` limit `v` of the solutions on the whole pair of pants `S` off a finite set
`Z` of energy concentration points, along a subsequence every point of `Z` carries a mass, and the
energy of `v` and the masses together are at most `A + 2 (B₀ + B₁ + B_∞)`; every point of `Z` then
carries a bubble tree of its mass for the pair-of-pants structure frozen there
(`exists_strictMono_isBubbleTree_and_setIntegral_add_sum_le_cappedComparison_pants`). The masses
come from the energies of the comparison family on `S`, whose densities converge to that of `v` on
`S \ Z`, since near every point of `S` they are the pair-of-pants densities once the necks are long
(in the namespace `TauCeti.SmoothTwoForm`,
`eventually_eqOn_floerEnergyDensity_cappedComparisonPerturbation_truncation`); the trees come
from the trees on the pair of pants above, on the interior of a truncation `S_T` containing `Z`.

This is the long-neck counterpart of the bubble trees of the capped comparison family over compact
windows of parameters (in the namespace `TauCeti.SmoothTwoForm.Compatible`,
`exists_pos_forall_exists_isBubbleTree_off_finset_cappedComparison_univ`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Bubble.Tree`). The
cylindrical ends of the PSS planes below their caps, the Floer cylinders that break off along the
three necks, the pole `∞` and the energy carried by the necks are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

/-- **Bubble trees on the pair of pants at the long-neck end.** On an open window `Ω` of a compact
window `D₀` of the truncation `S_T`, on which the capped structures of neck length `T` are
uniformly tame and the Hamiltonian vector fields of the pair-of-pants perturbation bounded: if
energy of the pair-of-pants datum concentrates along solutions `uₖ` of the comparison family at
parameters `Rₖ ≥ 2` with `T ≤ Rₖ + 1` at the points of a finite set `Z ⊆ Ω`, with masses `m z > 0`
over a function `f` integrable on `Ω \ Z`, then a subsequence carries a bubble tree of mass `m z`
at every `z ∈ Z`, for the capped structure of neck length `T` frozen there. -/
private theorem exists_strictMono_forall_mem_exists_isBubbleTree_pants
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (T : ℝ)
    {D₀ : Set (ℝ × ℝ)} (hD₀ : IsCompact D₀) (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJcT : ∀ z ∈ D₀, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D₀) {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    (hR2 : ∀ k, 2 ≤ R k) (hRT : ∀ k, T ≤ R k + 1)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {Z : Finset (ℝ × ℝ)} (hZΩ : ↑Z ⊆ Ω) {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ω \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z, ∃ η > 0, IsBubbleTree ω
      (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
      (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)) e η (u ∘ χ) (fun _ ↦ 0)
      (fun _ ↦ 1) z (m z) := by
  have hS := isOpen_thricePuncturedSphereReal
  have hD₀S : D₀ ⊆ thricePuncturedSphereReal :=
    hD₀T.trans (preimage_truncation_subset_thricePuncturedSphereReal T)
  -- On `S` the Hamiltonian vector fields of the pair-of-pants perturbation are `C²` in every
  -- chart, so the energy densities of the smooth `uₖ` are continuous there, hence integrable on
  -- the compact window `D₀`.
  have hX (w : ℂ) (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs w α
  have hint (n : ℕ) := ((ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt hS
    ((hu n).contMDiffOn.of_le (by simp)) (fun α ↦ (hX 1 α).continuousOn)
    (fun α ↦ (hX Complex.I α).continuousOn)).mono hD₀S).integrableOn_compact
      (μ := volume) hD₀
  -- On `S_T` the solutions solve the Floer equation of the pair-of-pants data, for the capped
  -- structure of neck length `T`.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation
    hω hH hHs (J := fun z ↦
      (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt) hΩ
    (hΩD.trans hD₀S)
    (fun α ↦ ((h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs T α).mono
      (prod_mono (subset_univ _) subset_rfl)))
    (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 T _) x)
    he he_inj (fun _ _ hK ↦ ⟨c, hc, fun z hz ↦ hJcT z (hΩD (hK hz))⟩)
    (fun _ _ hK ↦ ⟨L, fun z hz x ↦ ⟨hLsT z (hΩD (hK hz)) x, hLtT z (hΩD (hK hz)) x⟩⟩)
    (fun n ↦ (hu n).contMDiffOn)
    (fun n y hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation
      h₀ (hR2 n) (hRT n) (hD₀T (hΩD hy)) (hfl n y))
    (fun n ↦ (hint n).mono_set hΩD) hZΩ
    (fun z _ ↦ ⟨_, (h₀.cappedAlmostComplex J hJ 1 T
      (equivRealProdCLM.symm z)).almostComplexStructureAt_apply⟩) hf hm hm₀
  refine ⟨χ, hχ, fun z hz ↦ ?_⟩
  obtain ⟨J₀', hJ₀', η, hη, hT⟩ := htree z hz
  -- The structure frozen at `z` is the capped structure of neck length `T` at `z`.
  obtain rfl : h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z) = J₀' :=
    SmoothAlmostComplexStructure.ext fun x v ↦
      (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v).symm.trans (hJ₀' x v)
  exact ⟨η, hη, hT⟩

/-- **Bubble trees on the cap of a PSS plane at the long-neck end.** For an end `q`, on an open
window `Ω` of a compact window `D` of the plane, made of points that are the center of the end `q`
or have signed longitudinal coordinate at least `2` on it, on which the capped structures with no
neck are uniformly tame and the Hamiltonian vector fields of the datum with no neck bounded: if
energy of the datum with no neck concentrates along the translations `uₖ ∘ χ_{q,k}` of solutions
of the comparison family at parameters `Rₖ ≥ 2` at the points of a finite set `Z ⊆ Ω`, with masses
`m z > 0` over a function `f` integrable on `Ω \ Z`, then a subsequence carries a bubble tree of
mass `m z` at every `z ∈ Z`, for the capped structure with no neck frozen there. -/
private theorem exists_strictMono_forall_mem_exists_isBubbleTree_cap
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (q : Puncture)
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    (hΩq : ∀ w ∈ Ω, equivRealProdCLM.symm w = q.endCenter ∨
      2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re)
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} (hR2 : ∀ k, 2 ≤ R k)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {Z : Finset (ℝ × ℝ)} (hZΩ : ↑Z ⊆ Ω) {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ω \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
      (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
      (u n ∘ realChart (q.endShift (R n - 1))) y) atTop (𝓝 (m z + ∫ y in ball z ε \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z, ∃ η > 0, IsBubbleTree ω
      (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
      (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
      (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)) e η
      (fun n ↦ u (χ n) ∘ realChart (q.endShift (R (χ n) - 1))) (fun _ ↦ 0) (fun _ ↦ 1) z
      (m z) := by
  -- The datum with no neck is smooth on the whole plane, so its Hamiltonian vector fields are
  -- `C²` in every chart, and the energy densities of the smooth translated maps are continuous,
  -- hence integrable on the compact window `D`.
  have hX (w : ℂ) (α : M) := hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (U := (univ : Set (ℝ × ℝ)))
    (fun _ _ _ ↦ (contMDiff_cappedPerturbation_apply hH hHs 1 0 w).contMDiffAt) α
  have hHs1 (p : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H p)) :=
    (hHs p).of_le (by norm_num)
  have hu' (n : ℕ) := (hu n).comp (q.contDiff_realChart_endShift (R n - 1)).contMDiff
  have hint (n : ℕ) := ((ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_univ
    ((hu' n).contMDiffOn.of_le (by simp)) (fun α ↦ (hX 1 α).continuousOn)
    (fun α ↦ (hX Complex.I α).continuousOn)).mono (subset_univ D)).integrableOn_compact
      (μ := volume) hD
  -- Beyond the neck the translated solutions solve the Floer equation of the datum with no neck.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree hω he he_inj hΩ
    (J := fun z ↦
      (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt)
    (fun α ↦ ((h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs 0 α).mono
      (prod_mono (subset_univ _) subset_rfl)))
    (fun α ↦ (hX 1 α).mono (prod_mono (subset_univ _) subset_rfl))
    (fun α ↦ (hX Complex.I α).mono (prod_mono (subset_univ _) subset_rfl))
    (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 0 _) x)
    (fun _ _ hK ↦ ⟨c, hc, fun z hz ↦ hJc z (hΩD (hK hz))⟩)
    (fun _ _ hK ↦ ⟨L, fun z hz x ↦ ⟨hLs z (hΩD (hK hz)) x, hLt z (hΩD (hK hz)) x⟩⟩)
    (u := fun n ↦ u n ∘ realChart (q.endShift (R n - 1))) (fun n ↦ (hu' n).contMDiffOn)
    (fun n y hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift h₀ (hJp q) hH
      hHs1 (hR2 n) (hΩq y hy) ((hu n).mdifferentiable (by simp) _) (hfl n _))
    (fun n ↦ (hint n).mono_set hΩD) hZΩ
    (fun z _ ↦ ⟨_, (h₀.cappedAlmostComplex J hJ 1 0
      (equivRealProdCLM.symm z)).almostComplexStructureAt_apply⟩) hf hm hm₀
      (θ := fun _ ↦ 1) fun _ _ ↦ one_pos
  refine ⟨χ, hχ, fun z hz ↦ ?_⟩
  obtain ⟨J₀', hJ₀', η, hη, -, hT⟩ := htree z hz
  -- The structure frozen at `z` is the capped structure with no neck at `z`.
  obtain rfl : h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z) = J₀' :=
    SmoothAlmostComplexStructure.ext fun x v ↦
      (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v).symm.trans (hJ₀' x v)
  exact ⟨η, hη, hT⟩

/-- **Gromov–Floer compactness at the long-neck end of the capped comparison family in a closed
manifold, with a bubble tree at every bubbling point.** Under the hypotheses of
`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`, with a compact
window `D₀` of the truncation `S_T` of the pair of pants and compact windows `D_q` of the plane for
the three PSS planes, there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth
maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation of
the comparison family at parameters `Rₖ ≥ 2` with `T < Rₖ + 1`, with integrable symplectic area
density and area `∫ uₖ^* ω ≤ A`, and let `Ω ⊆ D₀` and `Ω'_q ⊆ D_q` be open windows as in that
theorem. Then there are a subsequence `φ`, finite sets `Z ⊆ Ω` and `Z'_q ⊆ Ω'_q` of bubbling
points, limits `v` and `v'_q` and masses `m` and `m'_q` for which all the conclusions of that
theorem hold, and moreover:

* every `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the pair-of-pants datum and
  the capped structure of neck length `T` frozen at `z`, with a mass gap `η > 0`;
* for each end `q`, every `z ∈ Z'_q` carries a bubble tree of mass `m'_q z` along the translated
  maps `u_{φ n} ∘ χ_{q, φ n}`, for the datum with no neck and the capped structure with no neck
  frozen at `z`, with a mass gap `η > 0`

(`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `y ↦ (0 + 1 • y)`). -/
theorem exists_pos_forall_exists_isBubbleTree_cappedComparison_longNeck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (T : ℝ) {D₀ : Set (ℝ × ℝ)}
    {D : Puncture → Set (ℝ × ℝ)} (hD₀ : IsCompact D₀)
    (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T) (hD : ∀ q, IsCompact (D q))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJcT : ∀ z ∈ D₀, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    (hJc : ∀ q, ∀ z ∈ D q, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ → (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) →
      (∀ q, ∀ w ∈ Ω' q, equivRealProdCLM.symm w = q.endCenter ∨
        2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) →
      (∀ k, 2 ≤ R k) → (∀ k, T < R k + 1) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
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
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (Z' : Puncture → Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (v' : Puncture → ℝ × ℝ → M) (m : ℝ × ℝ → ℝ) (m' : Puncture → ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm y)).almostComplexStructureAt
            (v y))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∀ q, ↑(Z' q) ⊆ Ω' q ∧
          (∀ z ∈ Z' q, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω' q, ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) ∧
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v' q) (Ω' q \ ↑(Z' q)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))) (e ∘ v' q) atTop
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Ω' q \ ↑(Z' q),
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) z) atTop
              (𝓝 (v' q z))) ∧
          (∀ α, TendstoLocallyUniformlyOn
            (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))))
            (fderiv ℝ (extChartAt I α ∘ v' q)) atTop
            ((Ω' q \ ↑(Z' q)) ∩ v' q ⁻¹' (extChartAt I α).source)) ∧
          (∀ y ∈ Ω' q \ ↑(Z' q), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm y)).almostComplexStructureAt
              (v' q y))
            (ω.perturbedMFDeriv (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y).toLinearMap) ∧
          IntegrableOn (ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) (v' q))
            (Ω' q \ ↑(Z' q)) ∧
          (∀ z ∈ Z' q, δ ≤ m' q z) ∧
          ∀ z ∈ Z' q, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) atTop
            (𝓝 (m' q z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z +
          ∑ q, ((∫ y in Ω' q \ ↑(Z' q), ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (v' q) y) + ∑ z ∈ Z' q, m' q z) ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∃ η > 0, IsBubbleTree ω
          (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)) e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z)) ∧
        ∀ q, ∀ z ∈ Z' q, ∃ η > 0, IsBubbleTree ω
          (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
          (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)) e η
          (fun n ↦ u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) (fun _ ↦ 0) (fun _ ↦ 1) z
          (m' q z) := by
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck hω h₀ hJ hJp
      hJs hH hHs hB T hD₀ hD₀T hD he he_inj hc hJcT hLsT hLtT hJc hLs hLt
  refine ⟨δ, hδ, fun Ω Ω' R u A hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hA harea ↦ ?_⟩
  -- First the limits on the four pieces and the masses at their bubbling points, along `φ`.
  obtain ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hvint, hδm, hm, hcap,
    hsum⟩ := h0 hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hA harea
  -- The trees on the pair of pants, along a further subsequence `χ`.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pants hω h₀ hJ hJp hJs
    hH hHs T hD₀ hD₀T he he_inj hc hJcT hLsT hLtT hΩ hΩD (R := R ∘ φ) (u := u ∘ φ)
    (fun _ ↦ hR2 _) (fun _ ↦ (hRT _).le) (fun _ ↦ hu _) (fun _ ↦ hfl _) hZ hvint hm
    fun z hz ↦ hδ.trans_le (hδm z hz)
  -- Along every subsequence `ψ` of `φ`, a further subsequence carries the trees on the cap `q`.
  have hcapTree (q : Puncture) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
      ∃ χ' : ℕ → ℕ, StrictMono χ' ∧ ∀ z ∈ Z' q, ∃ η > 0, IsBubbleTree ω
        (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
        (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)) e η
        (fun n ↦ u (φ (ψ (χ' n))) ∘ realChart (q.endShift (R (φ (ψ (χ' n))) - 1)))
        (fun _ ↦ 0) (fun _ ↦ 1) z (m' q z) := by
    obtain ⟨hZ', -, -, -, -, -, -, hvint', hδm', hm'⟩ := hcap q
    exact exists_strictMono_forall_mem_exists_isBubbleTree_cap hω h₀ hJ hJp hJs hH hHs q (hD q)
      he he_inj hc (hJc q) (hLs q) (hLt q) (hΩ' q) (hΩ'D q) (hΩ'q q) (R := R ∘ φ ∘ ψ)
      (u := u ∘ φ ∘ ψ) (fun _ ↦ hR2 _) (fun _ ↦ hu _) (fun _ ↦ hfl _) hZ' hvint'
      (fun z hz ↦ (hm' z hz).mono fun _ h ↦ h.comp hψ.tendsto_atTop)
      fun z hz ↦ hδ.trans_le (hδm' z hz)
  -- The trees on the three caps, along further subsequences `χ₀`, `χ₁` and `χ₂`.
  obtain ⟨χ₀, hχ₀, htree₀⟩ := hcapTree zero hχ
  obtain ⟨χ₁, hχ₁, htree₁⟩ := hcapTree one (hχ.comp hχ₀)
  obtain ⟨χ₂, hχ₂, htree₂⟩ := hcapTree inf ((hχ.comp hχ₀).comp hχ₁)
  -- Everything persists along the subsequence `φ ∘ χ ∘ χ₀ ∘ χ₁ ∘ χ₂`.
  have hψ := hχ.comp (hχ₀.comp (hχ₁.comp hχ₂))
  have hψt := hψ.tendsto_atTop
  refine ⟨φ ∘ χ ∘ χ₀ ∘ χ₁ ∘ χ₂, Z, Z', v, v', m, m', hφ.comp hψ, hZ,
    fun z hz ε hε ↦ hψt.eventually (hconc z hz ε hε), hvC, hv.comp_tendsto hψt,
    fun z hz ↦ (hvp z hz).comp hψt, fun α ↦ (hvd α).comp_tendsto hψt, hvfl, hvint, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hψt, fun q ↦ ?_, hsum,
    fun z hz ↦ ?_, ?_⟩
  · obtain ⟨hZ', hconc', hvC', hv', hvp', hvd', hvfl', hvint', hδm', hm'⟩ := hcap q
    exact ⟨hZ', fun z hz ε hε ↦ hψt.eventually (hconc' z hz ε hε), hvC', hv'.comp_tendsto hψt,
      fun z hz ↦ (hvp' z hz).comp hψt, fun α ↦ (hvd' α).comp_tendsto hψt, hvfl', hvint', hδm',
      fun z hz ↦ (hm' z hz).mono fun _ h ↦ h.comp hψt⟩
  · obtain ⟨η, hη, hT⟩ := htree z hz
    exact ⟨η, hη, hT.comp_strictMono (hχ₀.comp (hχ₁.comp hχ₂))⟩
  · rintro (_ | _ | _) z hz
    · obtain ⟨η, hη, hT⟩ := htree₀ z hz
      exact ⟨η, hη, hT.comp_strictMono (hχ₁.comp hχ₂)⟩
    · obtain ⟨η, hη, hT⟩ := htree₁ z hz
      exact ⟨η, hη, hT.comp_strictMono hχ₂⟩
    · exact htree₂ z hz


omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] in
/-- Where the energy densities of maps `uₖ` for the pair-of-pants perturbation converge locally
uniformly on a subset `s` of `S`, so do their energy densities for the comparison data at
parameters `Rₖ → ∞`, to the same limit: every point of `S` has a neighbourhood in a truncation
`S_T`, on which the two densities eventually agree. -/
private theorem tendstoLocallyUniformlyOn_floerEnergyDensity_cappedComparison_of_pairOfPants
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {f : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hR : Tendsto R atTop atTop) (hs : s ⊆ thricePuncturedSphereReal)
    (h : TendstoLocallyUniformlyOn (fun n ↦ ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u n))
      f atTop s) :
    TendstoLocallyUniformlyOn (fun n ↦ ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R n) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R n) (equivRealProdCLM.symm z) x Complex.I)
      (u n)) f atTop s := by
  refine h.congr_eventually_eqOn fun y hy ↦ ?_
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation isCompact_singleton
    (singleton_subset_iff.2 (mem_thricePuncturedSphereReal_iff.1 (hs hy)))
  exact ⟨_, mem_nhdsWithin_of_mem_nhds
      ((isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds (hT rfl)),
    (ω.eventually_eqOn_floerEnergyDensity_cappedComparisonPerturbation_truncation hR T u).mono
      fun _ hn _ hw ↦ (hn (interior_subset (s := truncation T) hw)).symm⟩

/-- **Bubble trees at masses of the comparison family.** Let `uₖ` be smooth solutions of the
comparison family at parameters `2 ≤ Rₖ → ∞`, let `Z ⊆ S` be finite, and let every `z ∈ Z` carry a
mass `m z > 0` of the energies of the comparison family over a function `f` integrable on `S \ Z`.
Then along a subsequence `χ`, `m z` is a mass of the energies of the pair-of-pants perturbation over
`f`, and `z` carries a bubble tree of mass `m z` for the pair-of-pants structure frozen at `z`. The
points of `Z` lie in the interior of a truncation `S_T`, on which the comparison data are the
pair-of-pants data, with the capped structure of neck length `T`, once `T ≤ Rₖ + 1`. -/
private theorem exists_strictMono_isBubbleTree_of_tendsto_setIntegral_ball_cappedComparison_pants
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hL : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ L, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} (hR : Tendsto R atTop atTop) (hR2 : ∀ k, 2 ≤ R k)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ thricePuncturedSphereReal) {m f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (thricePuncturedSphereReal \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R n) (equivRealProdCLM.symm z) x Complex.I)
        (u n) y) atTop (𝓝 (m z + ∫ y in ball z ε \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u (χ n)) y) atTop (𝓝 (m z + ∫ y in ball z ε \ {z}, f y))) ∧
      ∀ z ∈ Z, ∀ hz : z ∈ thricePuncturedSphereReal, ∃ η > 0, IsBubbleTree ω
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (h₀.pairOfPantsAlmostComplex J hJ ⟨equivRealProdCLM.symm z, hz⟩) e η (u ∘ χ)
        (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  -- The bubbling points lie in the interior `Ω` of a truncation `S_T`, which the necks have passed
  -- for `n ≥ N`.
  obtain ⟨T, hT⟩ := exists_subset_interior_truncation (C := equivRealProdCLM.symm '' ↑Z)
    (Z.finite_toSet.image _).isCompact
    (image_subset_iff.2 fun z hz ↦ mem_thricePuncturedSphereReal_iff.1 (hZ hz))
  have hΩ : IsOpen (equivRealProdCLM.symm ⁻¹' interior (truncation T)) :=
    isOpen_interior.preimage equivRealProdCLM.symm.continuous
  have hZΩ : ↑Z ⊆ equivRealProdCLM.symm ⁻¹' interior (truncation T) := image_subset_iff.1 hT
  have hΩD : equivRealProdCLM.symm ⁻¹' interior (truncation T) ⊆
      equivRealProdCLM.symm ⁻¹' truncation T := preimage_mono interior_subset
  have hD₀ : IsCompact (equivRealProdCLM.symm ⁻¹' truncation T) :=
    equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_truncation T)
  have hD₀S := preimage_truncation_subset_thricePuncturedSphereReal T
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hR.eventually_ge_atTop (T - 1)).and
    (ω.eventually_eqOn_floerEnergyDensity_cappedComparisonPerturbation_truncation (H := H) hR T u))
  have hRN (n : ℕ) : T ≤ R (n + N) + 1 := by linarith [(hN _ (Nat.le_add_left N n)).1]
  -- Along `(· + N)` the masses are those of the pair-of-pants densities, which on `Ω` are the
  -- comparison densities.
  have hmP (z : ℝ × ℝ) (hz : z ∈ Z) := eventually_tendsto_setIntegral_ball_congr (μ := volume)
    (Z := Z) (e' := fun n ↦ ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R (n + N)) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R (n + N)) (equivRealProdCLM.symm z) x
        Complex.I) (u (n + N))) hΩ (hZΩ hz)
    (fun n _ hy ↦ ((hN _ (Nat.le_add_left N n)).2 (hΩD hy)).symm) (fun _ _ ↦ rfl)
    ((hm z hz).mono fun _ h ↦ h.comp (tendsto_add_atTop_nat N))
  -- The trees, along a further subsequence `χ`, for the capped structure of neck length `T`, which
  -- is the pair-of-pants structure on `S_T`.
  obtain ⟨c, hc, hJcT⟩ := hJc _ hD₀ hD₀S
  obtain ⟨L, hLT⟩ := hL _ hD₀ hD₀S
  have hJT (z : ℝ × ℝ) (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation T)
      (hzS : z ∈ thricePuncturedSphereReal) :
      h₀.pairOfPantsAlmostComplex J hJ ⟨equivRealProdCLM.symm z, hzS⟩ =
        h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z) :=
    h₀.pairOfPantsAlmostComplex_eq_cappedAlmostComplex_of_mem_truncation J hJ hz
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pants hω h₀ hJ hJp hJs
    hH hHs T hD₀ subset_rfl he he_inj hc (fun z hz x w ↦ hJT z hz (hD₀S hz) ▸ hJcT z hz x w)
    (fun z hz x ↦ (hLT z hz x).1) (fun z hz x ↦ (hLT z hz x).2) hΩ hΩD
    (R := fun n ↦ R (n + N)) (u := fun n ↦ u (n + N)) (fun _ ↦ hR2 _)
    hRN (fun _ ↦ hu _) (fun _ ↦ hfl _) hZΩ
    (hf.mono_set (sdiff_subset_sdiff_left (hΩD.trans hD₀S))) hmP hm₀
  refine ⟨(· + N) ∘ χ, StrictMono.comp (fun _ _ h ↦ Nat.add_lt_add_right h N) hχ,
    fun z hz ↦ (hmP z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop, fun z hz hzS ↦ ?_⟩
  obtain ⟨η, hη, htr⟩ := htree z hz
  rw [hJT z (hΩD (hZΩ hz)) hzS]
  exact ⟨η, hη, htr⟩

/-- **Masses and bubble trees at the bubbling points of the pair of pants at the long-neck end.**
Let `uₖ` be smooth solutions of the capped comparison family at parameters `2 ≤ Rₖ → ∞`, with
integrable symplectic area density and area `∫ uₖ^* ω ≤ A`, where `|H_q| ≤ B_q`. Let them converge
in `C¹` on `S \ Z` to a `C¹` map `v`, for a finite set `Z ⊆ S` at whose points energy at least
`δ > 0` of the comparison family concentrates; convergence in `C¹` means locally uniformly after
applying `e`, with the derivatives of the coordinate expressions in the chart at every `α ∈ M`
converging locally uniformly where `v` lies in the chart source. Let the pair-of-pants structures
be uniformly tame and the Hamiltonian vector fields of the pair-of-pants perturbation bounded
through `e` over compact subsets of `S`. Then along a subsequence `χ` every point `z ∈ Z` carries a
mass `m z ≥ δ`, and:

* for small `ε > 0` the energies of `u_{χ n}` over `B_ε(z)` for the pair-of-pants perturbation
  converge to `m z` plus the energy of `v` over the punctured disc;
* the energy of `v` on `S \ Z` for the pair-of-pants perturbation and the masses together are at
  most `A + 2 (B₀ + B₁ + B_∞)`;
* `z` carries a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling
  `y ↦ (0 + 1 • y)`) of mass `m z` along `u ∘ χ`, for the pair-of-pants perturbation and the
  pair-of-pants structure frozen at `z`, with a mass gap `η > 0`. -/
theorem exists_strictMono_isBubbleTree_and_setIntegral_add_sum_le_cappedComparison_pants
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J hJ
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hL : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ L, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    {R : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M} {A δ : ℝ} (hR : Tendsto R atTop atTop) (hR2 : ∀ k, 2 ≤ R k)
    (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ (R k)
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    (hA : ∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
    (harea : ∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A)
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} (hδ : 0 < δ) (hZ : ↑Z ⊆ thricePuncturedSphereReal)
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
      ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H (R n) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H (R n) (equivRealProdCLM.symm z) x Complex.I)
        (u n) y)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      (thricePuncturedSphereReal \ ↑Z))
    (hdconv : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop
      ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ m : ℝ × ℝ → ℝ, (∀ z ∈ Z, δ ≤ m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u (χ n)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
      (∫ y in thricePuncturedSphereReal \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
        ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q ∧
      ∀ z ∈ Z, ∀ hz : z ∈ thricePuncturedSphereReal, ∃ η > 0, IsBubbleTree ω
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (h₀.pairOfPantsAlmostComplex J hJ ⟨equivRealProdCLM.symm z, hz⟩) e η (u ∘ χ)
        (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hS := isOpen_thricePuncturedSphereReal
  have hHs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)) :=
    (hHs r).of_le (by norm_num)
  have hu1 (n : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u n) := (hu n).of_le (by norm_num)
  -- The masses, for the energies of the comparison family on `S`: they are nonnegative and at most
  -- `A + 2 (B₀ + B₁ + B_∞)`, and converge on `S \ Z` to the pair-of-pants density of `v`, as the
  -- pair-of-pants densities do by the `C¹` convergence.
  obtain ⟨ψ, m, hψ, hvint, -, hδm, hmC, hsum⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration
      (μ := volume) hS hZ (fun n y _ ↦ floerEnergyDensity_nonneg hω
        (h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl n y))
      (fun n ↦ ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs1 (R n)
        (hu1 n)).2 (hA n)).integrableOn)
      (fun n ↦ hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs1 hB
        (by linarith [hR2 n]) (hu1 n)
        (fun _ ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
        (hfl n) (hA n) (harea n) _)
      (tendstoLocallyUniformlyOn_floerEnergyDensity_cappedComparison_of_pairOfPants hR
        sdiff_subset (hω.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt
          (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs1 hz x 1)
          (fun z hz x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs1 hz x Complex.I)
          (MDifferentiable.continuous he) he_inj (hS.sdiff Z.finite_toSet.isClosed) sdiff_subset
          (fun n ↦ ((hu n).mdifferentiable (by simp)).mdifferentiableOn) hv hconv hdconv))
      hconc
  -- Along a further subsequence `χ`, the masses for the pair-of-pants perturbation and the trees.
  obtain ⟨χ, hχ, hmP, htree⟩ :=
    exists_strictMono_isBubbleTree_of_tendsto_setIntegral_ball_cappedComparison_pants hω h₀ hJ
      hJp hJs hH hHs he he_inj hJc hL (R := fun n ↦ R (ψ n)) (u := fun n ↦ u (ψ n))
      (hR.comp hψ.tendsto_atTop) (fun _ ↦ hR2 _) (fun _ ↦ hu _) (fun _ ↦ hfl _) hZ hvint hmC
      fun z hz ↦ hδ.trans_le (hδm z hz)
  exact ⟨ψ ∘ χ, hψ.comp hχ, m, hδm, hmP, hsum, htree⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
