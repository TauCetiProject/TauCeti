/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Energy
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Chart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubble trees at the long-neck end of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of
the pair of pants `S = ℂ ∖ {0, 1}` with Piunikhin–Salamon–Schwarz planes, giving a sphere with
three poles, with the data `K_R = TauCeti.Floer.cappedComparisonPerturbation H R` and the
structures `J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. As
`R → ∞` the necks of length `R - 1` along the three ends stretch. In a closed manifold `M`,
solutions of bounded symplectic area converge, along one subsequence, in `C¹` off finite sets of
bubbling points. On a window `Ω` of the truncation `S_T` of the pair of pants they converge to a
Floer solution `v` of the pair-of-pants data. Read through the translations
`χ_{q,k} = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)` by the neck lengths, on a
window `Ω'_q` of the cap of each PSS plane, they converge to a Floer solution `v'_q` of the datum
`TauCeti.Floer.cappedPerturbation 1 0 H` with no neck. Every bubbling point carries a mass, and the
energies of the four limits and all the masses together are at most `A + 2 (B₀ + B₁ + B_∞)`
(`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Energy`).

This file proves that a further subsequence carries at every bubbling point of each of the four
pieces a bubble tree of the mass lost there (`TauCeti.SmoothTwoForm.IsBubbleTree`): a finite tree
of spheres, holomorphic for the structure frozen at that point, found by rescaling the solutions
level by level, with a mass gap (`exists_pos_forall_exists_isBubbleTree_cappedComparison_longNeck`,
in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`). On the pair of pants the frozen
structure is the capped structure of neck length `T` at that point, and on the cap at `q` the
capped structure with no neck. Both are smooth almost complex structures on `M`, so no hypothesis
on the frozen structures is needed beyond those of the energy theorem. The masses are those of
the energy theorem, so the energy lost at a bubbling point is the mass of the tree attached there.
At the long-neck end of the comparison family, which is the product end `G₀ m₂(F₁ ⊗ F₂)` of the
comparison homotopy, this gives the sphere trees of the stable limit on the four pieces.

On each piece the solutions read on the window solve a Floer equation whose data do not depend on
`Rₖ`. On the pair of pants this is the equation of the pair-of-pants datum for the capped structure
of neck length `T` (in the namespace `TauCeti.SmoothTwoForm`,
`isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation`). On the cap at `q`
it is the equation of the datum with no neck, for the translated maps `uₖ ∘ χ_{q,k}` (in the same
namespace, `isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift`). Their energy densities
are integrable over the windows, because a solution of finite area has finite energy (in the
namespace `TauCeti.SmoothTwoForm.IsNondegenerate`,
`integrable_floerEnergyDensity_cappedComparisonPerturbation_iff`, and on the caps
`TauCeti.SmoothTwoForm.integrableOn_floerEnergyDensity_image_endShift_iff`). So the bubble trees at
all the bubbling points of a sequence of solutions with fixed data on an open set apply on each
piece (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_forall_mem_exists_isBubbleTree`),
with the uniform tameness and the bounds on the Hamiltonian vector fields over the windows from the
hypotheses of the energy theorem. The pieces are treated one after the other along further
subsequences, the pair of pants first and then the caps at `0`, `1` and `∞`. A tree found along a
subsequence persists along every further subsequence
(`TauCeti.SmoothTwoForm.IsBubbleTree.comp_strictMono`).

The bubble trees at the bubbling points of the chains of Floer cylinders along the three necks,
the cylindrical ends of the PSS planes below their caps and the pole `∞` are not treated here.

## Main results

* `exists_pos_forall_exists_isBubbleTree_cappedComparison_longNeck`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the conclusions of the energy theorem at the long-neck
  end, along one subsequence, together with a bubble tree at every bubbling point of the pair of
  pants and of the caps of the three PSS planes.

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

/-- **Bubble trees on the pair of pants at the long-neck end.** On a window `D₀` of the truncation
`S_T` on which the capped structures of neck length `T` are uniformly tame and the Hamiltonian
vector fields of the pair-of-pants perturbation bounded, let `uₖ` be smooth solutions of the
comparison family at parameters `Rₖ ≥ 2` with `T ≤ Rₖ + 1`, of integrable area density. If the
energies of `uₖ` over small discs about the points of a finite subset `Z` of an open `Ω ⊆ D₀`
converge to positive masses `m z` plus the integrals of a function integrable on `Ω \ Z`, then a
subsequence carries at every `z ∈ Z` a bubble tree of mass `m z`, for the capped structure of neck
length `T` frozen at `z`. -/
private theorem exists_strictMono_forall_mem_exists_isBubbleTree_pants
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (T : ℝ)
    {D₀ : Set (ℝ × ℝ)} (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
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
    (hA : ∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ Ω) {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ω \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ η > 0, IsBubbleTree ω
      (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
      (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)) e η (u ∘ φ) (fun _ ↦ 0)
      (fun _ ↦ 1) z (m z) := by
  have hΩS : Ω ⊆ thricePuncturedSphereReal :=
    hΩD.trans (hD₀T.trans (preimage_truncation_subset_thricePuncturedSphereReal T))
  have hHs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)) :=
    (hHs r).of_le (by norm_num)
  -- On `S_T` the solutions solve the Floer equation of the pair-of-pants datum for the capped
  -- structure of neck length `T`, and their energy densities are those of the comparison datum,
  -- integrable since the solutions have finite area.
  obtain ⟨φ, hφ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation
    hω hH hHs hΩ hΩS
    (J := fun z ↦
      (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt)
    (fun α ↦ (h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs T α).mono
      (prod_mono (subset_univ _) subset_rfl))
    (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 T _) x)
    he he_inj (fun _ _ hD ↦ ⟨c, hc, fun z hz ↦ hJcT z (hΩD (hD hz))⟩)
    (fun _ _ hD ↦ ⟨L, fun z hz x ↦ ⟨hLsT z (hΩD (hD hz)) x, hLtT z (hΩD (hD hz)) x⟩⟩)
    (w := u) (fun n ↦ (hu n).contMDiffOn)
    (fun n y hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation
      h₀ (hR2 n) (hRT n) (hD₀T (hΩD hy)) (hfl n y))
    (fun n ↦ ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs1 (R n)
      ((hu n).of_le (by norm_num))).2 (hA n)).integrableOn.congr_fun
        (fun y hy ↦ ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (hR2 n)
          (hRT n) (hD₀T (hΩD hy)) _) hΩ.measurableSet)
    hZ (fun z _ ↦ ⟨_, (h₀.cappedAlmostComplex J hJ 1 T
      (equivRealProdCLM.symm z)).almostComplexStructureAt_apply⟩) hf hm hm₀
  -- The frozen structure of each tree is the capped structure at its bubbling point.
  refine ⟨φ, hφ, fun z hz ↦ ?_⟩
  obtain ⟨J₁, hJ₁, η, hη, hT⟩ := htree z hz
  obtain rfl : J₁ = h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z) :=
    SmoothAlmostComplexStructure.ext fun x v ↦
      (hJ₁ x v).symm.trans (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v)
  exact ⟨η, hη, hT⟩

/-- **Bubble trees on the cap of a PSS plane at the long-neck end.** For an end `q` and a window
`D` of the plane on which the capped structures with no neck are uniformly tame and the
Hamiltonian vector fields of the datum with no neck bounded, let `uₖ` be smooth solutions of the
comparison family at parameters `Rₖ ≥ 2`, of integrable area density, and let `Ω ⊆ D` be open,
made of points that are the center of the end `q` or have signed longitudinal coordinate at least
`2` on it. If the energies of the translated maps `uₖ ∘ χ_{q,k}` over small discs about the points
of a finite set `Z ⊆ Ω` converge to positive masses `m z` plus the integrals of a function
integrable on `Ω \ Z`, then a subsequence carries at every `z ∈ Z` a bubble tree of mass `m z`
along the translated maps, for the capped structure with no neck frozen at `z`. -/
private theorem exists_strictMono_forall_mem_exists_isBubbleTree_cap
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (q : Puncture)
    {D : Set (ℝ × ℝ)} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {c L : ℝ} (hc : 0 < c)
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
    (hA : ∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ))
    {Z : Finset (ℝ × ℝ)} (hZ : ↑Z ⊆ Ω) {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ω \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r, ω.floerEnergyDensity
      (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
      (u n ∘ realChart (q.endShift (R n - 1))) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z, ∃ η > 0, IsBubbleTree ω
      (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
      (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
      (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)) e η
      (fun n ↦ u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) (fun _ ↦ 0) (fun _ ↦ 1) z
      (m z) := by
  have hHs1 (p : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H p)) :=
    (hHs p).of_le (by norm_num)
  -- The datum with no neck is smooth on the whole plane, so its Hamiltonian vector fields are
  -- `C²` in every chart.
  have hX (w : ℂ) (α : M) := (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2)
    (U := (univ : Set (ℝ × ℝ)))
    (fun _ _ _ ↦ (contMDiff_cappedPerturbation_apply hH hHs 1 0 w).contMDiffAt) α).mono
      (prod_mono (subset_univ Ω) subset_rfl)
  have hu' (n : ℕ) := (hu n).comp (q.contDiff_realChart_endShift (R n - 1)).contMDiff
  -- Beyond the neck the translated solutions solve the Floer equation of the datum with no neck,
  -- and their energy densities over `Ω` are integrable, since the solutions have finite area.
  obtain ⟨φ, hφ, htree⟩ := hω.exists_strictMono_forall_mem_exists_isBubbleTree he he_inj hΩ
    (J := fun z ↦
      (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt)
    (fun α ↦ (h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs 0 α).mono
      (prod_mono (subset_univ _) subset_rfl))
    (hX 1) (hX Complex.I)
    (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 0 _) x)
    (fun _ _ hD ↦ ⟨c, hc, fun z hz ↦ hJc z (hΩD (hD hz))⟩)
    (fun _ _ hD ↦ ⟨L, fun z hz x ↦ ⟨hLs z (hΩD (hD hz)) x, hLt z (hΩD (hD hz)) x⟩⟩)
    (u := fun n ↦ u n ∘ realChart (q.endShift (R n - 1))) (fun n ↦ (hu' n).contMDiffOn)
    (fun n y hy ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift h₀ (hJp q) hH
      hHs1 (hR2 n) (hΩq y hy) ((hu n).mdifferentiable (by simp) _) (hfl n _))
    (fun n ↦ (integrableOn_floerEnergyDensity_image_endShift_iff ω hH hHs1 (hR2 n)
      hΩ.measurableSet hΩq fun w _ ↦ (hu n).mdifferentiable (by simp) _).1
        ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs1 (R n)
          ((hu n).of_le (by norm_num))).2 (hA n)).integrableOn)
    hZ (fun z _ ↦ ⟨_, (h₀.cappedAlmostComplex J hJ 1 0
      (equivRealProdCLM.symm z)).almostComplexStructureAt_apply⟩) hf hm hm₀
  -- The frozen structure of each tree is the capped structure at its bubbling point.
  refine ⟨φ, hφ, fun z hz ↦ ?_⟩
  obtain ⟨J₁, hJ₁, η, hη, hT⟩ := htree z hz
  obtain rfl : J₁ = h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z) :=
    SmoothAlmostComplexStructure.ext fun x v ↦
      (hJ₁ x v).symm.trans (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ x v)
  exact ⟨η, hη, hT⟩

/-- **Gromov–Floer compactness at the long-neck end of the capped comparison family, with a bubble
tree at every bubbling point.** Under the hypotheses of
`exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck`, with a compact
window `D₀` of the truncation `S_T` of the pair of pants and compact windows `D_q` of the plane for
the three PSS planes, there is a threshold `δ > 0` with the following property. Let `uₖ` be smooth
maps of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole sphere into `M` solving the Floer equation of
the comparison family at parameters `Rₖ ≥ 2` with `T < Rₖ + 1`, with integrable symplectic area
density and area `∫ uₖ^* ω ≤ A`, and let `Ω ⊆ D₀` and `Ω'_q ⊆ D_q` be open windows as in that
theorem. Then there are a subsequence `φ`, finite sets `Z ⊆ Ω` and `Z'_q ⊆ Ω'_q` of bubbling
points, limits `v` and `v'_q` and masses `m` and `m'_q` for which all the conclusions of that
theorem hold along `φ`, and moreover:

* every `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, with a mass gap `η > 0`, for the
  capped structure of neck length `T` frozen at `z`
  (`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `w ↦ (0 + 1 • w)`);
* for each end `q`, every `z ∈ Z'_q` carries a bubble tree of mass `m'_q z` along the translated
  maps `u_{φ n} ∘ χ_{q, φ n}`, with a mass gap, for the capped structure with no neck frozen at
  `z`. -/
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
        (∀ z ∈ Z, ∃ η > 0, IsBubbleTree ω
          (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun _ z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)) e η (u ∘ φ) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m z)) ∧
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
          (∀ z ∈ Z' q, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) atTop
            (𝓝 (m' q z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
              (v' q) y))) ∧
          ∀ z ∈ Z' q, ∃ η > 0, IsBubbleTree ω
            (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)) e η
            (fun n ↦ u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) (fun _ ↦ 0) (fun _ ↦ 1) z
            (m' q z)) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z +
          ∑ q, ((∫ y in Ω' q \ ↑(Z' q), ω.floerEnergyDensity
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
            (v' q) y) + ∑ z ∈ Z' q, m' q z) ≤ A + 2 * ∑ q, B q := by
  obtain ⟨δ, hδ, hlim⟩ :=
    exists_pos_forall_tendsto_setIntegral_ball_and_sum_le_cappedComparison_longNeck hω h₀ hJ hJp
      hJs hH hHs hB T hD₀ hD₀T hD he he_inj hc hJcT hLsT hLtT hJc hLs hLt
  refine ⟨δ, hδ, fun Ω Ω' R u A hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hA harea ↦ ?_⟩
  -- First the limits on the four pieces and the masses at their bubbling points, along `φ`.
  obtain ⟨φ, Z, Z', v, v', m, m', hφ, hZ, hconc, hvC, hv, hvp, hvd, hvfl, hint, hδm, hm, hcap,
    hsum⟩ := hlim hΩ hΩD hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hA harea
  choose hZ' hconc' hvC' hv' hvp' hvd' hvfl' hint' hδm' hm' using hcap
  have hRT' (k : ℕ) : T ≤ R k + 1 := (hRT k).le
  -- The trees on the pair of pants, along a further subsequence `χ₀`.
  obtain ⟨χ₀, hχ₀, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_pants hω h₀ hJ hJp
    hJs hH hHs T hD₀T he he_inj hc hJcT hLsT hLtT hΩ hΩD (R := fun n ↦ R (φ n))
    (u := fun n ↦ u (φ n)) (fun _ ↦ hR2 _) (fun _ ↦ hRT' _) (fun _ ↦ hu _) (fun _ ↦ hfl _)
    (fun _ ↦ hA _) hZ hint hm fun z hz ↦ hδ.trans_le (hδm z hz)
  -- The trees on the cap at an end `q`, along a further subsequence of a subsequence `σ` of `φ`.
  have hcapTree (q : Puncture) {σ : ℕ → ℕ} (hσ : StrictMono σ) :=
    exists_strictMono_forall_mem_exists_isBubbleTree_cap hω h₀ hJ hJp hJs hH hHs q he he_inj hc
      (hJc q) (hLs q) (hLt q) (hΩ' q) (hΩ'D q) (hΩ'q q) (R := fun n ↦ R (φ (σ n)))
      (u := fun n ↦ u (φ (σ n))) (fun _ ↦ hR2 _) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ hA _)
      (hZ' q) (hint' q) (fun z hz ↦ (hm' q z hz).mono fun _ h ↦ h.comp hσ.tendsto_atTop)
      fun z hz ↦ hδ.trans_le (hδm' q z hz)
  -- The caps are treated one after the other: at `0` along `χ₁`, at `1` along `χ₂` and at `∞`
  -- along `χ₃`.
  obtain ⟨χ₁, hχ₁, htree₀⟩ := hcapTree zero hχ₀
  obtain ⟨χ₂, hχ₂, htree₁⟩ := hcapTree one (hχ₀.comp hχ₁)
  obtain ⟨χ₃, hχ₃, htree₂⟩ := hcapTree inf ((hχ₀.comp hχ₁).comp hχ₂)
  -- Everything persists along the subsequence `σ = χ₀ ∘ χ₁ ∘ χ₂ ∘ χ₃`.
  set σ := χ₀ ∘ χ₁ ∘ χ₂ ∘ χ₃
  have hσ : StrictMono σ := hχ₀.comp (hχ₁.comp (hχ₂.comp hχ₃))
  have hσt := hσ.tendsto_atTop
  refine ⟨φ ∘ σ, Z, Z', v, v', m, m', hφ.comp hσ, hZ,
    fun z hz ε hε ↦ hσt.eventually (hconc z hz ε hε), hvC, hv.comp_tendsto hσt,
    fun z hz ↦ (hvp z hz).comp hσt, fun α ↦ (hvd α).comp_tendsto hσt, hvfl, hint, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hσt, fun z hz ↦ ?_, fun q ↦ ⟨hZ' q,
      fun z hz ε hε ↦ hσt.eventually (hconc' q z hz ε hε), hvC' q, (hv' q).comp_tendsto hσt,
      fun z hz ↦ (hvp' q z hz).comp hσt, fun α ↦ (hvd' q α).comp_tendsto hσt, hvfl' q, hint' q,
      hδm' q, fun z hz ↦ (hm' q z hz).mono fun _ h ↦ h.comp hσt, fun z hz ↦ ?_⟩, hsum⟩
  · obtain ⟨η, hη, hT⟩ := htree z hz
    exact ⟨η, hη, hT.comp_strictMono (hχ₁.comp (hχ₂.comp hχ₃))⟩
  · cases q
    · obtain ⟨η, hη, hT⟩ := htree₀ z hz
      exact ⟨η, hη, hT.comp_strictMono (hχ₂.comp hχ₃)⟩
    · obtain ⟨η, hη, hT⟩ := htree₁ z hz
      exact ⟨η, hη, hT.comp_strictMono hχ₃⟩
    · exact htree₂ z hz

end TauCeti.SmoothTwoForm.IsNondegenerate
