/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Energy
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bubble trees on the two pieces at the long-neck end of the capping families

The unit property of the pair-of-pants product is proved with the *capping families*: plumbing the
negative PSS plane with Hamiltonian `H_q` into an input end `q ∈ {0, 1}` of the pair of pants
`S = ℂ ∖ {0, 1}` with Hamiltonians `H_0`, `H_1`, `H_∞`, along a neck of length `L`, gives the datum
`K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L` on the capped cylinder
`ℂ ∖ {c_q'}`, where `q'` is the other input. As `L → ∞` the capped cylinder breaks into the pair of
pants and the inserted plane. Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as
a closed symplectic manifold. Smooth solutions `uₖ` of Floer energy at most `E` for neck lengths
`Lₖ` which grow with the windows have a subsequence such that `uₖ` converges in `C¹` on an open
window `Ω` of a truncation `S_R` of the pair of pants off a finite set `Z`, and `uₖ ∘ ψ_{Lₖ}`, read
through the plumbing charts `ψ_{Lₖ}`, on an open window `Ω'` of the inserted plane off a finite set
`Z'`, to Floer solutions `v` and `v'` of the two pieces; every bubbling point carries a mass, the
energy lost there, and on each piece the energy of the limit and the masses are together at most
`E` (in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, the energy theorems
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants` and
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane`, applied
along one subsequence). A single bubble at each of these bubbling points is
`exists_pos_forall_exists_rescale_lintegral_eval₂_le_off_finset_capping_longNeck`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Bubble`.

This file proves that, when every frozen structure `J(z, ·)` and `J'(z, ·)` of the two pieces is a
smooth almost complex structure over the windows, a further subsequence carries at every bubbling
point of either piece a bubble tree of the mass lost there (`TauCeti.SmoothTwoForm.IsBubbleTree`),
for the structure frozen at that point: a finite tree of pseudoholomorphic spheres of finite area,
found by rescaling the solutions at the point level by level, with a mass gap
(`exists_pos_forall_exists_isBubbleTree_off_finset_capping_longNeck`, in the same namespace).

* **On the pair of pants.** On the truncation `S_R` the capping datum is the pair-of-pants datum of
  `H` for every neck length `L ≥ R + 2`
  (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_subset_`
  `truncation`), so the trees on `Ω` are those of a sequence of Floer pairs of pants with fixed data
  on an open set
  (`exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation`, in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Bubble.Tree`).
* **On the inserted plane.** On the part of the plane outside the circle `s_∞ = -Lₖ / 2` the maps
  `uₖ ∘ ψ_{Lₖ}` solve the Floer equation of the negative plane datum of `H_q`, whose Hamiltonian
  vector fields are `C²` on the whole plane
  (`TauCeti.SmoothTwoForm.contMDiffOn_and_isComplexLinearMap_comp_realChart_plumbingMap_single_inf`
  and `contDiffOn_hamiltonianVectorFieldInChartAt_negativePlanePerturbation`), so the trees on `Ω'`
  are those of a sequence of Floer solutions with fixed data on an open set of the plane
  (`exists_strictMono_forall_mem_exists_isBubbleTree`, in
  `TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree`). The window `Ω'` may contain the pole `0` of
  the plane, which is then an ordinary point of convergence or bubbling.

**Masses and bubble trees on the pair of pants.** When the solutions converge in `C¹` on `S` off a
finite set `Z` at which energy at least `δ > 0` of the capping datum concentrates, a subsequence
carries at every `z ∈ Z` both a mass `m z ≥ δ` of the pair-of-pants datum and a bubble tree of that
mass (`exists_strictMono_mass_and_isBubbleTree_capping_pants`). The bubbling points lie in the
interior of a truncation `S_R`, where for long necks the capping datum is the pair-of-pants datum
and the structures are `J`. So energy at least `δ` of the pair-of-pants datum concentrates at each
of them, the energy densities converge off them by the `C¹` convergence
(`IsNondegenerate.tendstoLocallyUniformlyOn_floerEnergyDensity_of_contMDiffAt`, in the namespace
`TauCeti.SmoothTwoForm`), and a subsequence carries their masses
(`exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_capping_pants`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Energy`) and a further
one their bubble trees.

This is the capping counterpart of the bubble trees on the two pieces of plumbed four-punctured
spheres at the long-neck end
(`exists_pos_forall_exists_isBubbleTree_and_setIntegral_add_sum_le_plumbedPerturbation`, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Tree`). The bubble trees at the
bubbling points of the Floer cylinders that break off along the neck, and the energy carried by the
neck, are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6 (bubbling off at the points where energy
  concentrates) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold NNReal Real

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- The bubble trees on an open window `Ω` of a compact window `D` of the pair-of-pants piece: if
energy of the pair-of-pants datum concentrates along solutions `uₖ` of the capping datum at the
points of a finite set `Z ⊆ Ω`, with masses `m z > 0` over a function `f` integrable on `Ω \ Z`,
then a subsequence carries a bubble tree of mass `m z` at every `z ∈ Z`, for the structure
`J(z, ·)` frozen there. -/
private theorem exists_strictMono_forall_mem_exists_isBubbleTree_capping_pants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R : ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsCompact D) (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ D, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D) {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E₀ : ℝ≥0}
    (hLR : ∀ k, R + 2 ≤ L k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
      {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ Ω, Jk k z = J z)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
        (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀)
    {Z : Finset (ℝ × ℝ)} (hZΩ : ↑Z ⊆ Ω) {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ω \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J z x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω
        (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) J₀ e η
        (u ∘ χ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  have hΩS : Ω ⊆ thricePuncturedSphereReal :=
    (hΩD.trans hDT).trans (preimage_truncation_subset_thricePuncturedSphereReal R)
  -- On the truncation `S_R` the capping datum is the pair-of-pants datum of `Hb`, so the `uₖ` are
  -- Floer pairs of pants on `Ω`, with integrable energy there.
  exact exists_strictMono_forall_mem_exists_isBubbleTree_pairOfPantsPerturbation hω hHb hHbs hΩ hΩS
    (fun α ↦ (hJ α).mono (prod_mono hΩS subset_rfl)) (fun z hz ↦ hJt z (hΩD hz)) he he_inj
    (fun _ _ hK ↦ ⟨c, hc, fun z hz ↦ hJc z (hΩD (hK hz))⟩)
    (fun _ _ hK ↦ ⟨B, fun z hz x ↦ ⟨hBs z (hΩD (hK hz)) x, hBt z (hΩD (hK hz)) x⟩⟩)
    (fun k ↦ (hu k).mono fun y hy ↦ Or.inr (hΩS hy))
    (fun k ↦ isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_subset_truncation hq
      (hLR k) (hfl k) (hΩD.trans hDT) (hJΩ k))
    (fun k ↦ (hω.integrableOn_and_setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hq hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (hLR k) hD hDT hΩ.measurableSet hΩD
      ((hu k).of_le (by simp)) (hE k)).1)
    hZΩ (fun z hz ↦ hJ₀ z (hΩD (hZΩ hz))) hf hm hm₀

/-- The bubble trees on an open window `Ω'` of a compact window `D'` of the plane piece: if energy
of the negative plane datum concentrates along the maps `uₖ ∘ ψ_{Lₖ}`, for solutions `uₖ` of the
capping datum, at the points of a finite set `Z' ⊆ Ω'`, with masses `m z > 0` over a function `f`
integrable on `Ω' \ Z'`, then a subsequence carries a bubble tree of mass `m z` at every `z ∈ Z'`,
for the structure `J'(z, ·)` frozen there. -/
private theorem exists_strictMono_forall_mem_exists_isBubbleTree_capping_plane
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {ρ : ℝ}
    {U' D' : Set (ℝ × ℝ)} (hD' : IsCompact D') (hD'U' : D' ⊆ U')
    (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (hJ'₀ : ∀ w ∈ D', ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' w x v = J₀ x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hBt : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤ B)
    {Ω' : Set (ℝ × ℝ)} (hΩ' : IsOpen Ω') (hΩ'D : Ω' ⊆ D') {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E₀ : ℝ≥0}
    (hL4 : ∀ k, 4 < L k) (hLρ : ∀ k, 2 * ρ ≤ L k)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
      {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hJΩ' : ∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
        (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀)
    {Z' : Finset (ℝ × ℝ)} (hZΩ' : ↑Z' ⊆ Ω') {m f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ω' \ ↑Z'))
    (hm : ∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
      (u n ∘ realChart (q.plumbingMap (L n))) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z', 0 < m z) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ z ∈ Z', ∃ J₀ : SmoothAlmostComplexStructure I M,
      (∀ x v, J' z x v = J₀ x v) ∧ ∃ η > 0, IsBubbleTree ω
        (fun _ z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
        (fun _ z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
        J₀ e η (fun n ↦ u (χ n) ∘ realChart (q.plumbingMap (L (χ n)))) (fun _ ↦ 0)
        (fun _ ↦ 1) z (m z) := by
  -- The window `D'` lies outside the circle `s_∞ = -Lₖ / 2`, where `ψ_{Lₖ}` carries it into the
  -- capped cylinder and each `uₖ ∘ ψ_{Lₖ}` solves the Floer equation of the plane datum.
  have hwL (k : ℕ) (w : ℝ × ℝ) (hw : w ∈ D') :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L k / 2 :=
    endSign_mul_re_endCoord_inf_le (by linarith [hL4 k]) (hLρ k) (hD'ρ w hw)
  have hpl (k : ℕ) :=
    contMDiffOn_and_isComplexLinearMap_comp_realChart_plumbingMap_single_inf hq hHb hHbs (hL4 k)
      (by exact_mod_cast le_top) (hu k) (hfl k) (fun w hw ↦ hwL k w (hΩ'D hw)) (hJΩ' k)
  -- The Hamiltonian vector fields of the plane datum are `C²` on the whole plane.
  have hX (v : ℂ) (α : M) :=
    (contDiffOn_hamiltonianVectorFieldInChartAt_negativePlanePerturbation hω (hHb q) (hHbs q) v
      α).mono (prod_mono (subset_univ Ω') subset_rfl)
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree hω he he_inj hΩ'
    (fun α ↦ (hJ' α).mono (prod_mono (hΩ'D.trans hD'U') subset_rfl)) (hX 1) (hX Complex.I)
    (fun w hw ↦ hJ't w (hΩ'D hw)) (fun _ _ hK ↦ ⟨c, hc, fun w hw ↦ hJ'c w (hΩ'D (hK hw))⟩)
    (fun _ _ hK ↦ ⟨B, fun w hw x ↦ ⟨hBs w (hΩ'D (hK hw)) x, hBt w (hΩ'D (hK hw)) x⟩⟩)
    (u := fun n ↦ u n ∘ realChart (q.plumbingMap (L n))) (fun k ↦ (hpl k).1) (fun k ↦ (hpl k).2)
    (fun k ↦ (hω.integrableOn_and_setIntegral_floerEnergyDensity_comp_realChart_plumbingMap_le hq
      hHb (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k) hD' hΩ'.measurableSet hΩ'D (hwL k)
      ((hu k).of_le (by simp)) (hE k)).1)
    hZΩ' (fun z hz ↦ hJ'₀ z (hΩ'D (hZΩ' hz))) hf hm hm₀ (θ := fun _ ↦ 1) fun _ _ ↦ one_pos
  exact ⟨χ, hχ, fun z hz ↦ (htree z hz).imp fun _ ⟨hJz, η, hη, _, hT⟩ ↦ ⟨hJz, η, hη, hT⟩⟩

/-- **Gromov–Floer compactness at the long-neck end of a capping family in a closed manifold, with
a bubble tree at every bubbling point.** Under the hypotheses of the energy theorems for the limits
on the two pieces at this end
(`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants` and
`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane`), with a
compact window `D` of the truncation `S_R` of the pair of pants and a compact window `D'` of the
inserted plane, let moreover every frozen structure `J(z, ·)`, `z ∈ D`, and `J'(w, ·)`,
`w ∈ D'`, be a smooth almost complex structure. There is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth maps on the capped cylinder solving the Floer equation of the capping
datum `K_{Lₖ}` there for structures `Jₖ`, with Floer energy at most `E` and neck lengths `Lₖ > 4`,
`Lₖ ≥ R + 2` and `Lₖ ≥ 2ρ`, and let `Ω ⊆ D` and `Ω' ⊆ D'` be open, with `Jₖ = J` on `Ω` and
`Jₖ ∘ ψ_{Lₖ} = J'` on `Ω'`. Then the subsequence `φ`, the bubbling points `Z ⊆ Ω` and `Z' ⊆ Ω'`,
the `C¹` limits `v` and `v'` and the masses `m ≥ δ` and `m' ≥ δ` of those theorems, along one
subsequence for both pieces, can be chosen so that, besides their conclusions:

* every `z ∈ Z` carries a bubble tree of mass `m z` along `u ∘ φ`, for the smooth structure
  `J₀ = J(z, ·)` frozen at `z` and the pair-of-pants datum, with a mass gap `η > 0`;
* every `z ∈ Z'` carries a bubble tree of mass `m' z` along `n ↦ u_{φ n} ∘ ψ_{L_{φ n}}`, for the
  smooth structure `J₀ = J'(z, ·)` frozen at `z` and the negative plane datum, with a mass gap
  `η > 0`

(`TauCeti.SmoothTwoForm.IsBubbleTree`, for the trivial rescaling `y ↦ (0 + 1 • y)`). -/
theorem exists_pos_forall_exists_isBubbleTree_off_finset_capping_longNeck
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) {R ρ : ℝ}
    {D U' D' : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation R) (hU' : IsOpen U') (hD' : IsCompact D')
    (hD'U' : D' ⊆ U') (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ D, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J') (U' ×ˢ (extChartAt I α).target))
    (hJ't : ∀ w ∈ D', ∀ x, (hω.symplecticFormAt x).Tames (J' w x))
    (hJ'₀ : ∀ w ∈ D', ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J' w x v = J₀ x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hJ'c : ∀ w ∈ D', ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J' w x v))
    (hBs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    (hB's : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y 1) x)‖ ≤ B)
    (hB't : ∀ w ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm w) y Complex.I) x)‖ ≤
        B) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ D → IsOpen Ω' → Ω' ⊆ D' →
      (∀ k, 4 < L k) → (∀ k, R + 2 ≤ L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
          equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
              (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∃ (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M) (m m' : ℝ × ℝ → ℝ), ↑Z ⊆ Ω ∧ ↑Z' ⊆ Ω' ∧
        -- The pair-of-pants piece.
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v)
          (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y) +
          ∑ z ∈ Z, m z ≤ E₀ ∧
        (∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) J₀ e η
            (u ∘ φ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
        -- The plane piece.
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω', ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v' (Ω' \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Ω' \ ↑Z',
          Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) z) atTop
            (𝓝 (v' z))) ∧
        (∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))))
          (fderiv ℝ (extChartAt I α ∘ v')) atTop
          ((Ω' \ ↑Z') ∩ v' ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω' \ ↑Z', IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' y (v' y))
          (ω.perturbedMFDeriv
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I) v')
          (Ω' \ ↑Z') ∧
        (∀ z ∈ Z', δ ≤ m' z) ∧
        (∀ z ∈ Z', ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) atTop
          (𝓝 (m' z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            v' y))) ∧
        (∫ y in Ω' \ ↑Z', ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
          v' y) + ∑ z ∈ Z', m' z ≤ E₀ ∧
        ∀ z ∈ Z', ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J' z x v = J₀ x v) ∧
          ∃ η > 0, IsBubbleTree ω
            (fun _ z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x 1)
            (fun _ z x ↦ negativePlanePerturbation (Hb q) (equivRealProdCLM.symm z) x Complex.I)
            J₀ e η (fun n ↦ u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) (fun _ ↦ 0)
            (fun _ ↦ 1) z (m' z) := by
  -- The energy theorems of the two pieces.
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_pants hq
      hHb hHbs hD hDT hJ hJt he he_inj hc hJc hBs hBt
  obtain ⟨δ₂, hδ₂, h₂⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_capping_plane hq
      hHb hHbs hU' hD' hD'U' hD'ρ hJ' hJ't he he_inj hc hJ'c hB's hB't
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Ω Ω' L u Jk E₀ hΩ hΩD hΩ' hΩ'D hL4 hLR hLρ hu hfl hJΩ
    hJΩ' hE ↦ ?_⟩
  -- First the limits on the two pieces and the masses at their bubbling points, along `φ ∘ φ'`.
  obtain ⟨φ, hφ, Z, v, m, hZΩ, hconc, hv, hlim, hpt, hdconv, hvfl, hint, hδm, hm, hmE⟩ :=
    h₁ hΩ hΩD hLR hu hfl hJΩ hE
  obtain ⟨φ', hφ', Z', v', m', hZΩ', hconc', hv', hlim', hpt', hdconv', hvfl', hint', hδm', hm',
    hmE'⟩ := h₂ hΩ' hΩ'D (fun n ↦ hL4 (φ n)) (fun n ↦ hLρ (φ n)) (fun n ↦ hu (φ n))
      (fun n ↦ hfl (φ n)) (fun n ↦ hJΩ' (φ n)) fun n ↦ hE (φ n)
  have hφ't := hφ'.tendsto_atTop
  -- The trees on the pair of pants, along a further subsequence `χ`.
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_capping_pants hω hq
    hHb hHbs hD hDT hJ hJt hJ₀ he he_inj hc hJc hBs hBt hΩ hΩD (L := fun n ↦ L (φ (φ' n)))
    (u := fun n ↦ u (φ (φ' n))) (Jk := fun n ↦ Jk (φ (φ' n))) (fun _ ↦ hLR _) (fun _ ↦ hu _)
    (fun _ ↦ hfl _) (fun _ ↦ hJΩ _) (fun _ ↦ hE _) hZΩ hint
    (fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hφ't) fun z hz ↦ hδ₁.trans_le (hδm z hz)
  -- The trees on the inserted plane, along a further subsequence `χ'`.
  obtain ⟨χ', hχ', htree'⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_capping_plane hω hq
    hHb hHbs hD' hD'U' hD'ρ hJ' hJ't hJ'₀ he he_inj hc hJ'c hB's hB't hΩ' hΩ'D
    (L := fun n ↦ L (φ (φ' (χ n)))) (u := fun n ↦ u (φ (φ' (χ n))))
    (Jk := fun n ↦ Jk (φ (φ' (χ n)))) (fun _ ↦ hL4 _) (fun _ ↦ hLρ _) (fun _ ↦ hu _)
    (fun _ ↦ hfl _) (fun _ ↦ hJΩ' _) (fun _ ↦ hE _) hZΩ' hint'
    (fun z hz ↦ (hm' z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop)
    fun z hz ↦ hδ₂.trans_le (hδm' z hz)
  -- Everything persists along the subsequence `φ ∘ φ' ∘ χ ∘ χ'`.
  have hχχ := (hχ.comp hχ').tendsto_atTop
  have hφχχ := hφ't.comp hχχ
  refine ⟨φ ∘ φ' ∘ χ ∘ χ', hφ.comp (hφ'.comp (hχ.comp hχ')), Z, Z', v, v', m, m', hZΩ, hZΩ',
    fun z hz ε hε ↦ (hφχχ.eventually (hconc z hz ε hε)).mono fun _ h ↦
      (min_le_left δ₁ δ₂).trans h,
    hv, hlim.comp_tendsto hφχχ, fun z hz ↦ (hpt z hz).comp hφχχ,
    fun α ↦ (hdconv α).comp_tendsto hφχχ, hvfl, hint,
    fun z hz ↦ (min_le_left δ₁ δ₂).trans (hδm z hz),
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hφχχ, hmE, fun z hz ↦ ?_,
    fun z hz ε hε ↦ (hχχ.eventually (hconc' z hz ε hε)).mono fun _ h ↦
      (min_le_right δ₁ δ₂).trans h,
    hv',
    hlim'.comp_tendsto hχχ, fun z hz ↦ (hpt' z hz).comp hχχ,
    fun α ↦ (hdconv' α).comp_tendsto hχχ, hvfl', hint',
    fun z hz ↦ (min_le_right δ₁ δ₂).trans (hδm' z hz),
    fun z hz ↦ (hm' z hz).mono fun _ h ↦ h.comp hχχ, hmE', htree'⟩
  obtain ⟨J₀, hJ₀z, η, hη, hT⟩ := htree z hz
  exact ⟨J₀, hJ₀z, η, hη, hT.comp_strictMono hχ'⟩

/-! ### Masses and bubble trees at the bubbling points of the pair of pants -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **Concentrated energy of a capping datum on a window of the pair of pants.** On a truncation
`S_R` of the pair of pants, with `L ≥ R + 2`, the capping datum `K_L` is the pair-of-pants datum of
`Hb`. So if a disc `B_ε'(z)`, `ε' ≤ ε`, inside an open subset `Ω` of `S_R` carries energy at least
`δ` of `K_L` along a map `u` whose energy density for the pair-of-pants datum is nonnegative and
integrable on `Ω`, then `B_ε(z) ∩ Ω` carries energy at least `δ` of the pair-of-pants datum. -/
private theorem le_setIntegral_ball_inter_of_le_setLIntegral_capping (hq : q ≠ inf) {R L : ℝ}
    (hRL : R + 2 ≤ L) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hΩT : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R) {u : ℝ × ℝ → M}
    (hint : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u) Ω)
    (hnn : ∀ y ∈ Ω, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u y)
    {z : ℝ × ℝ} {ε ε' δ : ℝ} (hε' : ε' ≤ ε) (hball : ball z ε' ⊆ Ω)
    (h : ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε', ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q L
        (equivRealProdCLM.symm z) x Complex.I) u y)) :
    δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u y := by
  have hball' : ball z ε' ⊆ ball z ε ∩ Ω := subset_inter (ball_subset_ball hε') hball
  -- On the disc the two energy densities agree, and the energy density is nonnegative there.
  rw [setLIntegral_congr_fun measurableSet_ball (g := fun y ↦ ENNReal.ofReal
      (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) u y))
      fun y hy ↦ by
      dsimp only
      rw [floerEnergyDensity_def, floerEnergyDensity_def,
        ω.perturbedMFDeriv_plumbedPerturbation_of_mem_truncation hq (by simp) hRL _
          (hΩT (hball hy))],
    ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set hball)
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy ↦ hnn y (hball hy))),
    ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_ball fun y hy ↦
      hnn y (hball hy))] at h
  exact h.trans (setIntegral_mono_set (hint.mono_set inter_subset_right)
    ((ae_restrict_iff' (measurableSet_ball.inter hΩ.measurableSet)).2
      (Eventually.of_forall fun y hy ↦ hnn y hy.2)) (Eventually.of_forall hball'))

/-- **Masses and bubble trees at the bubbling points of the pair of pants at the long-neck end.**
Let `uₙ` solve the Floer equation of the capping datum `K_{Lₙ}` for structures `Jₙ`, which are `J`
on the truncation `S_{(Lₙ - 2)/2}`, with `Lₙ → ∞` and Floer energy at most `E₀`. Let energy at least
`δ > 0` of the capping datum concentrate at the points of a finite set `Z ⊆ S`, and let the `uₙ`
converge off `Z` to a `C¹` map `v`, locally uniformly after applying `e` and in `C¹` in the charts
of `M`. If every frozen structure `J(z, ·)` is a smooth almost complex structure, then along a
subsequence `σ` every `z ∈ Z` carries a mass `m z ≥ δ` of the pair-of-pants datum, the limit of the
energies over the discs `B_ε(z)` minus the energy of `v` over the punctured disc, and a bubble tree
of mass `m z` for the pair-of-pants datum and the structure frozen at `z`. -/
theorem exists_strictMono_mass_and_isBubbleTree_capping_pants
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJs : ∀ z ∈ thricePuncturedSphereReal,
      ∃ J' : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J' x v)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B, ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y 1) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B)
    {L : ℕ → ℝ} {u : ℕ → ℝ × ℝ → M}
    {Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {E₀ : ℝ≥0}
    (hL : Tendsto L atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)
      {z | equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z = q.endCenter ∨
        equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap)
    (hJΩ : ∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z)
    (hE : ∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ E₀)
    {δ : ℝ} {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} (hδ : 0 < δ) (hZ : ↑Z ⊆ thricePuncturedSphereReal)
    (hconc : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
      ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L n)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb q)) Hb q (L n)
          (equivRealProdCLM.symm z) x Complex.I) (u n) y))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z))
    (hloc : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      (thricePuncturedSphereReal \ ↑Z))
    (hdconv : ∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u n))
      (fderiv ℝ (extChartAt I α ∘ v)) atTop
      ((thricePuncturedSphereReal \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ m : ℝ × ℝ → ℝ, (∀ z ∈ Z, δ ≤ m z) ∧
      (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
          (u (σ n)) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) v y))) ∧
      ∀ z ∈ Z, ∃ J' : SmoothAlmostComplexStructure I M, (∀ x v, J z x v = J' x v) ∧
        ∃ η > 0, IsBubbleTree ω
          (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
          (fun _ z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I) J' e η
          (u ∘ σ) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  -- The bubbling points lie in the interior of a truncation `S_R`, the window `Ω`.
  obtain ⟨R, hR⟩ := exists_subset_interior_truncation (Z.finite_toSet.image _).isCompact
    (by rintro _ ⟨z, hz, rfl⟩; exact hZ hz)
  set Ω := equivRealProdCLM.symm ⁻¹' interior (truncation R)
  have hD := isCompact_preimage_truncation R
  have hDS := preimage_truncation_subset_thricePuncturedSphereReal R
  have hΩ : IsOpen Ω := isOpen_interior.preimage equivRealProdCLM.symm.continuous
  have hΩD : Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R := preimage_mono interior_subset
  have hZΩ : ↑Z ⊆ Ω := fun z hz ↦ hR ⟨z, hz, rfl⟩
  -- From some index `N` on, the necks are long enough that on `S_R` the capping datum is the
  -- pair-of-pants datum and the structures are `J`.
  obtain ⟨N, hN⟩ := (hL.eventually_ge_atTop (max (R + 2) (2 * R + 2))).exists_forall_of_atTop
  have hLN (n : ℕ) : R + 2 ≤ L (n + N) ∧ ∀ z ∈ Ω, Jk (n + N) z = J z := by
    have := hN _ (Nat.le_add_left N n)
    exact ⟨(le_max_left _ _).trans this, fun z hz ↦ hJΩ _ z
      (truncation_mono (by linarith [(le_max_right _ _).trans this]) (hΩD hz))⟩
  have hw (n : ℕ) := hω.nonneg_and_integrableOn_and_setIntegral_le_capping_pants hq hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hLN n).1 hD subset_rfl hΩ.measurableSet hΩD
    (fun z hz ↦ hJt z (hDS hz)) ((hu (n + N)).of_le (by simp)) (hfl (n + N)) (hLN n).2 (hE (n + N))
  have hshift : Tendsto (fun n : ℕ ↦ n + N) atTop atTop := tendsto_add_atTop_nat N
  have hΩZ : Ω \ ↑Z ⊆ thricePuncturedSphereReal \ ↑Z := sdiff_subset_sdiff_left (hΩD.trans hDS)
  -- Near a bubbling point the capping datum is the pair-of-pants datum, so energy at least `δ`
  -- of the pair-of-pants datum concentrates there.
  have hconc' (z : ℝ × ℝ) (hz : z ∈ Z) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
        (u (n + N)) y := by
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ z (hZΩ hz)
    filter_upwards [hshift.eventually (hconc z hz (min ε r) (lt_min hε hr))] with n hn
    exact le_setIntegral_ball_inter_of_le_setLIntegral_capping hq (hLN n).1 hΩ hΩD (hw n).2.1
      (hw n).1 (min_le_left _ _) ((ball_subset_ball (min_le_right _ _)).trans hrΩ) hn
  -- The masses at the bubbling points, since off them the maps converge in `C¹`.
  obtain ⟨ψ, m, hψ, hf, -, hδm, hm, -⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_capping_pants hq hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) hD subset_rfl hΩ hΩD (fun z hz ↦ hJt z (hDS hz))
      (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj (fun n ↦ (hLN n).1)
      (fun n ↦ (hu (n + N)).of_le (by simp)) (fun n ↦ hfl (n + N)) (fun n ↦ (hLN n).2)
      (fun n ↦ hE (n + N)) hZΩ hconc' (hv.mono hΩZ) ((hloc.mono hΩZ).comp_tendsto hshift)
      fun α ↦ ((hdconv α).mono (inter_subset_inter_left _ hΩZ)).comp_tendsto hshift
  -- A further subsequence carries a bubble tree at every bubbling point.
  obtain ⟨⟨c, hc, hJcD⟩, B, hBD⟩ := And.intro (hJc _ hD hDS) (hB _ hD hDS)
  obtain ⟨χ, hχ, htree⟩ := exists_strictMono_forall_mem_exists_isBubbleTree_capping_pants hω hq hHb
    hHbs hD subset_rfl hJ (fun z hz ↦ hJt z (hDS hz)) (fun z hz ↦ hJs z (hDS hz)) he he_inj hc hJcD
    (fun z hz x ↦ (hBD z hz x).1) (fun z hz x ↦ (hBD z hz x).2) hΩ hΩD
    (L := fun n ↦ L (ψ n + N)) (u := fun n ↦ u (ψ n + N)) (Jk := fun n ↦ Jk (ψ n + N))
    (fun _ ↦ (hLN _).1) (fun _ ↦ hu _) (fun _ ↦ hfl _) (fun _ ↦ (hLN _).2) (fun _ ↦ hE _) hZΩ hf hm
    fun z hz ↦ hδ.trans_le (hδm z hz)
  refine ⟨fun n ↦ ψ (χ n) + N, fun a b hab ↦ Nat.add_lt_add_right (hψ (hχ hab)) N, m, hδm,
    fun z hz ↦ (hm z hz).mono fun _ h ↦ h.comp hχ.tendsto_atTop, htree⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
