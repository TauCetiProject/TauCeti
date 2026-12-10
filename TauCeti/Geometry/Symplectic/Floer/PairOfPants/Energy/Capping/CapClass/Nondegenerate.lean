/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capping.CapClass
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ExponentialDecay.Manifold
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic

/-!
# The energy of the capping family with nondegenerate ends at cap classes

The capping families plumb the negative PSS plane with Hamiltonian `H_q` into the input end
`q ≠ ∞` of the pair of pants `S = ℂ ∖ {0, 1}` with Hamiltonians `H`, along a neck of length
`L > 4`, giving the perturbation `K_L = TauCeti.Floer.plumbedPerturbation (Pi.single ∞ H_q) H q L`.
The maps they count extend across the capped puncture `c_q`, the centre of the pole disc of the
plane. For such a map `u`, `C¹` at `c_q`, the energy identity at cap classes
(`integral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_eq_action_sub_action` and its
counterpart at `1`, in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`, like the theorems
below) assumes that the loops of `u` along the other input `q'` and the output end converge in
`C¹`, through charts, to smooth loops. This file removes these `C¹` hypotheses for Floer solutions
whose two remaining ends are cylindrical and nondegenerate in symplectic charts, and writes the
energy cutoff and the action bound of the capping family across the capped puncture in the same
form.

**The ends in charts.** Beyond the height `L` the datum `K_L` is `H_r(t) dt` on the two ends
`r ≠ q` (`TauCeti.Floer.plumbedPerturbation_single_inf_eq_smul_endAngularForm`). Suppose that,
beyond some height, each of these ends lies in a compact set `B_r` in the source of a symplectic
chart `φ_r` reading `H_r` as a smooth `1`-periodic Hamiltonian `F_r` whose `1`-periodic orbits in
`φ_r(B_r)` are nondegenerate, and the cylindrical structures as a `C²` family. By the exponential
decay of an end (`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart`), `φ_r ∘ u`
then converges in `C¹` along the end to the stationary cylinder over a smooth `1`-periodic orbit of
`F_r` in the target of `φ_r`: these are the end hypotheses of the energy identity. The capped end
carries the zero Hamiltonian, whose orbits are all degenerate, so no such hypothesis is made
there; instead its loops converge in `C¹` to the constant loop at `u(c_q)`
(`TauCeti.Floer.exists_partialDiffeomorph_eventually_forall_mem_and_norm_le`), capped by the
constant cap, of action `0` (`TauCeti.Floer.SphericalCapClass.action_zero_mk_refl`).

**The energy at cap classes.** Let `γ'` and `γ` be the loops to which the loops of `u` along the
other input and the output converge, `κ'` and `κ` cap classes of them, and `κ_c` the constant cap
class at `u(c_q)`. Then
- the energy is `E(u) = A_{H_q'}(γ', κ') - A_{H_∞}(γ, κ) + a(A) - ∫_S R_{K_L}(u)`, where `A` is the
  class of `u` relative to `κ_c`, `κ'` and `κ`
  (`integral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_of_cylindrical`, and
  `integral_floerEnergyDensity_plumbedPerturbation_single_inf_one_of_cylindrical` for the capping
  family at `1`);
- for almost complex structures tamed by the form and `|H_r| ≤ B_r`, with no hypothesis on the
  energy of `u`, the energy of `u` over every region of `S` is at most
  `A_{H_q'}(γ', κ') - A_{H_∞}(γ, κ) + a(A) + B_q + B₀ + B₁ + B_∞`
  (`setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_le_of_cylindrical`),
  and this combination of actions and area is at least `-(B_q + B₀ + B₁ + B_∞)`
  (`neg_add_sum_le_action_sub_action_plumbedPerturbation_single_inf_zero_of_cylindrical`).

The constant `B_q + B₀ + B₁ + B_∞` does not depend on the neck length, so the last two bounds are
uniform along the family. They are the energy cutoff and the lower bound on the area of the classes
behind the compactness and the support of the counts of the capping families, which prove the unit
property of the pair-of-pants product, at the cap classes indexing these counts.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on exponential decay at nondegenerate ends.
-/

public section

open Set Filter MeasureTheory Function AlgebraicTopology HomotopyGroup
open scoped Topology NNReal _root_.Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G}

section Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M} {K : ℂ → M → ℂ →L[ℝ] ℝ}
  {T₀ : ℝ} {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V}

/-- An input end `r ≠ ∞` of a Floer solution on `S`, cylindrical and nondegenerate in a symplectic
chart `φ`, satisfies the end hypotheses of the energy identity at cap classes: there is a smooth
`1`-periodic loop `ξ` in the target of `φ` to which the end converges in `C¹`
(`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart`, whose end coordinates
`(±s, t)` are `(s, t)` on an input). -/
private theorem exists_inputEndHypotheses_of_cylindrical (hω : ω.IsNondegenerate) {r : Puncture}
    (hr : r ≠ inf) {Hr : ℝ → M → ℝ}
    (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = Hr (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic Hr 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry Hr))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {s₀ : ℝ} (hs₀ : T₀ ≤ s₀) {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart r ζ) ∈ B)
    {Jr : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, s₀ < s → J (endChart r (s, t)) = Jr t (u (endChart r (s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jr t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {F : ℝ → V → ℝ} (hHF : ∀ t, ∀ y ∈ B, Hr t =ᶠ[𝓝 y] F t ∘ φ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F)) (hFper : Periodic F 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jr t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {Lr : ℝ≥0} (hL : LipschitzWith Lr (ω₀.timeDependentHamiltonianSuspension F))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (F t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow F hL 0 1) (x 0)) :
    ∃ ξ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧
      (∀ t, ξ t ∈ φ.target) ∧ (∀ᶠ s in atTop, ∀ t, u (endChart r (s, t)) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (u (endChart r (s, t))) - ξ t‖ +
        ‖fderiv ℝ (φ ∘ u ∘ endChart r) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  have h1 := endSign_eq_one hr
  obtain ⟨ξ, hξ, hper, -, -, ht, hsrc, hconv⟩ :=
    hω.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart (H := fun _ ↦ Hr)
      (H' := fun _ ↦ F) r hKH hH hHs isOpen_thricePuncturedSphereReal hu hfloer hE
      (hs₀.trans (le_max_left _ _))
      (fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ))
      hB (fun ζ hζ ↦ huB ζ ((le_max_left _ _).trans_lt hζ))
      (fun s t hs ↦ by rw [h1, one_mul]; exact hJ s t ((le_max_left _ _).trans_lt hs)) hJt φ hBφ
      hφ hHF hF hFper hJJ' hW hJ' hJ'per hBW hL hnd
  simp only [h1, one_mul] at hsrc hconv
  exact ⟨ξ, hξ, hper, ht, hsrc, hconv⟩

/-- The output end of a Floer solution on `S`, cylindrical and nondegenerate in a symplectic chart
`φ`, satisfies the end hypotheses of the energy identity at cap classes, read in the reflected end
coordinates `(s, t) ↦ φ_∞(-s, t)`: there is a smooth `1`-periodic loop `ξ` in the target of `φ` to
which the end converges in `C¹`. Reversing the height does not change the distance of the
derivative to that of a stationary cylinder (`TauCeti.norm_fderiv_comp_neg_fst_sub_snd_smulRight`).
-/
private theorem exists_outputEndHypotheses_of_cylindrical (hω : ω.IsNondegenerate)
    {Hr : ℝ → M → ℝ}
    (hKH : ∀ w x, T₀ ≤ inf.endSign * (inf.endCoord w).re →
      K w x = Hr (inf.endCoord w).im x • inf.endAngularForm w)
    (hH : Periodic Hr 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry Hr))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤)
    {s₀ : ℝ} (hs₀ : T₀ ≤ s₀) {B : Set M} (hB : IsCompact B)
    (huB : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart inf ζ) ∈ B)
    {Jr : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ : ∀ s t, s₀ < s → J (endChart inf (-s, t)) = Jr t (u (endChart inf (-s, t))))
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (Jr t y))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hBφ : B ⊆ φ.source)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    {F : ℝ → V → ℝ} (hHF : ∀ t, ∀ y ∈ B, Hr t =ᶠ[𝓝 y] F t ∘ φ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F)) (hFper : Periodic F 1)
    {J' : ℝ → V → AlmostComplexStructure V}
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (Jr t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    {Lr : ℝ≥0} (hL : LipschitzWith Lr (ω₀.timeDependentHamiltonianSuspension F))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (F t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω₀.timeDependentHamiltonianFlow F hL 0 1) (x 0)) :
    ∃ ξ : ℝ → V, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ ∧ Periodic ξ 1 ∧
      (∀ t, ξ t ∈ φ.target) ∧ (∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (u (endChart inf (-s, t))) - ξ t‖ +
        ‖fderiv ℝ (fun z : ℝ × ℝ ↦ φ (u (endChart inf (-z.1, z.2)))) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  obtain ⟨ξ, hξ, hper, -, -, ht, hsrc, hconv⟩ :=
    hω.exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart (H := fun _ ↦ Hr)
      (H' := fun _ ↦ F) inf hKH hH hHs isOpen_thricePuncturedSphereReal hu hfloer hE
      (hs₀.trans (le_max_left _ _))
      (fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ))
      hB (fun ζ hζ ↦ huB ζ ((le_max_left _ _).trans_lt hζ))
      (fun s t hs ↦ by
        rw [endSign_inf, neg_one_mul]; exact hJ s t ((le_max_left _ _).trans_lt hs))
      hJt φ hBφ hφ hHF hF hFper hJJ' hW hJ' hJ'per hBW hL hnd
  simp only [endSign_inf, neg_one_mul] at hsrc hconv
  refine ⟨ξ, hξ, hper, ht, hsrc, fun ε hε ↦ (hconv ε hε).mono fun s hs t ↦ ?_⟩
  -- Reversing the height does not change the distance of the derivative to that of a stationary
  -- cylinder.
  have h := norm_fderiv_comp_neg_fst_sub_snd_smulRight (u := φ ∘ u ∘ endChart inf)
    (z := (s, t)) (deriv ξ t)
  simp only [comp_apply] at h
  rw [h]
  exact hs t

end Ends

section CapClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace G M] [I.Boundaryless] [IsManifold I ⊤ M]
  [CompactSpace M] [T2Space M]
  {V₀ V₁ V : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V₀} {ω₁ : SymplecticForm V₁} {ωₒ : SymplecticForm V}
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {B : Puncture → ℝ} {L : ℝ}
  {u : ℝ × ℝ → M} {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
  {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

omit [I.Boundaryless] [T2Space M] in
/-- The energy density of a Floer solution of the capping family, for almost complex structures
tamed by `ω`, is integrable over `S` when the loops of the solution along the three ends converge
(`integrableOn_floerEnergyDensity_of_isComplexLinearMap`): the capped datum is `C¹` on `S × M` and
`(update H q 0)_r(t) dt` beyond the height `L` of each end `r`. -/
private theorem integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf_of_tendsto
    (hω : ω.IsNondegenerate) {q : Puncture} (hq : q ≠ inf) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {y₀ y₁ y : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t))) :
    IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H q)) H q L
        (Complex.equivRealProdCLM.symm z) x Complex.I) u) thricePuncturedSphereReal :=
  hω.integrableOn_floerEnergyDensity_of_isComplexLinearMap (H := update H q 0) (T₀ := L)
    (fun w x ↦ contMDiffAt_plumbedPerturbation_single_inf hq hH hHs hL (Or.inr w.property) x)
    (fun r w x hw ↦
      plumbedPerturbation_single_inf_eq_smul_endAngularForm hq (by linarith) r hw x)
    (forall_update_zero (P := fun f ↦ Periodic f 1) (fun _ ↦ rfl) hH q) (hu.of_le (by simp))
    (by simp_rw [eval₂_mfderiv_stdComplexLine ω]; exact hA)
    (ω.integrableOn_hamiltonianCurvature_plumbedPerturbation_single_inf hq hH hHs hL
      hu.continuousOn)
    (tendsto_intervalIntegral_endChart_puncture_rec hu.continuousOn
      (forall_update_zero (P := fun f ↦ Continuous (uncurry f)) continuous_const
        (fun r ↦ (hHs r).continuous) q) hγ₀ hγ₁ hγ) hJ hfloer

/-- **The energy identity of the capping family at `0` with nondegenerate ends.** Plumb the
negative plane with Hamiltonian `H_0` into the input end `0` of the pair of pants with
period-one `C¹` Hamiltonians `H`, on a compact manifold with a closed nondegenerate two-form `ω`,
along a neck of length `L > 4`. Let `u` be a smooth solution of the Floer equation
`(du - X_{K_L})^{0,1} = 0` on `S`, `C¹` at the capped puncture `0`, whose energy density and
symplectic area density are integrable over `S`, and whose loops along the input `1` and the
output converge to loops `γ₁` and `γ`. Suppose that, beyond a height `s₀ ≥ L`, these two ends are
cylindrical and nondegenerate in symplectic charts, as in
`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart`, with smooth Hamiltonians
`F₁` and `Fₒ` in the charts. Then for cap classes `κ₁` and `κ` of these loops the energy of `u`
is the capped action of the input `1` minus that of the output, plus the area of the class of `u`
relative to `κ₁`, `κ` and the constant cap class at `u(c_0)`, minus the integrated curvature,
as in `integral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_eq_action_sub_action`. -/
theorem integral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hu₀ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM Puncture.zero.endCenter))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
        (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₁ y : M} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {s₀ : ℝ} (hs₀ : L ≤ s₀)
    {Q₁ : Set M} (hQ₁ : IsCompact Q₁)
    (huQ₁ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .one ζ) ∈ Q₁)
    {Jq₁ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ₁ : ∀ s t, s₀ < s →
      J (endChart .one (s, t)) = Jq₁ t (u (endChart .one (s, t))))
    (hJt₁ : ∀ t, ∀ y ∈ Q₁, (hω.symplecticFormAt y).Tames (Jq₁ t y))
    (φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ (⊤ : ℕ∞)) (hQφ₁ : Q₁ ⊆ φ₁.source)
    (hφ₁ : ∀ y ∈ Q₁, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₁ (mvfderiv I φ₁ y v) (mvfderiv I φ₁ y w))
    {F₁ : ℝ → V₁ → ℝ} (hHF₁ : ∀ t, ∀ y ∈ Q₁, H .one t =ᶠ[𝓝 y] F₁ t ∘ φ₁)
    (hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F₁))
    (hFper₁ : Periodic F₁ 1) {J'₁ : ℝ → V₁ → AlmostComplexStructure V₁}
    (hJJ'₁ : ∀ t, ∀ y ∈ Q₁,
      IsComplexLinearMap (Jq₁ t y) (J'₁ t (φ₁ y)) (mvfderiv I φ₁ y).toLinearMap)
    {W₁ : Set (ℝ × V₁)} (hW₁ : IsOpen W₁)
    (hJ'₁ : ContDiffOn ℝ 2
      (fun p : ℝ × V₁ ↦ (J'₁ p.1 p.2).toLinearMap.toContinuousLinearMap) W₁)
    (hJ'per₁ : Periodic J'₁ 1) (hQW₁ : univ ×ˢ (φ₁ '' Q₁) ⊆ W₁)
    {ℓ₁ : ℝ≥0}
    (hℓ₁ : LipschitzWith ℓ₁ (ω₁.timeDependentHamiltonianSuspension F₁))
    (hnd₁ : ∀ x : ℝ → V₁, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₁.hamiltonianVectorField (F₁ t) (x t)) t) →
      (∀ t, x t ∈ φ₁ '' Q₁) →
      IsNondegenerateFixedPt 𝓘(ℝ, V₁) (ω₁.timeDependentHamiltonianFlow F₁ hℓ₁ 0 1) (x 0))
    {Qₒ : Set M} (hQₒ : IsCompact Qₒ)
    (huQₒ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart inf ζ) ∈ Qₒ)
    {Jqₒ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJₒ : ∀ s t, s₀ < s →
      J (endChart inf (-s, t)) = Jqₒ t (u (endChart inf (-s, t))))
    (hJtₒ : ∀ t, ∀ y ∈ Qₒ, (hω.symplecticFormAt y).Tames (Jqₒ t y))
    (φₒ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hQφₒ : Qₒ ⊆ φₒ.source)
    (hφₒ : ∀ y ∈ Qₒ, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ωₒ (mvfderiv I φₒ y v) (mvfderiv I φₒ y w))
    {Fₒ : ℝ → V → ℝ} (hHFₒ : ∀ t, ∀ y ∈ Qₒ, H .inf t =ᶠ[𝓝 y] Fₒ t ∘ φₒ)
    (hFₒ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Fₒ))
    (hFperₒ : Periodic Fₒ 1) {J'ₒ : ℝ → V → AlmostComplexStructure V}
    (hJJ'ₒ : ∀ t, ∀ y ∈ Qₒ,
      IsComplexLinearMap (Jqₒ t y) (J'ₒ t (φₒ y)) (mvfderiv I φₒ y).toLinearMap)
    {Wₒ : Set (ℝ × V)} (hWₒ : IsOpen Wₒ)
    (hJ'ₒ : ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J'ₒ p.1 p.2).toLinearMap.toContinuousLinearMap) Wₒ)
    (hJ'perₒ : Periodic J'ₒ 1) (hQWₒ : univ ×ˢ (φₒ '' Qₒ) ⊆ Wₒ)
    {ℓₒ : ℝ≥0}
    (hℓₒ : LipschitzWith ℓₒ (ωₒ.timeDependentHamiltonianSuspension Fₒ))
    (hndₒ : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ωₒ.hamiltonianVectorField (Fₒ t) (x t)) t) →
      (∀ t, x t ∈ φₒ '' Qₒ) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ωₒ.timeDependentHamiltonianFlow Fₒ hℓₒ 0 1) (x 0))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM Puncture.zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM Puncture.zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₁ : SphericalCapClass a c γ₁)
    (κ : SphericalCapClass a c γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn
            (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ)
            (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I)
              (u (Complex.equivRealProdCLM Puncture.zero.endCenter))).homotopyClass))
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
            (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hE' := hE.lintegral_lt_top.ne
  -- The other input and the output are cylindrical and nondegenerate beyond `s₀ ≥ L`, where the
  -- capped datum is `H_r(t) dt`.
  obtain ⟨ξ₁, hξ₁, hξp₁, hξΦ₁, hsrc₁, hconv₁⟩ :=
    exists_inputEndHypotheses_of_cylindrical hω (r := .one) (by decide) (Hr := H .one)
      (fun w x hw ↦ by
        simpa only [update_of_ne (show Puncture.one ≠ Puncture.zero by decide)] using
          plumbedPerturbation_single_inf_eq_smul_endAngularForm (Hb := H) (q := .zero) (by decide)
            (by linarith) .one hw x)
      (hH .one) (hHs .one) (hu.of_le (by simp)) hfloer hE' hs₀ hQ₁ huQ₁ hJ₁ hJt₁ φ₁ hQφ₁ hφ₁
      hHF₁ hF₁ hFper₁ hJJ'₁ hW₁ hJ'₁ hJ'per₁ hQW₁ hℓ₁ hnd₁
  obtain ⟨ξ, hξ, hξp, hξΦ, hsrc, hconv⟩ :=
    exists_outputEndHypotheses_of_cylindrical hω (Hr := H .inf)
      (fun w x hw ↦ by
        simpa only [update_of_ne (show Puncture.inf ≠ Puncture.zero by decide)] using
          plumbedPerturbation_single_inf_eq_smul_endAngularForm (Hb := H) (q := .zero) (by decide)
            (by linarith) .inf hw x)
      (hH .inf) (hHs .inf) (hu.of_le (by simp)) hfloer hE' hs₀ hQₒ huQₒ hJₒ hJtₒ φₒ hQφₒ hφₒ
      hHFₒ hFₒ hFperₒ hJJ'ₒ hWₒ hJ'ₒ hJ'perₒ hQWₒ hℓₒ hndₒ
  exact hω.integral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_eq_action_sub_action
    hH hHs hL hu hu₀ hE hA hγ₁ hγ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₁
      h₀₁ h₀ h₁ h κ₁ κ

/-- **The energy cutoff of the capping family at `0` with nondegenerate ends.** Under the
hypotheses of `integral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_of_cylindrical`,
without the integrability of the energy density, let the almost complex structures `J z` be tamed
by `ω`, and let `|H_r| ≤ B_r`. Then the energy of `u` over every region `Ω ⊆ S` is at most the
capped action of the input `1` minus that of the output, plus the area of the class of `u`
relative to `κ₁`, `κ` and the constant cap class at `u(c_0)`, plus `B₀ + ∑_r B_r`, whatever
the neck length `L > 4`. -/
theorem setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_le_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hu₀ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM Puncture.zero.endCenter))
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₁ y : M} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {s₀ : ℝ} (hs₀ : L ≤ s₀)
    {Q₁ : Set M} (hQ₁ : IsCompact Q₁)
    (huQ₁ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .one ζ) ∈ Q₁)
    {Jq₁ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ₁ : ∀ s t, s₀ < s →
      J (endChart .one (s, t)) = Jq₁ t (u (endChart .one (s, t))))
    (hJt₁ : ∀ t, ∀ y ∈ Q₁, (hω.symplecticFormAt y).Tames (Jq₁ t y))
    (φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ (⊤ : ℕ∞)) (hQφ₁ : Q₁ ⊆ φ₁.source)
    (hφ₁ : ∀ y ∈ Q₁, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₁ (mvfderiv I φ₁ y v) (mvfderiv I φ₁ y w))
    {F₁ : ℝ → V₁ → ℝ} (hHF₁ : ∀ t, ∀ y ∈ Q₁, H .one t =ᶠ[𝓝 y] F₁ t ∘ φ₁)
    (hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F₁))
    (hFper₁ : Periodic F₁ 1) {J'₁ : ℝ → V₁ → AlmostComplexStructure V₁}
    (hJJ'₁ : ∀ t, ∀ y ∈ Q₁,
      IsComplexLinearMap (Jq₁ t y) (J'₁ t (φ₁ y)) (mvfderiv I φ₁ y).toLinearMap)
    {W₁ : Set (ℝ × V₁)} (hW₁ : IsOpen W₁)
    (hJ'₁ : ContDiffOn ℝ 2
      (fun p : ℝ × V₁ ↦ (J'₁ p.1 p.2).toLinearMap.toContinuousLinearMap) W₁)
    (hJ'per₁ : Periodic J'₁ 1) (hQW₁ : univ ×ˢ (φ₁ '' Q₁) ⊆ W₁)
    {ℓ₁ : ℝ≥0}
    (hℓ₁ : LipschitzWith ℓ₁ (ω₁.timeDependentHamiltonianSuspension F₁))
    (hnd₁ : ∀ x : ℝ → V₁, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₁.hamiltonianVectorField (F₁ t) (x t)) t) →
      (∀ t, x t ∈ φ₁ '' Q₁) →
      IsNondegenerateFixedPt 𝓘(ℝ, V₁) (ω₁.timeDependentHamiltonianFlow F₁ hℓ₁ 0 1) (x 0))
    {Qₒ : Set M} (hQₒ : IsCompact Qₒ)
    (huQₒ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart inf ζ) ∈ Qₒ)
    {Jqₒ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJₒ : ∀ s t, s₀ < s →
      J (endChart inf (-s, t)) = Jqₒ t (u (endChart inf (-s, t))))
    (hJtₒ : ∀ t, ∀ y ∈ Qₒ, (hω.symplecticFormAt y).Tames (Jqₒ t y))
    (φₒ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hQφₒ : Qₒ ⊆ φₒ.source)
    (hφₒ : ∀ y ∈ Qₒ, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ωₒ (mvfderiv I φₒ y v) (mvfderiv I φₒ y w))
    {Fₒ : ℝ → V → ℝ} (hHFₒ : ∀ t, ∀ y ∈ Qₒ, H .inf t =ᶠ[𝓝 y] Fₒ t ∘ φₒ)
    (hFₒ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Fₒ))
    (hFperₒ : Periodic Fₒ 1) {J'ₒ : ℝ → V → AlmostComplexStructure V}
    (hJJ'ₒ : ∀ t, ∀ y ∈ Qₒ,
      IsComplexLinearMap (Jqₒ t y) (J'ₒ t (φₒ y)) (mvfderiv I φₒ y).toLinearMap)
    {Wₒ : Set (ℝ × V)} (hWₒ : IsOpen Wₒ)
    (hJ'ₒ : ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J'ₒ p.1 p.2).toLinearMap.toContinuousLinearMap) Wₒ)
    (hJ'perₒ : Periodic J'ₒ 1) (hQWₒ : univ ×ˢ (φₒ '' Qₒ) ⊆ Wₒ)
    {ℓₒ : ℝ≥0}
    (hℓₒ : LipschitzWith ℓₒ (ωₒ.timeDependentHamiltonianSuspension Fₒ))
    (hndₒ : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ωₒ.hamiltonianVectorField (Fₒ t) (x t)) t) →
      (∀ t, x t ∈ φₒ '' Qₒ) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ωₒ.timeDependentHamiltonianFlow Fₒ hℓₒ 0 1) (x 0))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM Puncture.zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM Puncture.zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₁ : SphericalCapClass a c γ₁)
    (κ : SphericalCapClass a c γ)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn
            (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ)
            (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I)
              (u (Complex.equivRealProdCLM Puncture.zero.endCenter))).homotopyClass))
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) + (B .zero + ∑ r, B r) := by
  -- The energy density is integrable: the loops of `u` along the capped end converge to the
  -- constant loop at `u(c_0)`.
  have hE' := (integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf_of_tendsto hω
    (q := .zero) (by decide) hH hHs hL hu hA hJ hfloer
    (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ₁ hγ).lintegral_lt_top.ne
  -- The other input and the output are cylindrical and nondegenerate beyond `s₀ ≥ L`, where the
  -- capped datum is `H_r(t) dt`.
  obtain ⟨ξ₁, hξ₁, hξp₁, hξΦ₁, hsrc₁, hconv₁⟩ :=
    exists_inputEndHypotheses_of_cylindrical hω (r := .one) (by decide) (Hr := H .one)
      (fun w x hw ↦ by
        simpa only [update_of_ne (show Puncture.one ≠ Puncture.zero by decide)] using
          plumbedPerturbation_single_inf_eq_smul_endAngularForm (Hb := H) (q := .zero) (by decide)
            (by linarith) .one hw x)
      (hH .one) (hHs .one) (hu.of_le (by simp)) hfloer hE' hs₀ hQ₁ huQ₁ hJ₁ hJt₁ φ₁ hQφ₁ hφ₁
      hHF₁ hF₁ hFper₁ hJJ'₁ hW₁ hJ'₁ hJ'per₁ hQW₁ hℓ₁ hnd₁
  obtain ⟨ξ, hξ, hξp, hξΦ, hsrc, hconv⟩ :=
    exists_outputEndHypotheses_of_cylindrical hω (Hr := H .inf)
      (fun w x hw ↦ by
        simpa only [update_of_ne (show Puncture.inf ≠ Puncture.zero by decide)] using
          plumbedPerturbation_single_inf_eq_smul_endAngularForm (Hb := H) (q := .zero) (by decide)
            (by linarith) .inf hw x)
      (hH .inf) (hHs .inf) (hu.of_le (by simp)) hfloer hE' hs₀ hQₒ huQₒ hJₒ hJtₒ φₒ hQφₒ hφₒ
      hHFₒ hFₒ hFperₒ hJJ'ₒ hWₒ hJ'ₒ hJ'perₒ hQWₒ hℓₒ hndₒ
  -- Along the capped end the loops of `u` converge in `C¹`, through a chart at `u(c_0)`, to
  -- the constant loop at `u(c_0)`.
  obtain ⟨Φc, hΦc, hsrcc, hconvc⟩ :=
    exists_partialDiffeomorph_eventually_forall_mem_and_norm_le (I := I) hu₀
  have e :=
   setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le_action_add_action_sub_action_add
    hω (q := .zero) (by decide) hH hHs hB hL hu hA
    (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ₁ hγ
    (Φ₀ := Φc) (ξ₀ := fun _ ↦ Φc (u (Complex.equivRealProdCLM Puncture.zero.endCenter)))
      contDiff_const (fun _ ↦ rfl) (fun _ ↦ Φc.map_source hΦc) hsrcc hconvc hξ₁ hξp₁ hξΦ₁ hsrc₁
      hconv₁ hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha ⟨_, isSmoothBasedCap_refl _⟩ hc₁ h₀₁ h₀ h₁ h
      (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I) _).homotopyClass) κ₁ κ hJ hfloer hΩ
  -- The constant cap of the capped end has area `0` and its Hamiltonian is `0`.
  rw [update_self, update_of_ne (show Puncture.one ≠ Puncture.zero by decide),
    SphericalCapClass.action_zero_mk_refl] at e
  linarith

/-- **The action bound of the capping family at `0` with nondegenerate ends.** Under the
hypotheses of
`setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_le_of_cylindrical`, the
capped action of the input `1` minus that of the output, plus the area of the class of `u`
relative to `κ₁`, `κ` and the constant cap class at `u(c_0)`, is at least
`-(B₀ + ∑_r B_r)`, whatever the neck length `L > 4`. This is the lower bound on the area
of the classes of the capping family between given capped orbits behind the support of its
counts. -/
theorem neg_add_sum_le_action_sub_action_plumbedPerturbation_single_inf_zero_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hu₀ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM Puncture.zero.endCenter))
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .zero)) H .zero L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₁ y : M} {γ₁ : Path y₁ y₁} {γ : Path y y}
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart .one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {s₀ : ℝ} (hs₀ : L ≤ s₀)
    {Q₁ : Set M} (hQ₁ : IsCompact Q₁)
    (huQ₁ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .one ζ) ∈ Q₁)
    {Jq₁ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ₁ : ∀ s t, s₀ < s →
      J (endChart .one (s, t)) = Jq₁ t (u (endChart .one (s, t))))
    (hJt₁ : ∀ t, ∀ y ∈ Q₁, (hω.symplecticFormAt y).Tames (Jq₁ t y))
    (φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ (⊤ : ℕ∞)) (hQφ₁ : Q₁ ⊆ φ₁.source)
    (hφ₁ : ∀ y ∈ Q₁, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₁ (mvfderiv I φ₁ y v) (mvfderiv I φ₁ y w))
    {F₁ : ℝ → V₁ → ℝ} (hHF₁ : ∀ t, ∀ y ∈ Q₁, H .one t =ᶠ[𝓝 y] F₁ t ∘ φ₁)
    (hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F₁))
    (hFper₁ : Periodic F₁ 1) {J'₁ : ℝ → V₁ → AlmostComplexStructure V₁}
    (hJJ'₁ : ∀ t, ∀ y ∈ Q₁,
      IsComplexLinearMap (Jq₁ t y) (J'₁ t (φ₁ y)) (mvfderiv I φ₁ y).toLinearMap)
    {W₁ : Set (ℝ × V₁)} (hW₁ : IsOpen W₁)
    (hJ'₁ : ContDiffOn ℝ 2
      (fun p : ℝ × V₁ ↦ (J'₁ p.1 p.2).toLinearMap.toContinuousLinearMap) W₁)
    (hJ'per₁ : Periodic J'₁ 1) (hQW₁ : univ ×ˢ (φ₁ '' Q₁) ⊆ W₁)
    {ℓ₁ : ℝ≥0}
    (hℓ₁ : LipschitzWith ℓ₁ (ω₁.timeDependentHamiltonianSuspension F₁))
    (hnd₁ : ∀ x : ℝ → V₁, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₁.hamiltonianVectorField (F₁ t) (x t)) t) →
      (∀ t, x t ∈ φ₁ '' Q₁) →
      IsNondegenerateFixedPt 𝓘(ℝ, V₁) (ω₁.timeDependentHamiltonianFlow F₁ hℓ₁ 0 1) (x 0))
    {Qₒ : Set M} (hQₒ : IsCompact Qₒ)
    (huQₒ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart inf ζ) ∈ Qₒ)
    {Jqₒ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJₒ : ∀ s t, s₀ < s →
      J (endChart inf (-s, t)) = Jqₒ t (u (endChart inf (-s, t))))
    (hJtₒ : ∀ t, ∀ y ∈ Qₒ, (hω.symplecticFormAt y).Tames (Jqₒ t y))
    (φₒ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hQφₒ : Qₒ ⊆ φₒ.source)
    (hφₒ : ∀ y ∈ Qₒ, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ωₒ (mvfderiv I φₒ y v) (mvfderiv I φₒ y w))
    {Fₒ : ℝ → V → ℝ} (hHFₒ : ∀ t, ∀ y ∈ Qₒ, H .inf t =ᶠ[𝓝 y] Fₒ t ∘ φₒ)
    (hFₒ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Fₒ))
    (hFperₒ : Periodic Fₒ 1) {J'ₒ : ℝ → V → AlmostComplexStructure V}
    (hJJ'ₒ : ∀ t, ∀ y ∈ Qₒ,
      IsComplexLinearMap (Jqₒ t y) (J'ₒ t (φₒ y)) (mvfderiv I φₒ y).toLinearMap)
    {Wₒ : Set (ℝ × V)} (hWₒ : IsOpen Wₒ)
    (hJ'ₒ : ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J'ₒ p.1 p.2).toLinearMap.toContinuousLinearMap) Wₒ)
    (hJ'perₒ : Periodic J'ₒ 1) (hQWₒ : univ ×ˢ (φₒ '' Qₒ) ⊆ Wₒ)
    {ℓₒ : ℝ≥0}
    (hℓₒ : LipschitzWith ℓₒ (ωₒ.timeDependentHamiltonianSuspension Fₒ))
    (hndₒ : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ωₒ.hamiltonianVectorField (Fₒ t) (x t)) t) →
      (∀ t, x t ∈ φₒ '' Qₒ) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ωₒ.timeDependentHamiltonianFlow Fₒ hℓₒ 0 1) (x 0))
    (ha₀ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM Puncture.zero.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM Puncture.zero.endCenter)) hσ hdσ b)
    (ha₁ : ∀ b, a (hurewiczIntHom M y₁ 1 b) = sphereIntegralHom y₁ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₁ : SphericalCapClass a c γ₁)
    (κ : SphericalCapClass a c γ) :
    -(B .zero + ∑ r, B r) ≤
      SphericalCapClass.action hσ hdσ ha₁ (H .one) hc₁ κ₁ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn
            (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ₁ hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu₀.continuousAt) hγ)
            (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I)
              (u (Complex.equivRealProdCLM Puncture.zero.endCenter))).homotopyClass))
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₁ hγ) κ₁)
          -ᵥ κ) := by
  have e := setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_zero_le_of_cylindrical
    hω hH hHs hB hL hu hu₀ hJ hfloer hA hγ₁ hγ hs₀ hQ₁ huQ₁ hJ₁ hJt₁ φ₁ hQφ₁ hφ₁
      hHF₁ hF₁ hFper₁ hJJ'₁ hW₁ hJ'₁ hJ'per₁ hQW₁ hℓ₁ hnd₁
      hQₒ huQₒ hJₒ hJtₒ φₒ hQφₒ hφₒ
      hHFₒ hFₒ hFperₒ hJJ'ₒ hWₒ hJ'ₒ hJ'perₒ hQWₒ hℓₒ hndₒ
      ha₀ ha₁ ha hc₁ h₀₁ h₀ h₁ h κ₁ κ (empty_subset _)
  rw [Measure.restrict_empty, integral_zero_measure] at e
  linarith

/-- **The energy identity of the capping family at `1` with nondegenerate ends.** Plumb the
negative plane with Hamiltonian `H_1` into the input end `1` of the pair of pants with
period-one `C¹` Hamiltonians `H`, on a compact manifold with a closed nondegenerate two-form `ω`,
along a neck of length `L > 4`. Let `u` be a smooth solution of the Floer equation
`(du - X_{K_L})^{0,1} = 0` on `S`, `C¹` at the capped puncture `1`, whose energy density and
symplectic area density are integrable over `S`, and whose loops along the input `0` and the
output converge to loops `γ₀` and `γ`. Suppose that, beyond a height `s₀ ≥ L`, these two ends are
cylindrical and nondegenerate in symplectic charts, as in
`exists_contDiff_eventually_norm_sub_add_norm_fderiv_sub_le_endChart`, with smooth Hamiltonians
`F₀` and `Fₒ` in the charts. Then for cap classes `κ₀` and `κ` of these loops the energy of `u`
is the capped action of the input `0` minus that of the output, plus the area of the class of `u`
relative to `κ₀`, `κ` and the constant cap class at `u(c_1)`, minus the integrated curvature,
as in `integral_floerEnergyDensity_plumbedPerturbation_single_inf_one_eq_action_sub_action`. -/
theorem integral_floerEnergyDensity_plumbedPerturbation_single_inf_one_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hu₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM Puncture.one.endCenter))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
        (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
        (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y : M} {γ₀ : Path y₀ y₀} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {s₀ : ℝ} (hs₀ : L ≤ s₀)
    {Q₀ : Set M} (hQ₀ : IsCompact Q₀)
    (huQ₀ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .zero ζ) ∈ Q₀)
    {Jq₀ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ₀ : ∀ s t, s₀ < s →
      J (endChart .zero (s, t)) = Jq₀ t (u (endChart .zero (s, t))))
    (hJt₀ : ∀ t, ∀ y ∈ Q₀, (hω.symplecticFormAt y).Tames (Jq₀ t y))
    (φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ (⊤ : ℕ∞)) (hQφ₀ : Q₀ ⊆ φ₀.source)
    (hφ₀ : ∀ y ∈ Q₀, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ₀ y v) (mvfderiv I φ₀ y w))
    {F₀ : ℝ → V₀ → ℝ} (hHF₀ : ∀ t, ∀ y ∈ Q₀, H .zero t =ᶠ[𝓝 y] F₀ t ∘ φ₀)
    (hF₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F₀))
    (hFper₀ : Periodic F₀ 1) {J'₀ : ℝ → V₀ → AlmostComplexStructure V₀}
    (hJJ'₀ : ∀ t, ∀ y ∈ Q₀,
      IsComplexLinearMap (Jq₀ t y) (J'₀ t (φ₀ y)) (mvfderiv I φ₀ y).toLinearMap)
    {W₀ : Set (ℝ × V₀)} (hW₀ : IsOpen W₀)
    (hJ'₀ : ContDiffOn ℝ 2
      (fun p : ℝ × V₀ ↦ (J'₀ p.1 p.2).toLinearMap.toContinuousLinearMap) W₀)
    (hJ'per₀ : Periodic J'₀ 1) (hQW₀ : univ ×ˢ (φ₀ '' Q₀) ⊆ W₀)
    {ℓ₀ : ℝ≥0}
    (hℓ₀ : LipschitzWith ℓ₀ (ω₀.timeDependentHamiltonianSuspension F₀))
    (hnd₀ : ∀ x : ℝ → V₀, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (F₀ t) (x t)) t) →
      (∀ t, x t ∈ φ₀ '' Q₀) →
      IsNondegenerateFixedPt 𝓘(ℝ, V₀) (ω₀.timeDependentHamiltonianFlow F₀ hℓ₀ 0 1) (x 0))
    {Qₒ : Set M} (hQₒ : IsCompact Qₒ)
    (huQₒ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart inf ζ) ∈ Qₒ)
    {Jqₒ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJₒ : ∀ s t, s₀ < s →
      J (endChart inf (-s, t)) = Jqₒ t (u (endChart inf (-s, t))))
    (hJtₒ : ∀ t, ∀ y ∈ Qₒ, (hω.symplecticFormAt y).Tames (Jqₒ t y))
    (φₒ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hQφₒ : Qₒ ⊆ φₒ.source)
    (hφₒ : ∀ y ∈ Qₒ, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ωₒ (mvfderiv I φₒ y v) (mvfderiv I φₒ y w))
    {Fₒ : ℝ → V → ℝ} (hHFₒ : ∀ t, ∀ y ∈ Qₒ, H .inf t =ᶠ[𝓝 y] Fₒ t ∘ φₒ)
    (hFₒ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Fₒ))
    (hFperₒ : Periodic Fₒ 1) {J'ₒ : ℝ → V → AlmostComplexStructure V}
    (hJJ'ₒ : ∀ t, ∀ y ∈ Qₒ,
      IsComplexLinearMap (Jqₒ t y) (J'ₒ t (φₒ y)) (mvfderiv I φₒ y).toLinearMap)
    {Wₒ : Set (ℝ × V)} (hWₒ : IsOpen Wₒ)
    (hJ'ₒ : ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J'ₒ p.1 p.2).toLinearMap.toContinuousLinearMap) Wₒ)
    (hJ'perₒ : Periodic J'ₒ 1) (hQWₒ : univ ×ˢ (φₒ '' Qₒ) ⊆ Wₒ)
    {ℓₒ : ℝ≥0}
    (hℓₒ : LipschitzWith ℓₒ (ωₒ.timeDependentHamiltonianSuspension Fₒ))
    (hndₒ : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ωₒ.hamiltonianVectorField (Fₒ t) (x t)) t) →
      (∀ t, x t ∈ φₒ '' Qₒ) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ωₒ.timeDependentHamiltonianFlow Fₒ hℓₒ 0 1) (x 0))
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM Puncture.one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM Puncture.one.endCenter)) hσ hdσ b)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ : SphericalCapClass a c γ) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z =
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀
            (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ)
            (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I)
              (u (Complex.equivRealProdCLM Puncture.one.endCenter))).homotopyClass))
          -ᵥ κ) -
        ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
            (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have hE' := hE.lintegral_lt_top.ne
  -- The other input and the output are cylindrical and nondegenerate beyond `s₀ ≥ L`, where the
  -- capped datum is `H_r(t) dt`.
  obtain ⟨ξ₀, hξ₀, hξp₀, hξΦ₀, hsrc₀, hconv₀⟩ :=
    exists_inputEndHypotheses_of_cylindrical hω (r := .zero) (by decide) (Hr := H .zero)
      (fun w x hw ↦ by
        simpa only [update_of_ne (show Puncture.zero ≠ Puncture.one by decide)] using
          plumbedPerturbation_single_inf_eq_smul_endAngularForm (Hb := H) (q := .one) (by decide)
            (by linarith) .zero hw x)
      (hH .zero) (hHs .zero) (hu.of_le (by simp)) hfloer hE' hs₀ hQ₀ huQ₀ hJ₀ hJt₀ φ₀ hQφ₀ hφ₀
      hHF₀ hF₀ hFper₀ hJJ'₀ hW₀ hJ'₀ hJ'per₀ hQW₀ hℓ₀ hnd₀
  obtain ⟨ξ, hξ, hξp, hξΦ, hsrc, hconv⟩ :=
    exists_outputEndHypotheses_of_cylindrical hω (Hr := H .inf)
      (fun w x hw ↦ by
        simpa only [update_of_ne (show Puncture.inf ≠ Puncture.one by decide)] using
          plumbedPerturbation_single_inf_eq_smul_endAngularForm (Hb := H) (q := .one) (by decide)
            (by linarith) .inf hw x)
      (hH .inf) (hHs .inf) (hu.of_le (by simp)) hfloer hE' hs₀ hQₒ huQₒ hJₒ hJtₒ φₒ hQφₒ hφₒ
      hHFₒ hFₒ hFperₒ hJJ'ₒ hWₒ hJ'ₒ hJ'perₒ hQWₒ hℓₒ hndₒ
  exact hω.integral_floerEnergyDensity_plumbedPerturbation_single_inf_one_eq_action_sub_action
    hH hHs hL hu hu₁ hE hA hγ₀ hγ hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ hξ hξp hξΦ hsrc hconv ha₁ ha₀ ha hc₀
      h₀₁ h₀ h₁ h κ₀ κ

/-- **The energy cutoff of the capping family at `1` with nondegenerate ends.** Under the
hypotheses of `integral_floerEnergyDensity_plumbedPerturbation_single_inf_one_of_cylindrical`,
without the integrability of the energy density, let the almost complex structures `J z` be tamed
by `ω`, and let `|H_r| ≤ B_r`. Then the energy of `u` over every region `Ω ⊆ S` is at most the
capped action of the input `0` minus that of the output, plus the area of the class of `u`
relative to `κ₀`, `κ` and the constant cap class at `u(c_1)`, plus `B₁ + ∑_r B_r`, whatever
the neck length `L > 4`. -/
theorem setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_one_le_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hu₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM Puncture.one.endCenter))
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y : M} {γ₀ : Path y₀ y₀} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {s₀ : ℝ} (hs₀ : L ≤ s₀)
    {Q₀ : Set M} (hQ₀ : IsCompact Q₀)
    (huQ₀ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .zero ζ) ∈ Q₀)
    {Jq₀ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ₀ : ∀ s t, s₀ < s →
      J (endChart .zero (s, t)) = Jq₀ t (u (endChart .zero (s, t))))
    (hJt₀ : ∀ t, ∀ y ∈ Q₀, (hω.symplecticFormAt y).Tames (Jq₀ t y))
    (φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ (⊤ : ℕ∞)) (hQφ₀ : Q₀ ⊆ φ₀.source)
    (hφ₀ : ∀ y ∈ Q₀, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ₀ y v) (mvfderiv I φ₀ y w))
    {F₀ : ℝ → V₀ → ℝ} (hHF₀ : ∀ t, ∀ y ∈ Q₀, H .zero t =ᶠ[𝓝 y] F₀ t ∘ φ₀)
    (hF₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F₀))
    (hFper₀ : Periodic F₀ 1) {J'₀ : ℝ → V₀ → AlmostComplexStructure V₀}
    (hJJ'₀ : ∀ t, ∀ y ∈ Q₀,
      IsComplexLinearMap (Jq₀ t y) (J'₀ t (φ₀ y)) (mvfderiv I φ₀ y).toLinearMap)
    {W₀ : Set (ℝ × V₀)} (hW₀ : IsOpen W₀)
    (hJ'₀ : ContDiffOn ℝ 2
      (fun p : ℝ × V₀ ↦ (J'₀ p.1 p.2).toLinearMap.toContinuousLinearMap) W₀)
    (hJ'per₀ : Periodic J'₀ 1) (hQW₀ : univ ×ˢ (φ₀ '' Q₀) ⊆ W₀)
    {ℓ₀ : ℝ≥0}
    (hℓ₀ : LipschitzWith ℓ₀ (ω₀.timeDependentHamiltonianSuspension F₀))
    (hnd₀ : ∀ x : ℝ → V₀, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (F₀ t) (x t)) t) →
      (∀ t, x t ∈ φ₀ '' Q₀) →
      IsNondegenerateFixedPt 𝓘(ℝ, V₀) (ω₀.timeDependentHamiltonianFlow F₀ hℓ₀ 0 1) (x 0))
    {Qₒ : Set M} (hQₒ : IsCompact Qₒ)
    (huQₒ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart inf ζ) ∈ Qₒ)
    {Jqₒ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJₒ : ∀ s t, s₀ < s →
      J (endChart inf (-s, t)) = Jqₒ t (u (endChart inf (-s, t))))
    (hJtₒ : ∀ t, ∀ y ∈ Qₒ, (hω.symplecticFormAt y).Tames (Jqₒ t y))
    (φₒ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hQφₒ : Qₒ ⊆ φₒ.source)
    (hφₒ : ∀ y ∈ Qₒ, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ωₒ (mvfderiv I φₒ y v) (mvfderiv I φₒ y w))
    {Fₒ : ℝ → V → ℝ} (hHFₒ : ∀ t, ∀ y ∈ Qₒ, H .inf t =ᶠ[𝓝 y] Fₒ t ∘ φₒ)
    (hFₒ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Fₒ))
    (hFperₒ : Periodic Fₒ 1) {J'ₒ : ℝ → V → AlmostComplexStructure V}
    (hJJ'ₒ : ∀ t, ∀ y ∈ Qₒ,
      IsComplexLinearMap (Jqₒ t y) (J'ₒ t (φₒ y)) (mvfderiv I φₒ y).toLinearMap)
    {Wₒ : Set (ℝ × V)} (hWₒ : IsOpen Wₒ)
    (hJ'ₒ : ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J'ₒ p.1 p.2).toLinearMap.toContinuousLinearMap) Wₒ)
    (hJ'perₒ : Periodic J'ₒ 1) (hQWₒ : univ ×ˢ (φₒ '' Qₒ) ⊆ Wₒ)
    {ℓₒ : ℝ≥0}
    (hℓₒ : LipschitzWith ℓₒ (ωₒ.timeDependentHamiltonianSuspension Fₒ))
    (hndₒ : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ωₒ.hamiltonianVectorField (Fₒ t) (x t)) t) →
      (∀ t, x t ∈ φₒ '' Qₒ) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ωₒ.timeDependentHamiltonianFlow Fₒ hℓₒ 0 1) (x 0))
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM Puncture.one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM Puncture.one.endCenter)) hσ hdσ b)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ : SphericalCapClass a c γ)
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ⊆ thricePuncturedSphereReal) :
    ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
          (Complex.equivRealProdCLM.symm z) x Complex.I) u z ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀
            (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ)
            (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I)
              (u (Complex.equivRealProdCLM Puncture.one.endCenter))).homotopyClass))
          -ᵥ κ) + (B .one + ∑ r, B r) := by
  -- The energy density is integrable: the loops of `u` along the capped end converge to the
  -- constant loop at `u(c_1)`.
  have hE' := (integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf_of_tendsto hω
    (q := .one) (by decide) hH hHs hL hu hA hJ hfloer
    hγ₀ (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ).lintegral_lt_top.ne
  -- The other input and the output are cylindrical and nondegenerate beyond `s₀ ≥ L`, where the
  -- capped datum is `H_r(t) dt`.
  obtain ⟨ξ₀, hξ₀, hξp₀, hξΦ₀, hsrc₀, hconv₀⟩ :=
    exists_inputEndHypotheses_of_cylindrical hω (r := .zero) (by decide) (Hr := H .zero)
      (fun w x hw ↦ by
        simpa only [update_of_ne (show Puncture.zero ≠ Puncture.one by decide)] using
          plumbedPerturbation_single_inf_eq_smul_endAngularForm (Hb := H) (q := .one) (by decide)
            (by linarith) .zero hw x)
      (hH .zero) (hHs .zero) (hu.of_le (by simp)) hfloer hE' hs₀ hQ₀ huQ₀ hJ₀ hJt₀ φ₀ hQφ₀ hφ₀
      hHF₀ hF₀ hFper₀ hJJ'₀ hW₀ hJ'₀ hJ'per₀ hQW₀ hℓ₀ hnd₀
  obtain ⟨ξ, hξ, hξp, hξΦ, hsrc, hconv⟩ :=
    exists_outputEndHypotheses_of_cylindrical hω (Hr := H .inf)
      (fun w x hw ↦ by
        simpa only [update_of_ne (show Puncture.inf ≠ Puncture.one by decide)] using
          plumbedPerturbation_single_inf_eq_smul_endAngularForm (Hb := H) (q := .one) (by decide)
            (by linarith) .inf hw x)
      (hH .inf) (hHs .inf) (hu.of_le (by simp)) hfloer hE' hs₀ hQₒ huQₒ hJₒ hJtₒ φₒ hQφₒ hφₒ
      hHFₒ hFₒ hFperₒ hJJ'ₒ hWₒ hJ'ₒ hJ'perₒ hQWₒ hℓₒ hndₒ
  -- Along the capped end the loops of `u` converge in `C¹`, through a chart at `u(c_1)`, to
  -- the constant loop at `u(c_1)`.
  obtain ⟨Φc, hΦc, hsrcc, hconvc⟩ :=
    exists_partialDiffeomorph_eventually_forall_mem_and_norm_le (I := I) hu₁
  have e :=
   setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le_action_add_action_sub_action_add
    hω (q := .one) (by decide) hH hHs hB hL hu hA
    hγ₀ (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ
    hξ₀ hξp₀ hξΦ₀ hsrc₀ hconv₀ (Φ₁ := Φc)
      (ξ₁ := fun _ ↦ Φc (u (Complex.equivRealProdCLM Puncture.one.endCenter)))
      contDiff_const (fun _ ↦ rfl)
      (fun _ ↦ Φc.map_source hΦc) hsrcc hconvc hξ hξp hξΦ hsrc hconv ha₀ ha₁ ha hc₀
      ⟨_, isSmoothBasedCap_refl _⟩ h₀₁ h₀ h₁ h κ₀
      (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I) _).homotopyClass) κ hJ hfloer hΩ
  -- The constant cap of the capped end has area `0` and its Hamiltonian is `0`.
  rw [update_self, update_of_ne (show Puncture.zero ≠ Puncture.one by decide),
    SphericalCapClass.action_zero_mk_refl] at e
  linarith

/-- **The action bound of the capping family at `1` with nondegenerate ends.** Under the
hypotheses of
`setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_one_le_of_cylindrical`, the
capped action of the input `0` minus that of the output, plus the area of the class of `u`
relative to `κ₀`, `κ` and the constant cap class at `u(c_1)`, is at least
`-(B₁ + ∑_r B_r)`, whatever the neck length `L > 4`. This is the lower bound on the area
of the classes of the capping family between given capped orbits behind the support of its
counts. -/
theorem neg_add_sum_le_action_sub_action_plumbedPerturbation_single_inf_one_of_cylindrical
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)))
    (hB : ∀ r t x, |H r t x| ≤ B r) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u thricePuncturedSphereReal)
    (hu₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u (Complex.equivRealProdCLM Puncture.one.endCenter))
    (hJ : ∀ z ∈ thricePuncturedSphereReal, (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
            (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (H .one)) H .one L
            (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      thricePuncturedSphereReal)
    {y₀ y : M} {γ₀ : Path y₀ y₀} {γ : Path y y}
    (hγ₀ : ∀ t : unitInterval, Tendsto (u ∘ endChart .zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {s₀ : ℝ} (hs₀ : L ≤ s₀)
    {Q₀ : Set M} (hQ₀ : IsCompact Q₀)
    (huQ₀ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart .zero ζ) ∈ Q₀)
    {Jq₀ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJ₀ : ∀ s t, s₀ < s →
      J (endChart .zero (s, t)) = Jq₀ t (u (endChart .zero (s, t))))
    (hJt₀ : ∀ t, ∀ y ∈ Q₀, (hω.symplecticFormAt y).Tames (Jq₀ t y))
    (φ₀ : PartialDiffeomorph I 𝓘(ℝ, V₀) M V₀ (⊤ : ℕ∞)) (hQφ₀ : Q₀ ⊆ φ₀.source)
    (hφ₀ : ∀ y ∈ Q₀, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ₀ y v) (mvfderiv I φ₀ y w))
    {F₀ : ℝ → V₀ → ℝ} (hHF₀ : ∀ t, ∀ y ∈ Q₀, H .zero t =ᶠ[𝓝 y] F₀ t ∘ φ₀)
    (hF₀ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry F₀))
    (hFper₀ : Periodic F₀ 1) {J'₀ : ℝ → V₀ → AlmostComplexStructure V₀}
    (hJJ'₀ : ∀ t, ∀ y ∈ Q₀,
      IsComplexLinearMap (Jq₀ t y) (J'₀ t (φ₀ y)) (mvfderiv I φ₀ y).toLinearMap)
    {W₀ : Set (ℝ × V₀)} (hW₀ : IsOpen W₀)
    (hJ'₀ : ContDiffOn ℝ 2
      (fun p : ℝ × V₀ ↦ (J'₀ p.1 p.2).toLinearMap.toContinuousLinearMap) W₀)
    (hJ'per₀ : Periodic J'₀ 1) (hQW₀ : univ ×ˢ (φ₀ '' Q₀) ⊆ W₀)
    {ℓ₀ : ℝ≥0}
    (hℓ₀ : LipschitzWith ℓ₀ (ω₀.timeDependentHamiltonianSuspension F₀))
    (hnd₀ : ∀ x : ℝ → V₀, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (F₀ t) (x t)) t) →
      (∀ t, x t ∈ φ₀ '' Q₀) →
      IsNondegenerateFixedPt 𝓘(ℝ, V₀) (ω₀.timeDependentHamiltonianFlow F₀ hℓ₀ 0 1) (x 0))
    {Qₒ : Set M} (hQₒ : IsCompact Qₒ)
    (huQₒ : ∀ ζ : ℝ × ℝ, s₀ < ζ.1 → u (positiveEndChart inf ζ) ∈ Qₒ)
    {Jqₒ : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    (hJₒ : ∀ s t, s₀ < s →
      J (endChart inf (-s, t)) = Jqₒ t (u (endChart inf (-s, t))))
    (hJtₒ : ∀ t, ∀ y ∈ Qₒ, (hω.symplecticFormAt y).Tames (Jqₒ t y))
    (φₒ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hQφₒ : Qₒ ⊆ φₒ.source)
    (hφₒ : ∀ y ∈ Qₒ, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ωₒ (mvfderiv I φₒ y v) (mvfderiv I φₒ y w))
    {Fₒ : ℝ → V → ℝ} (hHFₒ : ∀ t, ∀ y ∈ Qₒ, H .inf t =ᶠ[𝓝 y] Fₒ t ∘ φₒ)
    (hFₒ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry Fₒ))
    (hFperₒ : Periodic Fₒ 1) {J'ₒ : ℝ → V → AlmostComplexStructure V}
    (hJJ'ₒ : ∀ t, ∀ y ∈ Qₒ,
      IsComplexLinearMap (Jqₒ t y) (J'ₒ t (φₒ y)) (mvfderiv I φₒ y).toLinearMap)
    {Wₒ : Set (ℝ × V)} (hWₒ : IsOpen Wₒ)
    (hJ'ₒ : ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J'ₒ p.1 p.2).toLinearMap.toContinuousLinearMap) Wₒ)
    (hJ'perₒ : Periodic J'ₒ 1) (hQWₒ : univ ×ˢ (φₒ '' Qₒ) ⊆ Wₒ)
    {ℓₒ : ℝ≥0}
    (hℓₒ : LipschitzWith ℓₒ (ωₒ.timeDependentHamiltonianSuspension Fₒ))
    (hndₒ : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ωₒ.hamiltonianVectorField (Fₒ t) (x t)) t) →
      (∀ t, x t ∈ φₒ '' Qₒ) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ωₒ.timeDependentHamiltonianFlow Fₒ hℓₒ 0 1) (x 0))
    (ha₁ : ∀ b, a (hurewiczIntHom M (u (Complex.equivRealProdCLM Puncture.one.endCenter)) 1 b) =
      sphereIntegralHom (u (Complex.equivRealProdCLM Puncture.one.endCenter)) hσ hdσ b)
    (ha₀ : ∀ b, a (hurewiczIntHom M y₀ 1 b) = sphereIntegralHom y₀ hσ hdσ b)
    (ha : ∀ b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ hdσ b)
    (hc₀ : ∃ v, IsSmoothBasedCap I γ₀ v)
    (h₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop hu.continuousOn (q := .zero)
      (by decide)).collaredTrans (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide))) v)
    (h₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .zero) (by decide)) v)
    (h₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn (q := .one) (by decide)) v)
    (h : ∃ v, IsSmoothBasedCap I γ v) (κ₀ : SphericalCapClass a c γ₀)
    (κ : SphericalCapClass a c γ) :
    -(B .one + ∑ r, B r) ≤
      SphericalCapClass.action hσ hdσ ha₀ (H .zero) hc₀ κ₀ -
        SphericalCapClass.action hσ hdσ ha (H .inf) h κ +
        PeriodGroup.area _ _
          (SphericalCapClass.pantsGlue (pairOfPantsHom hu.continuousOn hγ₀
            (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide) hγ₀ hγ) κ₀)
          (SphericalCapClass.transport (pairOfPantsSeam hu.continuousOn (by decide)
            (tendsto_comp_endChart_of_continuousAt hu₁.continuousAt) hγ)
            (SphericalCapClass.mk a c (isSmoothBasedCap_refl (I := I)
              (u (Complex.equivRealProdCLM Puncture.one.endCenter))).homotopyClass))
          -ᵥ κ) := by
  have e := setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_one_le_of_cylindrical
    hω hH hHs hB hL hu hu₁ hJ hfloer hA hγ₀ hγ hs₀ hQ₀ huQ₀ hJ₀ hJt₀ φ₀ hQφ₀ hφ₀
      hHF₀ hF₀ hFper₀ hJJ'₀ hW₀ hJ'₀ hJ'per₀ hQW₀ hℓ₀ hnd₀
      hQₒ huQₒ hJₒ hJtₒ φₒ hQφₒ hφₒ
      hHFₒ hFₒ hFperₒ hJJ'ₒ hWₒ hJ'ₒ hJ'perₒ hQWₒ hℓₒ hndₒ
      ha₁ ha₀ ha hc₀ h₀₁ h₀ h₁ h κ₀ κ (empty_subset _)
  rw [Measure.restrict_empty, integral_zero_measure] at e
  linarith

end CapClass

end TauCeti.SmoothTwoForm.IsNondegenerate

end
