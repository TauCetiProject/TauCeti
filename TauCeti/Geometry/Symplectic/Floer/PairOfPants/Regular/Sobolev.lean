/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Sobolev.Conformal.Decay
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling.Sobolev
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CylindricalEnd
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Decay
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity

/-!
# Floer pairs of pants from Sobolev perturbations

Let `v` be a Floer pair of pants in a symplectic vector space `(V, ω)`: a solution of the Floer
equation `(du - X_K)^{0,1} = 0` on `S = ℂ ∖ {0, 1}` with values in a compact set `B`, finite energy,
and prescribed actions at the ends (`TauCeti.SymplecticForm.floerPairsOfPants`). This file
shows that for `ξ ∈ W^{1,p}_0(S, V)`, `2 < p < ∞`, for the cylindrical metric on `S`, the map
`v + ξ`, if it takes values in `B`, is a Floer pair of pants with the same actions at the ends
exactly when it solves the Floer equation in the weak sense
(`TauCeti.SymplecticForm.exists_add_continuousValue_mem_floerPairsOfPants_iff`). So near `v` the
Floer pairs of pants are the zeros of a map between Banach spaces.

A weak solution is smooth, by elliptic regularity. What has to be shown is that `v + ξ` has finite
energy and the right actions at the ends, which is not immediate since `p ≠ 2`.

* The section `ξ` tends to zero along the ends
  (`TauCeti.Floer.tendstoUniformly_continuousValue_comp_positiveEndChart`), so the loops of `v + ξ`
  have the same limits as those of `v`.
* In an end chart, the derivative of `ξ` lies in `Lᵖ` of the half-strip
  (`TauCeti.Floer.memLp_fderiv_comp_positiveEndChart`), and that of `v` is bounded. So the
  derivative of `v + ξ` is bounded far out
  (`TauCeti.SymplecticForm.exists_forall_norm_fderiv_le_of_memLp_fderiv_sub`), and the actions of
  its loops have the same limits as those of `v`.
* A solution whose actions converge at the ends has finite energy
  (`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_ne_top_of_tendsto_hamiltonianAction`): its
  energy over an end is a difference of actions.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix B.4.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the equivalence of finite energy and convergence at the ends.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal NNReal Manifold

namespace TauCeti

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
/-- The derivative of a Floer solution `v + ξ`, with values in `B`, is bounded far out on an end `r`
if that of `v` is, for `ξ` of class `C¹` on `S` with orthonormal jet in `Lᵖ`, `2 < p < ∞`. -/
private theorem exists_forall_norm_fderiv_comp_positiveEndChart_le (hp : 2 < p) (hpt : p ≠ ∞)
    {r : Puncture} (hKH : ∀ w x, T₀ ≤ r.endSign * (r.endCoord w).re →
      K w x = H r (r.endCoord w).im x • r.endAngularForm w)
    (hH : Periodic (H r) 1) (hHs : ContDiff ℝ 2 (uncurry (H r))) (hB : IsCompact B)
    {Je : ℝ → V → AlmostComplexStructure V} (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJe : ContDiff ℝ 2 (fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je ζ.2)
    {v ξ : ℝ × ℝ → V} (hv : ContDiffOn ℝ 1 v thricePuncturedSphereReal) {b C : ℝ}
    (hvb : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ (v ∘ positiveEndChart r) ζ‖ ≤ C)
    (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal)
    (hj : MemLp (orthonormalJet cylindricalWeight ξ) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (v + ξ) thricePuncturedSphereReal)
    (huB : MapsTo (v + ξ) thricePuncturedSphereReal B)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z ((v + ξ) z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (v + ξ) z :
            ℝ × ℝ →ₗ[ℝ] V)) :
    ∃ b C, ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ ((v + ξ) ∘ positiveEndChart r) ζ‖ ≤ C := by
  have hHd (t : ℝ) : Differentiable ℝ (H r t) :=
    (hHs.differentiable two_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  set b₀ := max (max T₀ 0) b
  have hb₀ {ζ : ℝ × ℝ} (hζ : ζ ∈ Ioi b₀ ×ˢ (univ : Set ℝ)) : T₀ ≤ ζ.1 ∧ 0 < ζ.1 ∧ b ≤ ζ.1 := by
    have h : b₀ < ζ.1 := hζ.1
    simp only [b₀, max_lt_iff] at h
    exact ⟨h.1.1.le, h.1.2, h.2.le⟩
  have hmaps : MapsTo (positiveEndChart r) (Ioi b₀ ×ˢ univ) thricePuncturedSphereReal :=
    fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal (hb₀ hζ).2.1
  have hφ {n : WithTop ℕ∞} := (contDiff_positiveEndChart r n).contDiffOn (s := Ioi b₀ ×ˢ univ)
  have hA : IsOpen (Ioi b₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hper (f : ℝ × ℝ → V) (s : ℝ) : Periodic (fun t ↦ (f ∘ positiveEndChart r) (s, t)) 1 :=
    fun t ↦ by simp only [comp_apply, positiveEndChart_add_one]
  have hvφ := hv.comp hφ hmaps
  -- `∂_s (u ∘ φ'_r) - ∂_s (v ∘ φ'_r) = ∂_s (ξ ∘ φ'_r)` lies in `Lᵖ`.
  have hmem := (((ContinuousLinearMap.apply ℝ V ((1, 0) : ℝ × ℝ)).comp_memLp'
    (memLp_fderiv_comp_positiveEndChart (zero_lt_two.trans hp).ne' hpt hξ hj r)).mono_measure
      (Measure.restrict_mono (prod_mono (Ioi_subset_Ioi ((le_max_right T₀ 0).trans
        (le_max_left _ b))) subset_rfl) le_rfl))
  have hsub : MemLp (fun ζ ↦ fderiv ℝ ((v + ξ) ∘ positiveEndChart r) ζ (1, 0) -
      fderiv ℝ (v ∘ positiveEndChart r) ζ (1, 0)) p (stripMeasure.restrict (Ioi b₀ ×ˢ univ)) := by
    refine hmem.ae_eq ((ae_restrict_iff' hA.measurableSet).2 (.of_forall fun ζ hζ ↦ ?_))
    have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
        DifferentiableAt ℝ (f ∘ positiveEndChart r) ζ :=
      ((hf.comp hφ hmaps).differentiableOn one_ne_zero).differentiableAt (hA.mem_nhds hζ)
    simp only [comp_apply, ContinuousLinearMap.apply_apply, Pi.add_comp]
    rw [fderiv_add (hd hv) (hd hξ), add_apply, add_sub_cancel_left]
  obtain ⟨C', hC'⟩ := exists_forall_norm_fderiv_le_of_memLp_fderiv_sub (ω := ω) hp.le hpt
    (contDiff_uncurry_positiveEndHamiltonian hHs) hJe
    (periodic_of_forall_positiveEndChart_eq r hJeq) hB hJet isOpen_Ioi
    (hu.comp hφ hmaps) (fun s _ ↦ hper _ s) (huB.comp hmaps)
    (fun ζ hζ ↦ by
      rw [← hJeq ζ (hb₀ hζ).1]
      exact isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart hKH hH hHd (hb₀ hζ).1
        ((hu.differentiableOn (by simp)).differentiableAt
          (isOpen_thricePuncturedSphereReal.mem_nhds (hmaps hζ))) (hfloer _ (hmaps hζ)))
    (g := fun ζ ↦ fderiv ℝ (v ∘ positiveEndChart r) ζ (1, 0))
    ((hvφ.continuousOn_fderiv_of_isOpen hA le_rfl).clm_apply continuousOn_const)
    (fun s _ t ↦ congrArg (fun A : ℝ × ℝ →L[ℝ] V ↦ A (1, 0))
      (fderiv_add_snd_of_periodic_snd (fun s ↦ hper v s) s t))
    (fun ζ hζ ↦ (ContinuousLinearMap.unit_le_opNorm _ (1, 0) (by simp)).trans (hvb ζ (hb₀ hζ).2.2))
    hsub
  refine ⟨b₀ + 1, C', fun ζ hζ ↦ hC' ζ.1 ζ.2 fun s hs ↦ ?_⟩
  exact lt_of_le_of_lt (by linarith) hs.1

/-- Let the loops of `v` along an end `r` converge uniformly and their actions converge to `a`, and
let `ξ` tend to zero along the end. If the derivatives of `v` and `v + ξ` are bounded far out, then
the actions of the loops of `v + ξ` converge to `a` as well. -/
private theorem tendsto_hamiltonianAction_add_comp_positiveEndChart {r : Puncture}
    (hHc : Continuous (uncurry (H r))) {v ξ : ℝ × ℝ → V}
    (hv : ContDiffOn ℝ 1 v thricePuncturedSphereReal)
    (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal) {b C b' C' : ℝ}
    (hvb : ∀ ζ : ℝ × ℝ, b ≤ ζ.1 → ‖fderiv ℝ (v ∘ positiveEndChart r) ζ‖ ≤ C)
    (hub : ∀ ζ : ℝ × ℝ, b' ≤ ζ.1 → ‖fderiv ℝ ((v + ξ) ∘ positiveEndChart r) ζ‖ ≤ C')
    {y : ℝ → V} (hvy : TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) y atTop)
    (hξ0 : TendstoUniformly (fun s t ↦ (ξ ∘ positiveEndChart r) (s, t)) (0 : ℝ → V) atTop) {a : ℝ}
    (ha : Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ (v ∘ positiveEndChart r) (s, t))) atTop (𝓝 a)) :
    Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ ((v + ξ) ∘ positiveEndChart r) (s, t))) atTop (𝓝 a) := by
  have hA : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hφ {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
      ContDiffOn ℝ 1 (f ∘ positiveEndChart r) (Ioi 0 ×ˢ univ) :=
    hf.comp (contDiff_positiveEndChart r 1).contDiffOn
      fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ.1
  -- The loops far out are `C¹`, closed, and of bounded speed.
  have hloop {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) {s : ℝ}
      (hs : 0 < s) (t : ℝ) : DifferentiableAt ℝ (f ∘ positiveEndChart r) (s, t) :=
    ((hφ hf).differentiableOn one_ne_zero).differentiableAt (hA.mem_nhds ⟨hs, mem_univ t⟩)
  have hloop' {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
      ∀ᶠ s in atTop, ContinuousOn (deriv fun t ↦ (f ∘ positiveEndChart r) (s, t)) (Icc 0 1) :=
    (eventually_gt_atTop 0).mono fun s hs ↦
      (hφ hf).continuousOn_deriv_slice_right hA fun t _ ↦ ⟨hs, mem_univ t⟩
  have hper (f : ℝ × ℝ → V) (s : ℝ) :
      (f ∘ positiveEndChart r) (s, 1) = (f ∘ positiveEndChart r) (s, 0) := by
    simpa using congrArg f (positiveEndChart_add_one r s 0)
  have h := ω.tendsto_hamiltonianAction_sub_hamiltonianAction (H := positiveEndHamiltonian H r)
    (contDiff_uncurry_positiveEndHamiltonian (contDiff_zero.2 hHc)).continuous (L := max C C')
    (x := fun s t ↦ ((v + ξ) ∘ positiveEndChart r) (s, t))
    (y := fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (x₀ := y)
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦
      (hasDerivAt_slice_right (hloop (hv.add hξ) hs t)).differentiableAt)
    ((eventually_gt_atTop 0).mono fun s hs t _ ↦
      (hasDerivAt_slice_right (hloop hv hs t)).differentiableAt)
    (hloop' (hv.add hξ)) (hloop' hv) (.of_forall (hper _)) (.of_forall (hper _))
    (by
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop b'] with s hs hsb t _
      exact (norm_deriv_slice_right_le (hloop (hv.add hξ) hs t)).trans
        ((hub (s, t) hsb).trans (le_max_right _ _)))
    (by
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop b] with s hs hsb t _
      exact (norm_deriv_slice_right_le (hloop hv hs t)).trans
        ((hvb (s, t) hsb).trans (le_max_left _ _)))
    (by simpa only [add_zero, Pi.add_def, comp_def] using (hvy.add hξ0).tendstoUniformlyOn)
    hvy.tendstoUniformlyOn
  simpa using h.add ha

section FloerPairsOfPants

variable (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))

include hKH hH hB hJeq hL hnd hKs hKt hJ hJt

omit [Fact (1 ≤ p)] in
/-- Let `v` be a Floer pair of pants with values in `B` and actions `a_r` at the ends, and let
`v + ξ` be a smooth Floer solution on `S` with values in `B`. If the orthonormal jet of the `C¹` map
`ξ` lies in `Lᵖ`, `2 < p < ∞`, and `ξ` tends to zero along the end `r`, then the actions of the
loops of `v + ξ` along `r` converge to `a_r`. -/
private theorem tendsto_hamiltonianAction_add_of_mem_floerPairsOfPants (hp : 2 < p) (hpt : p ≠ ∞)
    {E : ℝ} {a : Puncture → ℝ} {v ξ : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal)
    (hj : MemLp (orthonormalJet cylindricalWeight ξ) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (v + ξ) thricePuncturedSphereReal)
    (huB : MapsTo (v + ξ) thricePuncturedSphereReal B)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z ((v + ξ) z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) (v + ξ) z :
            ℝ × ℝ →ₗ[ℝ] V)) (r : Puncture)
    (hξ0 : TendstoUniformly (fun s t ↦ (ξ ∘ positiveEndChart r) (s, t)) (0 : ℝ → V) atTop) :
    Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ ((v + ξ) ∘ positiveEndChart r) (s, t))) atTop (𝓝 (a r)) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hv1 := contDiffOn_one_of_mem_floerPairsOfPants hv
  have hHr : ContDiff ℝ 2 (uncurry (H r)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) (hKs.of_le hle)
      (hKt.of_le hle)
  have hJr := forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)
  obtain ⟨⟨y, -, -, -, hvy, -⟩, b, C, hvb⟩ :=
    exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      hJr (hJeq r) (hL r) (hnd r) hKs hKt hJ hv
  obtain ⟨b', C', hub⟩ := exists_forall_norm_fderiv_comp_positiveEndChart_le hp hpt (hKH r) (hH r)
    hHr hB hJr (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq
      (hJ.of_le hle) (hJeq r)) (hJeq r) hv1 hvb hξ hj hu huB hfloer
  exact tendsto_hamiltonianAction_add_comp_positiveEndChart hHr.continuous hv1 hξ hvb hub hvy hξ0
    (tendsto_hamiltonianAction_of_mem_floerPairsOfPants hv r)

/-- **Floer pairs of pants near a Floer pair of pants are weak solutions.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`, with `J(z, x)` tamed by `ω`
for `x` in a compact set `B`. Suppose that beyond `T₀` the structures `J(z, x)` read in the positive
end chart `φ'_r` of every end are `J_r(t, x)`, that the suspended Hamiltonian vector field of every
end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Let `v` be a Floer pair of pants in `B` with actions `a_r` at the ends, and let
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(S, V)`, `2 < p < ∞`, be such that `v + ξ` takes values in `B`, for
`ξ` the continuous representative. Then `v + ξ` is a Floer pair of pants with the actions `a_r`, for
some bound on the energy, exactly when it solves the Floer equation in the orthonormal frame almost
everywhere, that is,
`ρ^(-1/2) ∂s v + ξ_s + J(v + ξ) (ρ^(-1/2) ∂t v + ξ_t) + ρ^(-1/2) G(v + ξ) = 0`. -/
theorem exists_add_continuousValue_mem_floerPairsOfPants_iff (hp : 2 < p) (hpt : p ≠ ∞) {E : ℝ}
    {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    {x : W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hxB : ∀ z ∈ thricePuncturedSphereReal,
      v z + continuousValue p hasBoundedGeometry_cylindricalWeight x z ∈ B) :
    (∃ E', (fun z ↦ v z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) ∈
        ω.floerPairsOfPants K J H B E' a) ↔
      ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
        (√(cylindricalWeight z))⁻¹ • fderiv ℝ v z (1, 0) + ((x : Lp (V × V × V) p
              (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
            (J z (v z + continuousValue p hasBoundedGeometry_cylindricalWeight x
                z)).toLinearMap.toContinuousLinearMap
              ((√(cylindricalWeight z))⁻¹ • fderiv ℝ v z (0, 1) + ((x : Lp (V × V × V) p
                (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
          ω.floerConformalZerothOrder cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z
            (v z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) = 0 := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hS := isOpen_thricePuncturedSphereReal
  set ξ : ℝ × ℝ → V := ⇑(continuousValue p hasBoundedGeometry_cylindricalWeight x)
  have hsmooth {E : ℝ} {w : ℝ × ℝ → V} (hw : w ∈ ω.floerPairsOfPants K J H B E a) :=
    contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hw
  have hdiff {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w thricePuncturedSphereReal) (z : ℝ × ℝ)
      (hz : z ∈ thricePuncturedSphereReal) : DifferentiableAt ℝ w z :=
    (hw.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hz)
  -- The representative `ξ` is smooth when `v + ξ` is, and then `x` is its orthonormal jet.
  have hjet (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ v z + ξ z) thricePuncturedSphereReal) :
      ContDiffOn ℝ 1 ξ thricePuncturedSphereReal ∧
        (x : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight))
          =ᵐ[areaMeasure thricePuncturedSphereReal cylindricalWeight]
            orthonormalJet cylindricalWeight ξ := by
    have hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal :=
      ((hu.sub (hsmooth hv)).congr fun z _ ↦ (add_sub_cancel_left (v z) (ξ z)).symm).of_le hle
    exact ⟨hξ, ae_eq_orthonormalJet_continuousValue _ hp hpt hξ⟩
  refine ⟨fun ⟨E', hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · refine ω.ae_floerConformal_add_of_floerOperator_eq_zero _ hp hpt (hdiff (hsmooth hv))
      (hdiff (hsmooth hu)) (fun z hz ↦ (ω.floerOperator_eq_zero_iff J _ _ _ z).2
        (isComplexLinearMap_of_mem_floerPairsOfPants hu hz)) ?_
    convert (hjet (hsmooth hu)).2 using 2
    exact funext fun z ↦ add_sub_cancel_left (v z) (ξ z)
  obtain ⟨husm, huF⟩ :=
    ω.contDiffOn_and_floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
      hasBoundedGeometry_cylindricalWeight hp hpt le_top hJ (hKs.of_le (by simp))
      (hKt.of_le (by simp)) ((hsmooth hv).of_le hle) h
  have hfl (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    (ω.floerOperator_eq_zero_iff J _ _ _ z).1 (huF z hz)
  obtain ⟨hξ, hxξ⟩ := hjet husm
  -- The actions along the ends converge, so the energy is finite.
  have hact (r : Puncture) : Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ ((v + ξ) ∘ positiveEndChart r) (s, t))) atTop (𝓝 (a r)) :=
    tendsto_hamiltonianAction_add_of_mem_floerPairsOfPants hKH hH hB hJeq hL hnd hKs hKt hJ hJt hp
      hpt hv hξ ((Lp.memLp x.val).ae_eq hxξ) husm hxB hfl r
      (tendstoUniformly_continuousValue_comp_positiveEndChart hp hpt x r)
  have hE := lintegral_floerEnergyDensity_ne_top_of_tendsto_hamiltonianAction hKH hH
    (hKs.of_le hle) (hKt.of_le hle) (fun z hz ↦ hJt z hz _ (hxB z hz)) (husm.of_le hle) hfl hact
  exact ⟨_, mem_floerPairsOfPants.2 ⟨husm.of_le hle, hxB, hfl, (ENNReal.ofReal_toReal hE).ge, hact⟩⟩

end FloerPairsOfPants

end SymplecticForm

end TauCeti
