/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd.BandEnergy
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.EnergyBound
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Decay
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Decay
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Regularity
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip
import TauCeti.Topology.UniformSpace.UniformConvergence.Periodic

/-!
# Floer pairs of pants from Sobolev perturbations

Let `w` be a Floer pair of pants in a compact subset `B` of a symplectic vector space `(V, ω)`,
that is, a finite-energy solution of the Floer equation `(du - X_K)^{0,1} = 0` on
`S = ℂ ∖ {0, 1}`, converging to nondegenerate orbits at the ends. The implicit function theorem in
the Sobolev space `W^{1,p}_0(S, V)`, `2 < p < ∞`, of the cylindrical metric produces weak solutions
`w + ξ` with `ξ` in this space. This file shows that they are again Floer pairs of pants, with the
same orbits and the same actions at the ends, as long as they take values in `B`
(`TauCeti.SymplecticForm.exists_add_continuousValue_mem_floerPairsOfPants`).

That `w` solves the Floer equation is only used to know its behaviour at the ends. For every `C¹`
map `w` asymptotic, together with its derivative, to orbits at the ends, every `C³` solution `w + ξ`
with values in `B` is a Floer pair of pants with the actions of these orbits at the ends, and with
an energy bound that depends neither on `w` nor on `ξ`
(`TauCeti.SymplecticForm.exists_forall_add_continuousValue_mem_floerPairsOfPants`). In gluing, `w`
is an approximate solution.

By elliptic regularity `w + ξ` is a smooth solution, and `ξ` tends to zero along the ends. The point
is that `w + ξ` has finite energy, although `dξ` lies in `Lᵖ` with `p ≠ 2`. The derivative `∂_s w`
tends to zero along the ends and the integrals of `‖dξ‖²` over far bands tend to zero, so
the actions of the loops of `w + ξ` converge to the actions of the orbits
(`TauCeti.SymplecticForm.tendsto_hamiltonianAction_of_tendsto_setLIntegral_enorm_fderiv_sq`). The
actions at the ends bound the energy
(`TauCeti.SymplecticForm.exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction`). The
counterpart for Floer cylinders is
`TauCeti.SymplecticForm.isConnectingTrajectory_add_continuousValue`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1 and Appendix B.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

/-- Let `w` and the continuous representative `ξ` of `x ∈ W^{1,p}_0(S, V)`, `2 < p < ∞`, be `C¹`.
Suppose that along the end `r`, read in its positive end chart, the derivative of `w` approaches
that of a stationary cylinder, `(σ, τ) ↦ τ X(t)` at `(s, t)`, uniformly in `t`. Then the integrals
of `‖∂_s (w + ξ)‖²` over the bands `[s - c, s + c] × [0, 1]` tend to zero as `s → ∞`. -/
private theorem tendsto_setLIntegral_enorm_fderiv_add_continuousValue_comp_positiveEndChart_sq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞) {w : ℝ × ℝ → V}
    (hw : ContDiffOn ℝ 1 w thricePuncturedSphereReal)
    {x : W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hx : ContDiffOn ℝ 1 (continuousValue p hasBoundedGeometry_cylindricalWeight x)
      thricePuncturedSphereReal) (r : Puncture) {X : ℝ → V}
    (hdw : TendstoUniformly (fun s t ↦ fderiv ℝ (w ∘ positiveEndChart r) (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X t)) (fun _ ↦ 0) atTop) (c : ℝ) :
    Tendsto (fun s ↦ ∫⁻ z in Icc (s - c) (s + c) ×ˢ Icc 0 1, ‖fderiv ℝ
      ((fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) ∘
        positiveEndChart r) z (1, 0)‖ₑ ^ 2) atTop (𝓝 0) := by
  set ξ := continuousValue p hasBoundedGeometry_cylindricalWeight x
  have hξ : Tendsto (fun s ↦ ∫⁻ z in Icc (s - c) (s + c) ×ˢ Icc 0 1,
      ‖fderiv ℝ (ξ ∘ positiveEndChart r) z (1, 0)‖ₑ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_setLIntegral_enorm_fderiv_continuousValue_comp_positiveEndChart_sq hp hpt x hx r c)
      (fun _ ↦ zero_le) fun s ↦ lintegral_mono fun z ↦ ?_
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using (fderiv ℝ (ξ ∘ positiveEndChart r) z).le_opNorm (1, 0)
  -- The stationary cylinder has zero derivative in `s`, so `∂_s w` tends to zero.
  have hdw₀ : TendstoUniformly (fun s t ↦ fderiv ℝ (w ∘ positiveEndChart r) (s, t) (1, 0))
      (fun _ ↦ 0) atTop := by
    simpa [comp_def] using
      (ContinuousLinearMap.apply ℝ V ((1, 0) : ℝ × ℝ)).uniformContinuous.comp_tendstoUniformly hdw
  refine (tendsto_setLIntegral_enorm_add_sq
    (f := fun z ↦ fderiv ℝ (w ∘ positiveEndChart r) z (1, 0)) hdw₀ hξ).congr' ?_
  filter_upwards [eventually_gt_atTop c] with s hs
  refine setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
  have hz0 : Ioi 0 ×ˢ univ ∈ 𝓝 z :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds
      ⟨mem_Ioi.2 (by linarith [hz.1.1]), mem_univ _⟩
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f thricePuncturedSphereReal) :
      DifferentiableAt ℝ (f ∘ positiveEndChart r) z :=
    ((hf.comp_positiveEndChart r).contDiffAt hz0).differentiableAt one_ne_zero
  rw [show (fun z ↦ w z + ξ z) ∘ positiveEndChart r =
      w ∘ positiveEndChart r + ξ ∘ positiveEndChart r from rfl, fderiv_add (hd hw) (hd hx),
    add_apply]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **Solutions near maps with the right ends are Floer pairs of pants.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation be of class `C³` and `J(z, x)` of class `C²` on `S × V`, for `S = ℂ ∖ {0, 1}`, with
`J(z, x)` tamed by `ω` for `x` in the compact set `B`. Suppose that beyond `T₀` the structures
`J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, and let `y_r` be an
orbit of the end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) for every end `r`.

There is a constant `E` with the following property. Let `w` be a `C¹` map on `S` which converges
along every end `r`, uniformly together with its derivative, to the stationary cylinder over `y_r`;
it need not solve any equation. Let `ξ` be the continuous representative of an element of
`W^{1,p}_0(S, V)`, `2 < p < ∞`. If `w + ξ` is a `C³` solution of the Floer equation on `S` with
values in `B`, then it is a Floer pair of pants in `B` of energy at most `E`, whose actions at the
ends are those of the `y_r`. No nondegeneracy of the orbits is needed. -/
theorem exists_forall_add_continuousValue_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {y : Puncture → ℝ → V} (hy : ∀ r t,
      HasDerivAt (y r) (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t) :
    ∃ E, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 2 < p → p ≠ ∞ →
      ∀ {w : ℝ × ℝ → V}, ContDiffOn ℝ 1 w thricePuncturedSphereReal →
      (∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop) →
      (∀ r, TendstoUniformly (fun s t ↦ fderiv ℝ (w ∘ positiveEndChart r) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t))) (fun _ ↦ 0) atTop) →
      ∀ x : W1p V thricePuncturedSphereReal cylindricalWeight p,
      ContDiffOn ℝ 3 (fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z)
        thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z ∈ B) →
      (∀ z ∈ thricePuncturedSphereReal,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
          (fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) z = 0) →
      (fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) ∈
        ω.floerPairsOfPants K J H B E fun r ↦
          ω.hamiltonianAction (positiveEndHamiltonian H r) (y r) := by
  obtain ⟨E, -, hE⟩ := exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction (J := J)
    hKH hH hB hJt (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num)) fun r ↦
      ω.hamiltonianAction (positiveEndHamiltonian H r) (y r)
  refine ⟨E, fun {p} _ hp hpt {w} hw hwy hdw x hus hxB hufl ↦ ?_⟩
  set ξ := continuousValue p hasBoundedGeometry_cylindricalWeight x
  have hufl' (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :=
    (ω.floerOperator_eq_zero_iff J _ _ (fun z ↦ w z + ξ z) z).1 (hufl z hz)
  have hξs : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal :=
    ((hus.of_le (by norm_num)).sub hw).congr fun z _ ↦ (add_sub_cancel_left (w z) (ξ z)).symm
  refine hE _ (hus.of_le (by norm_num)) hxB hufl' fun r ↦ ?_
  have hHs := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r) hKs hKt
  have hHe := contDiff_uncurry_positiveEndHamiltonian hHs
  obtain ⟨hv, hvper, hvB, hvfl, -⟩ := floer_comp_positiveEndChart_of_forall_positiveEndChart_eq
    (hKH r) (hH r) (fun t ↦ (hHs.comp (contDiff_prodMk_right t)).differentiable (by norm_num))
    hus (by norm_num) hxB hufl' (hJeq r)
  -- The limit of closed loops is closed.
  have hyper : Periodic (y r) 1 := .of_tendsto
    (.of_forall fun s t ↦ congrArg w (positiveEndChart_add_one r s t)) (hwy r).tendsto_at
  exact tendsto_hamiltonianAction_of_tendsto_setLIntegral_enorm_fderiv_sq hHe
    (periodic_positiveEndHamiltonian (hH r)) isOpen_univ
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq hJ (hJeq r)).contDiffOn
    (periodic_of_forall_positiveEndChart_eq r (hJeq r)) hB (subset_univ _)
    (forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)) hv hvper hvB hvfl
    (tendsto_setLIntegral_enorm_fderiv_add_continuousValue_comp_positiveEndChart_sq hp hpt hw hξs r
      (hdw r))
    (contDiff_one_of_hasDerivAt_hamiltonianVectorField ω (hHe.of_le (by norm_num)) (hy r))
    (by simpa using hyper 0)
    (tendstoUniformly_add_continuousValue_comp_positiveEndChart hp hpt x r (hwy r))

/-- **Small Sobolev perturbations of Floer pairs of pants.** Let `(K₀, J₀)` and `(K, J)` be two
data on `S = ℂ ∖ {0, 1}` with the same ends. That is, let `K₀` and `K` both be equal to `H_q(t) dt`
beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the structures
`J₀(z, x)` and `J(z, x)` read in the positive end chart `φ'_r` of every end both be `J_r(t, x)`
beyond `T₀`. Let the perturbations and structures be smooth on `S × V`, with `J(z, x)` tamed by
`ω` for `x` in the compact set `B`. Suppose that the suspended Hamiltonian vector field of every
end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.
Only the taming of `J` is needed: on the ends, where `w` is used, `J₀` agrees with `J`.

Let `w` be a Floer pair of pants for `(K₀, J₀)` in `B` whose loops along every end `r` converge
uniformly to `y_r`, and let `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(S, V)`, `2 < p < ∞`. If `w + ξ` takes
values in `B` on `S` and solves the Floer equation of `(K, J)` in the orthonormal frame almost
everywhere, then `w + ξ` is a Floer pair of pants for `(K, J)` in `B` with the same actions at the
ends as `w`, of some finite energy, and its loops along every end `r` converge uniformly to `y_r`.
The two data may agree: then `w` and `w + ξ` solve the same equation. -/
theorem exists_add_continuousValue_mem_floerPairsOfPants {K₀ : ℂ → V → ℂ →L[ℝ] ℝ}
    {J₀ : ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH₀ : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K₀ w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hJeq₀ : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J₀ (positiveEndChart r ζ) = Je r ζ.2)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs₀ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt₀ : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K₀ (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ₀ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J₀ p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {E : ℝ} {a : Puncture → ℝ} {w : ℝ × ℝ → V} (hw : w ∈ ω.floerPairsOfPants K₀ J₀ H B E a)
    {y : Puncture → ℝ → V}
    (hwy : ∀ r, TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart r) (s, t)) (y r) atTop)
    {x : W1p V thricePuncturedSphereReal cylindricalWeight p}
    (hxB : ∀ z ∈ thricePuncturedSphereReal,
      w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z ∈ B)
    (hx : ∀ᵐ z ∂areaMeasure thricePuncturedSphereReal cylindricalWeight,
      (√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p
            (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.1 +
          (J z (w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z)).toLinearMap
            ((√(cylindricalWeight z))⁻¹ • fderiv ℝ w z (0, 1) +
              ((x : Lp (V × V × V) p
            (areaMeasure thricePuncturedSphereReal cylindricalWeight)) z).2.2) +
        ω.floerConformalZerothOrder cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z
          (w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) = 0) :
    (∃ E', (fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) ∈
        ω.floerPairsOfPants K J H B E' a) ∧
      ∀ r, TendstoUniformly (fun s t ↦
        ((fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) ∘
          positiveEndChart r) (s, t)) (y r) atTop := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hws := (contDiffOn_of_mem_floerPairsOfPants (hKs₀.of_le (by simp)) (hKt₀.of_le (by simp))
    hJ₀ hw).of_le (hle (n := 1))
  -- By elliptic regularity `w + ξ` is a smooth solution.
  obtain ⟨hus, hufl⟩ :=
    contDiffOn_and_floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
      hasBoundedGeometry_cylindricalWeight hp hpt (ℓ := ⊤) le_top hJ hKs hKt hws hx
  have hJet := fun r ↦ forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq r)
  -- The loops `y_r` are orbits, with actions `a_r`.
  have hya (r : Puncture) : (∀ t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t) ∧
        ω.hamiltonianAction (positiveEndHamiltonian H r) (y r) = a r := by
    obtain ⟨⟨y', -, hy, -, hwy', hya⟩, -⟩ :=
      exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH₀ r) (hH r) hB
        (hJet r) (hJeq₀ r) (hL r) (hnd r) hKs₀ hKt₀ hJ₀ hw
    obtain rfl : y r = y' :=
      funext fun t ↦ tendsto_nhds_unique ((hwy r).tendsto_at t) (hwy'.tendsto_at t)
    exact ⟨hy, hya⟩
  obtain ⟨E', hE'⟩ := exists_forall_add_continuousValue_mem_floerPairsOfPants hKH hH hB hJt hJeq
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2)))
    fun r ↦ (hya r).1
  -- The derivative of `w` converges along the ends, where the two data agree.
  obtain ⟨κ, hκ, C, hC⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants
      hKH₀ hH hB hJet hJeq₀ hL hnd hKs₀ hKt₀ hJ₀ hw hwy
  have hmem := hE' hp hpt hws hwy (fun r ↦ Metric.tendstoUniformly_iff.2 fun ε hε ↦
    (hC.and ((Real.tendsto_const_mul_exp_neg_mul_atTop C hκ).eventually_lt_const hε)).mono
      fun s hs t ↦ (dist_zero_left _).trans_lt <|
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (hs.1 r t)).trans_lt hs.2) x
    (hus.of_le (hle (n := 3))) hxB hufl
  simp only [(hya _).2] at hmem
  exact ⟨⟨E', hmem⟩, fun r ↦
    tendstoUniformly_add_continuousValue_comp_positiveEndChart hp hpt x r (hwy r)⟩

end TauCeti.SymplecticForm
