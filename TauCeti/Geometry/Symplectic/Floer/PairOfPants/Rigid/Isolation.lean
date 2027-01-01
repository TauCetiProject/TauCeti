/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family

/-!
# Isolation of rigid Floer pairs of pants in `W^{1,2}`

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a perturbation `K`
which is `H_q(t) dt` far out on every end `q`, and almost complex structures `J(z, x)` which far out
on every end depend only on `t` and `x` and are tamed by `ω` on a compact set `B`. Suppose that all
one-periodic orbits in `B` of the end Hamiltonians are nondegenerate, and that the suspended
Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz, so that their evolutions
are defined. This file proves that a
solution `v` in `B` of the Floer equation `(du - X_K)^{0,1} = 0` whose linearized operator
`D_v : W^{1,2}_0(S) → L²(S)` is injective with closed range is isolated: solutions with the same
actions at the ends that converge to `v` in `C¹`, locally uniformly on `S`, are eventually equal to
`v` on `S`.

`TauCeti.SymplecticForm.eventually_eqOn_of_mem_floerPairsOfPants_of_injective` proves this on
`W^{1,p}` for `p > 2`, under the same assumptions and, in addition, bounds over all of `S × V` on
`J`, on its derivative in the target point and on that of the zeroth-order term of the equation. The
index of `D_v` is computed on `W^{1,2}`, and there these additional bounds are not needed, only the
Lipschitz condition on the end Hamiltonian fields: the error of the linearization is quadratic,
uniformly on `S`, for solutions in `B`
(`TauCeti.SymplecticForm.exists_pos_forall_mem_floerPairsOfPants_norm_floerLinearization_le`). The
uniform convergence that this uses follows from convergence in `W^{1,3}` by Morrey's estimate.

The operator `D_v` is bounded on `W^{1,2}` by
`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants`.

This is the case of a one-point space of parameters of the isolation theorem for families of data in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family`, from which it is deduced.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `eventually_eqOn_of_mem_floerPairsOfPants_of_injective_floerConformalSobolevOperator`: solutions
  whose operator on `W^{1,2}` is injective with closed range are isolated.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on regular solutions as zeros of a Fredholm
  section.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **A regular rigid Floer pair of pants is isolated, on `W^{1,2}`.** Let `K` be equal to
`H_q(t) dt` beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the
perturbation and `J(z, x)` be smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the
structures `J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, tamed by
`ω` for `x` in the compact set `B`. Suppose that the suspended Hamiltonian vector field of every end
Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Let `v` be a Floer pair of pants in `B`, with energy at most `E` and with actions tending to `a_r`
along every end `r`, whose linearized operator `D_v : W^{1,2}_0(S) → L²(S)` is injective with closed
range. If `w_k` are Floer pairs of pants with the same bounds and the same actions `a_r` that
converge to `v` in `C¹`, locally uniformly on `S`, then `w_k = v` on `S` for all large `k`.

No bound on `J` or `K` is assumed outside `B`: there they need only be smooth and have the
prescribed cylindrical form on the ends, with the stated conditions on the end Hamiltonians. -/
theorem eventually_eqOn_of_mem_floerPairsOfPants_of_injective_floerConformalSobolevOperator
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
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
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    (hinj : Injective
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (hclosed : IsClosed (range
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v)))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerPairsOfPants K J H B E a)
    (hwv : TendstoLocallyUniformlyOn w v l thricePuncturedSphereReal)
    (hdwv : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l
      thricePuncturedSphereReal) :
    ∀ᶠ k in l, EqOn (w k) v thricePuncturedSphereReal := by
  -- This is the isolation of `((), v)` for the constant family of data over a point.
  refine (eventually_eq_and_eqOn_of_injective_floerPairOfPantsExtendedOperator
    (P := Unit) (K := fun _ ↦ K) (J := fun _ ↦ J) isOpen_univ (fun _ _ ↦ hKH) hH hB hJet
    (fun _ _ ↦ hJeq) hL hnd (hKs.comp_prodMap_snd univ) (hKt.comp_prodMap_snd univ)
    (hJ.comp_prodMap_snd univ) (mem_univ ()) hv ?_ ?_ (fun _ ↦ mem_univ _) tendsto_const_nhds hw hwv
    hdwv).mono fun _ h ↦ h.2
  · rw [floerPairOfPantsExtendedOperator_def, floerConformalSobolevExtendedOperator_def]
    exact ω.injective_coprod_floerParameterOperator_const _ _ _ v () hinj
  · rw [floerPairOfPantsExtendedOperator_def, floerConformalSobolevExtendedOperator_def,
      range_coprod_floerParameterOperator_const]
    exact hclosed

end TauCeti.SymplecticForm
