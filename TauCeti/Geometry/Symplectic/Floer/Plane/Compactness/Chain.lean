/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain

/-!
# Chains of Floer trajectories broken off planes

On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `K` be a smooth perturbation which is
`H(t) dt` far out on the end, in the end lift `φ(s, t) = exp (2π (s + i t))` of the positive PSS
plane, and let `J(z, x)` be smooth almost complex structures on a symplectic vector space `V`, which
far out on the end depend only on `t` and `x` and are tamed by `ω` on a compact set `B`. Suppose
that the one-periodic orbits of `H` in `B` are nondegenerate, and that the suspended Hamiltonian
vector field of `H` is globally Lipschitz, so that its evolution is defined.

A sequence of solutions of the Floer equation `(du - X_K)^{0,1} = 0` in `B`, of bounded energy and
with the same end `x`, may converge in `C¹`, locally uniformly on `ℂ`, to a solution whose end `y`
is not `x`. This file proves that then `y` and `x` are joined by a finite chain of connecting
trajectories in `B` for the end data, along each of which the action increases strictly. Read in the
end lift, the solutions are Floer half-cylinders, so this is the statement for half-cylinders of
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain`.

The existence of convergent subsequences is
`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes`.

## Main results

* `TauCeti.SymplecticForm.reflTransGen_isActionIncreasingConnection_of_mem_floerPlanes`: the chain
  of connecting trajectories between the end of a limit of Floer planes and their common end.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  compactness of the moduli spaces of PSS planes up to breaking at the end.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Filter Set Function Topology TauCeti.Floer TauCeti.Floer.PSSPlane
open TauCeti.Complex (realChart contDiff_realChart)
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- **Breaking at the end of a Floer plane.** Let `K` be equal to `H(t) dt` beyond the height `T₀`
of the end, for a `1`-periodic Hamiltonian `H`, and let the perturbation and `J(z, x)` be smooth.
Suppose that beyond `T₀` the structures `J(z, x)` read in the end lift `φ` are `J_e(t, x)`, tamed by
`ω` for `x` in the compact set `B`, that the suspended Hamiltonian vector field of `H` is globally
Lipschitz, so that its evolution is defined, and that every `1`-periodic orbit of `H` in `B` is
nondegenerate.

Let `u_n` be Floer planes in `B`, of energy at most `E`, whose loops along the end converge
uniformly to the same loop `x`. If they converge in `C¹`, locally uniformly on the plane, to a Floer
plane `v` whose loops along the end converge uniformly to a loop `y`, then `y` and `x` are joined by
a finite, possibly empty, chain of connecting trajectories in `B` for `(H, J_e)`, along each of
which the action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_mem_floerPlanes
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {E a b : ℝ} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {x y : ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPlanes K J H B E a) (hv : v ∈ ω.floerPlanes K J H B E b)
    (huv : TendstoLocallyUniformly u v atTop)
    (hduv : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop)
    (hux : ∀ n, TendstoUniformly
      (fun s t ↦ (u n ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop)
    (hvy : TendstoUniformly
      (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H Je B) y x := by
  have hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (p := positive) (T₀ := T₀)
      (by simpa using hKH) hH hKs hKt
  have hJe : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap :=
    contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) hJ
  have hJeper : Periodic Je 1 :=
    periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive T₀)
      fun t ↦ hJeq (T₀, t) le_rfl
  -- Read in the end lift, a Floer plane is a Floer half-cylinder.
  have hvc := isFloerHalfCylinder_comp_realChart_of_mem_floerPlanes hKH hH hJeq hKs hKt hJ hv hvy
  have hlim (s : ℝ) := ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn
    hHs.continuous isOpen_univ (contDiff_one_of_mem_floerPlanes hv).contDiffOn
    (.of_forall fun n ↦ (contDiff_one_of_mem_floerPlanes (hu n)).contDiffOn)
    (tendstoLocallyUniformlyOn_univ.2 huv) (tendstoLocallyUniformlyOn_univ.2 hduv) isOpen_univ
    (contDiff_realChart positive.contDiff_cylindricalEndLift).contDiffOn (mapsTo_univ _ _) (s := s)
    fun _ _ ↦ mem_univ _
  exact reflTransGen_isActionIncreasingConnection_of_tendsto hHs hH hJe hJeper hB hJet hL hnd
    (fun n ↦ isFloerHalfCylinder_comp_realChart_of_mem_floerPlanes hKH hH hJeq hKs hKt hJ (hu n)
      (hux n)) hvc.end_periodic
    (hvc.end_hasDerivAt (hHs.of_le (by simp)) hH hJe.continuous hB hJet hJeper)
    (hvc.end_mem hB.isClosed) (fun s _ ↦ (hlim s).1) (fun s _ ↦ (hlim s).2) (hvy.tendsto_at 0)
    (hvc.tendsto_hamiltonianAction (hHs.of_le (by simp)) hH hJe.continuous hB hJet hJeper)

end TauCeti.SymplecticForm
