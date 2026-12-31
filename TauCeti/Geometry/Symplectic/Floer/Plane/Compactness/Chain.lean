/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data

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
is not `x`. This file proves that then translates of the solutions along the end converge in `C¹` to
a first connecting trajectory broken off, which starts at `y`, and that `y` and `x` are joined by a
finite chain of connecting trajectories in `B` for the end data, along each of which the action
increases strictly. Read in the end lift, the solutions are Floer half-cylinders, so these are the
statements for half-cylinders of `TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain`. Only the
data on the end matter, so the solutions may belong to different data with the same end.

The existence of convergent subsequences is
`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes`.

## Main results

* `TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_comp_realChart_add_of_ne`: the first
  trajectory broken off is the limit of translates of the planes along the end.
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
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {T₀ : ℝ} {Je : ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **The first trajectory broken off a Floer plane.** Let `(K_c, J_c)` be data indexed by a set of
`c`, with the same end: every `K_c` is equal to `H(t) dt` beyond the height `T₀` of the end, for a
`1`-periodic Hamiltonian `H`, and beyond `T₀` the structures `J_c(z, x)` read in the end lift `φ`
are `J_e(t, x)`, tamed by `ω` for `x` in the compact set `B`. Let every perturbation `K_c` and every
`J_c` be smooth. Suppose that the suspended Hamiltonian vector field of `H` is globally Lipschitz,
so that its evolution is defined, and that every `1`-periodic orbit of `H` in `B` is nondegenerate.

Let `u_n` be Floer planes in `B` for the data at `c_n`, of energy at most `E`, whose loops along the
end converge uniformly to the same loop `x`. Suppose that they converge in `C¹`, locally uniformly
on the plane, to a Floer plane `v` for the datum at `c₀` whose loops along the end converge
uniformly to a loop `y ≠ x`. Then there are an orbit `y₁` of `H` of larger action than `y`, a
connecting trajectory `g` in `B` for `(H, J_e)` from `y` to `y₁`, and heights `σ_n → ∞` such that,
along a subsequence, the maps `u_n ∘ φ` translated by `(σ_n, 0)` converge to `g` in `C¹`, locally
uniformly on the plane. The orbits `y₁` and `x` are joined by a finite, possibly empty, chain of
connecting trajectories in `B`, along each of which the action increases strictly. -/
theorem exists_subseq_tendstoLocallyUniformly_comp_realChart_add_of_ne {Q : Type*}
    {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K c w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ∀ c, ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ∀ c, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J c p.1 p.2).toLinearMap.toContinuousLinearMap))
    {E a b : ℝ} {c : ℕ → Q} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {x y : ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPlanes (K (c n)) (J (c n)) H B E a) {c₀ : Q}
    (hv : v ∈ ω.floerPlanes (K c₀) (J c₀) H B E b)
    (huv : TendstoLocallyUniformly u v atTop)
    (hduv : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop)
    (hux : ∀ n, TendstoUniformly
      (fun s t ↦ (u n ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop)
    (hvy : TendstoUniformly
      (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop)
    (hne : y ≠ x) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ) (y₁ : ℝ → V) (g : ℝ × ℝ → V), StrictMono φ ∧
      Tendsto σ atTop atTop ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.IsConnectingTrajectory H Je B y y₁ g ∧
      ω.hamiltonianAction H y < ω.hamiltonianAction H y₁ ∧
      TendstoLocallyUniformly
        (fun n z ↦ (u (φ n) ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0))) g atTop ∧
      TendstoLocallyUniformly
        (fun n z ↦ fderiv ℝ (u (φ n) ∘ realChart positive.cylindricalEndLift) (z + (σ n, 0)))
        (fderiv ℝ g) atTop ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection H Je B) y₁ x := by
  obtain ⟨hHs, hJe, hJeper⟩ := contDiff_and_periodic_endData (hKH c₀) hH (hJeq c₀) (hKs c₀)
    (hKt c₀) (hJ c₀)
  -- Read in the end lift, a Floer plane is a Floer half-cylinder.
  have hvc := isFloerHalfCylinder_comp_realChart_of_mem_floerPlanes (hKH c₀) hH (hJeq c₀) (hKs c₀)
    (hKt c₀) (hJ c₀) hv hvy
  have hlim (s : ℝ) := ω.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn
    hHs.continuous isOpen_univ (contDiff_one_of_mem_floerPlanes hv).contDiffOn
    (.of_forall fun n ↦ (contDiff_one_of_mem_floerPlanes (hu n)).contDiffOn)
    (tendstoLocallyUniformlyOn_univ.2 huv) (tendstoLocallyUniformlyOn_univ.2 hduv) isOpen_univ
    (contDiff_realChart positive.contDiff_cylindricalEndLift).contDiffOn (mapsTo_univ _ _) (s := s)
    fun _ _ ↦ mem_univ _
  exact exists_subseq_tendstoLocallyUniformly_isConnectingTrajectory_of_ne hHs hH hJe hJeper hB
    hJet hL hnd
    (fun n ↦ isFloerHalfCylinder_comp_realChart_of_mem_floerPlanes (hKH _) hH (hJeq _) (hKs _)
      (hKt _) (hJ _) (hu n) (hux n)) hvc.end_periodic
    (hvc.end_hasDerivAt (hHs.of_le (by simp)) hH hJe.continuous hB hJet hJeper)
    (hvc.end_mem hB.isClosed) (fun s _ ↦ (hlim s).1) (fun s _ ↦ (hlim s).2) (hvy.tendsto_at 0)
    (hvc.tendsto_hamiltonianAction (hHs.of_le (by simp)) hH hJe.continuous hB hJet hJeper) hne

/-- **Breaking at the end of a Floer plane.** Let the data `(K_c, J_c)` on the plane, the compact
set `B` and the Floer planes `u_n` for the data at `c_n`, with loops along the end converging to the
same loop `x`, be as in
`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_comp_realChart_add_of_ne`. If the
`u_n` converge in `C¹`, locally uniformly on the plane, to a Floer plane `v` for the datum at `c₀`
whose loops along the end converge uniformly to a loop `y`, then `y` and `x` are joined by a finite,
possibly empty, chain of connecting trajectories in `B` for `(H, J_e)`, along each of which the
action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_mem_floerPlanes {Q : Type*}
    {K : Q → ℂ → V → ℂ →L[ℝ] ℝ} {J : Q → ℝ × ℝ → V → AlmostComplexStructure V}
    (hKH : ∀ c w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K c w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ c, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J c (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ∀ c, ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ∀ c, ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K c (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ∀ c, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J c p.1 p.2).toLinearMap.toContinuousLinearMap))
    {E a b : ℝ} {c : ℕ → Q} {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {x y : ℝ → V}
    (hu : ∀ n, u n ∈ ω.floerPlanes (K (c n)) (J (c n)) H B E a) {c₀ : Q}
    (hv : v ∈ ω.floerPlanes (K c₀) (J c₀) H B E b)
    (huv : TendstoLocallyUniformly u v atTop)
    (hduv : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop)
    (hux : ∀ n, TendstoUniformly
      (fun s t ↦ (u n ∘ realChart positive.cylindricalEndLift) (s, t)) x atTop)
    (hvy : TendstoUniformly
      (fun s t ↦ (v ∘ realChart positive.cylindricalEndLift) (s, t)) y atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H Je B) y x := by
  obtain rfl | hne := eq_or_ne y x
  · exact .refl
  obtain ⟨hHs, hJe, hJeper⟩ := contDiff_and_periodic_endData (hKH c₀) hH (hJeq c₀) (hKs c₀)
    (hKt c₀) (hJ c₀)
  have hvc := isFloerHalfCylinder_comp_realChart_of_mem_floerPlanes (hKH c₀) hH (hJeq c₀) (hKs c₀)
    (hKt c₀) (hJ c₀) hv hvy
  obtain ⟨-, -, y₁, g, -, -, hy₁, hg, hyy₁, -, -, h⟩ :=
    exists_subseq_tendstoLocallyUniformly_comp_realChart_add_of_ne hKH hH hB hJet hJeq hL hnd hKs
      hKt hJ hu hv huv hduv hux hvy hne
  exact .head (hg.isActionIncreasingConnection
    (hvc.end_hasDerivAt (hHs.of_le (by simp)) hH hJe.continuous hB hJet hJeper) hy₁ hyy₁) h

end TauCeti.SymplecticForm
