/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Reflection
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection

/-!
# Chains of Floer trajectories broken off continuation cylinders

Let `(V, ω)` be a finite-dimensional symplectic vector space with smooth Floer data that are of
period one in `t` and cylindrical near the ends, with end data `(J₋, H₋)` and `(J₊, H₊)`, and with
`J` tamed by `ω` on a compact set `B`. Suppose that the suspended Hamiltonian vector fields of `H₋`
and `H₊` (`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are globally Lipschitz, and
that the one-periodic orbits of `H₋` and `H₊` in `B` are nondegenerate; the statement at each end
needs this only for the Hamiltonian of that end. Let `w_n` be Floer cylinders with values in `B` and
bounded energy, all from the orbit `x₋` of `H₋` to the orbit `x₊` of `H₊`, that converge in `C¹` on
compact sets to a cylinder `v` from `y₋` to `y₊`. The ends of `v` need not be those of the `w_n`.
This file proves that they are joined to them by finite chains of connecting trajectories in `B`,
along each of which the action increases strictly:

* from `y₊` to `x₊`, for the data `(J₊, H₊)`
  (`reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop`);
* from `x₋` to `y₋`, for the data `(J₋, H₋)`
  (`reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atBot`).

If `y₊ ≠ x₊`, the first trajectory of the chain at `+∞`, which starts at `y₊`, is a limit in `C¹` on
compact sets of translates `w_n(· + (σ_n, 0))` along a subsequence, with `σ_n → ∞`
(`exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atTop`). If `y₋ ≠ x₋`, so is the
last trajectory of the chain at `-∞`, which ends at `y₋`, with `σ_n → -∞`
(`exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atBot`). A connecting trajectory
between two given different orbits that is a limit of such translates is unique up to translation
(`exists_eq_comp_add_of_mem_floerCylinderSet_atTop` and
`exists_eq_comp_add_of_mem_floerCylinderSet_atBot`). All of these are in the namespace
`TauCeti.SymplecticForm`.

So the ends of `v` are joined to those of the `w_n` by a chain for `(J₋, H₋)` at `-∞` and a chain
for `(J₊, H₊)` at `+∞`. At the positive end a cylinder is a Floer half-cylinder, and the statement
is the one for half-cylinders (`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain`). The
reflection `z ↦ -z` exchanges the ends of the cylinder and gives the negative end.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014),
  Chapter 11, on the limits of continuation cylinders.
-/

public section

open Filter Function Set
open scoped Topology NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ}
  {B : Set V} {E : ℝ} {u₀ : ℝ × ℝ → V} {w : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {x y : ℝ → V} {L : ℝ≥0}

/-- The reflection `z ↦ f (-z)` of a function of period one in `t` has period one in `t`. -/
private theorem apply_neg_mk_add_one {α : Type*} {f : ℝ × ℝ → α}
    (hf : ∀ s t, f (s, t + 1) = f (s, t)) (s t : ℝ) : f (-(s, t + 1)) = f (-(s, t)) := by
  simpa [neg_add_eq_sub] using (hf (-s) (-t - 1)).symm

/-- The reflection `J(-z)` of a smooth family of almost complex structures is smooth. -/
private theorem contDiff_almostComplex_comp_neg
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) :
    ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J (-p.1) p.2).toLinearMap.toContinuousLinearMap :=
  hJ.comp (g := fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (contDiff_fst.neg.prodMk contDiff_snd)

/-- The reflection of a map with the end `z` at `-∞` has the end `t ↦ z(-t)` at `+∞`. -/
private theorem tendstoUniformly_comp_neg_atTop {X : Type*} [UniformSpace X] {f : ℝ × ℝ → X}
    {z : ℝ → X} (hf : TendstoUniformly (fun s t ↦ f (s, t)) z atBot) :
    TendstoUniformly (fun s t ↦ f (-(s, t))) (fun t ↦ z (-t)) atTop := fun U hU ↦
  (tendsto_neg_atTop_atBot.eventually (hf U hU)).mono fun _ hs t ↦ hs (-t)

/-- **The first trajectory broken off continuation cylinders at `+∞`.** Let the Floer data be
smooth, of period one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set
`B`. Let the suspended vector field of `H₊` be globally Lipschitz, and let the one-periodic orbits
of `H₊` in `B` be nondegenerate. Let Floer cylinders `w_n` with values in `B` and energy at most
`E`, all with the end `x` at `+∞`, converge in `C¹` on compact sets to a cylinder `v` with values in
`B` and with the end `y` at `+∞`.

If `y ≠ x`, then there are an orbit `y₁` of `H₊` of larger action than `y`, a connecting trajectory
`g` of `(H₊, J₊)` in `B` from `y` to `y₁`, and shifts `σ_n → ∞` such that, along a subsequence, the
translates `w_n(· + (σ_n, 0))` converge to `g` in `C¹` on compact sets. The orbits `y₁` and `x` are
joined by a finite, possibly empty, chain of connecting trajectories in `B`, along each of which the
action increases strictly. -/
theorem exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atTop
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (y 0))
    (hw : ∀ n, w n ∈ ω.floerCylinderSet J Ks Kt B E) (hv : v ∈ ω.floerCylinderSet J Ks Kt B E)
    (hlim : TendstoLocallyUniformly w v atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atTop)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop) (hne : y ≠ x) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ) (y₁ : ℝ → V) (g : ℝ × ℝ → V), StrictMono φ ∧
      Tendsto σ atTop atTop ∧
      ω.IsActionIncreasingConnection Hp Jp B y y₁ ∧ ω.IsConnectingTrajectory Hp Jp B y y₁ g ∧
      TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
      TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g) atTop ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) y₁ x := by
  obtain ⟨hJe, hH⟩ := hcyl.contDiff_endData_pos hJ hKt
  have hHper := hcyl.periodic_hamiltonian_pos hKtper
  have hJeper := hcyl.periodic_almostComplex_pos hJper
  have hJet := hcyl.tames_almostComplex_pos hJt
  -- Beyond `R` the cylinders are half-cylinders.
  have hvc := isFloerHalfCylinder_of_mem_floerCylinderSet hcyl hv hvy
  have hy := hvc.end_hasDerivAt (hH.of_le (by simp)) hHper hJe.continuous hB hJet hJeper
  obtain ⟨φ, σ, y₁, g, hφ, hσ, hy₁, hg, hlt, hconv, hdconv, h⟩ :=
    exists_subseq_tendstoLocallyUniformly_isConnectingTrajectory_of_ne hH hHper hJe hJeper hB hJet
    hL hnd (fun n ↦ isFloerHalfCylinder_of_mem_floerCylinderSet hcyl (hw n) (hwx n))
    hvc.end_periodic hy (hvc.end_mem hB.isClosed)
    (fun s _ ↦ (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _))
    (fun s _ ↦ ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
      (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
      (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s) (hvy.tendsto_at 0)
    (hvc.tendsto_hamiltonianAction (hH.of_le (by simp)) hHper hJe.continuous hB hJet hJeper) hne
  exact ⟨φ, σ, y₁, g, hφ, hσ, hg.isActionIncreasingConnection hy hy₁ hlt, hg, hconv, hdconv, h⟩

/-- **Breaking of continuation cylinders at `+∞`.** Let the data, the cylinders `w_n` with the
common end `x` at `+∞`, and their limit `v` with the end `y` at `+∞` be as in
`exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atTop` (in the namespace
`TauCeti.SymplecticForm`). Then `y` and `x` are joined by a finite, possibly empty, chain of
connecting trajectories in `B` of `(H₊, J₊)`, along each of which the action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (y 0))
    (hw : ∀ n, w n ∈ ω.floerCylinderSet J Ks Kt B E) (hv : v ∈ ω.floerCylinderSet J Ks Kt B E)
    (hlim : TendstoLocallyUniformly w v atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atTop)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) y x := by
  obtain rfl | hne := eq_or_ne y x
  · exact .refl
  obtain ⟨-, -, y₁, -, -, -, hyy₁, -, -, -, h⟩ :=
    exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atTop hcyl hKt hJ hKtper hJper
      hB hJt hL hnd hw hv hlim hdlim hwx hvy hne
  exact .head hyy₁ h

/-- **The last trajectory broken off continuation cylinders at `-∞`.** The counterpart of
`exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atTop` (in the namespace
`TauCeti.SymplecticForm`) for the data `(H₋, J₋)` of the negative end, where the suspended vector
field of `H₋` is globally Lipschitz and its one-periodic orbits in `B` are nondegenerate. If the
cylinders `w_n` all have the end `x` at `-∞`, and their limit `v` has the end `y ≠ x`, then there
are an orbit `y₁` of `H₋` of smaller action than `y`, a connecting trajectory `g` of `(H₋, J₋)` in
`B` from `y₁` to `y`, and shifts `σ_n → -∞` such that, along a subsequence, the translates
`w_n(· + (σ_n, 0))` converge to `g` in `C¹` on compact sets. The orbits `x` and `y₁` are joined by a
finite, possibly empty, chain of connecting trajectories in `B`, along each of which the action
increases strictly. -/
theorem exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atBot
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (y 0))
    (hw : ∀ n, w n ∈ ω.floerCylinderSet J Ks Kt B E) (hv : v ∈ ω.floerCylinderSet J Ks Kt B E)
    (hlim : TendstoLocallyUniformly w v atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot) (hne : y ≠ x) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ) (y₁ : ℝ → V) (g : ℝ × ℝ → V), StrictMono φ ∧
      Tendsto σ atTop atBot ∧
      ω.IsActionIncreasingConnection Hm Jm B y₁ y ∧ ω.IsConnectingTrajectory Hm Jm B y₁ y g ∧
      TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
      TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g) atTop ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) x y₁ := by
  have hH := (hcyl.contDiff_endData_neg hJ hKt).2
  have hHper := hcyl.periodic_hamiltonian_neg hKtper
  have hd (f : ℝ × ℝ → V) (z : ℝ × ℝ) : fderiv ℝ (fun z ↦ f (-z)) z = -fderiv ℝ f (-z) :=
    fderiv_comp_neg f z
  -- The reflected cylinders converge to the reflected limit, and their positive ends are the
  -- reversed negative ends.
  obtain ⟨φ, σ, y₁, g, hφ, hσ, hyy₁, hg, hconv, hdconv, h⟩ :=
    exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atTop hcyl.comp_neg
      (w := fun n z ↦ w n (-z)) (v := fun z ↦ v (-z)) (E := E) (hKt.uncurry_neg_comp_neg)
      (contDiff_almostComplex_comp_neg hJ) (fun s t ↦ by rw [apply_neg_mk_add_one hKtper])
      (apply_neg_mk_add_one hJper) hB (fun z ↦ hJt (-z))
      (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL)
      (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL _
        (hH.of_le (by simp)) hHper hnd)
      (fun n ↦ comp_neg_mem_floerCylinderSet hKsper hKtper (hw n))
      (comp_neg_mem_floerCylinderSet hKsper hKtper hv) (hlim.comp _ continuous_neg)
      (by simp only [funext (hd _)]; exact (hdlim.comp _ continuous_neg).neg)
      (fun n ↦ tendstoUniformly_comp_neg_atTop (hwx n)) (tendstoUniformly_comp_neg_atTop hvy)
      fun h ↦ hne (funext fun t ↦ by simpa using congrFun h (-t))
  have hH' : Periodic (fun t y ↦ -Hm (-t) y) 1 := (Periodic.comp_neg hHper).comp Neg.neg
  have hz (n : ℕ) (z : ℝ × ℝ) : -(-z + (σ n, 0)) = z + (-σ n, 0) := by ext <;> simp [add_comm]
  refine ⟨φ, fun n ↦ -σ n, fun t ↦ y₁ (-t), fun z ↦ g (-z), hφ,
    tendsto_neg_atTop_atBot.comp hσ, by simpa only [neg_neg] using hyy₁.comp_neg hH',
    by simpa only [neg_neg] using hg.comp_neg hH',
    (hconv.comp _ continuous_neg).congr fun n z ↦ by simp only [comp_apply, hz], ?_, ?_⟩
  · simp only [funext (hd g)]
    exact (hdconv.comp _ continuous_neg).neg.congr fun n z ↦ by
      simp only [Pi.neg_apply, comp_apply, hd, neg_neg, hz]
  · exact (reflTransGen_isActionIncreasingConnection_comp_neg_iff hHper).1
      (by simpa only [neg_neg] using h)

/-- **Breaking of continuation cylinders at `-∞`.** The counterpart of
`TauCeti.SymplecticForm.reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop`
for the data `(H₋, J₋)` of the negative end, where the suspended vector field of `H₋` is globally
Lipschitz and its one-periodic orbits in `B` are nondegenerate. If the cylinders `w_n` all have the
end `x` at `-∞`, and their limit `v` has the end `y`, then `x` and `y` are joined by a finite,
possibly empty, chain of connecting trajectories in `B` of `(H₋, J₋)`, along each of which the
action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atBot
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (y 0))
    (hw : ∀ n, w n ∈ ω.floerCylinderSet J Ks Kt B E) (hv : v ∈ ω.floerCylinderSet J Ks Kt B E)
    (hlim : TendstoLocallyUniformly w v atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) x y := by
  obtain rfl | hne := eq_or_ne y x
  · exact .refl
  obtain ⟨-, -, y₁, -, -, -, hyy₁, -, -, -, h⟩ :=
    exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atBot hcyl hKt hJ hKsper hKtper
      hJper hB hJt hL hnd hw hv hlim hdlim hwx hvy hne
  exact h.tail hyy₁

section Uniqueness

variable {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → ℝ × ℝ → V}
  {σ τ : ι → ℝ} {x₀ x₁ : ℝ → V} {g g' : ℝ × ℝ → V}

/-- **The trajectory broken off at `+∞` is unique up to translation.** Let the Floer data be smooth,
with `K_t` of period one in `t`, and cylindrical near the ends, with `J` tamed by `ω` on the compact
set `B`. Let `w_k` be, for large `k`, Floer cylinders with values in `B` and energy at most `E`, all
with the end `x` at `+∞`. Suppose that for shifts `σ_k → ∞` and `τ_k → ∞` the translates
`w_k(· + (σ_k, 0))` and `w_k(· + (τ_k, 0))` converge locally uniformly to connecting trajectories
`g` and `g'` of `(H₊, J₊)`, both from the orbit `x₀` to the orbit `x₁ ≠ x₀`. Then `g'` is a
translate of `g`. -/
theorem exists_eq_comp_add_of_mem_floerCylinderSet_atTop
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hw : ∀ᶠ k in l, w k ∈ ω.floerCylinderSet J Ks Kt B E)
    (hwx : ∀ᶠ k in l, TendstoUniformly (fun s t ↦ w k (s, t)) x atTop)
    (hσ : Tendsto σ l atTop) (hτ : Tendsto τ l atTop)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hp t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (hg : ω.IsConnectingTrajectory Hp Jp B x₀ x₁ g)
    (hg' : ω.IsConnectingTrajectory Hp Jp B x₀ x₁ g')
    (hwg : TendstoLocallyUniformly (fun k z ↦ w k (z + (σ k, 0))) g l)
    (hwg' : TendstoLocallyUniformly (fun k z ↦ w k (z + (τ k, 0))) g' l) :
    ∃ e, ∀ z, g' z = g (z + (e, 0)) := by
  obtain ⟨hJe, hH⟩ := hcyl.contDiff_endData_pos hJ hKt
  exact exists_eq_comp_add_of_tendstoLocallyUniformly_comp_add hH
    (hcyl.periodic_hamiltonian_pos hKtper) hJe hB (hcyl.tames_almostComplex_pos hJt)
    ((hw.and hwx).mono fun _ h ↦ isFloerHalfCylinder_of_mem_floerCylinderSet hcyl h.1 h.2) hσ hτ hx₀
    hx₁ hne hg hg' hwg hwg'

/-- **The trajectory broken off at `-∞` is unique up to translation.** The counterpart of
`TauCeti.SymplecticForm.exists_eq_comp_add_of_mem_floerCylinderSet_atTop` for the data `(H₋, J₋)` of
the negative end, for maps `w_k` that are, for large `k`, Floer cylinders with the common end `x` at
`-∞`, and shifts `σ_k → -∞` and `τ_k → -∞`. -/
theorem exists_eq_comp_add_of_mem_floerCylinderSet_atBot
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hw : ∀ᶠ k in l, w k ∈ ω.floerCylinderSet J Ks Kt B E)
    (hwx : ∀ᶠ k in l, TendstoUniformly (fun s t ↦ w k (s, t)) x atBot)
    (hσ : Tendsto σ l atBot) (hτ : Tendsto τ l atBot)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hm t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (hg : ω.IsConnectingTrajectory Hm Jm B x₀ x₁ g)
    (hg' : ω.IsConnectingTrajectory Hm Jm B x₀ x₁ g')
    (hwg : TendstoLocallyUniformly (fun k z ↦ w k (z + (σ k, 0))) g l)
    (hwg' : TendstoLocallyUniformly (fun k z ↦ w k (z + (τ k, 0))) g' l) :
    ∃ e, ∀ z, g' z = g (z + (e, 0)) := by
  have hHper := hcyl.periodic_hamiltonian_neg hKtper
  have hflip {ρ : ι → ℝ} {f : ℝ × ℝ → V}
      (h : TendstoLocallyUniformly (fun k z ↦ w k (z + (ρ k, 0))) f l) :
      TendstoLocallyUniformly (fun k z ↦ w k (-(z + (-ρ k, 0)))) (fun z ↦ f (-z)) l :=
    (h.comp _ continuous_neg).congr fun k z ↦ by simp [neg_add_eq_sub, sub_eq_add_neg]
  -- The reflected cylinders have the end `x(-t)` at `+∞`, and their translates by `-σ_k` converge
  -- to the reflection of `g`.
  obtain ⟨e, he⟩ := exists_eq_comp_add_of_mem_floerCylinderSet_atTop hcyl.comp_neg
    (w := fun k z ↦ w k (-z)) (x := fun t ↦ x (-t)) (E := E) hKt.uncurry_neg_comp_neg
    (contDiff_almostComplex_comp_neg hJ) (fun s t ↦ by rw [apply_neg_mk_add_one hKtper]) hB
    (fun z ↦ hJt (-z)) (hw.mono fun _ h ↦ comp_neg_mem_floerCylinderSet hKsper hKtper h)
    (hwx.mono fun _ h ↦ tendstoUniformly_comp_neg_atTop h)
    (tendsto_neg_atBot_atTop.comp hσ) (tendsto_neg_atBot_atTop.comp hτ)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx₁)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx₀)
    (fun h ↦ hne.symm (funext fun t ↦ by simpa using congrFun h (-t))) (hg.comp_neg hHper)
    (hg'.comp_neg hHper) (hflip hwg) (hflip hwg')
  exact ⟨-e, fun z ↦ by simpa [neg_add_eq_sub, sub_eq_add_neg] using he (-z)⟩

end Uniqueness

end TauCeti.SymplecticForm
