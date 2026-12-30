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
compact sets to a cylinder `v` from `y₋` to `y₊`. The cylinders may solve the Floer equation for
different data, as at converging parameters of a family of data, as long as the end data and the
radius are the same. The ends of `v` need not be those of the `w_n`. This file proves that they are
joined to them by finite chains of connecting trajectories in `B`, along each of which the action
increases strictly:

* from `y₊` to `x₊`, for the data `(J₊, H₊)`
  (`reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop`, in the namespace
  `TauCeti.SymplecticForm`);
* from `x₋` to `y₋`, for the data `(J₋, H₋)`
  (`reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atBot`, in the namespace
  `TauCeti.SymplecticForm`).

So the ends of `v` are joined to those of the `w_n` by a chain for `(J₋, H₋)` at `-∞` and a chain
for `(J₊, H₊)` at `+∞`. At the positive end a cylinder is a Floer half-cylinder, and the statement
is the one for half-cylinders (`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain`). The
reflection `z ↦ -z` exchanges the ends of the cylinder and gives the negative end.

Together with the bounds on the actions and the convergence without loss of action of
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends`, this describes the
ends of the limit of a convergent sequence of cylinders
(`exists_ends_of_tendstoLocallyUniformly_of_mem_floerCylinderSet`, in the namespace
`TauCeti.SymplecticForm`), which is the form used for the finiteness of rigid cylinders.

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
  {ω : SymplecticForm V} {ι : Type*} {J : ι → ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : ι → ℝ × ℝ → V → ℝ} {c : ℕ → ι} {c₀ : ι} {Jm Jp : ℝ → V → AlmostComplexStructure V}
  {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V} {E : ℝ} {u₀ : ℝ × ℝ → V}
  {w : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} {x y : ℝ → V} {L : ℝ≥0}

/-- **Breaking of continuation cylinders at `+∞`.** Let the Floer data `(J_i, Ks_i, Kt_i)` be
smooth, of period one in `t` and cylindrical near the ends, with end data and radius independent of
`i`, and with `J_i` tamed by `ω` on the compact set `B`. Let the suspended vector field of `H₊` be
globally Lipschitz, and let the one-periodic orbits of `H₊` in `B` be nondegenerate. Let Floer
cylinders `w_n` for the data at `c_n`, with values in `B` and energy at most `E`, all with the end
`x` at `+∞`, converge in `C¹` on compact sets to a cylinder `v` for the data at `c₀`, with values in
`B` and with the end `y` at `+∞`. Then `y` and `x` are joined by a finite, possibly empty, chain of
connecting trajectories in `B` of `(H₊, J₊)`, along each of which the action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop
    (hcyl : ∀ i, IsCylindricalNearEnds (J i) (Ks i) (Kt i) Jm Jp Hm Hp R u₀)
    (hKt : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt i)))
    (hJ : ∀ i, ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKtper : ∀ i s t, Kt i (s, t + 1) = Kt i (s, t))
    (hJper : ∀ i s t, J i (s, t + 1) = J i (s, t))
    (hB : IsCompact B) (hJt : ∀ i z, ∀ x ∈ B, ω.Tames (J i z x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hp))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (y 0))
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J (c n)) (Ks (c n)) (Kt (c n)) B E)
    (hv : v ∈ ω.floerCylinderSet (J c₀) (Ks c₀) (Kt c₀) B E)
    (hlim : TendstoLocallyUniformly w v atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atTop)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) y x := by
  obtain ⟨hJe, hH⟩ := (hcyl c₀).contDiff_endData_pos (hJ c₀) (hKt c₀)
  have hHper := (hcyl c₀).periodic_hamiltonian_pos (hKtper c₀)
  have hJeper := (hcyl c₀).periodic_almostComplex_pos (hJper c₀)
  have hJet := (hcyl c₀).tames_almostComplex_pos (hJt c₀)
  -- Beyond `R` the cylinders are half-cylinders.
  have hvc := isFloerHalfCylinder_of_mem_floerCylinderSet (hcyl c₀) hv hvy
  exact reflTransGen_isActionIncreasingConnection_of_tendsto hH hHper hJe hJeper hB hJet hL hnd
    (fun n ↦ isFloerHalfCylinder_of_mem_floerCylinderSet (hcyl _) (hw n) (hwx n)) hvc.end_periodic
    (hvc.end_hasDerivAt (hH.of_le (by simp)) hHper hJe.continuous hB hJet hJeper)
    (hvc.end_mem hB.isClosed)
    (fun s _ ↦ (hlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _))
    (fun s _ ↦ ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
      (.of_forall fun n ↦ contDiff_of_mem_floerCylinderSet (n := 1) (hw n))
      (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim hdlim s) (hvy.tendsto_at 0)
    (hvc.tendsto_hamiltonianAction (hH.of_le (by simp)) hHper hJe.continuous hB hJet hJeper)

/-- **Breaking of continuation cylinders at `-∞`.** The counterpart of
`TauCeti.SymplecticForm.reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop`
for the data `(H₋, J₋)` of the negative end, where the suspended vector field of `H₋` is globally
Lipschitz and its one-periodic orbits in `B` are nondegenerate. If the cylinders `w_n` all have the
end `x` at `-∞`, and their limit `v` has the end `y`, then `x` and `y` are joined by a finite,
possibly empty, chain of connecting trajectories in `B` of `(H₋, J₋)`, along each of which the
action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atBot
    (hcyl : ∀ i, IsCylindricalNearEnds (J i) (Ks i) (Kt i) Jm Jp Hm Hp R u₀)
    (hKt : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt i)))
    (hJ : ∀ i, ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ i s t, Ks i (s, t + 1) = Ks i (s, t))
    (hKtper : ∀ i s t, Kt i (s, t + 1) = Kt i (s, t))
    (hJper : ∀ i s t, J i (s, t + 1) = J i (s, t))
    (hB : IsCompact B) (hJt : ∀ i z, ∀ x ∈ B, ω.Tames (J i z x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension Hm))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (y 0))
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J (c n)) (Ks (c n)) (Kt (c n)) B E)
    (hv : v ∈ ω.floerCylinderSet (J c₀) (Ks c₀) (Kt c₀) B E)
    (hlim : TendstoLocallyUniformly w v atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) x y := by
  have hH := ((hcyl c₀).contDiff_endData_neg (hJ c₀) (hKt c₀)).2
  have hHper := (hcyl c₀).periodic_hamiltonian_neg (hKtper c₀)
  have hKt' (i : ι) (s t : ℝ) : Kt i (-(s, t + 1)) = Kt i (-(s, t)) := by
    simpa [neg_add_eq_sub] using (hKtper i (-s) (-t - 1)).symm
  have hJ' (i : ι) (s t : ℝ) : J i (-(s, t + 1)) = J i (-(s, t)) := by
    simpa [neg_add_eq_sub] using (hJper i (-s) (-t - 1)).symm
  have hrev {f : ℝ × ℝ → V} {z : ℝ → V} (hf : TendstoUniformly (fun s t ↦ f (s, t)) z atBot) :
      TendstoUniformly (fun s t ↦ f (-(s, t))) (fun t ↦ z (-t)) atTop := fun U hU ↦
    (tendsto_neg_atTop_atBot.eventually (hf U hU)).mono fun _ hs t ↦ hs (-t)
  -- The reflected cylinders converge to the reflected limit, and their positive ends are the
  -- reversed negative ends.
  refine (reflTransGen_isActionIncreasingConnection_comp_neg_iff hHper).1
    (reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop
      (fun i ↦ (hcyl i).comp_neg) (w := fun n z ↦ w n (-z)) (v := fun z ↦ v (-z)) (E := E)
      (fun i ↦ (hKt i).uncurry_neg_comp_neg)
      (fun i ↦ (hJ i).comp
        (g := fun p : (ℝ × ℝ) × V ↦ (J i p.1 p.2).toLinearMap.toContinuousLinearMap)
        (contDiff_fst.neg.prodMk contDiff_snd))
      (fun i s t ↦ by rw [hKt' i s t]) hJ' hB (fun i z ↦ hJt i (-z))
      (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL) (fun z hzper hz hzB ↦ ?_)
      (fun n ↦ comp_neg_mem_floerCylinderSet (hKsper _) (hKtper _) (hw n))
      (comp_neg_mem_floerCylinderSet (hKsper _) (hKtper _) hv)
      (hlim.comp _ continuous_neg) ?_ (fun n ↦ hrev (hwx n)) (hrev hvy))
  · -- The orbits of the reversed Hamiltonian are the reversed orbits, so they are nondegenerate.
    refine ω.isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL _ (hH.of_le (by simp))
      hHper hzper hz ?_
    simpa using hnd (fun t ↦ z (-t)) (Periodic.comp_neg hzper)
      (ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_reverse hz) fun t ↦ hzB (-t)
  · have hd (f : ℝ × ℝ → V) : fderiv ℝ (fun z ↦ f (-z)) = fun z ↦ -fderiv ℝ f (-z) :=
      funext (fderiv_comp_neg f)
    simp only [hd]
    exact (hdlim.comp _ continuous_neg).neg

/-- **The ends of a limit of continuation cylinders.** Let the Floer data `(J_i, Ks_i, Kt_i)` be
smooth, of period one in `t` and cylindrical near the ends, with end data and radius independent of
`i`, and with `J_i` tamed by `ω` on the compact set `B`. Let the suspended vector fields of `H₋` and
`H₊` be globally Lipschitz, and let their one-periodic orbits in `B` be nondegenerate. Let Floer
cylinders `w_n` for the data at `c_n`, with values in `B` and energy at most `E`, converge in `C¹`
on compact sets to a cylinder `v` for the data at `c₀`, and let the points `w_n(s, 0)` tend to
`x₋(0)` and `x₊(0)` as `s → ∓∞`, for orbits `x₋` of `H₋` and `x₊` of `H₊`.

Then the loops of the `w_n` converge uniformly to `x₋` and `x₊` at the ends, and those of `v` to
one-periodic orbits `y₋` of `H₋` and `y₊` of `H₊` in `B`. The actions satisfy
`A(x₋) ≤ A(y₋) ≤ A(x₋) + E` and `A(x₊) - E ≤ A(y₊) ≤ A(x₊)`, where `E` stands for `max E 0`, and
finite chains of connecting trajectories in `B` along which the action increases run from `x₋` to
`y₋` and from `y₊` to `x₊`. If `A(y₋) = A(x₋)` and `A(y₊) = A(x₊)`, then `y₋ = x₋`, `y₊ = x₊` and
`w_n → v` uniformly. -/
theorem exists_ends_of_tendstoLocallyUniformly_of_mem_floerCylinderSet {Lm Lp : ℝ≥0}
    (hcyl : ∀ i, IsCylindricalNearEnds (J i) (Ks i) (Kt i) Jm Jp Hm Hp R u₀)
    (hKs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Ks i)))
    (hKt : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt i)))
    (hJ : ∀ i, ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ i s t, Ks i (s, t + 1) = Ks i (s, t))
    (hKtper : ∀ i s t, Kt i (s, t + 1) = Kt i (s, t))
    (hJper : ∀ i s t, J i (s, t + 1) = J i (s, t))
    (hB : IsCompact B) (hJt : ∀ i z, ∀ x ∈ B, ω.Tames (J i z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    {xm xp : ℝ → V} (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J (c n)) (Ks (c n)) (Kt (c n)) B E)
    (hv : v ∈ ω.floerCylinderSet (J c₀) (Ks c₀) (Kt c₀) B E)
    (hlim : TendstoLocallyUniformly w v atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
    (hwm : ∀ n, Tendsto (fun s ↦ w n (s, 0)) atBot (𝓝 (xm 0)))
    (hwp : ∀ n, Tendsto (fun s ↦ w n (s, 0)) atTop (𝓝 (xp 0))) :
    (∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xm atBot) ∧
    (∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xp atTop) ∧
    ∃ ym yp : ℝ → V,
      (Periodic ym 1 ∧ (∀ t, HasDerivAt ym (ω.hamiltonianVectorField (Hm t) (ym t)) t) ∧
        (∀ t, ym t ∈ B) ∧ TendstoUniformly (fun s t ↦ v (s, t)) ym atBot ∧
        ω.hamiltonianAction Hm ym ∈
          Icc (ω.hamiltonianAction Hm xm) (ω.hamiltonianAction Hm xm + max E 0) ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) xm ym) ∧
      (Periodic yp 1 ∧ (∀ t, HasDerivAt yp (ω.hamiltonianVectorField (Hp t) (yp t)) t) ∧
        (∀ t, yp t ∈ B) ∧ TendstoUniformly (fun s t ↦ v (s, t)) yp atTop ∧
        ω.hamiltonianAction Hp yp ∈
          Icc (ω.hamiltonianAction Hp xp - max E 0) (ω.hamiltonianAction Hp xp) ∧
        Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) yp xp) ∧
      (ω.hamiltonianAction Hm xm = ω.hamiltonianAction Hm ym →
        ω.hamiltonianAction Hp xp = ω.hamiltonianAction Hp yp →
          ym = xm ∧ yp = xp ∧ TendstoUniformly w v atTop) := by
  have hwm' (n : ℕ) := tendstoUniformly_atBot_of_mem_floerCylinderSet (hcyl _) (hKs _) (hKt _)
    (hJ _) (hKsper _) (hKtper _) (hJper _) hB (hJt _) hLm (hw n) hxm (hwm n)
  have hwp' (n : ℕ) := tendstoUniformly_atTop_of_mem_floerCylinderSet (hcyl _) (hKs _) (hKt _)
    (hJ _) (hKsper _) (hKtper _) (hJper _) hB (hJt _) hLp (hw n) hxp (hwp n)
  obtain ⟨ym, hymper, hym, hymB, hvm⟩ :=
    exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet (hcyl _) (hKs _) (hKt _) (hJ _)
      (hKsper _) (hKtper _) (hJper _) hB (hJt _) hLm hndm hv
  obtain ⟨yp, hypper, hyp, hypB, hvp⟩ :=
    exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet (hcyl _) (hKs _) (hKt _) (hJ _)
      (hKsper _) (hKtper _) (hJper _) hB (hJt _) hLp hndp hv
  exact ⟨hwm', hwp', ym, yp, ⟨hymper, hym, hymB, hvm,
      hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atBot hcyl hKs hKt hJ hKsper hKtper hB
        hJt hw hv hlim hdlim hxm hym hwm' hvm,
      reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atBot hcyl hKt hJ hKsper
        hKtper hJper hB hJt hLm hndm hw hv hlim hdlim hwm' hvm⟩,
    ⟨hypper, hyp, hypB, hvp,
      hamiltonianAction_mem_Icc_of_tendstoLocallyUniformly_atTop hcyl hKs hKt hJ hKsper hKtper hB
        hJt hw hv hlim hdlim hxp hyp hwp' hvp,
      reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop hcyl hKt hJ hKtper
        hJper hB hJt hLp hndp hw hv hlim hdlim hwp' hvp⟩,
    eq_and_eq_and_tendstoUniformly_of_hamiltonianAction_eq hcyl hKs hKt hJ hKsper hKtper hJper hB
      hJt hw hv hlim hdlim hLm hLp hndm hndp hxm hxp hym hyp hwm' hwp' hvm hvp⟩

end TauCeti.SymplecticForm
