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
import TauCeti.Analysis.Calculus.FDeriv.TranslateLimit
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Reflection
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Chain
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Reflection
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift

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
  (`reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop`);
* from `x₋` to `y₋`, for the data `(J₋, H₋)`
  (`reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atBot`).

These are the case `R_n = 0` of the same statements for translates: if the `w_n` are cylindrical
with the end data `(J₊, H₊)` beyond `R_n + R` and their translates `w_n(· + R_n, ·)` converge to
`v`, then `y₊` and `x₊` are joined by such a chain
(`reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_add_atTop`), and
similarly at `-∞` for the translates `w_n(· - R_n, ·)`
(`reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_sub_atBot`). The radii
`R_n` may tend to infinity, as for cylinders of concatenated data.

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

section Translates

variable {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {S : ℝ} {R : ℕ → ℝ}
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hB : IsCompact B) (hJt : ∀ t, ∀ x ∈ B, ω.Tames (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))

include hH hHper hJ hJper hB hJt hL hnd

/-- **Breaking of translates of continuation cylinders at `+∞`.** Let `H` be smooth and
one-periodic, with globally Lipschitz suspended Hamiltonian vector field, and let `J` be smooth,
one-periodic and tamed by `ω` on the compact set `B`, in which all one-periodic orbits of `H` are
nondegenerate. Let `w_n` be Floer cylinders in `B` of energy at most `E`, all with the end `x` at
`+∞`, for data with the positive end data `(J, H)` beyond `R_n + S`. If their translates
`w_n(· + R_n, ·)` converge in `C¹` on compact sets to a Floer cylinder `v` in `B` of energy at most
`E` with the end `y` at `+∞`, for data with the positive end data `(J, H)` beyond `S`, then `y` and
`x` are joined by a finite, possibly empty, chain of connecting trajectories in `B` of `(H, J)`,
along each of which the action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_add_atTop
    {J₂ : ℝ × ℝ → V → AlmostComplexStructure V} {Ks₂ Kt₂ : ℝ × ℝ → V → ℝ}
    {J' : ℕ → ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℕ → ℝ × ℝ → V → ℝ}
    {Jm Jm' : ℝ → V → AlmostComplexStructure V} {Hm Hm' : ℝ → V → ℝ} {u₀ u₀' : ℝ × ℝ → V}
    (hcyl₂ : IsCylindricalNearEnds J₂ Ks₂ Kt₂ Jm J Hm H S u₀)
    (hcyl' : ∀ n, IsCylindricalNearEnds (J' n) (Ks' n) (Kt' n) Jm' J Hm' H (R n + S) u₀')
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J' n) (Ks' n) (Kt' n) B E) {x y : ℝ → V}
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atTop)
    (hv : v ∈ ω.floerCylinderSet J₂ Ks₂ Kt₂ B E)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop)
    (hlim : TendstoLocallyUniformly (fun n z ↦ w n (z + (R n, 0))) v atTop)
    (hdlim : TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w n) (z + (R n, 0))) (fderiv ℝ v)
      atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) y x := by
  have hvc := isFloerHalfCylinder_of_mem_floerCylinderSet hcyl₂ hv hvy
  have hw' (n : ℕ) : ω.IsFloerHalfCylinder H J B E S x fun z ↦ w n (z + (R n, 0)) := by
    simpa only [add_sub_cancel_left] using (isFloerHalfCylinder_of_mem_floerCylinderSet (hcyl' n)
      (hw n) (hwx n)).comp_add_right (R n)
  have hH1 : ContDiff ℝ 1 (uncurry H) := hH.of_le (by simp)
  refine reflTransGen_isActionIncreasingConnection_of_tendsto hH hHper hJ hJper hB hJt hL hnd hw'
    (v := v) hvc.end_periodic (hvc.end_hasDerivAt hH1 hHper hJ.continuous hB hJt hJper)
    (hvc.end_mem hB.isClosed) (fun s _ ↦ hlim.tendsto_at (s, 0)) (fun s _ ↦ ?_) (hvy.tendsto_at 0)
    (hvc.tendsto_hamiltonianAction hH1 hHper hJ.continuous hB hJt hJper)
  refine ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
    (.of_forall fun n ↦ ?_) (contDiff_of_mem_floerCylinderSet (n := 1) hv) hlim ?_ s
  · exact (contDiff_of_mem_floerCylinderSet (n := 1) (hw n)).comp (by fun_prop)
  · exact hdlim.congr fun n z ↦ (fderiv_comp_add_right _).symm

/-- **Breaking of translates of continuation cylinders at `-∞`.** The counterpart of
`reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_add_atTop` (in the
namespace `TauCeti.SymplecticForm`) at the negative end, for data with `K_s` and `K_t` of period one
in `t`. If Floer cylinders `w_n`
with the end `x` at `-∞`, for data with the negative end data `(J, H)` below `-(R_n + S)`, have
translates `w_n(· - R_n, ·)` that converge in `C¹` on compact sets to a Floer cylinder `v` with the
end `y` at `-∞`, for data with the negative end data `(J, H)` below `-S`, then `x` and `y` are
joined by a finite, possibly empty, chain of connecting trajectories in `B` of `(H, J)`, along each
of which the action increases strictly. -/
theorem reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_sub_atBot
    {J₂ : ℝ × ℝ → V → AlmostComplexStructure V} {Ks₂ Kt₂ : ℝ × ℝ → V → ℝ}
    {J' : ℕ → ℝ × ℝ → V → AlmostComplexStructure V} {Ks' Kt' : ℕ → ℝ × ℝ → V → ℝ}
    {Jp Jp' : ℝ → V → AlmostComplexStructure V} {Hp Hp' : ℝ → V → ℝ} {u₀ u₀' : ℝ × ℝ → V}
    (hcyl₂ : IsCylindricalNearEnds J₂ Ks₂ Kt₂ J Jp H Hp S u₀)
    (hKs₂ : ∀ s t, Ks₂ (s, t + 1) = Ks₂ (s, t)) (hKt₂ : ∀ s t, Kt₂ (s, t + 1) = Kt₂ (s, t))
    (hcyl' : ∀ n, IsCylindricalNearEnds (J' n) (Ks' n) (Kt' n) J Jp' H Hp' (R n + S) u₀')
    (hKs' : ∀ n s t, Ks' n (s, t + 1) = Ks' n (s, t))
    (hKt' : ∀ n s t, Kt' n (s, t + 1) = Kt' n (s, t))
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J' n) (Ks' n) (Kt' n) B E) {x y : ℝ → V}
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) x atBot)
    (hv : v ∈ ω.floerCylinderSet J₂ Ks₂ Kt₂ B E)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot)
    (hlim : TendstoLocallyUniformly (fun n z ↦ w n (z - (R n, 0))) v atTop)
    (hdlim : TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w n) (z - (R n, 0))) (fderiv ℝ v)
      atTop) :
    Relation.ReflTransGen (ω.IsActionIncreasingConnection H J B) x y := by
  obtain ⟨hlim', hdlim'⟩ := hlim.comp_neg_add_and_fderiv_of_comp_sub hdlim
  -- The reflected cylinders have the reversed negative end as their positive end.
  exact (reflTransGen_isActionIncreasingConnection_comp_neg_iff hHper).1
    (reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_add_atTop
      (J := fun t ↦ J (-t)) (w := fun n ζ ↦ w n (-ζ)) (v := fun ζ ↦ v (-ζ)) (R := R)
      hH.uncurry_neg_comp_neg ((Periodic.comp_neg hHper).comp Neg.neg)
      (hJ.comp (contDiff_fst.neg.prodMk contDiff_snd)) (Periodic.comp_neg hJper) hB
      (fun t ↦ hJt (-t)) (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL)
      (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL _
        (hH.of_le (by simp)) hHper hnd)
      hcyl₂.comp_neg (fun n ↦ (hcyl' n).comp_neg)
      (fun n ↦ comp_neg_mem_floerCylinderSet (hKs' n) (hKt' n) (hw n))
      (fun n ↦ tendstoUniformly_atBot_iff_atTop_comp_neg.1 (hwx n))
      (comp_neg_mem_floerCylinderSet hKs₂ hKt₂ hv)
      (tendstoUniformly_atBot_iff_atTop_comp_neg.1 hvy) hlim' hdlim')

end Translates

/-- **The first trajectory broken off continuation cylinders at `+∞`.** Let the Floer data
`(J_i, Ks_i, Kt_i)` be smooth, of period one in `t` and cylindrical near the ends, with end data and
radius independent of `i`, and with `J_i` tamed by `ω` on the compact set `B`. Let the suspended
vector field of `H₊` be globally Lipschitz, and let the one-periodic orbits of `H₊` in `B` be
nondegenerate. Let Floer cylinders `w_n` for the data at `c_n`, with values in `B` and energy at
most `E`, all with the end `x` at `+∞`, converge in `C¹` on compact sets to a cylinder `v` for the
data at `c₀`, with values in `B` and with the end `y` at `+∞`.

If `y ≠ x`, then there are an orbit `y₁` of `H₊` of larger action than `y`, a connecting trajectory
`g` of `(H₊, J₊)` in `B` from `y` to `y₁`, and shifts `σ_n → ∞` such that, along a subsequence, the
translates `w_n(· + (σ_n, 0))` converge to `g` in `C¹` on compact sets. The orbits `y₁` and `x` are
joined by a finite, possibly empty, chain of connecting trajectories in `B`, along each of which the
action increases strictly. -/
theorem exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atTop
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
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop) (hne : y ≠ x) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ) (y₁ : ℝ → V) (g : ℝ × ℝ → V), StrictMono φ ∧
      Tendsto σ atTop atTop ∧
      ω.IsActionIncreasingConnection Hp Jp B y y₁ ∧ ω.IsConnectingTrajectory Hp Jp B y y₁ g ∧
      TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
      TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g) atTop ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection Hp Jp B) y₁ x := by
  obtain ⟨hJe, hH⟩ := (hcyl c₀).contDiff_endData_pos (hJ c₀) (hKt c₀)
  have hHper := (hcyl c₀).periodic_hamiltonian_pos (hKtper c₀)
  have hJeper := (hcyl c₀).periodic_almostComplex_pos (hJper c₀)
  have hJet := (hcyl c₀).tames_almostComplex_pos (hJt c₀)
  -- Beyond `R` the cylinders are half-cylinders.
  have hvc := isFloerHalfCylinder_of_mem_floerCylinderSet (hcyl c₀) hv hvy
  have hy := hvc.end_hasDerivAt (hH.of_le (by simp)) hHper hJe.continuous hB hJet hJeper
  obtain ⟨φ, σ, y₁, g, hφ, hσ, hy₁, hg, hlt, hconv, hdconv, h⟩ :=
    exists_subseq_tendstoLocallyUniformly_isConnectingTrajectory_of_ne hH hHper hJe hJeper hB hJet
    hL hnd (fun n ↦ isFloerHalfCylinder_of_mem_floerCylinderSet (hcyl _) (hw n) (hwx n))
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
  -- These are the translates by `0`.
  have h0 (z : ℝ × ℝ) : z = z + ((0 : ℝ), (0 : ℝ)) := by rw [Prod.mk_zero_zero, add_zero]
  exact reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_add_atTop hH
    ((hcyl c₀).periodic_hamiltonian_pos (hKtper c₀)) hJe
    ((hcyl c₀).periodic_almostComplex_pos (hJper c₀)) hB
    ((hcyl c₀).tames_almostComplex_pos (hJt c₀))
    hL hnd (hcyl c₀) (R := fun _ ↦ 0) (fun n ↦ by simpa only [zero_add] using hcyl (c n)) hw hwx hv
    hvy (hlim.congr fun n z ↦ congrArg (w n) (h0 z))
    (hdlim.congr fun n z ↦ congrArg (fderiv ℝ (w n)) (h0 z))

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
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot) (hne : y ≠ x) :
    ∃ (φ : ℕ → ℕ) (σ : ℕ → ℝ) (y₁ : ℝ → V) (g : ℝ × ℝ → V), StrictMono φ ∧
      Tendsto σ atTop atBot ∧
      ω.IsActionIncreasingConnection Hm Jm B y₁ y ∧ ω.IsConnectingTrajectory Hm Jm B y₁ y g ∧
      TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
      TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g) atTop ∧
      Relation.ReflTransGen (ω.IsActionIncreasingConnection Hm Jm B) x y₁ := by
  have hH := ((hcyl c₀).contDiff_endData_neg (hJ c₀) (hKt c₀)).2
  have hHper := (hcyl c₀).periodic_hamiltonian_neg (hKtper c₀)
  have hd (f : ℝ × ℝ → V) (z : ℝ × ℝ) : fderiv ℝ (fun z ↦ f (-z)) z = -fderiv ℝ f (-z) :=
    fderiv_comp_neg f z
  -- The reflected cylinders converge to the reflected limit, and their positive ends are the
  -- reversed negative ends.
  obtain ⟨φ, σ, y₁, g, hφ, hσ, hyy₁, hg, hconv, hdconv, h⟩ :=
    exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atTop
      (fun i ↦ (hcyl i).comp_neg) (w := fun n z ↦ w n (-z)) (v := fun z ↦ v (-z)) (E := E)
      (fun i ↦ (hKt i).uncurry_neg_comp_neg) (fun i ↦ contDiff_almostComplex_comp_neg (hJ i))
      (fun i s ↦ Periodic.comp_neg (f := fun t y ↦ -Kt i (-s, t) y) fun t ↦ by simp only [hKtper])
      (fun i s ↦ Periodic.comp_neg (f := fun t ↦ J i (-s, t)) (hJper i (-s))) hB
      (fun i z ↦ hJt i (-z))
      (ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL)
      (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL _
        (hH.of_le (by simp)) hHper hnd)
      (fun n ↦ comp_neg_mem_floerCylinderSet (hKsper _) (hKtper _) (hw n))
      (comp_neg_mem_floerCylinderSet (hKsper _) (hKtper _) hv) (hlim.comp _ continuous_neg)
      (by simp only [funext (hd _)]; exact (hdlim.comp _ continuous_neg).neg)
      (fun n ↦ tendstoUniformly_atBot_iff_atTop_comp_neg.1 (hwx n))
      (tendstoUniformly_atBot_iff_atTop_comp_neg.1 hvy)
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
  obtain ⟨hJe, hH⟩ := (hcyl c₀).contDiff_endData_neg (hJ c₀) (hKt c₀)
  -- These are the translates by `0`.
  have h0 (z : ℝ × ℝ) : z = z - ((0 : ℝ), (0 : ℝ)) := by rw [Prod.mk_zero_zero, sub_zero]
  exact reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_comp_sub_atBot hH
    ((hcyl c₀).periodic_hamiltonian_neg (hKtper c₀)) hJe
    ((hcyl c₀).periodic_almostComplex_neg (hJper c₀)) hB
    ((hcyl c₀).tames_almostComplex_neg (hJt c₀))
    hL hnd (hcyl c₀) (hKsper c₀) (hKtper c₀) (R := fun _ ↦ 0)
    (fun n ↦ by simpa only [zero_add] using hcyl (c n)) (fun n ↦ hKsper (c n))
    (fun n ↦ hKtper (c n)) hw hwx hv hvy (hlim.congr fun n z ↦ congrArg (w n) (h0 z))
    (hdlim.congr fun n z ↦ congrArg (fderiv ℝ (w n)) (h0 z))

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

section Uniqueness

variable {ι : Type*} {J : ι → ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ι → ℝ × ℝ → V → ℝ}
  {l : Filter ι} [l.NeBot] {w : ι → ℝ × ℝ → V}
  {σ τ : ι → ℝ} {x₀ x₁ : ℝ → V} {g g' : ℝ × ℝ → V}

/-- **The trajectory broken off at `+∞` is unique up to translation.** Let the Floer data
`(J_k, K_{s,k}, K_{t,k})` be smooth, with `K_{t,k}` of period one in `t`, and cylindrical near the
ends, with radius and end data independent of `k`, and with `J_k` tamed by `ω` on the compact set
`B`. Let `w_k` be, for large `k`, a Floer cylinder for the `k`-th data with values in `B`, energy at
most `E` and the end `x` at `+∞`, where `E` and `x` do not depend on `k`. Suppose that for shifts
`σ_k → ∞` and `τ_k → ∞` the translates `w_k(· + (σ_k, 0))` and `w_k(· + (τ_k, 0))` converge locally
uniformly to connecting trajectories `g` and `g'` of `(H₊, J₊)`, both from the orbit `x₀` to the
orbit `x₁ ≠ x₀`. Then `g'` is a translate of `g`. -/
theorem exists_eq_comp_add_of_mem_floerCylinderSet_atTop
    (hcyl : ∀ k, IsCylindricalNearEnds (J k) (Ks k) (Kt k) Jm Jp Hm Hp R u₀)
    (hKt : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt k)))
    (hJ : ∀ k, ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J k p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKtper : ∀ k s t, Kt k (s, t + 1) = Kt k (s, t))
    (hB : IsCompact B) (hJt : ∀ k z, ∀ x ∈ B, ω.Tames (J k z x))
    (hw : ∀ᶠ k in l, w k ∈ ω.floerCylinderSet (J k) (Ks k) (Kt k) B E)
    (hwx : ∀ᶠ k in l, TendstoUniformly (fun s t ↦ w k (s, t)) x atTop)
    (hσ : Tendsto σ l atTop) (hτ : Tendsto τ l atTop)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hp t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hp t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (hg : ω.IsConnectingTrajectory Hp Jp B x₀ x₁ g)
    (hg' : ω.IsConnectingTrajectory Hp Jp B x₀ x₁ g')
    (hwg : TendstoLocallyUniformly (fun k z ↦ w k (z + (σ k, 0))) g l)
    (hwg' : TendstoLocallyUniformly (fun k z ↦ w k (z + (τ k, 0))) g' l) :
    ∃ e, ∀ z, g' z = g (z + (e, 0)) := by
  obtain ⟨k₀⟩ := l.nonempty_of_neBot
  obtain ⟨hJe, hH⟩ := (hcyl k₀).contDiff_endData_pos (hJ k₀) (hKt k₀)
  exact exists_eq_comp_add_of_tendstoLocallyUniformly_comp_add hH
    ((hcyl k₀).periodic_hamiltonian_pos (hKtper k₀)) hJe hB
    ((hcyl k₀).tames_almostComplex_pos (hJt k₀))
    ((hw.and hwx).mono fun k h ↦ isFloerHalfCylinder_of_mem_floerCylinderSet (hcyl k) h.1 h.2) hσ hτ
    hx₀ hx₁ hne hg hg' hwg hwg'

/-- **The trajectory broken off at `-∞` is unique up to translation.** The counterpart of
`TauCeti.SymplecticForm.exists_eq_comp_add_of_mem_floerCylinderSet_atTop` for the data `(H₋, J₋)` of
the negative end, for maps `w_k` that are, for large `k`, Floer cylinders for the `k`-th data with
the common end `x` at `-∞`, and shifts `σ_k → -∞` and `τ_k → -∞`. -/
theorem exists_eq_comp_add_of_mem_floerCylinderSet_atBot
    (hcyl : ∀ k, IsCylindricalNearEnds (J k) (Ks k) (Kt k) Jm Jp Hm Hp R u₀)
    (hKt : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt k)))
    (hJ : ∀ k, ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J k p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ k s t, Ks k (s, t + 1) = Ks k (s, t))
    (hKtper : ∀ k s t, Kt k (s, t + 1) = Kt k (s, t))
    (hB : IsCompact B) (hJt : ∀ k z, ∀ x ∈ B, ω.Tames (J k z x))
    (hw : ∀ᶠ k in l, w k ∈ ω.floerCylinderSet (J k) (Ks k) (Kt k) B E)
    (hwx : ∀ᶠ k in l, TendstoUniformly (fun s t ↦ w k (s, t)) x atBot)
    (hσ : Tendsto σ l atBot) (hτ : Tendsto τ l atBot)
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (Hm t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (Hm t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (hg : ω.IsConnectingTrajectory Hm Jm B x₀ x₁ g)
    (hg' : ω.IsConnectingTrajectory Hm Jm B x₀ x₁ g')
    (hwg : TendstoLocallyUniformly (fun k z ↦ w k (z + (σ k, 0))) g l)
    (hwg' : TendstoLocallyUniformly (fun k z ↦ w k (z + (τ k, 0))) g' l) :
    ∃ e, ∀ z, g' z = g (z + (e, 0)) := by
  obtain ⟨k₀⟩ := l.nonempty_of_neBot
  have hHper := (hcyl k₀).periodic_hamiltonian_neg (hKtper k₀)
  have hflip {ρ : ι → ℝ} {f : ℝ × ℝ → V}
      (h : TendstoLocallyUniformly (fun k z ↦ w k (z + (ρ k, 0))) f l) :
      TendstoLocallyUniformly (fun k z ↦ w k (-(z + (-ρ k, 0)))) (fun z ↦ f (-z)) l :=
    (h.comp _ continuous_neg).congr fun k z ↦ by simp [neg_add_eq_sub, sub_eq_add_neg]
  -- The reflected cylinders have the end `x(-t)` at `+∞`, and their translates by `-σ_k` converge
  -- to the reflection of `g`.
  obtain ⟨e, he⟩ := exists_eq_comp_add_of_mem_floerCylinderSet_atTop (fun k ↦ (hcyl k).comp_neg)
    (w := fun k z ↦ w k (-z)) (x := fun t ↦ x (-t)) (E := E)
    (fun k ↦ (hKt k).uncurry_neg_comp_neg) (fun k ↦ contDiff_almostComplex_comp_neg (hJ k))
    (fun k s ↦ Periodic.comp_neg (f := fun t y ↦ -Kt k (-s, t) y) fun t ↦ by simp only [hKtper]) hB
    (fun k z ↦ hJt k (-z))
    (hw.mono fun k h ↦ comp_neg_mem_floerCylinderSet (hKsper k) (hKtper k) h)
    (hwx.mono fun _ h ↦ tendstoUniformly_atBot_iff_atTop_comp_neg.1 h)
    (tendsto_neg_atBot_atTop.comp hσ) (tendsto_neg_atBot_atTop.comp hτ)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx₁)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx₀)
    (fun h ↦ hne.symm (funext fun t ↦ by simpa using congrFun h (-t))) (hg.comp_neg hHper)
    (hg'.comp_neg hHper) (hflip hwg) (hflip hwg')
  exact ⟨-e, fun z ↦ by simpa [neg_add_eq_sub, sub_eq_add_neg] using he (-z)⟩

end Uniqueness

end TauCeti.SymplecticForm
