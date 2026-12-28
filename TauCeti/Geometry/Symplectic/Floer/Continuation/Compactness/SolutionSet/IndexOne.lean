/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite

/-!
# Continuation cylinders of index one break at most once

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, with smooth Floer data that are of period one in `t` and cylindrical near the ends,
with end data `(J₋, H₋)` and `(J₊, H₊)`, and with `J` compatible with `ω`. Let `B` be a compact set.
Suppose that the suspended Hamiltonian vector fields of `H₋` and `H₊`
(`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are globally Lipschitz, that the
one-periodic orbits of `H₋` and `H₊` in `B` are nondegenerate, and that the data are regular.

Let `w_n` be Floer cylinders in `B` of energy at most `E` from an orbit `x₋` of `H₋` to an orbit
`x₊` of `H₊` with `CZ(x₊) = CZ(x₋) + 1`. The main theorem
(`exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_eq_add_one`, in the namespace
`TauCeti.SymplecticForm`) says that a subsequence converges in `C¹` on compact sets to a Floer
cylinder `v` in `B`, and that one of three things happens:

* `v` runs from `x₋` to `x₊`, and the convergence is uniform on the whole cylinder;
* `v` runs from an orbit `y` of `H₋` with `CZ(y) = CZ(x₊)` to `x₊`, and there is a connecting
  trajectory of `(H₋, J₋)` in `B` from `x₋` to `y`;
* `v` runs from `x₋` to an orbit `y` of `H₊` with `CZ(x₋) = CZ(y)`, and there is a connecting
  trajectory of `(H₊, J₊)` in `B` from `y` to `x₊`.

In the last two cases `v` joins orbits of the same index, so it is one of the finitely many
cylinders counted by the continuation map, and its linearized operator is bijective
(`TauCeti.SymplecticForm.bijective_floerSobolevOperator_of_mem_floerCylinderSet`). The connecting
trajectory is one of those counted by a Floer differential. So the possible limits of a
one-dimensional family of continuation cylinders that are not in the family are the terms of
`∂ ∘ Φ` and `Φ ∘ ∂`, for the continuation map `Φ`.

The theorem gives the existence of the connecting trajectory. That translates of the `w_n` converge
to it is not stated here.

For the proof, the ends of `v` are joined to `x₋` and `x₊` by chains of connecting trajectories
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain`), each member of
which raises the index by at least one, and `v` does not lower the index. So the two chains
together have at most one member.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Filter Function Set
open scoped Topology NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **A chain of trajectories along which the index rises by at most one is a single trajectory.**
For regular data, if two different orbits `y` and `x` are joined by a finite chain of connecting
trajectories in `K` and the Conley–Zehnder index of `x` is at most that of `y` plus one, then the
index of `x` is that of `y` plus one, and there is a connecting trajectory in `K` from `y` to
`x`. -/
private theorem index_eq_add_one_and_exists_of_reflTransGen {H : ℝ → F → ℝ}
    {J : ℝ → F → AlmostComplexStructure F} {K : Set F} {L : ℝ≥0}
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    {x y : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t)
    (h : Relation.ReflTransGen (ω.IsActionIncreasingConnection H J K) y x) (hne : y ≠ x)
    (hle : ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) ≤
      ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1) :
    ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) =
      ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 ∧
      ∃ g, ω.IsConnectingTrajectory H J K y x g := by
  have hchain {a b : ℝ → F} (ha : ∀ t, HasDerivAt a (ω.hamiltonianVectorField (H t) (a t)) t)
      (hb : ∀ t, HasDerivAt b (ω.hamiltonianVectorField (H t) (b t)) t)
      (hab : Relation.ReflTransGen (ω.IsActionIncreasingConnection H J K) a b) :=
    eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hH hHper hJ hJper hK hJc hL hnd
      hreg hb ha hab
  refine ⟨hle.antisymm ((hchain hy hx h).resolve_left hne), ?_⟩
  obtain rfl | ⟨z, hyz, hzx⟩ := h.cases_head
  · exact absurd rfl hne
  -- The first member raises the index by one, so nothing is left for the rest of the chain.
  have h₁ := (hchain hy hyz.hasDerivAt_right (.single hyz)).resolve_left hyz.ne
  obtain rfl | h₂ := hchain hyz.hasDerivAt_right hx hzx
  · exact hyz.exists_isConnectingTrajectory
  · linarith

variable {J : ℝ × ℝ → F → AlmostComplexStructure F}
  {Ks Kt : ℝ × ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ}
  {B : Set F} {E : ℝ} {u₀ : ℝ × ℝ → F} {Lm Lp : ℝ≥0} {xm xp : ℝ → F}

/-- **Continuation cylinders of index one break at most once.** Let `ω = Im ⟪·, ·⟫`, and let the
Floer data be smooth, of period one in `t` and cylindrical near the ends, with `J` compatible with
`ω`. Let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let the
one-periodic orbits of `H₋` and `H₊` in the compact set `B` be nondegenerate.

Suppose that the data are regular: the linearized operator on `W^{1,2}` of every Floer cylinder in
`B` of energy at most `E` is surjective (`hreg`), and so is that of every nonstationary connecting
trajectory in `B` for `(H₋, J₋)` (`hregm`) and for `(H₊, J₊)` (`hregp`).

Let `x₋` and `x₊` be orbits of `H₋` and `H₊` such that the Conley–Zehnder index of `x₊` is that of
`x₋` plus one, and let `w_n` be Floer cylinders in `B` of energy at most `E` from `x₋` to `x₊`. Then
a subsequence converges in `C¹` on compact sets to a Floer cylinder `v` in `B` of energy at most
`E`. Either `v` runs from `x₋` to `x₊` and the convergence is uniform, or `v` runs from `y` to `x₊`
for an orbit `y` of `H₋` with the index of `x₊` that is joined to `x₋` by a connecting trajectory
from `x₋` to `y`, or `v` runs from `x₋` to `y` for an orbit `y` of `H₊` with the index of `x₋` that
is joined to `x₊` by a connecting trajectory from `y` to `x₊`. -/
theorem exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_eq_add_one
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hreg : ∀ u ∈ ω.floerCylinderSet J Ks Kt B E, Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hindex : ω.orbitConleyZehnderIndex hHp
        (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) =
      ω.orbitConleyZehnderIndex hHm
        (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) + 1)
    {w : ℕ → ℝ × ℝ → F} (hw : ∀ n, w n ∈ ω.floerCylinderSet J Ks Kt B E)
    (hwm : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xm atBot)
    (hwp : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xp atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v ∈ ω.floerCylinderSet J Ks Kt B E,
      TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
      TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop ∧
      ((TendstoUniformly (fun s t ↦ v (s, t)) xm atBot ∧
          TendstoUniformly (fun s t ↦ v (s, t)) xp atTop ∧
          TendstoUniformly (fun n ↦ w (φ n)) v atTop) ∨
        (∃ (y : ℝ → F) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t),
          ω.orbitConleyZehnderIndex hHm
              (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) =
            ω.orbitConleyZehnderIndex hHp
              (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) ∧
          (∃ g, ω.IsConnectingTrajectory Hm Jm B xm y g) ∧
          TendstoUniformly (fun s t ↦ v (s, t)) y atBot ∧
          TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) ∨
        ∃ (y : ℝ → F) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t),
          ω.orbitConleyZehnderIndex hHm
              (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) =
            ω.orbitConleyZehnderIndex hHp
              (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) ∧
          (∃ g, ω.IsConnectingTrajectory Hp Jp B y xp g) ∧
          TendstoUniformly (fun s t ↦ v (s, t)) xm atBot ∧
          TendstoUniformly (fun s t ↦ v (s, t)) y atTop) := by
  have hJt (z : ℝ × ℝ) (x : F) (_ : x ∈ B) : ω.Tames (J z x) := (hJc z x).tames
  obtain ⟨φ, hφ, v, hv, hlim, hdlim⟩ := exists_subseq_tendstoLocallyUniformly_floerCylinderSet hKs
    hKt hJ hKsper hKtper hB hJt hw
  obtain ⟨ym, hymper, hym, hymB, hvm⟩ :=
    exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper
      hJper hB hJt hLm hndm hv
  obtain ⟨yp, hypper, hyp, hypB, hvp⟩ :=
    exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper
      hJper hB hJt hLp hndp hv
  refine ⟨φ, hφ, v, hv, hlim, hdlim, ?_⟩
  -- Chains of trajectories join `x₋` to `y₋` and `y₊` to `x₊`, and each raises the index.
  obtain ⟨hJm₂, hHm₃⟩ := hcyl.contDiff_endData_neg (n := 2) (m := 3) (hJ.of_le (by simp))
    (hKt.of_le (by simp))
  obtain ⟨hJp₂, hHp₃⟩ := hcyl.contDiff_endData_pos (n := 2) (m := 3) (hJ.of_le (by simp))
    (hKt.of_le (by simp))
  have hHmper := hcyl.periodic_hamiltonian_neg hKtper
  have hHpper := hcyl.periodic_hamiltonian_pos hKtper
  have hJmper := hcyl.periodic_almostComplex_neg hJper
  have hJpper := hcyl.periodic_almostComplex_pos hJper
  have hJmc (t : ℝ) (x : F) := hcyl.compatible_almostComplex_neg (B := univ) (fun z x _ ↦ hJc z x)
    t x (mem_univ x)
  have hJpc (t : ℝ) (x : F) := hcyl.compatible_almostComplex_pos (B := univ) (fun z x _ ↦ hJc z x)
    t x (mem_univ x)
  have hcm := reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atBot hcyl hKt hJ
    hKsper hKtper hJper hB hJt hLm hndm (fun n ↦ hw (φ n)) hv hlim hdlim (fun n ↦ hwm (φ n)) hvm
  have hcp := reflTransGen_isActionIncreasingConnection_of_tendstoLocallyUniformly_atTop hcyl hKt hJ
    hKtper hJper hB hJt hLp hndp (fun n ↦ hw (φ n)) hv hlim hdlim (fun n ↦ hwp (φ n)) hvp
  have hm := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hHm₃ hHmper hJm₂ hJmper hB
    hJmc hLm hndm hregm hym hxm hcm
  have hp := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hHp₃ hHpper hJp₂ hJpper hB
    hJpc hLp hndp hregp hxp hyp hcp
  -- The limit does not lower the index, so there is at most one trajectory in the two chains.
  have hvle := orbitConleyZehnderIndex_le_of_mem_floerCylinderSet hω hcyl hKs hKt hJ hKsper hKtper
    hHm hHp hB hJc hLm hLp hym hyp (hndm ym hymper hym hymB) (hndp yp hypper hyp hypB) hv hvm hvp
    (hreg v hv)
  by_cases hmne : xm = ym
  · subst hmne
    by_cases hpne : yp = xp
    · subst hpne
      exact .inl ⟨hvm, hvp, (eq_and_eq_and_tendstoUniformly_of_hamiltonianAction_eq hcyl hKs hKt hJ
        hKsper hKtper hJper hB hJt (fun n ↦ hw (φ n)) hv hlim hdlim hLm hLp hndm hndp hxm hxp hym
        hyp (fun n ↦ hwm (φ n)) (fun n ↦ hwp (φ n)) hvm hvp rfl rfl).2.2⟩
    · obtain ⟨_, hg⟩ := index_eq_add_one_and_exists_of_reflTransGen hω hHp₃ hHpper hJp₂ hJpper hB
        hJpc hLp hndp hregp hxp hyp hcp hpne (by linarith)
      exact .inr (.inr ⟨yp, hyp, by linarith, hg, hvm, hvp⟩)
  · have hm' := hm.resolve_left hmne
    obtain rfl : yp = xp := hp.resolve_right fun hp' ↦ by linarith
    obtain ⟨_, hg⟩ := index_eq_add_one_and_exists_of_reflTransGen hω hHm₃ hHmper hJm₂ hJmper hB
      hJmc hLm hndm hregm hym hxm hcm hmne (by linarith)
    exact .inr (.inl ⟨ym, hym, by linarith, hg, hvm, hvp⟩)

end TauCeti.SymplecticForm
