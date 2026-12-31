/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Family
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Family
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Continuation cylinders of index one break at most once

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, with smooth Floer data that are of period one in `t` and cylindrical near the ends,
with end data `(J₋, H₋)` and `(J₊, H₊)`, and with `J` compatible with `ω`. Let `B` be a compact set.
Suppose that the suspended Hamiltonian vector fields of `H₋` and `H₊`
(`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are globally Lipschitz, that the
one-periodic orbits of `H₋` and `H₊` in `B` are nondegenerate, and that the data are regular.

Let `w_n` be Floer cylinders in `B` of energy at most `E` from an orbit `x₋` of `H₋` to an orbit
`x₊` of `H₊` with `CZ(x₊) = CZ(x₋) + 1`. The theorem
(`exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_eq_add_one`, in the namespace
`TauCeti.SymplecticForm`) says that a subsequence converges in `C¹` on compact sets to a Floer
cylinder `v` in `B`, and that one of three things happens:

* `v` runs from `x₋` to `x₊`, and the convergence is uniform on the whole cylinder;
* `v` runs from an orbit `y` of `H₋` with `CZ(y) = CZ(x₊)` to `x₊`, and translates of the `w_n` by
  shifts tending to `-∞` converge in `C¹` on compact sets to a connecting trajectory of `(H₋, J₋)`
  in `B` from `x₋` to `y`;
* `v` runs from `x₋` to an orbit `y` of `H₊` with `CZ(x₋) = CZ(y)`, and translates of the `w_n` by
  shifts tending to `∞` converge in `C¹` on compact sets to a connecting trajectory of `(H₊, J₊)`
  in `B` from `y` to `x₊`.

In the last two cases `v` joins orbits of the same index, so it is one of the finitely many
cylinders counted by the continuation map, and its linearized operator is bijective
(`TauCeti.SymplecticForm.bijective_floerSobolevOperator_of_mem_floerCylinderSet`). The connecting
trajectory is one of those counted by a Floer differential. So the possible limits of a
one-dimensional family of continuation cylinders that are not in the family are the terms of
`∂ ∘ Φ` and `Φ ∘ ∂`, for the continuation map `Φ`.

The same holds for data that depend smoothly on a parameter `p` in a finite-dimensional space `P`,
with ends independent of `p`
(`exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_add_finrank_eq_add_one`). Then
`w_n` is a Floer cylinder for the data at `p_n`, where the `p_n` lie in a compact set of parameters
and also converge along the subsequence, the assumption on the indices is
`CZ(x₊) + dim P = CZ(x₋) + 1`, and regularity means that the extended operators
(`TauCeti.SymplecticForm.floerCylinderExtendedOperator`), which also vary the parameter, are
surjective. In the last two cases `v` then lowers the index by `dim P`. For a path of data these
limits are the terms of `∂ ∘ T` and `T ∘ ∂`, for the map `T` that counts the solutions of the path.

For the proof, the ends of `v` are joined to `x₋` and `x₊` by chains of connecting trajectories
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain`), each member of
which raises the index by at least one, and `v` lowers the index by at most `dim P`. So the two
chains together have at most one member, the trajectory to which translates of the `w_n` converge.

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

variable {J : ℝ × ℝ → F → AlmostComplexStructure F}
  {Ks Kt : ℝ × ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ}
  {B : Set F} {E : ℝ} {u₀ : ℝ × ℝ → F} {Lm Lp : ℝ≥0} {xm xp : ℝ → F}

section BreakingOff

variable {ι : Type*} {J : ι → ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ι → ℝ × ℝ → F → ℝ}
  {c : ℕ → ι} {c₀ : ι} {w : ℕ → ℝ × ℝ → F} {v : ℝ × ℝ → F} {y : ℝ → F}
  (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hcyl : ∀ i, IsCylindricalNearEnds (J i) (Ks i) (Kt i) Jm Jp Hm Hp R u₀)
  (hKt : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt i)))
  (hJ : ∀ i, ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × F ↦ (J i p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKtper : ∀ i s t, Kt i (s, t + 1) = Kt i (s, t))
  (hJper : ∀ i s t, J i (s, t + 1) = J i (s, t))
  (hB : IsCompact B) (hJc : ∀ i z x, ω.Compatible (J i z x))
include hω hcyl hKt hJ hKtper hJper hB hJc

/-- **The trajectory broken off at `+∞`.** Let continuation cylinders `w_n` with the end `x₊`, for
data that may depend on `n` but have the same end data, converge in `C¹` on compact sets to a
cylinder `v` with the end `y`. Then `y = x₊`, or the index of `x₊` is at least that of `y` plus one.
In the second case, if equality holds, then along a subsequence translates of the `w_n` by shifts
tending to `∞` converge in `C¹` on compact sets to a connecting trajectory from `y` to `x₊`. -/
private theorem eq_or_exists_subseq_isConnectingTrajectory_atTop
    (hH₂ : ContDiff ℝ 2 (uncurry Hp))
    (hL : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hL 0 1) (y 0))
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t)
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J (c n)) (Ks (c n)) (Kt (c n)) B E)
    (hv : v ∈ ω.floerCylinderSet (J c₀) (Ks c₀) (Kt c₀) B E)
    (hlim : TendstoLocallyUniformly w v atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xp atTop)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atTop) :
    y = xp ∨ ω.orbitConleyZehnderIndex hH₂
        (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 ≤
        ω.orbitConleyZehnderIndex hH₂
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) ∧
      (ω.orbitConleyZehnderIndex hH₂
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) =
          ω.orbitConleyZehnderIndex hH₂
            (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (σ : ℕ → ℝ) (g : ℝ × ℝ → F), Tendsto σ atTop atTop ∧
        ω.IsConnectingTrajectory Hp Jp B y xp g ∧
        TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
        TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g)
          atTop) := by
  obtain ⟨hJ₂, hH₃⟩ := (hcyl c₀).contDiff_endData_pos (n := 2) (m := 3)
    ((hJ c₀).of_le (by simp)) ((hKt c₀).of_le (by simp))
  have hHper := (hcyl c₀).periodic_hamiltonian_pos (hKtper c₀)
  have hJeper := (hcyl c₀).periodic_almostComplex_pos (hJper c₀)
  have hJec (t : ℝ) (x : F) := (hcyl c₀).compatible_almostComplex_pos (B := univ)
    (fun z x _ ↦ hJc c₀ z x) t x (mem_univ x)
  rcases eq_or_ne y xp with rfl | hne
  · exact .inl rfl
  obtain ⟨φ, σ, y₁, g, hφ, hσ, hyy₁, hg, hconv, hdconv, h⟩ :=
    exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atTop hcyl hKt hJ hKtper hJper
      hB (fun i z x _ ↦ (hJc i z x).tames) hL hnd hw hv hlim hdlim hwx hvy hne
  refine .inr ⟨(eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hH₃ hHper hJ₂ hJeper
    hB.isClosed hJec hL hnd hreg hxp hy (.head hyy₁ h)).resolve_left hne, fun hindex ↦ ?_⟩
  -- The first trajectory of the chain raises the index, so it is the only one.
  obtain rfl := (eq_or_eq_of_reflTransGen_of_orbitConleyZehnderIndex_le_add_one hω hH₃ hHper hJ₂
    hJeper hB.isClosed hJec hL hnd hreg hy hxp (.single hyy₁) h hindex.le).resolve_left hyy₁.ne
  exact ⟨φ, hφ, σ, g, hσ, hg, hconv, hdconv⟩

/-- **The trajectory broken off at `-∞`.** Let continuation cylinders `w_n` with the end `x₋`, for
data that may depend on `n` but have the same end data, converge in `C¹` on compact sets to a
cylinder `v` with the end `y`. Then `x₋ = y`, or the index of `y` is at least that of `x₋` plus one.
In the second case, if equality holds, then along a subsequence translates of the `w_n` by shifts
tending to `-∞` converge in `C¹` on compact sets to a connecting trajectory from `x₋` to `y`. -/
private theorem eq_or_exists_subseq_isConnectingTrajectory_atBot
    (hKsper : ∀ i s t, Ks i (s, t + 1) = Ks i (s, t))
    (hH₂ : ContDiff ℝ 2 (uncurry Hm))
    (hL : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hL 0 1) (y 0))
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t)
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J (c n)) (Ks (c n)) (Kt (c n)) B E)
    (hv : v ∈ ω.floerCylinderSet (J c₀) (Ks c₀) (Kt c₀) B E)
    (hlim : TendstoLocallyUniformly w v atTop)
    (hdlim : TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w n)) (fderiv ℝ v) atTop)
    (hwx : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xm atBot)
    (hvy : TendstoUniformly (fun s t ↦ v (s, t)) y atBot) :
    xm = y ∨ ω.orbitConleyZehnderIndex hH₂
        (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) + 1 ≤
        ω.orbitConleyZehnderIndex hH₂
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) ∧
      (ω.orbitConleyZehnderIndex hH₂
          (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) =
          ω.orbitConleyZehnderIndex hH₂
            (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) + 1 →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (σ : ℕ → ℝ) (g : ℝ × ℝ → F), Tendsto σ atTop atBot ∧
        ω.IsConnectingTrajectory Hm Jm B xm y g ∧
        TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
        TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g)
          atTop) := by
  obtain ⟨hJ₂, hH₃⟩ := (hcyl c₀).contDiff_endData_neg (n := 2) (m := 3)
    ((hJ c₀).of_le (by simp)) ((hKt c₀).of_le (by simp))
  have hHper := (hcyl c₀).periodic_hamiltonian_neg (hKtper c₀)
  have hJeper := (hcyl c₀).periodic_almostComplex_neg (hJper c₀)
  have hJec (t : ℝ) (x : F) := (hcyl c₀).compatible_almostComplex_neg (B := univ)
    (fun z x _ ↦ hJc c₀ z x) t x (mem_univ x)
  rcases eq_or_ne y xm with rfl | hne
  · exact .inl rfl
  obtain ⟨φ, σ, y₁, g, hφ, hσ, hyy₁, hg, hconv, hdconv, h⟩ :=
    exists_subseq_isConnectingTrajectory_of_tendstoLocallyUniformly_atBot hcyl hKt hJ hKsper hKtper
      hJper hB (fun i z x _ ↦ (hJc i z x).tames) hL hnd hw hv hlim hdlim hwx hvy hne
  refine .inr ⟨(eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω hH₃ hHper hJ₂ hJeper
    hB.isClosed hJec hL hnd hreg hy hxm (h.tail hyy₁)).resolve_left hne.symm, fun hindex ↦ ?_⟩
  -- The last trajectory of the chain raises the index, so it is the only one.
  obtain rfl := (eq_or_eq_of_reflTransGen_of_orbitConleyZehnderIndex_le_add_one hω hH₃ hHper hJ₂
    hJeper hB.isClosed hJec hL hnd hreg hxm hy h (.single hyy₁) hindex.le).resolve_right hyy₁.ne
  exact ⟨φ, hφ, σ, g, hσ, hg, hconv, hdconv⟩

end BreakingOff

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : P → ℝ × ℝ → F → ℝ} {O C : Set P}

/-- **Index-one solutions of a family of data break at most once.** Let `ω = Im ⟪·, ·⟫`, and let `O`
be an open set of parameters in a finite-dimensional space `P`. Let the Floer data
`(J_p, K_{s,p}, K_{t,p})` be smooth in `(p, z, x)` for `p ∈ O`, of period one in `t` and cylindrical
near the ends, with end data and radius independent of `p`, and with `J_p` compatible with `ω`. Let
the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let the one-periodic orbits
of `H₋` and `H₊` in the compact set `B` be nondegenerate.

Let `C ⊆ O` be compact, and suppose that the family is regular: the extended operator
(`TauCeti.SymplecticForm.floerCylinderExtendedOperator`) at every Floer cylinder in `B` of energy at
most `E` for the data at a parameter in `C` is surjective (`hreg`), and so is the linearized
operator of every nonstationary connecting trajectory in `B` for `(H₋, J₋)` (`hregm`) and for
`(H₊, J₊)` (`hregp`).

Let `x₋` and `x₊` be orbits of `H₋` and `H₊` with `CZ(x₊) - CZ(x₋) + dim P = 1`, and let `w_n` be
Floer cylinders in `B` of energy at most `E` from `x₋` to `x₊` for the data at `p_n ∈ C`. Then along
a subsequence `p_n → p₀ ∈ C` and `w_n` converges in `C¹` on compact sets to a Floer cylinder `v` in
`B` for the data at `p₀`, of energy at most `E`, and one of three things happens. Either `v` runs
from `x₋` to `x₊` and the convergence is uniform. Or `v` runs to `x₊` from an orbit `y` of `H₋` with
`CZ(x₊) - CZ(y) + dim P = 0`, and translates of the subsequence by shifts `σ_n → -∞` converge in
`C¹` on compact sets to a connecting trajectory from `x₋` to `y`. Or `v` runs from `x₋` to an orbit
`y` of `H₊` with `CZ(y) - CZ(x₋) + dim P = 0`, and translates of the subsequence by shifts `σ_n → ∞`
converge in `C¹` on compact sets to a connecting trajectory from `y` to `x₊`. -/
theorem exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_add_finrank_eq_add_one
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hKsper : ∀ p ∈ O, ∀ s t, Ks p (s, t + 1) = Ks p (s, t))
    (hKtper : ∀ p ∈ O, ∀ s t, Kt p (s, t + 1) = Kt p (s, t))
    (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp))
    (hB : IsCompact B) (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x))
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndm : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hndp : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hC : IsCompact C) (hCO : C ⊆ O)
    (hreg : ∀ p ∈ C, ∀ u ∈ ω.floerCylinderSet (J p) (Ks p) (Kt p) B E,
      Surjective (ω.floerCylinderExtendedOperator J Ks Kt p u))
    (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
    (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hindex : ω.orbitConleyZehnderIndex hHp
        (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) + Module.finrank ℝ P =
      ω.orbitConleyZehnderIndex hHm
        (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) + 1)
    {p : ℕ → P} (hp : ∀ n, p n ∈ C) {w : ℕ → ℝ × ℝ → F}
    (hw : ∀ n, w n ∈ ω.floerCylinderSet (J (p n)) (Ks (p n)) (Kt (p n)) B E)
    (hwm : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xm atBot)
    (hwp : ∀ n, TendstoUniformly (fun s t ↦ w n (s, t)) xp atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
      ∃ v ∈ ω.floerCylinderSet (J p₀) (Ks p₀) (Kt p₀) B E,
        TendstoLocallyUniformly (fun n ↦ w (φ n)) v atTop ∧
        TendstoLocallyUniformly (fun n ↦ fderiv ℝ (w (φ n))) (fderiv ℝ v) atTop ∧
        ((TendstoUniformly (fun s t ↦ v (s, t)) xm atBot ∧
            TendstoUniformly (fun s t ↦ v (s, t)) xp atTop ∧
            TendstoUniformly (fun n ↦ w (φ n)) v atTop) ∨
          (∃ (y : ℝ → F) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t),
            ω.orbitConleyZehnderIndex hHm
                (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) =
              ω.orbitConleyZehnderIndex hHp
                (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) + Module.finrank ℝ P ∧
            (∃ (σ : ℕ → ℝ) (g : ℝ × ℝ → F), Tendsto σ atTop atBot ∧
              ω.IsConnectingTrajectory Hm Jm B xm y g ∧
              TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
              TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g)
                atTop) ∧
            TendstoUniformly (fun s t ↦ v (s, t)) y atBot ∧
            TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) ∨
          ∃ (y : ℝ → F) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t),
            ω.orbitConleyZehnderIndex hHm
                (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) =
              ω.orbitConleyZehnderIndex hHp
                (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + Module.finrank ℝ P ∧
            (∃ (σ : ℕ → ℝ) (g : ℝ × ℝ → F), Tendsto σ atTop atTop ∧
              ω.IsConnectingTrajectory Hp Jp B y xp g ∧
              TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
              TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g)
                atTop) ∧
            TendstoUniformly (fun s t ↦ v (s, t)) xm atBot ∧
            TendstoUniformly (fun s t ↦ v (s, t)) y atTop) := by
  obtain ⟨φ, hφ, p₀, hp₀, hpp₀, v, hv, hlim, hdlim⟩ :=
    exists_subseq_tendstoLocallyUniformly_floerCylinderSet_family hO hKs hKt hJ hKsper hKtper hB
      (fun p hp z x ↦ (hJc p hp z x).tames) hC hCO hp hw
  have hcyl' (c : O) := hcyl c c.property
  have hKs' (c : O) : ContDiff ℝ (⊤ : ℕ∞) (uncurry (Ks c)) := hKs.contDiff_slice c.property
  have hKt' (c : O) : ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt c)) := hKt.contDiff_slice c.property
  have hJ' (c : O) : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × F ↦
      (J c q.1 q.2).toLinearMap.toContinuousLinearMap := hJ.contDiff_slice c.property
  have hKsper' (c : O) := hKsper c c.property
  have hKtper' (c : O) := hKtper c c.property
  have hJper' (c : O) := hJper c c.property
  have hJc' (c : O) := hJc c c.property
  let c (n : ℕ) : O := ⟨p (φ n), hCO (hp (φ n))⟩
  let c₀ : O := ⟨p₀, hCO hp₀⟩
  have hw' (n : ℕ) : w (φ n) ∈ ω.floerCylinderSet (J (c n)) (Ks (c n)) (Kt (c n)) B E := hw (φ n)
  -- The ends `y₋` and `y₊` of the limit.
  obtain ⟨-, -, ym, yp, ⟨hymper, hym, hymB, hvm, -, -⟩, ⟨hypper, hyp, hypB, hvp, -, -⟩, hends⟩ :=
    exists_ends_of_tendstoLocallyUniformly_of_mem_floerCylinderSet (c := c) (c₀ := c₀)
      hcyl' hKs' hKt' hJ' hKsper' hKtper' hJper' hB (fun c z x _ ↦ (hJc' c z x).tames) hLm hLp hndm
      hndp hxm hxp hw' hv hlim hdlim (fun n ↦ (hwm (φ n)).tendsto_at 0)
      fun n ↦ (hwp (φ n)).tendsto_at 0
  -- A trajectory that breaks off at an end raises the index, and the limit lowers it by at most
  -- `dim P`, so there is at most one such trajectory.
  have hm := eq_or_exists_subseq_isConnectingTrajectory_atBot (c := c) (c₀ := c₀) hω hcyl' hKt' hJ'
    hKtper' hJper' hB hJc' hKsper' hHm hLm hndm hregm hxm hym hw' hv hlim hdlim
    (fun n ↦ hwm (φ n)) hvm
  have hp := eq_or_exists_subseq_isConnectingTrajectory_atTop (c := c) (c₀ := c₀) hω hcyl' hKt' hJ'
    hKtper' hJper' hB hJc' hHp hLp hndp hregp hxp hyp hw' hv hlim hdlim (fun n ↦ hwp (φ n)) hvp
  have hvle := orbitConleyZehnderIndex_le_add_finrank_of_mem_floerCylinderSet hω (hcyl' c₀)
    (hKs' c₀) (hKt' c₀) (hJ' c₀) (hKsper' c₀) (hKtper' c₀) hHm hHp hB (hJc' c₀) hLm hLp hym hyp
    (hndm ym hymper hym hymB) (hndp yp hypper hyp hypB) hv hvm hvp
    (floerCylinderExtendedOperator_def ω J Ks Kt p₀ v ▸ hreg p₀ hp₀ v hv)
  rcases hm with rfl | ⟨hm, hbreak⟩
  · rcases hp with rfl | ⟨hp, hbreak⟩
    · exact ⟨φ, hφ, p₀, hp₀, hpp₀, v, hv, hlim, hdlim, .inl ⟨hvm, hvp, (hends rfl rfl).2.2⟩⟩
    · obtain ⟨ψ, hψ, hg⟩ := hbreak (by linarith)
      exact ⟨φ ∘ ψ, hφ.comp hψ, p₀, hp₀, hpp₀.comp hψ.tendsto_atTop, v, hv,
        hlim.comp_tendsto hψ.tendsto_atTop, hdlim.comp_tendsto hψ.tendsto_atTop,
        .inr (.inr ⟨yp, hyp, by linarith, hg, hvm, hvp⟩)⟩
  · obtain rfl : yp = xp := hp.resolve_right fun hp ↦ by linarith [hp.1]
    obtain ⟨ψ, hψ, hg⟩ := hbreak (by linarith)
    exact ⟨φ ∘ ψ, hφ.comp hψ, p₀, hp₀, hpp₀.comp hψ.tendsto_atTop, v, hv,
      hlim.comp_tendsto hψ.tendsto_atTop, hdlim.comp_tendsto hψ.tendsto_atTop,
      .inr (.inl ⟨ym, hym, by linarith, hg, hvm, hvp⟩)⟩

end Family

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
`E`, and one of three things happens. Either `v` runs from `x₋` to `x₊` and the convergence is
uniform. Or `v` runs from `y` to `x₊` for an orbit `y` of `H₋` with the index of `x₊`, and
translates of the subsequence by shifts `σ_n → -∞` converge in `C¹` on compact sets to a connecting
trajectory from `x₋` to `y`. Or `v` runs from `x₋` to `y` for an orbit `y` of `H₊` with the index of
`x₋`, and translates of the subsequence by shifts `σ_n → ∞` converge in `C¹` on compact sets to a
connecting trajectory from `y` to `x₊`. -/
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
          (∃ (σ : ℕ → ℝ) (g : ℝ × ℝ → F), Tendsto σ atTop atBot ∧
            ω.IsConnectingTrajectory Hm Jm B xm y g ∧
            TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
            TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g)
              atTop) ∧
          TendstoUniformly (fun s t ↦ v (s, t)) y atBot ∧
          TendstoUniformly (fun s t ↦ v (s, t)) xp atTop) ∨
        ∃ (y : ℝ → F) (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t),
          ω.orbitConleyZehnderIndex hHm
              (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) =
            ω.orbitConleyZehnderIndex hHp
              (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) ∧
          (∃ (σ : ℕ → ℝ) (g : ℝ × ℝ → F), Tendsto σ atTop atTop ∧
            ω.IsConnectingTrajectory Hp Jp B y xp g ∧
            TendstoLocallyUniformly (fun n z ↦ w (φ n) (z + (σ n, 0))) g atTop ∧
            TendstoLocallyUniformly (fun n z ↦ fderiv ℝ (w (φ n)) (z + (σ n, 0))) (fderiv ℝ g)
              atTop) ∧
          TendstoUniformly (fun s t ↦ v (s, t)) xm atBot ∧
          TendstoUniformly (fun s t ↦ v (s, t)) y atTop) := by
  -- This is the case of a constant family over a point.
  have hslice : ContDiff ℝ (⊤ : ℕ∞) fun q : (Unit × (ℝ × ℝ)) × F ↦ (q.1.2, q.2) := by fun_prop
  obtain ⟨φ, hφ, -, -, -, h⟩ :=
    exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_add_finrank_eq_add_one
      (P := Unit) (J := fun _ ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (p := fun _ ↦ ()) hω
      isOpen_univ (fun _ _ ↦ hcyl) (hKs.comp hslice).contDiffOn (hKt.comp hslice).contDiffOn
      (hJ.comp hslice).contDiffOn (fun _ _ ↦ hKsper) (fun _ _ ↦ hKtper) (fun _ _ ↦ hJper) hHm hHp hB
      (fun _ _ ↦ hJc) hLm hLp hndm hndp isCompact_univ subset_rfl
      (fun _ _ u hu y ↦ (hreg u hu y).imp' (·, ()) fun ξ hξ ↦ by simpa using hξ) hregm hregp hxm hxp
      (by simpa [Module.finrank_zero_of_subsingleton] using hindex) (fun _ ↦ mem_univ _) hw hwm hwp
  exact ⟨φ, hφ,
    by simpa only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, add_zero] using h⟩

end TauCeti.SymplecticForm
