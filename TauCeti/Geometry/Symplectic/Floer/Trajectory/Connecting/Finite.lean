/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Compactness
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.TrajectoryIndex
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Decay
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Isolation
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Finiteness of rigid connecting trajectories modulo translation

Let `H` be a smooth one-periodic Hamiltonian whose suspended Hamiltonian vector field is globally
Lipschitz, so that the time-one flow is defined, and `J` a smooth one-periodic family of compatible
almost complex structures on a finite-dimensional complex inner product space, with the symplectic
form `ω = Im ⟪·, ·⟫`. Let `K` be a compact set in which all one-periodic orbits of `H` are
nondegenerate, and suppose that the data are regular: the linearized operator `D_v` is surjective
for every nonstationary connecting trajectory `v` in `K`. This file proves that between orbits `x₀`
and `x₁` whose Conley–Zehnder indices differ by one there are, up to translation in the `s`
direction, only finitely many connecting trajectories in `K`
(`TauCeti.SymplecticForm.exists_finite_isConnectingTrajectory_of_orbitConleyZehnderIndex_eq`). These
are the trajectories counted by the matrix entry of the Floer differential at `(x₀, x₁)`.

* **Index.** The Fredholm index of `D_v` is the difference of the Conley–Zehnder indices of the ends
  of `v` (`TauCeti.SymplecticForm.IsConnectingTrajectory.index_floerSobolevOperator_eq`). For a
  nonstationary `v` the kernel of `D_v` contains `∂_s v ≠ 0`, so the index is at least one when
  `D_v` is surjective
  (`TauCeti.SymplecticForm.IsConnectingTrajectory.orbitConleyZehnderIndex_add_one_le`).
* **Compactness.** Each member of a broken trajectory therefore raises the index by at least one
  (`TauCeti.SymplecticForm.eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen`),
  and a sequence of trajectories from `x₀` to `x₁` cannot break. After translation it has a
  uniformly convergent subsequence.
* **Isolation.** The kernel of `D_u` is one-dimensional for `u` from `x₀` to `x₁`, so `u` is
  isolated modulo translation.

An infinite family of trajectories, no two of which are translates of each other, would contradict
the last two items. This last step uses only the dimension of the kernels and a function of loops
that excludes breaking, and is stated in that generality in
`TauCeti.SymplecticForm.exists_finite_isConnectingTrajectory`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the finiteness of the counts that define the Floer complex.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Section 9.1.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V}

/-- **Finiteness of rigid connecting trajectories that cannot break.** Let `H` and `J` be smooth and
one-periodic in time, with `J` compatible with `ω` on `K` and the suspended Hamiltonian vector field
of `H` globally Lipschitz, with all one-periodic orbits in the compact set `K` nondegenerate, and
let `x₀ ≠ x₁` be orbits such that the linearized operator of every connecting trajectory in `K` from
`x₀` to `x₁` has one-dimensional kernel. Suppose that breaking is excluded by a function `μ` of
loops which increases by at least one along every nonstationary connecting trajectory in `K`, and
satisfies `μ x₁ < μ x₀ + 2`. Then there is a finite set of connecting trajectories in `K` from `x₀`
to `x₁` such that every such trajectory has a translate in it. -/
theorem exists_finite_isConnectingTrajectory
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t, ∀ x ∈ K, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hne : x₀ ≠ x₁) (μ : (ℝ → V) → ℝ)
    (hμ : ∀ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) →
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) →
      ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
        μ y₀ + 1 ≤ μ y₁)
    (hμx : μ x₁ < μ x₀ + 2)
    (hker : ∀ u, ω.IsConnectingTrajectory H J K x₀ x₁ u →
      Module.finrank ℝ (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
          u).ker = 1) :
    ∃ S : Set (ℝ × ℝ → V), S.Finite ∧ (∀ u ∈ S, ω.IsConnectingTrajectory H J K x₀ x₁ u) ∧
      ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v →
        ∃ u ∈ S, ∃ c : ℝ, ∀ z, v (z + (c, 0)) = u z := by
  by_contra! hS
  -- Otherwise there is a sequence of trajectories, no two of which are translates of each other.
  obtain ⟨f, hf, hfr⟩ := exists_seq_of_forall_finset_exists
    (fun u ↦ ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (fun u v ↦ ∀ c : ℝ, ∃ z, v (z + (c, 0)) ≠ u z)
    (fun s hs ↦ hS s s.finite_toSet hs)
  -- After translation, a subsequence converges uniformly to a trajectory `g`.
  obtain ⟨φ, hφ, τ, g, hg, hgns, hlim⟩ :=
    IsConnectingTrajectory.exists_subseq_tendstoUniformly_comp_add hH hHper hJ hJper hK
      (fun t x hx ↦ (hJc t x hx).tames) hL hnd hx₀ hx₁ μ hμ hμx hf
      fun k ↦ (hf k).exists_apply_ne_apply_zero hne
  -- Since `g` is isolated, all but finitely many members of it are translates of `g`.
  obtain ⟨ε, hε, hiso⟩ := hg.exists_pos_forall_exists_comp_add_eq hgns (hH.of_le (by simp)) hHper
    (hJ.of_le (by simp)) hJper hK hJc hL hx₀
    (hnd x₀ hg.left_periodic hx₀ (hg.left_mem hK.isClosed)) hx₁
    (hnd x₁ hg.right_periodic hx₁ (hg.right_mem hK.isClosed)) (hker g hg)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 hlim ε hε)
  have htr (n : ℕ) (hn : N ≤ n) : ∃ c : ℝ, ∀ z, f (φ n) (z + (c, 0)) = g z := by
    obtain ⟨c, hc⟩ := hiso _ ((hf (φ n)).comp_add_right (τ n)) fun z ↦ by
      rw [← dist_eq_norm']
      exact (hN n hn z).le
    exact ⟨c + τ n, fun z ↦ by simpa [add_assoc] using hc z⟩
  -- So two of them are translates of each other.
  obtain ⟨a, ha⟩ := htr N le_rfl
  obtain ⟨b, hb⟩ := htr (N + 1) N.le_succ
  obtain ⟨z, hz⟩ := hfr _ _ (hφ N.lt_succ_self) (b - a)
  refine hz ?_
  have h₁ := ha (z - (a, 0))
  have h₂ := hb (z - (a, 0))
  rw [sub_add_cancel] at h₁
  rw [h₁, ← h₂]
  congr 1
  ext <;> simp [sub_add_eq_add_sub, add_sub_assoc]

end Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F}
  {K : Set F} {L : ℝ≥0} {x₀ x₁ : ℝ → F} {u : ℝ × ℝ → F}

/-- **The index of a connecting trajectory.** Let `ω = Im ⟪·, ·⟫`, let `J` be compatible with `ω`
everywhere, and let `x₀`, `x₁` be nondegenerate one-periodic orbits. The Fredholm index of the
linearized operator of a connecting trajectory in `K` from `x₀` to `x₁` is the Conley–Zehnder index
of `x₁` minus that of `x₀`. -/
theorem IsConnectingTrajectory.index_floerSobolevOperator_eq
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0)) :
    ((ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u).index : ℝ) =
      ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hx₁ t).continuousAt) -
        ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  obtain ⟨hδ₀, hδ₁⟩ := h.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper hK
    (fun t x _ ↦ (hJc t x).tames) hL hx₀ hnd₀ hx₁ hnd₁
  have hJ1 := hJ.of_le one_le_two
  exact ω.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub hω
    (Floer.isCylindricalNearEnds_comp_snd hJ1 (hH.of_le (by norm_num)) (R := 0) u)
    (hJ1.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)) contDiff_const
    (contDiff_uncurry_cylindrical (hH.of_le (by norm_num))) (fun _ _ ↦ hJc _ _)
    (h.contDiff_nat 1) hL hH hHper hx₀ h.left_periodic hnd₀
    h.tendstoUniformly_atBot.tendstoUniformlyOn hδ₀ hL hH hHper hx₁ h.right_periodic hnd₁
    h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₁

/-- **The Conley–Zehnder index increases along regular trajectories.** Let `ω = Im ⟪·, ·⟫`, let
`J` be compatible with `ω` everywhere, and let `x₀`, `x₁` be nondegenerate one-periodic orbits. If
there is a nonstationary connecting trajectory in `K` from `x₀` to `x₁` whose linearized operator
is surjective, then the Conley–Zehnder index of `x₁` exceeds that of `x₀` by at least one. -/
theorem IsConnectingTrajectory.orbitConleyZehnderIndex_add_one_le
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hns : ∃ s t, u (s, t) ≠ u (0, t)) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hnd₀ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₀ 0))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hnd₁ : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (x₁ 0))
    (hsurj : Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u)) :
    ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt) + 1 ≤
      ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₁ t).continuousAt) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hJ1 := hJ.of_le one_le_two
  have hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x) := fun t x _ ↦ (hJc t x).tames
  obtain ⟨hδ₀, hδ₁⟩ := h.tendstoUniformlyOn_sliceDefect hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁
    hnd₁
  have hidx := h.index_floerSobolevOperator_eq hω hH hHper hJ hJper hK hJc hL hx₀ hnd₀ hx₁ hnd₁
  set D := ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun w ↦ H w.2) u
  have hker : D.ker ≠ ⊥ := ω.ker_floerSobolevOperator_ne_bot hL hH2 hx₀ hnd₀ hx₁ hnd₁ hJ1
    (fun _ ↦ hJc _ _) (fun _ ↦ hJc _ _) (h.contDiff_nat 3) (fun _ ↦ hJc _ _)
    (fun s t ↦ h.periodic s t) h.floerOperator_eq_zero
    h.tendstoUniformly_atBot.tendstoUniformlyOn h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₀ hδ₁
    (h.memLp_fderiv_apply_one_zero hH hHper hJ hJper hK hJt hL hx₀ hnd₀ hx₁ hnd₁ two_ne_zero)
    (h.exists_fderiv_apply_one_zero_ne_zero hns)
  have hfin : FiniteDimensional ℝ D.ker := ω.finiteDimensional_ker_floerSobolevOperator hL hH2 hx₀
    hnd₀ hx₁ hnd₁ hJ1 (fun _ ↦ hJc _ _) (fun _ ↦ hJc _ _) (h.contDiff_nat 1) (fun _ ↦ hJc _ _)
    h.tendstoUniformly_atBot.tendstoUniformlyOn h.tendstoUniformly_atTop.tendstoUniformlyOn hδ₀ hδ₁
  have hpos : 1 ≤ Module.finrank ℝ D.ker := Submodule.one_le_finrank_iff.2 hker
  rw [(ContinuousLinearMap.finrank_ker_eq_iff_index_eq D hsurj).1 rfl] at hidx
  have : (1 : ℝ) ≤ Module.finrank ℝ D.ker := mod_cast hpos
  rw [Int.cast_natCast] at hidx
  linarith

/-- **Breaking lowers the Conley–Zehnder index.** Let `ω = Im ⟪·, ·⟫`, let `J` be compatible with
`ω` everywhere, let all one-periodic orbits in `K` be nondegenerate, and suppose that the linearized
operator of every nonstationary connecting trajectory in `K` is surjective. If the orbits `y` and
`x` are joined by a finite chain of connecting trajectories in `K`, along each of which the action
increases strictly, then `y = x` or the Conley–Zehnder index of `x` exceeds that of `y` by at least
one. -/
theorem eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen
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
    (h : Relation.ReflTransGen (fun y₀ y₁ : ℝ → F ↦
      (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.hamiltonianAction H y₀ < ω.hamiltonianAction H y₁ ∧
      ∃ w, ω.IsConnectingTrajectory H J K y₀ y₁ w) y x) :
    y = x ∨ ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt) + 1 ≤
      ω.orbitConleyZehnderIndex (hH.of_le (by norm_num))
        (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) := by
  induction h with
  | refl => exact .inl rfl
  | @tail y₀ y₁ _ hstep ih =>
    obtain ⟨hy₀, hy₁, hA, w, hw⟩ := hstep
    have hne : y₀ ≠ y₁ := fun h ↦ hA.ne (by rw [h])
    have hns := hw.exists_apply_ne_apply_zero hne
    have h₁ := hw.orbitConleyZehnderIndex_add_one_le hns hω hH hHper hJ hJper hK hJc hL hy₀
      (hnd _ hw.left_periodic hy₀ (hw.left_mem hK.isClosed)) hy₁
      (hnd _ hw.right_periodic hy₁ (hw.right_mem hK.isClosed)) (hreg _ _ w hw hns)
    refine .inr ?_
    rcases ih hy₀ with rfl | h₂
    · exact h₁
    · linarith

/-- **Finiteness of the connecting trajectories of index one, modulo translation.** Let `H` and `J`
be smooth and one-periodic in time, with `J` compatible with `ω = Im ⟪·, ·⟫` and the suspended
Hamiltonian vector field of `H` globally Lipschitz, so that the time-one flow is defined, and let
`K` be a
compact set in which all one-periodic orbits are nondegenerate. Suppose that the linearized operator
of every nonstationary connecting trajectory in `K` is surjective. If the Conley–Zehnder index of
the orbit `x₁` is that of `x₀` plus one, then there is a finite set of connecting trajectories in
`K` from `x₀` to `x₁` such that every connecting trajectory in `K` from `x₀` to `x₁` has a
translate, in the `s` direction, in this set. -/
theorem exists_finite_isConnectingTrajectory_of_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hindex : ω.orbitConleyZehnderIndex (hH.of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₁ t).continuousAt) =
      ω.orbitConleyZehnderIndex (hH.of_le (by simp))
        (continuous_iff_continuousAt.2 fun t ↦ (hx₀ t).continuousAt) + 1) :
    ∃ S : Set (ℝ × ℝ → F), S.Finite ∧ (∀ u ∈ S, ω.IsConnectingTrajectory H J K x₀ x₁ u) ∧
      ∀ v, ω.IsConnectingTrajectory H J K x₀ x₁ v →
        ∃ u ∈ S, ∃ c : ℝ, ∀ z, v (z + (c, 0)) = u z := by
  classical
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hH3 : ContDiff ℝ 3 (uncurry H) := hH.of_le (by simp)
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by simp)
  have hJ2 := hJ.of_le (m := 2) (by simp)
  have hcl := hK.isClosed
  have hcont {y : ℝ → F} (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) :
      Continuous y := continuous_iff_continuousAt.2 fun t ↦ (hy t).continuousAt
  have hne : x₀ ≠ x₁ := by
    rintro rfl
    linarith
  -- The function on loops that excludes breaking is the Conley–Zehnder index.
  refine exists_finite_isConnectingTrajectory hH hHper hJ hJper hK (fun t x _ ↦ hJc t x) hL hnd
    hx₀ hx₁ hne (fun y ↦ if hy : Continuous y then ω.orbitConleyZehnderIndex hH2 hy else 0)
    (fun y₀ y₁ hy₀ hy₁ v hv hns ↦ ?_) ?_ fun v hv ↦ ?_
  · simp only [hcont hy₀, hcont hy₁, dite_eq_left]
    exact hv.orbitConleyZehnderIndex_add_one_le hns hω hH3 hHper hJ2 hJper hK hJc hL hy₀
      (hnd _ hv.left_periodic hy₀ (hv.left_mem hcl)) hy₁
      (hnd _ hv.right_periodic hy₁ (hv.right_mem hcl)) (hreg _ _ v hv hns)
  · simp only [hcont hx₀, hcont hx₁, dite_eq_left, hindex]
    linarith
  · have hidx := hv.index_floerSobolevOperator_eq hω hH3 hHper hJ2 hJper hK hJc hL hx₀
      (hnd _ hv.left_periodic hx₀ (hv.left_mem hcl)) hx₁
      (hnd _ hv.right_periodic hx₁ (hv.right_mem hcl))
    rw [hindex, add_sub_cancel_left] at hidx
    exact (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _
      (hreg _ _ v hv (hv.exists_apply_ne_apply_zero hne))).2 (mod_cast hidx)

end TauCeti.SymplecticForm
