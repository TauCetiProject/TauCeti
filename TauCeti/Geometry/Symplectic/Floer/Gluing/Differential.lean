/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Compactification
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.Gluing.Compactification
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Confinement
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Geometry.Symplectic.Hamiltonian.NormSq.PeriodicOrbit

/-!
# The mod-two Floer differential squares to zero

Let `H` be a one-periodic Hamiltonian on a finite-dimensional complex inner product space `F`, with
the symplectic form `ω = Im ⟪·, ·⟫`, let `J` be a one-periodic family of compatible almost complex
structures, and let `K` be a compact set in which all one-periodic orbits of `H` are nondegenerate.
The matrix `TauCeti.SymplecticForm.floerMatrix` counts, modulo two, the connecting trajectories in
`K` between orbits of consecutive degree. This file proves that it squares to zero
(`TauCeti.SymplecticForm.floerMatrix_mul_self_eq_zero`) under two conditions:

* **The a priori bound.** The trajectories in `K` between orbits in `K` lie in a compact set `K₀` of
  which `K` is a neighbourhood. Without a bound, a family of trajectories may leave `K`.
* **Regularity.** The linearized operators are onto on `W^{1,2}`, and for some `2 < q < ∞` they are
  onto on `W^{1,q}` with kernels of the dimension given by the index formula, the difference of the
  degrees. These two conditions are not derived from each other here.

For orbits `x` and `z` whose degrees differ by two, the space of connecting trajectories and
once-broken trajectories from `x` to `z` modulo translation is then a compact one-dimensional
manifold with boundary the once-broken trajectories
(`TauCeti.SymplecticForm.exists_chartedSpace_compactifiedModuliSpace_of_floerDegree_eq`). A compact
one-dimensional manifold has an even number of boundary points, so the number of once-broken
trajectories is even (`TauCeti.SymplecticForm.even_natCard_brokenModuliSpace_of_floerDegree_eq`).
Sorted by the intermediate orbit (`TauCeti.SymplecticForm.natCard_brokenModuliSpace`), this number
is, modulo two, the entry at `(x, z)` of the square of the matrix.

The a priori bound holds for the Hamiltonians that are `a ‖x‖² + b(t)` outside a ball, with `a` not
an integer multiple of `π`, and the almost complex structures of contact type there
(`TauCeti.SymplecticForm.floerMatrix_closedBall_mul_self_eq_zero`). Since all orbits and
trajectories then lie in the ball, the Floer matrix of every set containing the ball squares to
zero, for instance the matrix counting all trajectories between all orbits
(`TauCeti.SymplecticForm.floerMatrix_mul_self_eq_zero_of_closedBall_subset`).

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2 and Theorem 3.5.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9.
-/

public section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {H : ℝ → F → ℝ} {J : ℝ → F → AlmostComplexStructure F}
  {K K₀ : Set F} {L : ℝ≥0} {q : ℝ≥0∞} [Fact (1 ≤ q)]
  (hq : 2 < q) (hqt : q ≠ ∞) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
  (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
  (hJper : Periodic J 1) (hK : IsCompact K) (hJc : ∀ t x, ω.Compatible (J t x))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hreg₂ : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
  {hH₂ : ContDiff ℝ 2 (uncurry H)}
  (hK₀ : IsCompact K₀) (hK₀K : K ∈ 𝓝ˢ K₀)
  (hconf : ∀ y₀ y₁ : ω.periodicOrbitsIn H K, y₀ ≠ y₁ →
    floerDegree hH₂ y₁ ≤ floerDegree hH₂ y₀ + 2 →
    ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → ∀ z, v z ∈ K₀)
  (hreg : ∀ y₀ y₁ : ω.periodicOrbitsIn H K, y₀ ≠ y₁ →
    floerDegree hH₂ y₁ ≤ floerDegree hH₂ y₀ + 2 →
    ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v →
      Surjective (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v) ∧
      (Module.finrank ℝ (ω.floerSobolevOperator q
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ H w.2) v).ker : ℤ) = floerDegree hH₂ y₁ - floerDegree hH₂ y₀)

section Regular

include hq hqt hω hH hHper hJ hJper hK hJc hnd hreg₂ hK₀ hK₀K hconf hreg

/-- **The compactified moduli space for index difference two.** Let `H` and `J` be smooth and
one-periodic in time, with `J` compatible with `ω = Im ⟪·, ·⟫` and the suspended Hamiltonian vector
field of `H` globally Lipschitz, and let `K` be a compact set in which all one-periodic orbits are
nondegenerate. Suppose that the linearized operator on `W^{1,2}` of every nonstationary connecting
trajectory in `K` is onto. Suppose also that the trajectories in `K` between different orbits in
`K`, the degree of the second exceeding that of the first by at most two, lie in a compact set `K₀`
of which `K` is a neighbourhood, and that, for some `2 < q < ∞`, their linearized operators on
`W^{1,q}` are onto with kernels whose dimension is the difference of the degrees.

If the degree of the orbit `z` is that of `x` plus two, there are finitely many once-broken
trajectories in `K` from `x` to `z`, and the space of connecting trajectories and once-broken
trajectories in `K` from `x` to `z`, modulo translation, is a compact Hausdorff space with an atlas
modelled on the half-line, whose boundary points are exactly the once-broken trajectories. -/
theorem exists_chartedSpace_compactifiedModuliSpace_of_floerDegree_eq
    {x z : ω.periodicOrbitsIn H K} (h : floerDegree hH₂ z = floerDegree hH₂ x + 2) :
    Finite (ω.BrokenModuliSpace H J K x z) ∧
    CompactSpace (ω.CompactifiedModuliSpace H J K x z) ∧
    T2Space (ω.CompactifiedModuliSpace H J K x z) ∧
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1) (ω.CompactifiedModuliSpace H J K x z),
      (𝓡∂ 1).boundary (ω.CompactifiedModuliSpace H J K x z) = range AdjoinPoints.point := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hH3 : ContDiff ℝ 3 (uncurry H) := hH.of_le (by simp)
  have hJ2 := hJ.of_le (m := 2) (by simp)
  have hdeg (y : ω.periodicOrbitsIn H K) := intCast_floerDegree hH₂ hL y
    (hnd _ (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
      (periodicOrbitsIn.apply_mem y))
  have hx := periodicOrbitsIn.hasDerivAt x
  have hz := periodicOrbitsIn.hasDerivAt z
  have h' : (floerDegree hH₂ z : ℝ) = floerDegree hH₂ x + 2 := by exact_mod_cast h
  have hfin := finite_brokenModuliSpace_of_orbitConleyZehnderIndex_eq hω hH hHper hJ hJper hK hJc hL
    hnd hreg₂ hx hz (by rwa [hdeg x, hdeg z] at h')
  obtain ⟨μ, hμcz, hμ⟩ := exists_eq_orbitConleyZehnderIndex_and_add_one_le hω hH3 hHper hJ2 hJper
    hK.isClosed hJc hL hnd hreg₂
  have hμd (y : ω.periodicOrbitsIn H K) : μ y = floerDegree hH₂ y :=
    (hμcz _ (periodicOrbitsIn.continuous y)).trans (hdeg y).symm
  have hne : x ≠ z := by
    rintro rfl
    omega
  refine ⟨hfin, exists_chartedSpace_compactifiedModuliSpace_boundary_eq hq hqt hH hHper hJ hJper hK
    (fun t y _ ↦ (hJc t y).tames) hL hnd hx hz (fun h ↦ hne (Subtype.ext h)) μ hμ
    (by rw [hμd, hμd, h']; linarith) hK₀ hK₀K (fun w hw ↦ ?_) ?_⟩
  · obtain ⟨hs, hk⟩ := hreg x z hne h.le w hw
    exact ⟨hconf x z hne h.le w hw, hs, by omega⟩
  -- The two members of a broken trajectory have index difference one.
  intro y hy h₀ h₁ u v hu hv
  let y' : ω.periodicOrbitsIn H K :=
    ⟨y, mem_periodicOrbitsIn.2 ⟨hu.right_periodic, hy, hu.right_mem hK.isClosed⟩⟩
  have hxy : x ≠ y' := fun h ↦ h₀ (congrArg Subtype.val h)
  have hyz : y' ≠ z := fun h ↦ h₁ (congrArg Subtype.val h)
  have : Nonempty (ω.ConnectingModuliSpace H J K x y') :=
    ⟨Quotient.mk _ ⟨⟨u, hu.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hu⟩⟩
  have : Nonempty (ω.ConnectingModuliSpace H J K y' z) :=
    ⟨Quotient.mk _ ⟨⟨v, hv.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hv⟩⟩
  have hd : floerDegree hH₂ y' = floerDegree hH₂ x + 1 := floerDegree_eq_add_one_of_nonempty hω
    hHper hJper hJc hL hnd hreg₂ hH3 hJ2 hxy hyz h
  obtain ⟨hsu, hku⟩ := hreg x y' hxy (by omega) u hu
  obtain ⟨hsv, hkv⟩ := hreg y' z hyz (by omega) v hv
  rintro w (rfl | rfl)
  · exact ⟨hconf x y' hxy (by omega) w hu, hsu, by omega⟩
  · exact ⟨hconf y' z hyz (by omega) w hv, hsv, by omega⟩

/-- **Once-broken trajectories come in pairs.** Under the assumptions of
`TauCeti.SymplecticForm.exists_chartedSpace_compactifiedModuliSpace_of_floerDegree_eq`, if the
degree of the orbit `z` is that of `x` plus two, the number of once-broken trajectories in `K` from
`x` to `z` is even. -/
theorem even_natCard_brokenModuliSpace_of_floerDegree_eq
    {x z : ω.periodicOrbitsIn H K} (h : floerDegree hH₂ z = floerDegree hH₂ x + 2) :
    Even (Nat.card (ω.BrokenModuliSpace H J K x z)) := by
  obtain ⟨-, _, _, _, hb⟩ := exists_chartedSpace_compactifiedModuliSpace_of_floerDegree_eq hq hqt hω
    hH hHper hJ hJper hK hJc hL hnd hreg₂ hK₀ hK₀K hconf hreg h
  have heven := ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one
    (M := ω.CompactifiedModuliSpace H J K x z)
  rwa [hb, ← Nat.card_coe_set_eq, Nat.card_range_of_injective AdjoinPoints.point_injective] at heven

/-- **The mod-two Floer differential squares to zero.** Let `H` and `J` be smooth and one-periodic
in time, with `J` compatible with `ω = Im ⟪·, ·⟫` and the suspended Hamiltonian vector field of `H`
globally Lipschitz, and let `K` be a compact set in which all one-periodic orbits are nondegenerate.
Suppose that the linearized operator on `W^{1,2}` of every nonstationary connecting trajectory in
`K` is onto. Suppose also that the trajectories in `K` between different orbits in `K`, the degree
of the second exceeding that of the first by at most two, lie in a compact set `K₀` of which `K` is
a neighbourhood, and that, for some `2 < q < ∞`, their linearized operators on `W^{1,q}` are onto
with kernels whose dimension is the difference of the degrees. Then the matrix counting the
connecting trajectories in `K` between orbits of consecutive degree, modulo translation and modulo
two, squares to zero. -/
theorem floerMatrix_mul_self_eq_zero [Fintype (ω.periodicOrbitsIn H K)] :
    ω.floerMatrix J K hH₂ * ω.floerMatrix J K hH₂ = 0 := by
  classical
  refine (floerMatrix_mul_self_eq_zero_iff hω hHper hJper hJc hL hnd hreg₂ (hH.of_le (by simp))
    (hJ.of_le (by simp))).2 fun x z h ↦ ?_
  have := (exists_chartedSpace_compactifiedModuliSpace_of_floerDegree_eq hq hqt hω hH hHper hJ hJper
    hK hJc hL hnd hreg₂ hK₀ hK₀K hconf hreg h).1
  rw [← natCard_brokenModuliSpace hK.isClosed]
  exact even_natCard_brokenModuliSpace_of_floerDegree_eq hq hqt hω hH hHper hJ hJper hK hJc hL hnd
    hreg₂ hK₀ hK₀K hconf hreg h

end Regular

/-- **The mod-two Floer differential of a Hamiltonian quadratic at infinity squares to zero.** Let
`H` and `J` be smooth and one-periodic in time, with `J` compatible with `ω = Im ⟪·, ·⟫`, with a
globally Lipschitz suspended Hamiltonian vector field and with nondegenerate one-periodic orbits.
Suppose that, for `‖x‖ > R`, one has `H_t(x) = a ‖x‖² + b(t)`, where `a` is not an integer multiple
of `π`, and `J_t` is of contact type, `Re ⟪x, J_t(x) v⟫ = -ω(x, v)`, as is multiplication by `i`.
Let `R' > R`, and suppose that the connecting trajectories in the closed ball of radius `R'` are
regular: their linearized operators are onto on `W^{1,2}` if they are nonstationary, and, for some
`2 < q < ∞` and between different orbits whose degrees increase by at most two, onto on `W^{1,q}`
with kernels whose dimension is the difference of the degrees. Then the Floer matrix for this ball
squares to zero. The a priori bound of
`TauCeti.SymplecticForm.floerMatrix_mul_self_eq_zero` holds here by the maximum principle. -/
theorem floerMatrix_closedBall_mul_self_eq_zero {R R' a : ℝ} {b : ℝ → ℝ} (hR : 0 ≤ R)
    (hR' : R < R') (hq : 2 < q) (hqt : q ≠ ∞) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (ha : ∀ k : ℤ, a ≠ k * Real.pi) (hHR : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t)
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, (inner ℂ x (J t x v)).re = -ω x v)
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hreg₂ : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J (closedBall 0 R') y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    {hH₂ : ContDiff ℝ 2 (uncurry H)}
    (hreg : ∀ y₀ y₁ : ω.periodicOrbitsIn H (closedBall 0 R'), y₀ ≠ y₁ →
      floerDegree hH₂ y₁ ≤ floerDegree hH₂ y₀ + 2 →
      ∀ v, ω.IsConnectingTrajectory H J (closedBall 0 R') y₀ y₁ v →
        Surjective (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) v) ∧
        (Module.finrank ℝ (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) v).ker : ℤ) = floerDegree hH₂ y₁ - floerDegree hH₂ y₀)
    [Fintype (ω.periodicOrbitsIn H (closedBall 0 R'))] :
    ω.floerMatrix J (closedBall 0 R') hH₂ * ω.floerMatrix J (closedBall 0 R') hH₂ = 0 := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hball (y : ω.periodicOrbitsIn H (closedBall 0 R')) (t : ℝ) : ‖y.val t‖ ≤ R :=
    norm_le_of_hasDerivAt_hamiltonianVectorField_of_periodic (ω.apply_ofComplexModule_eq_inner hω)
      hR ha hHR
      (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.periodic y) t
  refine floerMatrix_mul_self_eq_zero hq hqt hω hH hHper hJ hJper (isCompact_closedBall 0 R') hJc hL
    (fun y hy hy' _ ↦ hnd y hy hy') hreg₂ (isCompact_closedBall 0 R)
    (mem_of_superset (isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball hR'))
      ball_subset_closedBall)
    (fun y₀ y₁ _ _ v hv z ↦ mem_closedBall_zero_iff.2 ?_) hreg
  refine hv.norm_le hHR (differentiable_const a) (fun t ↦ hJ.comp (contDiff_prodMk_right t))
    (fun t x hx v ↦ ?_) (fun t x _ ↦ (hJc t x).symplecticForm_apply_apply_self_nonneg) (hball y₀)
    (hball y₁) z
  rw [real_inner_eq_re_inner ℂ]
  exact hJx t x hx v

/-- **The mod-two Floer differential on all orbits squares to zero.** Let `H` and `J` be smooth and
one-periodic in time, with `J` compatible with `ω = Im ⟪·, ·⟫`, with a globally Lipschitz suspended
Hamiltonian vector field and with nondegenerate one-periodic orbits. Suppose that, for `‖x‖ > R`,
one has `H_t(x) = a ‖x‖² + b(t)`, where `a` is not an integer multiple of `π`, and `J_t` is of
contact type, `Re ⟪x, J_t(x) v⟫ = -ω(x, v)`. Suppose that the connecting trajectories in `F` are
regular: their linearized operators are onto on `W^{1,2}` if they are nonstationary, and, for some
`2 < q < ∞` and between different orbits whose degrees increase by at most two, onto on `W^{1,q}`
with kernels whose dimension is the difference of the degrees. Then the Floer matrix of every set
`K` containing the closed ball of radius `R` squares to zero. For `K = F` it counts all connecting
trajectories between all one-periodic orbits. -/
theorem floerMatrix_mul_self_eq_zero_of_closedBall_subset {R a : ℝ} {b : ℝ → ℝ} (hR : 0 ≤ R)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (ha : ∀ k : ℤ, a ≠ k * Real.pi)
    (hHR : ∀ t x, R < ‖x‖ → H t x = a * ‖x‖ ^ 2 + b t) (hK : closedBall 0 R ⊆ K)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ t x, ω.Compatible (J t x))
    (hJx : ∀ t x, R < ‖x‖ → ∀ v, (inner ℂ x (J t x v)).re = -ω x v) (hq : 2 < q) (hqt : q ≠ ∞)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1) (hJper : Periodic J 1)
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hreg₂ : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J univ y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
    (hreg : ∀ y₀ y₁ : ω.periodicOrbitsIn H univ, y₀ ≠ y₁ →
      floerDegree hH₂ y₁ ≤ floerDegree hH₂ y₀ + 2 →
      ∀ v, ω.IsConnectingTrajectory H J univ y₀ y₁ v →
        Surjective (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) v) ∧
        (Module.finrank ℝ (ω.floerSobolevOperator q
          (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun w ↦ H w.2) v).ker : ℤ) = floerDegree hH₂ y₁ - floerDegree hH₂ y₀)
    [Fintype (ω.periodicOrbitsIn H K)] :
    ω.floerMatrix J K hH₂ * ω.floerMatrix J K hH₂ = 0 := by
  classical
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hg := ω.apply_ofComplexModule_eq_inner hω
  have hJx' (t : ℝ) (x : F) (hx : R < ‖x‖) (v : F) : inner ℝ x (J t x v) = -ω x v :=
    (real_inner_eq_re_inner ℂ _ _).trans (hJx t x hx v)
  have hJt (t : ℝ) (x : F) (_ : R < ‖x‖) (v : F) : 0 ≤ ω v (J t x v) :=
    (hJc t x).symplecticForm_apply_apply_self_nonneg v
  -- The orbits and the matrix of `K` are those of the ball, and so are those of the ball of radius
  -- `R + 1`, whose matrix squares to zero.
  have hR₁ : closedBall (0 : F) R ⊆ closedBall 0 (R + 1) :=
    closedBall_subset_closedBall (lt_add_one R).le
  let e := periodicOrbitsInClosedBallEquiv hg hR ha hHR hK
  let e' := periodicOrbitsInClosedBallEquiv hg hR ha hHR hR₁
  let i (y : ω.periodicOrbitsIn H (closedBall 0 (R + 1))) : ω.periodicOrbitsIn H univ :=
    inclusion (periodicOrbitsIn_mono (subset_univ _)) y
  have hi (y) : floerDegree hH₂ (i y) = floerDegree hH₂ y := by
    simp only [floerDegree_def, i]
  let : Fintype (ω.periodicOrbitsIn H (closedBall 0 (R + 1))) := .ofEquiv _ (e.symm.trans e')
  have h0 : ω.floerMatrix J (closedBall 0 (R + 1)) hH₂ *
      ω.floerMatrix J (closedBall 0 (R + 1)) hH₂ = 0 :=
    floerMatrix_closedBall_mul_self_eq_zero hR (lt_add_one R) hq hqt hω hH hHper hJ hJper hJc hL ha
      hHR hJx hnd (fun y₀ y₁ v hv ↦ hreg₂ y₀ y₁ v (hv.mono (subset_univ _)))
      fun y₀ y₁ hne hdeg v hv ↦ by
        have h := hreg (i y₀) (i y₁) ((inclusion_injective _).ne hne) (by rwa [hi, hi]) v
          (hv.mono (subset_univ _))
        rwa [hi, hi] at h
  have hM : ω.floerMatrix J K hH₂ = (ω.floerMatrix J (closedBall 0 (R + 1)) hH₂).submatrix
      (e.symm.trans e') (e.symm.trans e') := by
    have hJt' (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) fun x ↦ (J t x).toLinearMap.toContinuousLinearMap :=
      hJ.comp (contDiff_prodMk_right t)
    have h := (floerMatrix_submatrix_periodicOrbitsInClosedBallEquiv hg hR ha hHR hK hJt' hJx' hJt
      (hH₂ := hH₂)).trans (floerMatrix_submatrix_periodicOrbitsInClosedBallEquiv hg hR ha hHR hR₁
        hJt' hJx' hJt).symm
    ext x y
    simpa [e] using congrFun₂ h (e.symm x) (e.symm y)
  rw [hM, Matrix.submatrix_mul_equiv, h0, Matrix.submatrix_zero, Pi.zero_apply, Pi.zero_apply]

end TauCeti.SymplecticForm
