/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.PiDegree
public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.AlgebraicTopology.LocalCoefficient
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
public import TauCeti.Topology.Path.Extend.Real
import TauCeti.Topology.Instances.AddCircle.Coe.Convergence
import TauCeti.Topology.Path.Extend.Homotopic

/-!
# The Floer complex with coefficients in a local system on the free loop space

Let `H` be a one-periodic Hamiltonian on a symplectic manifold `(M, ω)`, `J` a one-periodic family
of almost complex structures, and `P` the set of contractible one-periodic orbits of `H`, which is
assumed to be finite. A Floer trajectory `u` from `x` to `y` is a curve `s ↦ u(s, ·)` of loops with
limits `x` and `y`, so it traces a path from `x` to `y` in the free loop space
`𝓛M = C(AddCircle 1, M)`. A local system `L` on `𝓛M` can be transported along this path, and the
Floer complex with coefficients in `L` has as chains the families `c` with `c x ∈ L(x)` for `x ∈ P`,
and as boundary

  `(∂ c)(y) = Σ_x Σ_q ε(q) · L(q)(c x)`,

where `x` runs over the orbits with `ind x = ind y + 1`, and `q` over the Floer trajectories from
`x` to `y` modulo translation.

* **Path classes.** Translating `u` in `s` does not change the homotopy class of its path, so every
  point of the moduli space `TauCeti.SmoothTwoForm.FloerModuliSpace` has a path class
  (`TauCeti.SmoothTwoForm.FloerModuliSpace.pathClass`).
* **Weights.** The coefficients `ε(q)` are given as a finitely supported function on each moduli
  space, that is as a `0`-chain of it with coefficients in `R`. For regular data the moduli spaces
  that enter are finite. The unsigned count is `ε = 1`, for `R` of characteristic two, and
  coherent orientations give `ε = ±1` in general. No choice is made here.
* **The complex.** The boundary lowers the index by one. Whether it squares to zero depends on the
  data, and is a hypothesis of the complex `TauCeti.SmoothTwoForm.floerLocalComplex`. It is written
  in the cohomological grading, an orbit `x` sitting in degree `-ind x`, and it is functorial in
  `L` (`TauCeti.SmoothTwoForm.floerLocalComplexMap`).

The index decreases along the trajectories, so for `ind` minus the Conley–Zehnder grading the
boundary goes in the direction opposite to `TauCeti.SmoothTwoForm.floerDifferential`.

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerTrajectory.loopPath`: the path of loops traced by a Floer
  trajectory.
* `TauCeti.SmoothTwoForm.FloerModuliSpace.pathClass`: its homotopy class, on the moduli space.
* `TauCeti.SmoothTwoForm.floerLocalBoundaryMap`, `TauCeti.SmoothTwoForm.floerLocalBoundary`: the
  components of the Floer boundary with coefficients in a local system, and the boundary.
* `TauCeti.SmoothTwoForm.floerLocalComplex`: the Floer complex with coefficients in a local system.
* `TauCeti.SmoothTwoForm.floerLocalComplexMap`: the cochain map of a morphism of local systems.

## Main results

* `TauCeti.SmoothTwoForm.IsFloerTrajectory.homotopic_loopPath_of_translationFlow_eq`: translates
  trace homotopic paths.
* `TauCeti.SmoothTwoForm.floerLocalBoundaryMap_constantFunctor`: with constant coefficients the
  components of the boundary are the multiplications by the weighted counts of trajectories.
* `TauCeti.SmoothTwoForm.isHomogeneous_floerLocalBoundary`: the boundary lowers the index by one.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 and §3.3.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611.
-/

public section

open CategoryTheory Filter Function Topology
open scoped Manifold

universe u v w

namespace TauCeti.SmoothTwoForm

variable {E G : Type*} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The path of loops of a Floer trajectory -/

section Path

variable {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}
  {u : C(ℝ × ℝ, M)}

namespace IsFloerTrajectory

/-- The loops of a Floer trajectory from `x` converge to `x` in the free loop space as
`s → -∞`. -/
theorem tendsto_liftCurry_atBot (hu : IsFloerTrajectory ω H J x y u) :
    Tendsto (AddCircle.liftCurry u u.continuous hu.apply_add_one) atBot (𝓝 (orbitCircleLoop x)) :=
  AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe fun t ↦ by simpa using hu.tendsto_atBot t

/-- The loops of a Floer trajectory to `y` converge to `y` in the free loop space as
`s → ∞`. -/
theorem tendsto_liftCurry_atTop (hu : IsFloerTrajectory ω H J x y u) :
    Tendsto (AddCircle.liftCurry u u.continuous hu.apply_add_one) atTop (𝓝 (orbitCircleLoop y)) :=
  AddCircle.tendsto_nhds_of_forall_tendsto_prod_coe fun t ↦ by simpa using hu.tendsto_atTop t

/-- **The path of loops of a Floer trajectory.** A Floer trajectory `u` from `x` to `y` traces the
path `s ↦ u(s, ·)` from `x` to `y` in the free loop space, completed by its limits at `±∞`. -/
noncomputable def loopPath (hu : IsFloerTrajectory ω H J x y u) :
    Path (orbitCircleLoop x) (orbitCircleLoop y) :=
  .ofTendstoAtBotAtTop (AddCircle.liftCurry u u.continuous hu.apply_add_one).continuous
    hu.tendsto_liftCurry_atBot hu.tendsto_liftCurry_atTop

/-- The path of loops of a Floer trajectory is the path traced by its curve of loops. -/
theorem loopPath_def (hu : IsFloerTrajectory ω H J x y u) :
    hu.loopPath =
      .ofTendstoAtBotAtTop (AddCircle.liftCurry u u.continuous hu.apply_add_one).continuous
        hu.tendsto_liftCurry_atBot hu.tendsto_liftCurry_atTop :=
  (rfl)

/-- The path of loops of `u` passes through the loop `u(s, ·)` at the sigmoid of `s`. -/
@[simp]
theorem loopPath_apply_sigmoid (hu : IsFloerTrajectory ω H J x y u) (s : ℝ) :
    hu.loopPath (unitInterval.sigmoid s) =
      AddCircle.liftCurry u u.continuous hu.apply_add_one s :=
  Path.ofTendstoAtBotAtTop_apply_sigmoid ..

/-- **Translates trace homotopic paths** in the free loop space. -/
theorem homotopic_loopPath_of_translationFlow_eq {v : C(ℝ × ℝ, M)}
    (hu : IsFloerTrajectory ω H J x y u) (hv : IsFloerTrajectory ω H J x y v) {c : ℝ}
    (h : translationFlow ((1, 0) : ℝ × ℝ) c u = v) : hu.loopPath.Homotopic hv.loopPath :=
  Path.homotopic_ofTendstoAtBotAtTop_comp_add_right c _ _ _ _ _ _ fun s ↦
    AddCircle.continuousMap_ext_coe fun t ↦ by simp [← h]

end IsFloerTrajectory

/-- **The path class of a point of the moduli space**: the homotopy class, relative to the ends, of
the path from `x` to `y` in the free loop space traced by any representative. -/
noncomputable def FloerModuliSpace.pathClass (q : FloerModuliSpace ω H J x y) :
    Path.Homotopic.Quotient (orbitCircleLoop x) (orbitCircleLoop y) :=
  Quotient.lift (fun u : floerTrajectorySpace ω H J x y ↦
      Path.Homotopic.Quotient.mk (mem_floerTrajectorySpace.1 u.property).loopPath)
    (fun u v h ↦ by
      obtain ⟨c, hc⟩ := FloerModuliSpace.mk_eq_mk_iff.1 (Quotient.sound h)
      exact (Path.Homotopic.Quotient.eq.2
        (IsFloerTrajectory.homotopic_loopPath_of_translationFlow_eq _ _ hc)).symm) q

/-- The path class of the class of a Floer trajectory is the class of its path of loops. -/
@[simp]
theorem FloerModuliSpace.pathClass_mk (u : floerTrajectorySpace ω H J x y) :
    FloerModuliSpace.pathClass (Quotient.mk _ u : FloerModuliSpace ω H J x y) =
      .mk (mem_floerTrajectorySpace.1 u.property).loopPath :=
  (rfl)

end Path

/-! ### The boundary with coefficients in a local system -/

variable {R : Type u} [CommRing R]
  (ind : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 → ℤ)
  (ε : ∀ x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
    FloerModuliSpace ω H J x y →₀ R)
  (L K : LocalCoefficientSystem.{u, v, w} R (TopCat.of C(AddCircle (1 : ℝ), M)))

section Boundary

/-- **The component from `x` to `y` of the Floer boundary with coefficients in `L`**: if
`ind x = ind y + 1`, the sum over the Floer trajectories `q` from `x` to `y`, modulo translation, of
the transports `L(x) → L(y)` along their paths of loops, with the weights `ε x y q`. It is zero if
the indices are not consecutive. -/
noncomputable def floerLocalBoundaryMap
    (x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    L.obj (FundamentalGroupoid.mk (orbitCircleLoop x)) →ₗ[R]
      L.obj (FundamentalGroupoid.mk (orbitCircleLoop y)) :=
  if ind x = ind y + 1 then
    (ε x y).sum fun q r ↦ r • (LocalCoefficientSystem.transport L q.pathClass).toLinearMap
  else 0

variable {ind} {x y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1}

/-- Between consecutive indices, the component of the boundary is the weighted sum of the transports
along the Floer trajectories. -/
theorem floerLocalBoundaryMap_of_eq_add_one (hxy : ind x = ind y + 1) :
    floerLocalBoundaryMap ind ε L x y =
      (ε x y).sum fun q r ↦ r • (LocalCoefficientSystem.transport L q.pathClass).toLinearMap :=
  ite_eq_left hxy

/-- Between consecutive indices, the component of the boundary sends `a ∈ L(x)` to the weighted sum
of its transports along the Floer trajectories. -/
theorem floerLocalBoundaryMap_apply_of_eq_add_one (hxy : ind x = ind y + 1)
    (a : L.obj (FundamentalGroupoid.mk (orbitCircleLoop x))) :
    floerLocalBoundaryMap ind ε L x y a =
      (ε x y).sum fun q r ↦ r • LocalCoefficientSystem.transport L q.pathClass a := by
  simp only [floerLocalBoundaryMap_of_eq_add_one _ _ hxy, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]

/-- The boundary has no component between orbits whose indices are not consecutive. -/
theorem floerLocalBoundaryMap_of_ne_add_one (hxy : ind x ≠ ind y + 1) :
    floerLocalBoundaryMap ind ε L x y = 0 :=
  ite_eq_right hxy

/-- **With constant coefficients the boundary counts trajectories**: between consecutive indices,
its component is the multiplication by the sum of the weights. -/
theorem floerLocalBoundaryMap_constantFunctor (hxy : ind x = ind y + 1) (A : ModuleCat.{w} R)
    (a : A) :
    floerLocalBoundaryMap ind ε ((LocalCoefficientSystem.constantFunctor _).obj A) x y a =
      ((ε x y).sum fun _ r ↦ r) • a := by
  refine (floerLocalBoundaryMap_apply_of_eq_add_one _ _ hxy _).trans ?_
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LocalCoefficientSystem.transport_constantFunctor]
  -- The fibres of the constant system are `A` by definition.
  rfl

variable {L K} in
/-- The components of the boundary are natural in the local system. -/
theorem floerLocalBoundaryMap_naturality (η : L ⟶ K)
    (a : L.obj (FundamentalGroupoid.mk (orbitCircleLoop x))) :
    η.app (FundamentalGroupoid.mk (orbitCircleLoop y)) (floerLocalBoundaryMap ind ε L x y a) =
      floerLocalBoundaryMap ind ε K x y (η.app (FundamentalGroupoid.mk (orbitCircleLoop x)) a) := by
  by_cases hxy : ind x = ind y + 1
  · simp only [floerLocalBoundaryMap_apply_of_eq_add_one _ _ hxy, Finsupp.sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun q _ ↦
      congrArg _ (LocalCoefficientSystem.transport_naturality η q.pathClass a)
  · simp only [floerLocalBoundaryMap_of_ne_add_one _ _ hxy, LinearMap.zero_apply, map_zero]

variable [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]

variable (ind) in
/-- **The Floer boundary with coefficients in a local system** `L` on the free loop space, with the
weights `ε`, on the families `c` with `c x ∈ L(x)` for each contractible one-periodic orbit `x`. -/
noncomputable def floerLocalBoundary :
    ((x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) →
        L.obj (FundamentalGroupoid.mk (orbitCircleLoop x))) →ₗ[R]
      ((y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) →
        L.obj (FundamentalGroupoid.mk (orbitCircleLoop y))) :=
  LinearMap.pi fun y ↦ ∑ x, floerLocalBoundaryMap ind ε L x y ∘ₗ LinearMap.proj x

/-- The value at `y` of the boundary is the sum of its components ending at `y`. -/
theorem floerLocalBoundary_apply
    (c : (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) →
      L.obj (FundamentalGroupoid.mk (orbitCircleLoop x)))
    (y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    floerLocalBoundary ind ε L c y = ∑ x, floerLocalBoundaryMap ind ε L x y (c x) := by
  simp [floerLocalBoundary]

/-- The boundary of a chain supported at the orbit `x` has as value at `y` its component from `x` to
`y`. -/
@[simp]
theorem floerLocalBoundary_single_apply
    [DecidableEq (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (a : L.obj (FundamentalGroupoid.mk (orbitCircleLoop x)))
    (y : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    floerLocalBoundary ind ε L (Pi.single x a) y = floerLocalBoundaryMap ind ε L x y a := by
  rw [floerLocalBoundary_apply, Finset.sum_eq_single x (fun x' _ hx' ↦ by
    rw [Pi.single_eq_of_ne hx', map_zero]) (by simp), Pi.single_eq_same]

/-- **The boundary lowers the index by one**: it raises by one the degree in which an orbit `x` sits
in degree `-ind x`. -/
theorem isHomogeneous_floerLocalBoundary :
    LinearMap.IsHomogeneous (floerLocalBoundary ind ε L) (piDegreePiece R _ fun x ↦ -ind x)
      (piDegreePiece R _ fun x ↦ -ind x) 1 := by
  refine LinearMap.isHomogeneous_def.2 fun n c hc ↦ ?_
  rw [mem_piDegreePiece_iff] at hc ⊢
  intro y hy
  rw [floerLocalBoundary_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hxy : ind x = ind y + 1
  · rw [hc x (by omega), map_zero]
  · rw [floerLocalBoundaryMap_of_ne_add_one _ _ hxy, LinearMap.zero_apply]

variable {L K} in
/-- The boundary is natural in the local system. -/
theorem floerLocalBoundary_piMap (η : L ⟶ K)
    (c : (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) →
      L.obj (FundamentalGroupoid.mk (orbitCircleLoop x))) :
    floerLocalBoundary ind ε K (LinearMap.piMap
        (fun x ↦ (η.app (FundamentalGroupoid.mk (orbitCircleLoop x))).hom) c) =
      LinearMap.piMap (fun x ↦ (η.app (FundamentalGroupoid.mk (orbitCircleLoop x))).hom)
        (floerLocalBoundary ind ε L c) := by
  funext y
  simp only [floerLocalBoundary_apply, LinearMap.coe_piMap, Pi.map_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (floerLocalBoundaryMap_naturality ε η (c x)).symm

end Boundary

/-! ### The complex -/

section Complex

variable [Fintype (contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)]

/-- **The Floer complex with coefficients in a local system** `L` on the free loop space, for
weights `ε` whose boundary `TauCeti.SmoothTwoForm.floerLocalBoundary` squares to zero. It is written
in the cohomological grading: its term of degree `n` is the module of families `c` with
`c x ∈ L(x)`, supported on the contractible one-periodic orbits `x` of index `-n`. Its body is
exposed so that comparisons of graded complexes apply to it. -/
@[expose] noncomputable def floerLocalComplex
    (hsq : ∀ c, floerLocalBoundary ind ε L (floerLocalBoundary ind ε L c) = 0) :
    CochainComplex (ModuleCat.{max v w} R) ℤ :=
  gradedCochainComplex _ (floerLocalBoundary ind ε L) (isHomogeneous_floerLocalBoundary ε L)
    fun _ c ↦ hsq c

variable {ind ε L K}
  (hL : ∀ c, floerLocalBoundary ind ε L (floerLocalBoundary ind ε L c) = 0)
  (hK : ∀ c, floerLocalBoundary ind ε K (floerLocalBoundary ind ε K c) = 0)

/-- The term of degree `n` of the Floer complex with coefficients in `L` is the module of families
supported on the orbits of index `-n`. -/
@[expose] noncomputable def floerLocalComplexXEquiv (n : ℤ) :
    (floerLocalComplex ind ε L hL).X n ≃ₗ[R]
      piDegreePiece R (fun x : contractiblePeriodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ↦
        L.obj (FundamentalGroupoid.mk (orbitCircleLoop x))) (fun x ↦ -ind x) n :=
  gradedCochainComplexXEquiv n

/-- Under `floerLocalComplexXEquiv`, the differential of the Floer complex with coefficients in `L`
is the boundary `floerLocalBoundary`. -/
theorem floerLocalComplexXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n')
    (c : (floerLocalComplex ind ε L hL).X n) :
    (floerLocalComplexXEquiv hL n' (((floerLocalComplex ind ε L hL).d n n').hom c) :
        ∀ x, L.obj (FundamentalGroupoid.mk (orbitCircleLoop x))) =
      floerLocalBoundary ind ε L (floerLocalComplexXEquiv hL n c) :=
  gradedCochainComplexXEquiv_d_of_add_one_eq hn c

variable {hL hK} in
/-- Two cochain maps into the Floer complex with coefficients in `L` agree when their values, read
as families, agree in every degree. -/
theorem floerLocalComplex_hom_ext {C : CochainComplex (ModuleCat.{max v w} R) ℤ}
    {φ ψ : C ⟶ floerLocalComplex ind ε L hL}
    (h : ∀ n (c : C.X n), (floerLocalComplexXEquiv hL n ((φ.f n).hom c) :
        ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
          L.obj (FundamentalGroupoid.mk (orbitCircleLoop x))) =
      floerLocalComplexXEquiv hL n ((ψ.f n).hom c)) : φ = ψ := by
  ext n c
  exact (floerLocalComplexXEquiv hL n).injective (Subtype.ext (h n c))

/-- **The Floer complex is functorial in the local system**: a morphism `η : L ⟶ K` acts on the
value of a chain at every orbit. -/
noncomputable def floerLocalComplexMap (η : L ⟶ K) :
    floerLocalComplex ind ε L hL ⟶ floerLocalComplex ind ε K hK :=
  gradedCochainComplexHom
    (LinearMap.piMap fun x ↦ (η.app (FundamentalGroupoid.mk (orbitCircleLoop x))).hom)
    (LinearMap.isHomogeneous_def.2 fun n _ hc ↦ by
      simpa only [add_zero] using piMap_mem_piDegreePiece _ hc)
    fun _ c ↦ floerLocalBoundary_piMap ε η c

/-- Under `floerLocalComplexXEquiv`, the cochain map of a morphism of local systems applies the
morphism at every orbit. -/
@[simp]
theorem floerLocalComplexXEquiv_floerLocalComplexMap_f (η : L ⟶ K) (n : ℤ)
    (c : (floerLocalComplex ind ε L hL).X n)
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    (floerLocalComplexXEquiv hK n (((floerLocalComplexMap hL hK η).f n).hom c) :
        ∀ x, K.obj (FundamentalGroupoid.mk (orbitCircleLoop x))) x =
      η.app (FundamentalGroupoid.mk (orbitCircleLoop x))
        ((floerLocalComplexXEquiv hL n c :
          ∀ x, L.obj (FundamentalGroupoid.mk (orbitCircleLoop x))) x) :=
  congrFun (gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n c) x

/-- The cochain map of the identity of a local system is the identity. -/
@[simp]
theorem floerLocalComplexMap_id : floerLocalComplexMap hL hL (𝟙 L) = 𝟙 _ :=
  floerLocalComplex_hom_ext fun n c ↦ funext fun x ↦ by
    rw [floerLocalComplexXEquiv_floerLocalComplexMap_f]
    rfl

/-- The cochain map of a composite of morphisms of local systems is the composite of their cochain
maps. -/
@[reassoc]
theorem floerLocalComplexMap_comp
    {N : LocalCoefficientSystem.{u, v, w} R (TopCat.of C(AddCircle (1 : ℝ), M))}
    (hN : ∀ c, floerLocalBoundary ind ε N (floerLocalBoundary ind ε N c) = 0)
    (η : L ⟶ K) (θ : K ⟶ N) :
    floerLocalComplexMap hL hN (η ≫ θ) =
      floerLocalComplexMap hL hK η ≫ floerLocalComplexMap hK hN θ :=
  floerLocalComplex_hom_ext fun n c ↦ funext fun x ↦ by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    simp only [floerLocalComplexXEquiv_floerLocalComplexMap_f]
    rfl

end Complex

end TauCeti.SmoothTwoForm
