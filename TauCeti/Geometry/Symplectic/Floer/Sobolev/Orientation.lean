/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Homotopy
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Path
import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm

/-!
# Orientation transport for the linearized Floer operator along paths of data and maps

Let `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` be the Sobolev realization
(`TauCeti.SymplecticForm.floerSobolevOperator`) of the linearized Floer operator along a map `u`
of the cylinder into a finite-dimensional complex inner product space `F` with `ω = Im ⟪·, ·⟫`,
asymptotic to nondegenerate one-periodic orbits `x₋` and `x₊` of fixed end Hamiltonians `H₋` and
`H₊`. For Floer data `(J, K_s, K_t)` with compatible almost complex structures, cylindrical near
the ends with these end Hamiltonians, `D_u` is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`), so it has a
determinant line `det (ker D_u) ⊗ (det (coker D_u))^*`. Orienting the moduli spaces of Floer
trajectories starts from orientations of these lines, and they must be compared for different
choices of the data.

Along a path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of such data, jointly `C¹` in the parameter (with `C²`
Hamiltonians), the operators `D_u` depend continuously on `μ` in the operator norm
(`TauCeti.SymplecticForm.continuousOn_floerSobolevOperator_family`), so orientations of their
determinant lines are transported along the path (`TauCeti.detLineOrientationTransport`). This
file proves that the transport depends only on the endpoints of the path
(`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_congr`): for two paths of
data with the same end Hamiltonians, defined on `[[a, b]]` and agreeing at `a` and at `b`, the
transports from `a` to `b` along the two paths agree, once the determinant lines of the equal
operators at `a` and at `b` are identified. The almost complex structures of the ends may move
along the paths. So for two choices of data joined by a path of such data (compatible,
cylindrical near the ends with the same end Hamiltonians, along the same map `u`), the induced
identification of orientations of the determinant lines of `D_u` does not depend on the path. In
particular, transport around a loop of data is trivial
(`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_eq_map`), so the
determinant lines are orientable over every loop of Floer data with fixed end Hamiltonians.
For two paths of data with no condition at the endpoints, transport along the first path followed
by the segment of data to the second path at the final parameter agrees with the segment at the
initial parameter followed by transport along the second path
(`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_pathAlmostComplex_comm`):
the homotopy of data between the two paths is a square, and orientation transport around it
commutes (`TauCeti.detLineOrientationTransport_comm`). With the second path constant, this
compares the determinant lines of the members of a path with that of one fixed datum, compatibly
with transport along the path.

The proof joins the two paths by a homotopy of data relative to the endpoints: the path of data
`TauCeti.Floer.pathAlmostComplex`, `TauCeti.Floer.pathHamiltonian` between them, on the domain
`ℝ × (ℝ × ℝ)` of the parameter `μ` and the point of the cylinder. Its Hamiltonians run along the
segment between those of the two paths, and its almost complex structures along the continuation
homotopy `TauCeti.Floer.continuationAlmostComplex`, whose Cayley coordinates relative to the
complex structure of `F` run along the segment between those of the two paths, so that they stay
compatible. The homotopy of data is cylindrical near the ends with the same end Hamiltonians
(`TauCeti.Floer.isCylindricalNearEnds_path`) and is `C¹` in both parameters, so its operators are
Fredholm and continuous on the parameter rectangle, and orientation transport is invariant under it
(`TauCeti.detLineOrientationTransport_eq_of_homotopy_of_eq`).

A moduli space of Floer trajectories varies the map as well as the data, so orientations of the
determinant lines must also be compared along paths of maps. The maps here are `u + d(μ, ·)` for a
`C³` path `d` vanishing for `|s| ≥ R_d`: they agree with `u` near the ends, so they have the same
asymptotic orbits, and they need not solve the Floer equation. Moving the map is moving the data
(`TauCeti.SymplecticForm.floerSobolevOperator_fun_add_eq_comp_add_right`): along `u + d(μ, ·)` the
operator is that along `u` of the data read at the target point moved by `d(μ, ·)`, with `K_t`
corrected by the linear function `-ω(∂t d(μ, ·), ·)`. The moved data are again compatible, `C¹`
with `C²` Hamiltonians, and cylindrical near the ends with the same end data, so the statements
for paths of data apply to them. Hence orientation transport along paths of data and maps with
fixed ends depends only on the endpoints
(`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_fun_add_congr`), and it
is trivial around loops of data and maps
(`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_fun_add_eq_map`).
The segment of data between two paths at `μ`, taken along the map `u + d(μ, ·)`, moves to the
segment between the two paths of moved data, since both the segment of almost complex structures
and the segment of Hamiltonians are formed pointwise in the target point. So transport along two
paths of data and a common path of maps commutes with the segments between them at the endpoints
(`detLineOrientationTransport_floerSobolevOperator_fun_add_pathAlmostComplex_comm` in the
namespace `TauCeti.SymplecticForm`).

## Main results

* `TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_congr`: orientation
  transport of the determinant lines of `D_u` along a path of Floer data with fixed end
  Hamiltonians depends only on the data at the endpoints.
* `TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_eq_map`: orientation
  transport around a loop of Floer data with fixed end Hamiltonians is trivial.
* `TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_pathAlmostComplex_comm`:
  orientation transport along two paths of Floer data commutes with the segments of data between
  them at the endpoints.
* `TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_fun_add_congr` and
  `TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_fun_add_eq_map`: the
  same along paths of Floer data and maps `u + d(μ, ·)` agreeing with `u` near the ends.
* `detLineOrientationTransport_floerSobolevOperator_fun_add_pathAlmostComplex_comm`, in the
  namespace `TauCeti.SymplecticForm`: orientation transport along two paths of Floer data and a
  common path of maps commutes with the segments of data between them at the endpoints.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38, on orienting the determinant lines of the linearized
  Floer operators through the contractibility of the spaces of data with fixed asymptotics.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Section 2.5, on the
  Cayley transform and the convexity of the space of compatible structures.
-/

public section

open Filter Set Function
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev

section Transport

/-! ### Path independence of orientation transport -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The square of data between two paths of Floer data, whose member at `(σ, μ)` is the member `σ`
of the segment of data from the first path at `μ` to the second, has operators `D_u` continuous
and Fredholm on `[[0, 1]] ×ˢ [[a, b]]`, when both paths are compatible and cylindrical near the
ends with the same end Hamiltonians. -/
private theorem
    continuousOn_and_isFredholm_floerSobolevOperator_pathAlmostComplex
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J₀ : AlmostComplexStructure F} (h₀ : ω.Compatible J₀)
    {J₁ J₂ : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm₁ Jp₁ Jm₂ Jp₂ : ℝ → ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R₁ R₂ : ℝ}
    {u : ℝ × ℝ → F} {a b : ℝ}
    (hcyl₁ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₁ (μ, w))
      (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) (Jm₁ μ) (Jp₁ μ) Hm Hp R₁ u)
    (hcyl₂ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₂ (μ, w))
      (fun w ↦ Ks₂ (μ, w)) (fun w ↦ Kt₂ (μ, w)) (Jm₂ μ) (Jp₂ μ) Hm Hp R₂ u)
    (hJ₁ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₂ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs₁ : ContDiff ℝ 2 (uncurry Ks₁)) (hKt₁ : ContDiff ℝ 2 (uncurry Kt₁))
    (hKs₂ : ContDiff ℝ 2 (uncurry Ks₂)) (hKt₂ : ContDiff ℝ 2 (uncurry Kt₂))
    (hJc₁ : ∀ p y, ω.Compatible (J₁ p y)) (hJc₂ : ∀ p y, ω.Compatible (J₂ p y))
    (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ω.floerSobolevOperator 2 (fun w y ↦
        (Floer.pathAlmostComplex h₀ (fun p y ↦ (hJc₁ p y).tames) (fun p y ↦ (hJc₂ p y).tames)
          (p.1, (p.2, w)) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, w)))
      (fun w ↦ Floer.pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, w))) u) (uIcc 0 1 ×ˢ uIcc a b) ∧
    ∀ p ∈ uIcc 0 1 ×ˢ uIcc a b, (ω.floerSobolevOperator 2 (fun w y ↦
        (Floer.pathAlmostComplex h₀ (fun p y ↦ (hJc₁ p y).tames) (fun p y ↦ (hJc₂ p y).tames)
          (p.1, (p.2, w)) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, w)))
      (fun w ↦ Floer.pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, w))) u).IsFredholm := by
  have hJt₁ (p : ℝ × (ℝ × ℝ)) (y : F) : ω.Tames (J₁ p y) := (hJc₁ p y).tames
  have hJt₂ (p : ℝ × (ℝ × ℝ)) (y : F) : ω.Tames (J₂ p y) := (hJc₂ p y).tames
  -- The square of data is `C¹` (with `C²` Hamiltonians), and cylindrical near the ends with the
  -- end Hamiltonians `H±` over the parameter rectangle.
  have hg : ContDiff ℝ ⊤ fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × F ↦ ((q.1.1.1, (q.1.1.2, q.1.2)), q.2) :=
    (contDiff_fst.fst.fst.prodMk (contDiff_fst.fst.snd.prodMk contDiff_fst.snd)).prodMk
      contDiff_snd
  have hJH : ContDiff ℝ 1 fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × F ↦ (Floer.pathAlmostComplex h₀ hJt₁ hJt₂
      (q.1.1.1, (q.1.1.2, q.1.2)) q.2).toLinearMap.toContinuousLinearMap :=
    (Floer.contDiff_pathAlmostComplex h₀ hJt₁ hJt₂ hJ₁ hJ₂).comp (hg.of_le le_top)
  have hKsH : ContDiff ℝ 2 (uncurry fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      Floer.pathHamiltonian Ks₁ Ks₂ (q.1.1, (q.1.2, q.2))) :=
    (Floer.contDiff_pathHamiltonian hKs₁ hKs₂).comp (hg.of_le le_top)
  have hKtH : ContDiff ℝ 2 (uncurry fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      Floer.pathHamiltonian Kt₁ Kt₂ (q.1.1, (q.1.2, q.2))) :=
    (Floer.contDiff_pathHamiltonian hKt₁ hKt₂).comp (hg.of_le le_top)
  have hcyl (p : ℝ × ℝ) (hp : p ∈ uIcc 0 1 ×ˢ uIcc a b) :=
    Floer.isCylindricalNearEnds_path h₀ (f := fun w ↦ (p.2, w)) (contDiff_const.prodMk contDiff_id)
      (hcyl₁ p.2 hp.2) (hcyl₂ p.2 hp.2) hJt₁ hJt₂ hJ₁ hJ₂ hKs₁ hKs₂ hKt₁ hKt₂ p.1
  exact ⟨ω.continuousOn_floerSobolevOperator_family
      (J := fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        Floer.pathAlmostComplex h₀ hJt₁ hJt₂ (q.1.1, (q.1.2, q.2)))
      (Ks := fun q ↦ Floer.pathHamiltonian Ks₁ Ks₂ (q.1.1, (q.1.2, q.2)))
      (Kt := fun q ↦ Floer.pathHamiltonian Kt₁ Kt₂ (q.1.1, (q.1.2, q.2))) hcyl hJH hKsH hKtH hu
      (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt)
      (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) huxm hδm huxp hδp,
    fun p hp ↦ ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible hω (hcyl p hp)
      (contDiff_comp_prodMap_prodMk_right hJH p) (contDiff_comp_prodMap_prodMk_right hKsH p)
      (contDiff_comp_prodMap_prodMk_right hKtH p)
      (fun _ y ↦ Floer.compatible_pathAlmostComplex h₀ (hJc₁ _ y) (hJc₂ _ y)) hu hXm hHm hHmper hxm
      hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp⟩

/-- **Orientation transport for the linearized Floer operator depends only on the endpoints of
the path of data.** Let `F` be a finite-dimensional complex inner product space whose symplectic
form `ω` is `Im ⟪·, ·⟫`, let `H±` be one-periodic, jointly `C³` time-dependent Hamiltonians whose
suspended vector fields are globally Lipschitz, with one-periodic orbits `x±` whose initial points
are nondegenerate fixed points of the time-one map, and let `u` be a `C¹` map whose loops converge
uniformly to `x₋` at `-∞` and to `x₊` at `+∞`, with slice defects `∂t u - X_{H±_t}(u)` tending
uniformly to zero at the ends. Let `μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two
paths of Floer data, jointly `C¹` in the parameter, the point of the cylinder and the target point
(with `C²` Hamiltonians), with `ω`-compatible almost complex structures, cylindrical near the ends
with end Hamiltonians `H±` for `μ ∈ [[a, b]]`, and with the same data at `μ = a` and at `μ = b`.
Then
transporting an orientation of the determinant line of `D_u` for the data at `a` to `b` along the
first path, and along the second path, gives the same orientation of the determinant line of
`D_u` for the data at `b`, once the determinant lines of the equal operators of the two paths at
`a` and at `b` are identified by `LinearMap.detLineCongrOfEq`.

The continuity and the Fredholm property of the two paths of operators, which orientation
transport needs, hold by `TauCeti.SymplecticForm.continuousOn_floerSobolevOperator_family` and
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`. -/
theorem detLineOrientationTransport_floerSobolevOperator_congr (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J₁ J₂ : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm₁ Jp₁ Jm₂ Jp₂ : ℝ → ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R₁ R₂ : ℝ}
    {u : ℝ × ℝ → F} {a b : ℝ}
    (hcyl₁ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₁ (μ, w))
      (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) (Jm₁ μ) (Jp₁ μ) Hm Hp R₁ u)
    (hcyl₂ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₂ (μ, w))
      (fun w ↦ Ks₂ (μ, w)) (fun w ↦ Kt₂ (μ, w)) (Jm₂ μ) (Jp₂ μ) Hm Hp R₂ u)
    (hJ₁ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₂ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs₁ : ContDiff ℝ 2 (uncurry Ks₁)) (hKt₁ : ContDiff ℝ 2 (uncurry Kt₁))
    (hKs₂ : ContDiff ℝ 2 (uncurry Ks₂)) (hKt₂ : ContDiff ℝ 2 (uncurry Kt₂))
    (hJc₁ : ∀ p y, ω.Compatible (J₁ p y)) (hJc₂ : ∀ p y, ω.Compatible (J₂ p y))
    (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hKsa : ∀ w, Ks₁ (a, w) = Ks₂ (a, w))
    (hKta : ∀ w, Kt₁ (a, w) = Kt₂ (a, w)) (hJb : ∀ w, J₁ (b, w) = J₂ (b, w))
    (hKsb : ∀ w, Ks₁ (b, w) = Ks₂ (b, w)) (hKtb : ∀ w, Kt₁ (b, w) = Kt₂ (b, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₁ (μ, w))
      (fun w ↦ Kt₁ (μ, w)) u) (uIcc a b))
    (hF₁ : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₁ (μ, w))
      (fun w ↦ Kt₁ (μ, w)) u).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₂ (μ, w))
      (fun w ↦ Kt₂ (μ, w)) u) (uIcc a b))
    (hF₂ : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₂ (μ, w))
      (fun w ↦ Kt₂ (μ, w)) u).IsFredholm)
    :
    detLineOrientationTransport a b hT₂ hF₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb])) ∘
        detLineOrientationTransport a b hT₁ hF₁ := by
  funext o
  -- The homotopy from the first path (`σ = 0`) to the second (`σ = 1`) is the square of data
  -- between them, relative to the complex structure of `F`.
  have h₀ := ω.compatible_ofComplexModule_of_forall_eq_im_inner hω
  obtain ⟨hH, hHF⟩ := continuousOn_and_isFredholm_floerSobolevOperator_pathAlmostComplex ω hω h₀
    hcyl₁ hcyl₂ hJ₁ hJ₂ hKs₁ hKt₁ hKs₂ hKt₂ hJc₁ hJc₂ hu hXm hHm hHmper hxm hxmper hndm huxm hδm
    hXp hHp hHpper hxp hxpper hndp huxp hδp
  refine detLineOrientationTransport_eq_of_homotopy_of_eq (s₀ := 0) (s₁ := 1) hH hHF ?_ ?_ ?_ ?_
    hT₁ hF₁ hT₂ hF₂ _ _ o
  · exact fun μ ↦ by simp only [Floer.pathAlmostComplex_zero, Floer.pathHamiltonian_zero]
  · exact fun μ ↦ by simp only [Floer.pathAlmostComplex_one, Floer.pathHamiltonian_one]
  · exact fun σ _ ↦ by
      simp only [Floer.pathAlmostComplex_of_eq h₀ _ (congrFun (hJa _) _),
        Floer.pathHamiltonian_of_eq _ (hKsa _), Floer.pathHamiltonian_of_eq _ (hKta _)]
  · exact fun σ _ ↦ by
      simp only [Floer.pathAlmostComplex_of_eq h₀ _ (congrFun (hJb _) _),
        Floer.pathHamiltonian_of_eq _ (hKsb _), Floer.pathHamiltonian_of_eq _ (hKtb _)]

/-- **Orientation transport around a loop of Floer data is trivial.** Under the hypotheses of
`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_congr` on a single path
`μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of Floer data with the same data at `μ = a` and at `μ = b`,
transporting an orientation of the determinant line of `D_u` from `a` to `b` along the path is the
identification of the determinant lines of the equal operators at `a` and at `b`. So the
determinant lines of `D_u` are orientable over every loop of Floer data with fixed end
Hamiltonians. -/
theorem detLineOrientationTransport_floerSobolevOperator_eq_map (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks Kt : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm Jp : ℝ → ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ}
    {u : ℝ × ℝ → F} {a b : ℝ}
    (hcyl : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J (μ, w))
      (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) (Jm μ) (Jp μ) Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ p y, ω.Compatible (J p y)) (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hJab : ∀ w, J (a, w) = J (b, w)) (hKsab : ∀ w, Ks (a, w) = Ks (b, w))
    (hKtab : ∀ w, Kt (a, w) = Kt (b, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) u) (uIcc a b))
    (hF : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) u).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hF o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab])) o := by
  intro o
  have hT₀ := hF a left_mem_uIcc
  -- Compare the path with the constant path at the data at `a`, along which transport is the
  -- identity: its operator at `μ` is that at `a`.
  have hconst (μ : ℝ) :
      ω.floerSobolevOperator 2 (fun w y ↦ (J (a, (μ, w).2) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (a, (μ, w).2)) (fun w ↦ Kt (a, (μ, w).2)) u =
        ω.floerSobolevOperator 2 (fun w y ↦ (J (a, w) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (a, w)) (fun w ↦ Kt (a, w)) u := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × F ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  have key := detLineOrientationTransport_floerSobolevOperator_congr ω hω
    (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2)) (Kt₂ := fun p ↦ Kt (a, p.2))
    (Jm₂ := fun _ ↦ Jm a) (Jp₂ := fun _ ↦ Jp a) hcyl (fun _ _ ↦ hcyl a left_mem_uIcc) hJ
    (hJ.comp (hg.of_le le_top)) hKs hKt (hKs.comp (hg.of_le le_top)) (hKt.comp (hg.of_le le_top))
    hJc (fun p ↦ hJc (a, p.2)) hu hXm hHm hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp
    hxpper hndp huxp hδp (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun w ↦ (hJab w).symm)
    (fun w ↦ (hKsab w).symm) (fun w ↦ (hKtab w).symm) hT hF
    (continuousOn_const.congr fun μ _ ↦ hconst μ) (fun μ _ ↦ by rw [hconst μ]; exact hT₀)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT _ _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

/-- **Orientation transport commutes with the segments between two paths of Floer data.** Let
`F`, `ω`, the end Hamiltonians `H±`, their nondegenerate orbits `x±` and the map `u` be as in
`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_congr`, and let
`μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data as there, but with
no condition at the endpoints. For a structure `J₀` compatible with `ω`, let `S_μ` be the segment
of data from the data of the first path at `μ` to those of the second
(`TauCeti.Floer.pathAlmostComplex` relative to `J₀`, `TauCeti.Floer.pathHamiltonian`), with
parameter `σ ∈ [0, 1]`. Then transporting an orientation of the determinant line of `D_u` for the
data of the first path at `a` along the first path to `b` and then along `S_b` gives the same
orientation as transporting it along `S_a` and then along the second path, once the determinant
lines of the equal operators at the corners are identified by `LinearMap.detLineCongrOfEq`.

The continuity and the Fredholm property along the four sides are assumed; they hold by
`TauCeti.SymplecticForm.continuousOn_floerSobolevOperator_family` and
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`. When the
second path is constant this compares, compatibly with transport along the first path, the
determinant lines of its members with that of one fixed datum. -/
theorem detLineOrientationTransport_floerSobolevOperator_pathAlmostComplex_comm
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J₀ : AlmostComplexStructure F} (h₀ : ω.Compatible J₀)
    {J₁ J₂ : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm₁ Jp₁ Jm₂ Jp₂ : ℝ → ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R₁ R₂ : ℝ}
    {u : ℝ × ℝ → F} {a b : ℝ}
    (hcyl₁ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₁ (μ, w))
      (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) (Jm₁ μ) (Jp₁ μ) Hm Hp R₁ u)
    (hcyl₂ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₂ (μ, w))
      (fun w ↦ Ks₂ (μ, w)) (fun w ↦ Kt₂ (μ, w)) (Jm₂ μ) (Jp₂ μ) Hm Hp R₂ u)
    (hJ₁ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₂ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs₁ : ContDiff ℝ 2 (uncurry Ks₁)) (hKt₁ : ContDiff ℝ 2 (uncurry Kt₁))
    (hKs₂ : ContDiff ℝ 2 (uncurry Ks₂)) (hKt₂ : ContDiff ℝ 2 (uncurry Kt₂))
    (hJc₁ : ∀ p y, ω.Compatible (J₁ p y)) (hJc₂ : ∀ p y, ω.Compatible (J₂ p y))
    (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₁ (μ, w))
      (fun w ↦ Kt₁ (μ, w)) u) (uIcc a b))
    (hF₁ : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₁ (μ, w))
      (fun w ↦ Kt₁ (μ, w)) u).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₂ (μ, w))
      (fun w ↦ Kt₂ (μ, w)) u) (uIcc a b))
    (hF₂ : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₂ (μ, w))
      (fun w ↦ Kt₂ (μ, w)) u).IsFredholm)
    (hSa : ContinuousOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (a, w) y).tames)
        (fun w y ↦ (hJc₂ (a, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (a, w)) (fun w ↦ Ks₂ (a, w)) (σ, w))
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (a, w)) (fun w ↦ Kt₂ (a, w)) (σ, w)) u)
      (uIcc 0 1))
    (hFSa : ∀ σ ∈ uIcc (0 : ℝ) 1, (ω.floerSobolevOperator 2
      (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (a, w) y).tames)
        (fun w y ↦ (hJc₂ (a, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (a, w)) (fun w ↦ Ks₂ (a, w)) (σ, w))
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (a, w)) (fun w ↦ Kt₂ (a, w)) (σ, w))
      u).IsFredholm)
    (hSb : ContinuousOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (b, w) y).tames)
        (fun w y ↦ (hJc₂ (b, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (b, w)) (fun w ↦ Ks₂ (b, w)) (σ, w))
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (b, w)) (fun w ↦ Kt₂ (b, w)) (σ, w)) u)
      (uIcc 0 1))
    (hFSb : ∀ σ ∈ uIcc (0 : ℝ) 1, (ω.floerSobolevOperator 2
      (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (b, w) y).tames)
        (fun w y ↦ (hJc₂ (b, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (b, w)) (fun w ↦ Ks₂ (b, w)) (σ, w))
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (b, w)) (fun w ↦ Kt₂ (b, w)) (σ, w))
      u).IsFredholm) (o) :
    detLineOrientationTransport 0 1 hSb hFSb (Module.Ray.map (LinearMap.detLineCongrOfEq
        (by simp only [Floer.pathAlmostComplex_zero, Floer.pathHamiltonian_zero]))
        (detLineOrientationTransport a b hT₁ hF₁ o)) =
      Module.Ray.map (LinearMap.detLineCongrOfEq
        (by simp only [Floer.pathAlmostComplex_one, Floer.pathHamiltonian_one]))
        (detLineOrientationTransport a b hT₂ hF₂ (Module.Ray.map (LinearMap.detLineCongrOfEq
          (by simp only [Floer.pathAlmostComplex_one, Floer.pathHamiltonian_one]))
          (detLineOrientationTransport 0 1 hSa hFSa (Module.Ray.map (LinearMap.detLineCongrOfEq
            (by simp only [Floer.pathAlmostComplex_zero, Floer.pathHamiltonian_zero])) o)))) := by
  -- The square of data at `(σ, μ)` is the segment at `μ` from the first path to the second.
  obtain ⟨hH, hHF⟩ := continuousOn_and_isFredholm_floerSobolevOperator_pathAlmostComplex ω hω h₀
    hcyl₁ hcyl₂ hJ₁ hJ₂ hKs₁ hKt₁ hKs₂ hKt₂ hJc₁ hJc₂ hu hXm hHm hHmper hxm hxmper hndm huxm hδm
    hXp hHp hHpper hxp hxpper hndp huxp hδp
  set H : ℝ × ℝ → _ := fun p ↦ ω.floerSobolevOperator 2 (fun w y ↦
      (Floer.pathAlmostComplex h₀ (fun p y ↦ (hJc₁ p y).tames) (fun p y ↦ (hJc₂ p y).tames)
        (p.1, (p.2, w)) y).toLinearMap.toContinuousLinearMap)
    (fun w ↦ Floer.pathHamiltonian Ks₁ Ks₂ (p.1, (p.2, w)))
    (fun w ↦ Floer.pathHamiltonian Kt₁ Kt₂ (p.1, (p.2, w))) u
  -- The sides `σ = 0` and `σ = 1` of the square are the two paths.
  have h₁ : EqOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₁ (μ, w))
      (fun w ↦ Kt₁ (μ, w)) u) (fun μ ↦ H (0, μ)) (uIcc a b) := fun μ _ ↦ by
    simp only [H, Floer.pathAlmostComplex_zero, Floer.pathHamiltonian_zero]
  have h₂ : EqOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₂ (μ, w))
      (fun w ↦ Kt₂ (μ, w)) u) (fun μ ↦ H (1, μ)) (uIcc a b) := fun μ _ ↦ by
    simp only [H, Floer.pathAlmostComplex_one, Floer.pathHamiltonian_one]
  -- The sides `μ = a` and `μ = b` of the square are the segments `S_a` and `S_b`.
  have hS (μ : ℝ) : EqOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (μ, w) y).tames)
        (fun w y ↦ (hJc₂ (μ, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Ks₂ (μ, w)) (σ, w))
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (μ, w)) (fun w ↦ Kt₂ (μ, w)) (σ, w)) u)
      (fun σ ↦ H (σ, μ)) (uIcc 0 1) := fun σ _ ↦ by
    simp only [H, Floer.pathHamiltonian_comp _ _ (fun w ↦ (μ, w)),
      ← Floer.pathAlmostComplex_comp h₀ (hJt := fun p y ↦ (hJc₁ p y).tames)
        (hJ't := fun p y ↦ (hJc₂ p y).tames) (fun w ↦ (μ, w))]
  -- Transport around the square commutes; read its sides through the stated paths.
  exact detLineOrientationTransport_comm_of_eqOn h₁ h₂ (hS a) (hS b) hT₁ hF₁ hT₂ hF₂ hSa hFSa hSb
    hFSb _ _ _ _ (hlb' := rfl) (hbr' := rfl) (hlt' := rfl) (hrt' := rfl)
    (fun o ↦ by
      simpa only [LinearMap.detLineCongrOfEq_rfl, Module.Ray.map_refl, Equiv.refl_apply] using
        detLineOrientationTransport_comm hH hHF o) o

end Transport

section Map

/-! ### Paths of maps -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- Floer data cylindrical near the ends with radius `R` along some map, read at the target point
moved by a map `d` vanishing for `|s| ≥ R_d`, with `K_t` corrected by `-ω(∂t d, ·)`, are
cylindrical near the ends with the same end data and radius `max R (R_d + 1)` along `u`, given
the regularity of the moved data along `u`: beyond `|s| = R_d` the moved data are the original
ones. -/
private theorem isCylindricalNearEnds_comp_add_right (ω : SymplecticForm F)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R Rd : ℝ}
    {u u' d : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u')
    (hd₀ : ∀ w : ℝ × ℝ, Rd ≤ |w.1| → d w = 0)
    (hJ : ∀ z, ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × F ↦
      (J p.1 (p.2 + d p.1)).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry fun w y ↦ Ks w (y + d w)) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2
      (uncurry fun w y ↦ Kt w (y + d w) - ω (fderiv ℝ d w stdComplexLineImag) y) (z, u z)) :
    Floer.IsCylindricalNearEnds (fun w y ↦ J w (y + d w)) (fun w y ↦ Ks w (y + d w))
      (fun w y ↦ Kt w (y + d w) - ω (fderiv ℝ d w stdComplexLineImag) y) Jm Jp Hm Hp
      (max R (Rd + 1)) u := by
  -- Beyond `|s| = R_d` the map `d` vanishes near the point, so the moved data are the original
  -- ones there.
  have hmoved (z : ℝ × ℝ) (hz : Rd < |z.1|) : (fun y ↦ J z (y + d z)) = J z ∧
      (fun y ↦ Ks z (y + d z)) = Ks z ∧
      (fun y ↦ Kt z (y + d z) - ω (fderiv ℝ d z stdComplexLineImag) y) = Kt z := by
    have ho : IsOpen {w : ℝ × ℝ | Rd < |w.1|} := isOpen_lt continuous_const (by fun_prop)
    have hev : d =ᶠ[nhds z] 0 :=
      Filter.eventually_of_mem (ho.mem_nhds hz) fun w hw ↦ hd₀ w (le_of_lt hw)
    have hd0 : d z = 0 := hev.eq_of_nhds
    have hd1 : fderiv ℝ d z = 0 := by rw [hev.fderiv_eq]; simp
    simp [hd0, hd1]
  -- With the larger radius `R' = max R (R_d + 1)`, every point beyond `R'` lies beyond `R_d`.
  have hc := hcyl.mono (le_max_left R (Rd + 1))
  have hRd (z : ℝ × ℝ) (hz : z.1 ≤ -max R (Rd + 1) ∨ max R (Rd + 1) ≤ z.1) : Rd < |z.1| :=
    lt_of_lt_of_le (by linarith [le_max_right R (Rd + 1)]) (le_abs'.2 hz)
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, hJ, hKs,
    hKt⟩
  · exact (hmoved z (hRd z (.inl hz))).1.trans (hc.almostComplex_eq_of_le_neg z hz)
  · exact (hmoved z (hRd z (.inr hz))).1.trans (hc.almostComplex_eq_of_le z hz)
  · have hz' : z.1 ≤ -max R (Rd + 1) ∨ max R (Rd + 1) ≤ z.1 := by
      rwa [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    exact (hmoved z (hRd z hz')).2.1.trans (hc.hamiltonianS_eq_zero z hz)
  · exact (hmoved z (hRd z (.inl hz))).2.2.trans (hc.hamiltonianT_eq_of_le_neg z hz)
  · exact (hmoved z (hRd z (.inr hz))).2.2.trans (hc.hamiltonianT_eq_of_le z hz)

/-- The data of a path of Floer data, read at the target point moved by a `C³` path of maps `d`,
with `K_t` corrected by `-ω(∂t d, ·)`, are `C¹`, with `C²` Hamiltonians, when the original data
are. -/
private theorem contDiff_comp_add_right (ω : SymplecticForm F)
    {J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks Kt : ℝ × (ℝ × ℝ) → F → ℝ}
    {d : ℝ × (ℝ × ℝ) → F}
    (hJ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) (hd : ContDiff ℝ 3 d) :
    (ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦
      (J p.1 (p.2 + d p.1)).toLinearMap.toContinuousLinearMap) ∧
    ContDiff ℝ 2 (uncurry fun p y ↦ Ks p (y + d p)) ∧
    ContDiff ℝ 2 (uncurry fun (p : ℝ × (ℝ × ℝ)) y ↦ Kt p (y + d p) -
      ω (fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) y) := by
  -- The `t`-derivative of the maps of the path is `C²` jointly in the parameter and the point.
  have hc : ContDiff ℝ 2 fun p : ℝ × (ℝ × ℝ) ↦
      fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag := contDiff_iff_contDiffAt.2 fun _ ↦
    hd.contDiffAt.fderiv_snd_apply (m := 2) (by norm_num) stdComplexLineImag
  refine ⟨contDiff_iff_contDiffAt.2 fun _ ↦ ?_, contDiff_iff_contDiffAt.2 fun _ ↦ ?_,
    contDiff_iff_contDiffAt.2 fun _ ↦ ?_⟩
  · exact hJ.contDiffAt.comp_prodMk_add (hd.of_le (by norm_num)).contDiffAt
  · exact hKs.contDiffAt.comp_prodMk_add (hd.of_le (by norm_num)).contDiffAt
  · exact (hKt.contDiffAt.comp_prodMk_add (hd.of_le (by norm_num)).contDiffAt).sub
      (ω.contDiffAt_apply_comp (hc.comp contDiff_fst).contDiffAt contDiffAt_snd)

/-- The member at `μ` of a path of Floer data, cylindrical near the ends along the map
`u + d(μ, ·)` for a path of maps `d` vanishing for `|s| ≥ R_d`, read at the target point moved by
`d(μ, ·)` with `K_t` corrected by `-ω(∂t d(μ, ·), ·)`, is cylindrical near the ends along `u`
(`isCylindricalNearEnds_comp_add_right`), given the regularity of the moved path of data
(`contDiff_comp_add_right`). -/
private theorem isCylindricalNearEnds_path_comp_add_right (ω : SymplecticForm F) {μ : ℝ}
    {J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks Kt : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R Rd : ℝ}
    {u : ℝ × ℝ → F} {d : ℝ × (ℝ × ℝ) → F}
    (hc : Floer.IsCylindricalNearEnds (fun w ↦ J (μ, w)) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) Jm Jp Hm Hp R fun w ↦ u w + d (μ, w))
    (hd₀ : ∀ μ (w : ℝ × ℝ), Rd ≤ |w.1| → d (μ, w) = 0)
    (hJ' : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦
      (J p.1 (p.2 + d p.1)).toLinearMap.toContinuousLinearMap)
    (hKs' : ContDiff ℝ 2 (uncurry fun p y ↦ Ks p (y + d p)))
    (hKt' : ContDiff ℝ 2 (uncurry fun (p : ℝ × (ℝ × ℝ)) y ↦ Kt p (y + d p) -
      ω (fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) y)) :
    Floer.IsCylindricalNearEnds (fun w y ↦ J (μ, w) (y + d (μ, w)))
      (fun w y ↦ Ks (μ, w) (y + d (μ, w)))
      (fun w y ↦ Kt (μ, w) (y + d (μ, w)) -
        ω (fderiv ℝ (fun w' ↦ d (μ, w')) w stdComplexLineImag) y) Jm Jp Hm Hp
      (max R (Rd + 1)) u :=
  isCylindricalNearEnds_comp_add_right ω (d := fun w ↦ d (μ, w)) hc (hd₀ μ)
    (fun _ ↦ hJ'.contDiffAt.comp_prodMap_prodMk_right)
    (fun _ ↦ hKs'.contDiffAt.comp_prodMap_prodMk_right)
    (fun _ ↦ hKt'.contDiffAt.comp_prodMap_prodMk_right)

/-- Along the map `u + d(μ, ·)`, the operator of a path of Floer data at `μ` is the operator along
`u` of the data read at the target point moved by `d(μ, ·)`, with `K_t` corrected by
`-ω(∂t d(μ, ·), ·)` (`TauCeti.SymplecticForm.floerSobolevOperator_fun_add_eq_comp_add_right`). -/
private theorem floerSobolevOperator_fun_add_path (ω : SymplecticForm F)
    (J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F) (Ks : ℝ × (ℝ × ℝ) → F → ℝ)
    {Kt : ℝ × (ℝ × ℝ) → F → ℝ} {u : ℝ × ℝ → F} {d : ℝ × (ℝ × ℝ) → F}
    (hKt : ContDiff ℝ 2 (uncurry Kt)) (hu : ContDiff ℝ 1 u) (hd : ContDiff ℝ 1 d) (μ : ℝ) :
    ω.floerSobolevOperator 2 (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap)
        (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) (fun w ↦ u w + d (μ, w)) =
      ω.floerSobolevOperator 2
        (fun w y ↦ (J (μ, w) (y + d (μ, w))).toLinearMap.toContinuousLinearMap)
        (fun w y ↦ Ks (μ, w) (y + d (μ, w)))
        (fun w y ↦ Kt (μ, w) (y + d (μ, w)) -
          ω (fderiv ℝ (fun w' ↦ d (μ, w')) w stdComplexLineImag) y) u :=
  ω.floerSobolevOperator_fun_add_eq_comp_add_right 2 _ _ _ (hu.differentiable one_ne_zero)
    ((hd.comp (contDiff_prodMk_right μ)).differentiable one_ne_zero) fun z ↦
      Eventually.of_forall fun y ↦
        ((hKt.comp (contDiff_prodMk_right (μ, z))).differentiable (by norm_num)) y

/-- **Orientation transport for the linearized Floer operator along paths of data and maps
depends only on the endpoints.** Let `F`, `ω`, the end Hamiltonians `H±`, their nondegenerate
orbits `x±` and the map `u` asymptotic to them be as in
`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_congr`. Let
`μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data as there, except that
the data of the `i`-th path at `μ` are cylindrical near the ends along the map `u + d_i(μ, ·)`, and
let `d_i` be `C³` and vanish for `|s| ≥ R_d`, so that the maps `u + d_i(μ, ·)` agree with `u` near
the ends; they need not solve the Floer equation. Suppose the two paths have the same data and the
same maps at `μ = a` and at `μ = b`. Then transporting an orientation of the determinant line of
`D_{u + d_1(a, ·)}` to `b` along the first path of data and maps, and along the second, gives the
same orientation of the determinant line at `b`, once the determinant lines of the equal operators
of the two paths at `a` and at `b` are identified by `LinearMap.detLineCongrOfEq`.

The continuity and the Fredholm property of the two paths of operators (`hT_i`, `hF_i`) can be
discharged by rewriting with `TauCeti.SymplecticForm.floerSobolevOperator_fun_add_eq_comp_add_right`
and applying `TauCeti.SymplecticForm.continuousOn_floerSobolevOperator_family` and
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`. -/
theorem detLineOrientationTransport_floerSobolevOperator_fun_add_congr (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J₁ J₂ : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm₁ Jp₁ Jm₂ Jp₂ : ℝ → ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R₁ R₂ Rd : ℝ}
    {u : ℝ × ℝ → F} {d₁ d₂ : ℝ × (ℝ × ℝ) → F} {a b : ℝ}
    (hcyl₁ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₁ (μ, w))
      (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) (Jm₁ μ) (Jp₁ μ) Hm Hp R₁
      fun w ↦ u w + d₁ (μ, w))
    (hcyl₂ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₂ (μ, w))
      (fun w ↦ Ks₂ (μ, w)) (fun w ↦ Kt₂ (μ, w)) (Jm₂ μ) (Jp₂ μ) Hm Hp R₂
      fun w ↦ u w + d₂ (μ, w))
    (hJ₁ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₂ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs₁ : ContDiff ℝ 2 (uncurry Ks₁)) (hKt₁ : ContDiff ℝ 2 (uncurry Kt₁))
    (hKs₂ : ContDiff ℝ 2 (uncurry Ks₂)) (hKt₂ : ContDiff ℝ 2 (uncurry Kt₂))
    (hJc₁ : ∀ p y, ω.Compatible (J₁ p y)) (hJc₂ : ∀ p y, ω.Compatible (J₂ p y))
    (hu : ContDiff ℝ 1 u) (hd₁ : ContDiff ℝ 3 d₁) (hd₂ : ContDiff ℝ 3 d₂)
    (hd₁₀ : ∀ μ (w : ℝ × ℝ), Rd ≤ |w.1| → d₁ (μ, w) = 0)
    (hd₂₀ : ∀ μ (w : ℝ × ℝ), Rd ≤ |w.1| → d₂ (μ, w) = 0)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hJa : ∀ w, J₁ (a, w) = J₂ (a, w)) (hKsa : ∀ w, Ks₁ (a, w) = Ks₂ (a, w))
    (hKta : ∀ w, Kt₁ (a, w) = Kt₂ (a, w)) (hda : ∀ w, d₁ (a, w) = d₂ (a, w))
    (hJb : ∀ w, J₁ (b, w) = J₂ (b, w)) (hKsb : ∀ w, Ks₁ (b, w) = Ks₂ (b, w))
    (hKtb : ∀ w, Kt₁ (b, w) = Kt₂ (b, w)) (hdb : ∀ w, d₁ (b, w) = d₂ (b, w))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₁ (μ, w))
      (fun w ↦ Kt₁ (μ, w)) fun w ↦ u w + d₁ (μ, w)) (uIcc a b))
    (hF₁ : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₁ (μ, w))
      (fun w ↦ Kt₁ (μ, w)) fun w ↦ u w + d₁ (μ, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₂ (μ, w))
      (fun w ↦ Kt₂ (μ, w)) fun w ↦ u w + d₂ (μ, w)) (uIcc a b))
    (hF₂ : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₂ (μ, w))
      (fun w ↦ Kt₂ (μ, w)) fun w ↦ u w + d₂ (μ, w)).IsFredholm) :
    detLineOrientationTransport a b hT₂ hF₂ ∘
        Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJa, hKsa, hKta, hda])) =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJb, hKsb, hKtb, hdb])) ∘
        detLineOrientationTransport a b hT₁ hF₁ := by
  -- Along `u` the paths of moved data have the operators of the original paths.
  have hop₁ (μ : ℝ) :=
    floerSobolevOperator_fun_add_path ω J₁ Ks₁ hKt₁ hu (hd₁.of_le (by norm_num)) μ
  have hop₂ (μ : ℝ) :=
    floerSobolevOperator_fun_add_path ω J₂ Ks₂ hKt₂ hu (hd₂.of_le (by norm_num)) μ
  obtain ⟨hJ₁', hKs₁', hKt₁'⟩ := contDiff_comp_add_right ω hJ₁ hKs₁ hKt₁ hd₁
  obtain ⟨hJ₂', hKs₂', hKt₂'⟩ := contDiff_comp_add_right ω hJ₂ hKs₂ hKt₂ hd₂
  have key := detLineOrientationTransport_floerSobolevOperator_congr ω hω
    (J₁ := fun p y ↦ J₁ p (y + d₁ p)) (J₂ := fun p y ↦ J₂ p (y + d₂ p))
    (Ks₁ := fun p y ↦ Ks₁ p (y + d₁ p)) (Ks₂ := fun p y ↦ Ks₂ p (y + d₂ p))
    (Kt₁ := fun p y ↦ Kt₁ p (y + d₁ p) -
      ω (fderiv ℝ (fun w ↦ d₁ (p.1, w)) p.2 stdComplexLineImag) y)
    (Kt₂ := fun p y ↦ Kt₂ p (y + d₂ p) -
      ω (fderiv ℝ (fun w ↦ d₂ (p.1, w)) p.2 stdComplexLineImag) y)
    (fun μ hμ ↦ isCylindricalNearEnds_path_comp_add_right ω (hcyl₁ μ hμ) hd₁₀ hJ₁' hKs₁' hKt₁')
    (fun μ hμ ↦ isCylindricalNearEnds_path_comp_add_right ω (hcyl₂ μ hμ) hd₂₀ hJ₂' hKs₂' hKt₂')
    hJ₁' hJ₂' hKs₁' hKt₁' hKs₂' hKt₂'
    (fun p y ↦ hJc₁ p _) (fun p y ↦ hJc₂ p _) hu hXm hHm hHmper hxm hxmper hndm huxm hδm hXp hHp
    hHpper hxp hxpper hndp huxp hδp (fun w ↦ by simp only [hJa, hda])
    (fun w ↦ by simp only [hKsa, hda]) (fun w ↦ by simp only [hKta, hda])
    (fun w ↦ by simp only [hJb, hdb]) (fun w ↦ by simp only [hKsb, hdb])
    (fun w ↦ by simp only [hKtb, hdb]) (hT₁.congr fun μ _ ↦ (hop₁ μ).symm)
    (fun μ hμ ↦ hop₁ μ ▸ hF₁ μ hμ) (hT₂.congr fun μ _ ↦ (hop₂ μ).symm)
    (fun μ hμ ↦ hop₂ μ ▸ hF₂ μ hμ)
  -- Transport along the original paths is transport along the paths of moved data.
  exact detLineOrientationTransport_comp_map_eq_map_comp_of_forall_eq hop₁ hop₂ key

/-- **Orientation transport around a loop of Floer data and maps is trivial.** Under the
hypotheses of
`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_fun_add_congr` on a single
path `μ ↦ (J_μ, K_{s,μ}, K_{t,μ})` of Floer data and a single path `μ ↦ u + d(μ, ·)` of maps, with
the same data and the same map at `μ = a` and at `μ = b`, transporting an orientation of the
determinant line of `D_{u + d(a, ·)}` from `a` to `b` along the path is the identification of the
determinant lines of the equal operators at `a` and at `b`. So the determinant lines of the
linearized Floer operator are orientable over every loop of Floer data with fixed end Hamiltonians
and of maps `u + d(μ, ·)` with `d` vanishing for `|s| ≥ R_d`. -/
theorem detLineOrientationTransport_floerSobolevOperator_fun_add_eq_map (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks Kt : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm Jp : ℝ → ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R Rd : ℝ}
    {u : ℝ × ℝ → F} {d : ℝ × (ℝ × ℝ) → F} {a b : ℝ}
    (hcyl : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J (μ, w))
      (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) (Jm μ) (Jp μ) Hm Hp R fun w ↦ u w + d (μ, w))
    (hJ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ p y, ω.Compatible (J p y)) (hu : ContDiff ℝ 1 u) (hd : ContDiff ℝ 3 d)
    (hd₀ : ∀ μ (w : ℝ × ℝ), Rd ≤ |w.1| → d (μ, w) = 0)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hJab : ∀ w, J (a, w) = J (b, w)) (hKsab : ∀ w, Ks (a, w) = Ks (b, w))
    (hKtab : ∀ w, Kt (a, w) = Kt (b, w)) (hdab : ∀ w, d (a, w) = d (b, w))
    (hT : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) fun w ↦ u w + d (μ, w)) (uIcc a b))
    (hF : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) fun w ↦ u w + d (μ, w)).IsFredholm) :
    ∀ o, detLineOrientationTransport a b hT hF o =
      Module.Ray.map (LinearMap.detLineCongrOfEq (by simp only [hJab, hKsab, hKtab, hdab])) o := by
  intro o
  have hT₀ := hF a left_mem_uIcc
  -- Compare the path with the constant path at the data and the map at `a`, along which transport
  -- is the identity: its operator at `μ` is that at `a`.
  have hconst (μ : ℝ) :
      ω.floerSobolevOperator 2 (fun w y ↦ (J (a, (μ, w).2) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (a, (μ, w).2)) (fun w ↦ Kt (a, (μ, w).2)) (fun w ↦ u w + d (a, (μ, w).2)) =
        ω.floerSobolevOperator 2 (fun w y ↦ (J (a, w) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (a, w)) (fun w ↦ Kt (a, w)) fun w ↦ u w + d (a, w) := by
    simp only
  have hg : ContDiff ℝ ⊤ fun p : ℝ × (ℝ × ℝ) ↦ (a, p.2) := contDiff_const.prodMk contDiff_snd
  have hg' : ContDiff ℝ ⊤ fun p : (ℝ × (ℝ × ℝ)) × F ↦ ((a, p.1.2), p.2) :=
    (contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd
  have key := detLineOrientationTransport_floerSobolevOperator_fun_add_congr ω hω
    (J₂ := fun p ↦ J (a, p.2)) (Ks₂ := fun p ↦ Ks (a, p.2)) (Kt₂ := fun p ↦ Kt (a, p.2))
    (d₂ := fun p ↦ d (a, p.2)) (Jm₂ := fun _ ↦ Jm a) (Jp₂ := fun _ ↦ Jp a) hcyl
    (fun _ _ ↦ hcyl a left_mem_uIcc) hJ (hJ.comp (hg'.of_le le_top)) hKs hKt
    (hKs.comp (hg'.of_le le_top)) (hKt.comp (hg'.of_le le_top)) hJc (fun p ↦ hJc (a, p.2)) hu hd
    (hd.comp (hg.of_le le_top)) hd₀ (fun _ ↦ hd₀ a) hXm hHm hHmper hxm hxmper hndm huxm hδm hXp
    hHp hHpper hxp hxpper hndp huxp hδp (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun w ↦ (hJab w).symm) (fun w ↦ (hKsab w).symm) (fun w ↦ (hKtab w).symm)
    (fun w ↦ (hdab w).symm) hT hF (continuousOn_const.congr fun μ _ ↦ hconst μ)
    (fun μ _ ↦ by rw [hconst μ]; exact hT₀)
  exact detLineOrientationTransport_eq_map_of_comp_eq_of_forall_eq hT _ _ _
    (fun μ _ ↦ (hconst μ).trans (hconst a).symm) _ _ key o

/-- Along the map `u + d(μ, ·)`, the operator of the member `σ` of the segment of data at `μ`
between two paths of Floer data is the operator along `u` of the member `σ` of the segment between
the two paths of data read at the target point moved by `d(μ, ·)`, with `K_t` corrected by
`-ω(∂t d(μ, ·), ·)`. -/
private theorem floerSobolevOperator_fun_add_pathAlmostComplex (ω : SymplecticForm F)
    {J₀ : AlmostComplexStructure F} (h₀ : ω.Compatible J₀)
    {J₁ J₂ : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → F → ℝ}
    (hJc₁ : ∀ p y, ω.Compatible (J₁ p y)) (hJc₂ : ∀ p y, ω.Compatible (J₂ p y))
    (hKt₁ : ContDiff ℝ 2 (uncurry Kt₁)) (hKt₂ : ContDiff ℝ 2 (uncurry Kt₂)) {u : ℝ × ℝ → F}
    {d : ℝ × (ℝ × ℝ) → F} (hu : ContDiff ℝ 1 u) (hd : ContDiff ℝ 1 d) (μ σ : ℝ) :
    ω.floerSobolevOperator 2
        (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (μ, w) y).tames)
          (fun w y ↦ (hJc₂ (μ, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
        (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Ks₂ (μ, w)) (σ, w))
        (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (μ, w)) (fun w ↦ Kt₂ (μ, w)) (σ, w))
        (fun w ↦ u w + d (μ, w)) =
      ω.floerSobolevOperator 2
        (fun w y ↦ (Floer.pathAlmostComplex h₀ (J := fun w y ↦ J₁ (μ, w) (y + d (μ, w)))
          (J' := fun w y ↦ J₂ (μ, w) (y + d (μ, w))) (fun w y ↦ (hJc₁ (μ, w) _).tames)
          (fun w y ↦ (hJc₂ (μ, w) _).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
        (fun w ↦ Floer.pathHamiltonian (fun w y ↦ Ks₁ (μ, w) (y + d (μ, w)))
          (fun w y ↦ Ks₂ (μ, w) (y + d (μ, w))) (σ, w))
        (fun w ↦ Floer.pathHamiltonian
          (fun w y ↦ Kt₁ (μ, w) (y + d (μ, w)) -
            ω (fderiv ℝ (fun w' ↦ d (μ, w')) w stdComplexLineImag) y)
          (fun w y ↦ Kt₂ (μ, w) (y + d (μ, w)) -
            ω (fderiv ℝ (fun w' ↦ d (μ, w')) w stdComplexLineImag) y) (σ, w)) u := by
  have hK : ContDiff ℝ 2 (uncurry (Floer.pathHamiltonian (fun w ↦ Kt₁ (μ, w))
      (fun w ↦ Kt₂ (μ, w)))) :=
    Floer.contDiff_pathHamiltonian (hKt₁.comp ((contDiff_prodMk_right μ).prodMap contDiff_id))
      (hKt₂.comp ((contDiff_prodMk_right μ).prodMap contDiff_id))
  rw [ω.floerSobolevOperator_fun_add_eq_comp_add_right 2 _ _
    (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (μ, w)) (fun w ↦ Kt₂ (μ, w)) (σ, w))
    (d := fun w ↦ d (μ, w)) (hu.differentiable one_ne_zero)
    ((hd.comp (contDiff_prodMk_right μ)).differentiable one_ne_zero) fun z ↦
      Eventually.of_forall fun y ↦
        ((hK.comp (contDiff_prodMk_right (σ, z))).differentiable (by norm_num)) y]
  congr 1
  · -- The segment of almost complex structures is pointwise in the target point: compare the
    -- Cayley transforms.
    funext w y
    congr 2
    exact h₀.eq_of_cayley_eq (Floer.tames_pathAlmostComplex h₀ _ _)
      (Floer.tames_pathAlmostComplex h₀ _ _)
      (by rw [Floer.cayley_pathAlmostComplex, Floer.cayley_pathAlmostComplex])
  · funext w y
    simp only [Floer.pathHamiltonian_apply]
  · funext w y
    simp only [Floer.pathHamiltonian_apply]
    ring

/-- **Orientation transport along paths of Floer data and maps commutes with the segments between
two paths.** Let `F`, `ω`, the end Hamiltonians `H±`, their nondegenerate orbits `x±` and the map
`u` asymptotic to them be as in
`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_congr`, let
`μ ↦ (J_{i,μ}, K_{s,i,μ}, K_{t,i,μ})`, `i = 1, 2`, be two paths of Floer data as there, with no
condition at the endpoints, and let `d` be `C³` and vanish for `|s| ≥ R_d`, so that the maps
`u + d(μ, ·)` agree with `u` near the ends; they need not solve the Floer equation. Suppose the data
of both paths at `μ ∈ [[a, b]]` are cylindrical near the ends along `u + d(μ, ·)`. For a structure
`J₀` compatible with `ω`, let `S_μ` be the segment of data from the data of the first path at `μ`
to those of the second (`TauCeti.Floer.pathAlmostComplex` relative to `J₀`,
`TauCeti.Floer.pathHamiltonian`), with parameter `σ ∈ [0, 1]`, along the map `u + d(μ, ·)`.

Then transporting an orientation of the determinant line of `D_{u + d(a, ·)}` for the data of the
first path at `a` along the first path and the maps `u + d(μ, ·)` to `b`, and then along `S_b`,
gives the same orientation as transporting it along `S_a` and then along the second path and the
maps `u + d(μ, ·)`, once the determinant lines of the equal operators at the corners are
identified by `LinearMap.detLineCongrOfEq`. For `d = 0` this is
`TauCeti.SymplecticForm.detLineOrientationTransport_floerSobolevOperator_pathAlmostComplex_comm`.

The continuity and the Fredholm property along the four sides are assumed; they can be discharged
by rewriting with `TauCeti.SymplecticForm.floerSobolevOperator_fun_add_eq_comp_add_right` and
applying `TauCeti.SymplecticForm.continuousOn_floerSobolevOperator_family` and
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`. -/
theorem detLineOrientationTransport_floerSobolevOperator_fun_add_pathAlmostComplex_comm
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    {J₀ : AlmostComplexStructure F} (h₀ : ω.Compatible J₀)
    {J₁ J₂ : ℝ × (ℝ × ℝ) → F → AlmostComplexStructure F} {Ks₁ Kt₁ Ks₂ Kt₂ : ℝ × (ℝ × ℝ) → F → ℝ}
    {Jm₁ Jp₁ Jm₂ Jp₂ : ℝ → ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R₁ R₂ Rd : ℝ}
    {u : ℝ × ℝ → F} {d : ℝ × (ℝ × ℝ) → F} {a b : ℝ}
    (hcyl₁ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₁ (μ, w))
      (fun w ↦ Ks₁ (μ, w)) (fun w ↦ Kt₁ (μ, w)) (Jm₁ μ) (Jp₁ μ) Hm Hp R₁
      fun w ↦ u w + d (μ, w))
    (hcyl₂ : ∀ μ ∈ uIcc a b, Floer.IsCylindricalNearEnds (fun w ↦ J₂ (μ, w))
      (fun w ↦ Ks₂ (μ, w)) (fun w ↦ Kt₂ (μ, w)) (Jm₂ μ) (Jp₂ μ) Hm Hp R₂
      fun w ↦ u w + d (μ, w))
    (hJ₁ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₂ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × F ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs₁ : ContDiff ℝ 2 (uncurry Ks₁)) (hKt₁ : ContDiff ℝ 2 (uncurry Kt₁))
    (hKs₂ : ContDiff ℝ 2 (uncurry Ks₂)) (hKt₂ : ContDiff ℝ 2 (uncurry Kt₂))
    (hJc₁ : ∀ p y, ω.Compatible (J₁ p y)) (hJc₂ : ∀ p y, ω.Compatible (J₂ p y))
    (hu : ContDiff ℝ 1 u) (hd : ContDiff ℝ 3 d)
    (hd₀ : ∀ μ (w : ℝ × ℝ), Rd ≤ |w.1| → d (μ, w) = 0)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hT₁ : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₁ (μ, w))
      (fun w ↦ Kt₁ (μ, w)) fun w ↦ u w + d (μ, w)) (uIcc a b))
    (hF₁ : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₁ (μ, w))
      (fun w ↦ Kt₁ (μ, w)) fun w ↦ u w + d (μ, w)).IsFredholm)
    (hT₂ : ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₂ (μ, w))
      (fun w ↦ Kt₂ (μ, w)) fun w ↦ u w + d (μ, w)) (uIcc a b))
    (hF₂ : ∀ μ ∈ uIcc a b, (ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks₂ (μ, w))
      (fun w ↦ Kt₂ (μ, w)) fun w ↦ u w + d (μ, w)).IsFredholm)
    (hSa : ContinuousOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (a, w) y).tames)
        (fun w y ↦ (hJc₂ (a, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (a, w)) (fun w ↦ Ks₂ (a, w)) (σ, w))
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (a, w)) (fun w ↦ Kt₂ (a, w)) (σ, w))
      fun w ↦ u w + d (a, w)) (uIcc 0 1))
    (hFSa : ∀ σ ∈ uIcc (0 : ℝ) 1, (ω.floerSobolevOperator 2
      (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (a, w) y).tames)
        (fun w y ↦ (hJc₂ (a, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (a, w)) (fun w ↦ Ks₂ (a, w)) (σ, w))
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (a, w)) (fun w ↦ Kt₂ (a, w)) (σ, w))
      fun w ↦ u w + d (a, w)).IsFredholm)
    (hSb : ContinuousOn (fun σ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (b, w) y).tames)
        (fun w y ↦ (hJc₂ (b, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (b, w)) (fun w ↦ Ks₂ (b, w)) (σ, w))
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (b, w)) (fun w ↦ Kt₂ (b, w)) (σ, w))
      fun w ↦ u w + d (b, w)) (uIcc 0 1))
    (hFSb : ∀ σ ∈ uIcc (0 : ℝ) 1, (ω.floerSobolevOperator 2
      (fun w y ↦ (Floer.pathAlmostComplex h₀ (fun w y ↦ (hJc₁ (b, w) y).tames)
        (fun w y ↦ (hJc₂ (b, w) y).tames) (σ, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Ks₁ (b, w)) (fun w ↦ Ks₂ (b, w)) (σ, w))
      (fun w ↦ Floer.pathHamiltonian (fun w ↦ Kt₁ (b, w)) (fun w ↦ Kt₂ (b, w)) (σ, w))
      fun w ↦ u w + d (b, w)).IsFredholm) (o) :
    detLineOrientationTransport 0 1 hSb hFSb (Module.Ray.map (LinearMap.detLineCongrOfEq
        (by simp only [Floer.pathAlmostComplex_zero, Floer.pathHamiltonian_zero]))
        (detLineOrientationTransport a b hT₁ hF₁ o)) =
      Module.Ray.map (LinearMap.detLineCongrOfEq
        (by simp only [Floer.pathAlmostComplex_one, Floer.pathHamiltonian_one]))
        (detLineOrientationTransport a b hT₂ hF₂ (Module.Ray.map (LinearMap.detLineCongrOfEq
          (by simp only [Floer.pathAlmostComplex_one, Floer.pathHamiltonian_one]))
          (detLineOrientationTransport 0 1 hSa hFSa (Module.Ray.map (LinearMap.detLineCongrOfEq
            (by simp only [Floer.pathAlmostComplex_zero, Floer.pathHamiltonian_zero])) o)))) := by
  -- Along `u` the paths of moved data, and the segments between them, have the operators of the
  -- original paths and segments along the maps `u + d(μ, ·)`.
  have hop₁ (μ : ℝ) :=
    floerSobolevOperator_fun_add_path ω J₁ Ks₁ hKt₁ hu (hd.of_le (by norm_num)) μ
  have hop₂ (μ : ℝ) :=
    floerSobolevOperator_fun_add_path ω J₂ Ks₂ hKt₂ hu (hd.of_le (by norm_num)) μ
  have hS (μ : ℝ) (σ : ℝ) (_ : σ ∈ uIcc (0 : ℝ) 1) :=
    floerSobolevOperator_fun_add_pathAlmostComplex ω h₀ (Ks₁ := Ks₁) (Ks₂ := Ks₂) hJc₁ hJc₂ hKt₁
      hKt₂ hu
      (hd.of_le (by norm_num)) μ σ
  obtain ⟨hJ₁', hKs₁', hKt₁'⟩ := contDiff_comp_add_right ω hJ₁ hKs₁ hKt₁ hd
  obtain ⟨hJ₂', hKs₂', hKt₂'⟩ := contDiff_comp_add_right ω hJ₂ hKs₂ hKt₂ hd
  -- The square of moved data along `u` commutes.
  have key := fun o ↦
    detLineOrientationTransport_floerSobolevOperator_pathAlmostComplex_comm ω hω h₀
    (J₁ := fun p y ↦ J₁ p (y + d p)) (J₂ := fun p y ↦ J₂ p (y + d p))
    (Ks₁ := fun p y ↦ Ks₁ p (y + d p)) (Ks₂ := fun p y ↦ Ks₂ p (y + d p))
    (Kt₁ := fun p y ↦ Kt₁ p (y + d p) -
      ω (fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) y)
    (Kt₂ := fun p y ↦ Kt₂ p (y + d p) -
      ω (fderiv ℝ (fun w ↦ d (p.1, w)) p.2 stdComplexLineImag) y)
    (fun μ hμ ↦ isCylindricalNearEnds_path_comp_add_right ω (hcyl₁ μ hμ) hd₀ hJ₁' hKs₁' hKt₁')
    (fun μ hμ ↦ isCylindricalNearEnds_path_comp_add_right ω (hcyl₂ μ hμ) hd₀ hJ₂' hKs₂' hKt₂')
    hJ₁' hJ₂' hKs₁' hKt₁' hKs₂' hKt₂' (fun p y ↦ hJc₁ p _) (fun p y ↦ hJc₂ p _) hu hXm hHm
    hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp
    (hT₁.congr fun μ _ ↦ (hop₁ μ).symm) (fun μ hμ ↦ hop₁ μ ▸ hF₁ μ hμ)
    (hT₂.congr fun μ _ ↦ (hop₂ μ).symm) (fun μ hμ ↦ hop₂ μ ▸ hF₂ μ hμ)
    (hSa.congr fun σ hσ ↦ (hS a σ hσ).symm) (fun σ hσ ↦ hS a σ hσ ▸ hFSa σ hσ)
    (hSb.congr fun σ hσ ↦ (hS b σ hσ).symm) (fun σ hσ ↦ hS b σ hσ ▸ hFSb σ hσ) o
  -- Read the sides of the square through the original data and maps.
  exact detLineOrientationTransport_comm_of_eqOn (fun μ _ ↦ hop₁ μ) (fun μ _ ↦ hop₂ μ) (hS a)
    (hS b) hT₁ hF₁ hT₂ hF₂ hSa hFSa hSb hFSb
    (by simp only [Floer.pathAlmostComplex_zero, Floer.pathHamiltonian_zero])
    (by simp only [Floer.pathAlmostComplex_one, Floer.pathHamiltonian_one])
    (by simp only [Floer.pathAlmostComplex_zero, Floer.pathHamiltonian_zero])
    (by simp only [Floer.pathAlmostComplex_one, Floer.pathHamiltonian_one]) key o

end Map

end TauCeti.SymplecticForm
