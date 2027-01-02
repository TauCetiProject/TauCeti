/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Family
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family
public import TauCeti.Geometry.Symplectic.Floer.OrbitDegree
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.MeasureTheory.Function.Lp.ApplyToLp
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ImplicitFunction.Data
import TauCeti.Analysis.Fredholm.LevelSet.Basic
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.Cylinder.WeakDeriv
import TauCeti.Geometry.Manifold.Boundary.Slab
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family.ExponentIndependence
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family.Nearby
import TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family.ZeroSet
import TauCeti.Topology.OpenPartialHomeomorph.CompactImage
import TauCeti.Topology.OpenPartialHomeomorph.SubspaceGerm

/-!
# Regular moduli spaces of families of continuation data are manifolds

Let `(V, ω)` be a symplectic vector space and let `(J_p, H_p)` be Floer data on the cylinder that
depend smoothly on a parameter `p` in an open subset `O` of a finite-dimensional space `P`, of
period one in `t` and cylindrical near the ends, with ends `(J₋, H₋)` and `(J₊, H₊)` that do not
depend on `p`, and with `J_p` tamed by `ω`. Let `B` be a compact set in which the one-periodic
orbits of `H₋` and `H₊` are nondegenerate, and let the suspended Hamiltonian vector fields of `H₋`
and `H₊` be globally Lipschitz, so that the time-one flows are defined. The solutions of the family
from an orbit `x₋` of `H₋` to an orbit `x₊` of `H₊`, with values in `B`, form the space
`TauCeti.SymplecticForm.connectingCylinderFamilySpace` of pairs `(p, u)`. This file describes it
near a solution `(p₀, w)` with values in a compact set of which `B` is a neighbourhood, in terms of
the linearized operator `D_w` of the data at `p₀` on `W^{1,q}(ℝ × S¹, V)`, `2 < q < ∞`, and of the
derivative `S` of the Floer operator along `w` in the parameter.

* If `D_w` is Fredholm and `(μ, ξ) ↦ S μ + D_w ξ` is onto, the space is near `(p₀, w)` homeomorphic
  to an open subset of `ℝ^d`, where `d` is the index of `D_w` plus the dimension of `P`
  (`TauCeti.SymplecticForm.exists_openPartialHomeomorph_connectingCylinderFamilySpace`).
* If `D_w` itself is bijective, the parameter `(p, u) ↦ p` is a chart near `(p₀, w)`
  (`TauCeti.SymplecticForm.exists_openPartialHomeomorph_connectingCylinderFamilySpace_eq_fst`).

Now let `V` be a complex inner product space with `ω = Im ⟪·, ·⟫` and let the `J_p` be compatible
with `ω`. For a regular path of data, `P = ℝ`, and orbits `x₋` and `x₊` of the same degree, suppose
that each solution over `[0, 1]` has values in a compact set of which `B` is a neighbourhood. Then
the first statement applies with `d = 1` to all solutions over `[0, 1]`, and the second to the
solutions over `0` and `1`. So the space of the solutions over `[0, 1]` is a one-manifold with
boundary, and its boundary points are the solutions for the data at `0` and at `1`
(`TauCeti.SymplecticForm.`
`exists_chartedSpace_euclideanHalfSpace_one_connectingCylinderFamilySpace_boundary_eq`).
The ends of this one-manifold, described in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family.Breaking`, and its boundary points
are counted in `TauCeti.Geometry.Symplectic.Floer.Continuation.ChainMap.Homotopy`, to compare the
continuation maps of the data at `0` and at `1`.

Both charts come from the implicit function theorem: for `(p, ξ)` near `(p₀, 0)` the map `w + ξ` is
a solution at `p` exactly when `(p, ξ)` is a zero of a section with derivative
`(μ, ξ) ↦ S μ + D_w ξ` (`TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family.ZeroSet`),
and all solutions near `(p₀, w)` are of this form
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Family.Nearby`).

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. **120** (1989),
  575–611, on one-parameter families of Floer data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 11.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev Floer
open StripSobolev (stripMeasure)

section Charts

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {H : P → ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B B₀ : Set V}
  {O : Set P} {u₀ : ℝ × ℝ → V} {xm xp : ℝ → V} {Mm Mp : ℝ≥0} {q : ℝ≥0∞} [Fact (1 ≤ q)]

omit [NormedSpace ℝ P] in
/-- **The chart of the moduli space of a family from a chart of the zeros.** The topological part of
the construction. Suppose that, for `(p, ξ)` near `(p₀, 0)`, the map `w + ξ` is a solution at `p`
exactly when `Ψ (p, ξ) = 0`, and that all solutions near `(p₀, w)` are of this form with `ξ` small.
Then a chart `φ` of the zeros of `Ψ` at `(p₀, 0)` gives a chart `ψ` of the space of solutions at
`(p₀, w)`, and `ψ (p, v)` is the value of `φ` at a zero with the parameter `p`. -/
private theorem exists_openPartialHomeomorph_of_zeroSet {E : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] (hq : 2 < q) (hqt : q ≠ ∞) (hO : IsOpen O) {Ks Kt : P → ℝ × ℝ → V → ℝ}
    (x₀ : ω.connectingCylinderFamilySpace J Ks Kt O B xm xp)
    {Ψ : P × CylinderSobolev.W1p V q → Lp V q stripMeasure} (h0 : Ψ (x₀.val.1, 0) = 0)
    (hΨ : ∀ᶠ r in 𝓝 (x₀.val.1, 0), Ψ r = 0 ↔ (fun z ↦ x₀.val.2 z + continuousValue q r.2 z) ∈
      ω.connectingCylinderSet (J r.1) (Ks r.1) (Kt r.1) B xm xp)
    (hnear : ∀ ρ > 0, ∀ᶠ y in 𝓝 x₀, ∃ ξ : CylinderSobolev.W1p V q, ‖ξ‖ ≤ ρ ∧
      ∀ z, y.val.2 z = x₀.val.2 z + continuousValue q ξ z)
    (φ : OpenPartialHomeomorph {r | Ψ r = 0} E) (hφ : ⟨(x₀.val.1, 0), h0⟩ ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph (ω.connectingCylinderFamilySpace J Ks Kt O B xm xp) E,
      x₀ ∈ ψ.source ∧ ∀ y ∈ ψ.source, ∃ r : {r | Ψ r = 0}, r.val.1 = y.val.1 ∧ ψ y = φ r := by
  -- The parameters `(p, ξ)` of solutions inject continuously into the space of solutions.
  let X : Set (P × CylinderSobolev.W1p V q) := {r | r.1 ∈ O ∧
    (fun z ↦ x₀.val.2 z + continuousValue q r.2 z) ∈
      ω.connectingCylinderSet (J r.1) (Ks r.1) (Kt r.1) B xm xp}
  have hx₀ := mem_connectingCylinderFamilySpace.1 x₀.property
  let G (r : X) : ω.connectingCylinderFamilySpace J Ks Kt O B xm xp :=
    ⟨(r.val.1, x₀.val.2 + (continuousValue q r.val.2).toContinuousMap),
      mem_connectingCylinderFamilySpace.2
        ⟨r.property.1, mem_connectingCylinderSpace.2 r.property.2⟩⟩
  have hGz (r : X) (z : ℝ × ℝ) : (G r).val.2 z = x₀.val.2 z + continuousValue q r.val.2 z := by
    simp [G]
  have hG : Continuous G := ((continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_add_toContinuousMap_continuousValue x₀.val.2).comp
      (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
  have hGi : Injective G := fun _ _ h ↦ Subtype.ext <| Prod.ext (congrArg (fun y ↦ y.val.1) h) <|
    add_toContinuousMap_continuousValue_injective hq hqt x₀.val.2 (congrArg (fun y ↦ y.val.2) h)
  have h0X : (x₀.val.1, (0 : CylinderSobolev.W1p V q)) ∈ X :=
    ⟨hx₀.1, by simpa using mem_connectingCylinderSpace.1 hx₀.2⟩
  have hG0 : G ⟨_, h0X⟩ = x₀ :=
    Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun z ↦ by simp [hGz]))
  obtain ⟨φ', hφ', hφφ'⟩ := OpenPartialHomeomorph.exists_mem_source_of_eventually_mem_iff (s := X)
    (t := {r | Ψ r = 0}) (by
      filter_upwards [hΨ, (continuous_fst.tendsto
        (x₀.val.1, (0 : CylinderSobolev.W1p V q))).eventually (hO.mem_nhds hx₀.1)] with r h hr
      exact ⟨fun h' ↦ h.2 h'.2, fun h' ↦ ⟨hr, h.1 h'⟩⟩) h0X h0 φ hφ
  have hC (C) (hC : C ∈ 𝓝 (⟨_, h0X⟩ : X)) : G '' C ∈ 𝓝 (G ⟨_, h0X⟩) := by
    -- A solution near `(p₀, w)` is `(p, w + ξ)` with `(p, ξ) ∈ C`.
    obtain ⟨ρ, hρ, hρC⟩ := Metric.mem_nhds_iff.1 hC
    rw [hG0]
    filter_upwards [hnear _ (half_pos hρ), ((continuous_fst.comp continuous_subtypeVal).tendsto
      x₀).eventually (Metric.ball_mem_nhds _ hρ)] with y ⟨ξ, hξ, hyξ⟩ hy
    have hyO := mem_connectingCylinderFamilySpace.1 y.property
    refine ⟨⟨(y.val.1, ξ), hyO.1, funext hyξ ▸ mem_connectingCylinderSpace.1 hyO.2⟩, hρC ?_,
      Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun z ↦ (hyξ z).symm))⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
    exact max_lt hy (by simpa using hξ.trans_lt (half_lt_self hρ))
  obtain ⟨ψ, hψ, hψφ⟩ := φ'.exists_mem_source_of_continuous_of_image_mem_nhds hG univ_mem hGi.injOn
    hC hφ'
  refine ⟨ψ, hG0 ▸ hψ, fun y hy ↦ ?_⟩
  obtain ⟨r, hr, rfl, hry⟩ := hψφ y hy
  obtain ⟨hrt, hrφ⟩ := hφφ' r hr
  exact ⟨⟨r, hrt⟩, rfl, hry.trans hrφ⟩

variable [FiniteDimensional ℝ P] (hq : 2 < q) (hqt : q ≠ ∞) (hO : IsOpen O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun r : (P × (ℝ × ℝ)) × V ↦
    (J r.1.1 r.1.2 r.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hHper : ∀ p ∈ O, ∀ s t, H p (s, t + 1) = H p (s, t))
  (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
  (hB : IsCompact B) (hJt : ∀ p ∈ O, ∀ z x, ω.Tames (J p z x))
  (hLm : LipschitzWith Mm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Mp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
  (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
  (x₀ : ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H O B xm xp)
  (hx₀B : ∀ z, x₀.val.2 z ∈ B₀)
include hq hqt hO hcyl hH hJ hHper hJper hB hJt hLm hLp hndm hndp hxm hxp hB₀ hB₀B hx₀B

/-- **The moduli space of a family of continuation data is locally Euclidean at a regular
solution.** Let `(J_p, H_p)` be Floer data that are smooth in `(p, z, x)` for `p` in the open subset
`O` of a finite-dimensional space `P`, of period one in `t` and cylindrical near the ends, with end
data and radius independent of `p`, and with `J_p` tamed by `ω`. Let the suspended vector fields of
`H₋` and `H₊` be globally Lipschitz, let the one-periodic orbits of `H₋` and `H₊` in the compact set
`B` be nondegenerate, and let `x₋` and `x₊` be orbits of `H₋` and `H₊`.

Let `(p₀, w)` be a solution in `B` from `x₋` to `x₊`, where `w` has values in a compact set `B₀` of
which `B` is a neighbourhood. Suppose that, for some `2 < q < ∞`, the linearized operator `D_w` of
the data at `p₀` on `W^{1,q}(ℝ × S¹, V)` is Fredholm, that `(μ, ξ) ↦ S μ + D_w ξ` is onto on
`P × W^{1,q}`, where `S` is the derivative of the Floer operator along `w` in the parameter, and
that the index of `D_w` plus the dimension of `P` is `d`. Then a neighbourhood of `(p₀, w)` in
`TauCeti.SymplecticForm.connectingCylinderFamilySpace` is homeomorphic to an open subset of
`ℝ^d`. -/
theorem exists_openPartialHomeomorph_connectingCylinderFamilySpace {d : ℕ}
    (hF : (ω.floerSobolevOperator q (fun z y ↦ (J x₀.val.1 z y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (H x₀.val.1) x₀.val.2).IsFredholm)
    (hs : Surjective ((applyToLpL (ω.floerParameterDeriv
      (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H x₀.val.2
        x₀.val.1) q stripMeasure).coprod (ω.floerSobolevOperator q
      (fun z y ↦ (J x₀.val.1 z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H x₀.val.1)
        x₀.val.2)))
    (hd : (ω.floerSobolevOperator q (fun z y ↦ (J x₀.val.1 z y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (H x₀.val.1) x₀.val.2).index + Module.finrank ℝ P = d) :
    ∃ φ : OpenPartialHomeomorph (ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H O B xm xp)
      (EuclideanSpace ℝ (Fin d)), x₀ ∈ φ.source := by
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  obtain ⟨hp₀, hw⟩ := mem_connectingCylinderFamilySpace.1 x₀.property
  obtain ⟨Ψ, hΨ0, hΨ, hΨiff⟩ :=
    exists_hasStrictFDerivAt_eventually_eq_zero_iff_of_mem_connectingCylinderSet_family hO hp₀ hcyl
      hH hJ hq hqt hHper hJper hB (fun p hp z x _ ↦ hJt p hp z x) hxm hxp hB₀ hB₀B
      (mem_connectingCylinderSpace.1 hw) hx₀B
  have := hF.finite_ker
  have := hF.finite_coker
  -- The derivative of the section is Fredholm of index `d`.
  rw [← ContinuousLinearMap.coprod_comp_prodComm] at hs hΨ
  have hF' := (hF.coprod_of_finiteDimensional (applyToLpL (ω.floerParameterDeriv
    (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (fun _ _ _ ↦ 0) H x₀.val.2
      x₀.val.1) q stripMeasure)).comp
    (ContinuousLinearEquiv.prodComm ℝ P (CylinderSobolev.W1p V q)).isFredholm
  have hfin := hF'.finite_ker
  have hd' := (ContinuousLinearMap.index_comp_equiv _ (ContinuousLinearEquiv.prodComm ℝ P
    (CylinderSobolev.W1p V q))).trans ((ContinuousLinearMap.index_coprod _ (applyToLpL
      (ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun _ _ _ ↦ 0) H x₀.val.2 x₀.val.1) q stripMeasure)).trans hd)
  obtain ⟨ψ, hψ, -⟩ := exists_openPartialHomeomorph_of_zeroSet hq hqt hO x₀ hΨ0 hΨiff
    (fun ρ hρ ↦ eventually_nhds_connectingCylinderFamilySpace_exists_eq_add_continuousValue hO hcyl
      hH hJ hHper hJper hB hJt hLm hLp hndm hndp hxm hxp hq hqt x₀ hF.isClosed_range hρ)
    (levelSetChartModel hΨ (LinearMap.range_eq_top.2 hs) hF'.closedComplemented_ker hfin
      ((ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hs).2 hd') hΨ0)
    (mem_levelSetChartModel_source ..)
  exact ⟨ψ.transHomeomorph (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph, by simpa using hψ⟩

/-- **The parameter is a chart of the moduli space of a family at a rigid solution.** Let the family
`(J_p, H_p)`, the orbits `x₋` and `x₊` and the solution `(p₀, w)` be as in
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_connectingCylinderFamilySpace`. If, for some
`2 < q < ∞`, the linearized operator `D_w` of the data at `p₀` on `W^{1,q}(ℝ × S¹, V)` is bijective,
then `(p, u) ↦ p` is a homeomorphism from a neighbourhood of `(p₀, w)` in
`TauCeti.SymplecticForm.connectingCylinderFamilySpace` onto an open set of parameters. -/
theorem exists_openPartialHomeomorph_connectingCylinderFamilySpace_eq_fst
    (hD : Bijective (ω.floerSobolevOperator q
      (fun z y ↦ (J x₀.val.1 z y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H x₀.val.1)
        x₀.val.2)) :
    ∃ φ : OpenPartialHomeomorph (ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H O B xm xp) P,
      x₀ ∈ φ.source ∧ ∀ y ∈ φ.source, φ y = y.val.1 := by
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  obtain ⟨hp₀, hw⟩ := mem_connectingCylinderFamilySpace.1 x₀.property
  obtain ⟨Ψ, hΨ0, hΨ, hΨiff⟩ :=
    exists_hasStrictFDerivAt_eventually_eq_zero_iff_of_mem_connectingCylinderSet_family hO hp₀ hcyl
      hH hJ hq hqt hHper hJper hB (fun p hp z x _ ↦ hJt p hp z x) hxm hxp hB₀ hB₀B
      (mem_connectingCylinderSpace.1 hw) hx₀B
  have hinv := ContinuousLinearMap.isInvertible_iff_bijective.2 hD
  have hF := hinv.isFredholm
  have := hF.finite_ker
  obtain ⟨φ, hφ, hφ'⟩ := hΨ.exists_openPartialHomeomorph_eq_fst
    (by rwa [ContinuousLinearMap.coprod_comp_inr]) hΨ0
  obtain ⟨ψ, hψ, hψφ⟩ := exists_openPartialHomeomorph_of_zeroSet hq hqt hO x₀ hΨ0 hΨiff
    (fun ρ hρ ↦ eventually_nhds_connectingCylinderFamilySpace_exists_eq_add_continuousValue hO hcyl
      hH hJ hHper hJper hB hJt hLm hLp hndm hndp hxm hxp hq hqt x₀ hF.isClosed_range hρ) φ hφ
  refine ⟨ψ, hψ, fun y hy ↦ ?_⟩
  obtain ⟨r, hr, hyr⟩ := hψφ y hy
  exact hyr.trans ((hφ' r).trans hr)

end Charts

section Path

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F}
  {J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ → ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}
  {O : Set ℝ}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hHper : ∀ p ∈ O, ∀ s t, H p (s, t + 1) = H p (s, t))
  (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
  (hB : IsCompact B) (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x)) {Lm Lp : ℝ≥0}
  (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}
  {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
  (hdeg : floerDegree hHm x = floerDegree hHp z)
include hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hdeg

/-- The linearized operator on `W^{1,q}`, for `2 ≤ q < ∞`, of a solution between orbits of the same
degree is Fredholm of index zero. -/
private theorem isFredholm_and_index_eq_zero {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 2 ≤ q) (hqt : q ≠ ∞) {p : ℝ} (hp : p ∈ O) {u : ℝ × ℝ → F}
    (hu : u ∈ ω.connectingCylinderSet (J p) (fun _ _ ↦ 0) (H p) B x z) :
    (ω.floerSobolevOperator q (fun w y ↦ (J p w y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (H p) u).IsFredholm ∧
      (ω.floerSobolevOperator q (fun w y ↦ (J p w y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (H p) u).index = 0 := by
  have hx := hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.apply_mem x)
  have hz := hndp _ (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z)
    (periodicOrbitsIn.apply_mem z)
  obtain ⟨⟨E, hE⟩, hm, hp'⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨hF, hi, -⟩ :=
    isFredholm_and_index_eq_orbitConleyZehnderIndex_sub_and_surjective_iff_of_two_le hω (hcyl p hp)
      contDiff_const (hH.contDiff_slice hp) (hJ.contDiff_slice hp) (fun _ _ ↦ rfl) (hHper p hp)
      (hJper p hp) hHm hHp hB (hJc p hp) hLm hLp (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.hasDerivAt z) hx hz hE hm hp' hq hqt
  refine ⟨hF, ?_⟩
  rw [(floerDegree_eq_floerDegree_iff hHm hHp hLm hLp hx hz).1 hdeg, sub_self] at hi
  exact_mod_cast hi

include hO in
/-- **The moduli space of a regular path of continuation data is a one-manifold with boundary.** Let
`ω = Im ⟪·, ·⟫`. Let `H_p` be homotopies from `H₋` to `H₊` and `J_p` almost complex structures
compatible with `ω`, smooth in `(p, z, x)` for `p` in an open neighbourhood `O` of `[0, 1]`, of
period one in `t` and cylindrical near the ends, with radius and end data independent of `p`. Let
the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let the one-periodic orbits
of `H₋` and `H₊` in the compact set `B` be nondegenerate.

Let `x` and `z` be orbits of `H₋` and `H₊` in `B` of the same degree. Suppose that each solution
`(p, u)` of the path in `B` from `x` to `z` is regular, that is, its extended operator is onto
(`hreg`), and that the linearized operators of the solutions at `p = 0` and at `p = 1` are onto
(`hreg₀`, `hreg₁`). Suppose also that each solution takes values in a compact set of which `B` is a
neighbourhood (`hconf`).

Then the space of the solutions over `[0, 1]` carries an atlas modelled on the half-line whose
boundary consists of the solutions for the data at `0` and at `1`. The atlas is topological: no
compatibility of its charts is claimed. -/
theorem exists_chartedSpace_euclideanHalfSpace_one_connectingCylinderFamilySpace_boundary_eq
    (hIO : Icc (0 : ℝ) 1 ⊆ O)
    (hreg : ∀ p ∈ Icc (0 : ℝ) 1, ∀ u ∈ ω.connectingCylinderSet (J p) (fun _ _ ↦ 0) (H p) B x z,
      Surjective (ω.floerCylinderExtendedOperator J (fun _ _ _ ↦ 0) H p u))
    (hreg₀ : ∀ u ∈ ω.connectingCylinderSet (J 0) (fun _ _ ↦ 0) (H 0) B x z,
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J 0 w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H 0) u))
    (hreg₁ : ∀ u ∈ ω.connectingCylinderSet (J 1) (fun _ _ ↦ 0) (H 1) B x z,
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J 1 w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H 1) u))
    (hconf : ∀ p ∈ Icc (0 : ℝ) 1, ∀ u ∈ ω.connectingCylinderSet (J p) (fun _ _ ↦ 0) (H p) B x z,
      ∃ B₀, IsCompact B₀ ∧ B ∈ 𝓝ˢ B₀ ∧ ∀ w, u w ∈ B₀) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1)
        (ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H (Icc (0 : ℝ) 1) B x z),
      (𝓡∂ 1).boundary (ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H (Icc (0 : ℝ) 1) B x z) =
        {y : ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H (Icc (0 : ℝ) 1) B x z |
          y.val.1 = 0 ∨ y.val.1 = 1} := by
  have hxm := periodicOrbitsIn.hasDerivAt x
  have hxp := periodicOrbitsIn.hasDerivAt z
  have hx := hndm _ (periodicOrbitsIn.periodic x) hxm (periodicOrbitsIn.apply_mem x)
  have hz := hndp _ (periodicOrbitsIn.periodic z) hxp (periodicOrbitsIn.apply_mem z)
  have hJt (p : ℝ) (hp : p ∈ O) (z : ℝ × ℝ) (x : F) : ω.Tames (J p z x) := (hJc p hp z x).tames
  -- Any exponent larger than two will do.
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hq : (2 : ℝ≥0∞) < 4 := by norm_num
  have hqt : (4 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  -- The solutions over `[0, 1]` are a slab of the space of the solutions over `O`.
  have hslab : ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H (Icc (0 : ℝ) 1) B x z =
      ω.connectingCylinderFamilySpace J (fun _ _ _ ↦ 0) H O B x z ∩ Prod.fst ⁻¹' Icc (0 : ℝ) 1 :=
    Set.ext fun y ↦ by
      simp only [mem_connectingCylinderFamilySpace, mem_inter_iff, mem_preimage]
      exact ⟨fun h ↦ ⟨⟨hIO h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
  rw [hslab]
  refine exists_chartedSpace_euclideanHalfSpace_one_inter_preimage_Icc_boundary_eq
    (F := EuclideanSpace ℝ (Fin 1)) finrank_euclideanSpace_fin continuous_fst.continuousOn
    zero_lt_one (fun y hy ↦ ?_) fun y hy ↦ ?_
  · have hyI := Ioo_subset_Icc_self hy
    have hyu := mem_connectingCylinderSpace.1 (mem_connectingCylinderFamilySpace.1 y.property).2
    obtain ⟨B₀, hB₀, hB₀B, hyB₀⟩ := hconf _ hyI _ hyu
    obtain ⟨hF, hi⟩ := isFredholm_and_index_eq_zero hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
      hndp hdeg hq.le hqt (hIO hyI) hyu
    exact exists_openPartialHomeomorph_connectingCylinderFamilySpace hq hqt hO hcyl hH hJ hHper
      hJper hB hJt hLm hLp hndm hndp hxm hxp hB₀ hB₀B y hyB₀ hF
      (surjective_coprod_floerSobolevOperator_of_surjective_floerCylinderExtendedOperator hω hO
        (hIO hyI) hcyl hH hJ (hHper _ (hIO hyI)) (hJper _ (hIO hyI)) hB (hJc _ (hIO hyI)) hLm hLp
        hxm hxp hx hz hq.le hqt hyu (hreg _ hyI _ hyu))
      (by rw [hi, Module.finrank_self, zero_add, Nat.cast_one])
  · have hyI : y.val.1 ∈ Icc (0 : ℝ) 1 := by rcases hy with h | h <;> simp [h]
    have hyu := mem_connectingCylinderSpace.1 (mem_connectingCylinderFamilySpace.1 y.property).2
    obtain ⟨B₀, hB₀, hB₀B, hyB₀⟩ := hconf _ hyI _ hyu
    obtain ⟨⟨E, hE⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hyu
    have hs₂ : Surjective (ω.floerSobolevOperator 2
        (fun w v ↦ (J y.val.1 w v).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H y.val.1)
          y.val.2) := by
      rcases hy with h | h <;> rw [h] at hyu ⊢
      exacts [hreg₀ _ hyu, hreg₁ _ hyu]
    exact exists_openPartialHomeomorph_connectingCylinderFamilySpace_eq_fst hq hqt hO hcyl hH hJ
      hHper hJper hB hJt hLm hLp hndm hndp hxm hxp hB₀ hB₀B y hyB₀
      (bijective_floerSobolevOperator_of_mem_floerCylinderSet_of_two_le hω (hcyl _ (hIO hyI))
        contDiff_const (hH.contDiff_slice (hIO hyI)) (hJ.contDiff_slice (hIO hyI)) (fun _ _ ↦ rfl)
        (hHper _ (hIO hyI)) (hJper _ (hIO hyI)) hHm hHp hB (hJc _ (hIO hyI)) hLm hLp hxm hxp hx hz
        hE hm hp hs₂ ((floerDegree_eq_floerDegree_iff hHm hHp hLm hLp hx hz).1 hdeg) hq.le hqt)

end Path

end TauCeti.SymplecticForm
