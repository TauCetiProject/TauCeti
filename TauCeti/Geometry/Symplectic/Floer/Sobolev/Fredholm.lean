/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.Fredholm
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.Continuation.SemiFredholm
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Geometry.Symplectic.Floer.Sobolev.UnitaryFrame
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# The index of the linearized Floer operator depends only on the asymptotic data

Let `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` be the Sobolev realization
(`TauCeti.SymplecticForm.floerSobolevOperator 2`) of the linearized Floer operator
`D_u ξ = ∂s ξ + J(z, u z) ∂t ξ + A(z) ξ` along a map `u : ℝ × ℝ → V` of the cylinder into a
finite-dimensional symplectic inner product space `V`, for Floer data that are cylindrical near
the ends (`TauCeti.Floer.IsCylindricalNearEnds`) and `C¹` on the whole cylinder (with `C²`
Hamiltonians), with almost complex structures compatible with `ω`. This file shows that the
Fredholm property and the index of `D_u` do not depend on `u` beyond its asymptotic orbits, nor on
the Floer data beyond their end Hamiltonians: in particular they do not depend on the almost
complex structures, also on the ends. In a unitary trivialization (`ω = Im ⟪·, ·⟫`) with
one-periodic `C³` end Hamiltonians, `D_u` is Fredholm for every compatible almost complex structure
when the asymptotic orbits are one-periodic and nondegenerate.

* **Invariance under the map.** Let `u` and `u'` be `C¹` maps whose loops converge uniformly to the
  same nondegenerate one-periodic orbits `x₋` at `-∞` and `x₊` at `+∞`, with slice defects
  `∂t u - X_{H±_t}(u)` tending uniformly to zero at the ends. Then `D_u` is Fredholm exactly when
  `D_{u'}` is (`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_iff_of_cylindrical`), and
  then the two have the same index
  (`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical`).
* **With a weight.** The same holds for the realization `D_u - c(s)` of the operator conjugated by
  an exponential weight whose slope `c` is `δ±` near `±∞`, when the shifted fields
  `dX_{H±_t}(x±(t)) - δ± J±_t(x±(t))` have nondegenerate return maps
  (`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator_iff_of_cylindrical`), with the
  same index
  (`TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_of_cylindrical_of_tendsto`):
  along the segment of maps the weight does not change, so the weighted semi-Fredholm estimate
  holds throughout. The unweighted statements are its case `c = 0`.
* **Invariance under the data.** Let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be Floer data with the
  same end Hamiltonians `H₋_t` and `H₊_t`, possibly cylindrical from different radii on, and with
  possibly different almost complex structures, also on the ends. Then along the same map `u` the
  operator of the first data is Fredholm exactly when that of the second data is
  (`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_iff_of_cylindrical_data`), and then the
  two have the same index
  (`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`). For instance, the
  index along a continuation cylinder does not depend on the choice of the homotopy between its
  end Hamiltonians, nor on any of the almost complex structures.
* **Along families of data.** Along a family of data `(J_μ, K_{s,μ}, K_{t,μ})`, jointly `C¹` in
  the parameter `μ` (with `C²` Hamiltonians) and cylindrical near the ends with end Hamiltonians
  `H±_μ` that may move with `μ` while their suspended vector fields stay globally Lipschitz and
  `x±` stay nondegenerate orbits of them, the Fredholm property and the index of `D_u` are
  constant over a preconnected set of parameters
  (`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_and_index_eq_of_family`). The slice
  defects need only tend to zero for the end Hamiltonians at one parameter: those for two
  Hamiltonians with a common orbit tend to zero together
  (`TauCeti.SymplecticForm.tendstoUniformlyOn_sliceDefect_hamiltonianVectorField_of_hasDerivAt`,
  in `TauCeti.Geometry.Symplectic.Floer.EndLinearization`). This gives the homotopy invariance of
  the index in the end Hamiltonians, in `TauCeti.Geometry.Symplectic.Floer.Sobolev.Homotopy`.
  When the end Hamiltonians are fixed, the operators `D_u` of a family of data with parameters in
  any proper normed space depend continuously on the parameter in the operator norm
  (`TauCeti.SymplecticForm.continuousOn_floerSobolevOperator_family`), as orientation transport
  of their determinant lines needs.
* **Equal ends.** In a unitary trivialization, where `V = F` is a finite-dimensional complex inner
  product space with `ω = Im ⟪·, ·⟫`, take the `s`-independent Floer data `(i, 0, H_t)` of a
  Hamiltonian `H`: complex structure `J = i`, `K_s = 0` and `K_t = H_t`. The linearized operator for
  these data along any map `u` from a nondegenerate one-periodic orbit `x` of `H` to itself is
  Fredholm
  (`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_isNondegenerateFixedPt`) of index
  zero (`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_zero_of_isNondegenerateFixedPt`). This
  holds for any `C¹` map `u` whose loops converge uniformly to `x` at both ends, with slice defects
  tending uniformly to zero there; `u` need not solve the Floer equation (it may be, for instance,
  a pre-glued map). By the invariance under the data, the same holds for all Floer data with the
  Hamiltonian `H` at both ends and any compatible almost complex structures, such as those of a
  continuation cylinder from `H` to itself. For such data, the Fredholm property is the equal-ends
  case of `TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`
  below, and index zero is
`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_zero_of_isNondegenerateFixedPt_of_cylindrical`
  for them.
* **Every compatible almost complex structure.** In a unitary trivialization, for Floer data
  `(J, K_s, K_t)` with any compatible almost complex structures, along a map `u` asymptotic to
  nondegenerate orbits `x₋` and `x₊`, which may differ, `D_u` is Fredholm
  (`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`; along a
  Floer trajectory with data `(J_t, 0, H_t)`,
  `TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_compatible`), with the index of the
  data `(i, K_s, K_t)`. For these data the parametrix of
  `TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical` applies, since `D_u` and
  the stationary operators at its ends share the principal part `∂s + i ∂t`; the invariance under
  the data then passes from `i` to `J`.

The proof of the invariance under the map deforms `u` into `u'` along the segment
`u_λ = u + λ (u' - u)`. Every `u_λ` has the same asymptotic orbits, so the semi-Fredholm estimate
(`TauCeti.SymplecticForm.exists_hasSemiFredholmEstimate_floerJetCoeff_of_cylindrical`) holds along
the whole segment. The coefficient field of `D_{u_λ}` at `z` is a continuous function of
`(z, u_λ z, ∂t u_λ z)`, which only depends on `z` through a compact set because the data are
cylindrical near the ends, and `u_λ` and `∂t u_λ` are bounded on the strip. So the coefficient
fields depend continuously on `λ` in `L^∞`, and the Fredholm property and the index are constant
along the segment (`TauCeti.CylinderSobolev.isFredholm_and_index_eq_of_hasSemiFredholmEstimate`).
The proof of the invariance under the data deforms the data instead, keeping `u`: the Hamiltonians
along the segment `K_λ = K + λ (K' - K)`, and the almost complex structures along the continuation
homotopy `TauCeti.Floer.continuationAlmostComplex` from `J` to `J'`, whose Cayley coordinates
relative to a fixed compatible structure run along the segment between those of `J` and `J'`, so
that the structures stay compatible. Every `(J_λ, K_λ)` is cylindrical near the ends with the
same end Hamiltonians, its almost complex structures on the ends are compatible, being points of
the continuation homotopy, and the coefficient field of the data at `λ` is a continuous function
of `(λ, z, u z, ∂t u z)`, so the same argument applies.
At a stationary cylinder over a nondegenerate orbit, `D_u` is invertible in a unitary
trivialization
(`TauCeti.SymplecticForm.isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt`), which
gives the case of equal ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm index of `∂s + J ∂t + S(s, t)`, which depends
  only on the asymptotic operators.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc. 27
  (1995), 1–33, on the homotopy invariance of the index of operators with fixed limits.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Section 2.5, on the
  Cayley transform and the convexity of the space of compatible structures.
-/

public section

noncomputable section

open Filter Set Function MeasureTheory Topology ContinuousLinearMap Metric
open scoped NNReal ENNReal Manifold

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure tendsto_eLpNorm_sub_of_forall_dist_lt)

section Coefficient

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The coefficient field of the linearized Floer operator at `z`, as a function of `z`, the value
`y = u z` and the slice velocity `d = ∂t u z` of the map. The data are indexed by a parameter
`p.1 ∈ P`: the point `z` itself, or `z` together with the parameter of a family of data. -/
private def jetCoeffAt {P : Type*} (ω : SymplecticForm V) (J : P → V → V →L[ℝ] V)
    (Ks Kt : P → V → ℝ) (p : P × V × V) : V × V × V →L[ℝ] V :=
  (fst ℝ V V).comp (snd ℝ V (V × V)) +
    (J p.1 p.2.1).comp ((snd ℝ V V).comp (snd ℝ V (V × V))) +
    ((fderiv ℝ (J p.1) p.2.1).flip (p.2.2 - ω.hamiltonianVectorField (Kt p.1) p.2.1) -
      fderiv ℝ (ω.hamiltonianVectorField (Ks p.1)) p.2.1 -
      (J p.1 p.2.1).comp (fderiv ℝ (ω.hamiltonianVectorField (Kt p.1)) p.2.1)).comp
      (fst ℝ V (V × V))

/-- The coefficient field of the linearized Floer operator along `u` at `z` is `jetCoeffAt` at
`(z, u z, ∂t u z)`: both unfold to the same expression, `stdComplexLineImag` being `(0, 1)`. -/
private theorem floerJetCoeff_eq_jetCoeffAt (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerJetCoeff J Ks Kt u z = jetCoeffAt ω J Ks Kt (z, u z, fderiv ℝ u z (0, 1)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [floerJetCoeff_apply, floerLinearizationCoeff_apply, jetCoeffAt, stdComplexLineImag_eq]

/-- `jetCoeffAt` is continuous when the data are `C¹` (with `C²` Hamiltonians) jointly in the
parameter and the target point. -/
private theorem continuous_jetCoeffAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ω : SymplecticForm V) {J : P → V → V →L[ℝ] V} {Ks Kt : P → V → ℝ}
    (hJ : ContDiff ℝ 1 fun p : P × V ↦ J p.1 p.2)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) :
    Continuous (jetCoeffAt ω J Ks Kt) := by
  have hπ : Continuous fun p : P × V × V ↦ (p.1, p.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hXs := (continuous_fderiv_slice_right (f := fun z ↦ ω.hamiltonianVectorField (Ks z))
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hKs)).comp hπ
  have hXt := ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hKt
  have hdXt := (continuous_fderiv_slice_right
    (f := fun z ↦ ω.hamiltonianVectorField (Kt z)) hXt).comp hπ
  have hJp : Continuous fun p : P × V × V ↦ J p.1 p.2.1 := hJ.continuous.comp hπ
  have hXtp : Continuous fun p : P × V × V ↦ ω.hamiltonianVectorField (Kt p.1) p.2.1 :=
    hXt.continuous.comp hπ
  have hflip : Continuous fun p : P × V × V ↦
      (fderiv ℝ (J p.1) p.2.1).flip (p.2.2 - ω.hamiltonianVectorField (Kt p.1) p.2.1) :=
    ((flipₗᵢ ℝ V V V).continuous.comp ((continuous_fderiv_slice_right hJ).comp hπ)).clm_apply
      (continuous_snd.snd.sub hXtp)
  exact (continuous_const.fun_add (hJp.clm_comp continuous_const)).fun_add
    (((hflip.fun_sub hXs).fun_sub (hJp.clm_comp hdXt)).clm_comp continuous_const)

/-- Floer data cylindrical near the ends with radius `R` give the same coefficient field at `z`
and at the point `(projIcc (-|R|) |R| _ z.1, z.2)` of `[-|R|, |R|] × ℝ` nearest to `z`. -/
private theorem jetCoeffAt_projIcc (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u) (z : ℝ × ℝ) (y d : V) :
    jetCoeffAt ω (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt (z, y, d) =
      jetCoeffAt ω (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        (((projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) z.1 : ℝ), z.2), y, d) := by
  obtain ⟨s, t⟩ := z
  obtain ⟨hJ, hKs, hKt⟩ := hcyl.eq_projIcc s t
  simp only [jetCoeffAt, hJ, hKs, hKt]

/-- **The coefficient field is a continuous function of the point, the value and the slice
velocity.** For Floer data cylindrical near the ends with radius `R` and `C¹` (with `C²`
Hamiltonians) on the whole cylinder, there is a continuous `g` such that along every map `v` the
coefficient field of the linearized Floer operator at `z` is the value of `g` at the point
`(projIcc (-|R|) |R| _ z.1, z.2)` of `[-|R|, |R|] × ℝ` nearest to `z`, the value `v z` and the
slice velocity `∂t v z`. -/
theorem exists_continuous_floerJetCoeff_eq (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) :
    ∃ g : (ℝ × ℝ) × V × V → V × V × V →L[ℝ] V, Continuous g ∧ ∀ (v : ℝ × ℝ → V) (z : ℝ × ℝ),
      ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v z =
        g (((projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) z.1 : ℝ), z.2), v z,
          fderiv ℝ v z (0, 1)) :=
  ⟨jetCoeffAt ω _ Ks Kt, continuous_jetCoeffAt ω hJ hKs hKt, fun v z ↦ by
    rw [floerJetCoeff_eq_jetCoeffAt, jetCoeffAt_projIcc ω hcyl]⟩

/-- **Maps with close values and slice velocities have close coefficient fields.** For Floer data
cylindrical near the ends and `C¹` (with `C²` Hamiltonians) on the whole cylinder, let `u` be
bounded on the strip `ℝ × [0, 1]` together with its derivative in `t`. Then for `r > 0` there is
`δ > 0` such that the coefficient fields of the linearized Floer operators along `v` and `u` are at
distance less than `r` at every point of the strip where `(v, ∂t v)` and `(u, ∂t u)` are at distance
less than `δ`. The data need only be cylindrical along some map `w`. -/
theorem exists_pos_forall_dist_floerJetCoeff_lt (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {w u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R w)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) {B : ℝ}
    (hB : ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → ‖(u z, fderiv ℝ u z (0, 1))‖ ≤ B) {r : ℝ}
    (hr : 0 < r) :
    ∃ δ > 0, ∀ (v : ℝ × ℝ → V) (z : ℝ × ℝ), z.2 ∈ Icc (0 : ℝ) 1 →
      dist (v z, fderiv ℝ v z (0, 1)) (u z, fderiv ℝ u z (0, 1)) < δ →
      dist (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt v z)
        (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u z) < r := by
  obtain ⟨g, hg, hgu⟩ := ω.exists_continuous_floerJetCoeff_eq hcyl hJ hKs hKt
  -- The coefficients are a continuous function `g` of the point, the value and the slice velocity,
  -- which stay in a compact set where `(v, ∂t v)` is at distance at most `1` from `(u, ∂t u)`.
  have hK : IsCompact ((Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall (0 : V × V) (B + 1)) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) r hr
  refine ⟨min δ 1, lt_min hδ one_pos, fun v z hz hd ↦ ?_⟩
  rw [lt_min_iff] at hd
  rw [hgu, hgu]
  refine hδg _ ⟨⟨Subtype.property _, hz⟩, ?_⟩ _ ⟨⟨Subtype.property _, hz⟩, ?_⟩ ?_
  · rw [dist_eq_norm] at hd
    exact mem_closedBall_zero_iff.2 ((norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add (hB z hz) hd.2.le))
  · exact mem_closedBall_zero_iff.2 ((hB z hz).trans (by linarith))
  · rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hd.1

/-- The end data of Floer data cylindrical near the ends, `C¹` on the whole cylinder (with `C²`
Hamiltonian `K_t`) and compatible, are `C¹` (with `C²` Hamiltonians) and compatible. -/
private theorem endData_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKt : ContDiff ℝ 2 (uncurry Kt)) (hJc : ∀ z y, ω.Compatible (J z y)) :
    ((ContDiff ℝ 1 fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      ContDiff ℝ 2 (uncurry Hm) ∧ ∀ t y, ω.Compatible (Jm t y)) ∧
    ((ContDiff ℝ 1 fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
      ContDiff ℝ 2 (uncurry Hp) ∧ ∀ t y, ω.Compatible (Jp t y)) :=
  ⟨⟨(hcyl.contDiff_endData_neg hJ hKt).1, (hcyl.contDiff_endData_neg hJ hKt).2,
      fun t ↦ hcyl.almostComplex_eq_of_le_neg (-R, t) le_rfl ▸ hJc (-R, t)⟩,
    ⟨(hcyl.contDiff_endData_pos hJ hKt).1, (hcyl.contDiff_endData_pos hJ hKt).2,
      fun t ↦ hcyl.almostComplex_eq_of_le (R, t) le_rfl ▸ hJc (R, t)⟩⟩

/-- **Uniform closeness of the coefficient fields along a segment of maps.** For data cylindrical
near the ends and `C¹` on the whole cylinder (with `C²` Hamiltonians), and differentiable maps
`u`, `u'` which are bounded on the strip `ℝ × [0, 1]` together with their derivatives in `t`, the
coefficient fields of the linearized Floer operator along `u + μ (u' - u)` and `u + lam (u' - u)`
are uniformly close on the strip for `μ` close to `lam`. -/
private theorem exists_pos_forall_dist_floerJetCoeff_add_smul_sub_lt (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u u' : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ u') {B : ℝ}
    (hB : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t)‖ ≤ B ∧ ‖u' (s, t)‖ ≤ B ∧
      ‖fderiv ℝ u (s, t) (0, 1)‖ ≤ B ∧ ‖fderiv ℝ u' (s, t) (0, 1)‖ ≤ B) (lam : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∃ η > 0, ∀ μ, |μ - lam| < η → ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      dist (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          (u + μ • (u' - u)) z)
        (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          (u + lam • (u' - u)) z) < r := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 0 ⟨le_rfl, zero_le_one⟩).1
  have hjet (μ : ℝ) (z : ℝ × ℝ) :
      ((u + μ • (u' - u)) z, fderiv ℝ (u + μ • (u' - u)) z (0, 1)) =
        (u z, fderiv ℝ u z (0, 1)) +
          μ • ((u' z, fderiv ℝ u' z (0, 1)) - (u z, fderiv ℝ u z (0, 1))) := by
    ext <;> simp [fderiv_add_smul_sub_apply (hu _) (hu' _)]
  have hsub (z : ℝ × ℝ) (hz : z.2 ∈ Icc (0 : ℝ) 1) :
      ‖(u z, fderiv ℝ u z (0, 1))‖ ≤ B ∧
        ‖(u' z, fderiv ℝ u' z (0, 1)) - (u z, fderiv ℝ u z (0, 1))‖ ≤ 2 * B := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hB z.1 z.2 hz
    have h : ‖(u z, fderiv ℝ u z (0, 1))‖ ≤ B := norm_prod_le_iff.2 ⟨h₁, h₃⟩
    have h' : ‖(u' z, fderiv ℝ u' z (0, 1))‖ ≤ B := norm_prod_le_iff.2 ⟨h₂, h₄⟩
    exact ⟨h, (norm_sub_le _ _).trans (by linarith)⟩
  obtain ⟨δ, hδ, h⟩ := ω.exists_pos_forall_dist_floerJetCoeff_lt hcyl hJ hKs hKt
    (u := u + lam • (u' - u)) (B := B + |lam| * (2 * B)) (fun z hz ↦ by
      rw [hjet]
      refine (norm_add_le _ _).trans (add_le_add (hsub z hz).1 ?_)
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact (hsub z hz).2) hr
  refine ⟨δ / (2 * B + 1), by positivity, fun μ hμ z hz ↦ h _ z hz ?_⟩
  -- The two jets differ by `(μ - lam) (u' - u)` in the value and the slice velocity.
  rw [hjet, hjet, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  calc _ ≤ |μ - lam| * (2 * B + 1) := by gcongr; linarith [(hsub z hz).2]
    _ < δ / (2 * B + 1) * (2 * B + 1) := by gcongr
    _ = δ := div_mul_cancel₀ _ (by positivity)

/-- **Continuity of the coefficient fields along a segment of maps in `L^∞`.** Under the
hypotheses of `exists_pos_forall_dist_floerJetCoeff_add_smul_sub_lt`, with `u` and `u'` of class
`C¹`, the coefficient field of the linearized Floer operator along `u + μ (u' - u)` depends
continuously on `μ` in `L^∞` of the strip. -/
private theorem tendsto_eLpNorm_floerJetCoeff_add_smul_sub (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u u' : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hu : ContDiff ℝ 1 u) (hu' : ContDiff ℝ 1 u') {B : ℝ}
    (hB : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t)‖ ≤ B ∧ ‖u' (s, t)‖ ≤ B ∧
      ‖fderiv ℝ u (s, t) (0, 1)‖ ≤ B ∧ ‖fderiv ℝ u' (s, t) (0, 1)‖ ≤ B) (lam : ℝ) :
    Tendsto (fun μ : ℝ ↦ eLpNorm
      (ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          (u + μ • (u' - u)) -
        ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          (u + lam • (u' - u))) ∞ stripMeasure) (𝓝 lam) (𝓝 0) :=
  have hM (μ : ℝ) := ω.continuous_floerJetCoeff
    (J := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (u := u + μ • (u' - u))
    (fun _ ↦ hJ.contDiffAt) (fun _ ↦ hKs.contDiffAt) (fun _ ↦ hKt.contDiffAt)
    (hu.add ((hu'.sub hu).const_smul μ))
  tendsto_eLpNorm_sub_of_forall_dist_lt
    (.of_forall fun μ ↦ ((hM μ).sub (hM lam)).aestronglyMeasurable) fun _ hr ↦ by
      obtain ⟨η, hη, h⟩ := exists_pos_forall_dist_floerJetCoeff_add_smul_sub_lt ω hcyl hJ hKs hKt
        (hu.differentiable one_ne_zero) (hu'.differentiable one_ne_zero) hB lam hr
      exact Metric.eventually_nhds_iff.2 ⟨η, hη, fun μ hμ ↦ h μ hμ⟩

/-- The coefficient field at `z` of the data at parameter `μ` of a family of data is `jetCoeffAt`
of the family at `((μ, z), y, d)`. -/
private theorem jetCoeffAt_family {E : Type*} (ω : SymplecticForm V)
    (J : E × (ℝ × ℝ) → V → V →L[ℝ] V) (Ks Kt : E × (ℝ × ℝ) → V → ℝ) (μ : E)
    (p : (ℝ × ℝ) × V × V) :
    jetCoeffAt ω (fun w ↦ J (μ, w)) (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) p =
      jetCoeffAt ω J Ks Kt ((μ, p.1), p.2) :=
  rfl

/-- **Uniform closeness of the coefficient fields along a family of data.** Let
`(J_μ, K_{s,μ}, K_{t,μ})` be a family of Floer data, `C¹` jointly in the parameter `μ`, the point
of the cylinder and the target point (with `C²` Hamiltonians), cylindrical near the ends with a
common radius for the parameters in a set `P` (the end data may depend on `μ`), and let `u` be
bounded on the strip `ℝ × [0, 1]` together with its derivative in `t`. Then the coefficient fields
of the linearized Floer operators of the data at `μ ∈ P` and at `lam ∈ P` along `u` are uniformly
close on the strip for `μ` close to `lam`. The parameters lie in a proper normed space `E`, such as
`ℝ` for a path of data or `ℝ × ℝ` for a homotopy of paths. -/
private theorem exists_pos_forall_dist_floerJetCoeff_family_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (ω : SymplecticForm V)
    {J : E × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : E × (ℝ × ℝ) → V → ℝ}
    {Hm Hp : E → ℝ → V → ℝ} {Jm Jp : E → ℝ → V → AlmostComplexStructure V} {R : ℝ}
    {u : ℝ × ℝ → V} {P : Set E}
    (hcyl : ∀ μ ∈ P, Floer.IsCylindricalNearEnds (fun w ↦ J (μ, w)) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) (Jm μ) (Jp μ) (Hm μ) (Hp μ) R u)
    (hJ : ContDiff ℝ 1 fun p : (E × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) {B : ℝ}
    (hB : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t)‖ ≤ B ∧ ‖fderiv ℝ u (s, t) (0, 1)‖ ≤ B) {lam : E}
    (hlam : lam ∈ P) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ μ ∈ P, dist μ lam < η → ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 →
      dist (ω.floerJetCoeff (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u z)
        (ω.floerJetCoeff (fun w y ↦ (J (lam, w) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (lam, w)) (fun w ↦ Kt (lam, w)) u z) < r := by
  -- For `dist μ lam ≤ 1`, the arguments `((μ, (projIcc (-|R|) |R| _ z.1, z.2)), u z, ∂t u z)` of
  -- `jetCoeffAt` on the strip lie in the compact set `K`, on which `jetCoeffAt` is uniformly
  -- continuous.
  set K : Set ((E × (ℝ × ℝ)) × V × V) :=
    (closedBall lam 1 ×ˢ (Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1)) ×ˢ
      (closedBall 0 B ×ˢ closedBall 0 B)
  have hK : IsCompact K :=
    ((isCompact_closedBall lam 1).prod (isCompact_Icc.prod isCompact_Icc)).prod
      ((isCompact_closedBall 0 B).prod (isCompact_closedBall 0 B))
  have hval (μ : E) (hμ : μ ∈ P) (z : ℝ × ℝ) :
      ω.floerJetCoeff (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u z =
        jetCoeffAt ω (fun q y ↦ (J q y).toLinearMap.toContinuousLinearMap) Ks Kt
          ((μ, ((projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) z.1 : ℝ), z.2)), u z,
            fderiv ℝ u z (0, 1)) := by
    rw [floerJetCoeff_eq_jetCoeffAt, jetCoeffAt_projIcc ω (hcyl μ hμ)]
    exact jetCoeffAt_family ω (fun q y ↦ (J q y).toLinearMap.toContinuousLinearMap) Ks Kt μ _
  have hmem {μ : E} (hμ : dist μ lam ≤ 1) {z : ℝ × ℝ} (hz : z.2 ∈ Icc (0 : ℝ) 1) :
      ((μ, ((projIcc (-|R|) |R| (neg_le_self (abs_nonneg R)) z.1 : ℝ), z.2)), u z,
        fderiv ℝ u z (0, 1)) ∈ K := by
    obtain ⟨h₁, h₂⟩ := hB z.1 z.2 hz
    exact ⟨⟨mem_closedBall.2 hμ, Subtype.prop _, hz⟩, mem_closedBall_zero_iff.2 h₁,
      mem_closedBall_zero_iff.2 h₂⟩
  obtain ⟨δ, hδ, hΦ⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous
    (continuous_jetCoeffAt ω (J := fun q y ↦ (J q y).toLinearMap.toContinuousLinearMap) hJ hKs
      hKt).continuousOn) r hr
  refine ⟨min 1 δ, lt_min one_pos hδ, fun μ hμP hμ z hz ↦ ?_⟩
  rw [lt_min_iff] at hμ
  rw [hval μ hμP, hval lam hlam]
  refine hΦ _ (hmem hμ.1.le hz) _ (hmem (by simp) hz) ?_
  -- The two points differ only in the parameter.
  simpa [Prod.dist_eq] using hμ.2

/-- **Continuity of the coefficient fields along a family of data in `L^∞`.** Under the
hypotheses of `exists_pos_forall_dist_floerJetCoeff_family_lt`, with `u` of class `C¹`, the
coefficient field of the linearized Floer operator of the data at `μ` along `u` depends
continuously on `μ ∈ P` in `L^∞` of the strip. -/
private theorem tendsto_eLpNorm_floerJetCoeff_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (ω : SymplecticForm V)
    {J : E × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : E × (ℝ × ℝ) → V → ℝ}
    {Hm Hp : E → ℝ → V → ℝ} {Jm Jp : E → ℝ → V → AlmostComplexStructure V} {R : ℝ}
    {u : ℝ × ℝ → V} {P : Set E}
    (hcyl : ∀ μ ∈ P, Floer.IsCylindricalNearEnds (fun w ↦ J (μ, w)) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) (Jm μ) (Jp μ) (Hm μ) (Hp μ) R u)
    (hJ : ContDiff ℝ 1 fun p : (E × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) (hu : ContDiff ℝ 1 u)
    {B : ℝ} (hB : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t)‖ ≤ B ∧ ‖fderiv ℝ u (s, t) (0, 1)‖ ≤ B)
    {lam : E} (hlam : lam ∈ P) :
    Tendsto (fun μ : E ↦ eLpNorm
      (ω.floerJetCoeff (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (μ, w)) (fun w ↦ Kt (μ, w)) u -
        ω.floerJetCoeff (fun w y ↦ (J (lam, w) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (lam, w)) (fun w ↦ Kt (lam, w)) u) ∞ stripMeasure) (𝓝[P] lam) (𝓝 0) :=
  have hM (μ : E) := ω.continuous_floerJetCoeff
    (J := fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap) (Ks := fun w ↦ Ks (μ, w))
    (Kt := fun w ↦ Kt (μ, w)) (u := u)
    (fun _ ↦ (contDiff_comp_prodMap_prodMk_right hJ μ).contDiffAt)
    (fun _ ↦ (contDiff_comp_prodMap_prodMk_right hKs μ).contDiffAt)
    (fun _ ↦ (contDiff_comp_prodMap_prodMk_right hKt μ).contDiffAt) hu
  tendsto_eLpNorm_sub_of_forall_dist_lt
    (.of_forall fun μ ↦ ((hM μ).sub (hM lam)).aestronglyMeasurable) fun _ hr ↦ by
      obtain ⟨η, hη, h⟩ :=
        exists_pos_forall_dist_floerJetCoeff_family_lt ω hcyl hJ hKs hKt hB hlam hr
      filter_upwards [self_mem_nhdsWithin, inter_mem_nhdsWithin P (Metric.ball_mem_nhds lam hη)]
        with μ hμ hμ'
      exact h μ hμ hμ'.2

/-- **Continuity of the linearized Floer operator along a family of data.** Let
`(J_μ, K_{s,μ}, K_{t,μ})` be a family of Floer data, `C¹` jointly in a parameter `μ` of a proper
normed space `E`, the point of the cylinder and the target point (with `C²` Hamiltonians), and,
for `μ ∈ P`, cylindrical near the ends with a common radius and fixed end Hamiltonians `H±`; the
almost complex structures of the ends may depend on `μ`. Let `u` be a `C¹` map whose loops
converge uniformly to continuous loops `x₋` at `-∞` and `x₊` at `+∞`, with slice defects
`∂t u - X_{H±_t}(u)` tending uniformly to zero there. Then the realization
`D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized Floer operator of the data at `μ`
depends continuously on `μ ∈ P` in the operator norm. -/
theorem continuousOn_floerSobolevOperator_family {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (ω : SymplecticForm V)
    {J : E × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : E × (ℝ × ℝ) → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : E → ℝ → V → AlmostComplexStructure V} {R : ℝ}
    {u : ℝ × ℝ → V} {P : Set E}
    (hcyl : ∀ μ ∈ P, Floer.IsCylindricalNearEnds (fun w ↦ J (μ, w)) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) (Jm μ) (Jp μ) Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (E × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt)) (hu : ContDiff ℝ 1 u)
    {xm xp : ℝ → V} (hxm : Continuous xm) (hxp : Continuous xp)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ContinuousOn (fun μ ↦ ω.floerSobolevOperator 2
      (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) u) P := by
  intro lam hlam
  -- At each parameter, the data of the ends are those of the cylinder at `s = ∓R`; so they are
  -- `C¹` (with `C²` Hamiltonians).
  have hend (μ : E) (hμ : μ ∈ P) := And.intro
    ((hcyl μ hμ).contDiff_endData_neg (contDiff_comp_prodMap_prodMk_right hJ μ)
      (contDiff_comp_prodMap_prodMk_right hKt μ))
    ((hcyl μ hμ).contDiff_endData_pos (contDiff_comp_prodMap_prodMk_right hJ μ)
      (contDiff_comp_prodMap_prodMk_right hKt μ))
  have hM (μ : E) (hμ : μ ∈ P) :=
    ω.memLp_floerJetCoeff_of_cylindrical (hcyl μ hμ) hu (hend μ hμ).1.2 (hend μ hμ).1.1 huxm hδm
      (hend μ hμ).2.2 (hend μ hμ).2.1 huxp hδp
  -- `u` and its derivative in `t` are bounded on the strip.
  obtain ⟨B, hB⟩ := exists_forall_norm_le_and_norm_fderiv_apply_le_of_sliceDefect
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (hend lam hlam).1.2).continuous
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (hend lam hlam).2.2).continuous hu hxm hxp
    huxm hδm huxp hδp
  have hcont := continuousOn_jetOperator (p := 2) hM fun μ hμ ↦
    tendsto_eLpNorm_floerJetCoeff_family ω (Hm := fun _ ↦ Hm) (Hp := fun _ ↦ Hp) hcyl hJ hKs hKt
      hu hB hμ
  simp only [floerSobolevOperator_def]
  exact (hcont.clm_comp continuousOn_const) lam hlam

end Coefficient

section Invariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Fredholm property and the index pass from `D_u - c(s)` to `D_{u'} - c(s)` along the
segment `u + λ (u' - u)`, for a weight slope `c` equal to `δ±` near `±∞` at which the shifted
fields of the ends have nondegenerate return maps. -/
private theorem isFredholm_and_index_eq_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u u' : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u) (hu' : ContDiff ℝ 1 u')
    {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (Jm t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hu'xm : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xm atBot (Icc 0 1))
    (hδ'm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u' (s, t)) 0 atBot
        (Icc 0 1)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (Jp t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hu'xp : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xp atTop (Icc 0 1))
    (hδ'p : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u' (s, t)) 0 atTop
        (Icc 0 1))
    (h : (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      Ks Kt u c).IsFredholm) :
    (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u' c).IsFredholm ∧
      (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          u' c).index =
        (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks
          Kt u c).index := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  -- The data of the ends are the data of the cylinder at `s = ∓R`.
  obtain ⟨⟨hJm, hHm, hJxm⟩, hJp, hHp, hJxp⟩ := endData_of_cylindrical ω hcyl hJ hKt hJc
  have hXmc : Continuous (uncurry fun t ↦ ω.hamiltonianVectorField (Hm t)) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hHm).continuous
  have hXpc : Continuous (uncurry fun t ↦ ω.hamiltonianVectorField (Hp t)) :=
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) hHp).continuous
  have hxmc : Continuous xm := continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt
  have hxpc : Continuous xp := continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt
  have hd := hu.differentiable one_ne_zero
  have hd' := hu'.differentiable one_ne_zero
  -- Every point of the segment has the asymptotics of `u` and `u'`.
  have hseg (μ : ℝ) := And.intro
    (tendstoUniformlyOn_add_smul_sub_and_sliceDefect hXmc hd hd' hxmc huxm hδm hu'xm hδ'm μ)
    (tendstoUniformlyOn_add_smul_sub_and_sliceDefect hXpc hd hd' hxpc huxp hδp hu'xp hδ'p μ)
  set M : ℝ → ℝ × ℝ → V × V × V →L[ℝ] V := fun μ z ↦
    ω.floerJetCoeff (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      (u + μ • (u' - u)) z - c z.1 • fst ℝ V (V × V)
  have hcylμ (μ : ℝ) :=
    Floer.isCylindricalNearEnds_of_contDiff hcyl hJ hKs hKt (u + μ • (u' - u))
  have huμ (μ : ℝ) : ContDiff ℝ 1 (u + μ • (u' - u)) := hu.add ((hu'.sub hu).const_smul μ)
  have hM (μ : ℝ) : MemLp (M μ) ∞ stripMeasure :=
    ω.memLp_floerJetCoeff_sub_smul_fst_of_cylindrical (hcylμ μ) (huμ μ) hHm hJm (hseg μ).1.1
      (hseg μ).1.2 hHp hJp (hseg μ).2.1 (hseg μ).2.2 hc hcm hcp
  have hest (μ : ℝ) : ∃ C T, HasSemiFredholmEstimate (M μ) C T :=
    ω.exists_hasSemiFredholmEstimate_floerJetCoeff_sub_smul_fst_of_cylindrical (hcylμ μ) (huμ μ)
      (fun z ↦ hJc z _) hc hcm hcp hHm hxmc hJm (fun t ↦ hJxm t _) hdetm (hseg μ).1.1
      (hseg μ).1.2 hHp hxpc hJp (fun t ↦ hJxp t _) hdetp (hseg μ).2.1 (hseg μ).2.2
  -- `u`, `u'` and their derivatives in `t` are bounded on the strip.
  obtain ⟨C, hC⟩ :=
    exists_forall_norm_le_and_norm_fderiv_apply_le_of_sliceDefect hXmc hXpc hu hxmc hxpc huxm hδm
      huxp hδp
  obtain ⟨C', hC'⟩ :=
    exists_forall_norm_le_and_norm_fderiv_apply_le_of_sliceDefect hXmc hXpc hu' hxmc hxpc hu'xm hδ'm
      hu'xp hδ'p
  -- The weight cancels in the differences of the coefficient fields.
  have hcont (μ : ℝ) (_ : μ ∈ univ) :
      Tendsto (fun ν ↦ eLpNorm (M ν - M μ) ∞ stripMeasure) (𝓝[univ] μ) (𝓝 0) := by
    rw [nhdsWithin_univ]
    simp only [M, ← Pi.sub_def, sub_sub_sub_cancel_right]
    exact tendsto_eLpNorm_floerJetCoeff_add_smul_sub ω hcyl hJ hKs hKt hu hu' (B := max C C')
      (fun s t ht ↦ ⟨(hC s t ht).1.trans (le_max_left _ _), (hC' s t ht).1.trans (le_max_right _ _),
        (hC s t ht).2.trans (le_max_left _ _), (hC' s t ht).2.trans (le_max_right _ _)⟩) μ
  have key := isFredholm_and_index_eq_of_hasSemiFredholmEstimate isPreconnected_univ
    (fun μ _ ↦ hM μ) hcont (fun μ _ ↦ hest μ) (mem_univ 0) (mem_univ 1)
    (by simpa only [M, zero_smul, add_zero, ← floerWeightedSobolevOperator_def] using h)
  simpa only [M, zero_smul, add_zero, one_smul, add_sub_cancel, ← floerWeightedSobolevOperator_def]
    using key

/-- The Fredholm property and the index pass from `D_u` to `D_{u'}`: the weight slope `0` in
`isFredholm_and_index_eq_of_cylindrical`, at which the return maps of nondegenerate orbits are
nondegenerate. -/
private theorem isFredholm_and_index_eq_of_cylindrical_zero (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u u' : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u) (hu' : ContDiff ℝ 1 u')
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hu'xm : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xm atBot (Icc 0 1))
    (hδ'm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u' (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hu'xp : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xp atTop (Icc 0 1))
    (hδ'p : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u' (s, t)) 0 atTop
        (Icc 0 1))
    (h : (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u').IsFredholm ∧
      (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          u').index =
        (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          u).index := by
  obtain ⟨⟨-, hHm, -⟩, -, hHp, -⟩ := endData_of_cylindrical ω hcyl hJ hKt hJc
  simp only [← floerWeightedSobolevOperator_zero] at h ⊢
  exact isFredholm_and_index_eq_of_cylindrical ω hcyl hJ hKs hKt hJc hu hu' continuous_const
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hxm
    (ω.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt hXm hHm hxm hndm
      _) huxm hδm hu'xm hδ'm hxp
    (ω.det_one_sub_dysonSeriesLeft_sub_zero_smul_ne_zero_of_isNondegenerateFixedPt hXp hHp hxp hndp
      _) huxp hδp hu'xp hδ'p h

/-- **The Fredholm property of the linearized Floer operator depends only on the asymptotic
orbits.** Let the Floer data `(J, K_s, K_t)` be `C¹` (with `C²` Hamiltonians) on the whole
cylinder, compatible with `ω` and cylindrical near the ends: equal to `(J₋_t, 0, H₋_t)` for
`s ≤ -R` and to `(J₊_t, 0, H₊_t)` for `s ≥ R`. Let `u` and `u'` be `C¹` maps whose loops converge
uniformly to the same nondegenerate one-periodic orbits `x₋` of `H₋` at `-∞` and `x₊` of `H₊` at
`+∞`, with slice defects `∂t u - X_{H±_t}(u)` tending uniformly to zero at the corresponding end.
Then `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` is Fredholm if and only if `D_{u'}` is. -/
theorem isFredholm_floerSobolevOperator_iff_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u u' : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u) (hu' : ContDiff ℝ 1 u')
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hu'xm : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xm atBot (Icc 0 1))
    (hδ'm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u' (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hu'xp : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xp atTop (Icc 0 1))
    (hδ'p : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u' (s, t)) 0 atTop
        (Icc 0 1)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).IsFredholm ↔
      (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u').IsFredholm :=
  ⟨fun h ↦ (isFredholm_and_index_eq_of_cylindrical_zero ω hcyl hJ hKs hKt hJc hu hu' hXm hxm hndm
      huxm hδm hu'xm hδ'm hXp hxp hndp huxp hδp hu'xp hδ'p h).1,
    fun h ↦ (isFredholm_and_index_eq_of_cylindrical_zero ω
      (Floer.isCylindricalNearEnds_of_contDiff hcyl hJ hKs hKt u') hJ hKs hKt hJc hu' hu hXm hxm
      hndm hu'xm hδ'm huxm hδm hXp hxp hndp hu'xp hδ'p huxp hδp h).1⟩

/-- **The index of the linearized Floer operator depends only on the asymptotic orbits.** Under
the hypotheses of `TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_iff_of_cylindrical`, if
`D_u` is Fredholm, then `D_{u'}` has the same index as `D_u`. -/
theorem index_floerSobolevOperator_eq_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u u' : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u) (hu' : ContDiff ℝ 1 u')
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hu'xm : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xm atBot (Icc 0 1))
    (hδ'm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u' (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hu'xp : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xp atTop (Icc 0 1))
    (hδ'p : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u' (s, t)) 0 atTop
        (Icc 0 1))
    (h : (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u').index =
      (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index :=
  (isFredholm_and_index_eq_of_cylindrical_zero ω hcyl hJ hKs hKt hJc hu hu' hXm hxm hndm huxm hδm
    hu'xm hδ'm hXp hxp hndp huxp hδp hu'xp hδ'p h).2

/-- **The Fredholm property of the weighted linearized Floer operator depends only on the
asymptotic orbits.** Let the Floer data `(J, K_s, K_t)` be `C¹` (with `C²` Hamiltonians) on the
whole cylinder, compatible with `ω` and cylindrical near the ends: equal to `(J₋_t, 0, H₋_t)` for
`s ≤ -R` and to `(J₊_t, 0, H₊_t)` for `s ≥ R`. Let the slope `c` of the weight be continuous and
equal to `δ₋` for `s ≤ -R` and to `δ₊` for `s ≥ R`, where the shifted fields
`dX_{H±_t}(x±(t)) - δ± J±_t(x±(t))` along orbits `x±` of `H±` have nondegenerate return maps. Let
`u` and `u'` be `C¹` maps whose loops converge uniformly to `x₋` at `-∞` and `x₊` at `+∞`, with
slice defects `∂t u - X_{H±_t}(u)` tending uniformly to zero at the corresponding end. Then
`D_u - c(s) : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` is Fredholm if and only if `D_{u'} - c(s)` is. -/
theorem isFredholm_floerWeightedSobolevOperator_iff_of_cylindrical (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u u' : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u) (hu' : ContDiff ℝ 1 u')
    {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (Jm t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hu'xm : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xm atBot (Icc 0 1))
    (hδ'm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u' (s, t)) 0 atBot
        (Icc 0 1)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (Jp t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hu'xp : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xp atTop (Icc 0 1))
    (hδ'p : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u' (s, t)) 0 atTop
        (Icc 0 1)) :
    (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u c).IsFredholm ↔
      (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u' c).IsFredholm :=
  ⟨fun h ↦ (isFredholm_and_index_eq_of_cylindrical ω hcyl hJ hKs hKt hJc hu hu' hc hcm hcp hxm
      hdetm huxm hδm hu'xm hδ'm hxp hdetp huxp hδp hu'xp hδ'p h).1,
    fun h ↦ (isFredholm_and_index_eq_of_cylindrical ω
      (Floer.isCylindricalNearEnds_of_contDiff hcyl hJ hKs hKt u') hJ hKs hKt hJc hu' hu hc hcm
      hcp hxm hdetm hu'xm hδ'm huxm hδm hxp hdetp hu'xp hδ'p huxp hδp h).1⟩

/-- **The index of the weighted linearized Floer operator depends only on the asymptotic
orbits.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator_iff_of_cylindrical`, if
`D_u - c(s)` is Fredholm, then `D_{u'} - c(s)` has the same index as `D_u - c(s)`. -/
theorem index_floerWeightedSobolevOperator_eq_of_cylindrical_of_tendsto (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {R : ℝ} {u u' : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u) (hu' : ContDiff ℝ 1 u')
    {c : ℝ → ℝ} (hc : Continuous c) {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) -
        δm • (Jm t (xm t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    (hu'xm : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xm atBot (Icc 0 1))
    (hδ'm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u' (s, t)) 0 atBot
        (Icc 0 1)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) -
        δp • (Jp t (xp t)).toLinearMap.toContinuousLinearMap) 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (hu'xp : TendstoUniformlyOn (fun s t ↦ u' (s, t)) xp atTop (Icc 0 1))
    (hδ'p : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u' (s, t)) 0 atTop
        (Icc 0 1))
    (h : (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      Ks Kt u c).IsFredholm) :
    (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u' c).index =
      (ω.floerWeightedSobolevOperator (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u c).index :=
  (isFredholm_and_index_eq_of_cylindrical ω hcyl hJ hKs hKt hJc hu hu' hc hcm hcp hxm hdetm huxm
    hδm hu'xm hδ'm hxp hdetp huxp hδp hu'xp hδ'p h).2

/-- **The Fredholm property and the index along a family of data.** Let `(J_μ, K_{s,μ}, K_{t,μ})`
be a family of Floer data, `C¹` jointly in the parameter `μ`, the point of the cylinder and the
target point (with `C²` Hamiltonians), and, for `μ` in a preconnected set `P`, compatible with
`ω` and cylindrical near the ends with a common radius and end Hamiltonians `H±_μ` whose suspended
vector fields are globally Lipschitz; the end data may depend on `μ`. Let `u` be a `C¹` map whose
loops converge uniformly to loops `x₋` at `-∞` and `x₊` at `+∞` which, for every `μ ∈ P`, are
nondegenerate orbits of `H±_μ`, and fix `μ₀ ∈ P` such that the slice defects
`∂t u - X_{H±_{μ₀},t}(u)` tend uniformly to zero at the corresponding end; the slice defects for
every `H±_μ`, `μ ∈ P`, then do as well, since the vector fields `X_{H±_μ}` agree along `x±`. If the
operator `D_u` of the data at `μ₀` is Fredholm, then so is the operator of the data at every
`μ₁ ∈ P`, with the same index. -/
theorem isFredholm_floerSobolevOperator_and_index_eq_of_family (ω : SymplecticForm V)
    {J : ℝ × (ℝ × ℝ) → V → AlmostComplexStructure V} {Ks Kt : ℝ × (ℝ × ℝ) → V → ℝ}
    {Hm Hp : ℝ → ℝ → V → ℝ} {Jm Jp : ℝ → ℝ → V → AlmostComplexStructure V} {R : ℝ}
    {u : ℝ × ℝ → V} {P : Set ℝ} (hP : IsPreconnected P) {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P)
    (hμ₁ : μ₁ ∈ P)
    (hcyl : ∀ μ ∈ P, Floer.IsCylindricalNearEnds (fun w ↦ J (μ, w)) (fun w ↦ Ks (μ, w))
      (fun w ↦ Kt (μ, w)) (Jm μ) (Jp μ) (Hm μ) (Hp μ) R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × (ℝ × ℝ)) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ μ ∈ P, ∀ z y, ω.Compatible (J (μ, z) y)) (hu : ContDiff ℝ 1 u)
    {Km : ℝ → ℝ≥0}
    (hXm : ∀ μ ∈ P, LipschitzWith (Km μ) (ω.timeDependentHamiltonianSuspension (Hm μ)))
    {xm : ℝ → V} (hxm : ∀ μ ∈ P, ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm μ t) (xm t)) t)
    (hndm : ∀ μ (hμ : μ ∈ P),
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (Hm μ) (hXm μ hμ) 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm μ₀ t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ → ℝ≥0}
    (hXp : ∀ μ ∈ P, LipschitzWith (Kp μ) (ω.timeDependentHamiltonianSuspension (Hp μ)))
    {xp : ℝ → V} (hxp : ∀ μ ∈ P, ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp μ t) (xp t)) t)
    (hndp : ∀ μ (hμ : μ ∈ P),
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (Hp μ) (hXp μ hμ) 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp μ₀ t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (h : (ω.floerSobolevOperator 2 (fun w y ↦ (J (μ₀, w) y).toLinearMap.toContinuousLinearMap)
      (fun w ↦ Ks (μ₀, w)) (fun w ↦ Kt (μ₀, w)) u).IsFredholm) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J (μ₁, w) y).toLinearMap.toContinuousLinearMap)
        (fun w ↦ Ks (μ₁, w)) (fun w ↦ Kt (μ₁, w)) u).IsFredholm ∧
      (ω.floerSobolevOperator 2 (fun w y ↦ (J (μ₁, w) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (μ₁, w)) (fun w ↦ Kt (μ₁, w)) u).index =
        (ω.floerSobolevOperator 2 (fun w y ↦ (J (μ₀, w) y).toLinearMap.toContinuousLinearMap)
          (fun w ↦ Ks (μ₀, w)) (fun w ↦ Kt (μ₀, w)) u).index := by
  -- At each parameter, the data of the ends are those of the cylinder at `s = ∓R`; so they are
  -- `C¹` (with `C²` Hamiltonians) and compatible.
  have hend (μ : ℝ) (hμ : μ ∈ P) := endData_of_cylindrical ω (hcyl μ hμ)
    (contDiff_comp_prodMap_prodMk_right hJ μ) (contDiff_comp_prodMap_prodMk_right hKt μ) (hJc μ hμ)
  -- The slice defects tend to zero for every parameter, since the vector fields `X_{H±_μ}` all
  -- agree along the orbits `x±`.
  have hδm' (μ : ℝ) (hμ : μ ∈ P) :=
    ω.tendstoUniformlyOn_sliceDefect_hamiltonianVectorField_of_hasDerivAt
      ((hend μ₀ hμ₀).1.2.1.of_le one_le_two) ((hend μ hμ).1.2.1.of_le one_le_two) (hxm μ₀ hμ₀)
      (hxm μ hμ) huxm hδm
  have hδp' (μ : ℝ) (hμ : μ ∈ P) :=
    ω.tendstoUniformlyOn_sliceDefect_hamiltonianVectorField_of_hasDerivAt
      ((hend μ₀ hμ₀).2.2.1.of_le one_le_two) ((hend μ hμ).2.2.1.of_le one_le_two) (hxp μ₀ hμ₀)
      (hxp μ hμ) huxp hδp
  set M : ℝ → ℝ × ℝ → V × V × V →L[ℝ] V := fun μ ↦ ω.floerJetCoeff
    (fun w y ↦ (J (μ, w) y).toLinearMap.toContinuousLinearMap) (fun w ↦ Ks (μ, w))
    (fun w ↦ Kt (μ, w)) u
  have hM (μ : ℝ) (hμ : μ ∈ P) : MemLp (M μ) ∞ stripMeasure :=
    ω.memLp_floerJetCoeff_of_cylindrical (hcyl μ hμ) hu (hend μ hμ).1.2.1 (hend μ hμ).1.1 huxm
      (hδm' μ hμ) (hend μ hμ).2.2.1 (hend μ hμ).2.1 huxp (hδp' μ hμ)
  have hest (μ : ℝ) (hμ : μ ∈ P) : ∃ C T, HasSemiFredholmEstimate (M μ) C T :=
    ω.exists_hasSemiFredholmEstimate_floerJetCoeff_of_cylindrical (hcyl μ hμ) hu
      (fun z ↦ hJc μ hμ z _) (hXm μ hμ) (hend μ hμ).1.2.1 (hxm μ hμ) (hndm μ hμ) (hend μ hμ).1.1
      (fun t ↦ (hend μ hμ).1.2.2 t _) huxm (hδm' μ hμ) (hXp μ hμ) (hend μ hμ).2.2.1 (hxp μ hμ)
      (hndp μ hμ) (hend μ hμ).2.1 (fun t ↦ (hend μ hμ).2.2.2 t _) huxp (hδp' μ hμ)
  -- `u` and its derivative in `t` are bounded on the strip.
  obtain ⟨B, hB⟩ := exists_forall_norm_le_and_norm_fderiv_apply_le_of_sliceDefect
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (hend μ₀ hμ₀).1.2.1).continuous
    (ω.contDiff_hamiltonianVectorField_uncurry (n := 1) (hend μ₀ hμ₀).2.2.1).continuous hu
    (continuous_iff_continuousAt.2 fun t ↦ (hxm μ₀ hμ₀ t).continuousAt)
    (continuous_iff_continuousAt.2 fun t ↦ (hxp μ₀ hμ₀ t).continuousAt) huxm hδm huxp hδp
  have hcont (μ : ℝ) (hμ : μ ∈ P) :
      Tendsto (fun ν ↦ eLpNorm (M ν - M μ) ∞ stripMeasure) (𝓝[P] μ) (𝓝 0) :=
    tendsto_eLpNorm_floerJetCoeff_family ω hcyl hJ hKs hKt hu hB hμ
  have key := isFredholm_and_index_eq_of_hasSemiFredholmEstimate hP hM hcont hest hμ₀ hμ₁
    (by simpa only [M, ← floerSobolevOperator_def] using h)
  simpa only [M, ← floerSobolevOperator_def] using key

/-- The Fredholm property and the index pass from the data `(J, K_s, K_t)` to the data
`(J', K'_s, K'_t)` with the same end Hamiltonians, along the path of data joining them. -/
private theorem isFredholm_and_index_eq_of_cylindrical_data (ω : SymplecticForm V)
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp Jm' Jp' : ℝ → V → AlmostComplexStructure V} {R R' : ℝ}
    {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hcyl' : Floer.IsCylindricalNearEnds J' Ks' Kt' Jm' Jp' Hm Hp R' u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJ' : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs' : ContDiff ℝ 2 (uncurry Ks')) (hKt' : ContDiff ℝ 2 (uncurry Kt'))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hJ'c : ∀ z y, ω.Compatible (J' z y))
    (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (h : (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J' w y).toLinearMap.toContinuousLinearMap) Ks' Kt'
        u).IsFredholm ∧
      (ω.floerSobolevOperator 2 (fun w y ↦ (J' w y).toLinearMap.toContinuousLinearMap) Ks' Kt'
          u).index =
        (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
          u).index := by
  -- The path of data from `(J, K_s, K_t)` at `μ = 0` to `(J', K'_s, K'_t)` at `μ = 1`.
  have h₀ := hJc 0 0
  have hJt (z : ℝ × ℝ) (y : V) := (hJc z y).tames
  have hJ't (z : ℝ × ℝ) (y : V) := (hJ'c z y).tames
  have key := isFredholm_floerSobolevOperator_and_index_eq_of_family ω
    (J := Floer.pathAlmostComplex h₀ hJt hJ't) (Ks := Floer.pathHamiltonian Ks Ks')
    (Kt := Floer.pathHamiltonian Kt Kt') (Hm := fun _ ↦ Hm) (Hp := fun _ ↦ Hp)
    (Jm := fun μ t ↦ Floer.pathAlmostComplex h₀ hJt hJ't (μ, (-max R R', t)))
    (Jp := fun μ t ↦ Floer.pathAlmostComplex h₀ hJt hJ't (μ, (max R R', t))) isPreconnected_univ
    (mem_univ 0) (mem_univ 1)
    (fun μ _ ↦ Floer.isCylindricalNearEnds_path h₀ (f := fun w ↦ w) contDiff_id hcyl hcyl' hJt
      hJ't hJ hJ' hKs hKs' hKt hKt' μ)
    (Floer.contDiff_pathAlmostComplex h₀ hJt hJ't hJ hJ') (Floer.contDiff_pathHamiltonian hKs hKs')
    (Floer.contDiff_pathHamiltonian hKt hKt')
    (fun _ _ _ _ ↦ Floer.compatible_pathAlmostComplex h₀ (hJc _ _) (hJ'c _ _)) hu
    (fun _ _ ↦ hXm) (fun _ _ ↦ hxm) (fun _ _ ↦ hndm) huxm hδm (fun _ _ ↦ hXp) (fun _ _ ↦ hxp)
    (fun _ _ ↦ hndp) huxp hδp
    (by simpa using h)
  simpa using key

/-- **The Fredholm property of the linearized Floer operator depends only on the end
Hamiltonians.** Let `(J, K_s, K_t)` and `(J', K'_s, K'_t)` be Floer data that are `C¹` (with `C²`
Hamiltonians) on the whole cylinder, compatible with `ω`, and cylindrical near the ends with the
same end Hamiltonians: equal to `(J₋_t, 0, H₋_t)` and `(J'₋_t, 0, H₋_t)` for `s` near `-∞` and to
`(J₊_t, 0, H₊_t)` and `(J'₊_t, 0, H₊_t)` for `s` near `+∞`, possibly with different radii. The
almost complex structures may differ everywhere, also on the ends. Let `u` be a `C¹` map whose
loops converge uniformly to nondegenerate one-periodic orbits `x₋` of `H₋` at `-∞` and `x₊` of
`H₊` at `+∞`, with slice defects `∂t u - X_{H±_t}(u)` tending uniformly to zero at the
corresponding end. Then the realization `D_u : W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the
linearized Floer operator of the first data is Fredholm if and only if that of the second data
is. -/
theorem isFredholm_floerSobolevOperator_iff_of_cylindrical_data (ω : SymplecticForm V)
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp Jm' Jp' : ℝ → V → AlmostComplexStructure V} {R R' : ℝ}
    {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hcyl' : Floer.IsCylindricalNearEnds J' Ks' Kt' Jm' Jp' Hm Hp R' u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJ' : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs' : ContDiff ℝ 2 (uncurry Ks')) (hKt' : ContDiff ℝ 2 (uncurry Kt'))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hJ'c : ∀ z y, ω.Compatible (J' z y))
    (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).IsFredholm ↔
      (ω.floerSobolevOperator 2 (fun w y ↦ (J' w y).toLinearMap.toContinuousLinearMap) Ks' Kt'
        u).IsFredholm :=
  ⟨fun h ↦ (isFredholm_and_index_eq_of_cylindrical_data ω hcyl hcyl' hJ hKs hKt hJ' hKs' hKt' hJc
      hJ'c hu hXm hxm hndm huxm hδm hXp hxp hndp huxp hδp h).1,
    fun h ↦ (isFredholm_and_index_eq_of_cylindrical_data ω hcyl' hcyl hJ' hKs' hKt' hJ hKs hKt
      hJ'c hJc hu hXm hxm hndm huxm hδm hXp hxp hndp huxp hδp h).1⟩

/-- **The index of the linearized Floer operator depends only on the end Hamiltonians.** Under
the hypotheses of `TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_iff_of_cylindrical_data`,
if the realization `D_u` of the linearized Floer operator of the first data is Fredholm, then that
of the second data has the same index. -/
theorem index_floerSobolevOperator_eq_of_cylindrical_data (ω : SymplecticForm V)
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {Hm Hp : ℝ → V → ℝ} {Jm Jp Jm' Jp' : ℝ → V → AlmostComplexStructure V} {R R' : ℝ}
    {u : ℝ × ℝ → V}
    (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hcyl' : Floer.IsCylindricalNearEnds J' Ks' Kt' Jm' Jp' Hm Hp R' u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJ' : ContDiff ℝ 1 fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs' : ContDiff ℝ 2 (uncurry Ks')) (hKt' : ContDiff ℝ 2 (uncurry Kt'))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hJ'c : ∀ z y, ω.Compatible (J' z y))
    (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm)) {xm : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp)) {xp : ℝ → V}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    (h : (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J' w y).toLinearMap.toContinuousLinearMap) Ks' Kt'
        u).index =
      (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index :=
  (isFredholm_and_index_eq_of_cylindrical_data ω hcyl hcyl' hJ hKs hKt hJ' hKs' hKt' hJc hJ'c hu
    hXm hxm hndm huxm hδm hXp hxp hndp huxp hδp h).2

end Invariance

section Compatible

/-! ### Every compatible almost complex structure -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- **The linearized Floer operator on the cylinder is Fredholm for every compatible almost complex
structure.** Let `F` be a finite-dimensional complex inner product space whose symplectic form `ω`
is `Im ⟪·, ·⟫`, and let the Floer data `(J, K_s, K_t)` be `C¹` (with `C²` Hamiltonians) on the
whole cylinder, compatible with `ω`, and cylindrical near the ends: equal to `(J₋_t, 0, H₋_t)` for
`s ≤ -R` and to `(J₊_t, 0, H₊_t)` for `s ≥ R`. Let `H±` be one-periodic, jointly `C³`
time-dependent Hamiltonians whose suspended vector fields are globally Lipschitz, and let `x±` be
one-periodic orbits of `H±` with `x±(0)` a nondegenerate fixed point of the time-one map. If `u` is
a `C¹` map whose loops converge uniformly to `x₋` at `-∞` and to `x₊` at `+∞`, with slice defects
`∂t u - X_{H±_t}(u)` tending uniformly to zero at the corresponding end, then the realization
`D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer operator is Fredholm. By
`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`, its index is that of
the data `(i, K_s, K_t)` with the complex structure `i` of `F`. -/
theorem isFredholm_floerSobolevOperator_of_cylindrical_of_compatible (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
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
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).IsFredholm := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  -- The data `(i, K_s, K_t)` have the same end Hamiltonians, and their operator is Fredholm by
  -- the parametrix built from the invertible stationary end operators.
  have hcyl₀ : Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      Ks Kt (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Hm Hp R u :=
    { almostComplex_eq_of_le_neg := fun _ _ ↦ rfl
      almostComplex_eq_of_le := fun _ _ ↦ rfl
      hamiltonianS_eq_zero := hcyl.hamiltonianS_eq_zero
      hamiltonianT_eq_of_le_neg := hcyl.hamiltonianT_eq_of_le_neg
      hamiltonianT_eq_of_le := hcyl.hamiltonianT_eq_of_le
      contDiffAt_almostComplex := fun _ ↦ contDiffAt_const
      contDiffAt_hamiltonianS := hcyl.contDiffAt_hamiltonianS
      contDiffAt_hamiltonianT := hcyl.contDiffAt_hamiltonianT }
  have h₀ := ω.isFredholm_floerSobolevOperator_of_cylindrical hω hcyl₀ hu.continuous hXm hHm
    hHmper hxm hxmper hndm huxm hXp hHp hHpper hxp hxpper hndp huxp le_rfl ENNReal.ofNat_ne_top
  -- Deforming the almost complex structures from `i` to `J` keeps the operator Fredholm.
  exact (isFredholm_floerSobolevOperator_iff_of_cylindrical_data ω hcyl₀ hcyl contDiff_const hKs
    hKt hJ hKs hKt (fun _ _ ↦ ω.compatible_ofComplexModule_of_forall_eq_im_inner hω) hJc hu hXm
    hxm hndm huxm hδm hXp hxp hndp huxp hδp).1 h₀

/-- **The linearized Floer operator along a Floer trajectory is Fredholm for every compatible
almost complex structure.** Let `F` be a finite-dimensional complex inner product space whose
symplectic form `ω` is `Im ⟪·, ·⟫`, let `J_t(y)` be a `C¹` family of `ω`-compatible almost complex
structures, and let `H` be a one-periodic, jointly `C³` time-dependent Hamiltonian whose suspended
vector field is globally Lipschitz, with one-periodic orbits `x₋` and `x₊` whose initial points are
nondegenerate fixed points of the time-one map. For the `s`-independent Floer data `(J_t, 0, H_t)`
and a `C¹` map `u` whose loops converge uniformly to `x₋` at `-∞` and to `x₊` at `+∞`, with slice
defect `∂t u - X_{H_t}(u)` tending uniformly to zero at both ends, the realization
`D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer operator is Fredholm. -/
theorem isFredholm_floerSobolevOperator_of_compatible (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ → F → AlmostComplexStructure F}
    (hJ : ContDiff ℝ 1 fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ t y, ω.Compatible (J t y)) {H : ℝ → F → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) {xm xp : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (xp 0))
    {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u).IsFredholm := by
  have hH₂ : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  exact ω.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible hω
    (Floer.isCylindricalNearEnds_comp_snd hJ hH₂ (R := 0) u)
    (hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)) contDiff_const
    (hH₂.comp (contDiff_fst.snd.prodMk contDiff_snd)) (fun z ↦ hJc z.2) hu hX hH hHper hxm hxmper
    hndm huxm hδm hX hH hHper hxp hxpper hndp huxp hδp

end Compatible

section Unitary

/-! ### Maps from a nondegenerate orbit to itself in a unitary trivialization -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (ω : SymplecticForm F) {H : ℝ → F → ℝ} {K : ℝ≥0}
  (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
  (hH : ContDiff ℝ 3 (Function.uncurry H)) (hHp : Periodic H 1) {x : ℝ → F}
  (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
  {u : ℝ × ℝ → F} (hu : ContDiff ℝ 1 u)
  (hum : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atBot (Icc 0 1))
  (hδm : TendstoUniformlyOn
    (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atBot (Icc 0 1))
  (hup : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1))
  (hδp : TendstoUniformlyOn
    (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t)) u (s, t)) 0 atTop (Icc 0 1))

include hH hHp hx hxp hu hum hδm hup hδp in
/-- The Fredholm property and index zero of the linearized Floer operator along a map from a
nondegenerate orbit to itself, compared with the stationary cylinder. -/
private theorem isFredholm_floerSobolevOperator_and_index_eq_zero
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator 2
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun w ↦ H w.2) u).IsFredholm ∧
      (ω.floerSobolevOperator 2
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun w ↦ H w.2) u).index = 0 := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hH₂ : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  have hKt : ContDiff ℝ 2 (uncurry fun (w : ℝ × ℝ) (y : F) ↦ H w.2 y) :=
    hH₂.comp (contDiff_fst.snd.prodMk contDiff_snd)
  -- The stationary cylinder over `x`, at which the operator is invertible.
  have hs : ContDiff ℝ 1 fun w : ℝ × ℝ ↦ x w.2 :=
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le (by norm_num)) hx).comp
      contDiff_snd
  have hsx (l : Filter ℝ) : TendstoUniformlyOn (fun s t ↦ (fun w : ℝ × ℝ ↦ x w.2) (s, t)) x l
      (Icc 0 1) :=
    tendstoUniformlyOn_const x l _
  have hsδ (l : Filter ℝ) : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H t)) (fun w : ℝ × ℝ ↦ x w.2) (s, t)) 0 l (Icc 0 1) := by
    rw [sliceDefect_comp_snd_eq_zero hx]
    exact tendstoUniformlyOn_const (0 : ℝ → F) l (Icc 0 1)
  have hinv := isInvertible_floerSobolevOperator_of_isNondegenerateFixedPt ω hX hH hHp hx hxp hω hnd
    le_rfl ENNReal.ofNat_ne_top
  have hcyl := Floer.isCylindricalNearEnds_comp_snd
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (R := 0) contDiff_const hH₂
    (fun w : ℝ × ℝ ↦ x w.2)
  have hJc (z : ℝ × ℝ) (y : F) : ω.Compatible
      ((fun _ _ ↦ AlmostComplexStructure.ofComplexModule F : ℝ × ℝ → F → _) z y) :=
    ω.compatible_ofComplexModule_of_forall_eq_im_inner hω
  refine ⟨(isFredholm_floerSobolevOperator_iff_of_cylindrical ω hcyl contDiff_const contDiff_const
    hKt hJc hs hu hX hx hnd (hsx _) (hsδ _) hum hδm hX hx hnd (hsx _) (hsδ _) hup hδp).1
      hinv.isFredholm, ?_⟩
  rw [index_floerSobolevOperator_eq_of_cylindrical ω hcyl contDiff_const contDiff_const hKt hJc hs
    hu hX hx hnd (hsx _) (hsδ _) hum hδm hX hx hnd (hsx _) (hsδ _) hup hδp hinv.isFredholm]
  obtain ⟨e, he⟩ := hinv
  rw [← he]
  exact e.index_eq_zero

include hH hHp hx hxp hu hum hδm hup hδp in
/-- **The linearized Floer operator from a nondegenerate orbit to itself is Fredholm.** Let `F` be
a finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, and let
`x` be a one-periodic orbit of a one-periodic, jointly `C³` time-dependent Hamiltonian `H` whose
suspended vector field is globally Lipschitz, with `x(0)` a nondegenerate fixed point of the
time-one map. Let `u` be a `C¹` map whose loops converge uniformly to `x` at both ends, with slice
defect `∂t u - X_{H_t}(u)` tending uniformly to zero at both ends. Then, for the `s`-independent
Floer data `(i, 0, H_t)`, the realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the
linearized Floer operator is Fredholm. -/
theorem isFredholm_floerSobolevOperator_of_isNondegenerateFixedPt
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u).IsFredholm :=
  (isFredholm_floerSobolevOperator_and_index_eq_zero ω hX hH hHp hx hxp hu hum hδm hup hδp hω
    hnd).1

include hH hHp hx hxp hu hum hδm hup hδp in
/-- **The linearized Floer operator from a nondegenerate orbit to itself has index zero.** Under
the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_isNondegenerateFixedPt`, the
realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the linearized Floer operator has
index zero. -/
theorem index_floerSobolevOperator_eq_zero_of_isNondegenerateFixedPt
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator 2
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) u).index = 0 :=
  (isFredholm_floerSobolevOperator_and_index_eq_zero ω hX hH hHp hx hxp hu hum hδm hup hδp hω
    hnd).2

section EqualEnds

variable {J : ℝ × ℝ → F → AlmostComplexStructure F} {Ks Kt : ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {R : ℝ}
  (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp H H R u)
  (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
  (hJc : ∀ z y, ω.Compatible (J z y))

include hH hHp hx hxp hu hum hδm hup hδp hcyl hJ hKs hKt hJc in
/-- **The linearized Floer operator for data with equal ends has index zero.** Let `F` be a
finite-dimensional complex inner product space whose symplectic form `ω` is `Im ⟪·, ·⟫`, and let
`x` be a one-periodic orbit of a one-periodic, jointly `C³` time-dependent Hamiltonian `H` whose
suspended vector field is globally Lipschitz, with `x(0)` a nondegenerate fixed point of the
time-one map. Let `(J, K_s, K_t)` be Floer data, `C¹` (with `C²` Hamiltonians) on the whole
cylinder and compatible with `ω`, which are cylindrical near the ends with the Hamiltonian `H` at
both ends: equal to `(J₋_t, 0, H_t)` for `s` near `-∞` and to `(J₊_t, 0, H_t)` for `s` near `+∞`,
such as the data of a continuation cylinder from `H` to itself. Let `u` be a `C¹` map whose loops
converge uniformly to `x` at both ends, with slice defect `∂t u - X_{H_t}(u)` tending uniformly to
zero at both ends. Then the realization `D_u : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the
linearized Floer operator of these data has index zero; it is Fredholm by
`TauCeti.SymplecticForm.isFredholm_floerSobolevOperator_of_cylindrical_of_compatible`. -/
theorem index_floerSobolevOperator_eq_zero_of_isNondegenerateFixedPt_of_cylindrical
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).index = 0 := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have hH₂ : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  -- Compare with the `s`-independent data `(i, 0, H_t)`, whose operator has index zero.
  obtain ⟨h₀, hi₀⟩ :=
    isFredholm_floerSobolevOperator_and_index_eq_zero ω hX hH hHp hx hxp hu hum hδm hup hδp hω hnd
  obtain ⟨-, hi⟩ := isFredholm_and_index_eq_of_cylindrical_data ω
    (Floer.isCylindricalNearEnds_comp_snd (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (R := 0) contDiff_const hH₂ u) hcyl contDiff_const contDiff_const
    (hH₂.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJ hKs hKt
    (fun _ _ ↦ ω.compatible_ofComplexModule_of_forall_eq_im_inner hω) hJc hu hX hx hnd hum hδm hX
    hx hnd hup hδp h₀
  exact hi.trans hi₀

end EqualEnds

end Unitary

end TauCeti.SymplecticForm
