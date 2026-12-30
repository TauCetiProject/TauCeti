/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.ExtendedOperator
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Data.Set.Infinite
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Family
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.Plane.ConleyZehnder.ExtendedOperator
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Data
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Quadratic
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Parameter
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Sobolev.Reflection
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Rigid Floer planes in families of data are finite in number

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let the perturbation `K_p`
and the compatible almost complex structures `J_p(z, x)` depend smoothly on a parameter `p` in a
finite-dimensional space `P`, with cylindrical data on the end that do not depend on `p`. For
`P = ℝ` this is a homotopy between two choices of data for the planes counted by the unit of
Hamiltonian Floer homology. The solutions of the family are the pairs `(p, u)` of a parameter and a
solution `u` of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p`, and the linearization at
such a pair is the extended operator (`TauCeti.SymplecticForm.floerPlaneExtendedOperator`)

`(ξ, μ) ↦ D_{p,u} ξ + ∂_p(Floer operator)(u) μ : W^{1,2}(ℂ, F) × P → L²(ℂ, F)`,

of index `dim_ℂ F + CZ(x) + dim P` for a solution with end `x`. Let this index be zero and let the
data be regular: the extended operators at all solutions of the family over a compact set `C` of
parameters are onto, and so are the operators of the nonstationary connecting trajectories of the
end data. This file proves that there are only finitely many solutions `(p, u)` with `p ∈ C`, with
end `x`, values in a compact set and bounded energy. For `P = ℝ` they lie at finitely many
parameters, at which `D_{p,u}` has index `-1` and is not onto.

* **Compactness.** A sequence of solutions `(p_n, u_n)` has a subsequence with `p_n → p₀ ∈ C` and
  `u_n → v` in `C¹`, locally uniformly on `ℂ`, for a solution `v` at `p₀` with some end `y`
  (`exists_subseq_tendsto_floerPlanes_family_and_orbitConleyZehnderIndex_le`, in the namespace
  `TauCeti.SymplecticForm`). The orbits `y` and `x` are joined by a finite chain of nonstationary
  connecting trajectories, each of which raises the Conley–Zehnder index by at least one.
* **Index.** The extended operator at `(p₀, v)` is onto, so its index `dim_ℂ F + CZ(y) + dim P` is
  at least `0`, and the chain has no member: `y = x`. Then the extended operator is bijective.
* **Isolation.** On a disc the difference `(ξ, p_n - p₀)`, for `ξ = u_n - v`, solves the linearized
  equation of the family up to a small error, and on the end, where the data do not depend on the
  parameter, `D_{p₀,v} ξ` is quadratically small. As the extended operator is bounded below,
  `(p_n, u_n) = (p₀, v)` for large `n`.

If the end is an output, as for the planes counted by the unit, it is read as a positive end of the
reversed data `(-H(-t, x), J_e(-t, x))`, and the condition on the orbit is
`CZ(x) = dim_ℂ F + dim P`. For a homotopy the coefficients of the chain homotopy between the unit
cycles of the two data are counts of these solutions.

The isolation and the finiteness for a single datum, in
`TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Finite` and
`TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Index`, are the case `P = 0`. The corresponding
results for the pair of pants are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Family`.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `eventually_eq_and_eq_of_injective_floerPlaneExtendedOperator`: a solution whose extended operator
  is injective with closed range is isolated among the pairs of a parameter and a solution.
* `finite_floerPlanes_family_of_orbitConleyZehnderIndex_add_finrank_eq`: finiteness of the regular
  solutions of index zero of the family.
* `finite_floerPlanes_family_negative_of_orbitConleyZehnderIndex_eq`: the same for planes with an
  output end.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes and their counts.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

open Filter Set Function Topology MeasureTheory
open TauCeti.Complex (realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Isolation

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
  {B : Set V} {O : Set P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ V] in
/-- Off the disc of heights at most `max T₀ 2` the data do not depend on the parameter. -/
private theorem data_eq_of_exp_lt_norm
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {p p' : P} (hp : p ∈ O) (hp' : p' ∈ O) {z : ℝ × ℝ}
    (hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) :
    J p z = J p' z ∧
      K p (Complex.equivRealProdCLM.symm z) = K p' (Complex.equivRealProdCLM.symm z) := by
  have hz₀ : Complex.equivRealProdCLM.symm z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz)
  obtain ⟨ζ, hζ, -, rfl⟩ := positive.exists_realChart_cylindricalEndLift_eq hz
  rw [endSign_positive, one_mul] at hζ
  have hT : T₀ ≤ ζ.1 := (le_max_left _ _).trans hζ.le
  refine ⟨by rw [hJeq p hp ζ hT, hJeq p' hp' ζ hT], funext fun x ↦ ?_⟩
  have hT' := hT.trans_eq (re_endCoord_realChart_cylindricalEndLift positive ζ).symm
  rw [hKH p hp _ x hz₀ hT', hKH p' hp' _ x hz₀ hT']

/-- Off the disc of heights at most `max T₀ 2` the parameter derivative of the family vanishes,
since there the data do not depend on the parameter. -/
private theorem floerParameterDeriv_eq_zero_of_exp_lt_norm (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {p₀ : P} (hp₀ : p₀ ∈ O) (u : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖) :
    ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p₀ z = 0 :=
  ω.floerParameterDeriv_eq_zero u (Filter.mem_of_superset (hO.mem_nhds hp₀) fun q hq ↦ by
    obtain ⟨hJq, hKq⟩ := data_eq_of_exp_lt_norm hKH hJeq hq hp₀ hz
    exact ⟨by simp only [hJq], by simp only [hKq], by simp only [hKq]⟩)

/-- **The linearized equation of the family, globally on the plane.** Let `w_k` be Floer planes at
parameters `p_k → p₀` that converge to a Floer plane `v` at `p₀` uniformly on `ℂ`, with derivatives
converging locally uniformly, and let `v` have bounded derivative in the cylindrical metric. Then
for every `ε > 0` the pairs `(w_k - v, p_k - p₀)` eventually solve the linearized equation on `ℂ` up
to an error of `ε` times the norm of the jet of `w_k - v`, plus `ε ‖p_k - p₀‖` on the disc of
heights at most `max T₀ 2`. -/
private theorem forall_pos_eventually_norm_floerLinearization_add_le (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    {E a : ℝ} {p₀ : P} (hp₀ : p₀ ∈ O) {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerPlanes (K p₀) (J p₀) H B E a) {C : ℝ}
    (hC : ∀ z, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C)
    {ι : Type*} {l : Filter ι} {p : ι → P} (hp : ∀ k, p k ∈ O) (hpp₀ : Tendsto p l (𝓝 p₀))
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, w k ∈ ω.floerPlanes (K (p k)) (J (p k)) H B E a)
    (hwv : TendstoUniformly w v l)
    (hdwv : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ z,
      ‖ω.floerLinearization (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v (w k - v) z +
        ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) v p₀ z (p k - p₀)‖ ≤
        ε * (‖jet cylindricalWeight (w k - v) z‖ +
          {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤
            Real.exp (2 * Real.pi * max T₀ 2)}.indicator (fun _ ↦ ‖p k - p₀‖) z) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hL₀ := isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * Real.pi * max T₀ 2))
  have hF {p : P} {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPlanes (K p) (J p) H B E a) (z : ℝ × ℝ) :=
    (ω.floerOperator_eq_zero_iff (J p) _ _ f z).2 (isComplexLinearMap_of_mem_floerPlanes hf z)
  have hd {p : P} {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPlanes (K p) (J p) H B E a) :
      Differentiable ℝ f := (contDiff_one_of_mem_floerPlanes hf).differentiable one_ne_zero
  -- On the disc the difference solves the linearized equation of the family up to a small error.
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    ω.exists_pos_forall_mem_norm_floerLinearization_add_floerParameterDeriv_le (p := p₀) (u := v)
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (Ks := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
      isWeight_cylindricalWeight hL₀ (subset_univ _)
      (fun z _ ↦ hJ.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ (by simp))
      (fun z _ ↦ hKs.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ (by simp))
      (fun z _ ↦ hKt.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ (by simp))
      (contDiff_one_of_mem_floerPlanes hv).contDiffOn (fun z _ ↦ hF hv z) hε
  -- On the end the data do not depend on the parameter, and the error is quadratic.
  obtain ⟨δ₂, hδ₂, A, h₂⟩ := exists_pos_forall_exp_lt_norm_norm_floerLinearization_le
    (K := fun c : O ↦ K c) (J := fun c : O ↦ J c) (fun c ↦ hKH c c.property) hH hB
    (fun c ↦ hJeq c c.property) (c₀ := ⟨p₀, hp₀⟩) ((hKs.contDiff_slice hp₀).of_le (hle (n := 3)))
    ((hKt.contDiff_slice hp₀).of_le (hle (n := 3))) ((hJ.contDiff_slice hp₀).of_le (hle (n := 2)))
    hv hC
  filter_upwards [Metric.tendstoUniformly_iff.1 hwv (min δ₁ (min δ₂ (ε / (|A| + 1))))
      (by positivity), Metric.tendsto_nhds.1 hpp₀ δ₁ hδ₁,
    Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1 hdwv _ hL₀)
      δ₁ hδ₁] with k hk hpk hdk z
  have hξ : ‖(w k - v) z‖ ≤ min δ₁ (min δ₂ (ε / (|A| + 1))) := by
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hk z).le
  by_cases hzD : z ∈ {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤
      Real.exp (2 * Real.pi * max T₀ 2)}
  · rw [indicator_of_mem hzD]
    refine h₁ (p k) (by rw [← dist_eq_norm]; exact hpk.le) (w k) z hzD (hd (hw k) z) (hF (hw k) z)
      (hξ.trans (min_le_left _ _)) ?_
    rw [fderiv_sub (hd (hw k) z) (hd hv z), ← dist_eq_norm, dist_comm]
    exact (hdk z hzD).le
  · have hz : Real.exp (2 * Real.pi * max T₀ 2) < ‖Complex.equivRealProdCLM.symm z‖ := not_le.1 hzD
    rw [floerParameterDeriv_eq_zero_of_exp_lt_norm hO hKH hJeq hp₀ v hz, zero_apply, add_zero,
      indicator_of_notMem hzD, add_zero]
    obtain ⟨hξ₂, h⟩ := le_min_iff.1 (hξ.trans (min_le_right _ _))
    refine (h₂ ⟨p k, hp k⟩ E a (w k) (hw k) z hz hξ₂).trans ?_
    have hA : A * ‖(w k - v) z‖ ≤ ε := by
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [le_abs_self A, norm_nonneg ((w k - v) z)]
    gcongr

/-- **Regular rigid solutions of a family are isolated.** Let `O` be an open set of parameters in a
Banach space `P`. For every `p ∈ O` let `K_p` be equal to `H(t) dt` beyond the height `T₀` of the
end, for a `1`-periodic Hamiltonian `H` independent of `p`, and let the structures `J_p(z, x)`,
beyond `T₀` and read in the end lift, be `J_e(t, x)`, independent of `p` and tamed by `ω` for `x` in
the compact set `B`. Let the perturbation and `J_p(z, x)` be smooth in `(p, z, x)` on `O × ℂ × V`.
Suppose that the suspended Hamiltonian vector field of `H` is globally Lipschitz, so that its
evolution is defined, and that every `1`-periodic orbit of `H` in `B` is nondegenerate.

Let `v` be a Floer plane in `B` for the data at `p₀ ∈ O`, with energy at most `E` and action `a` at
the end, whose extended operator is injective with closed range. If `w_k` are Floer planes for the
data at `p_k → p₀`, with the same bounds and the same action at the end, that converge to `v` in
`C¹`, locally uniformly on the plane, then `p_k = p₀` and `w_k = v` for all large `k`. -/
theorem eventually_eq_and_eq_of_injective_floerPlaneExtendedOperator [CompleteSpace P]
    (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    {E a : ℝ} {p₀ : P} (hp₀ : p₀ ∈ O) {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerPlanes (K p₀) (J p₀) H B E a)
    (hinj : Injective (ω.floerPlaneExtendedOperator K J p₀ v))
    (hclosed : IsClosed (range (ω.floerPlaneExtendedOperator K J p₀ v)))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → P} (hp : ∀ k, p k ∈ O)
    (hpp₀ : Tendsto p l (𝓝 p₀)) {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerPlanes (K (p k)) (J (p k)) H B E a)
    (hwv : TendstoLocallyUniformly w v l)
    (hdwv : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l) :
    ∀ᶠ k in l, p k = p₀ ∧ w k = v := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hL₀ := isCompact_setOf_norm_equivRealProdCLM_symm_le (Real.exp (2 * Real.pi * max T₀ 2))
  have hKs₀ := hKs.contDiff_slice hp₀
  have hKt₀ := hKt.contDiff_slice hp₀
  have hJ₀ := hJ.contDiff_slice hp₀
  have hs {q : P} (hq : q ∈ O) {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPlanes (K q) (J q) H B E a) :
      ContDiff ℝ 2 f :=
    (contDiff_of_mem_floerPlanes ((hKs.contDiff_slice hq).of_le (by simp))
      ((hKt.contDiff_slice hq).of_le (by simp)) (hJ.contDiff_slice hq) hf).of_le (hle (n := 2))
  -- No energy is lost at the end, so `w_k → v` in `W^{1,r}` for all `r < ∞`.
  have hsob (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ∞) :=
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPlanes
      (K := fun c : O ↦ K c) (J := fun c : O ↦ J c) (fun c ↦ hKH c c.property) hH hB hJet
      (fun c ↦ hJeq c c.property) hL hnd (fun c ↦ hKs.contDiff_slice c.property)
      (fun c ↦ hKt.contDiff_slice c.property) (fun c ↦ hJ.contDiff_slice c.property)
      (c₀ := ⟨p₀, hp₀⟩) hv (c := fun k ↦ ⟨p k, hp k⟩) hw hwv hdwv r hr
  -- Convergence in `W^{1,3}` is uniform convergence, by Morrey's estimate.
  have : Fact ((1 : ℝ≥0∞) ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hunif : TendstoUniformlyOn w v l univ :=
    hasBoundedGeometry_cylindricalWeight.tendstoUniformlyOn_of_tendsto_eLpNorm_orthonormalJet_sub
      (p := 3) (by norm_num)
      (.of_forall fun k ↦ (((hs (hp k) (hw k)).sub (hs hp₀ hv)).of_le one_le_two).contDiffOn)
      (hsob ((3 : ℝ≥0) : ℝ≥0∞) ENNReal.coe_ne_top).2
  obtain ⟨C, hC⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPlanes
    (hKH p₀ hp₀) hH hB hJet (hJeq p₀ hp₀) hL hnd hKs₀ hKt₀ hJ₀ hv
  rw [floerPlaneExtendedOperator_def] at hinj hclosed
  refine (ω.eventually_eq_and_eqOn_of_injective_floerConformalSobolevOperator_coprod
    isWeight_cylindricalWeight
    (fun _ hξ ↦ toLp_orthonormalJet_mem_W1p ENNReal.ofNat_ne_top (contDiffOn_univ.1 hξ))
    (hs hp₀ hv).contDiffOn
    (memLp_floerConformalJetCoeff_of_mem_floerPlanes (hKH p₀ hp₀) hH hB hJet (hJeq p₀ hp₀) hL hnd
      (hKs₀.of_le (hle (n := 4))) (hKt₀.of_le (hle (n := 4))) (hJ₀.of_le (hle (n := 3))) hv)
    (ω.memLp_floerParameterDeriv
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (Ks := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) MeasurableSet.univ hL₀
      (fun z _ ↦ hJ.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ (by simp))
      (fun z _ ↦ hKs.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ (by simp))
      (fun z _ ↦ hKt.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ (by simp))
      (fun _ _ ↦ (contDiff_one_of_mem_floerPlanes hv).contDiffAt)
      (fun _ _ hz ↦ floerParameterDeriv_eq_zero_of_exp_lt_norm hO hKH hJeq hp₀ v
        (not_le.1 hz)) 2)
    hinj hclosed (fun k ↦ (hs (hp k) (hw k)).contDiffOn) (hsob 2 ENNReal.ofNat_ne_top).1
    hL₀.measurableSet hL₀.measure_lt_top.ne fun ε hε ↦ ?_).mono fun _ h ↦
      ⟨h.1, (eqOn_univ _ _).1 h.2⟩
  exact (forall_pos_eventually_norm_floerLinearization_add_le hO hKH hH hB hJeq hKs hKt hJ hp₀ hv hC
    hp hpp₀ hw (tendstoUniformlyOn_univ.1 hunif) hdwv hε).mono fun _ h z _ ↦ h z

end Isolation

section Finite

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F} {Je : ℝ → F → AlmostComplexStructure F}
  {B : Set F} {O : Set P}

attribute [local instance] InnerProductSpace.complexToReal

/-- **Rigid Floer planes in a family of data are finite in number.** Let `F` be a finite-dimensional
complex inner product space with the symplectic form `ω = Im ⟪·, ·⟫`, and let `O` be an open set of
parameters in a finite-dimensional space `P`. For every `p ∈ O` let `K_p` be equal to `H(t) dt`
beyond the height `T₀` of the end, for a `1`-periodic Hamiltonian `H` independent of `p`, and let
the structures `J_p(z, x)`, beyond `T₀` and read in the end lift, be `J_e(t, x)`, independent of
`p`. Let the perturbation and `J_p(z, x)` be smooth in `(p, z, x)` on `O × ℂ × F`, with `J_p(z, x)`
compatible with `ω`. Suppose that the suspended Hamiltonian vector field of `H` is globally
Lipschitz, so that its evolution is defined, and that every `1`-periodic orbit of `H` in the compact
set `B` is nondegenerate.

Let `C ⊆ O` be compact, and suppose that the family is regular: the extended operator
(`TauCeti.SymplecticForm.floerPlaneExtendedOperator`) at every Floer plane in `B` of energy at most
`E` for the data at a parameter in `C` is surjective (`hreg`), and so is the linearized operator of
every nonstationary connecting trajectory in `B` for `(H, J_e)` (`hregEnd`).

Let `x` be an orbit of `H` with `CZ(x) + dim P = -dim_ℂ F`. Then there are only finitely many pairs
`(p, u)` of a parameter `p ∈ C` and a Floer plane `u` in `B` for the data at `p`, of energy at most
`E`, whose loops along the end converge uniformly to `x`. The hypothesis `hHs` follows from the
smoothness of the perturbation if `O` is nonempty; it is there because the Conley–Zehnder index in
the statement refers to it. -/
theorem finite_floerPlanes_family_of_orbitConleyZehnderIndex_add_finrank_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K p w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      J p (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x)) {C : Set P} (hC : IsCompact C) (hCO : C ⊆ O)
    {E : ℝ}
    (hreg : ∀ p ∈ C, ∀ b, ∀ u ∈ ω.floerPlanes (K p) (J p) H B E b,
      Surjective (ω.floerPlaneExtendedOperator K J p u))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v))
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hindex : ω.orbitConleyZehnderIndex hHs
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) + Module.finrank ℝ P =
        -Module.finrank ℂ F) :
    {q : P × (ℝ × ℝ → F) | q.1 ∈ C ∧
      q.2 ∈ ω.floerPlanes (K q.1) (J q.1) H B E (ω.hamiltonianAction H x) ∧
      TendstoUniformly (fun s t ↦ (q.2 ∘ realChart positive.cylindricalEndLift) (s, t)) x
        atTop}.Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  -- A sequence of them has a subsequence converging to one of them, which is isolated.
  rw [← image_id {q : P × (ℝ × ℝ → F) | _}]
  refine finite_image_of_forall_exists_strictMono_eventually_eq fun w hw ↦ ?_
  obtain ⟨φ, p₀, v, y, hy, hφ, hp₀, hpp₀, hv, hvy, hconv, hdconv, hdrop, hge⟩ :=
    exists_subseq_tendsto_floerPlanes_family_and_orbitConleyZehnderIndex_le hω hO hKH hH hHs hB hJeq
      hL hnd hKs hKt hJ hJc hC hCO hreg hregEnd hx (fun n ↦ (hw n).1) (fun n ↦ (hw n).2.1)
      fun n ↦ (hw n).2.2
  -- The index is too small for the end to break, and the extended operator is bijective.
  obtain rfl : y = x := hdrop.resolve_right fun h ↦ by linarith
  have hO₀ := hCO hp₀
  obtain ⟨hfred, hind⟩ := isFredholm_floerPlaneExtendedOperator_and_index_eq hω (hKH p₀ hO₀) hH hHs
    hB (hJeq p₀ hO₀) hL hnd ((hKs.contDiff_slice hO₀).of_le (hle (n := 4)))
    ((hKt.contDiff_slice hO₀).of_le (hle (n := 4))) ((hJ.contDiff_slice hO₀).of_le (hle (n := 3)))
    (hJc p₀ hO₀) hv (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hvy.tendsto_at
  have hbij := ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hfred.finite_ker
    (hreg p₀ hp₀ _ v hv) (Int.cast_eq_zero.1 (hind.trans (by linarith)))
  -- So the limit is a rigid solution of the same kind, and it is isolated.
  exact ⟨φ, hφ, (p₀, v), (eventually_eq_and_eq_of_injective_floerPlaneExtendedOperator hO hKH hH hB
    (fun t y _ ↦ (compatible_endStructure_of_eq (hJc p₀ hO₀ · y) (hJeq p₀ hO₀) t).tames) hJeq hL hnd
    hKs hKt hJ hO₀ hv hbij.injective (by rw [hbij.surjective.range_eq]; exact isClosed_univ)
    (fun n ↦ hCO (hw (φ n)).1) hpp₀ (fun n ↦ (hw (φ n)).2.1) hconv hdconv).mono
      fun _ h ↦ Prod.ext h.1 h.2⟩

/-- **Rigid Floer planes with an output end in a family of data are finite in number.** Let the
family of data `(K_p, J_p)` over the open set `O`, the compact sets `B` and `C ⊆ O` and the energy
bound `E` be as in
`TauCeti.SymplecticForm.finite_floerPlanes_family_of_orbitConleyZehnderIndex_add_finrank_eq`, but
with the end an output: on the part `s ≤ -T₀` of the end of the negative plane, `K_p` is `H(t) dt`
and `J_p(z, x)` is `J_e(t, x)` in the end lift `φ⁻(s, t) = exp (-2π (s + i t))`. In
`TauCeti.SymplecticForm.floerPlanes` this end is read as a positive end of the reversed Hamiltonian
`-H(-t, x)`, for which the action of an orbit is the negative of its `H`-action.

Suppose that the family is regular over `C`, and let `x` be an orbit of `H` with
`CZ(x) = dim_ℂ F + dim P`. Then there are only finitely many pairs `(p, u)` of a parameter `p ∈ C`
and a Floer plane `u` in `B` for the data at `p`, of energy at most `E`, whose loops along the end
converge uniformly to `x` as `s → -∞`. For `P = ℝ` the coefficients of the chain homotopy between
the unit cycles of two data are counts of these pairs. -/
theorem finite_floerPlanes_family_negative_of_orbitConleyZehnderIndex_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ w x, w ≠ 0 → (negative.endCoord w).re ≤ -T₀ →
      K p w x = H (negative.endCoord w).im x • negative.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ →
      J p (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x)) {C : Set P} (hC : IsCompact C) (hCO : C ⊆ O)
    {E : ℝ}
    (hreg : ∀ p ∈ C, ∀ b, ∀ u ∈ ω.floerPlanes (K p) (J p) (fun t x ↦ -H (-t) x) B E b,
      Surjective (ω.floerPlaneExtendedOperator K J p u))
    (hregEnd : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H Je B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) v))
    {x : ℝ → F} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hindex : ω.orbitConleyZehnderIndex hHs
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) =
        Module.finrank ℂ F + Module.finrank ℝ P) :
    {q : P × (ℝ × ℝ → F) | q.1 ∈ C ∧
      q.2 ∈ ω.floerPlanes (K q.1) (J q.1) (fun t x ↦ -H (-t) x) B E (-ω.hamiltonianAction H x) ∧
      TendstoUniformly (fun s t ↦ (q.2 ∘ realChart negative.cylindricalEndLift) (s, t)) x
        atBot}.Finite := by
  -- If there are any such planes, then `x` is periodic, as the limit of periodic loops.
  by_contra hinf
  obtain ⟨⟨p₀, u₀⟩, hp₀, -, hu₀⟩ := Set.Infinite.nonempty hinf
  have hO₀ := hCO hp₀
  have hxp : Periodic x 1 :=
    periodic_of_tendsto_comp_realChart_cylindricalEndLift _ hu₀.tendsto_at
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hJeper := (contDiff_and_periodic_and_compatible_endData_negative (hKH p₀ hO₀) hH
    (hJeq p₀ hO₀) (hKs.contDiff_slice hO₀) (hKt.contDiff_slice hO₀) (hJ.contDiff_slice hO₀)
    (hJc p₀ hO₀)).2.2.1
  rw [← ω.hamiltonianAction_comp_neg hH hxp] at hinf
  -- So the planes are planes with a positive end for the reversed data.
  refine hinf ((finite_floerPlanes_family_of_orbitConleyZehnderIndex_add_finrank_eq (T₀ := T₀)
    (Je := fun t ↦ Je (-t)) hω hO
    (fun p hp ↦ eq_smul_endAngularForm_positive_of_negative (hKH p hp)) hH' hHs.uncurry_neg_comp_neg
    hB
    (fun p hp _ hζ ↦ apply_realChart_positive_cylindricalEndLift_eq_of_negative (hJeq p hp) hζ) hL'
    (ω.forall_isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL' hHs hH hnd) hKs hKt
    hJ hJc hC hCO hreg
    (fun _ _ _ hv hns ↦ hv.surjective_floerSobolevOperator_of_neg_comp_neg hns hH hJeper hregEnd)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField hx) ?_).subset
      fun q hq ↦ ⟨hq.1, hq.2.1, tendstoUniformly_comp_realChart_negative_iff.1 hq.2.2⟩)
  -- Reversing time negates the Conley–Zehnder index.
  have hCZ := ω.orbitConleyZehnderIndex_comp_neg hHs hH
    (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt) hxp
  exact (congrArg (· + (Module.finrank ℝ P : ℝ)) hCZ).trans (by rw [hindex]; ring)

end Finite

end TauCeti.SymplecticForm
