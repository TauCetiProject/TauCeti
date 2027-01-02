/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Data.Set.Infinite
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Family
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index
import TauCeti.MeasureTheory.Function.Lp.Indicator.NormBound

/-!
# Rigid continuation cylinders in families of data are finite in number

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the cylinder `ℝ × S¹` let the perturbation `K_{s,p} ds + K_{t,p} dt` and the
compatible almost complex structures `J_p(z, x)` depend smoothly on a parameter `p` in a
finite-dimensional space `P`, with cylindrical data `(J₋, H₋)` and `(J₊, H₊)` on the ends that do
not depend on `p`. For `P = ℝ` this is a homotopy between two choices of continuation data from
`(J₋, H₋)` to `(J₊, H₊)`. The standing assumptions are that the suspended Hamiltonian vector fields
of `H₋` and `H₊` (`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are globally
Lipschitz, which restricts the growth of `H₋` and `H₊`, and that the one-periodic orbits of `H₋` and
`H₊` in a compact set `B` are nondegenerate. The solutions of the family are the pairs `(p, u)` of a
parameter and a Floer cylinder `u` in `B` for the data at `p`, and the linearization at such a pair
is the extended operator

`(ξ, μ) ↦ D_{p,u} ξ + ∂_p(Floer operator)(u) μ : W^{1,2}(ℝ × S¹) × P → L²(ℝ × S¹)`,

of index `CZ(x₊) - CZ(x₋) + dim P` for a cylinder from `x₋` to `x₊`. Let this index be zero and let
the data be regular: the extended operators at all solutions of the family over a compact set `C`
of parameters are onto, and so are the operators of the nonstationary connecting trajectories of the
end data. This file proves that there are only finitely many solutions `(p, u)` with `p ∈ C` from
`x₋` to `x₊`, with values in `B` and bounded energy. For `P = ℝ` they lie at finitely many
parameters, at which `D_{p,u}` has index `-1` and is not onto, and they are the cylinders counted by
the chain homotopy between the continuation maps of the two choices of data.

* **Compactness.** A sequence of solutions `(p_n, u_n)` has a subsequence with `p_n → p₀ ∈ C` and
  `u_n → v` in `C¹` on compact sets, for a cylinder `v` at `p₀` from `y₋` to `y₊`
  (`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Family`). Finite chains
  of nonstationary connecting trajectories run from `x₋` to `y₋` and from `y₊` to `x₊`
  (`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Chain`), each of which
  raises the Conley–Zehnder index by at least one.
* **Index.** The extended operator at `(p₀, v)` is onto, so its index `CZ(y₊) - CZ(y₋) + dim P` is
  at least `0`, and no chain has a member. Then the extended operator is bijective, and no energy is
  lost at the ends, so that `u_n → v` uniformly.
* **Isolation.** Over the compact part of the cylinder where the data depend on the parameter, the
  difference `(ξ, p_n - p₀)`, for `ξ = u_n - v`, solves the linearized equation of the family up to
  a small error, and on the ends `D_{p₀,v} ξ` is quadratically small. As the extended operator is
  bounded below, `(p_n, u_n) = (p₀, v)` for large `n`.

The finiteness for a single datum, in
`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index`, is the case
`P = 0`.

## Main definitions

* `TauCeti.SymplecticForm.floerCylinderExtendedOperator`: the extended operator of a family of data
  on the cylinder.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `coeFn_floerCylinderExtendedOperator`: the extended operator pointwise, as the sum of the
  linearized operator and the parameter derivative.
* `eventually_eq_and_eq_of_injective_floerCylinderExtendedOperator`: a cylinder whose extended
  operator is injective with closed range is isolated among the pairs of a parameter and a cylinder
  with the same ends.
* `finite_setOf_mem_floerCylinderSet_family_of_orbitConleyZehnderIndex_sub_add_finrank_eq_zero`:
  finiteness of the regular solutions of index zero of the family.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the chain homotopy between two continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure jet jet_apply)

section Isolation

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Ks Kt : P → ℝ × ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ}
  {R : ℝ} {u₀ : ℝ × ℝ → V} {B : Set V} {E : ℝ} {O : Set P}

/-- **The extended operator of a family of data on the cylinder.** For perturbations
`K_{s,p} ds + K_{t,p} dt` and almost complex structures `J_p(z, x)` on `ℝ × S¹` that depend on a
parameter `p ∈ P`, it is the linearization at `(p, u)` of the Floer equation in the pair of a
parameter and a map, `(ξ, μ) ↦ D_{p,u} ξ + S μ : W^{1,2}(ℝ × S¹) × P → L²(ℝ × S¹)`. Here `D_{p,u}`
is the linearized Floer operator of the data at `p`
(`TauCeti.SymplecticForm.floerSobolevOperator`) and `S μ` is the derivative of the Floer operator
along `u` in the direction `μ` of the parameter
(`TauCeti.SymplecticForm.floerParameterOperator`).

Each summand has a junk value: the first is `0` by convention when the coefficients of `D_{p,u}` are
not essentially bounded on the cylinder, and the second when the parameter derivative of the family
along `u` is not square integrable. The operator is the linearization when neither happens, and then
`TauCeti.SymplecticForm.coeFn_floerCylinderExtendedOperator` is its pointwise formula. -/
noncomputable def floerCylinderExtendedOperator (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (p : P)
    (u : ℝ × ℝ → V) : H1 V × P →L[ℝ] Lp V 2 stripMeasure :=
  (ω.floerSobolevOperator 2 (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (Ks p) (Kt p)
    u).coprod (ω.floerParameterOperator (univ ×ˢ Icc 0 1)
      (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt u p)

/-- The extended operator is the coproduct of the linearized operator and the parameter
derivative. -/
theorem floerCylinderExtendedOperator_def (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (p : P)
    (u : ℝ × ℝ → V) : ω.floerCylinderExtendedOperator J Ks Kt p u =
      (ω.floerSobolevOperator 2 (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (Ks p)
        (Kt p) u).coprod (ω.floerParameterOperator (univ ×ˢ Icc 0 1)
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt u p) :=
  (rfl)

/-- The extended operator sends `(ξ, μ)` to `D_{p,u} ξ + S μ`. -/
@[simp]
theorem floerCylinderExtendedOperator_apply (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (p : P)
    (u : ℝ × ℝ → V) (x : H1 V × P) : ω.floerCylinderExtendedOperator J Ks Kt p u x =
      ω.floerSobolevOperator 2 (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (Ks p)
          (Kt p) u x.1 +
        ω.floerParameterOperator (univ ×ˢ Icc 0 1)
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt u p x.2 :=
  (rfl)

/-- The extended operator of a constant family of data is the linearized operator of the datum,
applied to the first component. -/
@[simp]
theorem floerCylinderExtendedOperator_const (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : ℝ × ℝ → V → ℝ) (p : P) (u : ℝ × ℝ → V) :
    ω.floerCylinderExtendedOperator (fun _ ↦ J) (fun _ ↦ Ks) (fun _ ↦ Kt) p u =
      (ω.floerSobolevOperator 2 (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp
        (ContinuousLinearMap.fst ℝ (H1 V) P) := by
  rw [floerCylinderExtendedOperator_def, coprod_floerParameterOperator_const]

/-- **The extended operator pointwise.** When the coefficients of `D_{p,u}` are essentially
bounded and the parameter derivative `S` of the family along `u` is square integrable, the extended
operator sends `(ξ, μ)` to the function `z ↦ D_{p,u} ξ (z) + S μ (z)`, almost everywhere on the
cylinder. -/
theorem coeFn_floerCylinderExtendedOperator {p : P} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerJetCoeff (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (Ks p)
      (Kt p) u) ∞ stripMeasure)
    (hS : MemLp (ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      Ks Kt u p) 2 stripMeasure) (ξ : H1 V) (μ : P) :
    ω.floerCylinderExtendedOperator J Ks Kt p u (ξ, μ) =ᵐ[stripMeasure] fun z ↦
      ω.floerJetCoeff (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (Ks p) (Kt p) u z
          ((ξ : Lp (V × V × V) 2 stripMeasure) z) +
        ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt u
          p z μ := by
  rw [floerCylinderExtendedOperator_apply]
  filter_upwards [Lp.coeFn_add (ω.floerSobolevOperator 2
      (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (Ks p) (Kt p) u ξ)
    (ω.floerParameterOperator (univ ×ˢ Icc 0 1)
      (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt u p μ),
    ω.coeFn_floerSobolevOperator hM ξ, ω.coeFn_floerParameterOperator hS μ] with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃]

/-- **The parameter derivative vanishes on the ends.** For a family of data on an open set of
parameters that is cylindrical near the ends, with radius `R` and end data independent of the
parameter, the parameter derivative along any map is zero at the points `(s, t)` with `|s| > |R|`,
since there the data do not depend on the parameter. -/
theorem floerParameterDeriv_eq_zero_of_notMem_Icc (hO : IsOpen O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀) {p₀ : P}
    (hp₀ : p₀ ∈ O) (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hz : z.1 ∉ Icc (-|R|) |R|) :
    ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt u p₀ z =
      0 :=
  ω.floerParameterDeriv_eq_zero u (Filter.mem_of_superset (hO.mem_nhds hp₀) fun q hq ↦ by
    obtain ⟨hJq, hKsq, hKtq⟩ := (hcyl q hq).eq_of_notMem_Ioo (hcyl p₀ hp₀) fun h ↦
      hz ⟨(neg_le_neg (le_abs_self R)).trans h.1.le, h.2.le.trans (le_abs_self R)⟩
    exact ⟨by simp only [hJq], hKsq, hKtq⟩)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- On the ends a cylinder for the data at `p` solves the Floer equation of the data at `p'`. -/
private theorem floerOperator_eq_zero_of_notMem_Icc
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀) {p p' : P}
    (hp : p ∈ O) (hp' : p' ∈ O) {w : ℝ × ℝ → V}
    (hw : w ∈ ω.floerCylinderSet (J p) (Ks p) (Kt p) B E) {z : ℝ × ℝ}
    (hz : z.1 ∉ Icc (-|R|) |R|) :
    ω.floerOperator (fun z y ↦ (J p' z y).toLinearMap.toContinuousLinearMap) (Ks p') (Kt p') w z =
      0 := by
  obtain ⟨hJz, hKsz, hKtz⟩ := (hcyl p hp).eq_of_notMem_Ioo (hcyl p' hp') fun h ↦
    hz ⟨(neg_le_neg (le_abs_self R)).trans h.1.le, h.2.le.trans (le_abs_self R)⟩
  rw [← ω.floerOperator_congr_data (J := fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) w
    (by simp only [hJz]) hKsz hKtz]
  exact (ω.floerOperator_eq_zero_iff (J p) _ _ w z).2
    (isComplexLinearMap_of_mem_floerCylinderSet hw z)

/-- Let the Floer data `(J_p, K_{s,p}, K_{t,p})` be `C¹` (with `C²` Hamiltonians) in `(p, z, x)` for
`p` in an open set `O` of parameters, and cylindrical near the ends, with end data and radius
independent of `p`. Then the parameter derivative of the family at `p₀ ∈ O` along a `C¹` map `v` is
in every `Lʳ` of the cylinder, since the data depend on the parameter over a compact part of the
cylinder only. -/
theorem memLp_floerParameterDeriv_of_isCylindricalNearEnds (hO : IsOpen O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀)
    (hKs : ContDiffOn ℝ 2 (uncurry (uncurry Ks)) ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ 2 (uncurry (uncurry Kt)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ 1 (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    {p₀ : P} (hp₀ : p₀ ∈ O) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) (r : ℝ≥0∞) :
    MemLp (ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt v
      p₀) r stripMeasure :=
  ω.memLp_floerParameterDeriv (L := Icc (-|R|) |R| ×ˢ Icc 0 1)
    (MeasurableSet.univ.prod measurableSet_Icc) (isCompact_Icc.prod isCompact_Icc)
    (fun z _ ↦ hJ.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ le_rfl)
    (fun z _ ↦ hKs.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ le_rfl)
    (fun z _ ↦ hKt.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ le_rfl)
    (fun _ _ ↦ hv.contDiffAt)
    (fun _ hz hzL ↦ floerParameterDeriv_eq_zero_of_notMem_Icc hO hcyl hp₀ v
      fun h ↦ hzL ⟨h, hz.2⟩) r

section Data

variable (hO : IsOpen O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀)
  (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ univ) ×ˢ univ))
  (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hKsper : ∀ p ∈ O, ∀ s t, Ks p (s, t + 1) = Ks p (s, t))
  (hKtper : ∀ p ∈ O, ∀ s t, Kt p (s, t + 1) = Kt p (s, t))
  (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t)) (hB : IsCompact B)
  (hJt : ∀ p ∈ O, ∀ z, ∀ x ∈ B, ω.Tames (J p z x))
  {p₀ : P} (hp₀ : p₀ ∈ O) {v : ℝ × ℝ → V}
  (hv : v ∈ ω.floerCylinderSet (J p₀) (Ks p₀) (Kt p₀) B E)
include hO hcyl hKs hKt hJ hp₀ hv hKsper hKtper hJper hB hJt

/-- **The linearized equation of the family, globally on the cylinder.** Let `w_k` be Floer
cylinders at parameters `p_k → p₀` that converge uniformly to a Floer cylinder `v` at `p₀`, with
derivatives converging locally uniformly. Then for every `ε > 0` the pairs `(w_k - v, p_k - p₀)`
eventually solve the linearized equation on `ℝ × [0, 1]` up to an error of `ε` times the norm of the
jet of `w_k - v`, plus `ε ‖p_k - p₀‖` where the data depend on the parameter. -/
private theorem forall_pos_eventually_norm_floerLinearization_add_le {ι : Type*} {l : Filter ι}
    {p : ι → P} (hp : ∀ k, p k ∈ O) (hpp₀ : Tendsto p l (𝓝 p₀)) {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerCylinderSet (J (p k)) (Ks (p k)) (Kt (p k)) B E)
    (hwv : TendstoUniformly w v l)
    (hdwv : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerLinearization (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (Ks p₀)
          (Kt p₀) v (w k - v) z +
        ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) Ks Kt v p₀
          z (p k - p₀)‖ ≤
        ε * (‖jet (w k - v) z‖ +
          (Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ ‖p k - p₀‖) z) := by
  have hL : IsCompact (Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hd {p : P} {f : ℝ × ℝ → V} (hf : f ∈ ω.floerCylinderSet (J p) (Ks p) (Kt p) B E) :=
    (contDiff_of_mem_floerCylinderSet (n := 1) hf).differentiable one_ne_zero
  have hF {p : P} {f : ℝ × ℝ → V} (hf : f ∈ ω.floerCylinderSet (J p) (Ks p) (Kt p) B E)
      (z : ℝ × ℝ) := (ω.floerOperator_eq_zero_iff (J p) _ _ f z).2
    (isComplexLinearMap_of_mem_floerCylinderSet hf z)
  -- Where the data depend on the parameter, the error is small by the joint differentiability.
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    ω.exists_pos_forall_mem_norm_floerLinearization_add_floerParameterDeriv_le (p := p₀) (u := v)
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap) (Ks := Ks) (Kt := Kt)
      (ρ := fun _ ↦ 1) ⟨isOpen_univ, continuousOn_const, fun _ _ ↦ one_pos⟩ hL (subset_univ _)
      (fun z _ ↦ hJ.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ (by simp))
      (fun z _ ↦ hKs.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ (by simp))
      (fun z _ ↦ hKt.contDiffAt_prod_prod_univ hO isOpen_univ hp₀ (mem_univ z) _ (by simp))
      (contDiff_of_mem_floerCylinderSet (n := 1) hv).contDiffOn (fun z _ ↦ hF hv z) hε
  -- On the ends the data do not depend on the parameter, and the error is quadratic.
  obtain ⟨δ₂, hδ₂, A, hA, h₂⟩ :=
    exists_pos_forall_norm_floerLinearization_sub_le_of_mem_floerCylinderSet (hcyl p₀ hp₀)
      (hKs.contDiff_slice hp₀) (hKt.contDiff_slice hp₀) (hJ.contDiff_slice hp₀) (hKsper p₀ hp₀)
      (hKtper p₀ hp₀) (hJper p₀ hp₀) hB (hJt p₀ hp₀) hv
  filter_upwards [Metric.tendstoUniformly_iff.1 hwv (min δ₁ (min δ₂ (ε / (2 * A))))
      (by positivity), Metric.tendsto_nhds.1 hpp₀ δ₁ hδ₁,
    Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      hL).1 (hdwv.tendstoLocallyUniformlyOn (s := _))) δ₁ hδ₁] with k hk hpk hdk z hz
  have hξ : ‖(w k - v) z‖ ≤ min δ₁ (min δ₂ (ε / (2 * A))) := by
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hk z).le
  by_cases hzR : z.1 ∈ Icc (-|R|) |R|
  · have hzL : z ∈ Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1 := ⟨hzR, hz.2⟩
    have h := h₁ (p k) (by rw [← dist_eq_norm]; exact hpk.le) (w k) z hzL (hd (hw k) z)
      (hF (hw k) z) (hξ.trans (min_le_left _ _)) (by
        rw [fderiv_sub (hd (hw k) z) (hd hv z), ← dist_eq_norm, dist_comm]
        exact (hdk z hzL).le)
    simpa only [indicator_of_mem hzL, ConformalSobolev.jet_apply, Real.sqrt_one, one_smul,
      jet_apply] using h
  · rw [floerParameterDeriv_eq_zero_of_notMem_Icc hO hcyl hp₀ v hzR, zero_apply, add_zero,
      indicator_of_notMem fun h : z ∈ Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1 ↦ hzR h.1, add_zero]
    refine (h₂ (w k) z (hd (hw k) z) (hξ.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (floerOperator_eq_zero_of_notMem_Icc hcyl (hp k) hp₀ (hw k) hzR)).trans ?_
    have hAξ : A * ‖(w k - v) z‖ ≤ ε / 2 := by
      have h := hξ.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h
      linarith
    have h₃ : ‖fderiv ℝ (w k - v) z stdComplexLineImag‖ + ‖(w k - v) z‖ ≤
        2 * ‖jet (w k - v) z‖ := by
      rw [stdComplexLineImag_eq, two_mul]
      exact add_le_add (StripSobolev.norm_fderiv_zero_one_le_norm_jet _ z)
        (StripSobolev.norm_le_norm_jet _ z)
    calc _ ≤ ε / 2 * (2 * ‖jet (w k - v) z‖) := by gcongr
      _ = ε * ‖jet (w k - v) z‖ := by ring

omit hO hJper in
/-- The derivatives of a cylinder `w` for the data at `p` and of `v` are bounded, so that of `w - v`
is bounded too. -/
private theorem exists_nonneg_forall_norm_fderiv_sub_le {p : P} (hp : p ∈ O) {w : ℝ × ℝ → V}
    (hw : w ∈ ω.floerCylinderSet (J p) (Ks p) (Kt p) B E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ (w - v) z‖ ≤ M := by
  have hbd {q : P} (hq : q ∈ O) := exists_forall_norm_fderiv_le_of_mem_floerCylinderSet
    (hcyl q hq) ((hKs.contDiff_slice hq).of_le (by simp)) ((hKt.contDiff_slice hq).of_le (by simp))
    ((hJ.contDiff_slice hq).of_le (by simp)) (hKsper q hq) (hKtper q hq) hB (hJt q hq) E
  obtain ⟨M₁, hM₁⟩ := hbd hp
  obtain ⟨M₂, hM₂⟩ := hbd hp₀
  have h (z : ℝ × ℝ) : ‖fderiv ℝ (w - v) z‖ ≤ M₁ + M₂ := by
    rw [fderiv_sub ((contDiff_of_mem_floerCylinderSet (n := 1) hw).differentiable one_ne_zero z)
      ((contDiff_of_mem_floerCylinderSet (n := 1) hv).differentiable one_ne_zero z)]
    exact (norm_sub_le _ _).trans (add_le_add (hM₁ w hw z) (hM₂ v hv z))
  exact ⟨M₁ + M₂, (norm_nonneg _).trans (h 0), h⟩

omit hO in
/-- **The jet of the difference of two cylinders with the same ends is square integrable.** Let `w`
be a Floer cylinder for the data at `p` that is uniformly close to `v`, with `w - v` square
integrable, and let the coefficients of `D_v` satisfy the semi-Fredholm estimate. On the ends
`D_v (w - v)` is bounded by a multiple of `w - v`, since `w` and `v` have bounded derivatives. -/
private theorem exists_pos_forall_memLp_jet_sub
    (hM : MemLp (ω.floerJetCoeff (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (Ks p₀)
      (Kt p₀) v) ∞ stripMeasure) {C T : ℝ}
    (hest : HasSemiFredholmEstimate (ω.floerJetCoeff
      (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (Ks p₀) (Kt p₀) v) C T) :
    ∃ δ > 0, ∀ p ∈ O, ∀ w ∈ ω.floerCylinderSet (J p) (Ks p) (Kt p) B E,
      (∀ z, ‖(w - v) z‖ ≤ δ) → IntegrableOn (fun z ↦ ‖w z - v z‖ ^ 2) (univ ×ˢ Icc 0 1) →
        MemLp (jet (w - v)) 2 stripMeasure := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  obtain ⟨δ, hδ, A, hA, h₂⟩ :=
    exists_pos_forall_norm_floerLinearization_sub_le_of_mem_floerCylinderSet (hcyl p₀ hp₀)
      (hKs.contDiff_slice hp₀) (hKt.contDiff_slice hp₀) (hJ.contDiff_slice hp₀) (hKsper p₀ hp₀)
      (hKtper p₀ hp₀) (hJper p₀ hp₀) hB (hJt p₀ hp₀) hv
  refine ⟨δ, hδ, fun p hp w hw hwδ hL2 ↦ ?_⟩
  obtain ⟨M, hM₀, hdξ⟩ := exists_nonneg_forall_norm_fderiv_sub_le hcyl hKs hKt hJ hKsper hKtper hB
    hJt hp₀ hv hp hw
  have hξ : ContDiff ℝ 2 (w - v) :=
    (contDiff_of_mem_floerCylinderSet hw).sub (contDiff_of_mem_floerCylinderSet hv)
  have hξ₂ : MemLp (w - v) 2 stripMeasure :=
    (memLp_two_iff_integrable_sq_norm hξ.continuous.aestronglyMeasurable).2 hL2
  have hc : Continuous fun z ↦ ω.floerJetCoeff
      (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap) (Ks p₀) (Kt p₀) v z
        (jet (w - v) z) :=
    (ω.continuous_floerJetCoeff (J := fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
      (Ks := Ks p₀) (Kt := Kt p₀)
      (fun _ ↦ ((hJ.contDiff_slice hp₀).of_le (hle (n := 1))).contDiffAt)
      (fun _ ↦ ((hKs.contDiff_slice hp₀).of_le (hle (n := 2))).contDiffAt)
      (fun _ ↦ ((hKt.contDiff_slice hp₀).of_le (hle (n := 2))).contDiffAt)
      (contDiff_of_mem_floerCylinderSet hv)).clm_apply (StripSobolev.continuous_jet
        (hξ.of_le one_le_two))
  have hL : IsCompact (Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨N, hN⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  refine memLp_jet_of_hasSemiFredholmEstimate hM hest hξ (fun s t ↦ by
    simp only [Pi.sub_apply, periodic_of_mem_floerCylinderSet hw,
      periodic_of_mem_floerCylinderSet hv]) hξ₂ ?_
  set K : ℝ := A * (M * ‖stdComplexLineImag‖ + δ)
  refine ((hξ₂.norm.const_mul K).add (memLp_indicator_const 2
    hL.measurableSet.nullMeasurableSet |N|
    (.inr (hL.measure_lt_top.trans_le' (Measure.restrict_apply_le _ _)).ne))).mono'
    hc.aestronglyMeasurable ((ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono
      fun z hz ↦ ?_)
  have hK : 0 ≤ K := by positivity
  rw [Pi.add_apply]
  by_cases hzR : z.1 ∈ Icc (-|R|) |R|
  · have hzL : z ∈ Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1 := ⟨hzR, hz.2⟩
    rw [indicator_of_mem hzL]
    exact ((hN z hzL).trans (le_abs_self N)).trans
      (le_add_of_nonneg_left (mul_nonneg hK (norm_nonneg _)))
  · rw [indicator_of_notMem fun h : z ∈ Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1 ↦ hzR h.1, add_zero,
      floerJetCoeff_jet]
    refine (h₂ w z ((contDiff_of_mem_floerCylinderSet (n := 1) hw).differentiable one_ne_zero z)
      (hwδ z) (floerOperator_eq_zero_of_notMem_Icc hcyl hp hp₀ hw hzR)).trans ?_
    calc A * ‖(w - v) z‖ * (‖fderiv ℝ (w - v) z stdComplexLineImag‖ + ‖(w - v) z‖)
        ≤ A * ‖(w - v) z‖ * (M * ‖stdComplexLineImag‖ + δ) := by
          gcongr
          · exact ContinuousLinearMap.le_of_opNorm_le _ (hdξ z) _
          · exact hwδ z
      _ = K * ‖(w - v) z‖ := by ring

end Data

/-- **Regular rigid cylinders of a family are isolated.** Let `O` be an open set of parameters in a
Banach space `P`, and let the Floer data `(J_p, K_{s,p}, K_{t,p})` be smooth in `(p, z, x)` for
`p ∈ O`, of period one in `t` and cylindrical near the ends, with end data `(J₋, H₋)` and `(J₊, H₊)`
and radius independent of `p`, and with `J_p` compatible with `ω` on the compact set `B`. Let the
suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let `x₋` and `x₊` be
nondegenerate one-periodic orbits of `H₋` and `H₊`.

Let `v` be a Floer cylinder from `x₋` to `x₊` for the data at `p₀ ∈ O`, with values in `B` and
energy at most `E`, whose extended operator is injective with closed range. If `w_k` are Floer
cylinders from `x₋` to `x₊` for the data at `p_k → p₀`, with the same bounds, that converge to `v`
uniformly, with derivatives converging locally uniformly, then `p_k = p₀` and `w_k = v` for all
large `k`. -/
theorem eventually_eq_and_eq_of_injective_floerCylinderExtendedOperator [CompleteSpace P]
    (hO : IsOpen O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hKsper : ∀ p ∈ O, ∀ s t, Ks p (s, t + 1) = Ks p (s, t))
    (hKtper : ∀ p ∈ O, ∀ s t, Kt p (s, t + 1) = Kt p (s, t))
    (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t)) (hB : IsCompact B)
    (hJc : ∀ p ∈ O, ∀ z, ∀ x ∈ B, ω.Compatible (J p z x)) {km kp : ℝ≥0}
    (hLm : LipschitzWith km (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith kp (ω.timeDependentHamiltonianSuspension Hp)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (xm 0))
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (xp 0))
    {p₀ : P} (hp₀ : p₀ ∈ O) {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerCylinderSet (J p₀) (Ks p₀) (Kt p₀) B E)
    (hvm : TendstoUniformly (fun s t ↦ v (s, t)) xm atBot)
    (hvp : TendstoUniformly (fun s t ↦ v (s, t)) xp atTop)
    (hinj : Injective (ω.floerCylinderExtendedOperator J Ks Kt p₀ v))
    (hclosed : IsClosed (range (ω.floerCylinderExtendedOperator J Ks Kt p₀ v)))
    {ι : Type*} {l : Filter ι} {p : ι → P} (hp : ∀ k, p k ∈ O) (hpp₀ : Tendsto p l (𝓝 p₀))
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, w k ∈ ω.floerCylinderSet (J (p k)) (Ks (p k)) (Kt (p k)) B E)
    (hwm : ∀ k, TendstoUniformly (fun s t ↦ w k (s, t)) xm atBot)
    (hwp : ∀ k, TendstoUniformly (fun s t ↦ w k (s, t)) xp atTop)
    (hwv : TendstoUniformly w v l)
    (hdwv : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l) :
    ∀ᶠ k in l, p k = p₀ ∧ w k = v := by
  have hJt (p : P) (hp : p ∈ O) (z : ℝ × ℝ) (x : V) (hx : x ∈ B) : ω.Tames (J p z x) :=
    (hJc p hp z x hx).tames
  obtain ⟨hM, C, T, hest⟩ :=
    memLp_and_exists_hasSemiFredholmEstimate_floerJetCoeff_of_mem_floerCylinderSet (hcyl p₀ hp₀)
      (hKs.contDiff_slice hp₀) (hKt.contDiff_slice hp₀) (hJ.contDiff_slice hp₀) (hKsper p₀ hp₀)
      (hKtper p₀ hp₀) hB (hJc p₀ hp₀) hLm hLp hxm hxp hndm hndp hv hvm hvp
  obtain ⟨δ, hδ, hjet⟩ := exists_pos_forall_memLp_jet_sub hcyl hKs hKt hJ hKsper hKtper hJper hB hJt
    hp₀ hv hM hest
  have hL : IsCompact (Icc (-|R|) |R| ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ε, hε, hker⟩ := exists_pos_forall_eq_zero_of_ae_norm_le_indicator hinj hclosed
    hL.measurableSet (hL.measure_lt_top.trans_le' (Measure.restrict_apply_le _ _)).ne
  filter_upwards [Metric.tendstoUniformly_iff.1 hwv δ hδ,
    forall_pos_eventually_norm_floerLinearization_add_le hO hcyl hKs hKt hJ hKsper hKtper hJper hB
      hJt hp₀ hv hp hpp₀ hw hwv hdwv hε] with k hkδ hk
  have hξ : ContDiff ℝ 2 (w k - v) :=
    (contDiff_of_mem_floerCylinderSet (hw k)).sub (contDiff_of_mem_floerCylinderSet hv)
  have hper (s t : ℝ) : (w k - v) (s, t + 1) = (w k - v) (s, t) := by
    simp only [Pi.sub_apply, periodic_of_mem_floerCylinderSet (hw k),
      periodic_of_mem_floerCylinderSet hv]
  -- The difference is an element of `W^{1,2}`.
  have hj : MemLp (jet (w k - v)) 2 stripMeasure := hjet (p k) (hp k) (w k) (hw k)
    (fun z ↦ by rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]; exact (hkδ z).le)
    (integrableOn_norm_sub_sq_of_mem_floerCylinderSet (J := fun c : O ↦ J c)
      (Ks := fun c : O ↦ Ks c) (Kt := fun c : O ↦ Kt c) (i := ⟨p k, hp k⟩) (j := ⟨p₀, hp₀⟩)
      (fun c ↦ hcyl c c.property) (fun c ↦ hKt.contDiff_slice c.property)
      (fun c ↦ hJ.contDiff_slice c.property) (fun c ↦ hJper c c.property) hB
      (fun c ↦ hJt c c.property) hLm hLp hxm hndm hxp hndp (hw k) hv (hwm k) (hwp k) hvm hvp)
  set x : H1 V := ⟨hj.toLp _, toLp_jet_mem_W1p ENNReal.ofNat_ne_top hξ hper hj⟩
  have hxz : ((x : Lp (V × V × V) 2 stripMeasure) : ℝ × ℝ → V × V × V) =ᵐ[stripMeasure]
      jet (w k - v) := hj.coeFn_toLp
  -- The extended operator is bounded below, so the pointwise bound makes `(ξ, p - p₀)` vanish.
  obtain ⟨hx, hpk⟩ := hker x (p k - p₀) (by
    filter_upwards [coeFn_floerCylinderExtendedOperator hM
        (memLp_floerParameterDeriv_of_isCylindricalNearEnds hO hcyl (hKs.of_le (by simp))
          (hKt.of_le (by simp)) (hJ.of_le (by simp)) hp₀
          (contDiff_of_mem_floerCylinderSet hv) 2) x (p k - p₀),
      hxz, ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z h₁ h₂ hz
    rw [h₁, h₂, floerJetCoeff_jet]
    exact hk z hz)
  refine ⟨sub_eq_zero.1 hpk, sub_eq_zero.1 (eq_zero_of_ae_eq_zero hξ.continuous hper ?_)⟩
  rw [hx] at hxz
  filter_upwards [hxz.symm.trans (Lp.coeFn_zero (V × V × V) 2 stripMeasure)] with z hz
  rw [jet_apply] at hz
  exact congrArg Prod.fst hz

end Isolation

section Finite

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  {Ks Kt : P → ℝ × ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ}
  {R : ℝ} {u₀ : ℝ × ℝ → F} {B : Set F} {E : ℝ} {O C : Set P} {km kp : ℝ≥0} {xm xp : ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

/-- **Rigid continuation cylinders in a family of data are finite in number.** Let `F` be a
finite-dimensional complex inner product space with the symplectic form `ω = Im ⟪·, ·⟫`, and let `O`
be an open set of parameters in a finite-dimensional space `P`. Let the Floer data
`(J_p, K_{s,p}, K_{t,p})` be smooth in `(p, z, x)` for `p ∈ O`, of period one in `t` and cylindrical
near the ends, with end data `(J₋, H₋)` and `(J₊, H₊)` and radius independent of `p`, and with `J_p`
compatible with `ω`. Let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let
the one-periodic orbits of `H₋` and `H₊` in the compact set `B` be nondegenerate.

Let `C ⊆ O` be compact, and suppose that the family is regular: the extended operator
(`TauCeti.SymplecticForm.floerCylinderExtendedOperator`) at every Floer cylinder in `B` of energy at
most `E` for the data at a parameter in `C` is surjective (`hreg`), and so is the linearized
operator of every nonstationary connecting trajectory in `B` for `(H₋, J₋)` (`hregm`) and for
`(H₊, J₊)` (`hregp`).

Let `x₋` and `x₊` be orbits of `H₋` and `H₊` with `CZ(x₊) - CZ(x₋) + dim P = 0`. Then there are only
finitely many pairs `(p, u)` of a parameter `p ∈ C` and a Floer cylinder `u` in `B` for the data at
`p`, of energy at most `E`, from `x₋` to `x₊`. The hypotheses `hHm` and `hHp` follow from the
smoothness of the data if `O` is nonempty; they are there because the Conley–Zehnder indices in the
statement refer to them. -/
theorem finite_setOf_mem_floerCylinderSet_family_of_orbitConleyZehnderIndex_sub_add_finrank_eq_zero
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
    (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (Ks p) (Kt p) Jm Jp Hm Hp R u₀)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Ks)) ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry Kt)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
    (hKsper : ∀ p ∈ O, ∀ s t, Ks p (s, t + 1) = Ks p (s, t))
    (hKtper : ∀ p ∈ O, ∀ s t, Kt p (s, t + 1) = Kt p (s, t))
    (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
    (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHp : ContDiff ℝ 2 (uncurry Hp)) (hB : IsCompact B)
    (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x))
    (hLm : LipschitzWith km (ω.timeDependentHamiltonianSuspension Hm))
    (hLp : LipschitzWith kp (ω.timeDependentHamiltonianSuspension Hp))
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
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex hHm
          (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) +
      Module.finrank ℝ P = 0) :
    {q : P × (ℝ × ℝ → F) | q.1 ∈ C ∧
      q.2 ∈ ω.floerCylinderSet (J q.1) (Ks q.1) (Kt q.1) B E ∧
      Tendsto (fun s ↦ q.2 (s, 0)) atBot (𝓝 (xm 0)) ∧
      Tendsto (fun s ↦ q.2 (s, 0)) atTop (𝓝 (xp 0))}.Finite := by
  rw [← image_id {q : P × (ℝ × ℝ → F) | _}]
  refine finite_image_of_forall_exists_strictMono_eventually_eq fun f hf ↦ ?_
  -- A subsequence of any sequence of such pairs converges.
  obtain ⟨φ, hφ, p₀, hp₀, hpp₀, v, hv, hlim, hdlim⟩ :=
    exists_subseq_tendstoLocallyUniformly_floerCylinderSet_family hO hKs hKt hJ hKsper hKtper hB
      (fun p hp z x ↦ (hJc p hp z x).tames) hC hCO (fun n ↦ (hf n).1) fun n ↦ (hf n).2.1
  have hO₀ := hCO hp₀
  have hKs' (c : O) : ContDiff ℝ (⊤ : ℕ∞) (uncurry (Ks c)) := hKs.contDiff_slice c.property
  have hKt' (c : O) : ContDiff ℝ (⊤ : ℕ∞) (uncurry (Kt c)) := hKt.contDiff_slice c.property
  have hJ' (c : O) : ContDiff ℝ (⊤ : ℕ∞) fun q : (ℝ × ℝ) × F ↦
      (J c q.1 q.2).toLinearMap.toContinuousLinearMap :=
    hJ.contDiff_slice c.property
  let c (n : ℕ) : O := ⟨(f (φ n)).1, hCO (hf (φ n)).1⟩
  let c₀ : O := ⟨p₀, hO₀⟩
  have hw (n : ℕ) : (f (φ n)).2 ∈ ω.floerCylinderSet (J (c n)) (Ks (c n)) (Kt (c n)) B E :=
    (hf (φ n)).2.1
  obtain ⟨hwm, hwp, ym, yp, ⟨hymper, hym, hymB, hvm, -, hcm⟩, ⟨hypper, hyp, hypB, hvp, -, hcp⟩,
      hends⟩ := exists_ends_of_tendstoLocallyUniformly_of_mem_floerCylinderSet (c := c) (c₀ := c₀)
    (fun c ↦ hcyl c c.property) hKs' hKt' hJ' (fun c ↦ hKsper c c.property)
    (fun c ↦ hKtper c c.property) (fun c ↦ hJper c c.property) hB
    (fun c z x _ ↦ (hJc c c.property z x).tames) hLm hLp hndm hndp hxm hxp hw hv hlim hdlim
    (fun n ↦ (hf (φ n)).2.2.1) fun n ↦ (hf (φ n)).2.2.2
  -- The limit is regular, so no trajectory breaks off, and the extended operator is bijective.
  have hsurj := hreg p₀ hp₀ v hv
  obtain ⟨rfl, rfl, hinj⟩ := eq_and_eq_and_injective_coprod_of_reflTransGen hω (hcyl p₀ hO₀)
    (hKs' c₀) (hKt' c₀) (hJ' c₀) (hKsper p₀ hO₀) (hKtper p₀ hO₀) (hJper p₀ hO₀) hHm hHp hB
    (hJc p₀ hO₀) hLm hLp hndm hndp hregm hregp hxm hxp hym hyp hv hvm hvp hcm hcp
    (floerCylinderExtendedOperator_def ω J Ks Kt p₀ v ▸ hsurj) hindex
  rw [← floerCylinderExtendedOperator_def] at hinj
  -- So no energy is lost at the ends, and the limit is isolated.
  obtain ⟨-, -, hunif⟩ := hends rfl rfl
  exact ⟨φ, hφ, (p₀, v), (eventually_eq_and_eq_of_injective_floerCylinderExtendedOperator hO hcyl
    hKs hKt hJ hKsper hKtper hJper hB (fun p hp z x _ ↦ hJc p hp z x) hLm hLp hxm
    (hndm ym hymper hxm hymB) hxp (hndp yp hypper hxp hypB) hO₀ hv hvm hvp hinj
    (by rw [hsurj.range_eq]; exact isClosed_univ) (fun n ↦ (c n).property) hpp₀ hw hwm hwp hunif
    hdlim).mono fun _ h ↦ Prod.ext h.1 h.2⟩

end Finite

end TauCeti.SymplecticForm
