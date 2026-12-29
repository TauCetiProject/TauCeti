/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Parameter
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Fredholm.Parametric
import TauCeti.Data.Set.Infinite
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Chain
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Quadratic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Parameter
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Rigid Floer pairs of pants in families of data are finite in number

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let the
perturbation `K_p` and the compatible almost complex structures `J_p(z, x)` depend smoothly on a
parameter `p` in a finite-dimensional space `P`, with cylindrical data on the ends that do not
depend on `p`. For `P = ℝ` this is a homotopy between two choices of data for the pair-of-pants
product. The solutions of the family are the pairs `(p, u)` of a parameter and a solution `u` of the
Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p`, and the linearization at such a pair is the
extended operator

`(ξ, μ) ↦ D_{p,u} ξ + ∂_p(Floer operator)(u) μ : W^{1,2}_0(S) × P → L²(S)`,

of index `∑ r, CZ(x_r) - dim_ℂ F + dim P` for a solution with ends `x_r`. Let this index be zero and
let the data be regular: the extended operators at all solutions of the family over a compact set
`C` of parameters are onto, and so are the operators of the nonstationary connecting trajectories of
the end data. This file proves that there are only finitely many solutions `(p, u)` with `p ∈ C`,
with ends `x_r`, values in a compact set and bounded energy. For `P = ℝ` they lie at finitely many
parameters, at which `D_{p,u}` has index `-1` and is not onto, and they are the solutions counted by
the chain homotopy between the products for the two choices of data.

* **Compactness.** A sequence of solutions `(p_n, u_n)` has a subsequence with `p_n → p₀ ∈ C` and
  `u_n → v` in `C¹`, locally uniformly on `S`, for a solution `v` at `p₀` with ends `y_r`
  (`exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants_family`, in the namespace
  `TauCeti.SymplecticForm`). At every end, `y_r` and `x_r` are joined by a finite chain of
  nonstationary connecting trajectories, each of which raises the Conley–Zehnder index by at least
  one.
* **Index.** The extended operator at `(p₀, v)` is onto, so its index
  `∑ r, CZ(y_r) - dim_ℂ F + dim P` is at least `0`, and no chain has a member: `y = x`. Then the
  extended operator is bijective.
* **Isolation.** On the compact core the difference `(ξ, p_n - p₀)`, for `ξ = u_n - v`, solves the
  linearized equation of the family up to a small error, and on the ends, where the data do not
  depend on the parameter, `D_{p₀,v} ξ` is quadratically small. As the extended operator is bounded
  below, `(p_n, u_n) = (p₀, v)` for large `n`.

The finiteness for a single datum, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Rigid.Index`, is the case `P = 0`.

## Main definitions

* `TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`: the extended operator of a family of
  data on the pair of pants.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `eventually_eq_and_eqOn_of_injective_floerPairOfPantsExtendedOperator`: a solution whose extended
  operator is injective with closed range is isolated among the pairs of a parameter and a solution.
* `finite_image_domRestrict_floerPairsOfPants_family_of_orbitConleyZehnderIndex_add_finrank_eq`:
  finiteness of the regular solutions of index zero of the family.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the independence of the operations of the data on the surface.
* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Section 3.1, on regular homotopies and the parametrized moduli spaces.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

section Isolation

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Puncture → ℝ → V → AlmostComplexStructure V} {B : Set V} {O : Set P}

/-- **The extended operator of a family of data on the pair of pants.** For perturbations `K_p` and
almost complex structures `J_p(z, x)` on `S = ℂ ∖ {0, 1}` that depend on a parameter `p ∈ P`, it is
the linearization at `(p, u)` of the Floer equation in the pair of a parameter and a map,
`(ξ, μ) ↦ D_{p,u} ξ + S μ : W^{1,2}_0(S) × P → L²(S)`, for the cylindrical weight on `S`. Here
`D_{p,u}` is the linearized Floer operator of the data at `p`
(`TauCeti.SymplecticForm.floerConformalSobolevOperator`) and `S μ` is the derivative of the Floer
operator along `u` in the direction `μ` of the parameter
(`TauCeti.SymplecticForm.floerParameterOperator`). -/
noncomputable def floerPairOfPantsExtendedOperator (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) : H1 V thricePuncturedSphereReal cylindricalWeight × P →L[ℝ]
      Lp V 2 (volume.restrict thricePuncturedSphereReal) :=
  (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u).coprod
    (ω.floerParameterOperator thricePuncturedSphereReal
      (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p)

/-- The extended operator is the coproduct of the linearized operator and the parameter
derivative. -/
theorem floerPairOfPantsExtendedOperator_def (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) : ω.floerPairOfPantsExtendedOperator K J p u =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u).coprod
      (ω.floerParameterOperator thricePuncturedSphereReal
        (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p) :=
  (rfl)

/-- The extended operator sends `(ξ, μ)` to `D_{p,u} ξ + S μ`. -/
@[simp]
theorem floerPairOfPantsExtendedOperator_apply (ω : SymplecticForm V)
    (K : P → ℂ → V → ℂ →L[ℝ] ℝ) (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (p : P)
    (u : ℝ × ℝ → V) (x : H1 V thricePuncturedSphereReal cylindricalWeight × P) :
    ω.floerPairOfPantsExtendedOperator K J p u x =
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u x.1 +
        ω.floerParameterOperator thricePuncturedSphereReal
          (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p x.2 :=
  (rfl)

/-- The extended operator of a constant family of data is the linearized operator of the datum,
applied to the first component. -/
@[simp]
theorem floerPairOfPantsExtendedOperator_const (ω : SymplecticForm V) (K : ℂ → V → ℂ →L[ℝ] ℝ)
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (p : P) (u : ℝ × ℝ → V) :
    ω.floerPairOfPantsExtendedOperator (fun _ ↦ K) (fun _ ↦ J) p u =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).comp
          (ContinuousLinearMap.fst ℝ _ P) := by
  rw [floerPairOfPantsExtendedOperator_def, coprod_floerParameterOperator_const]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The slice of `O × S` at a parameter `p ∈ O` contains `S`. -/
private theorem mapsTo_prodMk {p : P} (hp : p ∈ O) : MapsTo (Prod.mk p) thricePuncturedSphereReal
    (O ×ˢ thricePuncturedSphereReal) :=
  fun _ ↦ mk_mem_prod hp

omit [FiniteDimensional ℝ V] in
/-- A smooth family of data is smooth in all variables at every point over `O × S`. -/
private theorem contDiffAt_family {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hO : IsOpen O) {f : (P × (ℝ × ℝ)) × V → W}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ)) {p : P}
    (hp : p ∈ O) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : V) {n : ℕ} :
    ContDiffAt ℝ n f ((p, z), x) :=
  (hf.contDiffAt (((hO.prod isOpen_thricePuncturedSphereReal).prod isOpen_univ).mem_nhds
    ⟨⟨hp, hz⟩, mem_univ x⟩)).of_le (mod_cast le_top)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ V] in
/-- Off the compact core the data do not depend on the parameter. -/
private theorem data_eq_of_notMem_truncation
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {p p' : P} (hp : p ∈ O) (hp' : p' ∈ O) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzT : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)) :
    J p z = J p' z ∧
      K p (Complex.equivRealProdCLM.symm z) = K p' (Complex.equivRealProdCLM.symm z) := by
  obtain ⟨r, hr⟩ := exists_lt_fst_positiveEndCoord_of_notMem_truncation hz hzT
  refine ⟨?_, (eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH p hp r)
    hr.le).trans (eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH p' hp' r)
      hr.le).symm⟩
  have hζ : T₀ ≤ (positiveEndCoord r z).1 := (le_max_left _ _).trans hr.le
  have hzζ := positiveEndChart_positiveEndCoord r
    (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)
  rw [← hzζ, hJeq p hp r _ hζ, hJeq p' hp' r _ hζ]

/-- Off the compact core the parameter derivative of the family vanishes, since there the data do
not depend on the parameter. -/
private theorem floerParameterDeriv_eq_zero_of_notMem_truncation (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {p₀ : P} (hp₀ : p₀ ∈ O) (u : ℝ × ℝ → V) {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hzT : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)) :
    ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u p₀ z = 0 :=
  ω.floerParameterDeriv_eq_zero u (Filter.mem_of_superset (hO.mem_nhds hp₀) fun q hq ↦ by
    obtain ⟨hJq, hKq⟩ := data_eq_of_notMem_truncation hKH hJeq hq hp₀ hz hzT
    exact ⟨by simp only [hJq], by simp only [hKq], by simp only [hKq]⟩)

/-- **The linearized equation of the family, globally on `S`.** Let `w_k` be Floer pairs of pants at
parameters `p_k → p₀` that converge to a Floer pair of pants `v` at `p₀` uniformly on `S`, with
derivatives converging locally uniformly, and let `v` have bounded derivative in the cylindrical
metric. Then for every `ε > 0` the pairs `(w_k - v, p_k - p₀)` eventually solve the linearized
equation on `S` up to an error of `ε` times the norm of the jet of `w_k - v`, plus `ε ‖p_k - p₀‖` on
the compact core. -/
private theorem forall_pos_eventually_norm_floerLinearization_add_le (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {p₀ : P} (hp₀ : p₀ ∈ O) {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E a) {C : ℝ}
    (hC : ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C)
    {ι : Type*} {l : Filter ι} {p : ι → P} (hp : ∀ k, p k ∈ O) (hpp₀ : Tendsto p l (𝓝 p₀))
    {w : ι → ℝ × ℝ → V} (hw : ∀ k, w k ∈ ω.floerPairsOfPants (K (p k)) (J (p k)) H B E a)
    (hwv : TendstoUniformlyOn w v l thricePuncturedSphereReal)
    (hdwv : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l
      thricePuncturedSphereReal) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ z ∈ thricePuncturedSphereReal,
      ‖ω.floerLinearization (fun z y ↦ (J p₀ z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p₀ (Complex.equivRealProdCLM.symm z) x Complex.I) v (w k - v) z +
        ω.floerParameterDeriv (fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
          (fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) v p₀ z (p k - p₀)‖ ≤
        ε * (‖jet cylindricalWeight (w k - v) z‖ +
          (Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)).indicator
            (fun _ ↦ ‖p k - p₀‖) z) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hL₀ := isCompact_preimage_truncation (max T₀ 2)
  have hcore := preimage_truncation_subset_thricePuncturedSphereReal (max T₀ 2)
  have hKs' {q : P} (hq : q ∈ O) := hKs.comp_prodMap_prodMk_right (mapsTo_prodMk hq)
  have hKt' {q : P} (hq : q ∈ O) := hKt.comp_prodMap_prodMk_right (mapsTo_prodMk hq)
  have hJ' {q : P} (hq : q ∈ O) := hJ.comp_prodMap_prodMk_right (mapsTo_prodMk hq)
  have hF {p : P} {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPairsOfPants (K p) (J p) H B E a) (z : ℝ × ℝ)
      (hz : z ∈ thricePuncturedSphereReal) := (ω.floerOperator_eq_zero_iff (J p) _ _ f z).2
    (isComplexLinearMap_of_mem_floerPairsOfPants hf hz)
  -- On the core the difference solves the linearized equation of the family up to a small error.
  obtain ⟨δ₁, hδ₁, h₁⟩ :=
    ω.exists_pos_forall_mem_norm_floerLinearization_add_floerParameterDeriv_le (p := p₀) (u := v)
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (Ks := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
      isWeight_cylindricalWeight hL₀ hcore
      (fun z hz ↦ contDiffAt_family hO hJ hp₀ (hcore hz) _)
      (fun z hz ↦ contDiffAt_family hO hKs hp₀ (hcore hz) _)
      (fun z hz ↦ contDiffAt_family hO hKt hp₀ (hcore hz) _)
      (contDiffOn_one_of_mem_floerPairsOfPants hv) (fun z hz ↦ hF hv z (hcore hz)) hε
  -- On the ends the data do not depend on the parameter, and the error is quadratic.
  obtain ⟨δ₂, hδ₂, A, h₂⟩ := exists_pos_forall_notMem_truncation_norm_floerLinearization_le
    (K := fun c : O ↦ K c) (J := fun c : O ↦ J c) (fun c ↦ hKH c c.property) hH hB
    (fun c ↦ hJeq c c.property) (c₀ := ⟨p₀, hp₀⟩) ((hKs' hp₀).of_le (hle (n := 3)))
    ((hKt' hp₀).of_le (hle (n := 3))) ((hJ' hp₀).of_le (hle (n := 2))) hv hC
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hwv (min δ₁ (min δ₂ (ε / (|A| + 1))))
      (by positivity), Metric.tendsto_nhds.1 hpp₀ δ₁ hδ₁,
    Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact
      isOpen_thricePuncturedSphereReal).1 hdwv _ hcore hL₀) δ₁ hδ₁] with k hk hpk hdk z hz
  have hξ : ‖(w k - v) z‖ ≤ min δ₁ (min δ₂ (ε / (|A| + 1))) := by
    rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact (hk z hz).le
  have hdw := differentiableAt_of_mem_floerPairsOfPants (hw k) hz
  by_cases hzT : z ∈ Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)
  · rw [indicator_of_mem hzT]
    refine h₁ (p k) (by rw [← dist_eq_norm]; exact hpk.le) (w k) z hzT hdw (hF (hw k) z hz)
      (hξ.trans (min_le_left _ _)) ?_
    rw [fderiv_sub hdw (differentiableAt_of_mem_floerPairsOfPants hv hz), ← dist_eq_norm, dist_comm]
    exact (hdk z hzT).le
  · rw [floerParameterDeriv_eq_zero_of_notMem_truncation hO hKH hJeq hp₀ v hz hzT, zero_apply,
      add_zero, indicator_of_notMem hzT, add_zero]
    refine (h₂ ⟨p k, hp k⟩ E a (w k) (hw k) z hz hzT
      (hξ.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans ?_
    have hA : A * ‖(w k - v) z‖ ≤ ε := by
      have h := hξ.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith [le_abs_self A, norm_nonneg ((w k - v) z)]
    gcongr

/-- **Regular rigid solutions of a family are isolated.** Let `O` be an open set of parameters in a
Banach space `P`. For every `p ∈ O` let `K_p` be equal to `H_q(t) dt` beyond `T₀` on each end `q`,
for `1`-periodic Hamiltonians `H_q` independent of `p`, and let the structures `J_p(z, x)`, beyond
`T₀` and read in the positive end chart `φ'_r` of every end, be `J_r(t, x)`, independent of `p` and
tamed by `ω` for `x` in the compact set `B`. Let the perturbation and `J_p(z, x)` be smooth in
`(p, z, x)` on `O × S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that the suspended Hamiltonian vector
field of every end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is globally
Lipschitz, so that its evolution is defined, and that every `1`-periodic orbit in `B` of every
`H'_r` is nondegenerate.

Let `v` be a Floer pair of pants in `B` for the data at `p₀ ∈ O`, with energy at most `E` and with
actions tending to `a_r` along every end `r`, whose extended operator is injective with closed
range. If `w_k` are Floer pairs of pants for the data at `p_k → p₀`, with the same bounds and the
same actions `a_r`, that converge to `v` in `C¹`, locally uniformly on `S`, then `p_k = p₀` and
`w_k = v` on `S` for all large `k`. -/
theorem eventually_eq_and_eqOn_of_injective_floerPairOfPantsExtendedOperator
    [CompleteSpace P] (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × V ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {p₀ : P} (hp₀ : p₀ ∈ O) {v : ℝ × ℝ → V}
    (hv : v ∈ ω.floerPairsOfPants (K p₀) (J p₀) H B E a)
    (hinj : Injective (ω.floerPairOfPantsExtendedOperator K J p₀ v))
    (hclosed : IsClosed (range (ω.floerPairOfPantsExtendedOperator K J p₀ v)))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {p : ι → P} (hp : ∀ k, p k ∈ O)
    (hpp₀ : Tendsto p l (𝓝 p₀)) {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerPairsOfPants (K (p k)) (J (p k)) H B E a)
    (hwv : TendstoLocallyUniformlyOn w v l thricePuncturedSphereReal)
    (hdwv : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l
      thricePuncturedSphereReal) :
    ∀ᶠ k in l, p k = p₀ ∧ EqOn (w k) v thricePuncturedSphereReal := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hL₀ := isCompact_preimage_truncation (max T₀ 2)
  have hcore := preimage_truncation_subset_thricePuncturedSphereReal (max T₀ 2)
  have hKs' {q : P} (hq : q ∈ O) := hKs.comp_prodMap_prodMk_right (mapsTo_prodMk hq)
  have hKt' {q : P} (hq : q ∈ O) := hKt.comp_prodMap_prodMk_right (mapsTo_prodMk hq)
  have hJ' {q : P} (hq : q ∈ O) := hJ.comp_prodMap_prodMk_right (mapsTo_prodMk hq)
  have hs {q : P} (hq : q ∈ O) {f : ℝ × ℝ → V}
      (hf : f ∈ ω.floerPairsOfPants (K q) (J q) H B E a) :=
    (contDiffOn_of_mem_floerPairsOfPants ((hKs' hq).of_le (by simp))
      ((hKt' hq).of_le (by simp)) (hJ' hq) hf).of_le (hle (n := 2))
  -- No energy is lost at the ends, so `w_k → v` in `W^{1,r}` for all `r < ∞`.
  have hsob (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ∞) :=
    exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants
      (K := fun c : O ↦ K c) (J := fun c : O ↦ J c) (fun c ↦ hKH c c.property) hH hB hJet
      (fun c ↦ hJeq c c.property) hL hnd (fun c ↦ hKs' c.property)
      (fun c ↦ hKt' c.property) (fun c ↦ hJ' c.property)
      (c₀ := ⟨p₀, hp₀⟩) hv (c := fun k ↦ ⟨p k, hp k⟩) hw hwv hdwv r hr
  obtain ⟨⟨C, hC⟩, hjet, -⟩ := hsob 2 ENNReal.ofNat_ne_top
  -- Convergence in `W^{1,3}` is uniform convergence, by Morrey's estimate.
  have : Fact ((1 : ℝ≥0∞) ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hunif : TendstoUniformlyOn w v l thricePuncturedSphereReal :=
    hasBoundedGeometry_cylindricalWeight.tendstoUniformlyOn_of_tendsto_eLpNorm_orthonormalJet_sub
      (p := 3) (by norm_num)
      (.of_forall fun k ↦ ((hs (hp k) (hw k)).sub (hs hp₀ hv)).of_le one_le_two)
      (hsob ((3 : ℝ≥0) : ℝ≥0∞) ENNReal.coe_ne_top).2.2
  rw [floerPairOfPantsExtendedOperator_def] at hinj hclosed
  refine ω.eventually_eq_and_eqOn_of_injective_floerConformalSobolevOperator_coprod
    isWeight_cylindricalWeight
    (fun _ ↦ toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal ENNReal.ofNat_ne_top) (hs hp₀ hv)
    (memLp_floerConformalJetCoeff_of_mem_floerPairsOfPants (hKH p₀ hp₀) hH hB hJet (hJeq p₀ hp₀)
      hL hnd (hKs' hp₀) (hKt' hp₀) (hJ' hp₀) hv)
    (ω.memLp_floerParameterDeriv
      (J := fun p z y ↦ (J p z y).toLinearMap.toContinuousLinearMap)
      (Ks := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
      isOpen_thricePuncturedSphereReal hL₀ hcore
      (fun z hz ↦ contDiffAt_family hO hJ hp₀ (hcore hz) _)
      (fun z hz ↦ contDiffAt_family hO hKs hp₀ (hcore hz) _)
      (fun z hz ↦ contDiffAt_family hO hKt hp₀ (hcore hz) _)
      (contDiffOn_one_of_mem_floerPairsOfPants hv)
      (fun z hz hzT ↦ floerParameterDeriv_eq_zero_of_notMem_truncation hO hKH hJeq hp₀ v hz hzT) 2)
    hinj hclosed (fun k ↦ hs (hp k) (hw k)) hjet hL₀.measurableSet hL₀.measure_lt_top.ne
    fun ε hε ↦ forall_pos_eventually_norm_floerLinearization_add_le hO hKH hH hB hJeq hKs hKt hJ
      hp₀ hv hC hp hpp₀ hw hunif hdwv hε

end Isolation

section Finite

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : P → ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F}
  {Je : Puncture → ℝ → F → AlmostComplexStructure F} {B : Set F} {O : Set P}

attribute [local instance] InnerProductSpace.complexToReal

/-- **No end has broken if the total index has not dropped.** If at every end `r` the orbit `y_r` is
`x_r` or has Conley–Zehnder index lower by at least one, and the sum of the indices of the `y_r` is
at least that of the `x_r`, then `y = x`. -/
private theorem eq_of_forall_eq_or_orbitConleyZehnderIndex_add_one_le {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))) {x y : Puncture → ℝ → F}
    (hx : ∀ r, Continuous (x r)) (hy : ∀ r, Continuous (y r))
    (h : ∀ r, y r = x r ∨ ω.orbitConleyZehnderIndex (hH r) (hy r) + 1 ≤
      ω.orbitConleyZehnderIndex (hH r) (hx r))
    (hsum : ∑ r, ω.orbitConleyZehnderIndex (hH r) (hx r) ≤
      ∑ r, ω.orbitConleyZehnderIndex (hH r) (hy r)) : y = x := by
  by_contra hne
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
  exact hsum.not_gt (Finset.sum_lt_sum
    (fun r _ ↦ (h r).elim (fun h ↦ by simp only [h, le_refl]) (lt_add_one _).le.trans)
    ⟨r, Finset.mem_univ r, (lt_add_one _).trans_le ((h r).resolve_left hr)⟩)

/-- **Neither breaking nor kernel for a surjective stabilization of index zero.** Let `D` be
Fredholm of index `∑ r, CZ(y_r) - m`, let its extension by a finite-dimensional space `P` be onto,
and let `∑ r, CZ(x_r) + dim P = m`. If at every end `r` the orbit `y_r` is `x_r` or has index lower
by at least one, then `y = x` and the extension is injective. -/
private theorem eq_and_injective_coprod_of_surjective {H : Puncture → ℝ → F → ℝ}
    (hH : ∀ r, ContDiff ℝ 2 (uncurry (H r))) {x y : Puncture → ℝ → F}
    (hx : ∀ r, Continuous (x r)) (hy : ∀ r, Continuous (y r))
    (h : ∀ r, y r = x r ∨ ω.orbitConleyZehnderIndex (hH r) (hy r) + 1 ≤
      ω.orbitConleyZehnderIndex (hH r) (hx r))
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : E →L[ℝ] G} (hD : D.IsFredholm) {S : P →L[ℝ] G} (hsurj : Surjective (D.coprod S)) {m : ℕ}
    (hind : (D.index : ℝ) = ∑ r, ω.orbitConleyZehnderIndex (hH r) (hy r) - m)
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (hH r) (hx r) + Module.finrank ℝ P = m) :
    y = x ∧ Injective (D.coprod S) := by
  have := hD.finite_ker
  have := hD.finite_coker
  have hi := ContinuousLinearMap.finrank_ker_coprod_eq_index_add_of_surjective D S hsurj
  have hi' : ((Module.finrank ℝ (D.coprod S).ker : ℤ) : ℝ) = D.index + Module.finrank ℝ P := by
    exact_mod_cast hi
  have hnn : (0 : ℝ) ≤ ((Module.finrank ℝ (D.coprod S).ker : ℤ) : ℝ) := by positivity
  obtain rfl : y = x :=
    eq_of_forall_eq_or_orbitConleyZehnderIndex_add_one_le hH hx hy h (by linarith)
  have h0 : ((Module.finrank ℝ (D.coprod S).ker : ℤ) : ℝ) = 0 := by linarith
  have := ContinuousLinearMap.finiteDimensional_ker_coprod D S
  refine ⟨rfl, LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 ?_)⟩
  exact_mod_cast h0

/-- **Rigid Floer pairs of pants in a family of data are finite in number.** Let `F` be a complex
inner product space with the symplectic form `ω = Im ⟪·, ·⟫`, and let `O` be an open set of
parameters in a finite-dimensional space `P`. For every `p ∈ O` let `K_p` be equal to `H_q(t) dt`
beyond `T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q` independent of `p`, and let the
structures `J_p(z, x)`, beyond `T₀` and read in the positive end chart `φ'_r` of every end, be
`J_r(t, x)`, independent of `p`. Let the perturbation and `J_p(z, x)` be smooth in `(p, z, x)` on
`O × S × F`, for `S = ℂ ∖ {0, 1}`, with `J_p(z, x)` compatible with `ω`. Suppose that the suspended
Hamiltonian vector field of every end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is
globally Lipschitz, and that every `1`-periodic orbit in the compact set `B` of every `H'_r` is
nondegenerate.

Let `C ⊆ O` be compact, and suppose that the family is regular: the extended operator
(`TauCeti.SymplecticForm.floerPairOfPantsExtendedOperator`) at every Floer pair of pants in `B` of
energy at most `E` for the data at a parameter in `C` is surjective (`hreg`), and so is the
linearized operator of every nonstationary connecting trajectory in `B` for `(H'_r, J_r)`, for every
end `r` (`hregEnd`).

Let `x_r` be orbits of the `H'_r` with `∑ r, CZ(x_r) + dim P = dim_ℂ F`. Then there are only
finitely many pairs `(p, u)` of a parameter `p ∈ C` and a Floer pair of pants `u` in `B` for the
data at `p`, of energy at most `E`, whose loops along every end `r` converge uniformly to `x_r`. The
maps are counted by their restrictions to `S`. The hypothesis `hHs` follows from the smoothness of
the perturbation if `O` is nonempty; it is there because the Conley–Zehnder indices in the statement
refer to it. -/
theorem finite_image_domRestrict_floerPairsOfPants_family_of_orbitConleyZehnderIndex_add_finrank_eq
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O)
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ p ∈ O, ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J p (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
      (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hJc : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J p z x)) {C : Set P}
    (hC : IsCompact C) (hCO : C ⊆ O) {E : ℝ}
    (hreg : ∀ p ∈ C, ∀ b, ∀ u ∈ ω.floerPairsOfPants (K p) (J p) H B E b,
      Surjective (ω.floerPairOfPantsExtendedOperator K J p u))
    (hregEnd : ∀ r y₀ y₁ v, ω.IsConnectingTrajectory (positiveEndHamiltonian H r) (Je r) B y₀ y₁ v →
      (∃ s t, v (s, t) ≠ v (0, t)) →
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (Je r w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H r w.2) v))
    {x : Puncture → ℝ → F}
    (hx : ∀ r t, HasDerivAt (x r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (x r t)) t)
    (hindex : ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
      (continuous_iff_continuousAt.2 fun t ↦ (hx r t).continuousAt) + Module.finrank ℝ P =
        Module.finrank ℂ F) :
    (Prod.map id thricePuncturedSphereReal.domRestrict ''
      {q : P × (ℝ × ℝ → F) | q.1 ∈ C ∧ q.2 ∈ ω.floerPairsOfPants (K q.1) (J q.1) H B E
          (fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (x r)) ∧
        ∀ r, TendstoUniformly (fun s t ↦ (q.2 ∘ positiveEndChart r) (s, t)) (x r)
          atTop}).Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  -- A sequence of them has a subsequence converging to one of them, which is isolated.
  refine finite_image_of_forall_exists_strictMono_eventually_eq fun w hw ↦ ?_
  obtain ⟨φ, b, hφ, -, p₀, hp₀, hpp₀, v, hv, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants_family hO hKH hH hB hJeq hL
      hnd hKs hKt hJ (fun p hp z hz x ↦ (hJc p hp z hz x).tames) hC hCO (le_max_right E 0)
      (fun n ↦ (hw n).1) fun n ↦ floerPairsOfPants_max_zero.superset (hw n).2.1
  rw [floerPairsOfPants_max_zero] at hv
  have hO₀ := hCO hp₀
  have hKs' {q : P} (hq : q ∈ O) := hKs.comp_prodMap_prodMk_right (mapsTo_prodMk hq)
  have hKt' {q : P} (hq : q ∈ O) := hKt.comp_prodMap_prodMk_right (mapsTo_prodMk hq)
  have hJ' {q : P} (hq : q ∈ O) := hJ.comp_prodMap_prodMk_right (mapsTo_prodMk hq)
  have hJec (r : Puncture) (t : ℝ) (x : F) := forall_apply_of_forall_positiveEndChart_eq
    (B := univ) ω.Compatible (fun z hz x _ ↦ hJc p₀ hO₀ z hz x) (hJeq p₀ hO₀ r) t x (mem_univ x)
  have hJet (r : Puncture) (t : ℝ) (x : F) (_ : x ∈ B) : ω.Tames (Je r t x) := (hJec r t x).tames
  choose y _ hy _ hvy hA using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH p₀ hO₀ r) (hH r)
      hB (hJet r) (hJeq p₀ hO₀ r) (hL r) (hnd r) (hKs' hO₀) (hKt' hO₀) (hJ' hO₀) hv).1
  -- At every end, the limit has the prescribed orbit or an orbit of smaller index.
  have hbreak (r : Puncture) := eq_or_orbitConleyZehnderIndex_add_one_le_of_reflTransGen hω
    ((contDiff_uncurry_positiveEndHamiltonian (contDiff_uncurry_of_forall_eq_smul_endAngularForm
      (hKH p₀ hO₀ r) (hH r) (hKs' hO₀) (hKt' hO₀))).of_le (hle (n := 3)))
    (periodic_positiveEndHamiltonian (hH r))
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq ((hJ' hO₀).of_le (hle (n := 2)))
      (hJeq p₀ hO₀ r)) (periodic_of_forall_positiveEndChart_eq r (hJeq p₀ hO₀ r)) hB.isClosed
    (hJec r) (hL r) (hnd r) (hregEnd r) (hx r) (hy r)
    (reflTransGen_isActionIncreasingConnection_of_mem_floerPairsOfPants (K := fun c : O ↦ K c)
      (J := fun c ↦ J c) (fun c ↦ hKH c c.property r) (hH r) hB (hJet r)
      (fun c ↦ hJeq c c.property r) (hL r) (hnd r) (fun c ↦ hKs' c.property)
      (fun c ↦ hKt' c.property) (fun c ↦ hJ' c.property)
      (c := fun n ↦ ⟨(w (φ n)).1, hCO (hw _).1⟩) (fun n ↦ (hw (φ n)).2.1) (c₀ := ⟨p₀, hO₀⟩) hv hconv
      hdconv (fun n ↦ (hw (φ n)).2.2 r) (hvy r))
  obtain ⟨hfred, hind⟩ :=
    isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω
      (hKH p₀ hO₀) hH hHs hB (hJeq p₀ hO₀) hL hnd (hKs' hO₀) (hKt' hO₀) (hJ' hO₀) (hJc p₀ hO₀) hv
      hy hvy
  -- The limit is regular, so no end can have broken, and the extended operator is bijective.
  have hsurj := hreg p₀ hp₀ b v hv
  rw [floerPairOfPantsExtendedOperator_def] at hsurj
  obtain ⟨rfl, hinj⟩ := eq_and_injective_coprod_of_surjective _ _ _ hbreak hfred hsurj hind hindex
  obtain rfl : b = fun r ↦ ω.hamiltonianAction (positiveEndHamiltonian H r) (y r) :=
    funext fun r ↦ (hA r).symm
  -- So the limit is a rigid solution of the same kind, and it is isolated.
  rw [← floerPairOfPantsExtendedOperator_def] at hsurj hinj
  refine ⟨φ, hφ, (p₀, thricePuncturedSphereReal.domRestrict v),
    (eventually_eq_and_eqOn_of_injective_floerPairOfPantsExtendedOperator hO hKH hH hB
      hJet hJeq hL hnd hKs hKt hJ hO₀ hv hinj (by rw [hsurj.range_eq]; exact isClosed_univ)
      (fun n ↦ hCO (hw (φ n)).1) hpp₀ (fun n ↦ (hw (φ n)).2.1) hconv hdconv).mono fun _ h ↦
        Prod.ext h.1 (domRestrict_eq_domRestrict_iff.2 h.2)⟩

end Finite

end TauCeti.SymplecticForm
