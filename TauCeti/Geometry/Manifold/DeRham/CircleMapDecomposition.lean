/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.DeRham.IntegralLattice
public import TauCeti.Geometry.Manifold.Riemannian.CoulombGauge
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.DeRham.DegreeZero

/-!
# The decomposition of the group of smooth circle-valued maps

Let `M` be a path-connected σ-compact manifold whose first integral singular homology group
`H₁(M; ℤ)` is finitely generated, for instance a compact connected boundaryless manifold
(`TauCeti.addGroup_fg_singularHomology_of_isManifold`), and fix a base point `x₀ ∈ M`. The group
`C^∞(M, U(1))` of smooth circle-valued maps is the gauge group of a Hermitian line bundle on `M`.
This file proves that it splits as

`C^∞(M, U(1)) ≃ U(1) × ℤ^b × E₀`,   `u = c · ∏ⱼ uⱼ^(nⱼ) · exp (i f)`,

where `b = dim H¹_dR(M)`, `E₀` is the group of smooth real functions vanishing at `x₀`, and the
`uⱼ` are smooth circle-valued maps with `uⱼ(x₀) = 1` whose periods form the basis of
`Hom(H₁(M; ℤ), ℤ)` dual to the integral homology classes `c₁, …, c_b` of
`TauCeti.deRhamCohomology.integralHomologyClass`
(`TauCeti.circleMapEquiv`). The three components of `u` are its value `c = u(x₀)`, its periods
`nⱼ = (2πi)⁻¹ ∫_(cⱼ) dlog u`, and a based exponent `f`. The proof combines the two halves of the
period theory of `TauCeti.Geometry.Manifold.DeRham.LogDeriv` and
`TauCeti.Geometry.Manifold.DeRham.PrescribedPeriods`: a map with vanishing periods is `exp (i g)`
for a smooth real `g` (`TauCeti.circlePeriodHom_eq_one_iff`), and every integral homomorphism of
`H₁(M; ℤ)` is the period homomorphism of a map (`TauCeti.circlePeriodHom_surjective`). The
generators `uⱼ` are not unique: the decomposition holds for any family of based maps with these
periods, and `TauCeti.basedCircleGenerator` is one such family. On a closed connected oriented
Riemannian manifold they can be chosen with harmonic logarithmic derivatives, by the global
Coulomb gauge
(`TauCeti.exists_circlePeriodHom_eq_and_apply_eq_one_and_codifferential_circleLogDeriv_eq_zero`).

In abelian gauge theory a map `u` acts on a connection `A₀ + i b` of the line bundle through its
real logarithmic derivative `-i dlog u` (`ContMDiffMap.circleLogDeriv`), changing the closed part
of `b` by a multiple of it. The de Rham class of `-i dlog u`
(`ContMDiffMap.circleLogDerivClass`) vanishes on the identity component, the maps `exp (i f)`
(`ContMDiffMap.circleLogDerivClass_circleExp`), and is `2π` times the integral class with the
periods of `u` (`TauCeti.deRhamCohomology.homologyPeriod_circleLogDerivClass`): the large gauge
transformations translate the harmonic part of a connection by the lattice `2π H¹(M; ℤ)`. The
generators `uⱼ` translate it by `2π θⱼ` for the integral basis `θⱼ`
(`TauCeti.circleLogDerivClass_basedCircleGenerator`). Consequently every class of `H¹_dR(M)` is
carried by a product of the generators into the parallelotope `2π [0, 1)^b` of this basis
(`TauCeti.exists_integralBasis_repr_sub_circleLogDerivClass_mem_Ico`), the compact fundamental
domain on which sequences of connections are compared modulo gauge.

## Main definitions

* `TauCeti.deRhamCohomology.integralPeriodBasis`: the basis of `Hom(H₁(M; ℤ), ℤ)` dual to the
  integral homology classes.
* `TauCeti.basedCircleGenerator`: smooth circle-valued maps with value `1` at the base point whose
  periods are the vectors of this basis.
* `TauCeti.circleMapEquiv`: the decomposition `U(1) × ℤ^b × E₀ ≃ C^∞(M, U(1))`.
* `ContMDiffMap.circleLogDerivClass`: the de Rham class of the real logarithmic derivative.

## Main results

* `TauCeti.exists_circlePeriodHom_eq_and_apply_eq_one`: a based smooth circle-valued map with any
  prescribed integral periods.
* `TauCeti.exists_circlePeriodHom_eq_and_apply_eq_one_and_codifferential_circleLogDeriv_eq_zero`:
  on a closed connected oriented Riemannian manifold, one whose `-i dlog u` is harmonic.
* `TauCeti.circleMapEquiv_apply`, `TauCeti.circleMapEquiv_symm_apply_fst`,
  `TauCeti.toAdd_circleMapEquiv_symm_apply_snd_fst`: the decomposition and its components.
* `ContMDiffMap.circleLogDerivClass_circleExp`,
  `TauCeti.deRhamCohomology.homologyPeriod_circleLogDerivClass`: the identity component fixes the
  harmonic part of a connection, and a map translates it by `2π` times its integral periods.
* `TauCeti.exists_integralBasis_repr_sub_circleLogDerivClass_mem_Ico`: every class of
  `H¹_dR(M)` is congruent, modulo the classes of the based gauge transformations, to one in the
  parallelotope `2π [0, 1)^b`.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants and rationality of complex surfaces*,
  Math. Z. 225 (1997), 139–149, proof of Lemma 5 (the components of the gauge group).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996 (the gauge group of
  circle-valued maps).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold Real

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-! ### Maps with trivial periods -/

/-- A constant circle-valued map has trivial periods. -/
@[simp]
theorem circlePeriodHom_const (z : Circle) :
    circlePeriodHom I M (ContMDiffMap.const z) = 1 :=
  circlePeriodHom_eq_one_iff.mpr
    ⟨fun _ ↦ Complex.arg z, contMDiff_const, fun _ ↦ (Circle.exp_arg z).symm⟩

/-- The map `exp (i f)` of a smooth real function `f` has trivial periods. -/
@[simp]
theorem circlePeriodHom_circleExp (f : C^∞⟮I, M; ℝ⟯) : circlePeriodHom I M f.circleExp = 1 :=
  circlePeriodHom_eq_one_iff.mpr ⟨f, f.contMDiff, f.circleExp_apply⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- On a preconnected manifold, `exp (i f) = 1` for a smooth real function `f` vanishing at one
point only when `f = 0`: the function `f` takes values in `2πℤ`, so it is locally constant. -/
theorem _root_.ContMDiffMap.eq_zero_of_circleExp_eq_one [PreconnectedSpace M] {f : C^∞⟮I, M; ℝ⟯}
    (hf : f.circleExp = 1) {x₀ : M} (hx₀ : f x₀ = 0) : f = 0 := by
  have hd := congrArg ContMDiffMap.circleLogDeriv hf
  rw [ContMDiffMap.circleLogDeriv_circleExp, ContMDiffMap.circleLogDeriv_one,
    ← mem_closedForms_iff_mextDerivₗ_eq_zero, mem_closedForms_zero_iff] at hd
  simp only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] at hd
  ext x
  rw [hd.apply_eq_of_preconnectedSpace x x₀, hx₀, ContMDiffMap.coe_zero, Pi.zero_apply]

/-- Evaluation at a point, as a homomorphism from the group of smooth circle-valued maps. -/
private def evalCircle (x : M) : C^∞⟮I, M; 𝓡 1, Circle⟯ →* Circle :=
  (Pi.evalMonoidHom (fun _ : M ↦ Circle) x).comp ContMDiffMap.coeFnMonoidHom

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem evalCircle_apply (x : M) (u : C^∞⟮I, M; 𝓡 1, Circle⟯) : evalCircle x u = u x :=
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- The value of a product of integer powers of circle-valued maps is the product of the powers of
their values. -/
private theorem prod_zpow_apply {ι : Type*} [Fintype ι] (u : ι → C^∞⟮I, M; 𝓡 1, Circle⟯)
    (n : ι → ℤ) (x : M) :
    (∏ j, u j ^ n j) x = ∏ j, u j x ^ n j := by
  rw [← evalCircle_apply x (∏ j, u j ^ n j), map_prod]
  simp only [map_zpow, evalCircle_apply]

/-! ### The basis of integral period homomorphisms -/

namespace deRhamCohomology

section Basis

variable [SigmaCompactSpace M] [PathConnectedSpace M]
  [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

variable (I M) in
/-- The **integral period basis**: the basis of `Hom(H₁(M; ℤ), ℤ)` dual to the integral homology
classes `c₁, …, c_b` (`TauCeti.deRhamCohomology.integralPeriodBasis_apply_integralHomologyClass`),
so that the coordinates of a homomorphism are its values on them
(`TauCeti.deRhamCohomology.integralPeriodBasis_repr_apply`). It is the integral basis of the
integral lattice, read through the periods of its classes. -/
def integralPeriodBasis :
    Basis (Fin (finrank ℝ (deRhamCohomology I M 1))) ℤ
      (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ) :=
  (integralLatticeBasis I M).map (integralLatticeEquiv I M).symm

/-- The coordinates of a homomorphism `H₁(M; ℤ) → ℤ` in the integral period basis are its values
on the integral homology classes. -/
@[simp]
theorem integralPeriodBasis_repr_apply (p : ((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ)
    (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    (integralPeriodBasis I M).repr p j = p (integralHomologyClass I M j) := by
  refine Int.cast_injective (α := ℝ) ?_
  rw [integralPeriodBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    intCast_integralLatticeBasis_repr_apply, homologyPeriod_integralLatticeEquiv]

/-- The integral period basis is dual to the integral homology classes. -/
@[simp]
theorem integralPeriodBasis_apply_integralHomologyClass
    (i j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    integralPeriodBasis I M i (integralHomologyClass I M j) = if i = j then 1 else 0 := by
  rw [← integralPeriodBasis_repr_apply, Basis.repr_self, Finsupp.single_apply]

/-- The periods of the class of the integral basis vector `θⱼ` are the values of the `j`-th
vector of the integral period basis. -/
theorem homologyPeriod_integralBasis (j : Fin (finrank ℝ (deRhamCohomology I M 1)))
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    homologyPeriod (integralBasis I M j) c = integralPeriodBasis I M j c := by
  rw [integralPeriodBasis, Basis.map_apply, intCast_integralLatticeEquiv_symm_apply,
    coe_integralLatticeBasis]

end Basis

end deRhamCohomology

open deRhamCohomology

/-! ### Based maps with prescribed periods -/

section Based

variable [SigmaCompactSpace M] [PathConnectedSpace M]

/-- **Based maps with prescribed periods.** On a path-connected σ-compact manifold, every
homomorphism `p : H₁(M; ℤ) → ℤ` is the period homomorphism of a smooth circle-valued map with
value `1` at a given point. -/
theorem exists_circlePeriodHom_eq_and_apply_eq_one (x₀ : M)
    (p : Multiplicative (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ)) :
    ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, circlePeriodHom I M u = p ∧ u x₀ = 1 := by
  obtain ⟨u, hu⟩ := circlePeriodHom_surjective (I := I) p
  exact ⟨u * ContMDiffMap.const (u x₀)⁻¹, by simp [hu], by simp⟩

variable [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

variable (I) in
/-- The **based generators** `u₁, …, u_b` of the components of `C^∞(M, U(1))`: smooth
circle-valued maps with value `1` at `x₀` (`TauCeti.basedCircleGenerator_apply_self`) whose
periods are the vectors of the integral period basis
(`TauCeti.circlePeriodHom_basedCircleGenerator`). They are a choice; any family with these two
properties serves in `TauCeti.circleMapEquiv`. -/
def basedCircleGenerator (x₀ : M) (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    C^∞⟮I, M; 𝓡 1, Circle⟯ :=
  (exists_circlePeriodHom_eq_and_apply_eq_one (I := I) x₀
    (.ofAdd (integralPeriodBasis I M j))).choose

/-- The based generators take the value `1` at the base point. -/
@[simp]
theorem basedCircleGenerator_apply_self (x₀ : M) (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    basedCircleGenerator I x₀ j x₀ = 1 :=
  (exists_circlePeriodHom_eq_and_apply_eq_one (I := I) x₀
    (.ofAdd (integralPeriodBasis I M j))).choose_spec.2

/-- The periods of the based generator `uⱼ` are the `j`-th vector of the integral period basis. -/
@[simp]
theorem circlePeriodHom_basedCircleGenerator (x₀ : M)
    (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    circlePeriodHom I M (basedCircleGenerator I x₀ j) = .ofAdd (integralPeriodBasis I M j) :=
  (exists_circlePeriodHom_eq_and_apply_eq_one (I := I) x₀
    (.ofAdd (integralPeriodBasis I M j))).choose_spec.1

end Based

section Harmonic

variable [PathConnectedSpace M]

/-- **Based maps with prescribed periods and harmonic logarithmic derivative.** On a closed
connected oriented Riemannian manifold of positive dimension, every homomorphism
`p : H₁(M; ℤ) → ℤ` is the period homomorphism of a smooth circle-valued map `u` with value `1` at a
given point whose real logarithmic derivative `-i dlog u` is coclosed, hence harmonic, being
closed. Such maps are harmonic choices of the generators of `TauCeti.circleMapEquiv`. -/
theorem exists_circlePeriodHom_eq_and_apply_eq_one_and_codifferential_circleLogDeriv_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [I.Boundaryless]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {m l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 1 + l = m) (x₀ : M)
    (p : Multiplicative (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ)) :
    ∃ u : C^∞⟮I, M; 𝓡 1, Circle⟯, circlePeriodHom I M u = p ∧ u x₀ = 1 ∧
      SmoothForm.codifferential o hkl u.circleLogDeriv = 0 := by
  obtain ⟨u, hu, -⟩ := exists_circlePeriodHom_eq_and_apply_eq_one (I := I) x₀ p
  -- The global Coulomb gauge `d*(-i dlog u - df) = 0`; dividing `u` by `exp (i f)` removes `df`.
  obtain ⟨f, -, hf⟩ :=
    SmoothForm.exists_codifferential_sub_mextDerivₗ_eq_zero o hkl u.circleLogDeriv
  set g : C^∞⟮I, M; ℝ⟯ := ⟨_, SmoothForm.contMDiff_apply_zero f⟩
  set v := u * g.circleExp⁻¹
  have hc : (ContMDiffMap.const (v x₀)⁻¹ : C^∞⟮I, M; 𝓡 1, Circle⟯).circleLogDeriv = 0 :=
    ContMDiffMap.circleLogDeriv_eq_zero_iff.mpr ⟨_, fun _ ↦ rfl⟩
  refine ⟨v * ContMDiffMap.const (v x₀)⁻¹, by simp [v, hu], by simp, ?_⟩
  rw [ContMDiffMap.circleLogDeriv_mul, hc, add_zero, ContMDiffMap.circleLogDeriv_mul,
    ContMDiffMap.circleLogDeriv_inv, ContMDiffMap.circleLogDeriv_circleExp,
    ← SmoothForm.eq_ofFunction, ← sub_eq_add_neg]
  exact hf

end Harmonic

/-! ### The decomposition -/

section Decomposition

variable {x₀ : M} {u : Fin (finrank ℝ (deRhamCohomology I M 1)) → C^∞⟮I, M; 𝓡 1, Circle⟯}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- A smooth real function in the kernel of evaluation at `x₀` vanishes at `x₀`. -/
private theorem apply_eq_zero_of_mem_ker_evalAlgHom
    (f : LinearMap.ker (ContMDiffMap.evalAlgHom x₀ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap) :
    (f : C^∞⟮I, M; ℝ⟯) x₀ = 0 := by
  have h := LinearMap.mem_ker.mp f.property
  rwa [AlgHom.toLinearMap_apply, ContMDiffMap.evalAlgHom_apply] at h

/-- The homomorphism `(c, n, f) ↦ c · ∏ⱼ uⱼ^(nⱼ) · exp (i f)` behind `TauCeti.circleMapEquiv`. -/
private def circleMapHom (u : Fin (finrank ℝ (deRhamCohomology I M 1)) → C^∞⟮I, M; 𝓡 1, Circle⟯)
    (x₀ : M) :
    Circle × Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
        Multiplicative
          (LinearMap.ker (ContMDiffMap.evalAlgHom x₀ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap) →*
      C^∞⟮I, M; 𝓡 1, Circle⟯ where
  toFun p := ContMDiffMap.const p.1 * (∏ j, u j ^ p.2.1.toAdd j) *
    (p.2.2.toAdd : C^∞⟮I, M; ℝ⟯).circleExp
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, toAdd_one, Pi.zero_apply, zpow_zero,
      Finset.prod_const_one, ZeroMemClass.coe_zero, ContMDiffMap.circleExp_zero, mul_one]
    rfl
  map_mul' p q := by
    have hc : (ContMDiffMap.const (p.1 * q.1) : C^∞⟮I, M; 𝓡 1, Circle⟯) =
        ContMDiffMap.const p.1 * ContMDiffMap.const q.1 := by
      ext x
      simp
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib, AddMemClass.coe_add, ContMDiffMap.circleExp_add, hc]
    ac_rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem circleMapHom_apply (p : Circle ×
    Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
      Multiplicative
          (LinearMap.ker (ContMDiffMap.evalAlgHom x₀ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap)) :
    circleMapHom u x₀ p = ContMDiffMap.const p.1 * (∏ j, u j ^ p.2.1.toAdd j) *
      (p.2.2.toAdd : C^∞⟮I, M; ℝ⟯).circleExp :=
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem circleMapHom_apply_apply (p : Circle ×
    Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
      Multiplicative
          (LinearMap.ker (ContMDiffMap.evalAlgHom x₀ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap))
    (x : M) :
    circleMapHom u x₀ p x =
      p.1 * (∏ j, u j x ^ p.2.1.toAdd j) * Circle.exp ((p.2.2.toAdd : C^∞⟮I, M; ℝ⟯) x) := by
  rw [circleMapHom_apply, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply,
    prod_zpow_apply, ContMDiffMap.const_apply, ContMDiffMap.circleExp_apply]

variable [SigmaCompactSpace M] [PathConnectedSpace M]
  [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

/-- The periods of a product `∏ⱼ uⱼ^(nⱼ)` of maps whose periods are the integral period basis
are the homomorphism with coordinates `nⱼ`. -/
theorem circlePeriodHom_prod_zpow
    (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j))
    (n : Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) :
    circlePeriodHom I M (∏ j, u j ^ n j) = .ofAdd ((integralPeriodBasis I M).equivFun.symm n) := by
  simp only [map_prod, map_zpow, hu, Basis.equivFun_symm_apply, ofAdd_sum, ofAdd_zsmul]

private theorem circleMapHom_injective (hu₀ : ∀ j, u j x₀ = 1)
    (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j)) :
    Function.Injective (circleMapHom u x₀) := by
  refine (injective_iff_map_eq_one _).mpr fun ⟨c, n, f⟩ h ↦ ?_
  -- The periods of the product are those of `∏ⱼ uⱼ^(nⱼ)`, which vanish only for `n = 0`.
  have hn : n = 1 := by
    have hp := congrArg (circlePeriodHom I M) h
    simp only [circleMapHom_apply, map_mul, circlePeriodHom_const, circlePeriodHom_circleExp,
      one_mul, mul_one, map_one, circlePeriodHom_prod_zpow hu] at hp
    exact toAdd_eq_zero.mp ((integralPeriodBasis I M).equivFun.symm.map_eq_zero_iff.mp
      (ofAdd_eq_one.mp hp))
  subst hn
  have hf₀ : (f.toAdd : C^∞⟮I, M; ℝ⟯) x₀ = 0 := apply_eq_zero_of_mem_ker_evalAlgHom f.toAdd
  -- Evaluating at the base point gives `c = 1`, and then `exp (i f) = 1` forces `f = 0`.
  have hc : c = 1 := by
    have h₀ := congrArg (fun v : C^∞⟮I, M; 𝓡 1, Circle⟯ ↦ v x₀) h
    simp only [circleMapHom_apply_apply] at h₀
    simpa [hu₀, hf₀] using h₀
  subst hc
  have hf : (f.toAdd : C^∞⟮I, M; ℝ⟯).circleExp = 1 := by
    refine ContMDiffMap.ext fun x ↦ ?_
    have hx := congrArg (fun v : C^∞⟮I, M; 𝓡 1, Circle⟯ ↦ v x) h
    simp only [circleMapHom_apply_apply] at hx
    simpa using hx
  have hf' := ContMDiffMap.eq_zero_of_circleExp_eq_one hf hf₀
  simp only [Prod.mk_eq_one, true_and]
  exact toAdd_eq_zero.mp (Subtype.ext hf')

private theorem circleMapHom_surjective
    (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j)) :
    Function.Surjective (circleMapHom u x₀) := by
  intro v
  -- Dividing by `∏ⱼ uⱼ^(nⱼ)`, with `nⱼ` the periods of `v`, leaves a map with trivial periods.
  set n : Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ :=
    fun j ↦ (circlePeriodHom I M v).toAdd (integralHomologyClass I M j)
  have hper : circlePeriodHom I M (v * (∏ j, u j ^ n j)⁻¹) = 1 := by
    rw [map_mul, map_inv, circlePeriodHom_prod_zpow hu, mul_inv_eq_one]
    refine Multiplicative.toAdd.injective ((integralPeriodBasis I M).equivFun.injective ?_)
    ext j
    simp [n, Finsupp.single_apply]
  obtain ⟨g, hg, hvg⟩ := circlePeriodHom_eq_one_iff.mp hper
  -- The exponent, normalized to vanish at `x₀`, and the constant `exp (i g(x₀))`.
  let f : LinearMap.ker (ContMDiffMap.evalAlgHom x₀ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap :=
    ⟨⟨g, hg⟩ - ContMDiffMap.const (g x₀), by
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, ContMDiffMap.evalAlgHom_apply]
      exact sub_self (g x₀)⟩
  refine ⟨(Circle.exp (g x₀), .ofAdd n, .ofAdd f), ContMDiffMap.ext fun x ↦ ?_⟩
  have hx := hvg x
  rw [ContMDiffMap.coe_mul, ContMDiffMap.coe_inv, Pi.mul_apply, Pi.inv_apply, prod_zpow_apply,
    mul_inv_eq_iff_eq_mul] at hx
  rw [circleMapHom_apply_apply, hx]
  have hfx : ((Multiplicative.ofAdd f).toAdd : C^∞⟮I, M; ℝ⟯) x = g x - g x₀ := rfl
  rw [hfx, Circle.exp_sub, div_eq_mul_inv]
  calc Circle.exp (g x₀) * (∏ j, u j x ^ n j) * (Circle.exp (g x) * (Circle.exp (g x₀))⁻¹)
      = Circle.exp (g x₀) * (Circle.exp (g x₀))⁻¹ * (Circle.exp (g x) * ∏ j, u j x ^ n j) := by
        ac_rfl
    _ = Circle.exp (g x) * ∏ j, u j x ^ n j := by rw [mul_inv_cancel, one_mul]

variable (u x₀) in
/-- **The decomposition of the gauge group of a line bundle.** On a path-connected σ-compact
manifold `M` with finitely generated `H₁(M; ℤ)`, a base point `x₀` and smooth circle-valued maps
`uⱼ` with `uⱼ(x₀) = 1` whose periods are the integral period basis, every smooth circle-valued
map is uniquely `c · ∏ⱼ uⱼ^(nⱼ) · exp (i f)` with `c ∈ U(1)`, `n ∈ ℤ^b` and `f` a smooth real
function vanishing at `x₀` (`TauCeti.circleMapEquiv_apply`): the gauge group is
`U(1) × ℤ^b × E₀`. The components of `v` are `v(x₀)` (`TauCeti.circleMapEquiv_symm_apply_fst`) and
its periods on the integral homology classes
(`TauCeti.toAdd_circleMapEquiv_symm_apply_snd_fst`). The based generators
`TauCeti.basedCircleGenerator` are such a family. -/
def circleMapEquiv (hu₀ : ∀ j, u j x₀ = 1)
    (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j)) :
    Circle × Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
        Multiplicative
          (LinearMap.ker (ContMDiffMap.evalAlgHom x₀ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap) ≃*
      C^∞⟮I, M; 𝓡 1, Circle⟯ :=
  MulEquiv.ofBijective (circleMapHom u x₀)
    ⟨circleMapHom_injective hu₀ hu, circleMapHom_surjective hu⟩

variable (hu₀ : ∀ j, u j x₀ = 1)
  (hu : ∀ j, circlePeriodHom I M (u j) = .ofAdd (integralPeriodBasis I M j))

/-- The value of the decomposition: `(c, n, f) ↦ c · ∏ⱼ uⱼ^(nⱼ) · exp (i f)`. -/
@[simp]
theorem circleMapEquiv_apply (p : Circle ×
    Multiplicative (Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) ×
      Multiplicative
          (LinearMap.ker (ContMDiffMap.evalAlgHom x₀ : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap))
    (x : M) :
    circleMapEquiv x₀ u hu₀ hu p x =
      p.1 * (∏ j, u j x ^ p.2.1.toAdd j) * Circle.exp ((p.2.2.toAdd : C^∞⟮I, M; ℝ⟯) x) :=
  circleMapHom_apply_apply p x

/-- The constant component of a map in the decomposition is its value at the base point. -/
@[simp]
theorem circleMapEquiv_symm_apply_fst (v : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    ((circleMapEquiv x₀ u hu₀ hu).symm v).1 = v x₀ := by
  conv_rhs => rw [← (circleMapEquiv x₀ u hu₀ hu).apply_symm_apply v]
  rw [circleMapEquiv_apply]
  simp [hu₀, apply_eq_zero_of_mem_ker_evalAlgHom]

/-- The lattice component of a map in the decomposition consists of its periods on the integral
homology classes. -/
@[simp]
theorem toAdd_circleMapEquiv_symm_apply_snd_fst (v : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    ((circleMapEquiv x₀ u hu₀ hu).symm v).2.1.toAdd j =
      (circlePeriodHom I M v).toAdd (integralHomologyClass I M j) := by
  set p := (circleMapEquiv x₀ u hu₀ hu).symm v
  have hv : circleMapHom u x₀ p = v := (circleMapEquiv x₀ u hu₀ hu).apply_symm_apply v
  rw [← hv, circleMapHom_apply]
  simp [circlePeriodHom_prod_zpow hu]

end Decomposition

/-! ### The classes of the logarithmic derivatives -/

/-- The **class of the real logarithmic derivative** `-i dlog u` of a smooth circle-valued map, in
the first de Rham cohomology. A gauge transformation `u` changes the closed part of a connection
form `i b` on a Hermitian line bundle by a multiple of `-i dlog u`, so its harmonic part by a
multiple of this class. -/
def _root_.ContMDiffMap.circleLogDerivClass (u : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    deRhamCohomology I M 1 :=
  mk I 1 ⟨u.circleLogDeriv, (mem_closedForms I _).mpr u.mextDeriv_circleLogDeriv⟩

/-- The periods of the class of `-i dlog u` are `2π` times the periods of `u`. -/
@[simp]
theorem deRhamCohomology.homologyPeriod_circleLogDerivClass (u : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    homologyPeriod u.circleLogDerivClass c = (circlePeriodHom I M u).toAdd c * (2 * π) := by
  rw [ContMDiffMap.circleLogDerivClass, homologyPeriod_mk, u.homologyPeriodHom_circleLogDeriv]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The class of `-i dlog (u v)` is the sum of the classes of `-i dlog u` and `-i dlog v`. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_mul (u v : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    (u * v).circleLogDerivClass = u.circleLogDerivClass + v.circleLogDerivClass := by
  rw [ContMDiffMap.circleLogDerivClass, ContMDiffMap.circleLogDerivClass,
    ContMDiffMap.circleLogDerivClass, ← map_add]
  congr 1
  exact Subtype.ext (ContMDiffMap.circleLogDeriv_mul u v)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The identity component acts trivially on classes.** The class of `-i dlog (exp (i f)) = df`
vanishes. -/
@[simp]
theorem _root_.ContMDiffMap.circleLogDerivClass_circleExp (f : C^∞⟮I, M; ℝ⟯) :
    f.circleExp.circleLogDerivClass = 0 := by
  rw [ContMDiffMap.circleLogDerivClass, mk_eq_zero_iff]
  simp only [ContMDiffMap.circleLogDeriv_circleExp, exactForms_succ]
  exact LinearMap.mem_range_self _ _

section Parallelotope

variable [SigmaCompactSpace M] [PathConnectedSpace M]
  [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]

/-- **The based generators translate by the integral basis.** The class of `-i dlog uⱼ` is
`2π θⱼ`. -/
@[simp]
theorem circleLogDerivClass_basedCircleGenerator (x₀ : M)
    (j : Fin (finrank ℝ (deRhamCohomology I M 1))) :
    (basedCircleGenerator I x₀ j).circleLogDerivClass = (2 * π) • integralBasis I M j := by
  refine homologyPeriod_injective (AddMonoidHom.ext fun c ↦ ?_)
  rw [homologyPeriod_circleLogDerivClass, circlePeriodHom_basedCircleGenerator, toAdd_ofAdd,
    map_smul, AddMonoidHom.smul_apply, homologyPeriod_integralBasis, smul_eq_mul, mul_comm]

/-- **The fundamental parallelotope.** Every class `x ∈ H¹_dR(M)` is carried by a product
`∏ⱼ uⱼ^(nⱼ)` of the based generators into the parallelotope `2π [0, 1)^b` of the integral basis:
the coordinates of `x - [-i dlog ∏ⱼ uⱼ^(nⱼ)]` in the integral basis lie in `[0, 2π)`. -/
theorem exists_integralBasis_repr_sub_circleLogDerivClass_mem_Ico (x₀ : M)
    (x : deRhamCohomology I M 1) :
    ∃ n : Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ, ∀ j,
      (integralBasis I M).repr
          (x - (∏ i, basedCircleGenerator I x₀ i ^ n i).circleLogDerivClass) j ∈
        Ico 0 (2 * π) := by
  refine ⟨fun j ↦ ⌊(integralBasis I M).repr x j / (2 * π)⌋, fun j ↦ ?_⟩
  have hclass (n : Fin (finrank ℝ (deRhamCohomology I M 1)) → ℤ) :
      (∏ i, basedCircleGenerator I x₀ i ^ n i).circleLogDerivClass =
        ∑ i, (n i * (2 * π)) • integralBasis I M i := by
    refine homologyPeriod_injective (AddMonoidHom.ext fun c ↦ ?_)
    rw [homologyPeriod_circleLogDerivClass, circlePeriodHom_prod_zpow
      (circlePeriodHom_basedCircleGenerator x₀), toAdd_ofAdd, Basis.equivFun_symm_apply,
      map_sum, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply, Int.cast_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, AddMonoidHom.smul_apply, homologyPeriod_integralBasis, smul_eq_mul,
      Int.cast_mul]
    ring
  rw [hclass, map_sub, map_sum, Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact ⟨Int.sub_floor_div_mul_nonneg _ Real.two_pi_pos,
    Int.sub_floor_div_mul_lt _ Real.two_pi_pos⟩

end Parallelotope

end TauCeti
