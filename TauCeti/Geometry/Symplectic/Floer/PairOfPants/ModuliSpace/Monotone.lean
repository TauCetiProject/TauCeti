/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Energy
import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# The energy ceiling for Floer pairs of pants in a monotone manifold

A closed symplectic manifold `(M, σ)` is *spherically monotone* with constant `τ` if the integral of
`σ` over every sphere is `τ` times its first Chern number, and *positively* monotone if `τ > 0`. Let
`K` and `J` be smooth Floer data on the pair of pants `S = ℂ ∖ {0, 1}`, equal to `H_q(t) dt` and
`J_q(t)` far out on every end `q`, with `J` tamed by `σ`. For a Floer pair of pants `u`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) with contractible asymptotic orbits `x_q`, and cap
classes `κ_q` of the orbits, let

`I(u) = 2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞)`,

where `A_u` is the class of `u` relative to the `κ_q`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`) and `μ` is the grading of capped orbits
(`TauCeti.Floer.CappedOrbit.grading`). If the orbits are nondegenerate and `M` has dimension `2n`,
then `I(u) - n` is the index of the linearized operator at `u`, the virtual dimension of the moduli
space (`IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in the
namespace `TauCeti.SmoothTwoForm`). On a monotone manifold this file proves the following.

* **The index determines the energy up to the curvature term.** For any reference cap classes `r_q`
  of the orbits,

  `E(u) = (τ / 2) I(u) + ∑_q ±(A(x_q, r_q) - (τ / 2) μ(x_q, r_q)) - ∫_S R_K(u)`,

  with the signs of the ends. The sum depends only on the orbits, so Floer pairs of pants with the
  same orbits and the same index have the same energy up to the curvature terms.
* **The uniform estimate.** If the contractible orbits of the `H_q` are nondegenerate, there are
  finitely many of them, and `E(u) - (τ / 2) I(u)` is bounded by a constant which depends on `K`,
  and not on `J`, on `u` or on its orbits.
* **The energy ceiling.** So if `τ ≥ 0`, one constant bounds the energies of all Floer pairs of
  pants with `I(u) ≤ N`. The rigid counts of the pair-of-pants product and the one-dimensional
  moduli spaces behind its chain-level identities only involve Floer pairs of pants of index at
  most `1`, so on a positively monotone manifold compactness and gluing are needed only below one
  fixed energy.
* **The index is bounded below.** If `τ > 0`, then `I(u)` is at least a constant for all `u`, since
  the energy is nonnegative.

This is the geometric form of the torsor-level statements of
`TauCeti.Geometry.Symplectic.Floer.Cap.Monotone`. If the first Chern number vanishes on spheres
instead, the index does not see the class of `u`, and it gives no such ceiling.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPants.setIntegral_floerEnergyDensity_eq_div_two_mul_index_add`: the energy in terms
  of the index.
* `exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le`: the uniform estimate.
* `exists_forall_setIntegral_floerEnergyDensity_le_of_index_le`: the energy ceiling.
* `exists_forall_le_index_of_isFloerPairOfPants`: the lower bound for the index.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the monotone case.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1 (Floer homology of monotone symplectic manifolds).
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ} {T₀ τ : ℝ}

/-- If the integral of `σ` over every sphere is `τ` times its first Chern number, then `a = τ c` on
spherical classes, for homomorphisms `a` and `c` on `H₂(M; ℤ)` which are the integral of `σ` and the
first Chern number on them. -/
private theorem apply_eq_mul_of_mem_sphericalClasses {hσ₁ : IsSmoothForm I 1 σ.val}
    {hdσ : mextDeriv σ.val = 0} {hσ : σ.IsNondegenerate}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.firstChernHom y b)
    (hτ : ∀ y b, sphereIntegralHom y hσ₁ hdσ b = τ * hσ.firstChernHom y b)
    (s : sphericalClasses M 1) :
    a.comp (sphericalClasses M 1).subtype s = τ * c.comp (sphericalClasses M 1).subtype s := by
  have hle : sphericalClasses M 1 ≤
      (a - (AddMonoidHom.mulLeft τ).comp ((Int.castAddHom ℝ).comp c)).ker :=
    sphericalClasses_le_iff.2 fun y b ↦ by simp [ha, hc, hτ]
  simpa [sub_eq_zero] using hle s.property

variable [PathConnectedSpace M]

section Identity

variable {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

/-- **On a monotone manifold the index of a Floer pair of pants determines its energy, up to the
curvature term.** Let `(M, σ)` be a closed connected symplectic manifold in which the integral of
`σ` over every sphere is `τ` times its first Chern number (`hτ`). Let `K` and `J` be smooth Floer
data on the pair of pants, equal beyond the height `T₀` on every end `q` to `H_q(t) dt` for smooth
one-periodic Hamiltonians `H_q` and, in the positive end chart, to `J_q(t)`, with `J` tamed by `σ`.
Let `u` be a Floer pair of pants whose asymptotic loops are contractible one-periodic orbits `x_q`
of the `H_q`, with cap classes `κ_q`. Then the energy of `u` plus the integrated curvature of `K` is
`τ / 2` times `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞)`, plus the signed sum over the
ends of `A(x_q, r_q) - (τ / 2) μ(x_q, r_q)`, for any reference cap classes `r_q`. -/
theorem IsFloerPairOfPants.setIntegral_floerEnergyDensity_eq_div_two_mul_index_add
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u) (hσ : σ.IsSymplectic)
    {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hτ : ∀ y b, sphereIntegralHom y hσ₁ hdσ b = τ * hσ.isNondegenerate.firstChernHom y b)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (κ r : ∀ q, OrbitCapClass a c (x q)) :
    let A (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℝ :=
      CappedOrbit.action
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ₁ hdσ ha
        (H q) p
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      τ / 2 * ((2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ : ℤ) : ℝ) +
        ∑ q, q.endSign * (A q ⟨x q, r q⟩ - τ / 2 * μ q ⟨x q, r q⟩) -
        ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  intro A μ
  -- The recapping laws, in the form used for torsors.
  have hAv (q : Puncture) (B : SphericalPeriodGroup a c) (κ : OrbitCapClass a c (x q)) :
      A q ⟨x q, B +ᵥ κ⟩ = PeriodGroup.area _ _ B + A q ⟨x q, κ⟩ :=
    (CappedOrbit.action_vadd _ _ _ _ _ _ _ _).trans (add_comm _ _)
  have hμv (q : Puncture) (B : SphericalPeriodGroup a c) (κ : OrbitCapClass a c (x q)) :
      μ q ⟨x q, B +ᵥ κ⟩ = 2 * PeriodGroup.chern _ _ B + μ q ⟨x q, κ⟩ := by
    rw [← PeriodGroup.degree_apply, add_comm]
    exact CappedOrbit.grading_vadd _ _ _ _ _ _ _ _
  have h := add_sub_add_area_eq_div_two_mul_add_of_area_eq_mul_chern
    (apply_eq_mul_of_mem_sphericalClasses ha hc hτ)
    (a₁ := fun κ ↦ A .zero ⟨x .zero, κ⟩) (a₂ := fun κ ↦ A .one ⟨x .one, κ⟩)
    (a₀ := fun κ ↦ A .inf ⟨x .inf, κ⟩) (m₁ := fun κ ↦ μ .zero ⟨x .zero, κ⟩)
    (m₂ := fun κ ↦ μ .one ⟨x .one, κ⟩) (m₀ := fun κ ↦ μ .inf ⟨x .inf, κ⟩)
    (hAv .zero) (hμv .zero) (hAv .one) (hμv .one) (hAv .inf) (hμv .inf)
    (κ .zero) (r .zero) (κ .one) (r .one) (κ .inf) (r .inf) (hu.productClass κ)
  rw [hu.setIntegral_floerEnergyDensity_eq_action hσ.isNondegenerate ha hK hKH hH hHs hJ hJt hJe κ,
    h, Puncture.sum_univ, endSign_zero, endSign_one, endSign_inf]
  push_cast
  ring

end Identity

section Uniform

variable (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hτ : ∀ y b, sphereIntegralHom y hσ₁ hdσ b = τ * hσ.isNondegenerate.firstChernHom y b)
  (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
    K w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
  (hnd : ∀ q, ∀ γ ∈ contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1,
    IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (γ 0))

include hσ ha hc hτ hK hKH hH hHs hnd

/-- **On a monotone manifold the energy of a Floer pair of pants is `τ / 2` times its index, up to a
uniform constant.** Let `(M, σ)` be a closed connected symplectic manifold in which the integral of
`σ` over every sphere is `τ` times its first Chern number. Let `K` be a smooth perturbation on the
pair of pants, equal to `H_q(t) dt` beyond the height `T₀` on every end `q`, for smooth one-periodic
Hamiltonians `H_q` whose contractible one-periodic orbits are nondegenerate. There is a constant `C`
such that `|E(u) - (τ / 2) (2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞))| ≤ C` for all
smooth `J` tamed by `σ` and cylindrical beyond `T₀`, all contractible orbits `x_q` with cap classes
`κ_q`, and all Floer pairs of pants `u` with these orbits. -/
theorem exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ C : ℝ, ∀ (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
        |(∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
            (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) -
          τ / 2 * ((2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
            μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ : ℤ) : ℝ)| ≤ C := by
  intro μ
  have hfin (q : Puncture) :
      Finite (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :=
    hσ.isNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField
      ((hHs q).of_le (by simp)) (hnd q)
  -- Measure every orbit against one reference cap class.
  let r (q : Puncture)
      (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1) :
      OrbitCapClass a c x := Classical.arbitrary _
  obtain ⟨C₁, hC₁⟩ := (Set.finite_range fun
    x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1 ↦
      |∑ q, q.endSign * (CappedOrbit.action
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ₁ hdσ ha
          (H q) ⟨x q, r q (x q)⟩ - τ / 2 * μ q ⟨x q, r q (x q)⟩)|).bddAbove
  obtain ⟨C₂, -, hC₂⟩ :=
    hσ.isNondegenerate.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
      (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH fun q ↦ (hHs q).of_le (by simp)
  refine ⟨C₁ + C₂, fun J Jq hJ hJt hJe x κ u hu ↦ ?_⟩
  rw [hu.setIntegral_floerEnergyDensity_eq_div_two_mul_index_add hσ ha hc hτ hK hKH hH hHs hJ hJt
    hJe κ fun q ↦ r q (x q), add_sub_assoc, add_sub_cancel_left]
  exact (abs_sub _ _).trans (add_le_add (hC₁ ⟨x, rfl⟩) (hC₂ u))

/-- **The energy ceiling of a positively monotone manifold.** In the setting of
`exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le`, let `τ ≥ 0`. For every
index budget `N` there is one constant which bounds the energies of all Floer pairs of pants with
`2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) ≤ N`, for all contractible orbits, cap classes
and admissible `J`. -/
theorem exists_forall_setIntegral_floerEnergyDensity_le_of_index_le (hτ₀ : 0 ≤ τ) (N : ℤ) :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ C : ℝ, ∀ (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
        2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ ≤ N →
        ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤ C := by
  intro μ
  obtain ⟨C, hC⟩ := exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le
    hσ ha hc hτ hK hKH hH hHs hnd
  refine ⟨τ / 2 * N + C, fun J Jq hJ hJt hJe x κ u hu hN ↦ ?_⟩
  linarith [(abs_le.1 (hC J Jq hJ hJt hJe x κ u hu)).2,
    mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).2 hN) (div_nonneg hτ₀ zero_le_two)]

/-- **On a positively monotone manifold the index of Floer pairs of pants is bounded below.** In the
setting of `exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le`, let `τ > 0`.
Since the energy is nonnegative, `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞)` is at least a
constant for all Floer pairs of pants, all contractible orbits and cap classes, and all admissible
`J`. -/
theorem exists_forall_le_index_of_isFloerPairOfPants (hτ₀ : 0 < τ) :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ m : ℤ, ∀ (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
        m ≤ 2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ := by
  intro μ
  obtain ⟨C, hC⟩ := exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le
    hσ ha hc hτ hK hKH hH hHs hnd
  refine ⟨⌊-C / (τ / 2)⌋, fun J Jq hJ hJt hJe x κ u hu ↦ Int.cast_le (R := ℝ).1 ?_⟩
  refine (Int.floor_le _).trans ((div_le_iff₀' (half_pos hτ₀)).2 ?_)
  linarith [(abs_le.1 (hC J Jq hJ hJt hJe x κ u hu)).2,
    hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate hJt]

end Uniform

end TauCeti.SmoothTwoForm
