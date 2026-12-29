/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Class
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone

/-!
# The index of a Floer pair of pants

Let `u` be a Floer pair of pants (`TauCeti.SmoothTwoForm.IsFloerPairOfPants`) in a closed symplectic
manifold `(M, σ)` of dimension `2n`, whose asymptotic loops are contractible one-periodic orbits
`x_q` of the end Hamiltonians `H_q`. Its **index** is

`ind(u) = 2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n`,

read at cap classes `κ_q` of the orbits, where `A_u` is the class of `u` relative to the `κ_q`
(`TauCeti.SmoothTwoForm.IsFloerPairOfPants.productClass`) and `μ` is the grading of capped orbits
(`TauCeti.Floer.CappedOrbit.hamiltonianGrading`). If the orbits are nondegenerate it is the Fredholm
index of the linearized operator at `u`, the virtual dimension of the moduli space of pairs of pants
near `u` (`IsFloerPairOfPants.isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq`, in
the namespace `TauCeti.SmoothTwoForm`).

The index does not depend on the cap classes, and its parity depends only on the orbits. In a
spherically monotone manifold it determines the energy of `u`, up to the integrated curvature of the
perturbation and the augmented actions of the orbits (`TauCeti.Floer.augmentedAction`):

`E(u) = (τ / 2) (ind(u) + n) + Â(x_0) + Â(x_1) - Â(x_∞) - ∫_S R_K(u)`.

This is the counterpart for pairs of pants of the index of a Floer trajectory
(`TauCeti.SmoothTwoForm.IsFloerTrajectory.index`).

## Main definitions

* `TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`: the index of a Floer pair of pants.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsFloerPairOfPants`:

* `index_eq_index`: the index does not depend on the cap classes.
* `even_index_sub`: the parity of the index.
* `setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub`: the energy of a Floer
  pair of pants in a spherically monotone manifold.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on the monotone case.
-/

public section

noncomputable section

open Complex Function MeasureTheory Set AlgebraicTopology HomotopyGroup
  TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsFloerPairOfPants

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}

variable (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))

/-- The **index** `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) - n` of a Floer pair of pants
`u` with contractible asymptotic orbits `x_q`, read at cap classes `κ_q` of the orbits, where `A_u`
is the class of `u` relative to the `κ_q` and `2n` is the dimension of the manifold. For
nondegenerate orbits it is the index of the linearized Floer operator at `u`
(`isFredholm_jetOperator_floerFrameConformalJetCoeff_and_index_eq` in the namespace
`TauCeti.SmoothTwoForm.IsFloerPairOfPants`). -/
def index (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) : ℤ :=
  2 * PeriodGroup.chern _ _ (hu.productClass κ) +
    CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ .zero⟩ +
    CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ .one⟩ -
    CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ .inf⟩ -
    (Module.finrank ℝ E / 2 : ℕ)

/-- The defining equation of `TauCeti.SmoothTwoForm.IsFloerPairOfPants.index`. -/
theorem index_def (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    hu.index hσ hc hHs κ = 2 * PeriodGroup.chern _ _ (hu.productClass κ) +
      CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ .zero⟩ +
      CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ .one⟩ -
      CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ .inf⟩ -
      (Module.finrank ℝ E / 2 : ℕ) :=
  (rfl)

/-- **The parity of the index** of a Floer pair of pants is that of `μ(x_0) + μ(x_1) - μ(x_∞) - n`,
whatever the cap classes at which the gradings are read. -/
theorem even_index_sub (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ κ' : ∀ q, OrbitCapClass a c (x q)) :
    Even (hu.index hσ hc hHs κ -
      (CappedOrbit.hamiltonianGrading hσ hc (hHs .zero) ⟨x .zero, κ' .zero⟩ +
        CappedOrbit.hamiltonianGrading hσ hc (hHs .one) ⟨x .one, κ' .one⟩ -
        CappedOrbit.hamiltonianGrading hσ hc (hHs .inf) ⟨x .inf, κ' .inf⟩ -
        (Module.finrank ℝ E / 2 : ℕ))) := by
  have h (q : Puncture) :=
    CappedOrbit.even_hamiltonianGrading_sub hσ hc (hHs q) (κ q) (κ' q)
  have h₀ := h .zero
  have h₁ := h .one
  have h₂ := h .inf
  rw [index_def]
  rw [Int.even_iff] at *
  lia

variable [PathConnectedSpace M]

/-- Changing one of the cap classes does not change the index. -/
private theorem index_update (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ : ∀ q, OrbitCapClass a c (x q)) (q : Puncture) (k : OrbitCapClass a c (x q)) :
    hu.index hσ hc hHs (Function.update κ q k) = hu.index hσ hc hHs κ := by
  obtain ⟨B, rfl⟩ : ∃ B : SphericalPeriodGroup a c, B +ᵥ κ q = k := ⟨k -ᵥ κ q, vsub_vadd _ _⟩
  rw [index_def, index_def]
  cases q <;>
  · simp only [productClass_update_zero, productClass_update_one, productClass_update_inf,
      Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne,
      CappedOrbit.hamiltonianGrading, CappedOrbit.grading_vadd, PeriodGroup.degree_apply, map_sub,
      map_add]
    ring

/-- **The index does not depend on the cap classes.** Recapping an orbit changes its grading by
twice the first Chern number of the sphere glued in, and the class of the pair of pants
accordingly. -/
theorem index_eq_index (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (κ κ' : ∀ q, OrbitCapClass a c (x q)) :
    hu.index hσ hc hHs κ = hu.index hσ hc hHs κ' := by
  have h : κ = Function.update (Function.update (Function.update κ' .zero (κ .zero))
      .one (κ .one)) .inf (κ .inf) := by
    funext q
    cases q <;> simp
  rw [h, index_update, index_update, index_update]

/-- **The energy of a Floer pair of pants in a spherically monotone manifold.** Let `(M, σ)` be a
closed connected symplectic manifold of dimension `2n` in which the area of every spherical class is
`τ` times its first Chern number. Let `K` and `J` be smooth Floer data on the pair of pants, equal
beyond the height `T₀` on every end `q` to `H_q(t) dt` and, in the positive end chart, to `J_q(t)`,
with `J` tamed by `σ`. The energy of a Floer pair of pants `u` with contractible orbits `x_q` is
`(τ / 2) (ind(u) + n) + Â(x_0) + Â(x_1) - Â(x_∞) - ∫_S R_K(u)`, with the augmented actions `Â` of
the orbits (`TauCeti.Floer.augmentedAction`) and the curvature `R_K` of `K`. -/
theorem setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub {T₀ τ : ℝ}
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u)
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
    (hK : ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x))
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ q s t x, T₀ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x)
    (κ : ∀ q, OrbitCapClass a c (x q)) :
    ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      τ / 2 * (hu.index hσ hc hHs κ + (Module.finrank ℝ E / 2 : ℕ)) +
        ∑ q, q.endSign * augmentedAction τ hσ ha hc (hHs q) (x q) -
        ∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  have h := hu.setIntegral_floerEnergyDensity_eq_div_two_mul_index_add hσ ha hc
    (fun y b ↦ by rw [← ha, ← hc, hmon _ (hurewiczIntHom_mem_sphericalClasses y b)])
    hK hKH hH hHs hJ hJt hJe κ κ
  simp only [fun q ↦ augmentedAction_eq hσ ha hc (hHs q) hmon ⟨x q, κ q⟩]
  have hcast (m : ℤ) (n : ℕ) : (m : ℝ) = ((m - n : ℤ) : ℝ) + n := by
    push_cast
    ring
  exact h.trans
    (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg (τ / 2 * ·) (hcast _ _)) rfl) rfl)

end TauCeti.SmoothTwoForm.IsFloerPairOfPants
