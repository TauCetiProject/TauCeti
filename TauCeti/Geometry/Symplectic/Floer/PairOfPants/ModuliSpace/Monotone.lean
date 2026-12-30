/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Energy
import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical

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
* **The uniform estimate.** If every `H_q` has finitely many contractible orbits, then
  `E(u) - (τ / 2) I(u)` is bounded by a constant which depends on `K`, and not on `J`, on `u` or on
  its orbits. Nondegenerate orbits are finitely many
  (`SmoothTwoForm.IsNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField`, in
  the namespace `TauCeti`).
* **The energy ceiling.** So if `τ ≥ 0`, one constant bounds the energies of all Floer pairs of
  pants with `I(u) ≤ N`. The rigid counts of the pair-of-pants product and the one-dimensional
  moduli spaces behind its chain-level identities only involve Floer pairs of pants of index at
  most `1`, so on a positively monotone manifold compactness and gluing are needed only below one
  fixed energy.
* **The index is bounded below.** If `τ > 0`, then `I(u)` is at least a constant for all `u`, since
  the energy is nonnegative.

All three uniform statements are proved first for a family of perturbations `K_p` with the same
end Hamiltonians `H_q`, of which each is cylindrical beyond a height of its own, given one bound for
the integrated curvatures of all of them. The homotopies between the chain-level operations count
solutions for such families, and there the constant must not depend on `p`.

This is the geometric form of the torsor-level statements of
`TauCeti.Geometry.Symplectic.Floer.Cap.Monotone`. If the first Chern number vanishes on spheres
instead, the index does not see the class of `u`, and it gives no such ceiling.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPairOfPants.setIntegral_floerEnergyDensity_eq_div_two_mul_index_add`: the energy in terms
  of the index.
* `exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le`: the uniform estimate,
  and `exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_of_family` for
  families of perturbations.
* `exists_forall_setIntegral_floerEnergyDensity_le_of_index_le`: the energy ceiling, and
  `exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_family` for families.
* `exists_forall_le_index_of_isFloerPairOfPants`: the lower bound for the index, and
  `exists_forall_le_index_of_isFloerPairOfPants_of_family` for families.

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

variable [PathConnectedSpace M]

/-- The recapping law of the action, in the form taken by the torsor-level statements of
`TauCeti.Geometry.Symplectic.Floer.Cap.Monotone`. -/
private theorem action_vadd_eq_area_add {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b) (Ham : ℝ → M → ℝ)
    (x : contractiblePeriodicSolutions X 1) (B : SphericalPeriodGroup a c)
    (κ : OrbitCapClass a c x) :
    CappedOrbit.action hX hσ₁ hdσ ha Ham ⟨x, B +ᵥ κ⟩ =
      PeriodGroup.area _ _ B + CappedOrbit.action hX hσ₁ hdσ ha Ham ⟨x, κ⟩ :=
  (CappedOrbit.action_vadd _ _ _ _ _ _ _ _).trans (add_comm _ _)

/-- The recapping law of the grading, in the form taken by the torsor-level statements of
`TauCeti.Geometry.Symplectic.Floer.Cap.Monotone`. -/
private theorem grading_vadd_eq_two_mul_chern_add {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hσ : σ.IsSymplectic) {Ham : ℝ → M → ℝ}
    (hXH : ∀ t, σ.IsHamiltonianVectorField (Ham t) (X t)) (hHam : ∀ t, ContMDiff I 𝓘(ℝ) 2 (Ham t))
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (x : contractiblePeriodicSolutions X 1) (B : SphericalPeriodGroup a c)
    (κ : OrbitCapClass a c x) :
    CappedOrbit.grading hX hσ hXH hHam hc ⟨x, B +ᵥ κ⟩ =
      2 * PeriodGroup.chern _ _ B + CappedOrbit.grading hX hσ hXH hHam hc ⟨x, κ⟩ := by
  rw [← PeriodGroup.degree_apply, add_comm]
  exact CappedOrbit.grading_vadd _ _ _ _ _ _ _ _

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
  have hAv (q : Puncture) := action_vadd_eq_area_add (c := c)
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) ha (H q) (x q)
  have hμv (q : Puncture) := grading_vadd_eq_two_mul_chern_add (a := a)
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
    (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
    hc (x q)
  have h := add_sub_add_area_eq_div_two_mul_add_of_area_eq_mul_chern
    (SphericalPeriodGroup.area_eq_mul_chern_of_forall_hurewiczIntHom fun y b ↦ by
      rw [ha, hc, hτ])
    (a₁ := fun κ ↦ A .zero ⟨x .zero, κ⟩) (a₂ := fun κ ↦ A .one ⟨x .one, κ⟩)
    (a₀ := fun κ ↦ A .inf ⟨x .inf, κ⟩) (m₁ := fun κ ↦ μ .zero ⟨x .zero, κ⟩)
    (m₂ := fun κ ↦ μ .one ⟨x .one, κ⟩) (m₀ := fun κ ↦ μ .inf ⟨x .inf, κ⟩)
    (hAv .zero) (hμv .zero) (hAv .one) (hμv .one) (hAv .inf) (hμv .inf)
    (κ .zero) (r .zero) (κ .one) (r .one) (κ .inf) (r .inf) (hu.productClass κ)
  rw [hu.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action hσ.isNondegenerate ha hK
      hKH hH hHs hJ hJt hJe κ,
    h, Puncture.sum_univ, endSign_zero, endSign_one, endSign_inf]
  push_cast
  ring

end Identity

section Family

variable {P : Type*} {K : P → ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : P → ℝ} {B : ℝ}
  (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hτ : ∀ y b, sphereIntegralHom y hσ₁ hdσ b = τ * hσ.isNondegenerate.firstChernHom y b)
  (hK : ∀ p, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
    ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
      (uncurry fun z x ↦ K p (equivRealProdCLM.symm z) x v) (z, x))
  (hKH : ∀ p q w x, T₀ p ≤ q.endSign * (q.endCoord w).re →
    K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
  (hKB : ∀ p (u : ℝ × ℝ → M), |∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
    (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ B)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
  (hfin : ∀ q,
    (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1).Finite)

include hσ ha hc hτ hK hKH hKB hH hHs hfin

/-- **The energy is `τ / 2` times the index up to a constant, uniformly in a family of
perturbations.** Let `(M, σ)` be a closed connected symplectic manifold in which the integral of
`σ` over every sphere is `τ` times its first Chern number. Let `K_p` be smooth perturbations on the
pair of pants, where `p` ranges over any set, which are `H_q(t) dt` beyond some height `T₀(p)` on
every end `q`, for smooth one-periodic Hamiltonians `H_q` with finitely many contractible
one-periodic orbits. Only the `H_q` have to be the same for all `p`: the heights `T₀(p)` may be
unbounded. If one constant `B` bounds the integrated curvature of every `K_p` along every map, then
there is a constant `C` such that
`|E(u) - (τ / 2) (2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞))| ≤ C` for all `p`, all smooth
`J` tamed by `σ` and cylindrical far out on the ends, all contractible orbits `x_q` with cap classes
`κ_q`, and all Floer pairs of pants `u` for `K_p` and `J` with these orbits. -/
theorem exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_of_family :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ C : ℝ, ∀ (p : P) (T₁ : ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ (K p) J (fun q t ↦ (x q).val (q.endSign * t)) u),
        |(∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
            (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) u z) -
          τ / 2 * ((2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
            μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ : ℤ) : ℝ)| ≤ C := by
  intro μ
  have (q : Puncture) := (hfin q).to_subtype
  let A (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℝ :=
    CappedOrbit.action
      (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ₁ hdσ ha
      (H q) p
  have hAv (q : Puncture) := action_vadd_eq_area_add (c := c)
    (X := fun t ↦ σ.hamiltonianVectorField (H q t))
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) ha (H q)
  have hμv (q : Puncture) := grading_vadd_eq_two_mul_chern_add (a := a)
    (X := fun t ↦ σ.hamiltonianVectorField (H q t))
    (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
    (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp)) hc
  -- With finitely many orbits the topological energy is `τ / 2` times the index up to a constant.
  obtain ⟨C₁, hC₁⟩ := exists_forall_abs_sub_div_two_mul_le_of_area_eq_mul_chern
    (SphericalPeriodGroup.area_eq_mul_chern_of_forall_hurewiczIntHom fun y b ↦ by
      rw [ha, hc, hτ])
    (a₁ := fun i D ↦ A .zero ⟨i, D⟩) (a₂ := fun j D ↦ A .one ⟨j, D⟩)
    (a₀ := fun k D ↦ A .inf ⟨k, D⟩) (m₁ := fun i D ↦ μ .zero ⟨i, D⟩)
    (m₂ := fun j D ↦ μ .one ⟨j, D⟩) (m₀ := fun k D ↦ μ .inf ⟨k, D⟩)
    (hAv .zero) (hμv .zero) (hAv .one) (hμv .one) (hAv .inf) (hμv .inf)
  refine ⟨C₁ + B, fun p T₁ J Jq hJ hJt hJe x κ u hu ↦ ?_⟩
  rw [hu.setIntegral_floerEnergyDensity_eq_action_add_action_sub_action hσ.isNondegenerate ha (hK p)
    (T₀ := max (T₀ p) T₁)
    (fun q w x hw ↦ hKH p q w x ((le_max_left _ _).trans hw)) hH hHs hJ hJt
    (fun q s t x hs ↦ hJe q s t x ((le_max_right _ _).trans hs)) κ, sub_right_comm,
    show ∀ m₁ m₂ m₀ d : ℤ, d + m₁ + m₂ - m₀ = m₁ + m₂ - m₀ + d from fun _ _ _ _ ↦ by ring]
  exact (abs_sub _ _).trans (add_le_add (hC₁ (x .zero) (x .one) (x .inf) (κ .zero) (κ .one)
    (κ .inf) (hu.productClass κ)) (hKB p u))

/-- **The energy ceiling of a positively monotone manifold, uniform in a family of perturbations.**
In the setting of
`exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_of_family`, let `τ ≥ 0`.
For every index budget `N` there is one constant which bounds the energies of the Floer pairs of
pants of all the `K_p` with `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) ≤ N`, for all
contractible orbits, cap classes and admissible `J`. -/
theorem exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_family (hτ₀ : 0 ≤ τ)
    (N : ℤ) :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ C : ℝ, ∀ (p : P) (T₁ : ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ (K p) J (fun q t ↦ (x q).val (q.endSign * t)) u),
        2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ ≤ N →
        ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) u z ≤ C := by
  intro μ
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_of_family
      hσ ha hc hτ hK hKH hKB hH hHs hfin
  refine ⟨τ / 2 * N + C, fun p T₁ J Jq hJ hJt hJe x κ u hu hN ↦ ?_⟩
  linarith [(abs_le.1 (hC p T₁ J Jq hJ hJt hJe x κ u hu)).2,
    mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).2 hN) (div_nonneg hτ₀ zero_le_two)]

/-- **On a positively monotone manifold the index is bounded below, uniformly in a family of
perturbations.** In the setting of
`exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_of_family`, let `τ > 0`.
Then `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞)` is at least a constant for the Floer
pairs of pants of all the `K_p`, all contractible orbits and cap classes, and all admissible
`J`. -/
theorem exists_forall_le_index_of_isFloerPairOfPants_of_family (hτ₀ : 0 < τ) :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ m : ℤ, ∀ (p : P) (T₁ : ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ (K p) J (fun q t ↦ (x q).val (q.endSign * t)) u),
        m ≤ 2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ := by
  intro μ
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_of_family
      hσ ha hc hτ hK hKH hKB hH hHs hfin
  refine ⟨⌊-C / (τ / 2)⌋, fun p T₁ J Jq hJ hJt hJe x κ u hu ↦ Int.cast_le (R := ℝ).1 ?_⟩
  refine (Int.floor_le _).trans ((div_le_iff₀' (half_pos hτ₀)).2 ?_)
  linarith [(abs_le.1 (hC p T₁ J Jq hJ hJt hJe x κ u hu)).2,
    hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate hJt]

end Family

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
  (hfin : ∀ q,
    (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1).Finite)

include hσ ha hc hτ hK hKH hH hHs hfin

/-- **On a monotone manifold the energy of a Floer pair of pants is `τ / 2` times its index, up to a
uniform constant.** Let `(M, σ)` be a closed connected symplectic manifold in which the integral of
`σ` over every sphere is `τ` times its first Chern number. Let `K` be a smooth perturbation on the
pair of pants, equal to `H_q(t) dt` beyond the height `T₀` on every end `q`, for smooth one-periodic
Hamiltonians `H_q` with finitely many contractible one-periodic orbits, for example nondegenerate
ones. There is a constant `C` such that
`|E(u) - (τ / 2) (2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞))| ≤ C` for all smooth `J`
tamed by `σ` and cylindrical beyond some height `T₁` on every end, whatever `T₁`, all contractible
orbits `x_q` with cap classes `κ_q`, and all Floer pairs of pants `u` with these orbits. -/
theorem exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ C : ℝ, ∀ (T₁ : ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
        |(∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
            (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) -
          τ / 2 * ((2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
            μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ : ℤ) : ℝ)| ≤ C := by
  intro μ
  obtain ⟨B, -, hB⟩ :=
    hσ.isNondegenerate.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
      (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH (fun q ↦ (hHs q).of_le (by simp))
      isCompact_univ
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_of_family
      (P := Unit) (K := fun _ ↦ K) (T₀ := fun _ ↦ T₀) hσ ha hc hτ (fun _ ↦ hK) (fun _ ↦ hKH)
      (fun _ u ↦ hB u (mapsTo_univ _ _)) hH hHs hfin
  exact ⟨C, hC ()⟩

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
    ∃ C : ℝ, ∀ (T₁ : ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
        2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ ≤ N →
        ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤ C := by
  intro μ
  obtain ⟨B, -, hB⟩ :=
    hσ.isNondegenerate.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
      (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH (fun q ↦ (hHs q).of_le (by simp))
      isCompact_univ
  obtain ⟨C, hC⟩ := exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_family
    (P := Unit) (K := fun _ ↦ K) (T₀ := fun _ ↦ T₀) hσ ha hc hτ (fun _ ↦ hK) (fun _ ↦ hKH)
    (fun _ u ↦ hB u (mapsTo_univ _ _)) hH hHs hfin hτ₀ N
  exact ⟨C, hC ()⟩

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
    ∃ m : ℤ, ∀ (T₁ : ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ K J (fun q t ↦ (x q).val (q.endSign * t)) u),
        m ≤ 2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ := by
  intro μ
  obtain ⟨B, -, hB⟩ :=
    hσ.isNondegenerate.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm
      (fun z hz x v ↦ (hK z hz x v).of_le (by simp)) hKH hH (fun q ↦ (hHs q).of_le (by simp))
      isCompact_univ
  obtain ⟨m, hm⟩ := exists_forall_le_index_of_isFloerPairOfPants_of_family
    (P := Unit) (K := fun _ ↦ K) (T₀ := fun _ ↦ T₀) hσ ha hc hτ (fun _ ↦ hK) (fun _ ↦ hKH)
    (fun _ u ↦ hB u (mapsTo_univ _ _)) hH hHs hfin hτ₀
  exact ⟨m, hm ()⟩

end Uniform

end TauCeti.SmoothTwoForm
