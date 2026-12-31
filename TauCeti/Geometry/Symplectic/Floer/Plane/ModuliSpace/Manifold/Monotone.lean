/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModuliSpace.Manifold.Index
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Cylindrical

/-!
# The energy ceiling for Floer planes in a monotone manifold

A closed symplectic manifold `(M, σ)` is *spherically monotone* with constant `τ` if the area of
every spherical class is `τ` times its first Chern number, and *positively* monotone if `τ > 0`. Let
`K` and `J` be smooth Floer data on the PSS plane `p` with end sign `ε = ±1`, equal to `H(t) dt` and
`J_e(t)` far out on the end, with `J` tamed by `σ`. Let `2n` be the dimension of `M`. For Floer
planes `u` (`TauCeti.SmoothTwoForm.IsFloerPlane`) with contractible asymptotic orbits this file
proves the following. The asymptotic loop of every Floer plane is a contractible orbit
(`TauCeti.SmoothTwoForm.IsFloerPlane.mem_contractiblePeriodicSolutions`), so this covers all Floer
planes.

* **The index determines the energy up to the curvature term.** If `x` is the orbit of `u` and
  `ind(u) = n + ε μ(x, κ_u)` is its index (`TauCeti.SmoothTwoForm.IsFloerPlane.index`), then

  `E(u) = (τ / 2) (ind(u) - n) + ε Â(x) - ∫ R_K(u)`,

  where `Â(x) = A(x, κ) - (τ / 2) μ(x, κ)` is the augmented action of `x`
  (`TauCeti.Floer.augmentedAction`), which does not depend on the cap class `κ`.
* **The index determines the energy up to a constant.** The curvature term is bounded uniformly in
  `u`. So if `H` has finitely many contractible one-periodic orbits, `E(u) - (τ / 2) ind(u)` is
  bounded uniformly over all Floer planes, all their orbits and all `J`. Nondegenerate orbits are
  finitely many
  (`SmoothTwoForm.IsNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField`, in
  the namespace `TauCeti`).
* **The energy ceiling.** So if `τ ≥ 0`, one constant bounds the energies of all Floer planes of
  index at most `N`. The Piunikhin–Salamon–Schwarz maps and their chain-level identities only
  involve planes of bounded index, so on a positively monotone manifold compactness and gluing are
  needed only below one fixed energy.
* **The index is bounded below.** If `τ > 0`, then `ind(u)` is at least a constant for all `u`,
  since the energy is nonnegative.

These are the counterparts for planes of the results of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone`. A plane has only one end, and
its own cap class, so there is no reference cap class and `M` need not be connected.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsFloerPlane.integral_floerEnergyDensity_eq_div_two_mul_index_add`: the energy in
  terms of the index.
* `exists_forall_abs_integral_floerEnergyDensity_sub_div_two_mul_index_le`: the uniform estimate.
* `exists_forall_integral_floerEnergyDensity_le_of_index_le`: the energy ceiling.
* `exists_forall_le_index_of_isFloerPlane`: the lower bound for the index.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the monotone case.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1 (Floer homology of monotone symplectic manifolds).
-/

public section

open Complex Function MeasureTheory Set AlgebraicTopology HomotopyGroup
open TauCeti.Complex (realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M} {p : PSSPlane}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ τ : ℝ}

variable (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s)
  (hK : ∀ v : ℂ, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v))
  (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
    K w x = H (p.endCoord w).im x • p.endAngularForm w)
  (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))

include hmon hK hKH hH

/-- **On a monotone manifold the index of a Floer plane determines its energy, up to the curvature
term.** Let `(M, σ)` be a closed symplectic manifold of dimension `2n` in which the area of every
spherical class is `τ` times its first Chern number. Let `K` and `J` be smooth Floer data on the PSS
plane `p` with end sign `ε`, equal beyond the height `T₀` of its end to `H(t) dt`, for a smooth
one-periodic Hamiltonian `H`, and to `J_e(t)`, with `J` tamed by `σ`. The energy of a Floer plane
`u` whose asymptotic loop is a contractible one-periodic orbit `x` of `H` is
`(τ / 2) (ind(u) - n) + ε Â(x) - ∫ R_K(u)`, with the augmented action `Â` of the orbit
(`TauCeti.Floer.augmentedAction`) and the curvature `R_K` of `K`. -/
theorem IsFloerPlane.integral_floerEnergyDensity_eq_div_two_mul_index_add
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M}
    {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
    (hu : IsFloerPlane σ p K J x.val u)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x))
    (hJe : ∀ ζ : ℝ × ℝ, T₀ ≤ p.endSign * ζ.1 → ∀ y,
      J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y) :
    ∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z =
      τ / 2 * (hu.index a hσ hc hHs - (Module.finrank ℝ E / 2 : ℕ)) +
        p.endSign * augmentedAction τ hσ ha hc hHs x -
        ∫ z, σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  rw [hu.integral_floerEnergyDensity_eq_endSign_mul_action c hσ.isNondegenerate ha hK hKH hH hHs hJ
      hJt hJe, augmentedAction_eq hσ ha hc hHs hmon ⟨x, hu.capClass a c⟩, hu.cast_index a hσ hc hHs]
  ring

variable (hfin : (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1).Finite)

include ha hfin

/-- **On a monotone manifold the energy of a Floer plane is `τ / 2` times its index, up to a uniform
constant.** Let `(M, σ)` be a closed symplectic manifold in which the area of every spherical class
is `τ` times its first Chern number. Let `K` be a smooth perturbation on the PSS plane `p`, equal to
`H(t) dt` beyond the height `T₀` of its end, for a smooth one-periodic Hamiltonian `H` with finitely
many contractible one-periodic orbits, for example nondegenerate ones. There is a constant `C` such
that `|E(u) - (τ / 2) ind(u)| ≤ C` for all smooth `J` tamed by `σ` and cylindrical beyond some
height `T₁` of the end, whatever `T₁`, all contractible orbits `x`, and all Floer planes `u` with
asymptotic loop `x`. -/
theorem exists_forall_abs_integral_floerEnergyDensity_sub_div_two_mul_index_le :
    ∃ C : ℝ, ∀ (T₁ : ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (univ ×ˢ (extChartAt I α).target)) →
      (∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ ζ : ℝ × ℝ, T₁ ≤ p.endSign * ζ.1 → ∀ y,
        J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y) →
      ∀ (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
        (u : ℝ × ℝ → M) (hu : IsFloerPlane σ p K J x.val u),
        |(∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) -
          τ / 2 * hu.index a hσ hc hHs| ≤ C := by
  have := hfin.to_subtype
  -- With finitely many orbits the augmented actions are bounded.
  obtain ⟨A, hA⟩ := (finite_range fun x ↦ |augmentedAction τ hσ ha hc hHs x|).bddAbove
  obtain ⟨B, -, hB⟩ := hσ.isNondegenerate
    |>.exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm
      ((hK 1).of_le (by simp)) ((hK Complex.I).of_le (by simp)) hKH hH (hHs.of_le (by simp))
      isCompact_univ
  refine ⟨|τ / 2 * (Module.finrank ℝ E / 2 : ℕ)| + A + B, fun T₁ J Jₑ hJ hJt hJe x u hu ↦ ?_⟩
  rw [hu.integral_floerEnergyDensity_eq_div_two_mul_index_add hσ ha hc hmon hK
    (T₀ := max T₀ T₁) (fun w x hw h ↦ hKH w x hw ((le_max_left _ _).trans h)) hH hHs hJ hJt
    (fun ζ h ↦ hJe ζ ((le_max_right _ _).trans h))]
  have hAx : |p.endSign * augmentedAction τ hσ ha hc hHs x| ≤ A := by
    rw [abs_mul, abs_endSign, one_mul]
    exact hA (mem_range_self x)
  calc _ = |-(τ / 2 * (Module.finrank ℝ E / 2 : ℕ)) +
        p.endSign * augmentedAction τ hσ ha hc hHs x -
        ∫ z, σ.hamiltonianCurvature (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z)| := by
        congr 1
        ring
    _ ≤ _ := (abs_sub _ _).trans <| add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_neg _).le hAx)) (hB u fun _ ↦ mem_univ _)

/-- **The energy ceiling of a positively monotone manifold, for planes.** In the setting of
`exists_forall_abs_integral_floerEnergyDensity_sub_div_two_mul_index_le`, let `τ ≥ 0`. For every
index budget `N` there is one constant which bounds the energies of all Floer planes of index at
most `N`, for all contractible orbits and all admissible `J`. -/
theorem exists_forall_integral_floerEnergyDensity_le_of_index_le (hτ : 0 ≤ τ) (N : ℤ) :
    ∃ C : ℝ, ∀ (T₁ : ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (univ ×ˢ (extChartAt I α).target)) →
      (∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ ζ : ℝ × ℝ, T₁ ≤ p.endSign * ζ.1 → ∀ y,
        J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y) →
      ∀ (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
        (u : ℝ × ℝ → M) (hu : IsFloerPlane σ p K J x.val u), hu.index a hσ hc hHs ≤ N →
        ∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z ≤ C := by
  obtain ⟨C, hC⟩ := exists_forall_abs_integral_floerEnergyDensity_sub_div_two_mul_index_le hσ ha hc
    hmon hK hKH hH hHs hfin
  refine ⟨τ / 2 * N + C, fun T₁ J Jₑ hJ hJt hJe x u hu hN ↦ ?_⟩
  linarith [(abs_le.1 (hC T₁ J Jₑ hJ hJt hJe x u hu)).2,
    mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).2 hN) (div_nonneg hτ zero_le_two)]

/-- **On a positively monotone manifold the index of Floer planes is bounded below.** In the setting
of `exists_forall_abs_integral_floerEnergyDensity_sub_div_two_mul_index_le`, let `τ > 0`. Since the
energy is nonnegative, the index is at least a constant for all Floer planes, all contractible
orbits and all admissible `J`. -/
theorem exists_forall_le_index_of_isFloerPlane (hτ : 0 < τ) :
    ∃ m : ℤ, ∀ (T₁ : ℝ) (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jₑ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (univ ×ˢ (extChartAt I α).target)) →
      (∀ z x, (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ ζ : ℝ × ℝ, T₁ ≤ p.endSign * ζ.1 → ∀ y,
        J (realChart p.cylindricalEndLift ζ) y = Jₑ ζ.2 y) →
      ∀ (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1)
        (u : ℝ × ℝ → M) (hu : IsFloerPlane σ p K J x.val u), m ≤ hu.index a hσ hc hHs := by
  obtain ⟨C, hC⟩ := exists_forall_abs_integral_floerEnergyDensity_sub_div_two_mul_index_le hσ ha hc
    hmon hK hKH hH hHs hfin
  refine ⟨⌊-C / (τ / 2)⌋, fun T₁ J Jₑ hJ hJt hJe x u hu ↦ Int.cast_le (R := ℝ).1 ?_⟩
  refine (Int.floor_le _).trans ((div_le_iff₀' (half_pos hτ)).2 ?_)
  have hE : 0 ≤ ∫ z, σ.floerEnergyDensity (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z :=
    integral_nonneg fun z ↦ hu.floerEnergyDensity_nonneg hσ.isNondegenerate z (hJt z _)
  linarith [(abs_le.1 (hC T₁ J Jₑ hJ hJt hJe x u hu)).2]

end TauCeti.SmoothTwoForm
