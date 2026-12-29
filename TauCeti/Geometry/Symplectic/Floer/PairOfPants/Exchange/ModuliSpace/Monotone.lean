/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.ModuliSpace.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.CompactCore
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The energy ceiling for the input-exchange family in a monotone manifold

The graded commutativity of the pair-of-pants product compares the counts of Floer pairs of pants at
the two ends of the input-exchange family `K_c = TauCeti.Floer.exchangePerturbation H c`,
`0 ≤ c ≤ 1`, whose member `K_c` has its output end recentred at `c`. The comparison needs
compactness of the parametrized moduli spaces, hence one bound for the energies of all solutions of
bounded index, uniformly in `c`. This file proves the bound on a closed symplectic manifold in which
the area of every spherical class is `τ` times its first Chern number.

* **The uniform estimate for recentred output ends.** Suppose that each `H_q` has finitely many
  contractible one-periodic orbits, for example nondegenerate ones. Then one constant bounds

  `|E(u) + ∫_S R_K(u) - (τ / 2) (ind(u) + n)|`

  for all `|c| ≤ 1`, all smooth Floer data `K`, `J` which are `H_q(t) dt` and `J_q(t)` far out on
  the input ends and on the output end recentred at `c`, and all Floer pairs of pants `u` recentred
  at `c` with contractible orbits
  (`TauCeti.SmoothTwoForm.IsRecenteredFloerPairOfPants`). The constant depends only on the `H_q`.
* **The input-exchange family.** For the data `K_c + δ_p` with perturbations `δ_p` on the core,
  parametrized by a compact set, as used to make the moduli spaces regular, the integrated
  curvature is bounded uniformly in `c` and `p`. So one constant bounds
  `|E(u) - (τ / 2) (ind(u) + n)|` for all members. If `τ ≥ 0`, the energies of all solutions of
  index at most `N` have one common bound; if `τ > 0`, the index of all solutions is bounded below.

The homotopy of chain maps behind the commutativity counts solutions of index `-1` in the family,
and its defining identity comes from those of index `0`, so on a positively monotone manifold
compactness and gluing are needed only below one fixed energy.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_forall_abs_setIntegral_floerEnergyDensity_add_curvature_sub_div_two_mul_index_le`:
  the uniform estimate for recentred output ends.
* `exists_forall_abs_setIntegral_floerEnergyDensity_exchangePerturbation_sub_div_two_mul_index_le`:
  the uniform estimate along the input-exchange family.
* `exists_forall_setIntegral_floerEnergyDensity_exchangePerturbation_add_le_of_index_le`: the energy
  ceiling along the input-exchange family.
* `exists_forall_le_index_of_exchangePerturbation_add`: the lower bound for the index.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 12.1, on the monotone case, and Section 8.1, on
  Hamiltonian perturbations and their curvature.
-/

public section

open Complex Function MeasureTheory Set AlgebraicTopology HomotopyGroup
  TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {ch : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ} {τ : ℝ}

variable (hσ : σ.IsSymplectic)
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hch : ∀ y b, ch (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * ch s)
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  (hfin : ∀ q,
    (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1).Finite)

include ha hmon hH hfin

/-- **On a monotone manifold the energy and the integrated curvature of a recentred Floer pair of
pants add up to `τ / 2` times its index, up to a constant which depends only on the end
Hamiltonians.** Let `(M, σ)` be a closed symplectic manifold of dimension `2n` in which
the area of every spherical class is `τ` times its first Chern number, and let `H_q` be smooth
one-periodic Hamiltonians with finitely many contractible one-periodic orbits. There is a constant
`C` such that `|E(u) + ∫_S R_K(u) - (τ / 2) (ind(u) + n)| ≤ C` for all `c` with `|c| ≤ 1`, all
smooth `K` and all smooth `J` tamed by `σ` which beyond some heights are `H_q(t) dt` and `J_q(t)` on
the input ends and on the output end recentred at `c`, and all Floer pairs of pants `u` recentred at
`c` with contractible orbits. -/
theorem exists_forall_abs_setIntegral_floerEnergyDensity_add_curvature_sub_div_two_mul_index_le :
    ∃ C : ℝ, ∀ (c : ℝ) (hc : |c| ≤ 1) (K : ℂ → M → ℂ →L[ℝ] ℝ) (T₀ T₁ : ℝ)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
        ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
          (uncurry fun z x ↦ K (equivRealProdCLM.symm z) x v) (z, x)) →
      (∀ q ≠ .inf, ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
        K w x = H q (q.endCoord w).im x • q.endAngularForm w) →
      (∀ w x, T₀ ≤ -(Puncture.inf.endCoord w).re →
        K (w + c) x = H .inf (Puncture.inf.endCoord w).im x • Puncture.inf.endAngularForm w) →
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q ≠ .inf, ∀ s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      (∀ s t x, T₁ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a ch (x q)) (u : ℝ × ℝ → M)
        (hu : IsRecenteredFloerPairOfPants σ c K J (fun q ↦ (x q).val) u),
        |(∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
            (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) +
          (∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
            (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) z (u z)) -
          τ / 2 * (hu.index hσ hch hHs hc κ + (Module.finrank ℝ E / 2 : ℕ))| ≤ C := by
  have (q : Puncture) := (hfin q).to_subtype
  choose C hC using fun q ↦
    Finite.exists_le fun x ↦ |augmentedAction τ hσ ha hch (hHs q) x|
  refine ⟨∑ q, C q, fun c hc K T₀ T₁ J Jq hK hKH hKH' hJ hJt hJe hJe' x κ u hu ↦ ?_⟩
  rw [hu.setIntegral_floerEnergyDensity_eq_mul_index_add_sum_augmentedAction_sub hσ hch hHs hc ha
    hmon hK hKH hKH' hH hJ hJt hJe hJe' κ, sub_add_cancel, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [abs_mul, abs_endSign, one_mul]
  exact hC q (x q)

/-! ### The input-exchange family with core perturbations -/

section Exchange

variable {E' G' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace G']
  {I' : ModelWithCorners ℝ E' G'} [TopologicalSpace N] [ChartedSpace G' N] [IsManifold I' 1 N]
  {δs δt : N → ℝ × ℝ → M → ℝ}
  (hδs : ContMDiff ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
  (hδt : ContMDiff ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
  {A : Set N} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
  (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
  (hU3 : ∀ z ∈ U, ‖equivRealProdCLM.symm z‖ < 3)
  (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)

include hδs hδt hA hD hU hDU hcore hU3 hs ht

/-- **On a monotone manifold the energy along the input-exchange family is `τ / 2` times the index,
up to a uniform constant.** Let `(M, σ)` be a closed symplectic manifold of dimension `2n`
in which the area of every spherical class is `τ` times its first Chern number, and let `H_q` be
smooth one-periodic Hamiltonians with finitely many contractible one-periodic orbits. Let
`δ_p = δ_{p,s} ds + δ_{p,t} dt` be a smooth family of perturbations, for parameters `p` in a compact
set `A`, vanishing off a compact set `D` in the core of `S`: it is contained in an open set `U` of
the disc `|w| < 3` on which the signed longitudinal coordinate of every end is at most `1`. There is
a constant `C` such that `|E(u) - (τ / 2) (ind(u) + n)| ≤ C` for all `p ∈ A`, all `c ∈ [0, 1]`, all
smooth `J` tamed by `σ` which beyond some height are `J_q(t)` on the input ends and on the output
end recentred at `c`, and all Floer pairs of pants `u` recentred at `c` for `K_c + δ_p` and `J` with
contractible orbits. -/
theorem
    exists_forall_abs_setIntegral_floerEnergyDensity_exchangePerturbation_sub_div_two_mul_index_le :
    ∃ C : ℝ, ∀ p ∈ A, ∀ (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (T₁ : ℝ)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q ≠ .inf, ∀ s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      (∀ s t x, T₁ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a ch (x q)) (u : ℝ × ℝ → M)
        (hu : IsRecenteredFloerPairOfPants σ c
          (fun w y ↦ exchangePerturbation H c w y + perturbationOfComponents (δs p) (δt p) w y) J
          (fun q ↦ (x q).val) u),
        |(∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
            (fun z y ↦ exchangePerturbation H c (equivRealProdCLM.symm z) y 1 + δs p z y)
            (fun z y ↦ exchangePerturbation H c (equivRealProdCLM.symm z) y Complex.I +
              δt p z y) u z) -
          τ / 2 * (hu.index hσ hch hHs ((abs_of_nonneg hc₀).trans_le hc₁) κ +
            (Module.finrank ℝ E / 2 : ℕ))| ≤ C := by
  have hHs₁ (q : Puncture) := (hHs q).of_le (m := 1) (by simp)
  choose B hB using fun q ↦
    (hH q).exists_bound_of_continuous_uncurry one_ne_zero (hHs q).continuous
  obtain ⟨C₁, hC₁⟩ :=
    exists_forall_abs_setIntegral_floerEnergyDensity_add_curvature_sub_div_two_mul_index_le
      hσ ha hch hmon hH hHs hfin
  obtain ⟨C₂, hC₂, hcurv⟩ := hσ.isNondegenerate
    |>.exists_lintegral_enorm_hamiltonianCurvature_exchangePerturbation_add_le hH hHs₁ hB
      (hδs.of_le (by simp)) (hδt.of_le (by simp)) hA hD isCompact_univ hU hDU hcore hU3 hs ht
  refine ⟨C₁ + ((∑ q, B q) + C₂), fun p hp c hc₀ hc₁ T₁ J Jq hJ hJt hJe hJe' x κ u hu ↦ ?_⟩
  have hB₀ : 0 ≤ (∑ q, B q) + C₂ :=
    add_nonneg (Finset.sum_nonneg fun q _ ↦ (norm_nonneg _).trans (hB q 0 (u 0))) hC₂
  have hslice : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ) × M ↦ ((p, q.1), q.2)) :=
    (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd
  have hsU (z : ℝ × ℝ) (hz : z ∉ U) := hs p hp z (hz <| hDU ·)
  have htU (z : ℝ × ℝ) (hz : z ∉ U) := ht p hp z (hz <| hDU ·)
  have h := hC₁ c ((abs_of_nonneg hc₀).trans_le hc₁) _ 2 T₁ J Jq
    (fun z hz ↦ contMDiffAt_exchangePerturbation_add_perturbationOfComponents hH hHs c
      (δs := δs p) (δt := δt p) (hδs.comp hslice) (hδt.comp hslice) hz)
    (fun q hq w y hw ↦ exchangePerturbation_add_perturbationOfComponents_eq_smul_endAngularForm
      hc₀ hc₁ hq (fun z hz ↦ hcore z hz q) hsU htU hw y)
    (fun w y hw ↦ exchangePerturbation_add_perturbationOfComponents_add_eq_smul_endAngularForm
      hc₀ hc₁ hU3 hsU htU hw y) hJ hJt hJe hJe' x κ u hu
  simp only [_root_.add_apply, perturbationOfComponents_apply, one_re, one_im, I_re, I_im, one_mul,
    zero_mul, add_zero, zero_add, ContinuousLinearEquiv.apply_symm_apply] at h
  -- The integrated curvature is at most the constant of the family.
  have hR := (eNorm_integral_le_lintegral_eNorm _).trans
    ((setLIntegral_le_lintegral thricePuncturedSphereReal _).trans
      (hcurv p hp c ⟨hc₀, hc₁⟩ u fun _ _ ↦ mem_univ _))
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hB₀] at hR
  rw [abs_le] at h hR ⊢
  constructor <;> linarith [h.1, h.2, hR.1, hR.2]

/-- **The energy ceiling along the input-exchange family.** In the setting of
`exists_forall_abs_setIntegral_floerEnergyDensity_exchangePerturbation_sub_div_two_mul_index_le`,
let `τ ≥ 0`. For every index budget `N` one constant bounds the energies of all Floer pairs of pants
of index at most `N` with contractible orbits, for all members `K_c + δ_p`, `c ∈ [0, 1]`, `p ∈ A`,
of the family and all admissible `J`. -/
theorem exists_forall_setIntegral_floerEnergyDensity_exchangePerturbation_add_le_of_index_le
    (hτ : 0 ≤ τ) (N : ℤ) :
    ∃ C : ℝ, ∀ p ∈ A, ∀ (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (T₁ : ℝ)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q ≠ .inf, ∀ s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      (∀ s t x, T₁ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a ch (x q)) (u : ℝ × ℝ → M)
        (hu : IsRecenteredFloerPairOfPants σ c
          (fun w y ↦ exchangePerturbation H c w y + perturbationOfComponents (δs p) (δt p) w y) J
          (fun q ↦ (x q).val) u),
        hu.index hσ hch hHs ((abs_of_nonneg hc₀).trans_le hc₁) κ ≤ N →
        ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z y ↦ exchangePerturbation H c (equivRealProdCLM.symm z) y 1 + δs p z y)
          (fun z y ↦ exchangePerturbation H c (equivRealProdCLM.symm z) y Complex.I +
            δt p z y) u z ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_setIntegral_floerEnergyDensity_exchangePerturbation_sub_div_two_mul_index_le
      hσ ha hch hmon hH hHs hfin hδs hδt hA hD hU hDU hcore hU3 hs ht
  refine ⟨τ / 2 * (N + (Module.finrank ℝ E / 2 : ℕ)) + C,
    fun p hp c hc₀ hc₁ T₁ J Jq hJ hJt hJe hJe' x κ u hu hN ↦ ?_⟩
  linarith [(abs_le.1 (hC p hp c hc₀ hc₁ T₁ J Jq hJ hJt hJe hJe' x κ u hu)).2,
    mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ).2 hN) (div_nonneg hτ zero_le_two)]

/-- **On a positively monotone manifold the index is bounded below along the input-exchange
family.** In the setting of
`exists_forall_abs_setIntegral_floerEnergyDensity_exchangePerturbation_sub_div_two_mul_index_le`,
let `τ > 0`. Since the energy is nonnegative, the index of all Floer pairs of pants with
contractible orbits, for all members `K_c + δ_p`, `c ∈ [0, 1]`, `p ∈ A`, of the family and all
admissible `J`, is at least a constant. -/
theorem exists_forall_le_index_of_exchangePerturbation_add (hτ : 0 < τ) :
    ∃ m : ℤ, ∀ p ∈ A, ∀ (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (T₁ : ℝ)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q ≠ .inf, ∀ s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      (∀ s t x, T₁ ≤ s → J (positiveEndChart .inf (s, t) + (c, 0)) x = Jq .inf t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a ch (x q)) (u : ℝ × ℝ → M)
        (hu : IsRecenteredFloerPairOfPants σ c
          (fun w y ↦ exchangePerturbation H c w y + perturbationOfComponents (δs p) (δt p) w y) J
          (fun q ↦ (x q).val) u),
        m ≤ hu.index hσ hch hHs ((abs_of_nonneg hc₀).trans_le hc₁) κ := by
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_setIntegral_floerEnergyDensity_exchangePerturbation_sub_div_two_mul_index_le
      hσ ha hch hmon hH hHs hfin hδs hδt hA hD hU hDU hcore hU3 hs ht
  refine ⟨⌊-C / (τ / 2)⌋ - (Module.finrank ℝ E / 2 : ℕ),
    fun p hp c hc₀ hc₁ T₁ J Jq hJ hJt hJe hJe' x κ u hu ↦ ?_⟩
  rw [sub_le_iff_le_add, ← Int.cast_le (R := ℝ)]
  refine (Int.floor_le _).trans ((div_le_iff₀' (half_pos hτ)).2 ?_)
  have hE := hu.setIntegral_floerEnergyDensity_nonneg hσ.isNondegenerate hJt
  simp only [_root_.add_apply, perturbationOfComponents_apply, one_re, one_im, I_re, I_im, one_mul,
    zero_mul, add_zero, zero_add, ContinuousLinearEquiv.apply_symm_apply] at hE
  rw [Int.cast_add, Int.cast_natCast]
  linarith [(abs_le.1 (hC p hp c hc₀ hc₁ T₁ J Jq hJ hJt hJe hJe' x κ u hu)).2]

end Exchange

end TauCeti.SmoothTwoForm
