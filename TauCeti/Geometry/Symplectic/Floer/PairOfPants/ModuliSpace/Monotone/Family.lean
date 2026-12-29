/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical

/-!
# The energy ceiling for families of pairs of pants in a monotone manifold

Let `(M, σ)` be a closed connected symplectic manifold in which the integral of `σ` over every
sphere is `τ` times its first Chern number. The identities between chain-level operations of
Hamiltonian Floer theory are proved by counting pairs `(p, u)` of a parameter `p` and a Floer pair
of pants `u` for perturbation data depending on `p`. On a positively monotone manifold only the
solutions below one energy matter, provided the bound of the energy by the index does not depend on
`p`. This file proves such bounds for two kinds of families, from the general statement in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ModuliSpace.Monotone`.

* **Compact families with fixed ends.** The perturbations `K_p` depend smoothly on `p`, and for `p`
  in a compact set they are `H_q(t) dt` beyond one height on every end `q`. Such families compare
  two choices of the perturbation with the same end Hamiltonians.
* **Continuation necks.** Let `K_L`, for `L ∈ ℝ³`, be the pair-of-pants perturbation which passes on
  every end `q` from the inner Hamiltonian `G_q` to the outer Hamiltonian `H_q` across a neck at the
  height `L_q` (`TauCeti.Floer.pairOfPantsContinuationPerturbation`), and let `δ_p` be perturbations
  over a compact part of the core of the pair of pants, depending smoothly on a parameter `p` in a
  compact set. For `K_L + δ_p` the bounds are uniform in `p` and in `L`, which ranges over all of
  `ℝ³`, although the height beyond which `K_L` is `H_q(t) dt` is unbounded. This family shows that
  continuation maps intertwine the pair-of-pants products of `G` and of `H`, and its solutions break
  as `L_q → ∞`.

The index of a Floer pair of pants `u` enters as
`I(u) = 2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞)`, for cap classes `κ_q` of its orbits
`x_q`. The orbits are those of the `H_q`. Only these have to be finite in number; nothing is assumed
about the orbits of the `G_q`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_isCompact`: the energy ceiling
  for compact families with fixed ends.
* `exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_pantsContinuation`: the energy
  ceiling for the continuation family.
* `exists_forall_le_index_of_isFloerPairOfPants_of_pantsContinuation`: the lower bound for the index
  in the continuation family.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524, on the monotone case.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] [PathConnectedSpace M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {G H : Puncture → ℝ → M → ℝ} {τ : ℝ}
  {E' F' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace F']
  {I' : ModelWithCorners ℝ E' F'} [TopologicalSpace N] [ChartedSpace F' N] [IsManifold I' 1 N]
  {A : Set N}

/-- **The energy ceiling for a compact family of perturbations with fixed ends.** Let `(M, σ)` be a
closed connected symplectic manifold in which the integral of `σ` over every sphere is `τ ≥ 0` times
its first Chern number. Let `K_p` be perturbations on the pair of pants which are smooth jointly in
the parameter `p` and the points of the pair of pants and of `M`. Let `A` be a compact set of
parameters, and suppose that for `p ∈ A` the perturbation `K_p` is `H_q(t) dt` beyond one height
`T₀` on every end `q`, for smooth one-periodic Hamiltonians `H_q` with finitely many contractible
one-periodic orbits. Then for every `n` one constant bounds the energies of the Floer pairs of pants
of all the `K_p`, `p ∈ A`, with `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) ≤ n`, for all
smooth `J` tamed by `σ` and cylindrical far out on the ends, all contractible orbits `x_q` and all
cap classes `κ_q`. -/
theorem exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_isCompact
    {K : N → ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val}
    {hdσ : mextDeriv σ.val = 0}
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hτ : ∀ y b, sphereIntegralHom y hσ₁ hdσ b = τ * hσ.isNondegenerate.firstChernHom y b)
    (hK : ∀ p, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun r : (N × (ℝ × ℝ)) × M ↦ K r.1.1 (equivRealProdCLM.symm r.1.2) r.2 v) ((p, z), x))
    (hA : IsCompact A)
    (hKH : ∀ p ∈ A, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    (hfin : ∀ q,
      (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1).Finite)
    (hτ₀ : 0 ≤ τ) (n : ℤ) :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ C : ℝ, ∀ p ∈ A, ∀ (T₁ : ℝ)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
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
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ ≤ n →
        ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ K p (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K p (equivRealProdCLM.symm z) x Complex.I) u z ≤ C := by
  intro μ
  obtain ⟨B, -, hB⟩ := hσ.isNondegenerate
    |>.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact
      (H := fun _ ↦ H) (fun p z hz x v ↦ (hK p z hz x v).of_le (by simp)) hA hKH (fun _ _ ↦ hH)
      (fun _ _ q ↦ (hHs q).of_le (by simp)) isCompact_univ
  obtain ⟨C, hC⟩ := exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_family
    (P := A) (K := fun p ↦ K p) (T₀ := fun _ ↦ T₀) hσ ha hc hτ
    (fun p z hz x v ↦ (hK p z hz x v).comp (z, x)
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd).contMDiffAt)
    (fun p ↦ hKH p p.property) (fun p u ↦ hB p p.property u (mapsTo_univ _ _)) hH hHs hfin hτ₀ n
  exact ⟨C, fun p hp ↦ hC ⟨p, hp⟩⟩

section Continuation

variable {δs δt : N → ℝ × ℝ → M → ℝ} {Y U : Set (ℝ × ℝ)}
  (hσ : σ.IsSymplectic) {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hτ : ∀ y b, sphereIntegralHom y hσ₁ hdσ b = τ * hσ.isNondegenerate.firstChernHom y b)
  (hG : ∀ q, Periodic (G q) 1)
  (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (G q)))
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
  (hfin : ∀ q,
    (contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1).Finite)
  (hδs : ContMDiff ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (fun r : (N × (ℝ × ℝ)) × M ↦ δs r.1.1 r.1.2 r.2))
  (hδt : ContMDiff ((I'.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
    (fun r : (N × (ℝ × ℝ)) × M ↦ δt r.1.1 r.1.2 r.2))
  (hA : IsCompact A) (hY : IsCompact Y) (hU : IsOpen U) (hYU : Y ⊆ U)
  (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
  (hs : ∀ p ∈ A, ∀ z ∉ Y, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ Y, δt p z = 0)

include hσ hG hGs hH hHs hδs hδt hA hY hU hYU hcore hs ht in
omit [I.Boundaryless] [T2Space M] [PathConnectedSpace M] in
/-- The data `K_L + δ_p`, `L ∈ ℝ³`, `p ∈ A`, form a family as in
`exists_forall_abs_setIntegral_floerEnergyDensity_sub_div_two_mul_index_le_of_family`: each is
smooth and cylindrical far out on the ends, and one constant bounds all the integrated
curvatures. -/
private theorem pantsContinuation_family_hypotheses :
    (∀ p : (Puncture → ℝ) × A, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞)
        (uncurry fun z x ↦
          (pairOfPantsContinuationPerturbation G H p.1 (equivRealProdCLM.symm z) x +
            perturbationOfComponents (δs p.2) (δt p.2) (equivRealProdCLM.symm z) x) v) (z, x)) ∧
    (∀ (p : (Puncture → ℝ) × A) (q : Puncture) (w : ℂ) (x : M),
      2 + ∑ r, |p.1 r| ≤ q.endSign * (q.endCoord w).re →
        pairOfPantsContinuationPerturbation G H p.1 w x +
          perturbationOfComponents (δs p.2) (δt p.2) w x =
            H q (q.endCoord w).im x • q.endAngularForm w) ∧
    ∃ B : ℝ, ∀ (p : (Puncture → ℝ) × A) (u : ℝ × ℝ → M),
      |∫ z in thricePuncturedSphereReal, σ.hamiltonianCurvature
        (fun z x ↦ (pairOfPantsContinuationPerturbation G H p.1 (equivRealProdCLM.symm z) x +
          perturbationOfComponents (δs p.2) (δt p.2) (equivRealProdCLM.symm z) x) 1)
        (fun z x ↦ (pairOfPantsContinuationPerturbation G H p.1 (equivRealProdCLM.symm z) x +
          perturbationOfComponents (δs p.2) (δt p.2) (equivRealProdCLM.symm z) x) Complex.I)
          z (u z)| ≤ B := by
  refine ⟨fun p _ hz x v ↦ contMDiffAt_uncurry_pairOfPantsContinuationPerturbation_add hG hH hGs hHs
    p.1 (δs := δs p.2) (δt := δt p.2)
    (hδs.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
    (hδt.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)) hz x v,
    fun p _ _ x hw ↦ pairOfPantsContinuationPerturbation_add_eq_smul_endAngularForm
      (fun z hz ↦ hcore z (hYU hz) _) (hs p.2 p.2.property) (ht p.2 p.2.property) hw x, ?_⟩
  obtain ⟨B, hB⟩ := hσ.isNondegenerate
    |>.exists_forall_abs_setIntegral_hamiltonianCurvature_pantsContinuation_add_le hG hH
      (fun q ↦ (hGs q).of_le (by simp)) (fun q ↦ (hHs q).of_le (by simp))
      (hδs.of_le (by simp)) (hδt.of_le (by simp)) hA hY hU hYU hcore hs ht
  exact ⟨B, fun p u ↦ hB p.1 p.2 p.2.property u⟩

include hσ ha hc hτ hG hGs hH hHs hfin hδs hδt hA hY hU hYU hcore hs ht

/-- **The energy ceiling for the continuation family of the pair of pants.** Let `(M, σ)` be a
closed connected symplectic manifold in which the integral of `σ` over every sphere is `τ ≥ 0` times
its first Chern number. Let `K_L` be the pair-of-pants perturbation with continuation necks at the
heights `L_q` from the inner Hamiltonians `G_q` to the outer Hamiltonians `H_q`, all smooth and
one-periodic, where the `H_q` have finitely many contractible one-periodic orbits. Let `δ_p` be
perturbations which depend smoothly on a parameter `p` and which, for `p` in a compact set `A`,
vanish off one compact subset `Y` of the core of the pair of pants (`U` is an open part of the core
containing `Y`). Then for every `n` one constant bounds the energies of the Floer pairs of pants of
`K_L + δ_p` with `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞) ≤ n`, for all neck positions
`L ∈ ℝ³`, all `p ∈ A`, all smooth `J` tamed by `σ` and cylindrical far out on the ends, and all
contractible orbits `x_q` of the `H_q` with cap classes `κ_q`. For `δ = 0` this is the family of the
`K_L`. -/
theorem exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_pantsContinuation
    (hτ₀ : 0 ≤ τ) (n : ℤ) :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ C : ℝ, ∀ (L : Puncture → ℝ), ∀ p ∈ A, ∀ (T₁ : ℝ)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ (fun w x ↦ pairOfPantsContinuationPerturbation G H L w x +
            perturbationOfComponents (δs p) (δt p) w x) J (fun q t ↦ (x q).val (q.endSign * t)) u),
        2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ ≤ n →
        ∫ z in thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ (pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x +
            perturbationOfComponents (δs p) (δt p) (equivRealProdCLM.symm z) x) 1)
          (fun z x ↦ (pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x +
            perturbationOfComponents (δs p) (δt p) (equivRealProdCLM.symm z) x) Complex.I)
          u z ≤ C := by
  intro μ
  obtain ⟨hK, hKH, B, hB⟩ :=
    pantsContinuation_family_hypotheses hσ hG hGs hH hHs hδs hδt hA hY hU hYU hcore hs ht
  obtain ⟨C, h⟩ := exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_family
    hσ ha hc hτ hK hKH hB hH hHs hfin hτ₀ n
  exact ⟨C, fun L p hp ↦ h (L, ⟨p, hp⟩)⟩

/-- **The index is bounded below in the continuation family of the pair of pants.** In the setting
of `exists_forall_setIntegral_floerEnergyDensity_le_of_index_le_of_pantsContinuation`, let `τ > 0`.
Then `2 c₁(A_u) + μ(x_0, κ_0) + μ(x_1, κ_1) - μ(x_∞, κ_∞)` is at least a constant for the Floer
pairs of pants of all the `K_L + δ_p`, `L ∈ ℝ³`, `p ∈ A`, all contractible orbits and cap classes,
and all admissible `J`. -/
theorem exists_forall_le_index_of_isFloerPairOfPants_of_pantsContinuation (hτ₀ : 0 < τ) :
    let μ (q : Puncture) (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H q t)) : ℤ :=
      CappedOrbit.grading
        (hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl (hHs q)) hσ
        (fun _ ↦ hσ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
        (fun t ↦ ((hHs q).comp (contMDiff_const (c := t) |>.prodMk contMDiff_id)).of_le (by simp))
        hc p
    ∃ m : ℤ, ∀ (L : Puncture → ℝ), ∀ p ∈ A, ∀ (T₁ : ℝ)
      (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
      (Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)),
      (∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (almostComplexInChartAt I α J)
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) →
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (hσ.isNondegenerate.symplecticFormAt x).Tames (J z x)) →
      (∀ q s t x, T₁ ≤ s → J (positiveEndChart q (s, t)) x = Jq q t x) →
      ∀ (x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1)
        (κ : ∀ q, OrbitCapClass a c (x q)) (u : ℝ × ℝ → M)
        (hu : IsFloerPairOfPants σ (fun w x ↦ pairOfPantsContinuationPerturbation G H L w x +
            perturbationOfComponents (δs p) (δt p) w x) J (fun q t ↦ (x q).val (q.endSign * t)) u),
        m ≤ 2 * PeriodGroup.chern _ _ (hu.productClass κ) + μ .zero ⟨x .zero, κ .zero⟩ +
          μ .one ⟨x .one, κ .one⟩ - μ .inf ⟨x .inf, κ .inf⟩ := by
  intro μ
  obtain ⟨hK, hKH, B, hB⟩ :=
    pantsContinuation_family_hypotheses hσ hG hGs hH hHs hδs hδt hA hY hU hYU hcore hs ht
  obtain ⟨m, h⟩ := exists_forall_le_index_of_isFloerPairOfPants_of_family
    hσ ha hc hτ hK hKH hB hH hHs hfin hτ₀
  exact ⟨m, fun L p hp ↦ h (L, ⟨p, hp⟩)⟩

end Continuation

end TauCeti.SmoothTwoForm
