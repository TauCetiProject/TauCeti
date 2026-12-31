/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.EndStructure
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.FloerPairsOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Height
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The index of a Floer pair of pants

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a
smooth perturbation `K` which is `H_q(t) dt` far out on every end `q`, and smooth almost complex
structures `J(z, x)`, compatible with `ω`, which far out on every end depend only on `t` and `x`.
Let `B` be a compact set in which all one-periodic orbits of the end Hamiltonians
`TauCeti.Floer.positiveEndHamiltonian` are nondegenerate, and suppose that the suspended Hamiltonian
vector fields of the end Hamiltonians are globally Lipschitz, so that their evolutions are defined.

This file proves that the linearized operator `D_v : W^{1,2}_0(S) → L²(S)` of a Floer pair of pants
`v` in `B` (`TauCeti.SymplecticForm.floerPairsOfPants`) with ends `y_r` is Fredholm, of index
`∑ r, CZ(y_r) - dim_ℂ F`. The index formula of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.ConleyZehnder.EndStructure` is for maps that converge
exponentially fast in `C¹` to nondegenerate orbits, and Floer pairs of pants do so. It asks for
structures compatible with `ω` over the whole plane, and the values of `J` at the punctures, which
do not affect `D_v`, are changed for this.

The nonlinear theory of the Floer equation, the charts of its moduli spaces and gluing, takes place
in `W^{1,p}` with `p > 2`, where sections are continuous. The operator
`D_v : W^{1,p}_0(S) → Lᵖ(S)` for the cylindrical metric is Fredholm for every `2 ≤ p < ∞`, with the
same index, since `D_v` is a Cauchy–Riemann operator for structures `J(z, v z)` with bounded
gradient in the metric
(`TauCeti.Floer.isFredholm_and_index_eq_of_isCauchyRiemannField_pairOfPants`).

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants`: the index of
  the linearized operator of a Floer pair of pants on `W^{1,2}`.
* In the same namespace,
  `isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPairsOfPants`: its index on
  `W^{1,p}`, for `2 ≤ p < ∞`.
* In the same namespace, `surjective_floerConformalW1pOperator_iff_of_mem_floerPairsOfPants`: the
  operator is onto on `W^{1,p}` exactly when it is onto on `W^{1,2}`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the index of the linearized operator.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {K : ℂ → F → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → F → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {Je : Puncture → ℝ → F → AlmostComplexStructure F}
  {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

/-- A structure compatible with `ω` over `S` agrees over `S` with one compatible with `ω` over the
whole plane: only its values at the punctures have to be changed. -/
private theorem exists_eqOn_forall_compatible
    (hJ : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x)) :
    ∃ J' : ℝ × ℝ → F → AlmostComplexStructure F, EqOn J' J thricePuncturedSphereReal ∧
      ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × F ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
        (thricePuncturedSphereReal ×ˢ univ) ∧ ∀ z x, ω.Compatible (J' z x) := by
  classical
  have h₁ : positiveEndChart .inf (1, 0) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal one_pos
  refine ⟨thricePuncturedSphereReal.piecewise J fun _ ↦ J (positiveEndChart .inf (1, 0)),
    piecewise_eqOn _ _ _,
    hJ.congr fun p hp ↦ by rw [piecewise_eq_of_mem _ _ _ hp.1], fun z x ↦ ?_⟩
  by_cases hz : z ∈ thricePuncturedSphereReal
  · rw [piecewise_eq_of_mem _ _ _ hz]
    exact hJc z hz x
  · rw [piecewise_eq_of_notMem _ _ _ hz]
    exact hJc _ h₁ x

/-- The linearized operator depends on the almost complex structures only over `S`. -/
private theorem floerConformalSobolevOperator_congr_structure
    {J' : ℝ × ℝ → F → AlmostComplexStructure F} (h : EqOn J' J thricePuncturedSphereReal)
    {Ks Kt : ℝ × ℝ → F → ℝ} {v : ℝ × ℝ → F} :
    ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks Kt v =
      ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt v :=
  ω.floerConformalSobolevOperator_congr_of_eqOn isOpen_thricePuncturedSphereReal.measurableSet
    fun z hz ↦ ω.floerConformalJetCoeff_congr_data _ _ (by simp only [h hz]) rfl rfl

/-- **The index of a Floer pair of pants.** Let `F` be a complex inner product space with the
symplectic form `ω = Im ⟪·, ·⟫`. Let `K` be equal to `H_q(t) dt` beyond `T₀` on each end `q`, for
`1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be smooth on `S × F`, for
`S = ℂ ∖ {0, 1}`, with `J(z, x)` compatible with `ω`. Suppose that beyond `T₀` the structures
`J(z, x)` read in the positive end chart `φ'_r` of every end are `J_r(t, x)`, that the suspended
Hamiltonian vector field of every end Hamiltonian `H'_r` (`TauCeti.Floer.positiveEndHamiltonian`) is
globally Lipschitz, and that every `1`-periodic orbit in the compact set `B` of every `H'_r` is
nondegenerate.

Let `v` be a Floer pair of pants in `B` whose loops converge uniformly to an orbit `y_r` of `H'_r`
along every end `r`. Then its linearized operator `D_v : W^{1,2}_0(S) → L²(S)` is Fredholm, of index
`∑ r, CZ(y_r) - dim_ℂ F`. The hypothesis `hHs` follows from the smoothness of the perturbation; it
is there because the Conley–Zehnder indices in the statement refer to it. -/
theorem isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → F} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    {y : Puncture → ℝ → F}
    (hy : ∀ r t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hvy : ∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (y r) atTop) :
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm ∧
      ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).index : ℝ) =
      ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) - Module.finrank ℂ F := by
  obtain rfl : ω = imInnerSymplecticForm F := toBilinForm_injective <| LinearMap.ext₂ fun v w ↦
    (hω v w).trans (imInnerSymplecticForm_apply v w).symm
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hnhds {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) (x : F) :
      thricePuncturedSphereReal ×ˢ univ ∈ 𝓝 (z, x) :=
    (isOpen_thricePuncturedSphereReal.prod isOpen_univ).mem_nhds ⟨hz, mem_univ x⟩
  have hJec (r : Puncture) (t : ℝ) (x : F) := forall_apply_of_forall_positiveEndChart_eq
    (B := univ) (imInnerSymplecticForm F).Compatible (fun z hz x _ ↦ hJc z hz x) (hJeq r) t x
    (mem_univ x)
  have hJe (r : Puncture) := contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq
    (hJ.of_le (hle (n := 2))) (hJeq r)
  -- The orbit at each end is the one given by the actions.
  choose y' hyper _ hyB hyv _ using fun r ↦
    (exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      (fun t x _ ↦ (hJec r t x).tames) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv).1
  obtain rfl : y' = y := funext₂ fun r t ↦
    tendsto_nhds_unique ((hyv r).tendsto_at t) ((hvy r).tendsto_at t)
  obtain ⟨κ, hκ, C, hexp⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp_of_mem_floerPairsOfPants hKH
      hH hB (fun r t x _ ↦ (hJec r t x).tames) hJeq hL hnd hKs hKt hJ hv hvy
  have hyc (r : Puncture) : ContDiff ℝ 2 (y' r) :=
    contDiff_succ_of_hasDerivAt (n := 1)
      (X := fun t ↦ (imInnerSymplecticForm F).hamiltonianVectorField (positiveEndHamiltonian H r t))
      ((imInnerSymplecticForm F).contDiff_hamiltonianVectorField_uncurry
        (contDiff_uncurry_positiveEndHamiltonian (hHs r))) (hy r)
  -- The values of `J` at the punctures do not matter.
  obtain ⟨J', hJJ', hJ', hJ'c⟩ := exists_eqOn_forall_compatible (hJ.of_le (hle (n := 1))) hJc
  rw [← floerConformalSobolevOperator_congr_structure hJJ']
  exact isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_exp_of_endStructure hH
    (fun r ↦ contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH r) (hH r)
      (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))) hL hy hyper
    (fun r ↦ hnd r _ (hyper r) (hy r) (hyB r)) (R := max T₀ 2)
    (fun z hz x ↦ hJ'.contDiffAt (hnhds hz x)) (fun z x ↦ (hJ'c z x).tames)
    (fun r ↦ (hJe r).of_le one_le_two) hJec
    (fun r ↦ (hJe r).comp (contDiff_id.prodMk (hyc r)))
    (fun r ζ hζ ↦ (hJJ' (positiveEndChart_mem_thricePuncturedSphereReal
      (two_pos.trans_le ((le_max_right _ _).trans hζ)))).trans
        (hJeq r ζ ((le_max_left _ _).trans hζ))) (fun z _ ↦ hJ'c z _)
    (contDiffOn_one_of_mem_floerPairsOfPants hv)
    (fun z hz x ↦ (hKs.of_le (hle (n := 2))).contDiffAt (hnhds hz x))
    (fun z hz x ↦ (hKt.of_le (hle (n := 2))).contDiffAt (hnhds hz x))
    (fun r z _ hz ↦ by
      rw [eq_pairOfPantsPerturbation_of_forall_eq_smul_endAngularForm (hKH r) hz]
      exact ⟨rfl, rfl⟩)
    (fun _ z hz _ ↦ (hJJ' hz).symm ▸ isComplexLinearMap_of_mem_floerPairsOfPants hv hz)
    (C := fun _ ↦ C)
    (κ := fun _ ↦ κ) (fun _ ↦ hκ)
    (fun r ↦ hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs r t))
    (fun r ↦ hexp.mono fun s hs t _ ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hs r t))

/-- **The index of a Floer pair of pants on `W^{1,p}`.** Let the data `K`, `H_q`, `J`, `J_r`, `B`,
the Floer pair of pants `v` in `B` and its asymptotic orbits `y_r` be as in
`isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants`. Then for every
`2 ≤ p < ∞` the linearized operator `D_v : W^{1,p}_0(S) → Lᵖ(S)`, for the norms of the cylindrical
metric, is Fredholm, and its index is `∑ r, CZ(y_r) - dim_ℂ F`, independently of `p`. -/
theorem isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPairsOfPants
    (hω : ∀ v w, ω v w = (inner ℂ v w).im)
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJc : ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Compatible (J z x))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → F} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    {y : Puncture → ℝ → F}
    (hy : ∀ r t, HasDerivAt (y r)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y r t)) t)
    (hvy : ∀ r, TendstoUniformly (fun s t ↦ (v ∘ positiveEndChart r) (s, t)) (y r) atTop)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)] :
    (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm ∧
      ((ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).index : ℝ) =
      ∑ r, ω.orbitConleyZehnderIndex (contDiff_uncurry_positiveEndHamiltonian (hHs r))
          (continuous_iff_continuousAt.2 fun t ↦ (hy r t).continuousAt) - Module.finrank ℂ F := by
  obtain ⟨hF, hind⟩ :=
    isFredholm_and_index_eq_sum_orbitConleyZehnderIndex_sub_of_mem_floerPairsOfPants hω hKH hH hHs
      hB hJeq hL hnd hKs hKt hJ hJc hv hy hvy
  have hJet (r : Puncture) (t : ℝ) (x : F) (_ : x ∈ B) : ω.Tames (Je r t x) :=
    (forall_apply_of_forall_positiveEndChart_eq (B := univ) ω.Compatible
      (fun z hz x _ ↦ hJc z hz x) (hJeq r) t x (mem_univ x)).tames
  rw [floerConformalSobolevOperator_def] at hF hind
  obtain ⟨hF', hind'⟩ := isFredholm_and_index_eq_of_isCauchyRiemannField_pairOfPants
    (ω.isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPairsOfPants hKH hH hB hJet hJeq hL
      hnd hKs hKt hJ hv) hp hpt hF
  rw [floerConformalW1pOperator_def]
  exact ⟨hF', by rw [hind', hind]⟩

/-- **Regularity of a Floer pair of pants does not depend on the exponent.** For data as in
`isFredholm_floerConformalW1pOperator_and_index_eq_of_mem_floerPairsOfPants`, let `v` be a Floer
pair of pants in `B` whose linearized operator `D_v : W^{1,2}_0(S) → L²(S)` is Fredholm, and let
`2 ≤ p < ∞`. Then `D_v` is onto as an operator `W^{1,p}_0(S) → Lᵖ(S)`, for the norms of the
cylindrical metric, if and only if it is onto as an operator `W^{1,2}_0(S) → L²(S)`. -/
theorem surjective_floerConformalW1pOperator_iff_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → F, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, F)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → F} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) [Fact (1 ≤ p)]
    (hF : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v).IsFredholm) :
    Surjective (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) ↔
      Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v) := by
  rw [floerConformalSobolevOperator_def] at hF ⊢
  rw [floerConformalW1pOperator_def]
  exact (ω.isCauchyRiemannField_floerConformalJetCoeff_of_mem_floerPairsOfPants hKH hH hB hJet hJeq
    hL hnd hKs hKt hJ hv).surjective_iff_of_H1 hasBoundedGeometry_cylindricalWeight
      isHeight_cylindricalHeight hp hpt hF

end TauCeti.SymplecticForm
