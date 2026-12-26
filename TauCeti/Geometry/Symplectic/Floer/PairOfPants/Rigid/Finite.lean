/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Rigid Floer pairs of pants are finite in number

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a perturbation `K`
which is `H_q(t) dt` far out on every end `q`, and almost complex structures `J(z, x)` on a
symplectic vector space `V`. This file proves that the rigid solutions of the Floer equation
`(du - X_K)^{0,1} = 0` with values in a compact set `B ⊆ V`, with bounded energy and with fixed
actions at the ends (`TauCeti.SymplecticForm.floerPairsOfPants`) are finite in number, provided that
every one of them is regular (its linearized operator `D_u` is injective with closed range) and
no energy can be lost at the ends. The counts of such solutions, mod `2` or with signs, are the
coefficients of the pair-of-pants product.

The following is assumed throughout. The perturbation and `J` are smooth on `S × V`, and `J` is
tamed by `ω` on `B`, and beyond some height of every end it depends only on `t` and `x` in the end
chart. Every `1`-periodic orbit in `B` of an end Hamiltonian is nondegenerate, and the suspended
Hamiltonian vector fields of the end Hamiltonians are globally Lipschitz. On `S × V`, `J`, its
derivative `J'` in the target point and the derivative `G'` of the zeroth-order term of the Floer
equation in the orthonormal frame are bounded, and `J'` and `G'` are uniformly equicontinuous in the
target point, uniformly over `S`.

* **Isolation.** Let `v` be a solution whose linearized operator
  `D_v : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`, `2 < p < ∞`, for the cylindrical weight `ρ`, is injective
  with closed range. Solutions `w_k` with the same actions at the ends that converge to `v` in `C¹`,
  locally uniformly on `S`, lose no energy at the ends, so they converge to `v` in `W^{1,p}` and are
  eventually equal to it.
* **Finiteness.** A sequence of distinct solutions has a subsequence converging in `C¹`, locally
  uniformly on `S`, to a solution with actions `b_r ∈ [a_r - E, a_r]` at the ends, where `E` bounds
  the energy and `a_r` are the actions of the sequence. If no solution has such actions `b ≠ a`,
  then the limit is itself one of the solutions, so its linearized operator is also assumed
  injective with closed range. It is therefore isolated among the members of the sequence, a
  contradiction.
* **Excluding breaking.** The actions `b_r` are those of `1`-periodic orbits in `B` of the end
  Hamiltonians. So they agree with the `a_r` if no such orbit has action in `[a_r - E, a_r)`.
* **Index zero.** A surjective Fredholm operator of index zero is bijective. So the finiteness holds
  if every `D_u` is onto and of index zero.

The solutions are considered as maps on `S`: their values at the two punctures are arbitrary.

## Main results

All of them are under the standing assumptions above, in particular for nondegenerate end orbits.
The first one does not need the bounds on `J`, `J'` and `G'`.

* In the same namespace,
  `exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants`: solutions
  with fixed actions that converge in `C¹`, locally uniformly on `S`, converge in `W^{1,p}` for
  every `1 ≤ p < ∞`.
* `TauCeti.SymplecticForm.eventually_eqOn_of_mem_floerPairsOfPants_of_injective`: regular rigid
  pairs of pants are isolated.
* `TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPants_of_injective`: finiteness when
  every `D_u` is injective with closed range and no solution has the actions of a broken limit.
* In the same namespace,
  `finite_image_domRestrict_floerPairsOfPants_of_forall_hamiltonianAction_notMem`: finiteness when
  every `D_u` is injective with closed range and no orbit has action in `[a_r - E, a_r)`.
* In the same namespace,
  `finite_image_domRestrict_floerPairsOfPants_of_surjective_of_index_eq_zero`: the same for
  surjective linearized operators of index zero.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on regular solutions as zeros of a
  Fredholm section, and Chapter 4, on compactness.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the moduli spaces of pairs of pants.
* D. Salamon, *Lectures on Floer homology*, in: Symplectic geometry and topology, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 3, on the finiteness of the moduli spaces of index
  one cylinders modulo translation.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.Floer
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **Convergence of Floer pairs of pants in `W^{1,p}`.** Let `K` be equal to `H_q(t) dt` beyond
`T₀` on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be
smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the structures `J(z, x)` read in
the positive end chart `φ'_r` of every end are `J_r(t, x)`, tamed by `ω` for `x` in the compact set
`B`. Suppose that the suspended Hamiltonian vector field of every end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its evolution is defined,
and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate.

Then Floer pairs of pants `w_k` in `B` with the same energy bound and the same actions at the ends
as a Floer pair of pants `v` in `B`, converging to it in `C¹` locally uniformly on `S`, converge to
it in `W^{1,p}` for every `1 ≤ p < ∞`; and `v` has bounded derivative in the cylindrical metric. -/
theorem exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerPairsOfPants K J H B E a)
    (hwv : TendstoLocallyUniformlyOn w v l thricePuncturedSphereReal)
    (hdwv : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l
      thricePuncturedSphereReal) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∃ C, ∀ z ∈ thricePuncturedSphereReal, ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ v z‖ ≤ C) ∧
      (∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (w k - v)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) ∧
      Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (w k - v)) p
        (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0) := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hws (k : ι) := contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp))
    (hKt.of_le (by simp)) hJ (hw k)
  -- The end Hamiltonians are smooth, as `K` is.
  have hHs (q : Puncture) := contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q)
    (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3)))
  -- Along every end `v` converges to an orbit, of action `a_r`, and its derivative is bounded.
  have hends (r : Puncture) :=
    exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      (hJet r) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv
  choose y hyper hy hyB hyv hA using fun r ↦ (hends r).1
  -- The end structures are smooth and periodic, as `J` is.
  have hJe (r : Puncture) :=
    (contDiff_toContinuousLinearMap_of_forall_positiveEndChart_eq (n := 2) (hJ.of_le (hle (n := 2)))
      (hJeq r)).contDiffOn (s := univ)
  have hJeper (r : Puncture) := periodic_of_forall_positiveEndChart_eq r (hJeq r)
  -- No energy is lost at the ends, so `w_k → v` in `W^{1,p}`.
  have hmem (r : Puncture) (ζ : ℝ × ℝ) (hζ : max T₀ 1 ≤ ζ.1) :
      positiveEndChart r ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal
      (zero_lt_one.trans_le ((le_max_right _ _).trans hζ))
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).differentiable (by norm_num)).comp (differentiable_const t |>.prodMk differentiable_id)
  have hv₁ := contDiffOn_one_of_mem_floerPairsOfPants hv
  refine ⟨exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le hv₁ fun r ↦ (hends r).2,
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_tendsto
      (fun r ↦ contDiff_uncurry_positiveEndHamiltonian (hHs r))
      (fun r ↦ periodic_positiveEndHamiltonian (hH r)) isOpen_univ hJe hJeper hB (subset_univ _)
      hJet hL hnd hy hyper hyB hv₁ (fun r ↦ (hyv r).tendsto_at 0)
      (fun r ↦ (hA r).symm ▸ tendsto_hamiltonianAction_of_mem_floerPairsOfPants hv r)
      (fun k ↦ (hws k).of_le (hle (n := 3))) (R₁ := max T₀ 1)
      (fun r k ζ hζ ↦ mapsTo_of_mem_floerPairsOfPants (hw k) (hmem r ζ hζ)) (fun r k ζ hζ ↦
        isComplexLinearMap_perturbedFDeriv_comp_positiveEndChart_of_mem_floerPairsOfPants (hKH r)
          (hH r) (hHd r) (hJeq r) (hw k) ((le_max_left _ _).trans hζ)
          (zero_lt_one.trans_le ((le_max_right _ _).trans hζ)))
      (fun r ↦ .of_forall fun k ↦
        (hA r).symm ▸ tendsto_hamiltonianAction_of_mem_floerPairsOfPants (hw k) r) hwv hdwv p hpt⟩

/-- **A regular rigid Floer pair of pants is isolated.** Let `K` be equal to `H_q(t) dt` beyond `T₀`
on each end `q`, for `1`-periodic Hamiltonians `H_q`, and let the perturbation and `J(z, x)` be
smooth on `S × V`, for `S = ℂ ∖ {0, 1}`. Suppose that beyond `T₀` the structures `J(z, x)` read in
the positive end chart `φ'_r` of every end are `J_r(t, x)`, tamed by `ω` for `x` in a compact set
`B`. Suppose that the suspended Hamiltonian vector field of every end Hamiltonian `H'_r`
(`TauCeti.Floer.positiveEndHamiltonian`) is globally Lipschitz, so that its evolution is defined,
and that every `1`-periodic orbit in `B` of every `H'_r` is nondegenerate. Suppose moreover that `J`
is bounded on all of `S × V`, and that its derivative `J'` in the target point and the derivative
`G'` of the zeroth-order term in the orthonormal frame are bounded on `S × V` and uniformly
equicontinuous in the target point, uniformly over `S`. Nothing is assumed at the punctures.

Let `v` be a Floer pair of pants in `B`, with energy at most `E` and with actions tending to `a_r`
along every end `r`, whose linearized operator `D_v : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`,
`2 < p < ∞`, is injective with closed range. If `w_k` are Floer pairs of pants with the same bounds
and the same actions `a_r` that converge to `v` in `C¹`, locally uniformly on `S`, then `w_k = v`
on `S` for all large `k`. -/
theorem eventually_eqOn_of_mem_floerPairsOfPants_of_injective
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJet : ∀ r t, ∀ x ∈ B, ω.Tames (Je r t x))
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {CJ : ℝ} {KJ LG : ℝ≥0}
    (hJC : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖J' z y‖ ≤ KJ)
    (hJ'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ J' z)
    (hG' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z) (G' z y) y)
    (hG'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖G' z y‖ ≤ LG)
    (hG'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ G' z)
    {E : ℝ} {a : Puncture → ℝ} {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPairsOfPants K J H B E a)
    (hinj : Injective
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (hclosed : IsClosed (range
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v)))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerPairsOfPants K J H B E a)
    (hwv : TendstoLocallyUniformlyOn w v l thricePuncturedSphereReal)
    (hdwv : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l
      thricePuncturedSphereReal) :
    ∀ᶠ k in l, EqOn (w k) v thricePuncturedSphereReal := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hS := isOpen_thricePuncturedSphereReal
  -- No energy is lost at the ends, so `w_k → v` in `W^{1,p}`, and `v` has bounded derivative.
  obtain ⟨⟨C, hC⟩, hjet, hlim⟩ :=
    exists_forall_norm_le_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPairsOfPants hKH hH hB
      hJet hJeq hL hnd hKs hKt hJ hv hw hwv hdwv p hpt
  have hvs := contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hv
  have hws (k : ι) := contDiffOn_of_mem_floerPairsOfPants (hKs.of_le (by simp))
    (hKt.of_le (by simp)) hJ (hw k)
  -- The derivatives `J'` and `G'` are continuous on `S × V`, as `J` and `K` are smooth there.
  obtain ⟨hJ'c, hG'c⟩ := ω.continuousOn_fderiv_structure_and_floerConformalZerothOrder
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) hS
    isWeight_cylindricalWeight.continuousOn isWeight_cylindricalWeight.pos
    (hJ.of_le (hle (n := 1))) (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2)))
    hJ' hG'
  -- The Hamiltonian vector fields are differentiable over `S`, as `K` is smooth there.
  have hX {k : ℝ × ℝ → V → ℝ}
      (hk : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry k) (thricePuncturedSphereReal ×ˢ univ)) (z : ℝ × ℝ)
      (hz : z ∈ thricePuncturedSphereReal) (y : V) :
      DifferentiableAt ℝ (ω.hamiltonianVectorField (k z)) y :=
    ((ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1) ((hk.of_le (hle (n := 2))).contDiffAt
      ((hS.prod isOpen_univ).mem_nhds ⟨hz, mem_univ y⟩))).differentiableAt one_ne_zero).comp y
        ((differentiableAt_const z).prodMk differentiableAt_id)
  -- Then `w_k = v` for large `k`, since `v` is isolated in that topology.
  exact eventually_eqOn_of_injective_floerConformalW1pOperator hasBoundedGeometry_cylindricalWeight
    finite_compl_thricePuncturedSphereReal hp hpt
    (fun _ ↦ toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt) hJ.continuousOn
    (ω.continuousOn_floerConformalZerothOrder isWeight_cylindricalWeight.continuousOn
      isWeight_cylindricalWeight.pos (ω.contDiffOn_uncurry_floerZerothOrder hS
        (hJ.of_le (hle (n := 1))) (hKs.of_le (hle (n := 2)))
          (hKt.of_le (hle (n := 2)))).continuousOn)
    hJ'c hG'c hJC hJ' hJ'K hJ'u hG' hG'K hG'u (hX hKs) (hX hKt) (hvs.of_le (hle (n := 2)))
    (B := C * ‖((0, 1) : ℝ × ℝ)‖) (fun z hz ↦
      ((((√(cylindricalWeight z))⁻¹ • fderiv ℝ v z).le_opNorm (0, 1)).trans
        (by gcongr; exact hC z hz)))
    (fun z hz ↦ (ω.floerOperator_eq_zero_iff J _ _ v z).2
      (isComplexLinearMap_of_mem_floerPairsOfPants hv hz)) hinj hclosed
    (fun k ↦ (hws k).of_le (hle (n := 2)))
    (fun k z hz ↦ (ω.floerOperator_eq_zero_iff J _ _ (w k) z).2
      (isComplexLinearMap_of_mem_floerPairsOfPants (hw k) hz)) hjet hlim

/-- **Finiteness of rigid Floer pairs of pants.** For data as in
`TauCeti.SymplecticForm.eventually_eqOn_of_mem_floerPairsOfPants_of_injective`, in particular with
`J` bounded on all of `S × V` and the suspended Hamiltonian vector fields of the end
Hamiltonians globally Lipschitz, and with `J(z, x)` tamed by `ω` for `z ∈ S` and `x ∈ B`, consider
the Floer pairs of pants in the compact set `B` with energy at most `E`, `E ≥ 0`, and with actions
tending to `a_r` along every end `r`. Suppose that the linearized operator
`D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)`, `2 < p < ∞`, at each of them is injective with closed range,
and that there are none with actions `b ≠ a` such that `a_r - E ≤ b_r ≤ a_r` for every end `r`,
which are the possible actions of limits that lose energy at the ends. Then these pairs of pants, as
maps on `S`, are finite in number. -/
theorem finite_image_domRestrict_floerPairsOfPants_of_injective
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {CJ : ℝ} {KJ LG : ℝ≥0}
    (hJC : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖J' z y‖ ≤ KJ)
    (hJ'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ J' z)
    (hG' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z) (G' z y) y)
    (hG'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖G' z y‖ ≤ LG)
    (hG'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ G' z)
    {E : ℝ} (hE₀ : 0 ≤ E) {a : Puncture → ℝ}
    (hinj : ∀ u ∈ ω.floerPairsOfPants K J H B E a, Injective
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hclosed : ∀ u ∈ ω.floerPairsOfPants K J H B E a, IsClosed (range
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)))
    (hbreak : ∀ b : Puncture → ℝ, (∀ r, b r ∈ Icc (a r - E) (a r)) →
      (ω.floerPairsOfPants K J H B E b).Nonempty → b = a) :
    (thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPants K J H B E a).Finite := by
  by_contra hinf
  -- Infinitely many of them would contain a convergent sequence of distinct ones.
  set g := Set.Infinite.natEmbedding _ hinf
  choose w hw hwg using fun n ↦ (g n).property
  obtain ⟨φ, b, hφ, hb, v, hv, -, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_fderiv_floerPairsOfPants hKH hH hB hJeq hL hnd
      hKs hKt hJ hJt hE₀ hw
  -- No energy is lost at the ends, so the limit is a pair of pants of the same kind.
  obtain rfl := hbreak b hb ⟨v, hv⟩
  -- The limit is isolated, so the sequence is eventually constant.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_eqOn_of_mem_floerPairsOfPants_of_injective hKH
    hH hB (fun r ↦ tames_of_forall_positiveEndChart_eq hJt (hJeq r)) hJeq hL hnd hKs hKt hJ hp
    hpt hJC hJ' hJ'K hJ'u hG' hG'K hG'u hv
    (hinj v hv) (hclosed v hv) (fun n ↦ hw (φ n)) hconv hdconv)
  have h : g (φ N) = g (φ (N + 1)) := Subtype.ext <| by
    rw [← hwg, ← hwg]
    exact domRestrict_eq_domRestrict_iff.2 ((hN N le_rfl).trans (hN (N + 1) N.le_succ).symm)
  exact N.succ_ne_self (hφ.injective (g.injective h)).symm

/-- **Finiteness of rigid Floer pairs of pants below the action gap.** Under the hypotheses of
`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPants_of_injective`, with every
linearized operator `D_u` injective with closed range, the condition on the actions of broken limits
may be replaced by: for every end `r`, no `1`-periodic orbit in `B` of the end Hamiltonian `H'_r`
has action in `[a_r - E, a_r)`. Then no Floer cylinder can break off at an end, and these pairs of
pants, as maps on `S`, are finite in number. -/
theorem finite_image_domRestrict_floerPairsOfPants_of_forall_hamiltonianAction_notMem
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {CJ : ℝ} {KJ LG : ℝ≥0}
    (hJC : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖J' z y‖ ≤ KJ)
    (hJ'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ J' z)
    (hG' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z) (G' z y) y)
    (hG'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖G' z y‖ ≤ LG)
    (hG'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ G' z)
    {E : ℝ} (hE₀ : 0 ≤ E) {a : Puncture → ℝ}
    (hinj : ∀ u ∈ ω.floerPairsOfPants K J H B E a, Injective
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hclosed : ∀ u ∈ ω.floerPairsOfPants K J H B E a, IsClosed (range
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)))
    (hgap : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → ω.hamiltonianAction (positiveEndHamiltonian H r) y ∉ Ico (a r - E) (a r)) :
    (thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPants K J H B E a).Finite := by
  refine finite_image_domRestrict_floerPairsOfPants_of_injective hKH hH hB hJeq hL hnd hKs hKt
    hJ hJt hp hpt hJC hJ' hJ'K hJ'u hG' hG'K hG'u hE₀ hinj hclosed ?_
  rintro b hb ⟨v, hv⟩
  funext r
  -- The limit action at the end `r` is the action of an orbit, so it is not in the gap.
  obtain ⟨⟨y, hyper, hy, hyB, -, hA⟩, -⟩ :=
    exists_tendstoUniformly_and_hamiltonianAction_eq_of_mem_floerPairsOfPants (hKH r) (hH r) hB
      (tames_of_forall_positiveEndChart_eq hJt (hJeq r)) (hJeq r) (hL r) (hnd r) hKs hKt hJ hv
  by_contra hne
  exact hgap r y hyper hy hyB (hA ▸ ⟨(hb r).1, (hb r).2.lt_of_ne hne⟩)

/-- **Finiteness of the pairs of pants of index zero for regular data.** For data as in
`TauCeti.SymplecticForm.finite_image_domRestrict_floerPairsOfPants_of_injective`, the Floer pairs of
pants in `B` with energy at most `E` and actions tending to `a_r` are, as maps on `S`, finite in
number if no `1`-periodic orbit in `B` of an end Hamiltonian `H'_r` has action in `[a_r - E, a_r)`,
and at each of them the linearized operator `D_u : W^{1,p}_0(S) → Lᵖ(S, ρ ds dt)` is onto, with
finite-dimensional kernel and of index zero. These conditions replace the injectivity, closed-range
and no-breaking hypotheses there. -/
theorem finite_image_domRestrict_floerPairsOfPants_of_surjective_of_index_eq_zero
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    {L : Puncture → ℝ≥0}
    (hL : ∀ r, LipschitzWith (L r)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H r)))
    (hnd : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H r) (hL r) 0 1) (y 0))
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {CJ : ℝ} {KJ LG : ℝ≥0}
    (hJC : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
    (hJ' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
    (hJ'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖J' z y‖ ≤ KJ)
    (hJ'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ J' z)
    (hG' : ∀ z ∈ thricePuncturedSphereReal, ∀ y,
      HasFDerivAt (ω.floerConformalZerothOrder cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z) (G' z y) y)
    (hG'K : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ‖G' z y‖ ≤ LG)
    (hG'u : UniformEquicontinuous fun z : thricePuncturedSphereReal ↦ G' z)
    {E : ℝ} (hE₀ : 0 ≤ E) {a : Puncture → ℝ}
    (hfin : ∀ u ∈ ω.floerPairsOfPants K J H B E a, FiniteDimensional ℝ
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker)
    (hsurj : ∀ u ∈ ω.floerPairsOfPants K J H B E a, Surjective
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hindex : ∀ u ∈ ω.floerPairsOfPants K J H B E a,
      (ω.floerConformalW1pOperator thricePuncturedSphereReal cylindricalWeight p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index = 0)
    (hgap : ∀ r, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (positiveEndHamiltonian H r t) (y t)) t) →
      (∀ t, y t ∈ B) → ω.hamiltonianAction (positiveEndHamiltonian H r) y ∉ Ico (a r - E) (a r)) :
    (thricePuncturedSphereReal.domRestrict '' ω.floerPairsOfPants K J H B E a).Finite :=
  finite_image_domRestrict_floerPairsOfPants_of_forall_hamiltonianAction_notMem hKH hH hB hJeq
    hL hnd hKs hKt hJ hJt hp hpt hJC hJ' hJ'K hJ'u hG' hG'K hG'u hE₀
    (fun u hu ↦ (ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ (hfin u hu)
      (hsurj u hu) (hindex u hu)).injective)
    (fun u hu ↦ by rw [(hsurj u hu).range_eq]; exact isClosed_univ) hgap

end TauCeti.SymplecticForm
