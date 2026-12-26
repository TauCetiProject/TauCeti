/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorusAutomorphism
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Zeta
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import TauCeti.LinearAlgebra.Matrix.CokernelIndex
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# The orbit-torus counts of the suspension of a linear automorphism of the two-torus

Let `A ∈ GL(2, ℤ)` act on the torus `T² = Fin 2 → ℝ / pℤ` by a diffeomorphism `φ(y) = A • y`,
with `det (1 - Aⁿ) ≠ 0` for every `n ≥ 1`, preserving a closed nondegenerate two-form `σ`, and let
`X_φ = (ℝ / ℤ) × Y_φ` be its symplectic suspension. Let `J` send `∂_s` to the suspension vector
field along the orbit tori of the periodic orbits of `φ`, each carrying the four-twist weights of
the label read off from its linearized return map. This file computes Taubes's weighted counts
`Gr(B)` of the configurations of these orbit tori in every class `B ∈ H₂(X_φ; ℤ)`.

Write `[γ₀] ∈ H₁(Y_φ; ℤ)` for the class of the closed orbit of period `1` through the fixed point
`0`, `j : ℤ² / (1 - A) ℤ² → H₁(Y_φ; ℤ)` for the map induced by the inclusion of the fibre
(`TauCeti.SmoothMappingTorus.fiberCokernelHom`) and `χ : H₁(Y_φ; ℤ) → H₂(X_φ; ℤ)` for the cross
map `c ↦ -[ℝ / ℤ] × c` (`TauCeti.SmoothMappingTorus.circleCrossHom`), which sends the class of a
closed orbit to the class of its orbit torus. The count of each class of `H₁(Y_φ; ℤ)` is the
coefficient there of the orbit zeta function
(`TauCeti.SmoothMappingTorus.intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta`), and
for a linear map that coefficient is known
(`TauCeti.SmoothMappingTorus.coeff_orbitZeta_of_coe_eq_smul`). So:

* for `k ≥ 1` and every torsion label `c`, `Gr(χ (k [γ₀] - j c)) = [tᵏ] ζ_A / |det (1 - A)|`,
  where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`
  (`intCast_configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul`);
* `Gr(B) = 0` at every class `B` not of the form `χ (k [γ₀] - j c)` with `k ≥ 0`
  (`configurationCount_range_orbitTorus_eq_zero_of_coe_eq_smul`);
* `Gr(χ (j c)) = 0` for every nonzero torsion label `c`
  (`configurationCount_range_orbitTorus_circleCrossHom_fiberCokernelHom_eq_zero_of_coe_eq_smul`),
  while `Gr(0) = 1` is the weight of the empty configuration (`TauCeti.configurationCount_zero`).

When `det A = 1`, that is when `φ` preserves orientation, `ζ_A = det (1 - t A) / (1 - t)²` has
coefficient `det (1 - A) · k` at `tᵏ`, `k ≥ 1`, and the count is an integer that does not depend on
the torsion label:

* `Gr(χ (k [γ₀] - j c)) = sgn det (1 - A) · k` for `k ≥ 1` and every torsion label `c`
  (`configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul`); this is `-k` when
  `tr A > 2` and `k` when `tr A < -2`
  (`configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_two_lt_trace`,
  `configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_trace_lt_neg_two`).

Summed over the `|det (1 - A)|` torsion labels, the counts in period `k` give
`det (1 - A) · k`, the coefficient `det (1 - P) (a + 1 - g)` at `a = k` of
`det (1 - t P) / (1 - t)²` for the action `P = A` of `φ` on the first cohomology of the fibre of
genus `g = 1` (Ionel–Parker); the statements above keep each torsion label separately.

For Arnold's cat map `P = !![2, 1; 1, 1]` every iterate is nondegenerate and `det (1 - P) = -1`, so
the torsion group is trivial, and the counts are those of the series
`(1 - 3 t + t²) / (1 - t)² = 1 - t - 2 t² - 3 t³ - ⋯` placed on the multiples of the class of the
orbit torus through `0`: `Gr(χ (n [γ₀])) = -n` for `n ≥ 1`, with vacuum coefficient `Gr(0) = 1`
(`configurationCount_range_orbitTorus_circleCrossHom_nsmul_of_coe_eq_catMapUnit_smul`), and
`Gr(B) = 0` at every other class
(`configurationCount_range_orbitTorus_eq_zero_of_coe_eq_catMapUnit_smul`). These are the counts at a
block almost complex structure, with the labels prescribed by the return maps; the comparison with
the determinant signs of the twisted normal operators of the orbit tori is
`TauCeti.SmoothMappingTorus.embeddedTorusLabel_range_orbitTorus_of_block` when the vertical
restriction of the structure does not depend on `s` along the orbit torus, and is not done
otherwise.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul`: the count
  of the orbit tori in the class `χ (k [γ₀] - j c)`, `k ≥ 1`, is `[tᵏ] ζ_A / |det (1 - A)|`.
* `TauCeti.SmoothMappingTorus.configurationCount_range_orbitTorus_eq_zero_of_coe_eq_smul`: it
  vanishes at every class not of this form.
* `TauCeti.SmoothMappingTorus.`
  `configurationCount_range_orbitTorus_circleCrossHom_fiberCokernelHom_eq_zero_of_coe_eq_smul`: it
  vanishes at the classes of the nonzero torsion labels.
* `TauCeti.SmoothMappingTorus.`
  `configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul`: for `det A = 1`
  the count in the class `χ (k [γ₀] - j c)`, `k ≥ 1`, is the integer `sgn det (1 - A) · k`.
* `TauCeti.SmoothMappingTorus.`
  `configurationCount_range_orbitTorus_circleCrossHom_nsmul_of_coe_eq_catMapUnit_smul`,
  `TauCeti.SmoothMappingTorus.`
  `configurationCount_range_orbitTorus_eq_zero_of_coe_eq_catMapUnit_smul`:
  for the cat map the counts are `1, -1, -2, -3, …` on the multiples of `χ [γ₀]` and `0` elsewhere.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158 (the Gromov series of a mapping torus is its Lefschetz zeta function, Theorem 0.1).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
-/

public section

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {p : ℝ} [Fact (0 < p)] {A : GL (Fin 2) ℤ}
  {φ : (Fin 2 → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ (Fin 2 → AddCircle p)}
  {σ : SmoothTwoForm (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (Fin 2 → AddCircle p)}
  {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {hσc : σ.IsClosed}
  {J : SmoothAlmostComplexStructure
    (𝓘(ℝ).prod (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))))
    (UnitAddCircle × SmoothMappingTorus φ)}
  {κ : Type*} {x : κ → Fin 2 → AddCircle p} {d : κ → ℕ}
  {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  (hJ : ∀ i, ∀ y ∈ range (orbitTorus φ (hxd i)),
    J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2))
  (hpos : ∀ S ∈ range fun i ↦ range (orbitTorus φ (hxd i)),
    0 < areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J S))
  (hfin : ∀ C : ℝ, {S ∈ range fun i ↦ range (orbitTorus φ (hxd i)) |
    areaHom (suspensionClosedForm hσ hσc) (embeddedCurveClass J S) ≤ C}.Finite)
  (hσn : σ.IsNondegenerate)
  (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det (LinearMap.id - fixedPointDerivative
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det (LinearMap.id + fixedPointDerivative
          (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))

include hxd hd hmin hrep hJ hpos hfin hσn hw in
/-- The count of the orbit tori in each class `χ c` is, over `ℚ`, the coefficient at `c` of the
orbit zeta function, for the suspension of a linear automorphism of the two-torus with
nondegenerate iterates. -/
private theorem intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_coe_eq_smul
    (hφ : ⇑φ = fun y ↦ A • y) (hA : ∀ n, 0 < n → (1 - (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) : ℤ) : ℚ) =
      (orbitZeta ℚ (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c := by
  -- Distinct `x i` lie on distinct orbits, since each periodic point lies on exactly one of them.
  have horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k := fun _ _ _ ↦
    eq_of_iterate_eq_of_existsUnique_iterate (fun k ↦ mk_mem_periodicPts (hd k) (hxd k)) hrep
  have hφN (N : ℕ) : IsNondegenerateUpToPeriod (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) φ N :=
    hφ ▸ (AddCircle.isNondegenerateUpToPeriod_generalLinearGroup_smul_iff p A N).2
      fun k hk _ ↦ hA k hk
  exact intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta hxd hφN hd hmin horb hJ hpos
    hfin (by simp) hσn hw ℚ c

include hxd hd hmin hrep hJ hpos hfin hσn hw in
/-- **The orbit-torus counts of the suspension of a linear torus automorphism.** Let `A ∈ GL(2, ℤ)`
act on the torus `Fin 2 → ℝ / pℤ` by a diffeomorphism `φ(y) = A • y` preserving a closed
nondegenerate two-form, with `det (1 - Aⁿ) ≠ 0` for every `n ≥ 1`, and let `x i` be points of least
periods `d i`, one on each periodic orbit of `φ`. Let each orbit torus carry the four-twist weights
of the label read off from its linearized return map, and `J` send `∂_s` to the suspension vector
field along the orbit tori. For `k ≥ 1` and every class `c ∈ ℤ² / (1 - A) ℤ²`, the weighted count
of the configurations of the orbit tori in the class `χ (k [γ₀] - j c)` is
`[tᵏ] ζ_A / |det (1 - A)|`, where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`, `[γ₀]` is the class
of the closed orbit of period `1` through `0` and `j` is
`TauCeti.SmoothMappingTorus.fiberCokernelHom`. -/
theorem intCast_configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul
    (hφ : ⇑φ = fun y ↦ A • y) (hA : ∀ n, 0 < n → (1 - (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0)
    (c : (Fin 2 → ℤ) ⧸
      (LinearMap.range (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin).toAddSubgroup)
    {k : ℕ} (hk : 0 < k) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i)))
        (circleCrossHom φ (k • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
          fiberCokernelHom φ hφ c)) : ℤ) : ℚ) =
      ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff k ((PowerSeries.exp ℚ).subst
          (PowerSeries.mk fun n ↦
            (n : ℚ)⁻¹ • ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det : ℚ))) := by
  rw [intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_coe_eq_smul hxd hd hmin hrep
      hJ hpos hfin hσn hw hφ hA,
    coeff_orbitZeta_closedOrbitHomologyClass_of_coe_eq_smul hφ hA hxd hd hmin hrep ℚ c hk,
    Algebra.algebraMap_self, RingHom.id_apply]

include hxd hd hmin hrep hJ hpos hfin hσn hw in
/-- **The orbit-torus counts of the suspension of a linear torus automorphism vanish off the
orbit classes.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul`, the weighted
count of the configurations of the orbit tori vanishes at every class `B ∈ H₂(X_φ; ℤ)` that is not
of the form `χ (k [γ₀] - j c)` with `k ≥ 0`. -/
theorem configurationCount_range_orbitTorus_eq_zero_of_coe_eq_smul
    (hφ : ⇑φ = fun y ↦ A • y) (hA : ∀ n, 0 < n → (1 - (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0)
    {B : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
    (hB : ∀ (c : (Fin 2 → ℤ) ⧸
        (LinearMap.range (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin).toAddSubgroup) (k : ℕ),
      circleCrossHom φ (k • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
        fiberCokernelHom φ hφ c) ≠ B) :
    configurationCount Disjoint (embeddedCurveClass J) w
      (range fun i ↦ range (orbitTorus φ (hxd i))) B = 0 := by
  by_cases hBχ : B ∈ range (circleCrossHom φ)
  · obtain ⟨h, rfl⟩ := hBχ
    have hh := intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_coe_eq_smul hxd hd
      hmin hrep hJ hpos hfin hσn hw hφ hA h
    rw [coeff_orbitZeta_closedOrbitHomologyClass_eq_zero_of_coe_eq_smul hφ hxd hd ℚ
      fun c k hck ↦ hB c k (congrArg _ hck)] at hh
    exact_mod_cast hh
  · exact configurationCount_eq_zero_of_notMem_range_circleCrossHom hxd hd hmin hJ hBχ

include hxd hd hmin hrep hJ hpos hfin hσn hw in
/-- **The orbit-torus counts of the suspension of a linear torus automorphism vanish at the
nonzero torsion classes.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul`, the
weighted count of the configurations of the orbit tori vanishes in the class `χ (j c)` of every
nonzero torsion label `c`. With the count `Gr(0) = 1` of the empty configuration
(`TauCeti.configurationCount_zero`), this determines the counts in the classes `χ (j c)` of time
period `0`. -/
theorem configurationCount_range_orbitTorus_circleCrossHom_fiberCokernelHom_eq_zero_of_coe_eq_smul
    (hφ : ⇑φ = fun y ↦ A • y) (hA : ∀ n, 0 < n → (1 - (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0)
    {c : (Fin 2 → ℤ) ⧸
      (LinearMap.range (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin).toAddSubgroup}
    (hc : c ≠ 0) :
    configurationCount Disjoint (embeddedCurveClass J) w
      (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ (fiberCokernelHom φ hφ c)) =
      0 := by
  have h := intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_coe_eq_smul hxd hd
    hmin hrep hJ hpos hfin hσn hw hφ hA (fiberCokernelHom φ hφ c)
  rw [coeff_orbitZeta_fiberCokernelHom_eq_zero_of_coe_eq_smul hφ hxd hd ℚ hc] at h
  exact_mod_cast h

include hxd hd hmin hrep hJ hpos hfin hσn hw in
/-- **The integral orbit-torus counts of the suspension of an area-preserving linear torus
automorphism.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul`, if moreover
`det A = 1`, then for `k ≥ 1` and every torsion label `c ∈ ℤ² / (1 - A) ℤ²` the weighted count of
the configurations of the orbit tori in the class `χ (k [γ₀] - j c)` is `sgn det (1 - A) · k`.
Every torsion label receives the same count, and the `|det (1 - A)|` labels together receive
`det (1 - A) · k`, the coefficient of `tᵏ` in `ζ_A = det (1 - t A) / (1 - t)²`. -/
theorem configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul
    (hφ : ⇑φ = fun y ↦ A • y) (hA₁ : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (hA : ∀ n, 0 < n → (1 - (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0)
    (c : (Fin 2 → ℤ) ⧸
      (LinearMap.range (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin).toAddSubgroup)
    {k : ℕ} (hk : 0 < k) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i)))
        (circleCrossHom φ (k • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
          fiberCokernelHom φ hφ c)) =
      SignType.sign (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det * k := by
  have h := intCast_configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul
    hxd hd hmin hrep hJ hpos hfin hσn hw hφ hA c hk
  simp_rw [Matrix.intCast_det_one_sub, Matrix.map_pow] at h
  rw [Matrix.coeff_subst_exp_det_one_sub_pow_fin_two_of_det_eq_one
    ((Int.castRingHom ℚ).det_map_eq_one hA₁) hk.ne', ← Matrix.intCast_det_one_sub] at h
  -- `|det (1 - A)|⁻¹ · k · det (1 - A) = sgn det (1 - A) · k`, as `det (1 - A) ≠ 0`.
  have h₀ : ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det : ℚ) ≠ 0 :=
    Int.cast_ne_zero.2 (by simpa using hA 1 one_pos)
  rw [Nat.cast_natAbs, ← sign_mul_abs ((1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).det : ℚ)] at h
  rw [← Int.cast_inj (α := ℚ), h, Int.cast_mul, Int.cast_natCast, sign_intCast]
  field_simp [abs_ne_zero.2 h₀]
  push_cast
  ring

include hxd hd hmin hrep hJ hpos hfin hσn hw in
/-- **The integral orbit-torus counts of the suspension of a positive hyperbolic linear torus
automorphism.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul` without the
nondegeneracy of the iterates, if `tr A > 2`, then for `k ≥ 1` and every torsion label
`c` the weighted count of the configurations of the orbit tori in the class `χ (k [γ₀] - j c)` is
`-k`, since `det (1 - A) = 2 - tr A < 0`. -/
theorem configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_two_lt_trace
    (hφ : ⇑φ = fun y ↦ A • y) (hA₁ : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : 2 < (A : Matrix (Fin 2) (Fin 2) ℤ).trace)
    (c : (Fin 2 → ℤ) ⧸
      (LinearMap.range (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin).toAddSubgroup)
    {k : ℕ} (hk : 0 < k) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i)))
        (circleCrossHom φ (k • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
          fiberCokernelHom φ hφ c)) =
      -(k : ℤ) := by
  rw [configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul hxd hd hmin
    hrep hJ hpos hfin hσn hw hφ hA₁ (fun _ hn ↦ Matrix.det_one_sub_pow_ne_zero_of_two_lt_abs_trace
      hA₁ (htr.trans_le (le_abs_self _)) hn.ne') c hk,
    sign_neg (by simpa using Matrix.det_one_sub_pow_neg_of_two_lt_trace hA₁ htr one_ne_zero)]
  simp

include hxd hd hmin hrep hJ hpos hfin hσn hw in
/-- **The integral orbit-torus counts of the suspension of a negative hyperbolic linear torus
automorphism.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul` without the
nondegeneracy of the iterates, if `tr A < -2`, then for `k ≥ 1` and every torsion label
`c` the weighted count of the configurations of the orbit tori in the class `χ (k [γ₀] - j c)` is
`k`, since `det (1 - A) = 2 - tr A > 0`. -/
theorem configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_trace_lt_neg_two
    (hφ : ⇑φ = fun y ↦ A • y) (hA₁ : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℤ).trace < -2)
    (c : (Fin 2 → ℤ) ⧸
      (LinearMap.range (1 - (A : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin).toAddSubgroup)
    {k : ℕ} (hk : 0 < k) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i)))
        (circleCrossHom φ (k • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
          fiberCokernelHom φ hφ c)) =
      k := by
  rw [configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_coe_eq_smul hxd hd hmin
    hrep hJ hpos hfin hσn hw hφ hA₁ (fun _ hn ↦ Matrix.det_one_sub_pow_ne_zero_of_two_lt_abs_trace
      hA₁ (by linarith [neg_le_abs (A : Matrix (Fin 2) (Fin 2) ℤ).trace]) hn.ne') c hk,
    sign_pos (by simpa using Matrix.det_one_sub_pow_pos_of_trace_lt_neg_two hA₁ htr odd_one)]
  simp

include hxd hd hmin hrep hJ hpos hfin hσn hw in
/-- **The orbit-torus counts of the suspension of Arnold's cat map.** Let `φ` be the cat map
`y ↦ P • y` of the torus `Fin 2 → ℝ / pℤ`, `P = !![2, 1; 1, 1]`, preserving a closed nondegenerate
two-form, and let `x i` be points of least periods `d i`, one on each periodic orbit of `φ`. Let
each orbit torus carry the four-twist weights of the label read off from its linearized return map,
and `J` send `∂_s` to the suspension vector field along the orbit tori. Then the weighted count of
the configurations of the orbit tori in the class `χ (n [γ₀])` is `1` for `n = 0` and `-n` for
`n ≥ 1`, the coefficients of `(1 - 3 t + t²) / (1 - t)² = 1 - t - 2 t² - 3 t³ - ⋯`, where `[γ₀]` is
the class of the closed orbit of period `1` through `0`. -/
theorem configurationCount_range_orbitTorus_circleCrossHom_nsmul_of_coe_eq_catMapUnit_smul
    (hφ : ⇑φ = fun y ↦ catMapUnit • y) (n : ℕ) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i)))
        (circleCrossHom φ (n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))) =
      if n = 0 then 1 else -(n : ℤ) := by
  split_ifs with hn
  · rw [hn, zero_smul, map_zero]
    exact configurationCount_zero hpos
  · -- The cat map has determinant `1` and trace `3`.
    have h := configurationCount_range_orbitTorus_circleCrossHom_nsmul_sub_of_two_lt_trace hxd hd
      hmin hrep hJ hpos hfin hσn hw hφ (by rw [coe_catMapUnit, det_catMap])
      (by rw [coe_catMapUnit, catMap_def, Matrix.trace_fin_two_of]; norm_num) 0
      (Nat.pos_of_ne_zero hn)
    rwa [map_zero, sub_zero] at h

include hxd hd hmin hrep hJ hpos hfin hσn hw in
/-- **The orbit-torus counts of the suspension of the cat map vanish off the multiples of the
fixed orbit.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`configurationCount_range_orbitTorus_circleCrossHom_nsmul_of_coe_eq_catMapUnit_smul`, the weighted
count of the configurations of the orbit tori vanishes at every class `B ∈ H₂(X_φ; ℤ)` that is not
of the form `χ (n [γ₀])` with `n ≥ 0`. -/
theorem configurationCount_range_orbitTorus_eq_zero_of_coe_eq_catMapUnit_smul
    (hφ : ⇑φ = fun y ↦ catMapUnit • y)
    {B : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
    (hB : ∀ n : ℕ,
      circleCrossHom φ (n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1)) ≠ B) :
    configurationCount Disjoint (embeddedCurveClass J) w
      (range fun i ↦ range (orbitTorus φ (hxd i))) B = 0 := by
  refine configurationCount_range_orbitTorus_eq_zero_of_coe_eq_smul hxd hd hmin hrep hJ hpos hfin
    hσn hw hφ (fun _ hn ↦ det_one_sub_coe_catMapUnit_pow_ne_zero hn.ne') fun c k hck ↦ hB k ?_
  -- Since `det (1 - P) = -1`, the torsion group `ℤ² / (1 - P) ℤ²` is trivial.
  have : Subsingleton ((Fin 2 → ℤ) ⧸
      (LinearMap.range (1 - (catMapUnit : Matrix (Fin 2) (Fin 2) ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.subsingleton_quotient_range_mulVecLin_of_isUnit_det isUnit_det_one_sub_coe_catMapUnit
  rwa [Subsingleton.elim c 0, map_zero, sub_zero] at hck

end TauCeti.SmoothMappingTorus
