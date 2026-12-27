/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.PrescribedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Data.Set.Infinite
import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.SobolevConvergence
import TauCeti.Geometry.Symplectic.Floer.Plane.Fredholm
import TauCeti.Geometry.Symplectic.Floer.Plane.Rigid.Quadratic
import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Isolation.Quadratic

/-!
# Rigid Floer planes are finite in number

On the plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, fix a perturbation `K` which is `H(t) dt` far
out on the end, and almost complex structures `J(z, x)` on a symplectic vector space `V`. This file
proves that the solutions of the Floer equation `(du - X_K)^{0,1} = 0` with values in a compact set
`B ⊆ V`, with bounded energy and with fixed action at the end (`TauCeti.SymplecticForm.floerPlanes`)
are finite in number, provided that no energy can be lost at the end and that the linearized
operator `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` at each of them, for the cylindrical weight of the plane,
is injective with closed range, as it is when the solution is regular and rigid. For the negative
PSS plane of a Hamiltonian `H`, the coefficients of the unit cycle of Hamiltonian Floer homology are
counts of such solutions.

The following is assumed throughout. The perturbation and `J` are smooth, `J` is tamed by `ω` on
`B`, and beyond some height of the end it depends only on `t` and `x` in the end lift. Every
`1`-periodic orbit of `H` in `B` is nondegenerate, and the suspended Hamiltonian vector field of `H`
is globally Lipschitz, so that its evolution is defined. Apart from this Lipschitz condition on the
end Hamiltonian, no bound on `J`, `K` or their derivatives is assumed outside `B`.

* **Isolation.** Let `v` be a solution with `D_v` injective with closed range. Solutions `w_k` with
  the same action at the end that converge to `v` in `C¹`, locally uniformly on the plane, lose no
  energy at the end, so they converge to `v` in `W^{1,2}` and, by Morrey's estimate in `W^{1,3}`,
  uniformly. The error of the linearization is quadratic, so `w_k = v` for large `k`.
* **Excluding breaking.** A sequence of solutions has a subsequence converging in `C¹`, locally
  uniformly, to a solution whose action at the end is some `b ∈ [a - E, a]`, where `E` bounds the
  energy and `a` is the action of the sequence. This `b` is the action of a `1`-periodic orbit of
  `H` in `B`. So `b = a` if no such orbit has action in `[a - E, a)`.
* **Finiteness.** A sequence of distinct solutions would then accumulate at an isolated one.
* **Index zero.** A surjective operator of index zero with finite-dimensional kernel is bijective.
  So the finiteness holds if every `D_u` is onto, with finite-dimensional kernel and of index zero.

For the PSS planes themselves, with `J` compatible with `ω` on `B`, the operators `D_u` are
Fredholm, and it remains to assume that they are onto and of index zero. The negative plane given by
`H` is the positive plane given by the reversed Hamiltonian `-H(-t)`, whose orbits are those of `H`
run backwards, with the opposite actions. So for the negative plane the condition on the actions is
that no orbit of `H` in `B` has action in `(a, a + E]`.

## Main results

* `TauCeti.SymplecticForm.eventually_eq_of_mem_floerPlanes_of_injective`: regular rigid planes are
  isolated.
* `TauCeti.SymplecticForm.eq_of_mem_floerPlanes_of_forall_hamiltonianAction_notMem`: an action gap
  excludes breaking at the end.
* `TauCeti.SymplecticForm.finite_floerPlanes_of_injective`: finiteness when every `D_u` is injective
  with closed range and no solution has the action of a broken limit.
* `TauCeti.SymplecticForm.finite_floerPlanes_of_surjective_of_index_eq_zero`: finiteness below the
  action gap when every `D_u` is onto, with finite-dimensional kernel and of index zero.
* `TauCeti.SymplecticForm.finite_floerPlanes_perturbation_positive` and
  `TauCeti.SymplecticForm.finite_floerPlanes_perturbation_negative`: finiteness for the PSS planes.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  moduli spaces of PSS planes and their counts.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on regular solutions as zeros of a Fredholm
  section, and Chapter 4, on compactness.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 3, on the finiteness of the moduli spaces of index one
  cylinders modulo translation.
-/

public section

open Filter Set Function Topology MeasureTheory
open TauCeti.Complex (realChart contDiff_realChart)
open TauCeti.ConformalSobolev TauCeti.Floer TauCeti.Floer.PSSPlane
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V} {B : Set V}
  {E a : ℝ}

/-! ### Isolation -/

/-- **A regular rigid Floer plane is isolated.** Let `K` be equal to `H(t) dt` beyond the height
`T₀` of the end, for a `1`-periodic Hamiltonian `H`, and let the perturbation and `J(z, x)` be
smooth. Suppose that beyond `T₀` the structures `J(z, x)` read in the end lift are `J_e(t, x)`,
tamed by `ω` for `x` in the compact set `B`, that the suspended Hamiltonian vector field of `H` is
globally Lipschitz, so that its evolution is defined, and that every `1`-periodic orbit of `H` in
`B` is nondegenerate.

Let `v` be a Floer plane in `B`, with energy at most `E` and action `a` at the end, whose linearized
operator `D_v : W^{1,2}(ℂ, V) → L²(ℂ, V)` is injective with closed range. If `w_k` are Floer planes
with the same bounds and the same action at the end that converge to `v` in `C¹`, locally uniformly
on the plane, then `w_k = v` for all large `k`. -/
theorem eventually_eq_of_mem_floerPlanes_of_injective
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E a)
    (hinj : Injective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v))
    (hclosed : IsClosed (range (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) v)))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, w k ∈ ω.floerPlanes K J H B E a) (hwv : TendstoLocallyUniformly w v l)
    (hdwv : TendstoLocallyUniformly (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ v) l) :
    ∀ᶠ k in l, w k = v := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hs {f : ℝ × ℝ → V} (hf : f ∈ ω.floerPlanes K J H B E a) : ContDiff ℝ 2 f :=
    (contDiff_of_mem_floerPlanes (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hf).of_le
      (hle (n := 2))
  have hsob (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :=
    eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_of_mem_floerPlanes hKH hH hB hJet hJeq
      hL hnd hKs hKt hJ hv hw hwv hdwv p hpt
  -- Convergence in `W^{1,3}` is uniform convergence, by Morrey's estimate.
  have : Fact ((1 : ℝ≥0∞) ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨M, hM⟩ := hasBoundedGeometry_cylindricalWeight.exists_enorm_le_mul_eLpNorm_orthonormalJet
    (V := V) (p := 3) (by norm_num)
  have hunif : TendstoUniformlyOn w v l univ := by
    refine EMetric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    have h0 := ENNReal.Tendsto.const_mul (hsob ((3 : ℝ≥0) : ℝ≥0∞) ENNReal.coe_ne_top).2
      (.inr (ENNReal.coe_ne_top (r := M)))
    rw [mul_zero] at h0
    filter_upwards [h0.eventually (Iio_mem_nhds hε)] with k hk z hz
    rw [edist_comm, eDist_eq_eNorm_sub]
    exact (hM (w k - v) (((hs (hw k)).sub (hs hv)).of_le one_le_two).contDiffOn z hz).trans_lt hk
  -- The error of the linearization at `v` is quadratic, uniformly on the plane.
  obtain ⟨C, hC⟩ := exists_forall_norm_inv_sqrt_cylindricalWeight_smul_fderiv_le_of_mem_floerPlanes
    hKH hH hB hJet hJeq hL hnd hKs hKt hJ hv
  obtain ⟨δ, hδ, A, hA⟩ := exists_pos_forall_mem_floerPlanes_norm_floerLinearization_le hKH hH hB
    hJeq (hKs.of_le (hle (n := 3))) (hKt.of_le (hle (n := 3))) (hJ.of_le (hle (n := 2))) hv hC
  refine (eventually_eqOn_of_injective_floerConformalSobolevOperator isWeight_cylindricalWeight
    (fun _ hξ ↦ toLp_orthonormalJet_mem_W1p ENNReal.ofNat_ne_top (contDiffOn_univ.1 hξ))
    (hs hv).contDiffOn
    (memLp_floerConformalJetCoeff_of_mem_floerPlanes hKH hH hB hJet hJeq hL hnd hKs hKt hJ hv)
    hinj hclosed (fun k ↦ (hs (hw k)).contDiffOn) hunif (hsob 2 ENNReal.ofNat_ne_top).1 (A := A)
    ?_).mono fun k hk ↦ (eqOn_univ _ _).1 hk
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif δ hδ] with k hk z hz
  refine hA E a (w k) (hw k) z ?_
  rw [Pi.sub_apply, ← dist_eq_norm, dist_comm]
  exact (hk z hz).le

/-! ### Finiteness -/

/-- **An action gap excludes breaking at the end.** Let the data be as in
`TauCeti.SymplecticForm.eventually_eq_of_mem_floerPlanes_of_injective`. If no `1`-periodic orbit of
`H` in `B` has action in `[a - E, a)`, then a Floer plane in `B` whose action `b` at the end lies in
`[a - E, a]` has action `b = a`: its action is that of an orbit. By
`TauCeti.SymplecticForm.exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes`, limits of planes
of action `a` and energy at most `E` have such an action `b`. -/
theorem eq_of_mem_floerPlanes_of_forall_hamiltonianAction_notMem
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B) (hJet : ∀ t, ∀ x ∈ B, ω.Tames (Je t x))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hgap : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      ω.hamiltonianAction H y ∉ Ico (a - E) a)
    {E' b : ℝ} (hb : b ∈ Icc (a - E) a) {v : ℝ × ℝ → V} (hv : v ∈ ω.floerPlanes K J H B E' b) :
    b = a := by
  obtain ⟨y, hyper, hy, hyB, hA, -⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_le_exp_of_mem_floerPlanes hKH hH hB hJet hJeq
      hL hnd hKs hKt hJ hv
  by_contra hne
  exact hgap y hyper hy hyB (hA ▸ ⟨hb.1, hb.2.lt_of_ne hne⟩)

/-- **Finiteness of rigid Floer planes.** For data as in
`TauCeti.SymplecticForm.eventually_eq_of_mem_floerPlanes_of_injective`, with `J(z, x)` tamed by `ω`
for every `z` and every `x ∈ B`, consider the Floer planes in the compact set `B` with energy at
most `E`, `E ≥ 0`, and action `a` at the end. Suppose that the linearized operator
`D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` at each of them is injective with closed range, and that there are
none with an action `b ≠ a` in `[a - E, a]`, which are the possible actions of limits that lose
energy at the end. Then these planes are finite in number. -/
theorem finite_floerPlanes_of_injective
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (hE₀ : 0 ≤ E)
    (hinj : ∀ u ∈ ω.floerPlanes K J H B E a, Injective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hclosed : ∀ u ∈ ω.floerPlanes K J H B E a, IsClosed (range
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u)))
    (hbreak : ∀ b ∈ Icc (a - E) a, (ω.floerPlanes K J H B E b).Nonempty → b = a) :
    (ω.floerPlanes K J H B E a).Finite := by
  have hJet (t : ℝ) (x : V) (hx : x ∈ B) : ω.Tames (Je t x) := by
    simpa only [hJeq (T₀, t) le_rfl] using hJt (realChart positive.cylindricalEndLift (T₀, t)) x hx
  -- A sequence of them has a subsequence converging to one of them, which is isolated.
  rw [← image_id (ω.floerPlanes K J H B E a)]
  refine finite_image_of_forall_exists_strictMono_eventually_eq fun w hw ↦ ?_
  obtain ⟨φ, hφ, b, hb, v, hv, hconv, hdconv⟩ :=
    exists_subseq_tendstoLocallyUniformly_fderiv_floerPlanes hKH hH hB hJeq hL hnd hKs hKt hJ hJt
      hE₀ hw
  -- No energy is lost at the end, so the limit is a plane of the same kind.
  obtain rfl := hbreak b hb ⟨v, hv⟩
  exact ⟨φ, hφ, v, eventually_eq_of_mem_floerPlanes_of_injective hKH hH hB hJet hJeq hL hnd hKs hKt
    hJ hv (hinj v hv) (hclosed v hv) (fun n ↦ hw (φ n)) hconv hdconv⟩

/-- **Finiteness of the Floer planes of index zero for regular data.** For data as in
`TauCeti.SymplecticForm.finite_floerPlanes_of_injective`, the Floer planes in `B` with energy at
most `E` and action `a` at the end are finite in number if no `1`-periodic orbit of `H` in `B` has
action in `[a - E, a)`, and at each of them the linearized operator
`D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` is onto, with finite-dimensional kernel and of index zero. These
conditions replace the injectivity, closed-range and no-breaking hypotheses there. -/
theorem finite_floerPlanes_of_surjective_of_index_eq_zero
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ (positive.endCoord w).re →
      K w x = H (positive.endCoord w).im x • positive.endAngularForm w)
    (hH : Periodic H 1) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContDiff ℝ (⊤ : ℕ∞)
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) (hE₀ : 0 ≤ E)
    (hfin : ∀ u ∈ ω.floerPlanes K J H B E a, FiniteDimensional ℝ
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker)
    (hsurj : ∀ u ∈ ω.floerPlanes K J H B E a, Surjective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hindex : ∀ u ∈ ω.floerPlanes K J H B E a,
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u).index = 0)
    (hgap : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      ω.hamiltonianAction H y ∉ Ico (a - E) a) :
    (ω.floerPlanes K J H B E a).Finite := by
  have hJet (t : ℝ) (x : V) (hx : x ∈ B) : ω.Tames (Je t x) := by
    simpa only [hJeq (T₀, t) le_rfl] using hJt (realChart positive.cylindricalEndLift (T₀, t)) x hx
  exact finite_floerPlanes_of_injective hKH hH hB hJeq hL hnd hKs hKt hJ hJt hE₀
    (fun u hu ↦ (ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ (hfin u hu)
      (hsurj u hu) (hindex u hu)).injective)
    (fun u hu ↦ by rw [(hsurj u hu).range_eq]; exact isClosed_univ)
    fun _ hb ⟨_, hv⟩ ↦ eq_of_mem_floerPlanes_of_forall_hamiltonianAction_notMem hKH hH hB hJet hJeq
      hL hnd hKs hKt hJ hgap hb hv

/-! ### PSS planes -/

/-- **Finiteness of the rigid positive PSS planes.** Let `H` be a smooth `1`-periodic Hamiltonian
with globally Lipschitz suspended vector field whose `1`-periodic orbits in a compact set `B` are
nondegenerate. Let `J(z, x)` be smooth almost complex structures, compatible with `ω` for `x ∈ B`,
which beyond the height `T₀` of the end are `J_e(t, x)` in the end lift.

Consider the solutions of the Floer equation of the positive PSS plane of `H` with values in `B`,
energy at most `E`, `E ≥ 0`, and action `a` at the end. If the linearized operator
`D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` at each of them is onto and of index zero, and no `1`-periodic
orbit of `H` in `B` has action in `[a - E, a)`, then these planes are finite in number. -/
theorem finite_floerPlanes_perturbation_positive (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z, ∀ x ∈ B, ω.Compatible (J z x)) (hE₀ : 0 ≤ E)
    (hsurj : ∀ u ∈ ω.floerPlanes (positive.perturbation H) J H B E a, Surjective
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hindex : ∀ u ∈ ω.floerPlanes (positive.perturbation H) J H B E a,
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).index = 0)
    (hgap : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      ω.hamiltonianAction H y ∉ Ico (a - E) a) :
    (ω.floerPlanes (positive.perturbation H) J H B E a).Finite := by
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hKs := contDiff_uncurry_perturbation (p := positive) hH hHs 1
  have hKt := contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I
  have hJep : Periodic Je 1 :=
    periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive T₀)
      fun t ↦ hJeq (T₀, t) le_rfl
  have hJec (t : ℝ) (x : V) (hx : x ∈ B) : ω.Compatible (Je t x) := by
    simpa only [hJeq (T₀, t) le_rfl] using hJc (realChart positive.cylindricalEndLift (T₀, t)) x hx
  -- The perturbation is `H(t) dt` beyond the height `2`.
  refine finite_floerPlanes_of_surjective_of_index_eq_zero (T₀ := max T₀ 2)
    (fun w x _ hw ↦ positive.perturbation_eq_smul_endAngularForm
      (by simpa using (le_max_right _ _).trans hw) x) hH hB
    (fun ζ hζ ↦ hJeq ζ ((le_max_left _ _).trans hζ)) hL hnd hKs hKt hJ
    (fun z x hx ↦ (hJc z x hx).tames) hE₀ (fun u hu ↦ ?_) hsurj hindex hgap
  -- The linearized operators are Fredholm, since the planes have finite energy.
  exact (ω.isFredholm_floerConformalSobolevOperator_of_finite_energy_positive hH
    (hHs.of_le (hle (n := 4))) hL hB
    (contDiff_uncurry_endStructure_of_eq (fun ζ hζ ↦ hJeq ζ hζ.le) (hJ.of_le (hle (n := 2)))) hJep
    hJec (r := Real.exp (2 * Real.pi * T₀))
    (fun _ ↦ (hJ.of_le (hle (n := 3))).contDiffAt)
    (fun _ ↦ positive.apply_eq_of_forall_realChart_cylindricalEndLift_eq
      (fun ζ hζ ↦ hJeq ζ (by simpa using hζ.le)))
    ((contDiff_of_mem_floerPlanes (hKs.of_le (by simp)) (hKt.of_le (by simp)) hJ hu).of_le
      (hle (n := 3))) (fun z _ ↦ hJc z _ (apply_mem_of_mem_floerPlanes hu z))
    (fun z _ ↦ apply_mem_of_mem_floerPlanes hu z)
    (fun z _ ↦ isComplexLinearMap_of_mem_floerPlanes hu z)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((setLIntegral_le_lintegral _ _).trans
      (lintegral_floerEnergyDensity_le_of_mem_floerPlanes hu))) hnd).finite_ker

/-- **Finiteness of the rigid negative PSS planes.** Let `H` be a smooth `1`-periodic Hamiltonian
with globally Lipschitz suspended vector field whose `1`-periodic orbits in a compact set `B` are
nondegenerate. Let `J(z, x)` be smooth almost complex structures, compatible with `ω` for `x ∈ B`,
which on the part `s ≤ -T₀` of the end are `J_e(t, x)` in the end lift
`φ⁻(s, t) = exp (-2π (s + i t))` of the negative plane.

Consider the solutions of the Floer equation of the negative PSS plane of `H` with values in `B`,
energy at most `E`, `E ≥ 0`, and `H`-action `a` at the end, that is, action `-a` for the reversed
Hamiltonian `-H(-t)` (`TauCeti.SymplecticForm.mem_floerPlanes_perturbation_negative`). If the
linearized operator `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` at each of them is onto and of index zero, and
no `1`-periodic orbit of `H` in `B` has action in `(a, a + E]`, then these planes are finite in
number. The unit cycle of Floer homology counts, for each orbit, those of them that converge to
it. -/
theorem finite_floerPlanes_perturbation_negative (hH : Periodic H 1)
    (hHs : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hB : IsCompact B)
    (hJeq : ∀ ζ : ℝ × ℝ, ζ.1 ≤ -T₀ → J (realChart negative.cylindricalEndLift ζ) = Je ζ.2)
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJc : ∀ z, ∀ x ∈ B, ω.Compatible (J z x)) (hE₀ : 0 ≤ E)
    (hsurj : ∀ u ∈ ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E (-a),
      Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u))
    (hindex : ∀ u ∈ ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E (-a),
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ negative.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u).index = 0)
    (hgap : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
      ω.hamiltonianAction H y ∉ Ioc a (a + E)) :
    (ω.floerPlanes (negative.perturbation H) J (fun t x ↦ -H (-t) x) B E (-a)).Finite := by
  have hH' : Periodic (fun t x ↦ -H (-t) x) 1 := by simpa using negative.periodic_endSign_mul hH
  have hL' := ω.lipschitzWith_timeDependentHamiltonianSuspension_reverse hL
  have hle {n : ℕ} : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  rw [perturbation_negative] at hsurj hindex ⊢
  -- The orbits of the reversed Hamiltonian are those of `H` run backwards.
  have hrev {y : ℝ → V} := ω.hasDerivAt_comp_neg_of_hasDerivAt_hamiltonianVectorField_reverse
    (H := H) (x := y)
  refine finite_floerPlanes_perturbation_positive (T₀ := T₀) (Je := fun t ↦ Je (-t)) hH'
    hHs.uncurry_neg_comp_neg hB (fun ζ hζ ↦ ?_) hL' (fun y hyper hy hyB ↦ ?_) hJ hJc hE₀ hsurj
    hindex fun y hyper hy hyB hA ↦ ?_
  · -- The end lift of the negative plane is that of the positive plane after `ζ ↦ -ζ`.
    rw [← hJeq (-ζ.1, -ζ.2) (neg_le_neg hζ)]
    simp [TauCeti.Complex.realChart_apply, cylindricalEndLift_negative, ← map_neg]
  · have h := hnd (fun t ↦ y (-t)) hyper.comp_neg (hrev hy) fun t ↦ hyB (-t)
    exact ω.isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse hL hL'
      (hHs.of_le (hle (n := 2))) hH hyper hy (by simpa only [neg_zero] using h)
  · -- Reversing time negates the action.
    have h := ω.hamiltonianAction_comp_neg hH hyper.comp_neg
    simp only [neg_neg] at h
    rw [h] at hA
    exact hgap (fun t ↦ y (-t)) hyper.comp_neg (hrev hy) (fun t ↦ hyB (-t))
      ⟨by linarith [hA.2], by linarith [hA.1]⟩

end TauCeti.SymplecticForm
