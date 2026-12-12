/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MarkedRow.Basic
public import TauCeti.RingTheory.Valuation.ColengthDvd

/-!
# Colength of the direct marked-row lattice

Test integrality at finitely many Weyl tensor evaluations, for example values of a level form
at class representatives. At the direct shift, integrality is equivalent to power-divisibility
of the mirror coordinates. Over a valuation ring the determinant cost is one power of the
level scalar per marked-row occurrence, summed over all class and tableau coordinates.

The local comparison corresponds to `New.Data.colengthDvd_integralFormsAt_diagPointN` in
[lsernau/grh-lean, `New/UpperBound/Divisibility/ColengthAtLevel.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Divisibility/ColengthAtLevel.lean
-/

public noncomputable section

open Module
open scoped TensorProduct

namespace TauCeti.DualWeylModule

variable {K ι C V : Type*} [CommRing K] [AddCommMonoid V] [Module K V] {n : ℕ}
  (μ : ι → YoungDiagram) (j : ι → Fin n) (O : Subring K)

section Finite

variable [Finite ι]

private def markedRowCoordinateTest
    (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K)) (u : ι → K)
    (a : C × (∀ w, BoundedSSYT n (μ w))) : V →ₗ[O] K :=
  (((Basis.piTensorProduct fun w ↦ Pi.basisFun K (BoundedSSYT n (μ w))).coord a.2).comp
    ((markedRowScale μ j u).comp (e a.1))).restrictScalars O

/-- The submodule of vectors with integral coordinates at each evaluation after scaling the
marked rows by `u`. The scaling is applied to the values of the evaluations, so one uses the
inverse lattice shift for `u`. -/
def markedRowIntegralVectors (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K))
    (u : ι → K) : Submodule O V :=
  Submodule.integralVectors O (markedRowCoordinateTest μ j O e u)

/-- Membership in the marked-row lattice is integrality of all the rescaled coordinates. -/
@[simp] theorem mem_markedRowIntegralVectors_iff
    (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K)) (u : ι → K) {x : V} :
    x ∈ markedRowIntegralVectors μ j O e u ↔
      ∀ c T, (Basis.piTensorProduct fun w ↦ Pi.basisFun K (BoundedSSYT n (μ w))).repr
        (markedRowScale μ j u (e c x)) T ∈ O := by
  simp [markedRowIntegralVectors, markedRowCoordinateTest, Prod.forall]

/-- Pulling back a marked-row lattice along a linear map precomposes its evaluations. -/
@[simp] theorem comap_markedRowIntegralVectors {U : Type*} [AddCommMonoid U] [Module K U]
    (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K)) (u : ι → K) (f : U →ₗ[K] V) :
    (markedRowIntegralVectors μ j O e u).comap (f.restrictScalars O) =
      markedRowIntegralVectors μ j O (fun c ↦ (e c).comp f) u := by
  ext x
  simp [LinearMap.comp_apply]

/-- The integral tableau coordinate at the chosen evaluation of a vector in the marked-row
lattice. -/
def markedRowCoord (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K)) (u : ι → K)
    (a : C × (∀ w, BoundedSSYT n (μ w))) : markedRowIntegralVectors μ j O e u →ₗ[O] O :=
  Submodule.integralVectorsCoord O (markedRowCoordinateTest μ j O e u) a

/-- Coercing an integral marked-row coordinate to the ambient ring gives the corresponding
Weyl tensor coordinate. -/
@[simp] theorem coe_markedRowCoord
    (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K)) (u : ι → K)
    (a : C × (∀ w, BoundedSSYT n (μ w))) (x : markedRowIntegralVectors μ j O e u) :
    (markedRowCoord μ j O e u a x : K) =
      (Basis.piTensorProduct fun w ↦ Pi.basisFun K (BoundedSSYT n (μ w))).repr
        (markedRowScale μ j u (e a.1 (x : V))) a.2 := by
  unfold markedRowIntegralVectors at x
  exact (Submodule.coe_integralVectorsCoord O (markedRowCoordinateTest μ j O e u) a x).trans
    (by simp [markedRowCoordinateTest])

/-- Applying additional integral marked-row scalars preserves integrality at the base shift. -/
theorem markedRowIntegralVectors_le_mul
    (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K)) (u : ι → K) {v : ι → K}
    (hv : ∀ w, v w ∈ O) :
    markedRowIntegralVectors μ j O e u ≤ markedRowIntegralVectors μ j O e (fun w ↦ v w * u w) := by
  intro x hx
  rw [mem_markedRowIntegralVectors_iff] at hx ⊢
  simp only [markedRowScale_mul, LinearMap.comp_apply]
  exact fun c T ↦ repr_markedRowScale_mem μ j O.toSubsemiring hv
    (markedRowScale μ j u (e c x)) T (hx c T)

/-- Ordinary integral evaluations remain integral at a shift with integral inverse scalars.
In particular this gives inclusion of the unshifted lattice in the mirror lattice when the
mirror shift uses the inverse of an integral scalar on the complementary factors. -/
theorem markedRowIntegralVectors_one_le
    (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K)) {u : ι → K} (hu : ∀ w, u w ∈ O) :
    markedRowIntegralVectors μ j O e 1 ≤ markedRowIntegralVectors μ j O e u := by
  simpa only [Pi.one_apply, mul_one] using markedRowIntegralVectors_le_mul μ j O e 1 hu

end Finite

private theorem markedRowCoordinateTest_const_mul [Fintype ι]
    (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K)) (p : K) (u : ι → K) :
    markedRowCoordinateTest μ j O e (fun w ↦ p * u w) = fun a ↦
      p ^ (∑ w, (a.2 w).weight (j w)) • markedRowCoordinateTest μ j O e u a := by
  funext a
  ext x
  simp only [markedRowCoordinateTest, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.restrictScalars_apply, LinearMap.comp_apply, Basis.coord_apply,
    repr_markedRowScale_const_mul]

/-- A vector in the lattice tested at `p * u` belongs to the lattice tested at `u` exactly
when each of its integral coordinates is divisible in `O` by `p` to its marked-row degree. -/
theorem mem_markedRowIntegralVectors_iff_dvd [Fintype ι]
    (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K))
    (p : Kˣ) (hp : (p : K) ∈ O) (u : ι → K)
    (x : markedRowIntegralVectors μ j O e (fun w ↦ (p : K) * u w)) :
    (x : V) ∈ markedRowIntegralVectors μ j O e u ↔
      ∀ a : C × (∀ w, BoundedSSYT n (μ w)),
        (⟨(p : K), hp⟩ : O) ^ (∑ w, (a.2 w).weight (j w)) ∣
          markedRowCoord μ j O e (fun w ↦ (p : K) * u w) a x := by
  let t := markedRowCoordinateTest μ j O e u
  let s := markedRowCoordinateTest μ j O e (fun w ↦ (p : K) * u w)
  let q (a : C × (∀ w, BoundedSSYT n (μ w))) : O :=
    ⟨(p : K), hp⟩ ^ (∑ w, (a.2 w).weight (j w))
  revert x
  -- State the goal with the underlying tests so the rewrite also updates the domain of `x`.
  change ∀ x : Submodule.integralVectors O s, (x : V) ∈ Submodule.integralVectors O t ↔
    ∀ a, q a ∣ Submodule.integralVectorsCoord O s a x
  rw [show s = (fun a ↦ (q a : K) • t a) from markedRowCoordinateTest_const_mul μ j O e p u]
  exact Submodule.mem_integralVectors_iff_dvd O t q
    (fun a ↦ (p.isUnit.pow (∑ w, (a.2 w).weight (j w))).isRegular.left)

/-- In the ambient lattice tested at `p * u`, the sublattice tested at `u` has colength
dividing `p` to the sum of the marked-row degrees over all evaluations and tableaux.
The evaluations need not be independent or surjective. For complementary direct and mirror
shifts, take `u w` to be `p⁻¹` on the direct factors and `1` on the others. -/
theorem colengthDvd_markedRowIntegralVectors [Fintype ι] [DecidableEq ι] [Fintype C]
    [PreValuationRing O] (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K))
    (p : Kˣ) (hp : (p : K) ∈ O)
    (u : ι → K) :
    (markedRowIntegralVectors μ j O e (fun w ↦ (p : K) * u w)).ColengthDvd
      (markedRowIntegralVectors μ j O e u)
      ((⟨(p : K), hp⟩ : O) ^ ∑ a : C × (∀ w, BoundedSSYT n (μ w)), ∑ w, (a.2 w).weight (j w)) := by
  rw [markedRowIntegralVectors, markedRowIntegralVectors, markedRowCoordinateTest_const_mul,
    ← Finset.prod_pow_eq_pow_sum]
  exact Submodule.colengthDvd_integralVectors_smul O (markedRowCoordinateTest μ j O e u)
    (fun a ↦ (⟨(p : K), hp⟩ : O) ^ (∑ w, (a.2 w).weight (j w)))
    (fun a ↦ (p.isUnit.pow (∑ w, (a.2 w).weight (j w))).isRegular.left)

end TauCeti.DualWeylModule
