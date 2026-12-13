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
  LinearMap.codRestrictOfInjective
    ((markedRowCoordinateTest μ j O e u a).comp (markedRowIntegralVectors μ j O e u).subtype)
    (Algebra.linearMap O K)
    (by simpa only [Algebra.coe_linearMap, Algebra.coe_algebraMap_ofSubsemiring] using
        (Subtype.val_injective : Function.Injective (Subtype.val : O → K))) fun x ↦ by
      have hx : (x : V) ∈ Submodule.integralVectors O (markedRowCoordinateTest μ j O e u) := by
        simpa only [SetLike.mem_coe, markedRowIntegralVectors] using x.property
      simpa only [LinearMap.mem_range, ← Set.mem_range, Algebra.linearMap_apply,
        LinearMap.comp_apply, Submodule.subtype_apply] using
        (Submodule.mem_integralVectors_iff O _).mp hx a

/-- Coercing an integral marked-row coordinate to the ambient ring gives the corresponding
Weyl tensor coordinate. -/
@[simp] theorem coe_markedRowCoord
    (e : C → V →ₗ[K] ⨂[K] w, (BoundedSSYT n (μ w) → K)) (u : ι → K)
    (a : C × (∀ w, BoundedSSYT n (μ w))) (x : markedRowIntegralVectors μ j O e u) :
    (markedRowCoord μ j O e u a x : K) =
      (Basis.piTensorProduct fun w ↦ Pi.basisFun K (BoundedSSYT n (μ w))).repr
        (markedRowScale μ j u (e a.1 (x : V))) a.2 := by
  rw [← Algebra.coe_algebraMap_ofSubsemiring O, ← Algebra.linearMap_apply, markedRowCoord,
    LinearMap.codRestrictOfInjective_comp_apply]
  simp [markedRowCoordinateTest]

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
  simp only [mem_markedRowIntegralVectors_iff, Prod.forall, dvd_def]
  refine forall_congr' fun c ↦
    (forall_repr_markedRowScale_mem_iff μ j O.toSubsemiring p u (e c x)).trans ?_
  refine forall_congr' fun T ↦ exists_congr fun d ↦ ?_
  rw [← Subtype.coe_inj]
  simp only [coe_markedRowCoord, Subring.coe_mul, Subring.coe_pow]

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
  let M := markedRowIntegralVectors μ j O e (fun w ↦ (p : K) * u w)
  let q : O := ⟨p, hp⟩
  let I := C × (∀ w, BoundedSSYT n (μ w))
  let f : I → M →ₗ[O] O := markedRowCoord μ j O e (fun w ↦ (p : K) * u w)
  let degree (a : I) := ∑ w, (a.2 w).weight (j w)
  let L : Submodule O M := ⨅ a : I, Submodule.comap (f a) (Ideal.span {q ^ degree a})
  have hc : (⊤ : Submodule O M).ColengthDvd L (q ^ ∑ a : I, degree a) := by
    -- The single-coordinate bound needs subtraction in `M`. The induced group extends
    -- the existing additive monoid on `M` definitionally, and does not change `V`.
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup O
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Submodule.ColengthDvd.iInf
    intro a
    simpa using Submodule.colengthDvd_inf_comap_span ⊤ (f a) (q ^ degree a)
  refine hc.map M.subtype (by simp [M]) ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  exact (mem_markedRowIntegralVectors_iff_dvd μ j O e p hp u y).mpr fun a ↦
    Ideal.mem_span_singleton.mp (Submodule.mem_comap.mp ((Submodule.mem_iInf _).mp hy a))

end TauCeti.DualWeylModule
