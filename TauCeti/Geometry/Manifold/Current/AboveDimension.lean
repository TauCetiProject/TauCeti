/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Normal

/-!
# Forms and currents above the dimension vanish

On a manifold modelled on a finite-dimensional space `E`, an alternating `k`-form on a tangent
space vanishes when `k` exceeds the dimension of `E`. Hence every test `k`-form is zero
(`TauCeti.TestForm.eq_zero_of_finrank_lt`), the space of test `k`-forms is a subsingleton, and
every `k`-current is zero (`TauCeti.Current.eq_zero_of_finrank_lt`); in particular it has mass
zero and is normal.

This is the manifold counterpart of the vanishing of Euclidean test forms of degree above the
dimension (`TestFunction.eq_zero_of_finrank_lt`,
`TauCeti/Analysis/Distribution/TestFunction/TopDegree.lean`).

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

namespace TestForm

/-- A test `k`-form is zero when `k` exceeds the dimension. -/
theorem eq_zero_of_finrank_lt (h : Module.finrank ℝ E < k) (s : TestForm I M k) : s = 0 := by
  apply formEquiv.injective
  rw [formEquiv.map_zero]
  refine BundleTest.ext fun x ↦ ?_
  rw [BundleTest.zero_apply]
  -- `TangentSpace I x` is the model space `E` by definition.
  have hx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  exact (formEquiv s x).eq_zero_of_finrank_lt (by simpa [hx] using h)

/-- The test `k`-forms form a subsingleton when `k` exceeds the dimension. -/
theorem subsingleton_of_finrank_lt (h : Module.finrank ℝ E < k) :
    Subsingleton (TestForm I M k) :=
  ⟨fun s t ↦ (eq_zero_of_finrank_lt h s).trans (eq_zero_of_finrank_lt h t).symm⟩

end TestForm

namespace Current

/-- A `k`-current is zero when `k` exceeds the dimension. -/
theorem eq_zero_of_finrank_lt (h : Module.finrank ℝ E < k) (T : Current I M k) : T = 0 := by
  ext s
  rw [TestForm.eq_zero_of_finrank_lt h s, map_zero]
  rfl

/-- The `k`-currents form a subsingleton when `k` exceeds the dimension. -/
theorem subsingleton_of_finrank_lt (h : Module.finrank ℝ E < k) :
    Subsingleton (Current I M k) :=
  ⟨fun T S ↦ (eq_zero_of_finrank_lt h T).trans (eq_zero_of_finrank_lt h S).symm⟩

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A `k`-current has mass zero when `k` exceeds the dimension. -/
theorem mass_eq_zero_of_finrank_lt (h : Module.finrank ℝ E < k) (T : Current I M k) :
    mass T = 0 := by
  rw [eq_zero_of_finrank_lt h T, mass_zero]

variable [I.Boundaryless] [T2Space M] [LindelofSpace M]

/-- A `k`-current is normal when `k` exceeds the dimension. -/
theorem isNormal_of_finrank_lt (h : Module.finrank ℝ E < k) (T : Current I M k) : IsNormal T := by
  rw [eq_zero_of_finrank_lt h T]
  exact isNormal_zero

end Current

end TauCeti
