/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Period
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints.Norm
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Curve
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# The index kills the cokernel of `Pic(X) → Pic_{X/k}(k)`

Let `X` be a proper geometrically integral scheme over a field `k`, such as a smooth projective
geometrically connected curve. A section `c` of the relative
Picard sheaf `Pic_{X/k}(k)`, a `k`-rational divisor class, need not be the class of a line bundle
on `X` when `X` has no rational point. This file bounds the failure by the index of `X`.

* At a point `x` of `X` with residue field `κ(x)` finite over `k`, the curve acquires the
  rational point `Spec κ(x) ⟶ X_{κ(x)}`, so the norm along `X_{κ(x)} ⟶ X` exhibits
  `[κ(x) : k] • c` as the class of a line bundle on `X`
  (`TauCeti.AlgebraicGeometry.picardSheafPoints.residueDegree_smul_mem_range_ofLineBundleClass`).
  When `κ(x)` is infinite over `k` the residue degree is `0` and the statement is trivial.
* If moreover `X` has dimension at most one, the degree of an effective Cartier divisor on `X` is
  the sum of the residue degrees of its points, weighted by their multiplicities. So **the index
  of `X` kills the cokernel of `Pic(X) → Pic_{X/k}(k)`**: `curveIndex f • c` is the class of a
  line bundle on `X`
  (`TauCeti.AlgebraicGeometry.picardSheafPoints.curveIndex_smul_mem_range_ofLineBundleClass`).
* In particular, **for a curve of index one every `k`-rational divisor class is the class of a
  line bundle on `X`**
  (`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_surjective_of_curveIndex_eq_one`).
  This is how a rational divisor of odd degree on a hyperelliptic curve, which always carries a
  rational divisor of degree two, makes every rational divisor class representable.

The bound is sharp in general: the pointless real conic has index two, and there `Pic(X) = 2ℤ`
has index two in `Pic_{X/ℝ}(ℝ) = ℤ`.

## References

* B. Poonen, M. Stoll, *The Cassels–Tate pairing on polarized abelian varieties*, Ann. of Math.
  150 (1999), Sections 2 and 8.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.picardSheafPoints

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **The residue degree of a point kills the cokernel of `Pic(X) → Pic_{X/k}(k)`.** Let `X` be
universally closed, quasi-separated and geometrically integral over `k`, for instance proper and
geometrically integral, and let `x` be a point of `X`. Then for every
`k`-rational divisor class `c ∈ Pic_{X/k}(k)`, the multiple `[κ(x) : k] • c` is the class of a
line bundle on `X`, the norm of a line bundle on `X_{κ(x)}`, where `X` acquires a rational point.
The residue degree is `0` when `κ(x)` is infinite over `k`. -/
theorem residueDegree_smul_mem_range_ofLineBundleClass [UniversallyClosed f] [QuasiSeparated f]
    [GeometricallyIntegral f] (x : X) (c : picardSheafPoints f) :
    f.residueDegree x • c ∈ (ofLineBundleClass f).range := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  by_cases h : f.residueDegree x = 0
  · rw [h, zero_smul]
    exact zero_mem _
  -- Over the residue field `κ(x)`, finite over `k`, the point `x` is a rational point of `X_κ(x)`.
  have hx : f.residueDegree x = Module.finrank k (X.residueField x) :=
    X.residueDegree_over_eq_finrank x
  have : FiniteDimensional k (X.residueField x) := Module.finite_of_finrank_pos (by omega)
  have hg : X.fromSpecResidueField x ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField x))) :=
    X.fromSpecResidueField_comp_over (k := k) x
  rw [hx]
  exact finrank_smul_mem_range_ofLineBundleClass (L := X.residueField x) f
    (pullback.lift (𝟙 _) (X.fromSpecResidueField x) (by rw [Category.id_comp, hg]))
    (pullback.lift_fst _ _ _) c

/-- **The index kills the cokernel of `Pic(X) → Pic_{X/k}(k)`.** Let `X` be a proper
geometrically integral curve over `k`, possibly without a rational point. Then for every
`k`-rational divisor class `c ∈ Pic_{X/k}(k)`, the multiple `curveIndex f • c` is the class of a
line bundle on `X`. -/
theorem curveIndex_smul_mem_range_ofLineBundleClass [IsProper f] [RelativeDimensionLE 1 f]
    [GeometricallyIntegral f] (c : picardSheafPoints f) :
    curveIndex f • c ∈ (ofLineBundleClass f).range := by
  -- The integers `n` with `n • c` the class of a line bundle form a subgroup of `ℤ`.
  let H : AddSubgroup ℤ := (ofLineBundleClass f).range.comap (zmultiplesHom _ c)
  have hH (n : ℕ) : (n : ℤ) ∈ H ↔ n • c ∈ (ofLineBundleClass f).range := by
    simp [H, natCast_zsmul]
  -- It contains the degree of every effective Cartier divisor, a sum of residue degrees.
  have hle : curveIndexSubgroup f ≤ H := by
    rw [curveIndexSubgroup_le_iff]
    intro d hd
    obtain ⟨I, hI, rfl⟩ := (nonempty_relativeEffectiveCartierDegreeSubfunctor_obj_id_iff f).1 hd
    rw [EffectiveCartierDivisor.finrank_eq_weight_multiplicities f hI, Finsupp.weight_apply,
      Finsupp.sum, Nat.cast_sum]
    refine sum_mem fun y _ ↦ ?_
    rw [smul_eq_mul, Nat.cast_mul, ← smul_eq_mul]
    exact zsmul_mem ((hH _).2 (residueDegree_smul_mem_range_ofLineBundleClass f (y : X) c)) _
  exact (hH _).1 (hle ((curveIndex_dvd_iff f).1 dvd_rfl))

/-- **A curve of index one has no rational divisor classes beyond line bundles.** If a proper
geometrically integral curve `X` over `k` has index one, for instance if it has rational divisors
of coprime degrees, then every `k`-rational divisor class `c ∈ Pic_{X/k}(k)` is the class of a
line bundle on `X`. -/
theorem ofLineBundleClass_surjective_of_curveIndex_eq_one [IsProper f] [RelativeDimensionLE 1 f]
    [GeometricallyIntegral f] (h : curveIndex f = 1) :
    Function.Surjective (ofLineBundleClass f) := fun c ↦ by
  simpa [h] using curveIndex_smul_mem_range_ofLineBundleClass f c

end

end TauCeti.AlgebraicGeometry.picardSheafPoints
