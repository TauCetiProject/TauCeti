/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Period.Cover
public import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints.Norm
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Curve

/-!
# The index kills the cokernel of `Pic(X) → Pic_{X/k}(k)`

Let `X` be a proper geometrically integral scheme over a field `k`, such as a smooth projective
geometrically connected curve. A section `c` of the relative
Picard sheaf `Pic_{X/k}(k)`, a `k`-rational divisor class, need not be the class of a line bundle
on `X` when `X` has no rational point. This file bounds the failure by the index of `X`.

* At every point `x` of `X`, the multiple `[κ(x) : k] • c` is the class of a line bundle on `X`
  (`TauCeti.AlgebraicGeometry.picardSheafPoints.residueDegree_smul_mem_range_ofLineBundleClass`,
  in `TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints.Norm`), the norm of a line bundle on
  `X_{κ(x)}`, where `X` acquires a rational point.
* If moreover `X` has dimension at most one, the degree of an effective Cartier divisor on `X` is
  the sum of the residue degrees of its points, weighted by their multiplicities. So **the index
  of `X` kills the cokernel of `Pic(X) → Pic_{X/k}(k)`**: `curveIndex f • c` is the class of a
  line bundle on `X`
  (`TauCeti.AlgebraicGeometry.picardSheafPoints.curveIndex_smul_mem_range_ofLineBundleClass`).
* In particular, **for a curve of index one every `k`-rational divisor class is the class of a
  line bundle on `X`**
  (`TauCeti.AlgebraicGeometry.picardSheafPoints.ofLineBundleClass_surjective_of_curveIndex_eq_one`).
* **On a cover of degree `n` of a curve of index one, such as `ℙ¹_k`, an effective Cartier divisor
  of degree prime to `n` makes every `k`-rational divisor class the class of a line bundle on `X`**
  (`picardSheafPoints.ofLineBundleClass_surjective_of_finrank_eq_of_coprime`),
  since the cover then has index one. For example, on a hyperelliptic curve given as a double
  cover `π : X → ℙ¹` (such as `y² + h(x) y = f(x)`), the fibres of `π` over rational points are
  rational divisors of degree two, so an effective rational divisor of odd degree makes every
  rational divisor class representable.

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

/-- **Rational divisor classes on a cover.** Let `X` be a proper geometrically integral curve over
`k` with a finite flat morphism `π : X ⟶ Y` of constant rank `n` to a proper curve `Y` over `k` of
index one, such as `ℙ¹_k`. If `X` carries an effective Cartier divisor whose degree is prime to
`n`, then every `k`-rational divisor class `c ∈ Pic_{X/k}(k)` is the class of a line bundle on `X`.
For a hyperelliptic curve, a double cover of `ℙ¹_k`, an effective rational divisor of odd degree
suffices. -/
theorem ofLineBundleClass_surjective_of_finrank_eq_of_coprime [GeometricallyIntegral f]
    {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsProper g] [RelativeDimensionLE 1 g] (π : X ⟶ Y)
    [IsFinite π] [Flat π] (hπ : π ≫ g = f) {n : ℕ} (hn : ∀ y, π.finrank y = n)
    (hg : curveIndex g = 1) {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hd : ((I.subschemeι ≫ f).finrank default).Coprime n) :
    Function.Surjective (ofLineBundleClass f) := by
  -- `X` is a proper curve over `k`, as a finite cover of the proper curve `Y`.
  subst hπ
  have : RelativeDimensionLE 1 (π ≫ g) := inferInstanceAs (RelativeDimensionLE (0 + 1) (π ≫ g))
  refine ofLineBundleClass_surjective_of_curveIndex_eq_one _ (Nat.dvd_one.mp (hg ▸ ?_))
  exact curveIndex_dvd_curveIndex_of_finrank_eq_of_coprime _ g π rfl hn
    ((nonempty_relativeEffectiveCartierDegreeSubfunctor_obj_id_iff _).2 ⟨I, hI, rfl⟩) hd

end

end TauCeti.AlgebraicGeometry.picardSheafPoints
