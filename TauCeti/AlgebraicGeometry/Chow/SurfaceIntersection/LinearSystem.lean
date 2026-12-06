/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Nef
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.BaseIdeal
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection

/-!
# Self-intersection of linear systems without fixed components on surfaces

Let `X` be an integral projective surface over a field `k` whose local rings are unique
factorization domains, for instance a smooth projective surface, and let `S` be a nonempty system
of effective Weil divisors on `X` whose members all have the same line-bundle class `a`, such as a
linear system. Suppose that `S` has no fixed component, that is its fixed part
`WeilDivisor.fixedPart S hS` vanishes. Then every prime divisor `C` misses some member `D`, so
`C · a = C · D ≥ 0`: the class `a` is nef, and its self-intersection `a · a = D · a` is
nonnegative.

If moreover `S` has a base point `x`, then `a · a > 0`. Indeed `x` lies on a component `C` of a
member `D`, and on a member `E` not containing `C`; then `C` meets `E` at `x`, so `C · a = C · E`
is positive, and it occurs with a positive coefficient in `a · a = D · a`.

Applied to the moving part `WeilDivisor.movingPart S hS` of an arbitrary nonempty system, which
has no fixed component, this shows that the moving class `a - F`, with `F` the fixed part, is nef
with nonnegative square, positive when the moving part has base points. These bounds govern the
resolution of the base points of a linear system by blowups: the square of the moving class
drops with each blowup at a base point, and stays nonnegative.

## Main results

* `Chow.isNef_of_fixedPart_eq_zero`: the common class of a nonempty system without fixed
  components is nef.
* `Chow.classIntersectionNumber_self_nonneg_of_fixedPart_eq_zero`: its square is nonnegative.
* `Chow.classIntersectionNumber_self_pos_of_fixedPart_eq_zero`: its square is positive if the
  system has a base point.
* `Chow.isNef_div_fixedPart`, `Chow.classIntersectionNumber_div_fixedPart_self_nonneg` and
  `Chow.classIntersectionNumber_div_fixedPart_self_pos`: the same statements for the class of the
  moving part of a nonempty system.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, §1 (Proposition 1.4) and Example V.1.9.1.
* P. Hacking, *583C Lecture notes*, §7.2 and Proposition 7.3.
* The results adapt
  [QPainleve's WeilDivisor/LinearSystem/Intersection.lean](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/WeilDivisor/LinearSystem/Intersection.lean)
  (Apache 2.0).
-/

public section

open AlgebraicGeometry TopologicalSpace
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

open SchemeWeilDivisor

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [IsIntegral X] [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {S : Set (SchemeWeilDivisor X)} (hS : ∀ D ∈ S, 0 ≤ D) {a : LineBundleClass X}

/-- **Systems without fixed components are nef.** On an integral projective surface over `k` with
factorial local rings, the common class `a` of the members of a nonempty system of effective Weil
divisors without fixed components is nef. -/
theorem isNef_of_fixedPart_eq_zero (hX : topologicalKrullDim X = 2) (hne : S.Nonempty)
    (hfix : WeilDivisor.fixedPart S hS = 0)
    (hclass : ∀ D ∈ S, (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = a) :
    LineBundleClass.IsNef k (X ↘ Spec (.of k)) a := by
  refine (isNef_iff_classIntersectionNumber_primeDivisorClass_nonneg k hX).mpr fun p ↦ ?_
  -- A member `D` not containing the prime divisor `p` gives `p · a = p · D ≥ 0`.
  obtain ⟨D, hD, hp⟩ := (WeilDivisor.fixedPart_eq_zero_iff hne hS).mp hfix p
  rw [← hclass D hD, classIntersectionNumber_comm]
  exact classIntersectionNumber_weilToLineBundleClassHom_primeDivisorClass_nonneg k hX.le (hS D hD)
    (Finsupp.notMem_support_iff.mpr hp)

/-- **Systems without fixed components have nonnegative square.** On an integral projective surface
over `k` with factorial local rings, the common class `a` of the members of a nonempty system of
effective Weil divisors without fixed components satisfies `a · a ≥ 0`. -/
theorem classIntersectionNumber_self_nonneg_of_fixedPart_eq_zero (hX : topologicalKrullDim X = 2)
    (hne : S.Nonempty) (hfix : WeilDivisor.fixedPart S hS = 0)
    (hclass : ∀ D ∈ S, (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = a) :
    0 ≤ classIntersectionNumber k X a a := by
  obtain ⟨D, hD⟩ := hne
  have hnef := isNef_of_fixedPart_eq_zero k hS hX ⟨D, hD⟩ hfix hclass
  rw [← hclass D hD] at hnef ⊢
  exact hnef.classIntersectionNumber_weilToLineBundleClassHom_nonneg hX (hS D hD)

/-- **Systems with base points have positive square.** On an integral projective surface over `k`
with factorial local rings, let `a` be the common class of the members of a nonempty system of
effective Weil divisors without fixed components. If the system has a base point, then
`a · a > 0`. -/
theorem classIntersectionNumber_self_pos_of_fixedPart_eq_zero (hX : topologicalKrullDim X = 2)
    (hne : S.Nonempty) (hfix : WeilDivisor.fixedPart S hS = 0)
    (hclass : ∀ D ∈ S, (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = a)
    {x : X} (hx : x ∈ (baseIdeal S hS).support) :
    0 < classIntersectionNumber k X a a := by
  have hnef := isNef_of_fixedPart_eq_zero k hS hX hne hfix hclass
  -- The base point `x` lies on a component `p` of a member `D`.
  obtain ⟨D, hD⟩ := hne
  obtain ⟨p, hpD, hpx⟩ :=
    (mem_support_idealSheaf_iff (hS D hD)).mp ((mem_support_baseIdeal_iff hS).mp hx D hD)
  -- Some member `E` does not contain `p`; the point `x` lies on a component `q ≠ p` of `E`.
  obtain ⟨E, hE, hpE⟩ := (WeilDivisor.fixedPart_eq_zero_iff ⟨D, hD⟩ hS).mp hfix p
  have hpE : p ∉ E.support := Finsupp.notMem_support_iff.mpr hpE
  obtain ⟨q, hqE, hqx⟩ :=
    (mem_support_idealSheaf_iff (hS E hE)).mp ((mem_support_baseIdeal_iff hS).mp hx E hE)
  -- So `p` meets `E` at `x`, and `p · a = p · E > 0`.
  have hpa : 0 < classIntersectionNumber k X (LineBundleClass.primeDivisorClass p) a := by
    rw [← hclass E hE, classIntersectionNumber_comm]
    refine (classIntersectionNumber_weilToLineBundleClassHom_primeDivisorClass_nonneg k hX.le
      (hS E hE) hpE).lt_of_ne fun h ↦ ?_
    have hempty := (classIntersectionNumber_weilToLineBundleClassHom_primeDivisorClass_eq_zero_iff
      k hX.le (hS E hE) hpE).mp h.symm q hqE
    exact Set.eq_empty_iff_forall_notMem.mp hempty x
      ⟨specializes_iff_mem_closure.mp hqx, specializes_iff_mem_closure.mp hpx⟩
  -- In `a · a = D · a = Σ_η D_η (η · a)` every term is nonnegative and the `p` term is positive.
  rw [← hclass D hD, classIntersectionNumber_weilToLineBundleClassHom_left k hX.le, hclass D hD,
    Finsupp.sum]
  have hnonneg := (isNef_iff_classIntersectionNumber_primeDivisorClass_nonneg k hX).mp hnef
  exact Finset.sum_pos' (fun η _ ↦ mul_nonneg (hS D hD η) (hnonneg η))
    ⟨p, hpD, mul_pos ((hS D hD p).lt_of_ne (Finsupp.mem_support_iff.mp hpD).symm) hpa⟩

/-- The members of the moving part of a system whose members have class `a` have class
`a / [F]`, with `F` the fixed part. -/
private lemma weilToLineBundleClassHom_of_mem_movingPart
    (hclass : ∀ D ∈ S, (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = a)
    {E : SchemeWeilDivisor X} (hE : E ∈ WeilDivisor.movingPart S hS) :
    (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul = a /
      (Scheme.CartierDivisor.weilToLineBundleClassHom X (WeilDivisor.fixedPart S hS)).toMul := by
  have h := hclass _ ((WeilDivisor.mem_movingPart_iff hS).mp hE)
  rw [map_add, toMul_add] at h
  exact eq_div_iff_mul_eq'.mpr h

/-- **The moving class is nef.** On an integral projective surface over `k` with factorial local
rings, let `a` be the common class of the members of a nonempty system of effective Weil divisors
with fixed part `F`. Then the class `a - F` of its moving part is nef. -/
theorem isNef_div_fixedPart (hX : topologicalKrullDim X = 2) (hne : S.Nonempty)
    (hclass : ∀ D ∈ S, (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = a) :
    LineBundleClass.IsNef k (X ↘ Spec (.of k)) (a /
      (Scheme.CartierDivisor.weilToLineBundleClassHom X (WeilDivisor.fixedPart S hS)).toMul) :=
  isNef_of_fixedPart_eq_zero k (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS) hX
    ((WeilDivisor.movingPart_nonempty_iff hS).mpr hne) (WeilDivisor.fixedPart_movingPart hS)
    fun _ ↦ weilToLineBundleClassHom_of_mem_movingPart hS hclass

/-- **The moving class has nonnegative square.** On an integral projective surface over `k` with
factorial local rings, let `a` be the common class of the members of a nonempty system of
effective Weil divisors with fixed part `F`. Then `(a - F)² ≥ 0`. This applies to linear
subsystems as well as to complete linear systems. -/
theorem classIntersectionNumber_div_fixedPart_self_nonneg (hX : topologicalKrullDim X = 2)
    (hne : S.Nonempty)
    (hclass : ∀ D ∈ S, (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = a) :
    0 ≤ classIntersectionNumber k X
      (a / (Scheme.CartierDivisor.weilToLineBundleClassHom X (WeilDivisor.fixedPart S hS)).toMul)
      (a / (Scheme.CartierDivisor.weilToLineBundleClassHom X (WeilDivisor.fixedPart S hS)).toMul) :=
  classIntersectionNumber_self_nonneg_of_fixedPart_eq_zero k
    (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS) hX
    ((WeilDivisor.movingPart_nonempty_iff hS).mpr hne) (WeilDivisor.fixedPart_movingPart hS)
    fun _ ↦ weilToLineBundleClassHom_of_mem_movingPart hS hclass

/-- **The moving class of a system with base points has positive square.** On an integral
projective surface over `k` with factorial local rings, let `a` be the common class of the members
of a nonempty system of effective Weil divisors with fixed part `F`. If the moving part of the
system has a base point, then `(a - F)² > 0`. -/
theorem classIntersectionNumber_div_fixedPart_self_pos (hX : topologicalKrullDim X = 2)
    (hne : S.Nonempty)
    (hclass : ∀ D ∈ S, (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = a) {x : X}
    (hx : x ∈ (baseIdeal (WeilDivisor.movingPart S hS)
      (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS)).support) :
    0 < classIntersectionNumber k X
      (a / (Scheme.CartierDivisor.weilToLineBundleClassHom X (WeilDivisor.fixedPart S hS)).toMul)
      (a / (Scheme.CartierDivisor.weilToLineBundleClassHom X (WeilDivisor.fixedPart S hS)).toMul) :=
  classIntersectionNumber_self_pos_of_fixedPart_eq_zero k
    (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS) hX
    ((WeilDivisor.movingPart_nonempty_iff hS).mpr hne) (WeilDivisor.fixedPart_movingPart hS)
    (fun _ ↦ weilToLineBundleClassHom_of_mem_movingPart hS hclass) hx

end TauCeti.AlgebraicGeometry.Chow
