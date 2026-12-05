/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.LineBundleClass
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.WeilDivisor.Order
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

/-!
# Effective classes and negative curves on surfaces

Let `X` be an integral projective surface over a field `k` with factorial local rings, such as a
smooth projective surface, and let `Eff(X) ⊆ Pic(X)` be the monoid of effective classes
(`AlgebraicGeometry.Scheme.effectiveClasses`). This file relates `Eff(X)` to the surface
intersection pairing `Chow.classIntersectionNumber`.

* An ample class meets every nonzero effective class positively. Consequently `Eff(X)` is a
  pointed monoid: a nonzero effective class `a` never has `-a` effective. In particular a root
  `R` of the intersection lattice (`R · R = -2`) can be effective, as the class of a smooth
  rational curve of self-intersection `-2` is, but then `-R` is not, so the roots are not all
  effective.
* An effective divisor `D` meeting a prime divisor `C` negatively contains `C`, so `D - C` is
  again effective. A nonzero effective class of nonpositive (resp. negative) degree against a
  class `b` has a prime component of nonpositive (resp. negative) degree against `b`, which can
  be split off.
* A prime divisor `C` with `C · C < 0` is rigid: `C` is the only effective divisor in its class.
  The classes of such negative curves are exactly the additively irreducible elements of
  negative square of `Eff(X)`. Hence an isometry of intersection lattices identifying the
  monoids of effective classes, such as a Cremona isometry of a rational surface, carries the
  class of each negative curve to the class of a unique negative curve.

## Main declarations

* `Chow.classIntersectionNumber_pos_of_mem_effectiveClasses`: `a · H > 0` for a nonzero effective
  class `a` and an ample class `H`.
* `Chow.eq_zero_of_mem_effectiveClasses_of_neg_mem` and `Chow.neg_notMem_effectiveClasses`: the
  monoid of effective classes is pointed; `Chow.isAddUnit_effectiveClasses_iff` states this in
  the monoid itself.
* `Chow.coeff_pos_of_classIntersectionNumber_neg` and
  `Chow.sub_ofMul_primeDivisorClass_mem_effectiveClasses`: an effective divisor meeting a prime
  divisor `C` negatively contains `C`.
* `Chow.exists_sub_ofMul_primeDivisorClass_mem_effectiveClasses_of_nonpos` and
  `Chow.exists_sub_ofMul_primeDivisorClass_mem_effectiveClasses_of_neg`: components of
  nonpositive and of negative degree.
* `Chow.eq_ofPoint_of_weilToLineBundleClassHom_eq_primeDivisorClass`: rigidity of negative curves.
* `Chow.addIrreducible_iff_exists_ofMul_primeDivisorClass_eq`: negative curves are the
  irreducible effective classes of negative square.
* `Chow.existsUnique_ofMul_primeDivisorClass_eq_of_isometryEquiv`: transport of negative curves
  along isometries preserving effective classes.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 1.
* H. Sakai, *Rational surfaces associated with affine root systems and geometry of the Painlevé
  equations*, Comm. Math. Phys. 220 (2001), §4, for the effective-class condition in the
  definition of a Cremona isometry.
* I. Dolgachev, *A brief introduction to Enriques surfaces*, arXiv:1412.7744v2, §5, pp. 15–18,
  for effective roots and nodal curves.
* The results on effective classes and negative curves are adapted from
  [QPainleve's effective classes and prime curves](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/EffectiveClass.lean)
  (Apache-2.0).
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open _root_.AlgebraicGeometry.Scheme (effectiveClasses mem_effectiveClasses_iff_exists_weilDivisor
  weilToLineBundleClassHom_mem_effectiveClasses ofMul_primeDivisorClass_mem_effectiveClasses)

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

section Positivity

/-- **Ample classes are positive on effective classes.** On an integral projective surface over
`k` with factorial local rings, a nonzero effective class meets every ample class positively. -/
theorem classIntersectionNumber_pos_of_mem_effectiveClasses (hX : topologicalKrullDim X = 2)
    {a : Additive (LineBundleClass X)} (ha : a ∈ X.effectiveClasses) (ha₀ : a ≠ 0)
    {b : LineBundleClass X} (hb : b.IsAmple) : 0 < classIntersectionNumber k X a.toMul b := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  obtain ⟨D, hD, rfl⟩ := mem_effectiveClasses_iff_exists_weilDivisor.mp ha
  exact classIntersectionNumber_weilToLineBundleClassHom_pos_of_isAmple k hX hD
    (fun h ↦ ha₀ (h ▸ map_zero _)) hb

/-- On an integral projective surface over `k` with factorial local rings, an effective class
meets every ample class nonnegatively. -/
theorem classIntersectionNumber_nonneg_of_mem_effectiveClasses (hX : topologicalKrullDim X = 2)
    {a : Additive (LineBundleClass X)} (ha : a ∈ X.effectiveClasses) {b : LineBundleClass X}
    (hb : b.IsAmple) : 0 ≤ classIntersectionNumber k X a.toMul b := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · rw [toMul_zero, classIntersectionNumber_one_left]
  · exact (classIntersectionNumber_pos_of_mem_effectiveClasses k hX ha ha₀ hb).le

include k in
/-- **The monoid of effective classes is pointed.** On an integral projective surface over `k`
with factorial local rings, if both `a` and `-a` are effective then `a = 0`: an ample class would
meet both positively. -/
theorem eq_zero_of_mem_effectiveClasses_of_neg_mem (hX : topologicalKrullDim X = 2)
    {a : Additive (LineBundleClass X)} (ha : a ∈ X.effectiveClasses)
    (hna : -a ∈ X.effectiveClasses) : a = 0 := by
  by_contra ha₀
  obtain ⟨L, hL⟩ := Scheme.IsProjectiveOver.exists_isAmple k X
  have h₁ := classIntersectionNumber_pos_of_mem_effectiveClasses k hX ha ha₀ hL
  have h₂ := classIntersectionNumber_pos_of_mem_effectiveClasses k hX hna (neg_ne_zero.mpr ha₀) hL
  rw [toMul_neg, classIntersectionNumber_inv_left k hX.le] at h₂
  omega

include k in
/-- On an integral projective surface over `k` with factorial local rings, the negative of a
nonzero effective class is not effective. For instance, if a root `R` (`R · R = -2`) is
effective then `-R` is not. -/
theorem neg_notMem_effectiveClasses (hX : topologicalKrullDim X = 2)
    {a : Additive (LineBundleClass X)} (ha : a ∈ X.effectiveClasses) (ha₀ : a ≠ 0) :
    -a ∉ X.effectiveClasses :=
  fun hna ↦ ha₀ (eq_zero_of_mem_effectiveClasses_of_neg_mem k hX ha hna)

include k in
/-- On an integral projective surface over `k` with factorial local rings, zero is the only
additive unit of the monoid of effective classes. -/
theorem isAddUnit_effectiveClasses_iff (hX : topologicalKrullDim X = 2)
    (a : X.effectiveClasses) : IsAddUnit a ↔ a = 0 := by
  refine ⟨fun ha ↦ ?_, fun h ↦ h ▸ isAddUnit_zero⟩
  obtain ⟨b, hab⟩ := ha.exists_neg
  have hb : (b : Additive (LineBundleClass X)) = -a := eq_neg_of_add_eq_zero_right
    (by simpa only [AddSubmonoid.coe_add, AddSubmonoid.coe_zero] using congrArg Subtype.val hab)
  exact Subtype.ext (eq_zero_of_mem_effectiveClasses_of_neg_mem k hX a.property (hb ▸ b.property))

end Positivity

/-! The remaining statements mention `weilToLineBundleClassHom` or `primeDivisorClass`, whose
types need a Noetherian instance on `X`. It follows from `[X.IsProjectiveOver k]`
(`isNoetherian_of_finiteType`), but no global instance supplies it. -/

variable [IsNoetherian X]

include k in
/-- On an integral projective surface over `k` with factorial local rings, the only effective
Weil divisor of trivial class is zero. -/
theorem weilToLineBundleClassHom_eq_zero_iff_of_nonneg (hX : topologicalKrullDim X = 2)
    {D : SchemeWeilDivisor X} (hD : 0 ≤ D) : weilToLineBundleClassHom X D = 0 ↔ D = 0 := by
  refine ⟨fun h ↦ by_contra fun hD₀ ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  obtain ⟨L, hL⟩ := Scheme.IsProjectiveOver.exists_isAmple k X
  have hpos : 0 < classIntersectionNumber k X (weilToLineBundleClassHom X D).toMul
      (LineBundleClass.mk L) :=
    classIntersectionNumber_weilToLineBundleClassHom_pos_of_isAmple k hX hD hD₀ hL
  rw [h, toMul_zero, classIntersectionNumber_one_left] at hpos
  exact hpos.false

section Components

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
/-- Splitting a component `η` off a Weil divisor with positive coefficient at `η` keeps it
effective. -/
private lemma sub_ofPoint_nonneg {D : SchemeWeilDivisor X} (hD : 0 ≤ D)
    {η : CodimensionOnePoint X} (hη : 0 < WeilDivisor.coeff D η) :
    0 ≤ D - WeilDivisor.ofPoint η :=
  sub_nonneg.mpr (zero_add (WeilDivisor.ofPoint η) ▸
    WeilDivisor.add_ofPoint_le_of_coeff_lt hD (by rwa [WeilDivisor.coeff_zero]))

/-- The class of `D - η` is the class of `D` minus the class of the prime divisor `η`. -/
private lemma weilToLineBundleClassHom_sub_ofPoint (D : SchemeWeilDivisor X)
    (η : CodimensionOnePoint X) :
    weilToLineBundleClassHom X (D - WeilDivisor.ofPoint η) =
      weilToLineBundleClassHom X D - Additive.ofMul (LineBundleClass.primeDivisorClass η) := by
  rw [map_sub, LineBundleClass.weilToLineBundleClassHom_ofPoint]

/-- Subtracting a component of an effective Weil divisor leaves an effective class. -/
private lemma weilToLineBundleClassHom_sub_ofMul_primeDivisorClass_mem_effectiveClasses
    {D : SchemeWeilDivisor X} (hD : 0 ≤ D) {η : CodimensionOnePoint X}
    (hη : 0 < WeilDivisor.coeff D η) :
    weilToLineBundleClassHom X D - Additive.ofMul (LineBundleClass.primeDivisorClass η) ∈
      X.effectiveClasses := by
  rw [← weilToLineBundleClassHom_sub_ofPoint]
  exact weilToLineBundleClassHom_mem_effectiveClasses (sub_ofPoint_nonneg hD hη)

/-- **An effective divisor meeting a prime divisor negatively contains it.** On an integral
projective surface over `k` with factorial local rings, if an effective Weil divisor `D` meets the
prime divisor `C = closure {η}` negatively, then `C` is a component of `D`: distinct prime
divisors meet nonnegatively. -/
theorem coeff_pos_of_classIntersectionNumber_neg (hX : topologicalKrullDim X = 2)
    {D : SchemeWeilDivisor X} (hD : 0 ≤ D) {η : CodimensionOnePoint X}
    (h : classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (weilToLineBundleClassHom X D).toMul < 0) : 0 < WeilDivisor.coeff D η := by
  refine (WeilDivisor.coeff_nonneg hD η).lt_of_ne fun hη ↦ h.not_ge ?_
  rw [classIntersectionNumber_weilToLineBundleClassHom_right k hX.le]
  refine Finsupp.sum_nonneg fun η' hη' ↦ mul_nonneg (hD η')
    (classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hX.le fun h' ↦ ?_)
  exact (WeilDivisor.coeff_pos_of_mem_support hD (h' ▸ hη')).ne hη

/-- On an integral projective surface over `k` with factorial local rings, if an effective class
`a` meets the class of a prime divisor `C` negatively, then `a - [C]` is effective. -/
theorem sub_ofMul_primeDivisorClass_mem_effectiveClasses (hX : topologicalKrullDim X = 2)
    {a : Additive (LineBundleClass X)} (ha : a ∈ X.effectiveClasses) {η : CodimensionOnePoint X}
    (h : classIntersectionNumber k X (LineBundleClass.primeDivisorClass η) a.toMul < 0) :
    a - Additive.ofMul (LineBundleClass.primeDivisorClass η) ∈ X.effectiveClasses := by
  obtain ⟨D, hD, rfl⟩ := mem_effectiveClasses_iff_exists_weilDivisor.mp ha
  exact weilToLineBundleClassHom_sub_ofMul_primeDivisorClass_mem_effectiveClasses hD
    (coeff_pos_of_classIntersectionNumber_neg k hX hD h)

/-- **Components of nonpositive degree.** On an integral projective surface over `k` with
factorial local rings, a nonzero effective class `a` with `b · a ≤ 0` has a prime component `C`
with `b · C ≤ 0`: the class `a - [C]` is again effective. -/
theorem exists_sub_ofMul_primeDivisorClass_mem_effectiveClasses_of_nonpos
    (hX : topologicalKrullDim X = 2) {a : Additive (LineBundleClass X)}
    (ha : a ∈ X.effectiveClasses) (ha₀ : a ≠ 0) {b : LineBundleClass X}
    (h : classIntersectionNumber k X b a.toMul ≤ 0) :
    ∃ η : CodimensionOnePoint X,
      a - Additive.ofMul (LineBundleClass.primeDivisorClass η) ∈ X.effectiveClasses ∧
        classIntersectionNumber k X b (LineBundleClass.primeDivisorClass η) ≤ 0 := by
  obtain ⟨D, hD, rfl⟩ := mem_effectiveClasses_iff_exists_weilDivisor.mp ha
  -- If every component had positive degree, so would `D`.
  obtain ⟨η, hη, hle⟩ : ∃ η ∈ D.support,
      classIntersectionNumber k X b (LineBundleClass.primeDivisorClass η) ≤ 0 := by
    by_contra! hpos
    rw [classIntersectionNumber_weilToLineBundleClassHom_right k hX.le, Finsupp.sum] at h
    refine h.not_gt (Finset.sum_pos (fun η hη ↦ mul_pos ?_ (hpos η hη)) ?_)
    · exact WeilDivisor.coeff_pos_of_mem_support hD hη
    · exact Finsupp.support_nonempty_iff.mpr fun hD₀ ↦ ha₀ (hD₀ ▸ map_zero _)
  exact ⟨η, weilToLineBundleClassHom_sub_ofMul_primeDivisorClass_mem_effectiveClasses hD
    (WeilDivisor.coeff_pos_of_mem_support hD hη), hle⟩

/-- **Components of negative degree.** On an integral projective surface over `k` with factorial
local rings, an effective class `a` with `b · a < 0` has a prime component `C` with `b · C < 0`:
the class `a - [C]` is again effective. -/
theorem exists_sub_ofMul_primeDivisorClass_mem_effectiveClasses_of_neg
    (hX : topologicalKrullDim X = 2) {a : Additive (LineBundleClass X)}
    (ha : a ∈ X.effectiveClasses) {b : LineBundleClass X}
    (h : classIntersectionNumber k X b a.toMul < 0) :
    ∃ η : CodimensionOnePoint X,
      a - Additive.ofMul (LineBundleClass.primeDivisorClass η) ∈ X.effectiveClasses ∧
        classIntersectionNumber k X b (LineBundleClass.primeDivisorClass η) < 0 := by
  obtain ⟨D, hD, rfl⟩ := mem_effectiveClasses_iff_exists_weilDivisor.mp ha
  -- If every component had nonnegative degree, so would `D`.
  obtain ⟨η, hη, hlt⟩ : ∃ η ∈ D.support,
      classIntersectionNumber k X b (LineBundleClass.primeDivisorClass η) < 0 := by
    by_contra! hnonneg
    rw [classIntersectionNumber_weilToLineBundleClassHom_right k hX.le, Finsupp.sum] at h
    exact h.not_ge (Finset.sum_nonneg fun η hη ↦ mul_nonneg (hD η) (hnonneg η hη))
  exact ⟨η, weilToLineBundleClassHom_sub_ofMul_primeDivisorClass_mem_effectiveClasses hD
    (WeilDivisor.coeff_pos_of_mem_support hD hη), hlt⟩

end Components

section NegativeCurves

/-- **Negative curves are rigid.** On an integral projective surface over `k` with factorial local
rings, let `C = closure {η}` be a prime divisor with `C · C < 0`. Then `C` is the only effective
Weil divisor in its class. -/
theorem eq_ofPoint_of_weilToLineBundleClassHom_eq_primeDivisorClass
    (hX : topologicalKrullDim X = 2) {D : SchemeWeilDivisor X} (hD : 0 ≤ D)
    {η : CodimensionOnePoint X}
    (hη : classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.primeDivisorClass η) < 0)
    (hDη : weilToLineBundleClassHom X D = Additive.ofMul (LineBundleClass.primeDivisorClass η)) :
    D = WeilDivisor.ofPoint η := by
  have hpos := coeff_pos_of_classIntersectionNumber_neg k hX hD (η := η)
    (by rwa [hDη, toMul_ofMul])
  have hzero : weilToLineBundleClassHom X (D - WeilDivisor.ofPoint η) = 0 := by
    rw [weilToLineBundleClassHom_sub_ofPoint, hDη, sub_self]
  exact sub_eq_zero.mp ((weilToLineBundleClassHom_eq_zero_iff_of_nonneg k hX
    (sub_ofPoint_nonneg hD hpos)).mp hzero)

/-- On an integral projective surface over `k` with factorial local rings, two prime divisors
with the same class and negative square coincide. -/
theorem eq_of_primeDivisorClass_eq (hX : topologicalKrullDim X = 2)
    {η η' : CodimensionOnePoint X}
    (hη : classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.primeDivisorClass η) < 0)
    (h : LineBundleClass.primeDivisorClass η' = LineBundleClass.primeDivisorClass η) :
    η' = η := by
  have hpoint := eq_ofPoint_of_weilToLineBundleClassHom_eq_primeDivisorClass k hX
    (WeilDivisor.ofPoint_nonneg η') hη (by rw [LineBundleClass.weilToLineBundleClassHom_ofPoint, h])
  exact WeilDivisor.ofPoint_injective hpoint

include k in
/-- On an integral projective surface over `k` with factorial local rings, an additively
irreducible effective class is the class of a prime divisor. -/
theorem exists_ofMul_primeDivisorClass_eq_of_addIrreducible (hX : topologicalKrullDim X = 2)
    {a : X.effectiveClasses} (ha : AddIrreducible a) :
    ∃ η : CodimensionOnePoint X, Additive.ofMul (LineBundleClass.primeDivisorClass η) = a := by
  obtain ⟨D, hD, hDa⟩ := mem_effectiveClasses_iff_exists_weilDivisor.mp a.property
  have hD₀ : D ≠ 0 := by
    rintro rfl
    exact ha.not_isAddUnit ((isAddUnit_effectiveClasses_iff k hX a).mpr
      (Subtype.ext (by simpa using hDa.symm)))
  obtain ⟨η, hη⟩ := WeilDivisor.exists_pos_coeff_of_ne_zero hD hD₀
  -- Split `a` as `[C] + [D - C]` in the monoid of effective classes.
  let b : X.effectiveClasses :=
    ⟨Additive.ofMul (LineBundleClass.primeDivisorClass η),
      ofMul_primeDivisorClass_mem_effectiveClasses η⟩
  let c : X.effectiveClasses :=
    ⟨weilToLineBundleClassHom X D - Additive.ofMul (LineBundleClass.primeDivisorClass η),
      weilToLineBundleClassHom_sub_ofMul_primeDivisorClass_mem_effectiveClasses hD hη⟩
  have habc : a = b + c := Subtype.ext (by
    simp only [b, c, AddSubmonoid.coe_add, hDa]
    abel)
  rcases ha.isAddUnit_or_isAddUnit habc with hb | hc
  · -- The class of a prime divisor is nonzero.
    have hb₀ := congrArg Subtype.val ((isAddUnit_effectiveClasses_iff k hX b).mp hb)
    have h := (weilToLineBundleClassHom_eq_zero_iff_of_nonneg k hX
      (WeilDivisor.ofPoint_nonneg η)).mp (by simpa [b] using hb₀)
    have hsingle : Finsupp.single η (1 : ℤ) = 0 := by
      rwa [WeilDivisor.single_eq_zsmul_ofPoint, one_zsmul]
    exact (Finsupp.single_ne_zero.mpr one_ne_zero hsingle).elim
  · rw [(isAddUnit_effectiveClasses_iff k hX c).mp hc, add_zero] at habc
    exact ⟨η, by simp only [habc, b]⟩

/-- On an integral projective surface over `k` with factorial local rings, the class of a prime
divisor `C` with `C · C < 0` is additively irreducible in the monoid of effective classes. -/
theorem addIrreducible_ofMul_primeDivisorClass (hX : topologicalKrullDim X = 2)
    {η : CodimensionOnePoint X}
    (hη : classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.primeDivisorClass η) < 0) :
    AddIrreducible (⟨Additive.ofMul (LineBundleClass.primeDivisorClass η),
      ofMul_primeDivisorClass_mem_effectiveClasses η⟩ : X.effectiveClasses) := by
  refine ⟨fun hu ↦ ?_, fun {b c} habc ↦ ?_⟩
  · have h := congrArg Subtype.val ((isAddUnit_effectiveClasses_iff k hX _).mp hu)
    rw [AddSubmonoid.coe_zero, ofMul_eq_zero] at h
    rw [h, classIntersectionNumber_one_left] at hη
    exact hη.false
  · -- Represent `b` and `c` by effective divisors; their sum is the rigid divisor `C`.
    obtain ⟨D, hD, hDb⟩ := mem_effectiveClasses_iff_exists_weilDivisor.mp b.property
    obtain ⟨E, hE, hEc⟩ := mem_effectiveClasses_iff_exists_weilDivisor.mp c.property
    have hsum := eq_ofPoint_of_weilToLineBundleClassHom_eq_primeDivisorClass k hX
      (add_nonneg hD hE) hη (by
        rw [map_add, hDb, hEc, ← AddSubmonoid.coe_add, ← habc])
    have hη' : WeilDivisor.coeff D η + WeilDivisor.coeff E η = 1 := by
      rw [← WeilDivisor.coeff_add, hsum, WeilDivisor.coeff_ofPoint_self]
    have hunit (F : SchemeWeilDivisor X) (x : X.effectiveClasses)
        (hFx : weilToLineBundleClassHom X F = x) (hF₀ : F = 0) : IsAddUnit x :=
      (isAddUnit_effectiveClasses_iff k hX x).mpr
        (Subtype.ext (by rw [← hFx, hF₀, map_zero, AddSubmonoid.coe_zero]))
    have hDη := WeilDivisor.coeff_nonneg hD η
    have hEη := WeilDivisor.coeff_nonneg hE η
    rcases (show WeilDivisor.coeff D η = 0 ∨ WeilDivisor.coeff E η = 0 by omega) with h | h
    · exact Or.inl (hunit D b hDb (WeilDivisor.eq_zero_of_le_ofPoint_of_coeff_eq_zero hD
        (hsum ▸ le_add_of_nonneg_right hE) h))
    · exact Or.inr (hunit E c hEc (WeilDivisor.eq_zero_of_le_ofPoint_of_coeff_eq_zero hE
        (hsum ▸ le_add_of_nonneg_left hD) h))

/-- **Negative curves are the irreducible effective classes of negative square.** On an integral
projective surface over `k` with factorial local rings, an effective class `a` with `a · a < 0`
is additively irreducible in the monoid of effective classes exactly when it is the class of a
prime divisor. -/
theorem addIrreducible_iff_exists_ofMul_primeDivisorClass_eq (hX : topologicalKrullDim X = 2)
    (a : X.effectiveClasses)
    (ha : classIntersectionNumber k X (a : Additive (LineBundleClass X)).toMul
      (a : Additive (LineBundleClass X)).toMul < 0) :
    AddIrreducible a ↔
      ∃ η : CodimensionOnePoint X, Additive.ofMul (LineBundleClass.primeDivisorClass η) = a := by
  refine ⟨exists_ofMul_primeDivisorClass_eq_of_addIrreducible k hX, ?_⟩
  rintro ⟨η, hη⟩
  obtain rfl : a = ⟨_, ofMul_primeDivisorClass_mem_effectiveClasses η⟩ := Subtype.ext hη.symm
  exact addIrreducible_ofMul_primeDivisorClass k hX (by simpa using ha)

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k] [IsIntegral Y]
  [IsNoetherian Y] [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

/-- **Isometries preserving effective classes transport negative curves.** Let `X` and `Y` be
integral projective surfaces over `k` with factorial local rings, and let `e` be an isometry of
their intersection lattices that identifies their monoids of effective classes, such as a Cremona
isometry of a rational surface. Then `e` carries the class of a prime divisor `C` with `C · C < 0`
to the class of a unique prime divisor of `Y`. -/
theorem existsUnique_ofMul_primeDivisorClass_eq_of_isometryEquiv
    (hX : topologicalKrullDim X = 2) (hY : topologicalKrullDim Y = 2)
    (e : (classIntersectionForm k hX.le).IsometryEquiv (classIntersectionForm k hY.le))
    (he : ∀ a, e a ∈ Y.effectiveClasses ↔ a ∈ X.effectiveClasses)
    {η : CodimensionOnePoint X}
    (hη : classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.primeDivisorClass η) < 0) :
    ∃! η' : CodimensionOnePoint Y, Additive.ofMul (LineBundleClass.primeDivisorClass η') =
      e (Additive.ofMul (LineBundleClass.primeDivisorClass η)) := by
  -- `e` restricts to an isomorphism of the monoids of effective classes.
  let g : X.effectiveClasses ≃+ Y.effectiveClasses :=
    { toFun a := ⟨e a, (he a).mpr a.property⟩
      invFun b := ⟨e.symm b, (he _).mp (by rw [e.apply_symm_apply]; exact b.property)⟩
      left_inv a := Subtype.ext (e.symm_apply_apply a)
      right_inv b := Subtype.ext (e.apply_symm_apply b)
      map_add' a b := Subtype.ext (map_add e a.val b.val) }
  let a : X.effectiveClasses :=
    ⟨Additive.ofMul (LineBundleClass.primeDivisorClass η),
      ofMul_primeDivisorClass_mem_effectiveClasses η⟩
  have hsq : classIntersectionNumber k Y (g a : Additive (LineBundleClass Y)).toMul
      (g a : Additive (LineBundleClass Y)).toMul < 0 := by
    have h := e.map_app a.val a.val
    simp only [classIntersectionForm_apply] at h
    simpa [g, a, h] using hη
  obtain ⟨η', hη'⟩ := (addIrreducible_iff_exists_ofMul_primeDivisorClass_eq k hY (g a) hsq).mp
    ((addIrreducible_ofMul_primeDivisorClass k hX hη).map g)
  refine ⟨η', hη', fun η'' hη'' ↦ ?_⟩
  have hη'sq : classIntersectionNumber k Y (LineBundleClass.primeDivisorClass η')
      (LineBundleClass.primeDivisorClass η') < 0 := by
    simpa only [← hη', toMul_ofMul] using hsq
  exact eq_of_primeDivisorClass_eq k hY hη'sq (Additive.ofMul.injective (hη''.trans hη'.symm))

end NegativeCurves

end TauCeti.AlgebraicGeometry.Chow
