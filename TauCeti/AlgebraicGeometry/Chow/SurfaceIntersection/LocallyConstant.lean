/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Semicontinuity
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Intersection numbers in families of surfaces are locally constant

Let `f : X ⟶ S` be a proper morphism, smooth of relative dimension two, with geometrically integral
fibres, over a Noetherian scheme `S`, and let `a` and `b` be line-bundle classes on `X`.
Then the intersection number `a_s · b_s` on the fibre `X_s`, computed over the residue field `κ(s)`,
is a locally constant function of `s`.

The intersection number is the second mixed difference of the Euler characteristic, which is locally
constant on the fibres of a proper flat family. The Euler characteristic entering the definition is
truncated: it is the alternating sum of the dimensions of `H⁰`, `H¹` and `H²`. Local constancy holds
for the alternating sum over all degrees in which some fibre has cohomology. The two agree when the
cohomology of the fibres vanishes in degrees at least three. We do not use this vanishing, but only
the following weaker statement
(`TauCeti.AlgebraicGeometry.Chow.eulerCharBelow_sub_eulerCharBelow_three_eq`): on a proper integral
scheme of dimension at most two with factorial local rings, the difference between the truncations
below `n ≥ 3` and below `3` is the same for all line-bundle classes. Indeed the classes of prime
divisors generate the Picard group, and the twist by a prime divisor `D` changes the cohomology only
through that of a line bundle on `D`, which vanishes in degrees at least two. Hence the difference
cancels from second mixed differences, and every truncation below `n ≥ 3` computes the
intersection number
(`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_eq_of_three_le`).

## Main results

* `TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_eq_of_three_le`: the intersection number
  as a second mixed difference of Euler characteristics truncated below any `n ≥ 3`;
* `TauCeti.AlgebraicGeometry.Chow.isLocallyConstant_classIntersectionNumber_fiber`: local constancy
  of the intersection number of two classes on the fibres of a family of surfaces.

## References

* [The Stacks Project, Lemma 0B9T](https://stacks.math.columbia.edu/tag/0B9T), the Euler
  characteristic of the fibres.
* [The Stacks Project, Definition 0BEP](https://stacks.math.columbia.edu/tag/0BEP), the
  intersection number as a coefficient of the Euler characteristic.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section Truncation

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- On a proper integral scheme of dimension at most one, the Euler characteristics of a line-bundle
class truncated below `n ≥ 2` all agree. -/
private lemma eulerCharBelow_eq_two [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) (a : LineBundleClass X) {n : ℕ} (hn : 2 ≤ n) :
    LineBundleClass.eulerCharBelow k a n = LineBundleClass.eulerCharBelow k a 2 := by
  have := Scheme.isProjectiveOver_of_topologicalKrullDim_le_one (k := k) hX
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hlt : topologicalKrullDim X < (n : ℕ) :=
      hX.trans_lt (by exact_mod_cast (show 1 < n by omega))
    have := Scheme.Modules.subsingleton_cohomology_of_topologicalKrullDim_lt k L.obj hlt
    rw [LineBundleClass.eulerCharBelow_mk] at ih ⊢
    rw [Scheme.Modules.eulerCharBelow_succ, Module.finrank_zero_of_subsingleton, Nat.cast_zero,
      mul_zero, add_zero, ih]

variable [IsProper (X ↘ Spec (.of k))]

/-- The classes `c` for which twisting by `c` does not change the difference between the Euler
characteristics truncated below `n` and below `3`. -/
private def truncationInvariantClasses (n : ℕ) : Subgroup (LineBundleClass X) where
  carrier := {c | ∀ a : LineBundleClass X,
    LineBundleClass.eulerCharBelow k (a * c) n - LineBundleClass.eulerCharBelow k (a * c) 3 =
      LineBundleClass.eulerCharBelow k a n - LineBundleClass.eulerCharBelow k a 3}
  one_mem' := by simp
  mul_mem' {c d} hc hd a := by rw [← mul_assoc, hd, hc]
  inv_mem' {c} hc a := by simpa using (hc (a * c⁻¹)).symm

/-- The ideal sheaf of an integral effective Cartier divisor `D` of dimension at most one is a
truncation-invariant class, because the restriction of a line bundle to `D` has no cohomology in
degrees at least two. -/
private lemma mk_toInvertibleSheaf_mem_truncationInvariantClasses {n : ℕ} (hn : 3 ≤ n)
    {I : X.IdealSheafData} [IsIntegral I.subscheme] (hI : I.IsEffectiveCartier)
    (hdim : topologicalKrullDim I.subscheme ≤ 1) :
    LineBundleClass.mk hI.toInvertibleSheaf ∈ truncationInvariantClasses k n := by
  intro a
  have : IsProper (I.subscheme ↘ Spec (.of k)) := by
    rw [over_eq_subschemeι_comp]
    infer_instance
  have := Scheme.isProjectiveOver_of_topologicalKrullDim_le_one (k := k) hdim
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h₁ := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k (n := m)
    (hdim.trans_lt (by exact_mod_cast (show 1 < m by omega))) a
  have h₂ := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k (n := 2)
    (hdim.trans_lt (by decide)) a
  rw [eulerCharBelow_eq_two k hdim _ (show 2 ≤ m by omega)] at h₁
  linarith

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **The truncation error of the Euler characteristic is constant.** On a proper integral scheme of
dimension at most two with factorial local rings, the difference between the Euler characteristics
truncated below `n ≥ 3` and below `3` is the same for every line-bundle class. -/
theorem eulerCharBelow_sub_eulerCharBelow_three_eq (hdim : topologicalKrullDim X ≤ 2) {n : ℕ}
    (hn : 3 ≤ n) (a : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k a n - LineBundleClass.eulerCharBelow k a 3 =
      LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) n -
        LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  suffices h : a ∈ truncationInvariantClasses k n by simpa using h 1
  obtain ⟨D, hD⟩ := Scheme.CartierDivisor.weilToLineBundleClassHom_surjective
    (X := X) (Additive.ofMul a)
  suffices h : (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul ∈
      truncationInvariantClasses k n by simpa only [hD, toMul_ofMul] using h
  clear hD
  induction D using Finsupp.induction_linear with
  | zero => simpa only [map_zero, toMul_zero] using one_mem _
  | add D E hD hE => simpa only [map_add, toMul_add] using mul_mem hD hE
  | single η m =>
    rw [Scheme.CartierDivisor.weilToLineBundleClassHom_single, toMul_zsmul, toMul_ofMul]
    exact zpow_mem (inv_mem (mk_toInvertibleSheaf_mem_truncationInvariantClasses k hn _
      (topologicalKrullDim_subscheme_vanishingIdeal_le_one hdim η))) m

/-- **Intersection numbers from longer truncations.** On a proper integral scheme of dimension at
most two with factorial local rings, the surface intersection number is the second mixed difference
of the Euler characteristics truncated below any `n ≥ 3`. -/
theorem classIntersectionNumber_eq_of_three_le (hdim : topologicalKrullDim X ≤ 2) {n : ℕ}
    (hn : 3 ≤ n) (a b : LineBundleClass X) :
    classIntersectionNumber k X a b =
      LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) n -
        LineBundleClass.eulerCharBelow k a⁻¹ n - LineBundleClass.eulerCharBelow k b⁻¹ n +
        LineBundleClass.eulerCharBelow k (a⁻¹ * b⁻¹) n := by
  rw [classIntersectionNumber_eq]
  linarith [eulerCharBelow_sub_eulerCharBelow_three_eq k hdim hn a⁻¹,
    eulerCharBelow_sub_eulerCharBelow_three_eq k hdim hn b⁻¹,
    eulerCharBelow_sub_eulerCharBelow_three_eq k hdim hn (a⁻¹ * b⁻¹)]

end Truncation

section Family

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsNoetherian S] [IsProper f]

/-- For a proper flat family over a Noetherian base, the Euler characteristics of the
restrictions of a line-bundle class to the fibres, truncated below any large enough `n`, are locally
constant. The bound does not depend on the class. -/
private lemma exists_isLocallyConstant_eulerCharBelow_fiber [Flat f] :
    ∃ b : ℕ, ∀ n, b ≤ n → ∀ a : LineBundleClass X, IsLocallyConstant fun s : S ↦
      letI := f.fiberOverSpecResidueField s
      LineBundleClass.eulerCharBelow (S.residueField s)
        (LineBundleClass.pullback (f.fiberι s) a) n := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨b, hb⟩ := Scheme.Modules.exists_subsingleton_cohomology_of_isAffineHom X
  refine ⟨b, fun n hn a ↦ ?_⟩
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  -- The inverse image of an open under a map from a one-point scheme is empty or everything.
  have (s : S) : IsAffineHom (S.fromSpecResidueField s) :=
    ⟨fun _ _ ↦ .of_subsingleton Set.subsingleton_of_subsingleton⟩
  have (s : S) : IsAffineHom (f.fiberι s) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip (this s)
  have hflat (x : X) : letI := Module.compHom (L.obj.presheaf.stalk x) (f.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (f x)) (L.obj.presheaf.stalk x) := by
    let := Module.compHom (L.obj.presheaf.stalk x) (f.stalkMap x).hom
    let := (f.stalkMap x).hom.toAlgebra
    have : IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x) (L.obj.presheaf.stalk x) :=
      .of_compHom _ _ _
    have : Module.Flat (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
    exact Module.Flat.trans (S.presheaf.stalk (f x)) (X.presheaf.stalk x) _
  simpa only [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk,
    InvertibleSheaf.pullback_obj_obj] using
    f.isLocallyConstant_eulerCharBelow_fiber L.obj hflat n
      fun s m hm ↦ hb (f.fiberι s) _ m (hn.trans hm)

/-- **Intersection numbers in families of surfaces are locally constant.** Let `f : X ⟶ S` be a
proper morphism, smooth of relative dimension two with geometrically integral fibres, over a
Noetherian scheme, and let `a` and `b` be line-bundle classes on `X`. Then the intersection number
of the restrictions of `a` and `b` to the fibre `X_s` over the residue field `κ(s)` is a locally
constant function of `s`. -/
theorem isLocallyConstant_classIntersectionNumber_fiber [SmoothOfRelativeDimension 2 f]
    [GeometricallyIntegral f] (a b : LineBundleClass X) :
    IsLocallyConstant fun s : S ↦
      letI := f.fiberOverSpecResidueField s
      classIntersectionNumber (S.residueField s) (f.fiber s)
        (LineBundleClass.pullback (f.fiberι s) a) (LineBundleClass.pullback (f.fiberι s) b) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  obtain ⟨m, hm⟩ := exists_isLocallyConstant_eulerCharBelow_fiber f
  let n := max m 3
  have hn := hm n (le_max_left _ _)
  convert (((hn 1).sub (hn a⁻¹)).sub (hn b⁻¹)).add (hn (a⁻¹ * b⁻¹)) using 2 with s
  let := f.fiberOverSpecResidueField s
  have : IsProper (f.fiber s ↘ Spec (.of (S.residueField s))) :=
    inferInstanceAs (IsProper (Limits.pullback.snd f (S.fromSpecResidueField s)))
  have : SmoothOfRelativeDimension 2 (f.fiber s ↘ Spec (.of (S.residueField s))) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 (Limits.pullback.snd f _))
  have : Smooth (f.fiber s ↘ Spec (.of (S.residueField s))) := SmoothOfRelativeDimension.smooth 2 _
  have : IsRegular (f.fiber s) := IsRegular.of_smooth (f.fiber s ↘ Spec (.of (S.residueField s)))
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := 2)
    (f.fiber s ↘ Spec (.of (S.residueField s)))
  rw [classIntersectionNumber_eq_of_three_le _ hdim.le (le_max_right m 3)]
  simp only [LineBundleClass.pullback_one, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_mul]
  rfl

end Family

end TauCeti.AlgebraicGeometry.Chow
