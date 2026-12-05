/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProjectivePlane
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Normal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Hyperplane
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Intersection numbers under finite flat morphisms, and finite maps to the plane

Let `f : X ⟶ Y` be a finite flat morphism of constant rank `d` between projective schemes over a
field `k`, and let `C` and `D` be effective Cartier divisors on `Y` meeting properly, with `D` of
dimension at most one, as on a surface. Their inverse images meet properly on `X`, and
`f^* C · f^* D = d · (C · D)`: the scheme-theoretic intersection `f⁻¹(C ∩ D)` is finite and flat
of rank `d` over `C ∩ D`, and the surface intersection number of properly meeting divisors is the
rank over `k` of their intersection
(`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finrank_comap_subschemeι`).

The main application is to finite maps to the projective plane `ℙ² = Proj (Sym V)`, with `V` of
dimension three. A finite morphism `f : X ⟶ ℙ²` from a normal integral surface is flat, by miracle
flatness, so it has a constant rank, its degree. Pulling back two distinct lines computes this
degree as the self-intersection of the pulled-back hyperplane class `h`:

`deg f = (f^* h)²`.

In particular `f` is an isomorphism exactly when `(f^* h)² = 1`. For a double plane, a normal
surface finite of degree two over `ℙ²`, the pulled-back hyperplane class has square two.

## Main declarations

* `Chow.classIntersectionNumber_pullback_inv_mk_toInvertibleSheaf_of_isFinite_of_flat`: a finite
  flat morphism of constant rank `d` multiplies the intersection number of two properly meeting
  effective Cartier divisors by `d`.
* `AlgebraicGeometry.Scheme.Hom.flat_of_isFinite_to_projectivePlane`: a finite morphism from a
  normal integral scheme of dimension at least two to `ℙ²` is flat.
* `Chow.classIntersectionNumber_pullback_twistingSheaf_one_self`: for a finite morphism `f` from a
  normal integral projective surface to `ℙ²`, `(f^* h)²` is the rank of `f` at every point.
* `Chow.isIso_iff_classIntersectionNumber_pullback_twistingSheaf_one_self_eq_one`: such an `f` is
  an isomorphism exactly when `(f^* h)² = 1`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition V.1.4 and
  Exercise V.1.1.
* R. Vakil, *Complex Algebraic Surfaces*, Class 17, §2, for the degree of the map to the plane
  given by a linear system.
* [The Stacks Project, Lemma 10.128.1, Tag 00R4](https://stacks.math.columbia.edu/tag/00R4)
  (miracle flatness).
* Adapted from QPainleve (Apache-2.0),
  [`Chow/ProperIntersection.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/ProperIntersection.lean)
  (`classIntersectionNumber_pullback_of_finite_flat`) and
  [`Chow/ProjectivePlane/Degree.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/ProjectivePlane/Degree.lean),
  where the plane is the polynomial projective plane.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.SymmetricAlgebra

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section FiniteFlat

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [Y.Over (Spec (.of k))] [Y.IsProjectiveOver k]

/-- **Finite flat pullback of proper intersections.** Let `f : X ⟶ Y` be a finite flat morphism
of constant rank `d` between projective schemes over a field `k`. If the effective Cartier
divisors `C = V(I)` and `D = V(J)` on `Y` meet properly and `D` has dimension at most one, then
`f^* C · f^* D = d · (C · D)`. Here `𝒪_Y(C)` and `𝒪_Y(D)` are the inverses of the classes of the
ideals. -/
theorem classIntersectionNumber_pullback_inv_mk_toInvertibleSheaf_of_isFinite_of_flat
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsFinite f] [Flat f] {I J : Y.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hJdim : topologicalKrullDim J.subscheme ≤ (1 : ℕ))
    (hIJ : (I.comap J.subschemeι).IsEffectiveCartier) {d : ℕ} (hd : ∀ y, f.finrank y = d) :
    classIntersectionNumber k X
        (LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹)
        (LineBundleClass.pullback f (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹) =
      d * classIntersectionNumber k Y (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ := by
  -- `g : f⁻¹ D ⟶ D` is the base change of `f` along `D ⟶ Y`, finite and flat of rank `d`.
  let J' := J.comap f
  let g := subschemeMap J' J f (J.le_map_comap f)
  have hg : IsPullback J'.subschemeι g f J.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (by simp [g]) (by simp [J'])
  have : Flat g := MorphismProperty.of_isPullback hg inferInstance
  have : IsFinite g := MorphismProperty.of_isPullback hg inferInstance
  have hgd (z : J.subscheme) : g.finrank z = d :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hg z).trans (hd _)
  -- The intersection `C ∩ D`, cut out by `K` on `D`, is finite over `k`.
  let K := I.comap J.subschemeι
  have : RelativeDimensionLE 1 (J.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hJdim
  have : IsFinite (K.subschemeι ≫ J.subscheme ↘ Spec (.of k)) := hIJ.isFinite_subschemeι_comp
  -- The inverse images of `C` and `D` meet properly in `f⁻¹ (C ∩ D)`, cut out by `K.comap g`, and
  -- `f⁻¹ D` has dimension at most one.
  have hcomap : (I.comap f).comap J'.subschemeι = K.comap g := by
    rw [← comap_comp, hg.w, comap_comp]
  have hIJ' : ((I.comap f).comap J'.subschemeι).IsEffectiveCartier := hcomap ▸ hIJ.comap g
  have hJ'dim : topologicalKrullDim J'.subscheme ≤ (1 : ℕ) := g.topologicalKrullDim_le.trans hJdim
  have hbase : (K.comap g).subscheme ↘ Spec (.of k) =
      (K.comap g).subschemeι ≫ g ≫ J.subscheme ↘ Spec (.of k) := by
    simp only [over_eq_subschemeι_comp, g, subschemeMap_subschemeι_assoc]
    rw [comp_over f]
  rw [LineBundleClass.pullback_inv, LineBundleClass.pullback_inv,
    hI.pullback_mk_toInvertibleSheaf (hI.comap f), hJ.pullback_mk_toInvertibleSheaf (hJ.comap f),
    classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finrank_comap_subschemeι k (hI.comap f)
      (hJ.comap f) hJ'dim hIJ' default,
    classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_finrank_comap_subschemeι k hI hJ hJdim hIJ
      default, hcomap, hbase, K.finrank_comap_subschemeι_comp _ g hgd, ← over_eq_subschemeι_comp,
    Nat.cast_mul]

end FiniteFlat

section ProjectivePlane

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

local notation "𝒮" => homogeneousSubmodule k V

/-- The projective plane `Proj (Sym V)`, with `V` of dimension three, has dimension at most two. -/
private theorem topologicalKrullDim_projectivePlane_le (hV : Module.finrank k V = 3) :
    topologicalKrullDim (Proj 𝒮) ≤ 2 := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have h := topologicalKrullDim_proj_add_one_le_finrank (M := V) k
  rw [hV] at h
  exact (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp (h.trans_eq (by norm_num))

/-- **Finite maps from normal surfaces to the plane are flat.** A finite morphism from a normal
integral scheme of dimension at least two to the projective plane `Proj (Sym V)`, with `V` of
dimension three, is flat. This is miracle flatness: the plane is regular of dimension two. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.flat_of_isFinite_to_projectivePlane
    (hV : Module.finrank k V = 3) {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    (hX : 2 ≤ topologicalKrullDim X) (f : X ⟶ Proj 𝒮) [IsFinite f] : Flat f := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have : IsRegular (Proj 𝒮) := IsRegular.of_smooth (Proj 𝒮 ↘ Spec (.of k))
  have hdim := topologicalKrullDim_projectivePlane_le hV
  exact f.flat_of_isFinite_of_topologicalKrullDim_le hdim (hdim.trans hX)

/-- **The degree of a finite map to the plane.** Let `f : X ⟶ ℙ²` be a finite morphism over `k`
from a normal integral projective scheme of dimension at least two to the projective plane
`ℙ² = Proj (Sym V)`, with `V` of dimension three. Then the self-intersection of the pullback of
the hyperplane class `h = [𝒪(1)]` is the rank of `f` at any point `y`: `(f^* h)² = deg f`. -/
theorem classIntersectionNumber_pullback_twistingSheaf_one_self (hV : Module.finrank k V = 3)
    {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X] [X.Over (Spec (.of k))]
    [X.IsProjectiveOver k] (hX : 2 ≤ topologicalKrullDim X) (f : X ⟶ Proj 𝒮)
    [f.IsOver (Spec (.of k))] [IsFinite f] (y : Proj 𝒮) :
    classIntersectionNumber k X
        (LineBundleClass.pullback f (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩))
        (LineBundleClass.pullback f (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩)) =
      f.finrank y := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have := f.flat_of_isFinite_to_projectivePlane hV hX
  -- The rank of `f` is constant on the connected plane.
  have hd (z : Proj 𝒮) : f.finrank z = f.finrank y :=
    f.isLocallyConstant_finrank.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  -- Two coordinate lines meet properly, and their ideal sheaves have class `h⁻¹`.
  let b := Module.finBasisOfFinrankEq k V hV
  have hb : LinearIndependent k ![b 0, b 1] := by
    have h01 : ![b 0, b 1] = b ∘ ![0, 1] := by
      ext i
      fin_cases i <;> rfl
    exact h01 ▸ b.linearIndependent.comp _ (by decide)
  have hI := isEffectiveCartier_hyperplaneIdeal k (b.ne_zero 0)
  have hJ := isEffectiveCartier_hyperplaneIdeal k (b.ne_zero 1)
  have hh (v : V) (hv : v ≠ 0) :
      (LineBundleClass.mk (isEffectiveCartier_hyperplaneIdeal k hv).toInvertibleSheaf)⁻¹ =
        LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ := by
    rw [mk_toInvertibleSheaf_hyperplaneIdeal hv, lineBundleClass_twistingSheaf_eq_zpow k V,
      zpow_neg, zpow_one, inv_inv]
  have h := classIntersectionNumber_pullback_inv_mk_toInvertibleSheaf_of_isFinite_of_flat k f hI hJ
    (hJ.topologicalKrullDim_subscheme_le (d := 1) (topologicalKrullDim_projectivePlane_le hV))
    (isEffectiveCartier_comap_subschemeι_hyperplaneIdeal k hb) hd
  rw [hh _ (b.ne_zero 0), hh _ (b.ne_zero 1), classIntersectionNumber_twistingSheaf_one_self hV,
    mul_one] at h
  exact h

/-- **Finite maps to the plane of degree one.** A finite morphism over `k` from a normal integral
projective scheme of dimension at least two to the projective plane `ℙ² = Proj (Sym V)`, with
`V` of dimension three, is an isomorphism exactly when the pullback of the hyperplane class has
self-intersection one. -/
theorem isIso_iff_classIntersectionNumber_pullback_twistingSheaf_one_self_eq_one
    (hV : Module.finrank k V = 3) {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] (hX : 2 ≤ topologicalKrullDim X)
    (f : X ⟶ Proj 𝒮) [f.IsOver (Spec (.of k))] [IsFinite f] :
    IsIso f ↔ classIntersectionNumber k X
        (LineBundleClass.pullback f (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩))
        (LineBundleClass.pullback f (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩)) =
      1 := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have := f.flat_of_isFinite_to_projectivePlane hV hX
  rw [f.isIso_iff_finrank_eq_one (genericPoint (Proj 𝒮)),
    classIntersectionNumber_pullback_twistingSheaf_one_self hV hX f (genericPoint (Proj 𝒮))]
  exact Nat.cast_eq_one.symm

end ProjectivePlane

end TauCeti.AlgebraicGeometry.Chow
