/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Boundary
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Nef
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProperIntersection

/-!
# Curves on a surface with an anticanonical divisor

Let `X` be a smooth projective integral surface over a field `k`, with canonical class
`K = [det Ω_{X/k}]`, and let `Y = Σᵢ mᵢ Dᵢ` be an anticanonical Weil divisor: its class
`δ = [Y]` satisfies `δ = -K`. This is the setting of the surfaces of initial conditions of the
Painlevé equations (Okamoto–Painlevé pairs), where `Y` is moreover effective and meets each of its
components trivially, `Y · Dᵢ = 0`, that is `δ ∈ R_∂^⊥` for the boundary lattice
`R_∂ = Σᵢ ℤ[Dᵢ]` of `Chow.boundaryLattice`.

Replacing `K` by `-δ` in the adjunction formula `2g(C) - 2 = C · C + C · K` of a smooth
geometrically connected curve `C ⊆ X` gives `2g(C) - 2 = C · C - C · δ`. Its consequences are:

* `K · K = δ · δ = 0` when `δ ∈ R_∂^⊥`.
* **Boundary components.** If `Y` is effective with `δ ∈ R_∂^⊥`, a smooth geometrically connected
  component `D` of `Y` has `D · D = 2g(D) - 2`. By Zariski's lemma `D · D ≤ 0`, so either `D` is a
  smooth rational curve of square `-2`, which happens exactly when `D` meets another component of
  `Y`, or `D` has genus one and square zero and is disjoint from the other components. When the
  support of `Y` is connected and has at least two components, every smooth geometrically
  connected component is a rational `(-2)`-curve.
* **Negative curves off the boundary.** If `Y` is effective, a smooth geometrically connected curve
  `C` that is not a component of `Y` meets `Y` nonnegatively. It has negative square exactly when
  it is rational and either has `C · C = -1` and `C · Y = 1`, or has `C · C = -2` and is disjoint
  from `Y`.

The curves are assumed smooth and geometrically connected over `k`. For a simple normal crossing
boundary over a perfect field the components are regular, hence smooth, curves.

## Main declarations

* `IsEffectiveCartier.two_mul_genus_sub_two_eq_classIntersectionNumber_sub`: adjunction for a
  class `d` with `K = d⁻¹`.
* `Chow.classIntersectionNumber_mk_det_relativeDifferentials_self_eq_zero`: `K · K = 0`.
* `Chow.classIntersectionNumber_primeDivisorClass_self_eq_two_mul_genus_sub_two`: a boundary
  component satisfies `D · D = 2g(D) - 2`.
* `Chow.genus_eq_zero_iff_exists_inter_nonempty` and
  `Chow.genus_eq_one_iff_forall_inter_eq_empty`: a boundary component is rational exactly when it
  meets another component, and has genus one exactly when it meets none.
* `Chow.genus_eq_zero_and_classIntersectionNumber_self_eq_neg_two_of_isPreconnected`: the
  components of a connected boundary with at least two components are rational `(-2)`-curves.
* `Chow.classIntersectionNumber_primeDivisorClass_self_neg_iff`: the negative curves off the
  boundary.

## References

* H. Sakai, *Rational surfaces associated with affine root systems and geometry of the Painlevé
  equations*, Comm. Math. Phys. 220 (2001), §2.
* M.-H. Saito, T. Takebe, H. Terajima, *Deformation of Okamoto–Painlevé pairs and Painlevé
  equations*, J. Algebraic Geom. 11 (2002), Definition 1.1 and Proposition 1.2.
* M. Gross, P. Hacking, S. Keel, *Moduli of surfaces with an anti-canonical cycle*, Compositio
  Math. 151 (2015), Lemma 2.14, for the negative curves off the boundary.
* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 1.5.
* The negative-curve calculation follows `classIntersectionNumber_self_neg_iff_of_anticanonical`
  in [QPainleve's `Chow/NegativeCurve.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/NegativeCurve.lean)
  (Apache-2.0), stated there for possibly singular curves on rational surfaces over an
  algebraically closed field.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

open TauCeti.AlgebraicGeometry.Chow

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] [IsIntegral X]
  {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
  [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k))]
  [GeometricallyConnected (I.subscheme ↘ Spec (.of k))]

local notation "ω" =>
  FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)
local notation "B" => classIntersectionNumber k X

include hI in
/-- **Adjunction with an anticanonical class.** If the canonical class of a smooth projective
integral surface is `K = d⁻¹`, then a smooth geometrically connected effective Cartier curve `C`
of class `c = [𝒪_X(C)]` satisfies `2g(C) - 2 = c · c - c · d`. -/
theorem two_mul_genus_sub_two_eq_classIntersectionNumber_sub {d : LineBundleClass X}
    (hd : haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
      LineBundleClass.mk ω = d⁻¹) :
    2 * (I.subscheme.genus k : ℤ) - 2 =
      B (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ -
        B (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ d := by
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k))
  have hX := (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k))
    (n := 2)).le
  have h := hI.two_mul_genus_sub_two_eq_classIntersectionNumber (k := k)
  dsimp only at h
  rw [h, hd, classIntersectionNumber_inv_right k hX _ d, sub_eq_add_neg]

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

namespace TauCeti.AlgebraicGeometry.Chow

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  [IsIntegral X] [IsNoetherian X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {Y : SchemeWeilDivisor X}

local notation "ω" =>
  FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)
local notation "B" => classIntersectionNumber k X

variable (hK : haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    LineBundleClass.mk
        (FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)) =
      (Scheme.CartierDivisor.weilToLineBundleClassHom X Y).toMul⁻¹)

include hK

/-- **The canonical class of an anticanonical boundary has square zero.** If the canonical class of
a smooth projective integral surface is `K = -[Y]` for a Weil divisor `Y` meeting each of its
components trivially, that is with `[Y] ∈ R_∂^⊥`, then `K · K = 0`. -/
theorem classIntersectionNumber_mk_det_relativeDifferentials_self_eq_zero
    (hdim : topologicalKrullDim X ≤ 2)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y)) :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    B (LineBundleClass.mk ω) (LineBundleClass.mk ω) = 0 := by
  rw [hK, classIntersectionNumber_inv_inv k hdim]
  exact classIntersectionNumber_weilToLineBundleClassHom_self_eq_zero k hdim hY

/-- **Adjunction on an anticanonical boundary.** Let `Y` be a Weil divisor on a smooth projective
integral surface whose class is `-K` and which meets each of its components trivially. A component
`D` of `Y` that is smooth and geometrically connected satisfies `D · D = 2g(D) - 2`. -/
theorem classIntersectionNumber_primeDivisorClass_self_eq_two_mul_genus_sub_two
    (hdim : topologicalKrullDim X ≤ 2)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    {η : CodimensionOnePoint X} (hη : η ∈ Y.support)
    [SmoothOfRelativeDimension 1
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [GeometricallyConnected
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))] :
    B (LineBundleClass.primeDivisorClass η) (LineBundleClass.primeDivisorClass η) =
      2 * ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme.genus k : ℤ) - 2 := by
  have h := (isEffectiveCartier_vanishingIdeal_closure_singleton
    η.property).two_mul_genus_sub_two_eq_classIntersectionNumber_sub (k := k) hK
  rw [← LineBundleClass.primeDivisorClass_def] at h
  have h0 := (mem_orthogonal_boundaryLattice_iff k hdim).mp hY η hη
  linarith

/-- **Rational boundary components.** Let `Y` be an effective Weil divisor on a smooth projective
integral surface whose class is `-K` and which meets each of its components trivially. A smooth
geometrically connected component `D` of `Y` is rational exactly when it meets another component
of `Y`. Then `D` is a `(-2)`-curve by
`classIntersectionNumber_primeDivisorClass_self_eq_two_mul_genus_sub_two`. -/
theorem genus_eq_zero_iff_exists_inter_nonempty
    (hdim : topologicalKrullDim X ≤ 2) (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    {η : CodimensionOnePoint X} (hη : η ∈ Y.support)
    [SmoothOfRelativeDimension 1
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [GeometricallyConnected
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))] :
    (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme.genus k = 0 ↔
      ∃ ξ ∈ Y.support, ξ ≠ η ∧ (closure {(ξ : X)} ∩ closure {(η : X)}).Nonempty := by
  have hadj := classIntersectionNumber_primeDivisorClass_self_eq_two_mul_genus_sub_two hK hdim hY hη
  have hle := classIntersectionForm_self_nonpos_of_mem_boundaryLattice k hdim hY₀ hY
    (ofMul_primeDivisorClass_mem_boundaryLattice hη)
  simp only [classIntersectionForm_apply, toMul_ofMul] at hle
  have hiff := classIntersectionNumber_primeDivisorClass_self_eq_zero_iff k hdim hY₀ hY hη
  have hpos {ξ : CodimensionOnePoint X} (hne : ξ ≠ η) :=
    classIntersectionNumber_primeDivisorClass_pos_iff k hdim hne
  constructor
  · intro hg
    by_contra! h
    have := hiff.mpr fun ξ hξ hne ↦ le_antisymm
      (not_lt.mp fun hlt ↦ by simpa [h ξ hξ hne] using (hpos hne).mp hlt)
      (classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hdim hne)
    omega
  · rintro ⟨ξ, hξ, hne, hn⟩
    have := mt (hiff.mp · ξ hξ hne) ((hpos hne).mpr hn).ne'
    omega

/-- **Elliptic boundary components.** Let `Y` be an effective Weil divisor on a smooth projective
integral surface whose class is `-K` and which meets each of its components trivially. A smooth
geometrically connected component `D` of `Y` has genus one exactly when it is disjoint from the
other components of `Y`. Then `D · D = 0` by
`classIntersectionNumber_primeDivisorClass_self_eq_two_mul_genus_sub_two`. Together with
`genus_eq_zero_iff_exists_inter_nonempty`, every such component has genus at most one. -/
theorem genus_eq_one_iff_forall_inter_eq_empty
    (hdim : topologicalKrullDim X ≤ 2) (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    {η : CodimensionOnePoint X} (hη : η ∈ Y.support)
    [SmoothOfRelativeDimension 1
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [GeometricallyConnected
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))] :
    (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme.genus k = 1 ↔
      ∀ ξ ∈ Y.support, ξ ≠ η → closure {(ξ : X)} ∩ closure {(η : X)} = ∅ := by
  have hadj := classIntersectionNumber_primeDivisorClass_self_eq_two_mul_genus_sub_two hK hdim hY hη
  have hle := classIntersectionForm_self_nonpos_of_mem_boundaryLattice k hdim hY₀ hY
    (ofMul_primeDivisorClass_mem_boundaryLattice hη)
  simp only [classIntersectionForm_apply, toMul_ofMul] at hle
  have h := (genus_eq_zero_iff_exists_inter_nonempty hK hdim hY₀ hY hη).not
  push Not at h
  rw [← h]
  omega

/-- **Components of a connected anticanonical boundary.** Let `Y` be an effective Weil divisor on a
smooth projective integral surface whose class is `-K`, which meets each of its components
trivially, and whose support is connected. If `Y` has at least two components, then every smooth
geometrically connected component `D` of `Y` is a rational curve with `D · D = -2`. -/
theorem genus_eq_zero_and_classIntersectionNumber_self_eq_neg_two_of_isPreconnected
    (hdim : topologicalKrullDim X ≤ 2) (hY₀ : 0 ≤ Y)
    (hY : Scheme.CartierDivisor.weilToLineBundleClassHom X Y ∈
      (classIntersectionForm k hdim).orthogonal (boundaryLattice Y))
    (hconn : _root_.IsPreconnected (⋃ ξ ∈ Y.support, closure {(ξ : X)}))
    {η : CodimensionOnePoint X} (hη : η ∈ Y.support) (hne : ∃ ξ ∈ Y.support, ξ ≠ η)
    [SmoothOfRelativeDimension 1
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [GeometricallyConnected
      ((vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))] :
    (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme.genus k = 0 ∧
      B (LineBundleClass.primeDivisorClass η) (LineBundleClass.primeDivisorClass η) = -2 := by
  classical
  have hadj := classIntersectionNumber_primeDivisorClass_self_eq_two_mul_genus_sub_two hK hdim hY hη
  suffices hg : (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme.genus k = 0 by
    rw [hg] at hadj
    exact ⟨hg, by simpa using hadj⟩
  refine (genus_eq_zero_iff_exists_inter_nonempty hK hdim hY₀ hY hη).mpr ?_
  by_contra! h
  obtain ⟨ξ₀, hξ₀, hξ₀η⟩ := hne
  -- The closure of `η` and the union of the other components are disjoint closed sets covering
  -- the support of `Y`, and both meet it.
  have hdisj : closure {(η : X)} ∩ ⋃ ξ ∈ Y.support.erase η, closure {(ξ : X)} = ∅ := by
    simp only [Set.inter_iUnion₂, Set.iUnion_eq_empty, Finset.mem_erase]
    exact fun ξ hξ ↦ Set.inter_comm _ _ ▸ h ξ hξ.2 hξ.1
  have hsub : ⋃ ξ ∈ Y.support, closure {(ξ : X)} ⊆
      closure {(η : X)} ∪ ⋃ ξ ∈ Y.support.erase η, closure {(ξ : X)} := by
    refine Set.iUnion₂_subset fun ξ hξ ↦ ?_
    obtain rfl | hξη := eq_or_ne ξ η
    · exact Set.subset_union_left
    · exact (Set.subset_biUnion_of_mem (u := fun ξ : CodimensionOnePoint X ↦ closure {(ξ : X)})
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hξη, hξ⟩))).trans Set.subset_union_right
  have hmem {ξ : CodimensionOnePoint X} (hξ : ξ ∈ Y.support) :
      (ξ : X) ∈ ⋃ ξ ∈ Y.support, closure {(ξ : X)} :=
    Set.mem_biUnion (Finset.mem_coe.mpr hξ) (subset_closure rfl)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn _ _ isClosed_closure
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure) hsub
    (by rw [hdisj, Set.inter_empty]) with hu | hv
  · exact (h ξ₀ hξ₀ hξ₀η).subset ⟨subset_closure rfl, hu (hmem hξ₀)⟩
  · exact hdisj.subset ⟨subset_closure rfl, hv (hmem hη)⟩

/-- **Negative curves off an anticanonical boundary.** Let `Y` be an effective Weil divisor on a
smooth projective integral surface whose class is `-K`, and let `C` be a smooth geometrically
connected prime divisor that is not a component of `Y`. Then `C · C < 0` exactly when `C` is
rational and either `C · C = -1` and `Y · C = 1`, or `C · C = -2` and `C` is disjoint from every
component of `Y`. -/
theorem classIntersectionNumber_primeDivisorClass_self_neg_iff
    (hY₀ : 0 ≤ Y) {p : CodimensionOnePoint X} (hp : p ∉ Y.support)
    [SmoothOfRelativeDimension 1
      ((vanishingIdeal ⟨closure {(p : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))]
    [GeometricallyConnected
      ((vanishingIdeal ⟨closure {(p : X)}, isClosed_closure⟩).subscheme ↘ Spec (.of k))] :
    B (LineBundleClass.primeDivisorClass p) (LineBundleClass.primeDivisorClass p) < 0 ↔
      (vanishingIdeal ⟨closure {(p : X)}, isClosed_closure⟩).subscheme.genus k = 0 ∧
        ((B (LineBundleClass.primeDivisorClass p) (LineBundleClass.primeDivisorClass p) = -1 ∧
            B (Scheme.CartierDivisor.weilToLineBundleClassHom X Y).toMul
              (LineBundleClass.primeDivisorClass p) = 1) ∨
          (B (LineBundleClass.primeDivisorClass p) (LineBundleClass.primeDivisorClass p) = -2 ∧
            ∀ ξ ∈ Y.support, closure {(ξ : X)} ∩ closure {(p : X)} = ∅)) := by
  have hX := (topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k))
    (n := 2)).le
  have hne {ξ : CodimensionOnePoint X} (hξ : ξ ∈ Y.support) : ξ ≠ p := fun h ↦ hp (h ▸ hξ)
  have h := (isEffectiveCartier_vanishingIdeal_closure_singleton
    p.property).two_mul_genus_sub_two_eq_classIntersectionNumber_sub (k := k) hK
  rw [← LineBundleClass.primeDivisorClass_def, classIntersectionNumber_comm _ (Additive.toMul _)]
    at h
  have hnn := classIntersectionNumber_weilToLineBundleClassHom_nonneg k hX hY₀
    fun ξ hξ ↦ classIntersectionNumber_primeDivisorClass_nonneg_of_ne k hX (hne hξ)
  rw [← classIntersectionNumber_weilToLineBundleClassHom_primeDivisorClass_eq_zero_iff k hX hY₀ hp]
  omega

end TauCeti.AlgebraicGeometry.Chow
