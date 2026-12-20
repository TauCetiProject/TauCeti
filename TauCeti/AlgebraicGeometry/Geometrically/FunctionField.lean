/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.TensorProduct
public import TauCeti.RingTheory.TensorProduct.IsDomain
public import TauCeti.RingTheory.TensorProduct.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.FieldTheory.Separable.Regular

/-!
# The function field of a geometrically integral scheme

Let `X` be an integral scheme over a field `k` that is geometrically integral over `k`. Then for
every field extension `L / k` the ring `k(X) ⊗[k] L` is a domain, and consequently `k` is
algebraically closed in the function field `k(X)`, that is, `k` is the full field of constants of
`k(X)`. In particular a non-square `a` of `k` stays a non-square in `k(X)`, so `u ^ 2 = a v ^ 2`
has only the trivial solution in global functions on `X`. This is what prevents a geometrically
integral `k`-scheme from mapping onto either line of the cone `x ^ 2 = a w ^ 2`: a morphism over
`k` to `Spec R` maps into the zero locus of any `x, w ∈ R` with `x ^ 2 = a w ^ 2`.

For the first statement, choose a nonempty affine open `U` of `X`. The base change
`Spec (Γ(X, U) ⊗[k] L)` of `U` to `L` is a nonempty open subscheme of the integral scheme
`X ×_k Spec L`, so `Γ(X, U) ⊗[k] L` is a domain, and `k(X) ⊗[k] L` is a localization of it because
`k(X)` is the fraction field of `Γ(X, U)`. The second statement follows by taking for `L` an
algebraic closure of `k` (`TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct`).

The analogous affine-chart argument shows that geometric reducedness passes to the function
field. Conversely, if an integral scheme is geometrically reduced and its function field has
exact constants, it is geometrically integral: the generic point stays irreducible after
base change, and geometric irreducibility descends along its dominant map to the scheme.
Neither assertion requires properness.

The same chart describes the function field of the base change `Y = X ×_k Spec K` to an algebraic
extension `K / k`. The function field of `Y` is the fraction field of `Γ(X, U) ⊗[k] K`, and so is
the constant field extension `k(X) · K`, because `k(X) ⊗[k] K` is a field
(`TauCeti.isFractionRing_tensorProduct_of_constantCompositum_eq_top`). Hence `K(Y) ≃ k(X) · K`
as `K`-algebras, also when `K / k` is inseparable. In particular `K` is the exact constant field
of `k(X) · K`, the base change being geometrically integral over `K`. This is how invariants of
the function field of a geometrically integral curve, such as its genus, are compared with those
of its base change.

The constant-field hypothesis `IsIntegrallyClosedIn k X.functionField` is how the function-field
theory of curves (Weil differentials, the genus of the function field, Serre duality for divisor
sheaves) is applied to a curve. This file derives it from geometric integrality, which in turn
holds for smooth geometrically connected schemes over `k`
(`TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral`).

The proof is built on Andrew Yang's formalization of geometrically integral morphisms in Mathlib
(`AlgebraicGeometry.GeometricallyIntegral`, in `Mathlib/AlgebraicGeometry/Geometrically/Integral`),
which supplies the integrality of the base change `X ×_k Spec L`.

## Main results

* `AlgebraicGeometry.Scheme.isGeometricallyReduced_functionField`: the function field of an
  integral geometrically reduced scheme is geometrically reduced;
* `AlgebraicGeometry.Scheme.geometricallyIntegral_of_isIntegrallyClosedIn_functionField`:
  geometric reducedness and exact constants imply geometric integrality;
* `TauCeti.AlgebraicGeometry.isDomain_functionField_tensorProduct_of_geometricallyIntegral`:
  `k(X) ⊗[k] L` is a domain for every field extension `L / k`;
* `TauCeti.AlgebraicGeometry.isIntegrallyClosedIn_functionField_of_geometricallyIntegral`:
  `k` is algebraically closed in `k(X)`;
* `TauCeti.AlgebraicGeometry.eq_zero_and_eq_zero_of_sq_eq_baseRingToGlobalSections_mul_sq`: for a
  non-square `a` of `k`, the only global functions with `u ^ 2 = a v ^ 2` are `u = v = 0`;
* `AlgebraicGeometry.Scheme.Hom.range_subset_zeroLocus_of_sq_eq_algebraMap_mul_sq`: a morphism
  over `k` from a geometrically integral `k`-scheme to `Spec R` maps into the zero locus of any
  `x, w ∈ R` with `x ^ 2 = a w ^ 2`, for `a` a non-square of `k`;
* `TauCeti.AlgebraicGeometry.nonempty_functionField_algEquiv_of_isPullback`: the function field of
  the base change of `X` to an algebraic extension `K / k` is the compositum `k(X) · K`;
* `TauCeti.AlgebraicGeometry.isIntegrallyClosedIn_of_constantCompositum_eq_top`: `K` is
  algebraically closed in `k(X) · K`.

The chart arguments use `TauCeti.AlgebraicGeometry.exists_affineOpen_isFractionRing` and
`AlgebraicGeometry.Scheme.Hom.functionFieldAlgEquivOfIsOpenImmersion` (the function
field of an integral scheme is the fraction field of any affine chart), from
`TauCeti/AlgebraicGeometry/Scheme/BaseAlgebra.lean`, and
`TauCeti.AlgebraicGeometry.exists_isOpenImmersion_tensorProduct_of_isPullback` (the base change of
an affine chart is an affine chart of the base change), from
`TauCeti/AlgebraicGeometry/Pullback/SpecMap.lean`.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [GeometricallyIntegral (X ↘ Spec (.of k))]

omit [GeometricallyIntegral (X ↘ Spec (.of k))] in
/-- The function field of an integral scheme geometrically reduced over `k` is a
geometrically reduced `k`-algebra. -/
theorem _root_.AlgebraicGeometry.Scheme.isGeometricallyReduced_functionField
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [GeometricallyReduced (X ↘ Spec (.of k))] :
    Algebra.IsGeometricallyReduced k X.functionField := by
  obtain ⟨U, _, _, _, _, _, hw⟩ := exists_affineOpen_isFractionRing (k := k) (X := X)
  let L := AlgebraicClosure k
  let s := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : IsReduced (pullback (X ↘ Spec (.of k)) s) :=
    pullback_of_geometrically GeometricallyReduced.geometrically_isReduced L s
  obtain ⟨ι, _, -⟩ := exists_isOpenImmersion_tensorProduct_of_isPullback hw
    (IsPullback.of_hasPullback (X ↘ Spec (.of k)) s)
  have : IsReduced (Γ(X, U) ⊗[k] L) :=
    (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion ι)
  have : Algebra.IsGeometricallyReduced k Γ(X, U) :=
    Algebra.IsGeometricallyReduced.of_isReduced_tensorProduct' L
  exact isGeometricallyReduced_of_isLocalization (nonZeroDivisors Γ(X, U)) X.functionField

omit [GeometricallyIntegral (X ↘ Spec (.of k))] in
/-- An integral geometrically reduced scheme over a field is geometrically integral if the
field is integrally closed in its function field. No properness assumption is needed. -/
theorem _root_.AlgebraicGeometry.Scheme.geometricallyIntegral_of_isIntegrallyClosedIn_functionField
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
    [GeometricallyReduced (X ↘ Spec (.of k))]
    (hk : IsIntegrallyClosedIn k X.functionField) :
    GeometricallyIntegral (X ↘ Spec (.of k)) := by
  have := X.isGeometricallyReduced_functionField (k := k)
  have hgeneric : GeometricallyIrreducible
      (Spec.map (CommRingCat.ofHom (algebraMap k X.functionField))) := by
    rw [geometricallyIrreducible_iff,
      geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro L _ _
    have := isDomain_tensorProduct_of_isGeometricallyReduced hk L
    exact (pullbackSpecIso k X.functionField L).inv.homeomorph.irreducibleSpace_iff.mp
      inferInstance
  have : GeometricallyIrreducible
      (X.fromSpecStalk (genericPoint X) ≫ (X ↘ Spec (.of k))) := by
    rwa [X.fromSpecStalk_genericPoint_comp_over (k := k)]
  have := GeometricallyIrreducible.of_comp_isDominant
    (X.fromSpecStalk (genericPoint X)) (X ↘ Spec (.of k))
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

/-- The function field of a geometrically integral scheme over `k` stays a domain after extending
scalars to any field extension `L` of `k`. -/
instance isDomain_functionField_tensorProduct_of_geometricallyIntegral (L : Type u) [Field L]
    [Algebra k L] : IsDomain (X.functionField ⊗[k] L) := by
  obtain ⟨U, hU, _, _, _, _, hw⟩ := exists_affineOpen_isFractionRing (k := k) (X := X)
  -- `Spec (Γ(X, U) ⊗[k] L)` is the base change of `U` to `L`, an open subscheme of the integral
  -- scheme `X ×_k Spec L`.
  let s := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : IsIntegral (pullback (X ↘ Spec (.of k)) s) :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral L s
  have : Nontrivial (Γ(X, U) ⊗[k] L) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k _ _
      (algebraMap k Γ(X, U)).injective (algebraMap k L).injective
  obtain ⟨ι, _, -⟩ := exists_isOpenImmersion_tensorProduct_of_isPullback hw
    (IsPullback.of_hasPullback (X ↘ Spec (.of k)) s)
  have : IsIntegral (Spec (.of (Γ(X, U) ⊗[k] L))) := isIntegral_of_isOpenImmersion ι
  have : IsDomain (Γ(X, U) ⊗[k] L) := (affine_isIntegral_iff _).mp this
  exact isDomain_tensorProduct_of_isLocalization (nonZeroDivisors Γ(X, U)) le_rfl
    X.functionField L

/-- **The constant field of a geometrically integral scheme.** If `X` is integral and
geometrically integral over `k`, then `k` is algebraically closed in the function field `k(X)`. -/
theorem isIntegrallyClosedIn_functionField_of_geometricallyIntegral :
    IsIntegrallyClosedIn k X.functionField :=
  algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
    (algebraicClosure_eq_bot_of_isDomain_tensorProduct (AlgebraicClosure k))

omit [IsIntegral X] in
/-- **A non-square of `k` has no square root among global functions.** If `a` is not a square in
`k` and `X` is geometrically integral over `k`, then `u ^ 2 = a v ^ 2` has only the trivial solution
`u = v = 0` in global functions on `X`: otherwise `u / v` would be a square root of `a` in the
function field `k(X)`, in which `k` is algebraically closed. -/
theorem eq_zero_and_eq_zero_of_sq_eq_baseRingToGlobalSections_mul_sq {a : k} (ha : ¬IsSquare a)
    {u v : Γ(X, ⊤)} (h : u ^ 2 = Scheme.Modules.baseRingToGlobalSections k X a * v ^ 2) :
    u = 0 ∧ v = 0 := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  have := isIntegrallyClosedIn_functionField_of_geometricallyIntegral (k := k) (X := X)
  let ι := (X.germToFunctionField ⊤).hom
  have hι : Function.Injective ι := X.germToFunctionField_injective ⊤
  have key : ι u ^ 2 = algebraMap k X.functionField a * ι v ^ 2 := by
    rw [← map_pow, h, map_mul, map_pow, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
      Scheme.baseRingToFunctionField_apply]
  have hv : v = 0 := by
    by_contra hv
    have hv' : ι v ≠ 0 := (map_ne_zero_iff ι hι).mpr hv
    refine ha ((IsIntegrallyClosedIn.isSquare_algebraMap_iff (A := X.functionField)).mp
      ⟨ι u / ι v, ?_⟩)
    rw [div_mul_div_comm, ← sq, ← sq, key]
    field_simp
  refine ⟨hι ?_, hv⟩
  rw [hv, map_zero, zero_pow two_ne_zero, mul_zero] at key
  rw [map_zero]
  exact pow_eq_zero_iff two_ne_zero |>.mp key

/-- **The function field of the base change is the constant field extension.** Let `X` be a
geometrically integral scheme over `k` and `Y = X ×_k Spec K` its base change to an algebraic
extension `K / k`. Then the function field of `Y` is, as a `K`-algebra, the compositum
`F' = k(X) · K`, for inseparable `K / k` as well. -/
theorem nonempty_functionField_algEquiv_of_isPullback {K : Type u} [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {F' : Type*} [Field F'] [Algebra K F'] [Algebra X.functionField F'] [Algebra k F']
    [IsScalarTower k K F'] [IsScalarTower k X.functionField F']
    (h : constantCompositum X.functionField K F' = ⊤) :
    haveI := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
    Nonempty (Y.functionField ≃ₐ[K] F') := by
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  obtain ⟨U, _, _, _, _, _, hw⟩ := exists_affineOpen_isFractionRing (k := k) (X := X)
  -- the base change `Spec (Γ(X, U) ⊗[k] K)` of `U` is an open subscheme of `Y` over `Spec K`
  obtain ⟨ι, _, hι⟩ := exists_isOpenImmersion_tensorProduct_of_isPullback hw H
  let _ : Algebra K (Γ(X, U) ⊗[k] K) := Algebra.TensorProduct.rightAlgebra
  -- and `F' = k(X) · K` is a fraction field of `Γ(X, U) ⊗[k] K`
  let _ : Algebra (Γ(X, U) ⊗[k] K) F' := (((Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom k X.functionField F') (IsScalarTower.toAlgHom k K F')).comp
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k Γ(X, U) X.functionField)
      (AlgHom.id k K))) : Γ(X, U) ⊗[k] K →+* F').toAlgebra
  have : IsFractionRing (Γ(X, U) ⊗[k] K) F' :=
    isFractionRing_tensorProduct_of_constantCompositum_eq_top h
  have : IsScalarTower K (Γ(X, U) ⊗[k] K) F' := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  exact ⟨ι.functionFieldAlgEquivOfIsOpenImmersion hι F'⟩

/-- **The constants of a constant field extension.** Let `X` be a geometrically integral scheme
over `k` and `F' = k(X) · K` for an algebraic extension `K / k`, separable or not. Then `K` is
algebraically closed in `F'`: it is the exact constant field of `F'`. -/
theorem isIntegrallyClosedIn_of_constantCompositum_eq_top {K : Type u} [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] {F' : Type*} [Field F'] [Algebra K F']
    [Algebra X.functionField F'] [Algebra k F'] [IsScalarTower k K F']
    [IsScalarTower k X.functionField F'] (h : constantCompositum X.functionField K F' = ⊤) :
    IsIntegrallyClosedIn K F' := by
  -- `F'` is the function field of the base change `X ×_k Spec K`, geometrically integral over `K`
  let s := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let _ : (pullback (X ↘ Spec (.of k)) s).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  have H : IsPullback (pullback.fst _ _) (pullback (X ↘ Spec (.of k)) s ↘ Spec (.of K))
      (X ↘ Spec (.of k)) s :=
    IsPullback.of_hasPullback _ _
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ H
  have : GeometricallyIntegral (pullback (X ↘ Spec (.of k)) s ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) H inferInstance
  obtain ⟨e⟩ := nonempty_functionField_algEquiv_of_isPullback H h
  exact isIntegrallyClosedIn_functionField_of_geometricallyIntegral.of_ringEquiv
    (RingEquiv.refl K) e.toRingEquiv e.commutes

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Let `a` be a non-square in a field `k`, and let `x, w` be elements of a `k`-algebra `R` with
`x² = a w²`. Then every morphism `g : X ⟶ Spec R` over `Spec k` from a scheme `X` geometrically
integral over `k` maps `X` into the zero locus of `x` and `w`. -/
theorem range_subset_zeroLocus_of_sq_eq_algebraMap_mul_sq {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] {X : Scheme.{u}} (g : X ⟶ Spec (.of R)) (sX : X ⟶ Spec (.of k))
    [GeometricallyIntegral sX] (hg : g ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = sX)
    {a : k} (ha : ¬IsSquare a) {x w : R} (h : x ^ 2 = algebraMap k R a * w ^ 2) :
    Set.range g ⊆ PrimeSpectrum.zeroLocus {x, w} := by
  let : X.Over (Spec (.of k)) := ⟨sX⟩
  have : GeometricallyIntegral (X ↘ Spec (.of k)) := ‹GeometricallyIntegral sX›
  -- `φ` pulls functions on `Spec R` back to global functions on `X`.
  let φ : R →+* Γ(X, ⊤) := g.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  have hφ_apply (r : R) : φ r = (g.app ⊤).hom ((Scheme.ΓSpecIso (.of R)).inv r) :=
    RingHom.comp_apply ..
  have hφ (c : k) : φ (algebraMap k R c) = Scheme.Modules.baseRingToGlobalSections k X c := by
    have hs : (X ↘ Spec (.of k)) = g ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) := hg.symm
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))) c
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
    rw [hφ_apply, Scheme.Modules.baseRingToGlobalSections_apply, hs, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, ← hnat, CommRingCat.ofHom_apply]
    -- The two sides differ only in how `g.app ⊤` is applied: through `CommRingCat.Hom.hom` on the
    -- left and through the coercion `ConcreteCategory.hom` of the abbreviation `g.appTop` on the
    -- right; these agree by unfolding the `ConcreteCategory CommRingCat` instance.
    rfl
  obtain ⟨hx, hw⟩ :=
    TauCeti.AlgebraicGeometry.eq_zero_and_eq_zero_of_sq_eq_baseRingToGlobalSections_mul_sq (X := X)
      ha (u := φ x) (v := φ w) (by rw [← map_pow, h, map_mul, map_pow, hφ])
  -- Pulling back the zero locus along `g` (`Scheme.preimage_zeroLocus`) reduces the claim to the
  -- vanishing of the pullbacks of `x` and `w`.
  rintro _ ⟨p, rfl⟩
  have hp : p ∈ g ⁻¹' (Spec (.of R)).zeroLocus ((Scheme.ΓSpecIso (.of R)).inv '' {x, w}) := by
    have hx' : (g.app ⊤).hom ((Scheme.ΓSpecIso (.of R)).inv x) = 0 := (hφ_apply x).symm.trans hx
    have hw' : (g.app ⊤).hom ((Scheme.ΓSpecIso (.of R)).inv w) = 0 := (hφ_apply w).symm.trans hw
    rw [Scheme.preimage_zeroLocus, Scheme.mem_zeroLocus_iff, Set.image_image,
      Set.forall_mem_image]
    rintro r (rfl | rfl)
    · rw [hx', Scheme.basicOpen_zero]
      simp
    · rw [hw', Scheme.basicOpen_zero]
      simp
  rwa [Spec_zeroLocus_eq_zeroLocus] at hp

end AlgebraicGeometry.Scheme.Hom
