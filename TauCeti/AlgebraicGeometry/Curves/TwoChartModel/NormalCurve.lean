/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AffineCurve
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Birational.RationalMap.IsoOfOpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocalIso
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.FunctionField

/-!
# A normal curve is open in the projective model of its function field

Let `X` be a normal integral scheme, separated and locally of finite type over a field `k`, whose
function field `F = k(X)` is an algebraic function field of one variable over `k` (equivalently,
`X` has dimension one): a normal curve over `k`, neither assumed affine nor proper. This file shows
that `X` is an open subscheme over `k` of the two-chart model `X_F` of `F`, the regular proper curve
obtained by normalizing the projective line in `F`
(`AlgebraicGeometry.Scheme.exists_isOpenImmersion_twoChartModel`). For affine `X` this is
`TauCeti.AlgebraicGeometry.twoChartModel.exists_isOpenImmersion_finite_compl_range`. It is the
input of the affine-or-proper dichotomy for curves: a normal curve which is not proper is a proper
open subscheme of `X_F`, hence affine.

Every nonempty affine open `U` of `X` is a normal affine curve, hence an open subscheme of a
two-chart model of `F`. Fix one such `U₀ ⟶ X_F`. The local rings of `X` are valuation rings and
`X_F` is proper over `k`, so this open immersion extends to a `k`-morphism `φ : X ⟶ X_F`
(`AlgebraicGeometry.Scheme.exists_isOver_and_comp_eq_of_isOpenImmersion`). For any other nonempty
affine open `U`, with its open immersion into a two-chart model `X_F'` of `F`, the two models are
identified by the isomorphism compatible with the open immersions of `U ∩ U₀`
(`AlgebraicGeometry.Scheme.existsUnique_iso_comp_hom_eq_of_isOpenImmersion`). On `U`, the morphism
`φ` is the open immersion `U ⟶ X_F'` followed by this isomorphism, since both agree on the dense
open `U ∩ U₀` and `X_F` is separated. So `φ` is a local isomorphism, hence an open immersion because
`X` is integral and separated over `k` (`AlgebraicGeometry.IsOpenImmersion.of_isLocalIso`).

## Main results

* `AlgebraicGeometry.Scheme.exists_isOpenImmersion_twoChartModel`: a normal curve over `k` is an
  open subscheme over `k` of the two-chart model of its function field.

## References

* [Stacks Project, Tag 0BY1](https://stacks.math.columbia.edu/tag/0BY1).
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section I.6.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- An affine open `U` of a scheme over `Spec R`, identified with `Spec Γ(X, U)`, lies over
`Spec R` through the ring map `R ≅ Γ(Spec R, ⊤) → Γ(X, U)`. -/
private theorem isoSpec_hom_SpecMap_ΓSpecIso_inv_appLE {R : CommRingCat.{u}} {X : Scheme.{u}}
    (s : X ⟶ Spec R) {U : X.Opens} (hU : IsAffineOpen U) :
    hU.isoSpec.hom ≫
        Spec.map ((Scheme.ΓSpecIso R).inv ≫ s.appLE ⊤ U (le_top.trans (s.preimage_top).ge)) =
      U.ι ≫ s := by
  rw [IsAffineOpen.isoSpec_hom, Spec.map_comp, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
    Scheme.Opens.toSpecΓ_top, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id,
    Scheme.Hom.resLE_comp_ι]

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNormalScheme X] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- A nonempty affine open of a normal curve is an open subscheme over `k` of a two-chart model of
the function field: its ring of sections is a finitely generated integrally closed `k`-domain with
fraction field `k(X)`. -/
private theorem exists_isOpenImmersion_of_isAffineOpen (hF : IsFunctionField k X.functionField)
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    ∃ (x : X.functionField) (hxt : Transcendental k x)
      (ι : U.toScheme ⟶ twoChartModel hF hxt.ne_zero),
      IsOpenImmersion ι ∧ ι.IsOver (Spec (.of k)) := by
  let φ : k →+* Γ(X, U) :=
    ((X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let _ : Algebra k Γ(X, U) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) :=
    (X ↘ Spec (.of k)).finiteType_ΓSpecIso_inv_comp_appLE hU
  have : IsScalarTower k Γ(X, U) X.functionField :=
    .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k X U)
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsIntegrallyClosed Γ(X, U) := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hU
  obtain ⟨x, hx, f, hxt, hf, -, hfk⟩ :=
    twoChartModel.exists_isOpenImmersion_finite_compl_range (A := Γ(X, U)) hF
  refine ⟨x, hxt, hU.isoSpec.hom ≫ f, inferInstance, ⟨?_⟩⟩
  -- The structure map `k → Γ(X, U)` is `Γ(Spec k, ⊤) → Γ(X, U)` read through `Γ(Spec k, ⊤) ≅ k`.
  rw [Category.assoc, comp_over (f := f) (S := Spec (.of k)), specOverSpec_over,
    RingHom.algebraMap_toAlgebra, ← Scheme.Opens.ι_comp_over, CommRingCat.ofHom_comp,
    CommRingCat.ofHom_hom, CommRingCat.ofHom_hom]
  exact isoSpec_hom_SpecMap_ΓSpecIso_inv_appLE (X ↘ Spec (.of k)) hU

variable [IsSeparated (X ↘ Spec (.of k))]

/-- **A normal curve is open in the projective model of its function field**: a normal integral
scheme `X`, separated and locally of finite type over a field `k`, whose function field `F` is an
algebraic function field of one variable over `k`, is an open subscheme over `k` of the two-chart
model of `F` built from some `x ∈ F` transcendental over `k`. -/
theorem exists_isOpenImmersion_twoChartModel (hF : IsFunctionField k X.functionField) :
    ∃ (x : X.functionField) (hxt : Transcendental k x)
      (φ : X ⟶ twoChartModel hF hxt.ne_zero), IsOpenImmersion φ ∧ φ.IsOver (Spec (.of k)) := by
  -- The local rings of `X` are valuation rings: discrete valuation rings in codimension one.
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    fun y ↦ IsNormalScheme.isDiscreteValuationRing_stalk _ y.property
  have hval := TauCeti.AlgebraicGeometry.Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one
    ((isFunctionField_functionField_iff k).1 hF).le
  have hcov (y : X) : ∃ U : X.Opens, IsAffineOpen U ∧ y ∈ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    exact ⟨U, hU, hyU⟩
  obtain ⟨y0⟩ : Nonempty X := inferInstance
  obtain ⟨U0, hU0, hy0⟩ := hcov y0
  have : Nonempty U0 := ⟨⟨y0, hy0⟩⟩
  obtain ⟨x, hxt, ι0, _, _⟩ := exists_isOpenImmersion_of_isAffineOpen hF hU0
  obtain ⟨φ, _, hφ⟩ :=
    exists_isOver_and_comp_eq_of_isOpenImmersion (S := Spec (.of k)) hval U0.ι ι0
  -- On every nonempty affine open `U`, `φ` is the open immersion of `U` into the two-chart model
  -- of its own coordinate ring, followed by an isomorphism of models.
  have hloc (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] : IsOpenImmersion (U.ι ≫ φ) := by
    obtain ⟨y, hyt, ιU, _, _⟩ := exists_isOpenImmersion_of_isAffineOpen hF hU
    have : Nonempty (U ⊓ U0 : X.Opens) :=
      ⟨⟨genericPoint X, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U,
        TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U0⟩⟩
    obtain ⟨e, ⟨_, he⟩, -⟩ := existsUnique_iso_comp_hom_eq_of_isOpenImmersion
      (S := Spec (.of k)) twoChartModel.valuationRing_stalk twoChartModel.valuationRing_stalk
      (X.homOfLE inf_le_left ≫ ιU) (X.homOfLE inf_le_right ≫ ι0)
    have := Opens.isDominant_homOfLE
      ((U ⊓ U0).isOpen.dense (by simpa using ‹Nonempty (U ⊓ U0 : X.Opens)›))
      (inf_le_left : U ⊓ U0 ≤ U)
    have hUφ : U.ι ≫ φ = ιU ≫ e.hom := by
      refine ext_of_isDominant_of_isSeparated (twoChartModel hF hxt.ne_zero ↘ Spec (.of k)) ?_
        (X.homOfLE (inf_le_left : U ⊓ U0 ≤ U)) ?_
      · simp only [comp_over]
      · rw [← Category.assoc (X.homOfLE _) ιU e.hom, he, X.homOfLE_ι_assoc,
          ← X.homOfLE_ι (inf_le_right : U ⊓ U0 ≤ U0),
          Category.assoc, hφ]
    rw [hUφ]
    infer_instance
  -- So `φ` is a local isomorphism out of an integral scheme separated over `k`.
  have : IsLocalIso φ := ⟨fun y ↦ by
    obtain ⟨U, hU, hy⟩ := hcov y
    have : Nonempty U := ⟨⟨y, hy⟩⟩
    exact ⟨U, hy, hloc U hU⟩⟩
  have : IsSeparated (φ ≫ twoChartModel hF hxt.ne_zero ↘ Spec (.of k)) := by
    rw [comp_over]
    infer_instance
  have : IsSeparated φ := .of_comp φ (twoChartModel hF hxt.ne_zero ↘ Spec (.of k))
  exact ⟨x, hxt, φ, .of_isLocalIso φ, inferInstance⟩

end AlgebraicGeometry.Scheme
