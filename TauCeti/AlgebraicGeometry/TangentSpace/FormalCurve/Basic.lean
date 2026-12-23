/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.BaseAlgebra
public import TauCeti.AlgebraicGeometry.TangentSpace.Map
public import TauCeti.RingTheory.LocalRing.FormalCurve
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.AffineBase

/-!
# The span of the derivatives of formal curves

Let `X` be a scheme over a field `k` and `x` a point of `X`. A formal curve through `x` is a
morphism `γ : Spec k⟦X⟧ ⟶ X` over `Spec k` taking the closed point to `x`, and its derivative is
the image `dγ(∂/∂X)` of the standard tangent vector of the formal disc. The curve span of `X` at
`x` is the `k`-subspace of the tangent space spanned by these derivatives, and `X` is
curve-spanned at `x` when it is the whole tangent space.

The tangent space is taken in the form `Module.Dual k (ZariskiCotangentSpace X x)`. A formal curve
through `x` exists only if the residue field of `x` is `k`, and there this is the Zariski tangent
space, by `zariskiTangentSpaceEquivDual`.

Formal curves through `x` correspond to `k`-algebra homomorphisms `𝒪_{X,x} → k⟦X⟧`, so their
derivatives are computed on local rings. The curve span is functorial, invariant under open
immersions, and equal to the tangent space at a smooth rational point; there each tangent vector is
the derivative of a single curve. In general the derivatives of formal curves do not form a
subspace, and the curve span can be smaller than the tangent space: it kills the classes of
nilpotent germs.

## Main declarations

* `TauCeti.AlgebraicGeometry.formalCurveDerivatives`: the derivatives at `x` of the formal curves
  through `x`.
* `TauCeti.AlgebraicGeometry.formalCurveSpan`: the `k`-subspace they span.
* `TauCeti.AlgebraicGeometry.mem_formalCurveSpan_iff`: its elements are the finite `k`-linear
  combinations of derivatives.
* `TauCeti.AlgebraicGeometry.mem_formalCurveDerivatives_iff`: the derivatives of formal curves, in
  terms of homomorphisms `𝒪_{X,x} → k⟦X⟧`.
* `TauCeti.AlgebraicGeometry.map_formalCurveSpan_le`: a tangent map takes the curve span into the
  curve span.
* `TauCeti.AlgebraicGeometry.map_formalCurveSpan`: the tangent map of an isomorphism or an open
  immersion identifies the curve spans.
* `TauCeti.AlgebraicGeometry.formalCurveSpan_eq_top_of_mem_smoothLocus`: smooth rational points
  are curve-spanned.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Definition 4.1.4 and Remark 4.1.5.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing PowerSeries

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [Field k]

/-- The closed point `X = 0` of the formal disc `Spec k⟦X⟧`, as a point of the scheme. -/
def formalDiscOrigin : Spec (.of k⟦X⟧) :=
  closedPoint k⟦X⟧

/-- The origin of the formal disc is the closed point of the spectrum of the local ring `k⟦X⟧`. -/
theorem formalDiscOrigin_eq_closedPoint : formalDiscOrigin k = closedPoint k⟦X⟧ :=
  (rfl)

/-- The local ring of the formal disc `Spec k⟦X⟧` at its origin is `k⟦X⟧`, as a `k`-algebra. -/
def formalDiscStalkEquiv : (Spec (.of k⟦X⟧)).presheaf.stalk (formalDiscOrigin k) ≃ₐ[k] k⟦X⟧ :=
  (AlgEquiv.ofBijective (StructureSheaf.toStalkAlgHom k (.of k⟦X⟧) (formalDiscOrigin k))
    (by
      rw [formalDiscOrigin_eq_closedPoint]
      exact StructureSheaf.toStalkAlgHom_closedPoint_bijective k (.of k⟦X⟧))).symm

/-- `formalDiscStalkEquiv` is inverse to taking the germ of a power series at the origin. -/
@[simp]
theorem formalDiscStalkEquiv_symm_apply (f : k⟦X⟧) :
    (formalDiscStalkEquiv k).symm f =
      _root_.AlgebraicGeometry.StructureSheaf.toStalk (CommRingCat.of k⟦X⟧)
        (formalDiscOrigin k) f := by
  rw [formalDiscStalkEquiv, AlgEquiv.symm_symm, AlgEquiv.ofBijective_apply,
    StructureSheaf.coe_toStalkAlgHom]

/-- `formalDiscStalkEquiv` takes the germ of a power series at the origin to the power series. -/
@[simp]
theorem formalDiscStalkEquiv_toStalk (f : k⟦X⟧) :
    formalDiscStalkEquiv k (_root_.AlgebraicGeometry.StructureSheaf.toStalk
      (CommRingCat.of k⟦X⟧) (formalDiscOrigin k) f) = f := by
  rw [← formalDiscStalkEquiv_symm_apply, AlgEquiv.apply_symm_apply]

/-- The tangent vector `∂/∂X` of the formal disc `Spec k⟦X⟧` at its origin. -/
def formalDiscTangentVector :
    Module.Dual k (ZariskiCotangentSpace (Spec (.of k⟦X⟧)) (formalDiscOrigin k)) :=
  (formalDiscStalkEquiv k).toAlgHom.curveDerivative

/-- The tangent vector `∂/∂X` takes the class of a germ to the linear coefficient of the
corresponding power series. -/
@[simp]
theorem formalDiscTangentVector_toCotangent
    (a : maximalIdeal ((Spec (.of k⟦X⟧)).presheaf.stalk (formalDiscOrigin k))) :
    formalDiscTangentVector k (Ideal.toCotangent _ a) = coeff 1 (formalDiscStalkEquiv k a) := by
  rw [formalDiscTangentVector, AlgHom.curveDerivative_toCotangent, AlgEquiv.coe_toAlgHom]

variable (X : Scheme.{u}) [X.Over (Spec (.of k))] (x : X)

/-- The set of derivatives at `x` of the formal curves through `x`: the vectors `dγ(∂/∂X)`, for
`γ : Spec k⟦X⟧ ⟶ X` a morphism over `Spec k` taking the origin to `x`. -/
def formalCurveDerivatives : Set (Module.Dual k (ZariskiCotangentSpace X x)) :=
  {v | ∃ (γ : Spec (.of k⟦X⟧) ⟶ X) (_ : γ.IsOver (Spec (.of k)))
    (h : γ (formalDiscOrigin k) = x), γ.tangentMap k h (formalDiscTangentVector k) = v}

/-- The curve span of `X` at `x`: the `k`-subspace of the tangent space spanned by the derivatives
of the formal curves through `x`. The derivatives themselves need not form a subspace. -/
def formalCurveSpan : Submodule k (Module.Dual k (ZariskiCotangentSpace X x)) :=
  Submodule.span k (formalCurveDerivatives k X x)

/-- The curve span is the span of the derivatives of formal curves. -/
theorem formalCurveSpan_def :
    formalCurveSpan k X x = Submodule.span k (formalCurveDerivatives k X x) :=
  (rfl)

variable {k X x}

/-- A tangent vector belongs to `formalCurveDerivatives` exactly when it is `dγ(∂/∂X)` for a formal
curve `γ` through `x`. See `mem_formalCurveDerivatives_iff` for the form in terms of local rings. -/
theorem mem_formalCurveDerivatives_iff_exists_tangentMap
    {v : Module.Dual k (ZariskiCotangentSpace X x)} :
    v ∈ formalCurveDerivatives k X x ↔
      ∃ (γ : Spec (.of k⟦X⟧) ⟶ X) (_ : γ.IsOver (Spec (.of k)))
        (h : γ (formalDiscOrigin k) = x), γ.tangentMap k h (formalDiscTangentVector k) = v :=
  .rfl

/-- The derivative of a formal curve `γ` through `x` belongs to `formalCurveDerivatives`. -/
theorem tangentMap_formalDiscTangentVector_mem_formalCurveDerivatives (γ : Spec (.of k⟦X⟧) ⟶ X)
    [hγ : γ.IsOver (Spec (.of k))] (h : γ (formalDiscOrigin k) = x) :
    γ.tangentMap k h (formalDiscTangentVector k) ∈ formalCurveDerivatives k X x :=
  mem_formalCurveDerivatives_iff_exists_tangentMap.mpr ⟨γ, hγ, h, rfl⟩

/-- Derivatives of formal curves belong to the curve span. -/
theorem formalCurveDerivatives_subset_formalCurveSpan :
    formalCurveDerivatives k X x ⊆ formalCurveSpan k X x :=
  Submodule.subset_span

/-- A tangent vector belongs to the curve span exactly when it is a finite `k`-linear combination
of derivatives of formal curves. -/
theorem mem_formalCurveSpan_iff {v : Module.Dual k (ZariskiCotangentSpace X x)} :
    v ∈ formalCurveSpan k X x ↔
      ∃ (n : ℕ) (c : Fin n → k) (w : Fin n → formalCurveDerivatives k X x),
        ∑ i, c i • (w i : Module.Dual k (ZariskiCotangentSpace X x)) = v :=
  Submodule.mem_span_set'

/-- The derivative of a formal curve `γ` through `x` is the derivative of the homomorphism
`𝒪_{X,x} → k⟦X⟧` that pulls germs back along `γ`. -/
theorem tangentMap_formalDiscTangentVector (γ : Spec (.of k⟦X⟧) ⟶ X)
    [γ.IsOver (Spec (.of k))] (h : γ (formalDiscOrigin k) = x) :
    γ.tangentMap k h (formalDiscTangentVector k) =
      ((formalDiscStalkEquiv k).toAlgHom.comp (γ.stalkAlgHom k h)).curveDerivative := by
  rw [AlgHom.curveDerivative_comp, Scheme.Hom.tangentMap_eq_dualMap, formalDiscTangentVector]

/-- Every `k`-algebra homomorphism `𝒪_{X,x} → k⟦X⟧` is the pullback of germs along a formal curve
through `x`. -/
theorem exists_formalCurve_stalkAlgHom_eq (φ : X.presheaf.stalk x →ₐ[k] k⟦X⟧) :
    ∃ (γ : Spec (.of k⟦X⟧) ⟶ X) (_ : γ.IsOver (Spec (.of k)))
      (h : γ (formalDiscOrigin k) = x),
      (formalDiscStalkEquiv k).toAlgHom.comp (γ.stalkAlgHom k h) = φ := by
  let f : X.presheaf.stalk x ⟶ .of k⟦X⟧ := CommRingCat.ofHom φ.toRingHom
  have hf : IsLocalHom f.hom := by
    rw [show f.hom = φ.toRingHom from CommRingCat.hom_ofHom _]
    exact ⟨fun a ha ↦ isUnit_of_map_unit φ a ha⟩
  let e := SpecToEquivOfLocalRing X (.of k⟦X⟧)
  let γ : Spec (.of k⟦X⟧) ⟶ X := e.symm ⟨x, f, hf⟩
  -- Pulling germs back along `γ` recovers `x` and `f`, by the inverse law of the correspondence.
  obtain ⟨h₁, h₂⟩ := SpecToEquivOfLocalRing_eq_iff.mp (e.apply_symm_apply ⟨x, f, hf⟩)
  have hγ : γ.IsOver (Spec (.of k)) := ⟨by
    rw [show γ = Spec.map f ≫ X.fromSpecStalk x from SpecToEquivOfLocalRing_symm_apply ..,
      Category.assoc, Scheme.fromSpecStalk_comp_over, ← Spec.map_comp, specOverSpec_over]
    -- The composite of `CommRingCat.ofHom (algebraMap k _)` with `f` is, by definition, `ofHom` of
    -- the composite ring homomorphism. `CommRingCat.ofHom_comp` does not rewrite here, because the
    -- stalk is the carrier of a colimit in `CommRingCat` and not syntactically of the form `.of _`.
    exact congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) φ.comp_algebraMap⟩
  have key (o : Spec (.of k⟦X⟧)) (ho : o = closedPoint k⟦X⟧) (h : γ o = x) :
      X.presheaf.stalkSpecializes (specializes_of_eq h) ≫ γ.stalkMap o =
        f ≫ _root_.AlgebraicGeometry.StructureSheaf.toStalk (CommRingCat.of k⟦X⟧) o := by
    subst ho
    rw [← stalkClosedPointIso_inv]
    -- `h₂` is this equation by definition: `Scheme.stalkClosedPointTo γ` is the stalk map of `γ`
    -- followed by `stalkClosedPointIso`, and `stalkCongr` consists of the two specialization maps.
    exact (Iso.inv_comp_eq (X.presheaf.stalkCongr (.of_eq h))).mpr
      (((Iso.eq_comp_inv _).mpr h₂).trans (Category.assoc ..))
  have h : γ (formalDiscOrigin k) = x := by
    rw [formalDiscOrigin_eq_closedPoint]
    exact h₁
  refine ⟨γ, hγ, h, AlgHom.ext fun a ↦ (formalDiscStalkEquiv k).symm.injective ?_⟩
  have key' := congr($(key _ (formalDiscOrigin_eq_closedPoint k) h) a)
  rw [CommRingCat.comp_apply f] at key'
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    formalDiscStalkEquiv_symm_apply, ← AlgHom.coe_toRingHom, γ.toRingHom_stalkAlgHom k h]
  -- `f a` is `φ a`, by definition of the local abbreviation `f`.
  exact key'

/-- A tangent vector is the derivative of a formal curve through `x` exactly when it is the
derivative of a `k`-algebra homomorphism `𝒪_{X,x} → k⟦X⟧`. -/
theorem mem_formalCurveDerivatives_iff {v : Module.Dual k (ZariskiCotangentSpace X x)} :
    v ∈ formalCurveDerivatives k X x ↔
      ∃ φ : X.presheaf.stalk x →ₐ[k] k⟦X⟧, φ.curveDerivative = v := by
  rw [mem_formalCurveDerivatives_iff_exists_tangentMap]
  constructor
  · rintro ⟨γ, _, h, rfl⟩
    exact ⟨_, (tangentMap_formalDiscTangentVector γ h).symm⟩
  · rintro ⟨φ, rfl⟩
    obtain ⟨γ, hγ, h, rfl⟩ := exists_formalCurve_stalkAlgHom_eq φ
    exact ⟨γ, hγ, h, tangentMap_formalDiscTangentVector γ h⟩

/-! ### Functoriality -/

section Functoriality

variable {Y : Scheme.{u}} [Y.Over (Spec (.of k))] {y : Y}

/-- The tangent map of a morphism over `Spec k` takes derivatives of formal curves to derivatives
of formal curves. -/
theorem tangentMap_mem_formalCurveDerivatives (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
    (h : f x = y) {v : Module.Dual k (ZariskiCotangentSpace X x)}
    (hv : v ∈ formalCurveDerivatives k X x) :
    f.tangentMap k h v ∈ formalCurveDerivatives k Y y := by
  obtain ⟨γ, _, hγ, rfl⟩ := mem_formalCurveDerivatives_iff_exists_tangentMap.mp hv
  have hγf : (γ ≫ f) (formalDiscOrigin k) = y := by rw [Scheme.Hom.comp_apply, hγ, h]
  rw [← LinearMap.comp_apply, ← Scheme.Hom.tangentMap_comp k γ f hγ h hγf]
  exact tangentMap_formalDiscTangentVector_mem_formalCurveDerivatives _ _

/-- The tangent map of a morphism over `Spec k` takes the curve span into the curve span. -/
theorem map_formalCurveSpan_le (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (h : f x = y) :
    (formalCurveSpan k X x).map (f.tangentMap k h) ≤ formalCurveSpan k Y y := by
  rw [formalCurveSpan_def, Submodule.map_span_le]
  exact fun v hv ↦ formalCurveDerivatives_subset_formalCurveSpan
    (tangentMap_mem_formalCurveDerivatives f h hv)

/-- Where the stalk map of `f` is an isomorphism, for instance for an isomorphism or an open
immersion, the tangent map of `f` identifies the derivatives of formal curves. -/
theorem image_formalCurveDerivatives (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (h : f x = y)
    [IsIso (f.stalkMap x)] :
    f.tangentMap k h '' formalCurveDerivatives k X x = formalCurveDerivatives k Y y := by
  refine Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun v ↦ tangentMap_mem_formalCurveDerivatives f h) fun w hw ↦ ?_
  obtain ⟨φ, rfl⟩ := mem_formalCurveDerivatives_iff.mp hw
  let e := AlgEquiv.ofBijective _ (f.stalkAlgHom_bijective k h)
  refine ⟨_, mem_formalCurveDerivatives_iff.mpr ⟨φ.comp e.symm.toAlgHom, rfl⟩, ?_⟩
  rw [Scheme.Hom.tangentMap_eq_dualMap, ← AlgHom.curveDerivative_comp]
  congr 1
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  exact congrArg φ (e.symm_apply_apply a)

/-- Where the stalk map of `f` is an isomorphism, for instance for an isomorphism or an open
immersion, the tangent map of `f` identifies the curve spans. -/
theorem map_formalCurveSpan (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (h : f x = y)
    [IsIso (f.stalkMap x)] :
    (formalCurveSpan k X x).map (f.tangentMap k h) = formalCurveSpan k Y y := by
  rw [formalCurveSpan_def, Submodule.map_span, image_formalCurveDerivatives, formalCurveSpan_def]

end Functoriality

/-! ### Nilpotent and smooth points -/

/-- Vectors in the curve span kill the classes of nilpotent germs, because `k⟦X⟧` is reduced. -/
theorem apply_toCotangent_eq_zero_of_mem_formalCurveSpan_of_isNilpotent
    {v : Module.Dual k (ZariskiCotangentSpace X x)} (hv : v ∈ formalCurveSpan k X x)
    {a : maximalIdeal (X.presheaf.stalk x)} (ha : IsNilpotent (a : X.presheaf.stalk x)) :
    v (Ideal.toCotangent _ a) = 0 := by
  rw [formalCurveSpan_def] at hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨φ, rfl⟩ := mem_formalCurveDerivatives_iff.mp hw
    exact φ.curveDerivative_toCotangent_eq_zero_of_isNilpotent ha
  | zero => exact LinearMap.zero_apply _
  | add w₁ w₂ _ _ h₁ h₂ => rw [LinearMap.add_apply, h₁, h₂, add_zero]
  | smul c w _ h => rw [LinearMap.smul_apply, h, smul_zero]

/-- At a point whose maximal ideal consists of nilpotent germs, such as the point of a fat point,
the curve span is zero, whatever the tangent space is. -/
theorem formalCurveSpan_eq_bot
    (h : ∀ a ∈ maximalIdeal (X.presheaf.stalk x), IsNilpotent a) :
    formalCurveSpan k X x = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ LinearMap.ext fun w ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ w
  exact apply_toCotangent_eq_zero_of_mem_formalCurveSpan_of_isNilpotent hv (h a a.property)

/-- At a `k`-rational point whose local ring is formally smooth over `k`, every tangent vector is
the derivative of a single formal curve. -/
theorem formalCurveDerivatives_eq_univ [Algebra.FormallySmooth k (X.presheaf.stalk x)]
    (hx : Function.Surjective (algebraMap k (X.residueField x))) :
    formalCurveDerivatives k X x = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ mem_formalCurveDerivatives_iff.mpr <|
    Algebra.FormallySmooth.exists_curveDerivative_eq hx v

/-- At a `k`-rational point whose local ring is formally smooth over `k`, the curve span is the
whole tangent space. -/
theorem formalCurveSpan_eq_top [Algebra.FormallySmooth k (X.presheaf.stalk x)]
    (hx : Function.Surjective (algebraMap k (X.residueField x))) :
    formalCurveSpan k X x = ⊤ := by
  rw [formalCurveSpan_def, formalCurveDerivatives_eq_univ hx, Submodule.span_univ]

/-- **Smooth rational points are curve-spanned.** At a `k`-rational point of the smooth locus of a
scheme locally of finite type over `k`, the curve span is the whole tangent space. -/
theorem formalCurveSpan_eq_top_of_mem_smoothLocus
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (hs : x ∈ (X ↘ Spec (.of k)).smoothLocus)
    (hx : Function.Surjective (algebraMap k (X.residueField x))) :
    formalCurveSpan k X x = ⊤ :=
  have := (Scheme.mem_smoothLocus_iff_formallySmooth_stalk x).mp hs
  formalCurveSpan_eq_top hx

end TauCeti.AlgebraicGeometry
