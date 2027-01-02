/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Coordinates
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.AffineSpace
public import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.OverComplex
public import TauCeti.Topology.Algebra.PointTopology.Scheme.SectionValue
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.Geometry.ComplexAnalyticSpace.Noetherian
import TauCeti.Geometry.ComplexAnalyticSpace.SchemeAnalytification.Completion
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-!
# Étale coordinates and analytification

Étale coordinates `z₁, …, zₙ` on an open subscheme `U` of a scheme `X` over `ℂ` are an étale
morphism `U ⟶ 𝔸ⁿ` (`TauCeti.LocallyOfFiniteTypeComplexScheme.coordinateHom`). Composing its
analytification with the coordinates of `(𝔸ⁿ)^an` gives a morphism `U^an ⟶ ℂⁿ`, which on complex
points is given by the values of the `zᵢ`. This determines the local rings of `U^an`: a morphism
from a complex manifold to `U^an` is bijective on stalks as soon as the values of the `zᵢ` along it
are a local diffeomorphism
(`TauCeti.complexSchemeAnalytification.stalkMap_bijective_of_isEtaleCoordinates`).

The stalk map of an unramified morphism need not be known to be surjective. It is enough that the
maximal ideal of its source generates that of its target, by Nakayama's lemma
(`TauCeti.complexSchemeAnalytification.stalkMap_bijective_of_comp_coordinates`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, §1.
* J.-P. Serre, *Géométrie algébrique et géométrie analytique*, §2.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite IsLocalRing
open TauCeti.SchemePointTopology
open scoped Manifold ContDiff

universe u

/-! ### Morphisms to affine space given by functions -/

namespace TauCeti.LocallyOfFiniteTypeComplexScheme

section CoordinateMap

variable {n : ℕ} {Y : Scheme.{0}} (g : Y ⟶ Spec (.of ℂ)) (z : Fin n → Γ(Y, ⊤))

/-- Polynomials modulo the zero ideal, as polynomials in lifted variables. -/
private def polyEquiv (n : ℕ) :
    ULift.{0} (MvPolynomial (Fin n) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin n) ℂ))) ≃+*
      MvPolynomial (ULift.{0} (Fin n)) ℂ :=
  ULift.ringEquiv.trans ((RingEquiv.quotientBot _).trans
    (MvPolynomial.renameEquiv ℂ Equiv.ulift.symm).toRingEquiv)

/-- The morphism from a scheme `Y` over `Spec ℂ` to affine space `Spec (ℂ[X₁, …, Xₙ] / 0)` given by
`n` global functions on `Y`. -/
def coordinateMap :
    Y ⟶ Spec (.of (ULift.{0} (MvPolynomial (Fin n) ℂ ⧸ (⊥ : Ideal (MvPolynomial (Fin n) ℂ))))) :=
  AffineSpace.homOfVector g (fun i : ULift.{0} (Fin n) ↦ z i.down) ≫
    (AffineSpace.SpecIso (ULift.{0} (Fin n)) (.of ℂ)).hom ≫
      Spec.map (CommRingCat.ofHom (polyEquiv n).toRingHom)

/-- The morphism given by functions is a morphism over `Spec (ULift ℂ)`. -/
theorem coordinateMap_over :
    coordinateMap g z ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸
      (⊥ : Ideal (MvPolynomial (Fin n) ℂ)))).ulift) = uliftStructureMap g := by
  have h₁ : Spec.map (CommRingCat.ofHom (polyEquiv n).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸
        (⊥ : Ideal (MvPolynomial (Fin n) ℂ)))).ulift) =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ specULiftIso.hom := by
    rw [specULiftIso_hom, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_)
    exact MvPolynomial.rename_C (Equiv.ulift.symm : Fin n ≃ ULift.{0} (Fin n)) c.down
  have h₂ := AffineSpace.SpecIso_inv_over (n := ULift.{0} (Fin n)) (.of ℂ)
  rw [Iso.inv_comp_eq] at h₂
  rw [coordinateMap, Category.assoc, Category.assoc, h₁,
    ← Category.assoc (AffineSpace.SpecIso _ _).hom, ← h₂, AffineSpace.homOfVector_over_assoc,
    uliftStructureMap]

/-- The morphism given by functions `z` pulls the `i`-th coordinate back to `z i`. -/
theorem coordinateMap_app_X (i : Fin n) :
    (coordinateMap g z).appTop ((Scheme.ΓSpecIso _).inv
      (ULift.up (Ideal.Quotient.mk ⊥ (MvPolynomial.X i)))) = z i := by
  have h₁ : (Spec.map (CommRingCat.ofHom (polyEquiv n).toRingHom)).appTop ((Scheme.ΓSpecIso _).inv
      (ULift.up (Ideal.Quotient.mk ⊥ (MvPolynomial.X i)))) =
      (Scheme.ΓSpecIso _).inv (MvPolynomial.X (ULift.up i)) := by
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    exact congrArg _ (MvPolynomial.rename_X (Equiv.ulift.symm : Fin n ≃ ULift.{0} (Fin n)) i)
  rw [coordinateMap, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, h₁, AffineSpace.SpecIso_hom_appTop, CommRingCat.comp_apply,
    Iso.inv_hom_id_apply]
  simp

/-- The composite of a complex point `y` with the morphism given by functions `z` corresponds to the
evaluation of polynomials at the values of `z` at `y`. -/
private theorem preimage_comp_coordinateMap (y : Points (R := ℂ) g) (p : MvPolynomial (Fin n) ℂ) :
    (Spec.preimage (y.val ≫ coordinateMap g z)).hom (ULift.up (Ideal.Quotient.mk ⊥ p)) =
      MvPolynomial.eval (fun i ↦ y.val.sectionValue (z i)) p := by
  let φ : MvPolynomial (Fin n) ℂ →+* ℂ := (Spec.preimage (y.val ≫ coordinateMap g z)).hom.comp
    (ULift.ringEquiv.symm.toRingHom.comp (Ideal.Quotient.mk ⊥))
  have h : φ = MvPolynomial.eval (fun i ↦ y.val.sectionValue (z i)) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · rw [MvPolynomial.eval_C]
      have h₁ : Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸
          (⊥ : Ideal (MvPolynomial (Fin n) ℂ)))).ulift ≫
            Spec.preimage (y.val ≫ coordinateMap g z)) =
          Spec.map (CommRingCat.ofHom (ULift.ringEquiv (R := ℂ)).toRingHom) := by
        rw [Spec.map_comp, Spec.map_preimage, Category.assoc, coordinateMap_over, uliftStructureMap,
          ← Category.assoc, y.property, Spec.algebraMap_self, Category.id_comp, specULiftIso_hom]
      exact ConcreteCategory.congr_hom (Spec.map_injective h₁) (ULift.up c)
    · rw [MvPolynomial.eval_X]
      refine (Scheme.Hom.sectionValue_app_ΓSpecIso_inv y.val (coordinateMap g z) _).symm.trans ?_
      exact congrArg y.val.sectionValue (coordinateMap_app_X g z i)
  exact congrArg (· p) (congrArg DFunLike.coe h)

/-- A polynomial `p` vanishes at the image of a complex point `y` under the morphism given by
functions `z` exactly when `p` vanishes at the values of `z` at `y`. -/
theorem coordinateMap_mem_basicOpen_iff (y : Points (R := ℂ) g) (p : MvPolynomial (Fin n) ℂ) :
    coordinateMap g z (y.val (closedPoint ℂ)) ∈
        PrimeSpectrum.basicOpen
          (ULift.up (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) p)) ↔
      MvPolynomial.eval (fun i ↦ y.val.sectionValue (z i)) p ≠ 0 := by
  rw [← preimage_comp_coordinateMap g z y p]
  have h₁ : coordinateMap g z (y.val (closedPoint ℂ)) =
      Spec.map (Spec.preimage (y.val ≫ coordinateMap g z)) (closedPoint ℂ) := by
    rw [Spec.map_preimage]; exact (Scheme.Hom.comp_apply _ _ _).symm
  rw [h₁]
  refine (not_congr ?_ : _ ↔ ¬ _)
  refine (Ideal.mem_comap (f := (Spec.preimage (y.val ≫ coordinateMap g z)).hom)
    (K := (closedPoint ℂ).asIdeal)).trans ?_
  rw [show (closedPoint ℂ).asIdeal = ⊥ from maximalIdeal_eq_bot, Ideal.mem_bot]

end CoordinateMap

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) {n : ℕ}

/-- The morphism from the open subscheme `U` of `X` to affine space given by `n` functions on `U`,
as a morphism of complex schemes locally of finite type. -/
def coordinateHom [LocallyOfFiniteType f] (U : X.Opens) (z : Fin n → Γ(X, U)) :
    (ofHom f).restrict U ⟶ Ideal.specQuotient.{0} (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) :=
  ObjectProperty.homMk (Over.homMk (coordinateMap (U.ι ≫ f) fun i ↦ U.topIso.inv (z i))
    ((coordinateMap_over (U.ι ≫ f) _).trans (Category.assoc _ _ _)))

variable {f} in
/-- The morphism given by étale coordinates on `U` is étale. -/
theorem etale_coordinateHom [LocallyOfFinitePresentation f] {U : X.Opens}
    {z : Fin n → Γ(X, U)} (hz : f.IsEtaleCoordinates U fun i : ULift.{0} (Fin n) ↦ z i.down) :
    Etale (coordinateHom f U z).hom.left := by
  let φ := AffineSpace.homOfVector (U.ι ≫ f) fun i : ULift.{0} (Fin n) ↦ U.topIso.inv (z i.down)
  have : AlgebraicGeometry.FormallyEtale φ := (Scheme.Hom.isEtaleCoordinates_iff f U _).1 hz
  have : LocallyOfFinitePresentation (φ ≫ 𝔸(ULift.{0} (Fin n); Spec (.of ℂ)) ↘ Spec (.of ℂ)) := by
    rw [AffineSpace.homOfVector_over]
    infer_instance
  have := locallyOfFinitePresentation_of_comp φ (𝔸(ULift.{0} (Fin n); Spec (.of ℂ)) ↘ Spec (.of ℂ))
  have := TauCeti.AlgebraicGeometry.etale_of_formallyEtale φ
  have : IsIso (CommRingCat.ofHom (polyEquiv n).toRingHom) :=
    inferInstanceAs (IsIso (polyEquiv n).toCommRingCatIso.hom)
  exact (inferInstance : Etale (φ ≫ (AffineSpace.SpecIso (ULift.{0} (Fin n)) (.of ℂ)).hom ≫
    Spec.map (CommRingCat.ofHom (polyEquiv n).toRingHom)))

/-- A complex point of `X` in the open subscheme `U` is a complex point of `U`, at which sections
over `U` have the same values. -/
private theorem exists_point_restrict {U : X.Opens} {q : Points (R := ℂ) f}
    (hq : q.val (closedPoint ℂ) ∈ U) :
    ∃ y : Points (R := ℂ) (U.ι ≫ f), U.ι (y.val (closedPoint ℂ)) = q.val (closedPoint ℂ) ∧
      ∀ s : Γ(X, U), y.val.sectionValue (U.topIso.inv s) = q.val.sectionValue s := by
  obtain ⟨w, hw, -⟩ := q.val.existsUnique_comp_ι_eq_of_preimage_eq_top
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hq)
  refine ⟨⟨w, by rw [← Category.assoc, hw]; exact q.property⟩, ?_, fun s ↦ ?_⟩
  · exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun k : Spec (.of ℂ) ⟶ X ↦ k (closedPoint ℂ)) hw)
  · refine Eq.trans ?_ (congrArg (fun k : Spec (.of ℂ) ⟶ X ↦ k.sectionValue s) hw)
    rw [Scheme.Hom.sectionValue_comp_ι, Scheme.Hom.sectionValue_top]

end TauCeti.LocallyOfFiniteTypeComplexScheme

/-! ### Stalk maps in étale coordinates -/

namespace TauCeti.complexSchemeAnalytification

open ComplexAnalyticSpace LocallyOfFiniteTypeComplexScheme

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  [I.Boundaryless] [FiniteDimensional ℂ E] [IsManifold I ω N]
  {n : ℕ} {W : LocallyOfFiniteTypeComplexScheme.{u}}
  (e : W ⟶ Ideal.specQuotient.{u} (⊥ : Ideal (MvPolynomial (Fin n) ℂ)))
  [FormallyUnramified e.hom.left]

/-- **The criterion for an isomorphism on stalks.** Let `e : W ⟶ 𝔸ⁿ` be formally unramified and
`g : N ⟶ W^an` a morphism from a complex manifold. If the coordinates of `e^an ∘ g`
are a local diffeomorphism at `m`, then the stalk map of `g` at `m` is bijective: composed with that
of `e^an` it is bijective, and that of `e^an` generates the maximal ideal. -/
theorem stalkMap_bijective_of_comp_coordinates
    (g : ofManifold.{u} I N ⟶ complexSchemeAnalytification.obj W) {m : N} {ζ : N → (Fin n → ℂ)}
    (hζ : ContMDiff I 𝓘(ℂ, Fin n → ℂ) ω ζ)
    (h : g ≫ complexSchemeAnalytification.map e ≫ affineSpaceCoordinates n = ofManifoldMap ζ hζ)
    (hloc : IsLocalDiffeomorphAt I 𝓘(ℂ, Fin n → ℂ) ω ζ m) :
    Function.Bijective (g.hom.left.stalkMap (ULift.up m)).hom := by
  let G := (complexSchemeAnalytification.map e ≫ affineSpaceCoordinates n).hom.left
  have h₁ : g.hom.left ≫ G = (ofManifoldMap ζ hζ).hom.left := congrArg (fun k ↦ k.hom.left) h
  have hb : Function.Bijective ((g.hom.left.stalkMap (ULift.up m)).hom.comp
      (G.stalkMap (g.hom.left.base (ULift.up m))).hom) := by
    refine (congrArg Function.Bijective
      (funext (LocallyRingedSpace.stalkMap_comp_apply g.hom.left G (ULift.up m)))).mp ?_
    rw [h₁]
    exact stalkMap_ofManifoldMap_bijective hζ hloc
  have hG : (maximalIdeal ((ofManifold.{u} 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)).obj.left.presheaf.stalk
      (G.base (g.hom.left.base (ULift.up m))))).map
        (G.stalkMap (g.hom.left.base (ULift.up m))).hom = maximalIdeal _ :=
    LocallyRingedSpace.map_maximalIdeal_stalkMap_comp_eq (map_maximalIdeal_stalkMap_map _ e) <|
      map_maximalIdeal_of_surjective _ ((ConcreteCategory.isIso_iff_bijective _).mp
        (LocallyRingedSpace.IsOpenImmersion.stalk_iso _ _)).surjective
  have : IsLocalRing ((ofManifold.{u} I N).obj.left.presheaf.stalk (ULift.up m)) :=
    (ofManifold.{u} I N).obj.left.isLocalRing (ULift.up m)
  exact RingHom.bijective_of_bijective_comp_of_ker_le_map hb (I := maximalIdeal _)
    (hG.trans_le (ringJacobson_eq_maximalIdeal _).ge)
    ((le_maximalIdeal (RingHom.ker_ne_top _)).trans hG.ge) (IsNoetherian.noetherian _)

/-- **Étale coordinates detect isomorphisms on stalks.** Let `z` be étale coordinates on an open
subscheme `U` of a scheme `X` over `ℂ`, and `g : N ⟶ U^an` a morphism from a complex manifold,
given on points by `x : N → X(ℂ)`. If the values of `z` along `x` are a local diffeomorphism
`N → ℂⁿ`, then the stalk maps of `g` are bijective. -/
theorem stalkMap_bijective_of_isEtaleCoordinates {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)}
    [LocallyOfFinitePresentation f] {U : X.Opens} {z : Fin n → Γ(X, U)}
    (hz : f.IsEtaleCoordinates U fun i : ULift.{0} (Fin n) ↦ z i.down)
    (g : ofManifold.{0} I N ⟶ complexSchemeAnalytification.obj ((ofHom f).restrict U))
    {x : N → Points (R := ℂ) f} (hg : ∀ m, U.ι ((comparison ((ofHom f).restrict U)).left.base
      (g.hom.left.base (ULift.up m))) = (x m).val (closedPoint ℂ))
    (hx : IsLocalDiffeomorph I 𝓘(ℂ, Fin n → ℂ) ω fun m i ↦ (x m).val.sectionValue (z i)) (m : N) :
    Function.Bijective (g.hom.left.stalkMap (ULift.up m)).hom := by
  have := etale_coordinateHom hz
  refine stalkMap_bijective_of_comp_coordinates (coordinateHom f U z) g hx.contMDiff
    (ObjectProperty.hom_ext _ (holomorphicStructureSheaf.hom_ext_of_base_eq ?_)) (hx m)
  ext ⟨m⟩ : 1
  obtain ⟨y, hy, hyz⟩ := exists_point_restrict f (U := U) (q := x m) (hg m ▸ Subtype.property _)
  refine (affineSpaceCoordinates_base_eq fun P hP ↦ ?_).trans
    (ofManifoldMap_hom_left_base_apply _ hx.contMDiff m).symm
  have h₁ := comparison_base_map_base (coordinateHom f U z) (g.hom.left.base (ULift.up m))
  rw [U.ι.injective ((hg m).trans hy.symm)] at h₁
  have h₂ := (coordinateMap_mem_basicOpen_iff (U.ι ≫ f) (fun i ↦ U.topIso.inv (z i)) y P).mp
    (h₁ ▸ hP)
  simp only [hyz] at h₂
  exact h₂

end TauCeti.complexSchemeAnalytification
