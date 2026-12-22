/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ComplexAnalyticSpace.Point
public import TauCeti.Geometry.ComplexAnalyticSpace.Affine.Scheme
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

import TauCeti.Topology.Algebra.PointTopology.Scheme.SectionValue
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.FieldTheory.IsAlgClosed.ULift
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex analytic spaces over a scheme and its complex points

Let `X` be a scheme over `Spec ℂ` and `φ : A ⟶ X` a morphism, over `Spec ℂ`, from a complex
analytic space to `X` seen as a locally ringed space. Every point `a` of `A` is the image of a
unique morphism from `Spec ℂ` (`TauCeti.ComplexAnalyticSpace.pointHomEquiv`), so `φ` sends `a` to a
complex point of `X`, that is a section of `X ⟶ Spec ℂ`. The resulting map `A → X(ℂ)`,
`TauCeti.ComplexAnalyticSpace.complexPoint φ`, is continuous for the classical topology on `X(ℂ)`,
which is `TauCeti.SchemePointTopology.topology`: on an affine open subset, a regular function pulls
back to an analytic one, whose values vary continuously.

An analytification of `X` is a complex analytic space `B` with a morphism `φ : B ⟶ X` through which
every morphism from a complex analytic space to `X` factors uniquely. This universal property is
the hypothesis of the results below; it is written as bijectivity of composition with `φ`. It says
that `B` represents `A ↦ Hom_ℂ(A, X)`
(`TauCeti.ComplexAnalyticSpace.bijective_comp_homEquiv_of_representableBy`). Testing it on `Spec ℂ`
shows that `B → X(ℂ)` is bijective. If `X` is locally of finite type over `ℂ`, it is a
homeomorphism. For the continuity of the inverse, cover `X` by open subschemes `Spec (ℂ[X] ⧸ I)`.
The affine analytic model of `I`, whose points are known to be those of `Spec (ℂ[X] ⧸ I)` with the
classical topology (`Ideal.toComplexAnalyticSpacePointHomeomorph`), maps to `B` by the universal
property, and this map is the inverse over the chart.

## Main definitions

* `TauCeti.ComplexAnalyticSpace.complexPoint φ`: the map from the points of `A` to the complex
  points of `X` induced by `φ : A ⟶ X`.
* `TauCeti.ComplexAnalyticSpace.complexPointHomeomorph`: the homeomorphism from an analytification
  of `X` to `X(ℂ)`.

## Main results

* `TauCeti.ComplexAnalyticSpace.continuous_complexPoint`: `complexPoint φ` is continuous.
* `TauCeti.ComplexAnalyticSpace.complexPoint_bijective`: the points of an analytification are the
  complex points.
* `TauCeti.ComplexAnalyticSpace.isHomeomorph_complexPoint`: for `X` locally of finite type, this
  bijection is a homeomorphism.
* `TauCeti.ComplexAnalyticSpace.base_injective_of_bijective_comp`: `φ` is injective on points.
* `TauCeti.ComplexAnalyticSpace.range_base_eq_closedPoints`: for `X` locally of finite type, the
  image of `φ` is the set of closed points of `X`.
* `TauCeti.ComplexAnalyticSpace.t2Space_of_isSeparated`: the analytification of a separated scheme
  is Hausdorff.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Exposé XII, Theorem and
  Definition 1.1.
-/

public noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Topology
open AlgebraicGeometry.LocallyRingedSpace TauCeti.SchemePointTopology
open scoped Manifold ContDiff TauCeti.PointTopology TauCeti.SchemePointTopology

namespace TauCeti.ComplexAnalyticSpace

variable {X Y : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (ULift.{u} ℂ))}
  {g : Y ⟶ Spec (CommRingCat.of (ULift.{u} ℂ))}

private theorem specAlgebraMap_self :
    Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} ℂ) = 𝟙 (Spec (CommRingCat.of (ULift.{u} ℂ))) := by
  rw [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- A complex point of `X`, as a morphism over `Spec ℂ` from the analytic space `Spec ℂ`. -/
private def pointHom (x : Points (R := ULift.{u} ℂ) f) :
    point.{u}.obj ⟶ Over.mk f.toLRSHom :=
  Over.homMk x.val.toLRSHom
    (congrArg Scheme.Hom.toLRSHom (x.property.trans specAlgebraMap_self))

/-- The complex points of a scheme are determined by their images. -/
private theorem points_ext {x y : Points (R := ULift.{u} ℂ) f}
    (hxy : x.val (IsLocalRing.closedPoint (ULift.{u} ℂ)) =
      y.val (IsLocalRing.closedPoint (ULift.{u} ℂ))) : x = y := by
  refine Subtype.ext (Scheme.Hom.ext' (congrArg CommaMorphism.left
    (over_hom_ext_of_base_eq (p := pointHom x) (q := pointHom y) ?_)))
  ext z
  obtain rfl : z = IsLocalRing.closedPoint (ULift.{u} ℂ) :=
    Subsingleton.elim (α := PrimeSpectrum (ULift.{u} ℂ)) _ _
  exact hxy

/-! ### Values of regular functions -/

private theorem constantGerm_eq_germ (x : X) (c : ULift.{u} ℂ) :
    constantGerm (Over.mk f.toLRSHom) x c =
      X.presheaf.germ (f ⁻¹ᵁ ⊤) x trivial
        (f.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv c)) :=
  (constantGerm_apply _ _ _).trans (LocallyRingedSpace.stalkMap_toStalk_apply f.toLRSHom x c)

/-- The value of `s` at a complex point is the constant from which its germ differs by a
non-unit. -/
private theorem sectionValue_eq_of_not_isUnit (x : Points (R := ULift.{u} ℂ) f) {y : X}
    (hy : x.val (IsLocalRing.closedPoint (ULift.{u} ℂ)) = y) {U : X.Opens} (hU : y ∈ U)
    (s : Γ(X, U)) (c : ULift.{u} ℂ)
    (h : ¬ IsUnit (X.presheaf.germ U y hU s -
      (show X.presheaf.stalk y from constantGerm (Over.mk f.toLRSHom) y c))) :
    x.val.sectionValue s = c := by
  subst hy
  by_contra hne
  refine h ((isUnit_map_iff (Scheme.stalkClosedPointTo x.val).hom _).mp ?_)
  have h1 := Scheme.Hom.sectionValue_of_apply_closedPoint_mem x.val hU s
  have h2 := (Scheme.Hom.sectionValue_of_apply_closedPoint_mem x.val (U := f ⁻¹ᵁ ⊤) trivial
    (f.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℂ))).inv c))).symm.trans
    (x.sectionValue_app_top_ΓSpecIso_inv c)
  rw [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
  rw [map_sub, constantGerm_eq_germ]
  exact (sub_ne_zero.mpr fun h3 ↦ hne (h1.trans (h3.trans h2))).isUnit

section LocalModel

variable {n : ℕ} {U' : Opens (Fin n → ℂ)}
  {J : Ideal ((holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) U').presheaf.obj (op ⊤))}

/-- Along a morphism from a local model, the values of a regular function are continuous. -/
private theorem continuousAt_sectionValue_toOver
    (ψ : closedAnalyticSubspace.toOver.{u} J ⟶ Over.mk f.toLRSHom)
    (x : (closedAnalyticSubspace.toOver.{u} J).left → Points (R := ULift.{u} ℂ) f)
    (hx : ∀ w, (x w).val (IsLocalRing.closedPoint (ULift.{u} ℂ)) = ψ.left.base w)
    (z : (closedAnalyticSubspace.toOver.{u} J).left) {U : X.Opens} (hz : ψ.left.base z ∈ U)
    (s : Γ(X, U)) : ContinuousAt (fun w ↦ (x w).val.sectionValue s) z := by
  let W : Opens (closedAnalyticSubspace.toOver.{u} J).left := (Opens.map ψ.left.base).obj U
  let t : (closedAnalyticSubspace.toOver.{u} J).left.presheaf.obj (op W) :=
    ψ.left.c.app (op U) s
  -- Near `z`, the pullback of `s` is the class of a holomorphic function `h`.
  obtain ⟨V, hzV, i, O, hO, h, hh⟩ :=
    TopCat.Presheaf.quotientIdealSheaf.isLocallyRestriction_pred_iff.mp
      (TopCat.Presheaf.quotientIdealSheaf.mem_sectionsSubring_iff.mp
        (TopCat.Presheaf.quotientIdealSheaf.sectionsEquiv _ J
          (closedAnalyticSubspace.zeroLocus J)
          ((closedAnalyticSubspace J).uliftOpensEquiv.{u}.functor.obj W) t.down).property)
      ⟨z.down, hz⟩
  have hval (w : V) : (x (ULift.up w.val)).val.sectionValue s = ULift.up (h ⟨w.val.val, hO w⟩) := by
    have hwU : ψ.left.base (ULift.up w.val) ∈ U := i.le w.property
    refine sectionValue_eq_of_not_isUnit (x _) (hx _) hwU s _ fun hu ↦ ?_
    have hu' := hu.map (ψ.left.stalkMap (ULift.up w.val)).hom
    rw [map_sub] at hu'
    have ht : ψ.left.stalkMap (ULift.up w.val) (X.presheaf.germ U _ hwU s) =
        (closedAnalyticSubspace.toOver.{u} J).left.presheaf.germ W (ULift.up w.val) hwU t :=
      LocallyRingedSpace.stalkMap_germ_apply ψ.left U _ hwU s
    have hc := stalkMap_constantGerm ψ (ULift.up w.val) (ULift.up (h ⟨w.val.val, hO w⟩))
    refine (closedAnalyticSubspace.isUnit_sub_constantGerm_iff
      ((closedAnalyticSubspace.toOverStalkEquiv_germ (z := w.val) hwU t).trans (hh w)) _).mp
      ((congrArg₂ (fun a b ↦ a - b) ht hc) ▸ hu') ?_
    exact holomorphicStructureSheaf.eval_germ _ _ O _ (hO w) h
  let V' : Set (ULift.{u} (closedAnalyticSubspace.zeroLocus J)) := {w | w.down ∈ V}
  have hV' : ContinuousOn (fun w : ULift.{u} (closedAnalyticSubspace.zeroLocus J) ↦
      (x w).val.sectionValue s) V' := by
    refine continuousOn_iff_continuous_domRestrict.mpr (Continuous.congr (f := fun w : V' ↦
      ULift.up (h ⟨w.val.down.val, hO ⟨w.val.down, w.property⟩⟩)) ?_
      fun w ↦ (hval ⟨w.val.down, w.property⟩).symm)
    exact continuous_uliftUp.comp ((holomorphicStructureSheaf.contMDiff h).continuous.comp
      ((continuous_subtypeVal.comp
        (continuous_uliftDown.comp continuous_subtypeVal)).subtype_mk _))
  exact hV'.continuousAt ((V.isOpen.preimage continuous_uliftDown).mem_nhds hzV)

end LocalModel

/-! ### The complex point of a point of an analytic space -/

variable {A B : ComplexAnalyticSpace.{u}}

/-- The complex point of `X` over which a point `a` of a complex analytic space lies, along a
morphism `φ` over `Spec ℂ`: the composite of `φ` with the morphism from `Spec ℂ` with image `a`. -/
def complexPoint (φ : A.obj ⟶ Over.mk f.toLRSHom) (a : A.obj.left) :
    Points (R := ULift.{u} ℂ) f :=
  ⟨⟨((A.pointHomEquiv.symm a).hom ≫ φ).left⟩, by
    refine Scheme.Hom.ext' ((Over.w ((A.pointHomEquiv.symm a).hom ≫ φ)).trans ?_)
    rw [specAlgebraMap_self]
    rfl⟩

/-- The image of `complexPoint φ a` is the image of `a` under `φ`. -/
@[simp]
theorem complexPoint_val_closedPoint (φ : A.obj ⟶ Over.mk f.toLRSHom) (a : A.obj.left) :
    (complexPoint φ a).val (IsLocalRing.closedPoint (ULift.{u} ℂ)) = φ.left.base a :=
  congrArg φ.left.base (pointHomEquiv_symm_base a)

/-- The complex point of `a` along `l ≫ φ` is that of the image of `a` under `l` along `φ`. -/
theorem complexPoint_comp (l : A ⟶ B) (φ : B.obj ⟶ Over.mk f.toLRSHom) (a : A.obj.left) :
    complexPoint (l.hom ≫ φ) a = complexPoint φ (l.hom.left.base a) :=
  Subtype.ext <| Scheme.Hom.ext' <| congrArg CommaMorphism.left <|
    ((congrArg (fun p : point ⟶ B ↦ p.hom ≫ φ)
      (pointHomEquiv_symm_map l a)).trans (Category.assoc _ _ _)).symm

/-- Following `φ : A ⟶ X` by a morphism of schemes `j : X ⟶ Y` over `Spec ℂ` applies `j` to the
complex points. -/
theorem complexPoint_map (φ : A.obj ⟶ Over.mk f.toLRSHom) (j : X ⟶ Y) (hj : j ≫ g = f)
    (ψ : A.obj ⟶ Over.mk g.toLRSHom) (hψ : ψ.left = φ.left ≫ j.toLRSHom) (a : A.obj.left) :
    complexPoint ψ a = SchemePointTopology.map j hj (complexPoint φ a) := by
  refine Subtype.ext (Scheme.Hom.ext' ?_)
  rw [map_val, Scheme.Hom.comp_toLRSHom]
  exact (congrArg ((A.pointHomEquiv.symm a).hom.left ≫ ·) hψ).trans (Category.assoc _ _ _).symm

/-- **Continuity for the classical topology.** A morphism from a complex analytic space to a scheme
`X` over `Spec ℂ` induces a continuous map to the complex points of `X`. The scheme `X` is
arbitrary. -/
@[fun_prop]
theorem continuous_complexPoint (φ : A.obj ⟶ Over.mk f.toLRSHom) :
    Continuous (complexPoint φ) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ ?_
  obtain ⟨U, hU, haU, -⟩ := exists_isAffineOpen_mem_and_subset (x := φ.left.base a)
    (U := (⊤ : X.Opens)) trivial
  refine (continuousAt_iff_of_isAffineOpen hU
    ((complexPoint_val_closedPoint φ a).symm ▸ haU)).mpr fun s ↦ ?_
  obtain ⟨n, U', J, -, c, hc, ⟨z, rfl⟩⟩ :=
    (isComplexAnalyticSpace_iff_exists_isOpenImmersion A.obj).mp A.property a
  refine hc.base_open.continuousAt_iff.mp ?_
  exact continuousAt_sectionValue_toOver (c ≫ φ) (complexPoint φ ∘ c.left.base)
    (fun w ↦ complexPoint_val_closedPoint φ _) z haU s

section Analytification

variable (φ : B.obj ⟶ Over.mk f.toLRSHom)
  (hφ : ∀ A : ComplexAnalyticSpace.{u}, Function.Bijective fun l : A ⟶ B ↦ l.hom ≫ φ)

include hφ in
/-- **The points of the analytification are the complex points.** If composition with `φ` is
bijective on morphisms from complex analytic spaces, then every complex point of `X` lies under
exactly one point of `B`. -/
theorem complexPoint_bijective : Function.Bijective (complexPoint φ) := by
  refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · refine B.pointHomEquiv.symm.injective ((hφ _).injective (Over.OverMorphism.ext ?_))
    exact congrArg (fun x : Points (R := ULift.{u} ℂ) f ↦ x.val.toLRSHom) hab
  · obtain ⟨l, hl⟩ := (hφ _).surjective (pointHom x)
    refine ⟨B.pointHomEquiv l, Subtype.ext (Scheme.Hom.ext' ?_)⟩
    have : (B.pointHomEquiv.symm (B.pointHomEquiv l)).hom ≫ φ = pointHom x := by
      rw [Equiv.symm_apply_apply]
      exact hl
    exact congrArg CommaMorphism.left this

include hφ in
/-- The comparison of the analytification of a scheme with the scheme is injective on points. -/
theorem base_injective_of_bijective_comp : Function.Injective φ.left.base := fun a b hab ↦
  (complexPoint_bijective φ hφ).injective <| points_ext <| by
    rw [complexPoint_val_closedPoint, complexPoint_val_closedPoint, hab]

include hφ in
/-- The analytification of a separated scheme is Hausdorff. -/
theorem t2Space_of_isSeparated [IsSeparated f] : T2Space B.obj.left :=
  have := SchemePointTopology.t2Space_of_isSeparated (R := ULift.{u} ℂ) f
  .of_injective_continuous (complexPoint_bijective φ hφ).injective (continuous_complexPoint φ)

/-! ### Affine schemes -/

section Affine

variable {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))

attribute [local instance] ULift.algebra'

/-- The comparison of the affine analytic model of `I` with `Spec (ℂ[X] ⧸ I)`, with the structure
morphism of the target written through the algebra structure over `ULift ℂ`. -/
private def affineComparison : (I.toComplexAnalyticSpace.{u}).obj ⟶
    Over.mk (Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))).toLRSHom :=
  Over.homMk (I.toSpecQuotient).left (Over.w I.toSpecQuotient)

private theorem complexPoint_affineComparison (a : (I.toComplexAnalyticSpace.{u}).obj.left) :
    complexPoint (affineComparison I) a = I.toComplexAnalyticSpacePointHomeomorph a := by
  refine points_ext ?_
  rw [complexPoint_val_closedPoint, Ideal.toComplexAnalyticSpacePointHomeomorph_apply_val,
    Ideal.toComplexAnalyticSpacePointEquiv_apply_closedPoint]
  rfl

/-- A finitely generated algebra over `ULift ℂ` is the universe lift of a quotient of a polynomial
ring over `ℂ`. -/
private theorem exists_uliftMvPolynomialQuotient_algEquiv (A : Type u) [CommRing A]
    [Algebra (ULift.{u} ℂ) A] [Algebra.FiniteType (ULift.{u} ℂ) A] :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)),
      Nonempty (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I) ≃ₐ[ULift.{u} ℂ] A) := by
  obtain ⟨n, p, hp⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ULift.{u} ℂ)
    (S := A)).mp inferInstance
  let q : MvPolynomial (Fin n) ℂ →+* A :=
    p.toRingHom.comp (MvPolynomial.map ULift.ringEquiv.{0, u}.symm.toRingHom)
  have hq : Function.Surjective q := hp.comp
    (MvPolynomial.map_surjective _ ULift.ringEquiv.{0, u}.symm.surjective)
  have hC (c : ULift.{u} ℂ) : q (MvPolynomial.C c.down) = algebraMap (ULift.{u} ℂ) A c :=
    (congrArg p (MvPolynomial.map_C _ _)).trans (p.commutes c)
  exact ⟨n, RingHom.ker q, ⟨AlgEquiv.ofCommutes
    (ULift.ringEquiv.trans (RingHom.quotientKerEquivOfSurjective hq)) hC⟩⟩

/-- Continuity on the points of an affine chart may be tested after an isomorphism of coordinate
algebras. -/
private theorem continuous_comp_chartPoint_of_algEquiv {T : Type*} [TopologicalSpace T]
    (F : Points (R := ULift.{u} ℂ) f → T) {A C : Type u} [CommRing A] [CommRing C]
    [Algebra (ULift.{u} ℂ) A] [Algebra (ULift.{u} ℂ) C] (e : C ≃ₐ[ULift.{u} ℂ] A)
    (i : Spec (.of A) ⟶ X) (hi : i ≫ f = Spec.algebraMap (ULift.{u} ℂ) A) [IsOpenImmersion i]
    (hF : ∀ (j : Spec (.of C) ⟶ X) (hj : j ≫ f = Spec.algebraMap (ULift.{u} ℂ) C),
      IsOpenImmersion j → Continuous (F ∘ chartPoint f (.of _ C) j hj)) :
    Continuous (F ∘ chartPoint f (.of _ A) i hi) := by
  have hj : (Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ≫ i) ≫ f =
      Spec.algebraMap (ULift.{u} ℂ) C := by
    rw [Category.assoc, hi]
    exact Spec.map_algHom_comp_map_algebraMap e.symm.toAlgHom
  have : IsIso (Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map e.symm.toRingEquiv.toCommRingCatIso.hom))
  refine ((hF _ hj inferInstance).comp
    (PointTopology.continuous_comap (R := ULift.{u} ℂ) e.toAlgHom)).congr fun a ↦ ?_
  refine congrArg F ((chartPoint_spec_map_comp (R := ULift.{u} ℂ) (A := .of _ C) (C := .of _ A)
    f i hi e.symm.toAlgHom hj (a.comp e.toAlgHom)).trans (congrArg _ ?_))
  exact AlgHom.ext fun x ↦ congrArg a (e.apply_symm_apply x)

/-- Continuity for the classical topology of a scheme locally of finite type is tested on charts
by spectra of quotients of polynomial rings over `ℂ`. -/
private theorem continuous_of_forall_mvPolynomial_chart [LocallyOfFiniteType f] {T : Type*}
    [TopologicalSpace T] (F : Points (R := ULift.{u} ℂ) f → T)
    (hF : ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ))
      (j : Spec (.of (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))) ⟶ X)
      (hj : j ≫ f = Spec.algebraMap (ULift.{u} ℂ) (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))),
      IsOpenImmersion j →
        Continuous (F ∘ chartPoint f (.of _ (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))) j hj)) :
    Continuous F := by
  refine (continuous_iff f F).mpr fun A i hi _ ↦ ?_
  -- Present the coordinate ring of the chart as a quotient of a polynomial ring over `ℂ`.
  have : LocallyOfFiniteType (Spec.algebraMap (ULift.{u} ℂ) A) := hi ▸ inferInstance
  have : Algebra.FiniteType (ULift.{u} ℂ) A := LocallyOfFiniteType.Spec_algebraMap_iff.mp this
  obtain ⟨n, I, ⟨e⟩⟩ := exists_uliftMvPolynomialQuotient_algEquiv A
  exact continuous_comp_chartPoint_of_algEquiv F e i hi (hF n I)

variable [LocallyOfFiniteType f]

include hφ in
/-- **The analytification is the space of complex points.** If `X` is locally of finite type and
composition with `φ : B ⟶ X` is bijective on morphisms from complex analytic spaces, then `B` is
homeomorphic to `X(ℂ)` with its classical topology. -/
theorem isHomeomorph_complexPoint : IsHomeomorph (complexPoint φ) := by
  let E := Equiv.ofBijective _ (complexPoint_bijective φ hφ)
  suffices h : Continuous E.symm from
    (Homeomorph.mk E (continuous_complexPoint φ) h).isHomeomorph
  refine continuous_of_forall_mvPolynomial_chart _ fun n I j hj _ ↦ ?_
  let ψ : (I.toComplexAnalyticSpace.{u}).obj ⟶ Over.mk f.toLRSHom :=
    affineComparison I ≫ Over.homMk j.toLRSHom (congrArg Scheme.Hom.toLRSHom hj)
  obtain ⟨l, hl⟩ := (hφ _).surjective ψ
  let H := I.toComplexAnalyticSpacePointHomeomorph.{u}
  let α := SchemePointTopology.affineHomeomorph (k := ULift.{u} ℂ) (R := ULift.{u} ℂ)
    (ULift.{u} (MvPolynomial (Fin n) ℂ ⧸ I))
  -- On the chart `j`, the inverse is the lift `l` of the affine comparison.
  refine (l.hom.left.base.hom.continuous.comp (H.symm.continuous.comp α.continuous)).congr
    fun a ↦ (E.symm_apply_eq.mpr ?_).symm
  have h1 : complexPoint φ (l.hom.left.base (H.symm (α a))) = complexPoint ψ (H.symm (α a)) := by
    rw [← complexPoint_comp, ← hl]
  have h2 : complexPoint ψ (H.symm (α a)) = SchemePointTopology.map j hj (α a) := by
    rw [complexPoint_map (affineComparison I) j hj ψ rfl, complexPoint_affineComparison,
      Homeomorph.apply_symm_apply]
  refine Eq.trans ?_ (h1.trans h2).symm
  rw [chartPoint_eq_map_comp_homEquivAlgHom_symm]
  exact congrArg (SchemePointTopology.map j hj)
    (SchemePointTopology.affineHomeomorph_apply _ a).symm

end Affine

variable [LocallyOfFiniteType f]

/-- **The homeomorphism from the analytification to the space of complex points.** -/
def complexPointHomeomorph : B.obj.left ≃ₜ Points (R := ULift.{u} ℂ) f :=
  (isHomeomorph_complexPoint φ hφ).homeomorph _

/-- The homeomorphism is given by the complex points along `φ`. -/
@[simp]
theorem complexPointHomeomorph_apply (b : B.obj.left) :
    complexPointHomeomorph φ hφ b = complexPoint φ b :=
  (rfl)

include hφ in
/-- The image of the comparison of the analytification of a scheme locally of finite type with the
scheme is the set of closed points. -/
theorem range_base_eq_closedPoints :
    Set.range φ.left.base = (closedPoints X : Set X) := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    have h := (pointEquivClosedPoint f ⟨(complexPoint φ b).val,
      (complexPoint φ b).property.trans specAlgebraMap_self⟩).property
    rwa [pointEquivClosedPoint_apply_coe, complexPoint_val_closedPoint] at h
  · intro hx
    obtain ⟨b, hb⟩ := (complexPoint_bijective φ hφ).surjective
      ⟨pointOfClosedPoint f x hx, (pointOfClosedPoint_comp f x hx).trans specAlgebraMap_self.symm⟩
    refine ⟨b, ?_⟩
    rw [← complexPoint_val_closedPoint, hb]
    exact pointOfClosedPoint_apply f x hx _

end Analytification

/-- If `B` represents the morphisms from complex analytic spaces to `S`, then composition with the
universal morphism `B ⟶ S` is bijective. This is the hypothesis of the results above. -/
theorem bijective_comp_homEquiv_of_representableBy
    {S : Over (Spec (CommRingCat.of (ULift.{u} ℂ))).toLocallyRingedSpace}
    (r : (IsComplexAnalyticSpace.{u}.ι.op ⋙ yoneda.obj S).RepresentableBy B)
    (A : ComplexAnalyticSpace.{u}) :
    Function.Bijective fun l : A ⟶ B ↦ l.hom ≫ (r.homEquiv (𝟙 B) : B.obj ⟶ S) :=
  (funext fun l ↦ (r.homEquiv_eq l).symm :
    (fun l : A ⟶ B ↦ l.hom ≫ (r.homEquiv (𝟙 B) : B.obj ⟶ S)) = r.homEquiv) ▸ r.homEquiv.bijective

end TauCeti.ComplexAnalyticSpace
