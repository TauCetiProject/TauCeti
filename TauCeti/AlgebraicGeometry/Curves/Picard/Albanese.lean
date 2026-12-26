/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Albanese
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Ordered.SymmetricPower
import TauCeti.AlgebraicGeometry.Hilbert.Curve.Geometry
import TauCeti.AlgebraicGeometry.Hilbert.Curve.FieldConstancy
import TauCeti.AlgebraicGeometry.Hilbert.RelativeDivisor
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Fppf.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Sum
import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.LocalSections
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import TauCeti.AlgebraicGeometry.Descent.LocalSections
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Yoneda

/-!
# The Albanese property for pointed curves

`isAlbanese_abelJacobi` proves that the normalized Abel–Jacobi morphism of a pointed smooth
proper geometrically connected curve over a field has the Albanese property, provided an
abelian variety represents its degree-zero Picard fppf sheaf and its group law agrees with
tensor product.

The sum of a morphism to an abelian variety descends along the high-degree Abel map.
Constancy on complete linear systems supplies the fibre comparison, while local sections
give a global factorization. Rigidity identifies a pointed factorization as a group homomorphism.

## References

* J. S. Milne, *Jacobian Varieties*, Section 6.

Adapted from the Jacobian formalization by Axel Delaval, Jie Xu and Shitan Xu.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
local notation "f" => (X ↘ Spec (CommRingCat.of k))
variable [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))]
variable {x₀ : Spec (.of k) ⟶ X} (hx₀ : x₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
variable {J : AbelianVariety k}
  (hPic : ((relativePicardDegreeZeroFppfSheaf (X ↘ Spec (.of k))).obj ⋙
    forget AddCommGrpCat).RepresentableBy J.toOver)

private theorem comp_eq_of_abelJacobiMapOfDegreeToPicZeroFppf_eq
    [GeometricallyIntegral (X ↘ Spec (.of k))] {H : Over (Spec (.of k))} {d : ℕ}
    (e : (hilbertFunctor f d).RepresentableBy H)
    (A : AbelianVariety k) (a : H ⟶ A.toOver)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ Spec (.of k))
    (x y : Over.mk g ⟶ H)
    (h : (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g))
        (ULift.up ((e.ofIso
          (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d)).homEquiv x)) =
      (abelJacobiMapOfDegreeToPicZeroFppf f hx₀ d).app (op (Over.mk g))
        (ULift.up ((e.ofIso
          (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d)).homEquiv y))) :
    x ≫ a = y ≫ a := by
  apply Hilbert.comp_eq_of_lineBundleClass_mk_eq d e A a g x y
  let τ := hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d
  let D := τ.hom.app _ (e.homEquiv x)
  let E := τ.hom.app _ (e.homEquiv y)
  have : IsIntegral (pullback g f) := GeometricallyIntegral.isIntegral_pullback f g
  have : Subsingleton (LineBundleClass (Over.mk g).left) :=
    inferInstanceAs (Subsingleton (LineBundleClass (Spec (.of K))))
  have hclass :=
    lineBundleClass_mk_toInvertibleSheaf_eq_of_abelJacobiMapOfDegreeToPicZeroFppf_eq
      f hx₀ (relativePicardToFppfSheaf_app_injective f g) D E (by
        simpa only [Functor.RepresentableBy.ofIso_homEquiv_apply, D, E, τ] using h)
  refine (LineBundleClass.mk_toInvertibleSheaf_congr _ _ ?_).trans
    (hclass.trans (LineBundleClass.mk_toInvertibleSheaf_congr _ _ ?_))
  · exact (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_hom_app_val f d
      (e.homEquiv x)).symm
  · exact hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor_hom_app_val f d
      (e.homEquiv y)

omit [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [GeometricallyConnected (X ↘ Spec (.of k))] in
private theorem marked_tuple_comp_sum {A : AbelianVariety k}
    (a : Over.mk f ⟶ A.toOver)
    (ha : basePoint hx₀ (𝟙_ (Over (Spec (.of k)))) ≫ a = η[A.toOver]) (n : ℕ) :
    tensorPow.lift (n + 1) (Fin.cases (𝟙 (Over.mk f)) (fun _ : Fin n ↦ basePoint hx₀ (Over.mk f))) ≫
      (∏ i : Fin (n + 1), tensorPow.π (Over.mk f) (n + 1) i ≫ a) = a := by
  have hbase : basePoint hx₀ (Over.mk f) ≫ a = 1 := by
    rw [← comp_basePoint hx₀ (toUnit (Over.mk f)), Category.assoc, ha, Hom.one_def]
  simp only [MonObj.comp_prod, tensorPow.lift_comp_π_assoc]
  rw [Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Category.id_comp, Fin.cases_succ, hbase,
    Finset.prod_const_one, mul_one]

private theorem existsUnique_hilbert_factor
    (hmul : ∀ {T : Over (Spec (.of k))} (a b : T ⟶ J.toOver),
      hPic.homEquiv (a * b) = hPic.homEquiv a + hPic.homEquiv b)
    {H : ℕ → Over (Spec (.of k))}
    (e : ∀ n, (hilbertFunctor f n).RepresentableBy (H n))
    {n : ℕ} (hg : letI : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
      Scheme.Modules.finiteDimensional_cohomology_of_smooth (InvertibleSheaf.trivial X).obj 1
      2 * (X.genus k : ℤ) - 2 < n)
    (A : AbelianVariety k) (a : Over.mk f ⟶ A.toOver) :
    ∃! c : J.toOver ⟶ A.toOver,
      (∏ i : Fin n, tensorPow.π (Over.mk f) n i ≫ abelJacobi f hx₀ hPic) ≫ c =
      ∏ i : Fin n, tensorPow.π (Over.mk f) n i ≫ a := by
  have := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral f
  let rH (d : ℕ) := (e d).ofIso (hilbertFunctorIsoRelativeEffectiveCartierDegreeSubfunctor f d)
  have eval {T : Over (Spec (.of k))} (q : T ⟶ H n) :
      (Functor.representableByUliftFunctorEquiv.{u + 1}.symm (rH n)).homEquiv q =
        ULift.up ((rH n).homEquiv q) := by
    apply ULift.ext
    rw [Functor.representableByUliftFunctorEquiv_symm_apply_homEquiv,
      Equiv.trans_apply, Equiv.ulift_symm_down]
  let p := abelJacobiMorphismOfDegree f hx₀ hPic (rH n)
  have : SmoothOfRelativeDimension n (H n).hom :=
    Hilbert.smoothOfRelativeDimension_of_representableBy_hilbertFunctor f n
      (fun d _ ↦ ⟨H d, ⟨e d⟩⟩) (e n)
  have : Smooth (H n).hom := SmoothOfRelativeDimension.smooth n (H n).hom
  have : IsReduced (H n).left := (H n).hom.isReduced_of_smooth
  obtain ⟨b, hb, _⟩ := existsUnique_orderedDivisorCover_comp_eq_prod f rH (n := n) a
  obtain ⟨𝒰, s, hs⟩ := exists_openCover_sections_abelJacobiMorphismOfDegree hx₀ (rH n) hPic hg
  obtain ⟨c, hc, hu⟩ := p.existsUnique_comp_eq_of_openCover_sections_of_field_points b 𝒰 s hs
    (fun K _ g x y h ↦
      comp_eq_of_abelJacobiMapOfDegreeToPicZeroFppf_eq hx₀ (e n) A b g x y (by
        have h' := congrArg hPic.homEquiv h
        -- Unfold the local name for the represented Abel morphism before the comparison law.
        change hPic.homEquiv (x ≫ abelJacobiMorphismOfDegree f hx₀ hPic (rH n)) =
          hPic.homEquiv (y ≫ abelJacobiMorphismOfDegree f hx₀ hPic (rH n)) at h'
        rw [homEquiv_comp_abelJacobiMorphismOfDegree, homEquiv_comp_abelJacobiMorphismOfDegree,
          eval, eval] at h'
        exact h'))
  have hsum := orderedDivisorCover_comp_abelJacobiMorphismOfDegree_eq_prod f hx₀ hPic rH n hmul
  refine ⟨c, ?_, fun c' hc' ↦ hu c' ?_⟩
  · -- Reduce the predicate in `ExistsUnique` before rewriting the composite.
    change (∏ i : Fin n, tensorPow.π (Over.mk f) n i ≫ abelJacobi f hx₀ hPic) ≫ c = _
    -- `p` is the represented normalized Abel morphism used in `hsum`.
    rw [← hsum, Category.assoc, show p ≫ c = b from hc, hb]
  · apply orderedDivisorCover_hom_ext f rH
    rw [← Category.assoc, hsum, hc', hb]

/-- The normalized Abel–Jacobi morphism from a pointed smooth proper geometrically connected
curve to a tensor-compatible abelian variety representing its degree-zero Picard fppf sheaf
has the Albanese universal property. -/
theorem isAlbanese_abelJacobi
    (hmul : ∀ {T : Over (Spec (.of k))} (a b : T ⟶ J.toOver),
      hPic.homEquiv (a * b) = hPic.homEquiv a + hPic.homEquiv b) :
    AbelianVariety.IsAlbanese (basePoint hx₀ (𝟙_ (Over (Spec (.of k)))))
      (abelJacobi f hx₀ hPic) := by
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finiteDimensional_cohomology_of_smooth (InvertibleSheaf.trivial X).obj 1
  let n := 2 * X.genus k
  have hzero : basePoint hx₀ (𝟙_ (Over (Spec (.of k)))) ≫ abelJacobi f hx₀ hPic =
      η[J.toOver] := by
    apply hPic.homEquiv.injective
    rw [homEquiv_basePoint_comp_abelJacobi]
    rw [MonObj.one_eq_one]
    symm
    exact hPic.homEquiv_one_of_map_mul hmul
  refine AbelianVariety.isAlbanese_iff_existsUnique_fac_toOver.mpr ⟨hzero, fun A a ha ↦ ?_⟩
  let (d : ℕ) :=
    Hilbert.isRepresentable_hilbertFunctor_of_smoothOfRelativeDimension_one_of_isProper f d
  let H (d : ℕ) := (hilbertFunctor f d).reprX
  let e (d : ℕ) : (hilbertFunctor f d).RepresentableBy (H d) := Functor.representableBy _
  have hg : 2 * (X.genus k : ℤ) - 2 < (n + 1 : ℕ) := by
    dsimp [n]
    omega
  obtain ⟨c, hc, hu⟩ := existsUnique_hilbert_factor hx₀ hPic hmul e hg A a
  have hfac : abelJacobi f hx₀ hPic ≫ c = a := by
    rw [← marked_tuple_comp_sum hx₀ _ hzero n, Category.assoc, hc,
      marked_tuple_comp_sum hx₀ a ha n]
  refine ⟨c, hfac, fun ψ hψ ↦ hu ψ ?_⟩
  have : IsMonHom ψ := isMonHom_of_one_hom ψ
    (AbelianVariety.one_comp_eq_one_of_comp_eq hzero ha hψ)
  dsimp only [] at hψ ⊢
  rw [MonObj.prod_comp]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Category.assoc, hψ]

end

end TauCeti.AlgebraicGeometry
