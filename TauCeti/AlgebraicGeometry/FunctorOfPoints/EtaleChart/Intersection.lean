/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.OpenSubfunctor

/-!
# Restricting étale charts, and the intersection of two charts

Let `F` be a presheaf on the affine site of a ring `k`. An étale chart `(R, x, y)` of `F` can be
restricted along `g : R ⟶ R'` whenever the image of `y` in `F(R')` still gives an open immersion
`h_R' ⟶ F`: then `h_R' ⟶ h_R` is an open immersion of affine schemes, so `g` is étale. For a
separated `F`, the loci of two charts meet in the locus of a chart.

## Main definitions

* `TauCeti.FunctorOfPoints.EtaleChart.restrict`: the restriction of a chart along a map
  `g : R ⟶ R'` for which the image of the point of the chart gives an open immersion `h_R' ⟶ F`.

## Main results

* `TauCeti.FunctorOfPoints.etale_of_isOpenImmersion_yoneda_map`: a map `f : A ⟶ B` of
  `k`-algebras is étale if `h_B ⟶ h_A` is an open immersion of presheaves; through the comparison
  with schemes, `Spec B ⟶ Spec A` is then an open immersion of schemes.
* `TauCeti.FunctorOfPoints.EtaleChart.exists_locus_eq_inf`: for a separated presheaf `F` and
  charts `a` and `b` of dimensions `d` and `n`, a chart of dimension `n` on a quotient of
  `R_a ⊗[k] R_b` has locus `a.locus ⊓ b.locus`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean (revision `72fead1`), file
  `grh/src/Lib/General/Geometry/EtaleCharts.lean` (declarations `New.Variety.EtaleChart.restrict`,
  `New.Variety.EtaleChart.exists_locus_eq_inf`); Apache 2.0, Copyright 2026 Anthropic, PBC. There
  the étaleness of a restricted chart comes from the infinitesimal lifting criterion over a
  Noetherian ring `k`; here it comes from the comparison of open immersions with schemes, with no
  hypothesis on `k`.
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace TauCeti.FunctorOfPoints

variable {k : Type u} [CommRing k]

open _root_.AlgebraicGeometry in
/-- A map `f : A ⟶ B` of `k`-algebras is étale if the induced map `h_B ⟶ h_A` of functors of
points is an open immersion of presheaves: `Spec B ⟶ Spec A` is then an open immersion of schemes
(`TauCeti.CommAlgCat.isOpenImmersion_iff_isOpenImmersion_pointsFunctor_map`), and open immersions
are étale. -/
theorem etale_of_isOpenImmersion_yoneda_map {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (hf : IsOpenImmersion (yoneda.map f.op)) : f.hom.toRingHom.Etale := by
  have h : (TauCeti.CommAlgCat.pointsFunctor k).map ((algSpec (CommRingCat.of k)).map f.op) =
      (TauCeti.CommAlgCat.pointsFunctorAlgSpecIso k).hom.app (op B) ≫ yoneda.map f.op ≫
        (TauCeti.CommAlgCat.pointsFunctorAlgSpecIso k).inv.app (op A) := by
    rw [← Category.assoc, ← (TauCeti.CommAlgCat.pointsFunctorAlgSpecIso k).hom.naturality]
    simp
  have hSpec := (TauCeti.CommAlgCat.isOpenImmersion_iff_isOpenImmersion_pointsFunctor_map _).2
    (h ▸ (IsOpenImmersion.of_isIso _).comp (hf.comp (.of_isIso _)))
  rw [algSpec_map_left] at hSpec
  have : Etale (Spec.map ((commAlgCatEquivUnder (CommRingCat.of k)).functor.map
      f.op.unop).right) := inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this

namespace EtaleChart

variable {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d n : ℕ}

/-- The restriction of an étale chart `(R, x, y)` along a map `g : R ⟶ R'` of `k`-algebras for
which the image of `y` in `F(R')` gives an open immersion `h_R' ⟶ F`: the chart on `R'` with
coordinates `g(xᵢ)` and point the image of `y`. The coordinates are étale because `g` is
(`TauCeti.FunctorOfPoints.etale_of_isOpenImmersion_yoneda_map`): `h_R' ⟶ h_R` is an open
immersion, as its composite with the open immersion `h_R ⟶ F` is one. -/
@[expose] noncomputable def restrict (c : EtaleChart F d) {R' : CommAlgCat.{u} k} (g : c.R ⟶ R')
    (hg : IsOpenImmersion (yonedaEquiv.symm (F.map g.op.op c.pt))) : EtaleChart F d where
  R := R'
  coord i := g (c.coord i)
  etale_aeval := by
    have h : (MvPolynomial.aeval (R := k) fun i ↦ g (c.coord i)).toRingHom =
        g.hom.toRingHom.comp (MvPolynomial.aeval (R := k) c.coord).toRingHom := by
      ext <;> simp
    rw [h]
    rw [← yonedaEquiv_symm_naturality_left] at hg
    exact RingHom.Etale.stableUnderComposition _ _ c.etale_aeval
      (etale_of_isOpenImmersion_yoneda_map g (hg.of_comp c.isOpenImmersion))
  pt := F.map g.op.op c.pt
  isOpenImmersion := hg

section restrict

variable (c : EtaleChart F d) {R' : CommAlgCat.{u} k} (g : c.R ⟶ R')
  (hg : IsOpenImmersion (yonedaEquiv.symm (F.map g.op.op c.pt)))

/-- The algebra of the restriction of a chart along `g : R ⟶ R'` is `R'`. -/
@[simp]
lemma restrict_R : (c.restrict g hg).R = R' :=
  rfl

/-- The coordinates of the restriction of a chart along `g` are the images of its coordinates. -/
@[simp]
lemma restrict_coord (i : Fin d) : (c.restrict g hg).coord i = g (c.coord i) :=
  rfl

/-- The point of the restriction of a chart along `g` is the image of its point. -/
@[simp]
lemma restrict_pt : (c.restrict g hg).pt = F.map g.op.op c.pt :=
  rfl

/-- The locus of the restriction of a chart along `g` is the range of the map `h_R' ⟶ F` given by
the image of its point. -/
lemma locus_restrict :
    (c.restrict g hg).locus = Subfunctor.range (yonedaEquiv.symm (F.map g.op.op c.pt)) :=
  (c.restrict g hg).locus_eq_range

end restrict

/-! ### The intersection of two charts -/

section inter

variable (a : EtaleChart F d) (b : EtaleChart F n)

/-- The inclusion `R_a ⟶ R_a ⊗[k] R_b`. -/
private abbrev inl : a.R ⟶ CommAlgCat.of k (a.R ⊗[k] b.R) :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeLeft

/-- The inclusion `R_b ⟶ R_a ⊗[k] R_b`. -/
private abbrev inr : b.R ⟶ CommAlgCat.of k (a.R ⊗[k] b.R) :=
  CommAlgCat.ofHom Algebra.TensorProduct.includeRight

variable {a b} (J : Ideal (a.R ⊗[k] b.R))

/-- The quotient map `R_a ⊗[k] R_b ⟶ (R_a ⊗[k] R_b) ⧸ J`. -/
private abbrev quot : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ CommAlgCat.of k (a.R ⊗[k] b.R ⧸ J) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)

/-- `J` is the ideal where the images of the points of `a` and `b` agree: a map out of
`R_a ⊗[k] R_b` makes them agree exactly when it kills `J`. -/
private def IsEqIdeal : Prop :=
  ∀ ⦃B : CommAlgCat.{u} k⦄ (f : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ B),
    F.map f.op.op (F.map (inl a b).op.op a.pt) = F.map f.op.op (F.map (inr a b).op.op b.pt) ↔
      ∀ t ∈ J, f t = 0

variable {J}

/-- Over `(R_a ⊗[k] R_b) ⧸ J` the images of the points of `a` and `b` agree. -/
private lemma map_inl_quot_comp (hJ : IsEqIdeal J) {B : CommAlgCat.{u} k}
    (χ : CommAlgCat.of k (a.R ⊗[k] b.R ⧸ J) ⟶ B) :
    F.map (inl a b ≫ quot J ≫ χ).op.op a.pt = F.map (inr a b ≫ quot J ≫ χ).op.op b.pt := by
  have h := (hJ (quot J)).2 fun t ht ↦ Ideal.Quotient.eq_zero_iff_mem.2 ht
  simp only [op_comp, Functor.map_comp_apply] at h ⊢
  rw [h]

/-- A map out of `(R_a ⊗[k] R_b) ⧸ J` is determined by the image of the point of `b`. -/
private lemma quot_ext (hJ : IsEqIdeal J) {B : CommAlgCat.{u} k}
    {χ χ' : CommAlgCat.of k (a.R ⊗[k] b.R ⧸ J) ⟶ B}
    (h : F.map χ.op.op (F.map (inr a b ≫ quot J).op.op b.pt) =
      F.map χ'.op.op (F.map (inr a b ≫ quot J).op.op b.pt)) : χ = χ' := by
  have hb : inr a b ≫ quot J ≫ χ = inr a b ≫ quot J ≫ χ' := b.map_injective
    (show F.map (inr a b ≫ quot J ≫ χ).op.op b.pt = F.map (inr a b ≫ quot J ≫ χ').op.op b.pt by
      simpa using h)
  have ha : inl a b ≫ quot J ≫ χ = inl a b ≫ quot J ≫ χ' := a.map_injective
    (show F.map (inl a b ≫ quot J ≫ χ).op.op a.pt = F.map (inl a b ≫ quot J ≫ χ').op.op a.pt by
      rw [map_inl_quot_comp hJ, map_inl_quot_comp hJ]
      simpa using h)
  have : quot J ≫ χ = quot J ≫ χ' := by
    ext1
    exact Algebra.TensorProduct.ext (congrArg CommAlgCat.Hom.hom ha)
      (congrArg CommAlgCat.Hom.hom hb)
  ext1
  exact Ideal.Quotient.algHom_ext k (congrArg CommAlgCat.Hom.hom this)

/-- The points of `F` coming from the common image of the points of `a` and `b` in
`F((R_a ⊗[k] R_b) ⧸ J)` are those of `a.locus ⊓ b.locus`. -/
private lemma range_quot (hJ : IsEqIdeal J) :
    Subfunctor.range (yonedaEquiv.symm (F.map (inr a b ≫ quot J).op.op b.pt)) =
      a.locus ⊓ b.locus := by
  ext ⟨⟨B⟩⟩ x
  simp only [Subfunctor.range_obj, Set.mem_range, yonedaEquiv_symm_app_apply,
    Subfunctor.min_obj, Set.mem_inter_iff, mem_locus_obj_iff]
  constructor
  · rintro ⟨χ, rfl⟩
    refine ⟨⟨inl a b ≫ quot J ≫ χ.unop, ?_⟩, ⟨inr a b ≫ quot J ≫ χ.unop, by simp⟩⟩
    rw [map_inl_quot_comp hJ]
    simp
  · -- Maps out of `R_a` and `R_b` carrying the points to `x` come from a map out of the
    -- tensor product that kills `J`.
    rintro ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩
    let χ₀ : CommAlgCat.of k (a.R ⊗[k] b.R) ⟶ B :=
      CommAlgCat.ofHom (Algebra.TensorProduct.productMap φ.hom ψ.hom)
    have h₁ : inl a b ≫ χ₀ = φ := CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)
    have h₂ : inr a b ≫ χ₀ = ψ := CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)
    have hker := (hJ χ₀).1 (by simp only [← Functor.map_comp_apply, ← op_comp, h₁, h₂, hφ, hψ])
    let χ : CommAlgCat.of k (a.R ⊗[k] b.R ⧸ J) ⟶ B :=
      CommAlgCat.ofHom (Ideal.Quotient.liftₐ J χ₀.hom hker)
    have hχ : quot J ≫ χ = χ₀ := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
    refine ⟨χ.op, ?_⟩
    change F.map χ.op.op (F.map (inr a b ≫ quot J).op.op b.pt) = x
    rw [← Functor.map_comp_apply, ← op_comp, ← op_comp, Category.assoc, hχ, h₂, hψ]

/-- The common image of the points of `a` and `b` in `F((R_a ⊗[k] R_b) ⧸ J)` gives an open
immersion onto `a.locus ⊓ b.locus`. -/
private lemma isOpenImmersion_quot (hJ : IsEqIdeal J) :
    IsOpenImmersion (yonedaEquiv.symm (F.map (inr a b ≫ quot J).op.op b.pt)) :=
  ⟨fun X f f' h ↦ Quiver.Hom.unop_inj (quot_ext hJ (χ := f.unop) (χ' := f'.unop)
      (by simpa using h)),
    range_quot hJ ▸ a.isOpenSubfunctor_locus.inf b.isOpenSubfunctor_locus⟩

end inter

/-- **Two charts of a separated presheaf meet in a chart.** If `F` is separated, the loci of
charts `a` and `b` meet in the locus of a chart with as many coordinates as `b`: the restriction of
`b` along `R_b ⟶ (R_a ⊗[k] R_b) ⧸ J`, for the ideal `J` where the images of the points of `a` and
`b` agree, which separatedness provides. -/
theorem exists_locus_eq_inf
    (hF : (opOp (CommAlgCat.{u} k) ⋙ F).IsSeparated (forget₂ (CommAlgCat.{u} k) CommRingCat))
    (a : EtaleChart F d) (b : EtaleChart F n) :
    ∃ c : EtaleChart F n, c.locus = a.locus ⊓ b.locus := by
  obtain ⟨J, hJ⟩ := Functor.isSeparated_iff.1 hF (A := CommAlgCat.of k (a.R ⊗[k] b.R))
    (F.map (inl a b).op.op a.pt) (F.map (inr a b).op.op b.pt)
  have hJ' : IsEqIdeal (a := a) (b := b) J := fun _ f ↦ (hJ f).trans Iff.rfl
  exact ⟨b.restrict _ (isOpenImmersion_quot hJ'), (locus_restrict _ _ _).trans (range_quot hJ')⟩

end EtaleChart

end TauCeti.FunctorOfPoints
