/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
public import TauCeti.NumberTheory.Height.Class
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.GeneralizedGlobalField
public import TauCeti.NumberTheory.Height.GeneralizedGlobalField.NormalizedHeight
import all Mathlib.NumberTheory.Height.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Integral
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.Extension.NormalizedHeight
import TauCeti.NumberTheory.Height.GeneralizedGlobalField.IntegralEquation
import TauCeti.RingTheory.MvPolynomial.Abv.IntegralEquation

/-!
# Heights for finitely many sections of a line bundle

Let `K` be a generalized global field, `Ω` an algebraic extension of `K`, for instance an algebraic
closure, and `L` a line bundle on a scheme `X` with finitely many global sections `s i`. The
*height* of a point `x : Spec Ω ⟶ X` for the sections `s i`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionsHeight`) is the normalized height `h_K` of its
homogeneous coordinates for these sections. Homogeneous coordinates are unique up to a factor, which
does not change the height. If the `s i` have no common zero, this is the height `h_K` of the image
of `x` under the morphism from `X` to projective space defined by the `s i`
(`TauCeti.AlgebraicGeometry.projectiveSpaceHeight_eq_sectionsHeight`, in
`TauCeti.NumberTheory.Height.LineBundle.ProjectiveSpace`).

The main result is the comparison of two families of sections of the same line bundle on a scheme
`X` that is universally closed over `K`, for instance proper. If the `s i` have no common zero, and
the `t j` are any finitely many sections, then the height for the `t j` is at most the height for
the `s i` plus a constant, for all points of `X` over `K` with values in `Ω`
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_sectionsHeight_le_add`). So two families without
common zeros give heights that differ by a bounded function
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_abs_sectionsHeight_sub_le`).

The global comparison is the sum of a local one over the places:
`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_iSup_abv_le_of_isHomogeneousCoordinates` bounds
the largest coordinate for the `t j` by the largest coordinate for the `s i`, in one trivialization,
at every absolute value of every field over `K`; here `K` may be any commutative ring. The constants
depend on finitely many elements of `K` and on a natural number, which matters only for archimedean
absolute values. The points and the absolute values are arbitrary, so the comparison holds uniformly
over all extensions of a place of `K`, for instance over completed algebraic closures. In
logarithmic form, for two families without common zero,
`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_abs_log_iSup_abv_div_le` gives one constant
`c v ≥ 0` for each absolute value `v` of `K`, zero at almost all nonarchimedean places of `K`.

The finiteness of the nonarchimedean places with `c v ≠ 0` uses the `private` Mathlib lemma
`Height.hasFiniteMulSupport_iSup_nonarchAbsVal`, reached by `import all`, as in
`TauCeti.NumberTheory.Height.Basic`.

## References

* B. Conrad, *Chow's K/k-image and K/k-trace, and the Lang–Néron theorem*, Enseign. Math. 52
  (2006), §9.
* A. J. de Jong, *Notes on Heights*, §14,
  <https://www.math.columbia.edu/~dejong/courses/heights.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory Height.GeneralizedGlobalField
  TauCeti.SchemePointTopology

universe u

namespace TauCeti.AlgebraicGeometry

namespace InvertibleSheaf

section Def

variable (K : Type*) [Field K] [Height.GeneralizedGlobalField K] {Ω : Type u} [Field Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {X Y : Scheme.{u}} {ι κ : Type*} [Finite ι] [Finite κ]

/-- **The height of a point for finitely many sections of a line bundle.** For a line bundle `L` on
`X` with finitely many global sections `s i`, and a point `x` of `X` with values in an algebraic
extension `Ω` of `K`, the normalized height `h_K` of a vector of homogeneous coordinates of `x` for
the `s i`. It does not depend on the choice of the coordinates
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionsHeight_eq`). -/
noncomputable def sectionsHeight (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤))
    (x : Spec (.of Ω) ⟶ X) : ℝ :=
  normalizedHeight K fun i ↦ (Scheme.ΓSpecIso (.of Ω)).hom
    ((x.exists_isHomogeneousCoordinates_of_isLocalRing L s).choose i)

variable {L : InvertibleSheaf X} {s : ι → Γ(L.obj, ⊤)} {x : Spec (.of Ω) ⟶ X}

/-- The height of a point for the sections `s i` is the normalized height of any vector of
homogeneous coordinates of the point. -/
theorem sectionsHeight_eq {v : ι → Γ(Spec (.of Ω), ⊤)} (h : x.IsHomogeneousCoordinates L.obj s v) :
    L.sectionsHeight K s x = normalizedHeight K fun i ↦ (Scheme.ΓSpecIso (.of Ω)).hom (v i) := by
  obtain ⟨c, hc⟩ :=
    (x.exists_isHomogeneousCoordinates_of_isLocalRing L s).choose_spec.exists_units_eq_mul h
  rw [sectionsHeight, ← normalizedHeight_smul_eq_normalizedHeight K (fun i ↦
      (Scheme.ΓSpecIso (.of Ω)).hom
        ((x.exists_isHomogeneousCoordinates_of_isLocalRing L s).choose i))
    (c := (Scheme.ΓSpecIso (.of Ω)).hom (c : Γ(Spec (.of Ω), ⊤)))
    (c.isUnit.map (Scheme.ΓSpecIso (.of Ω)).hom.hom).ne_zero]
  congr 1
  funext i
  rw [hc i, map_mul, Pi.smul_apply, smul_eq_mul]

/-- The height of a point for finitely many sections is nonnegative. -/
theorem sectionsHeight_nonneg (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤))
    (x : Spec (.of Ω) ⟶ X) : 0 ≤ L.sectionsHeight K s x :=
  normalizedHeight_nonneg K _

/-- **Functoriality.** For a lift `Φ` of a morphism `f : Y ⟶ X` from `L` to `L'`, for instance
pull-back of sections to `f^* L`, the height of a point `y` of `Y` for the sections `Φ (s i)` is the
height of its image for the sections `s i`. -/
theorem sectionsHeight_comp_isSectionLift {f : Y ⟶ X} {L' : InvertibleSheaf Y}
    {Φ : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤)} (hΦ : f.IsSectionLift L.obj L'.obj Φ)
    (y : Spec (.of Ω) ⟶ Y) :
    L'.sectionsHeight K (Φ ∘ s) y = L.sectionsHeight K s (y ≫ f) := by
  obtain ⟨v, hv⟩ := (y ≫ f).exists_isHomogeneousCoordinates_of_isLocalRing L s
  rw [sectionsHeight_eq K hv, sectionsHeight_eq K (hv.comp_isSectionLift hΦ)]

/-- The height of a point for sections of `L` is unchanged by an isomorphism `L ≅ L'`. -/
theorem sectionsHeight_iso {L' : InvertibleSheaf X} (e : L.obj ≅ L'.obj)
    (s : ι → Γ(L.obj, ⊤)) (x : Spec (.of Ω) ⟶ X) :
    L'.sectionsHeight K (fun i ↦ e.hom.app ⊤ (s i)) x = L.sectionsHeight K s x := by
  obtain ⟨v, hv⟩ := x.exists_isHomogeneousCoordinates_of_isLocalRing L s
  rw [sectionsHeight_eq K hv,
    sectionsHeight_eq K ((Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff e).2 hv)]

/-- Restricting or repeating sections does not increase the height. -/
theorem sectionsHeight_comp_le (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤)) (e : κ → ι)
    (x : Spec (.of Ω) ⟶ X) : L.sectionsHeight K (s ∘ e) x ≤ L.sectionsHeight K s x := by
  obtain ⟨v, hv⟩ := x.exists_isHomogeneousCoordinates_of_isLocalRing L s
  rw [sectionsHeight_eq K hv, sectionsHeight_eq K (hv.comp_sections e)]
  exact normalizedHeight_comp_le K e fun i ↦ (Scheme.ΓSpecIso (.of Ω)).hom (v i)

/-- Reindexing the sections does not change the height. -/
@[simp]
theorem sectionsHeight_comp_equiv (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤)) (e : κ ≃ ι)
    (x : Spec (.of Ω) ⟶ X) : L.sectionsHeight K (s ∘ e) x = L.sectionsHeight K s x := by
  refine (sectionsHeight_comp_le K L s e x).antisymm ?_
  simpa [Function.comp_assoc] using sectionsHeight_comp_le K L (s ∘ e) e.symm x

/-- The height of a point with values in `Ω` does not change if the point is considered in a larger
algebraic extension `Ω'` of `K`. For an automorphism `τ` of `Ω` over `K`, this is the invariance of
the height under the action of `τ` on the points. -/
theorem sectionsHeight_specMap {Ω' : Type u} [Field Ω'] [Algebra K Ω'] [Algebra.IsAlgebraic K Ω']
    (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤)) (τ : Ω →ₐ[K] Ω') (x : Spec (.of Ω) ⟶ X) :
    L.sectionsHeight K s (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x) =
      L.sectionsHeight K s x := by
  obtain ⟨v, hv⟩ := x.exists_isHomogeneousCoordinates_of_isLocalRing L s
  rw [sectionsHeight_eq K hv, sectionsHeight_eq K (hv.comp _),
    ← normalizedHeight_algHom_comp_eq_normalizedHeight K τ]
  congr 1
  funext i
  exact congrArg (fun g ↦ g.hom (v i))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom τ.toRingHom))

/-- **Change of the base field.** For a finite extension `K'` of `K` inside `Ω`, with the places
extended from `K`, the height relative to `K'` is `[K' : K]` times the height relative to `K`. -/
theorem sectionsHeight_extend (K' : Type*) [Field K'] [Algebra K K'] [FiniteDimensional K K']
    [Algebra K' Ω] [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K' Ω]
    (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤)) (x : Spec (.of Ω) ⟶ X) :
    (letI := extend K K'; L.sectionsHeight K' s x) =
      Module.finrank K K' * L.sectionsHeight K s x :=
  normalizedHeight_extend K K' _

/-- **Heights for products of sections.** Let the sections `s i` of `L` have no common zero, and
also the sections `t j` of `M`. The height of a point for the products `s i ⊗ t j`, which are
sections of `L ⊗ M`, is the sum of the heights for the `s i` and for the `t j`. -/
theorem sectionsHeight_tensorProduct {M : InvertibleSheaf X} {t : κ → Γ(M.obj, ⊤)}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (ht : ⨆ j, M.obj.nonvanishingLocus (t j) = ⊤)
    (x : Spec (.of Ω) ⟶ X) :
    (L.tensorProduct M).sectionsHeight K (fun p : ι × κ ↦ (tensorProductObjIso L M).inv.app ⊤
        (Scheme.Modules.tmulRight L.obj (t p.2) (s p.1))) x =
      L.sectionsHeight K s x + M.sectionsHeight K t x := by
  obtain ⟨v, hv⟩ := x.exists_isHomogeneousCoordinates_of_isLocalRing L s
  obtain ⟨w, hw⟩ := x.exists_isHomogeneousCoordinates_of_isLocalRing M t
  rw [sectionsHeight_eq K hv, sectionsHeight_eq K hw]
  refine (sectionsHeight_eq K
    ((Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff (tensorProductObjIso L M).symm).2
      (hv.tensorObj hw))).trans ?_
  rw [← normalizedHeight_fun_mul_eq K (hv.ΓSpecIso_hom_comp_ne_zero hs)
      (hw.ΓSpecIso_hom_comp_ne_zero ht)]
  simp only [map_mul]

end Def

section Comparison

section Local

variable (K : Type u) [CommRing K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [UniversallyClosed (X ↘ Spec (.of K))] (L : InvertibleSheaf X)

/-- For points of `X` over `K` with values in a field, the integral equations of the ratios
`t j / s i` over the ratios `s l / s i` as equations for homogeneous coordinates, for families
indexed by types in the universe of `X`. -/
private theorem exists_monic_eval₂_eq_zero_of_field_aux {I J : Type u} {s : I → Γ(L.obj, ⊤)}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (t : J → Γ(L.obj, ⊤)) :
    ∃ P : I → J → Polynomial (MvPolynomial I K), (∀ i j, (P i j).Monic) ∧
      ∀ {F : Type u} [Field F] [Algebra K F] (x : Points (R := F) (X ↘ Spec (.of K)))
        {v : I → Γ(Spec (.of F), ⊤)} {w : J → Γ(Spec (.of F), ⊤)},
        x.val.IsHomogeneousCoordinates L.obj (Sum.elim s t) (Sum.elim v w) →
        ∀ i j, (Scheme.ΓSpecIso (.of F)).hom (v i) ≠ 0 →
          (P i j).eval₂ (MvPolynomial.aeval fun l ↦ (Scheme.ΓSpecIso (.of F)).hom (v l) /
              (Scheme.ΓSpecIso (.of F)).hom (v i) : _ →ₐ[K] F).toRingHom
            ((Scheme.ΓSpecIso (.of F)).hom (w j) / (Scheme.ΓSpecIso (.of F)).hom (v i)) = 0 := by
  choose P hP h using L.exists_monic_eval₂_eq_zero s hs t (X ↘ Spec (.of K))
  refine ⟨P, hP, fun {F} _ _ x {v w} hx i j hi ↦ ?_⟩
  let χ : Γ(Spec (.of F), ⊤) ≃+* F := (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv
  have hχ' : χ.toRingHom = (Scheme.ΓSpecIso (.of F)).hom.hom :=
    Iso.commRingCatIsoToRingEquiv_toRingHom _
  have hχ (y) : (Scheme.ΓSpecIso (.of F)).hom y = χ y := (RingHom.congr_fun hχ' y).symm
  simp only [hχ] at hi ⊢
  have hvi : IsUnit (v i) := (MulEquiv.isUnit_map χ).mp (IsUnit.mk0 _ hi)
  have key := h i j x.val hx hvi (a := fun l ↦ χ.symm (χ (v l) / χ (v i)))
    (b := χ.symm (χ (w j) / χ (v i)))
    (fun l ↦ χ.injective (by rw [map_mul, χ.apply_symm_apply, mul_div_cancel₀ _ hi]))
    (χ.injective (by rw [map_mul, χ.apply_symm_apply, mul_div_cancel₀ _ hi]))
  replace key := congrArg χ key
  rw [map_zero, ← RingEquiv.coe_toRingHom χ, Polynomial.hom_eval₂] at key
  convert key using 2
  · refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun l ↦ ?_
    · -- The coefficients act through `K → F`, since `x` is a point over `K`.
      have hc : (Scheme.ΓSpecIso (.of K)).inv ≫ (x.val ≫ (X ↘ Spec (.of K))).appTop ≫
          (Scheme.ΓSpecIso (.of F)).hom = CommRingCat.ofHom (algebraMap K F) := by
        rw [x.property, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
      have := ConcreteCategory.congr_hom hc a
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.algHom_C,
        RingHom.comp_apply, MvPolynomial.eval₂Hom_C, CommRingCat.hom_comp]
      rw [hχ', this]
    · simp
  · simp

/-- For sections without common zero the largest absolute value of the homogeneous coordinates of a
point is positive. -/
private theorem iSup_abv_pos {ι : Type*} [Finite ι] {s : ι → Γ(L.obj, ⊤)} {F : Type u} [Field F]
    (w : AbsoluteValue F ℝ) {x : Spec (.of F) ⟶ X} {v : ι → Γ(Spec (.of F), ⊤)}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (h : x.IsHomogeneousCoordinates L.obj s v) :
    0 < ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (v i)) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.ΓSpecIso_hom_comp_ne_zero hs)
  exact (w.pos hi).trans_le
    (Finite.le_ciSup (fun i ↦ w ((Scheme.ΓSpecIso (.of F)).hom (v i))) i)

variable {ι κ : Type*} [Finite ι] [Finite κ] {s : ι → Γ(L.obj, ⊤)}
  (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (t : κ → Γ(L.obj, ⊤))

include hs in
/-- For points of `X` over `K` with values in a field, the integral equations of the ratios
`t j / s i` over the ratios `s l / s i` as equations for homogeneous coordinates, for finite
families. -/
private theorem exists_monic_eval₂_eq_zero_of_field :
    ∃ P : ι → κ → Polynomial (MvPolynomial ι K), (∀ i j, (P i j).Monic) ∧
      ∀ {F : Type u} [Field F] [Algebra K F] (x : Points (R := F) (X ↘ Spec (.of K)))
        {v : ι → Γ(Spec (.of F), ⊤)} {w : κ → Γ(Spec (.of F), ⊤)},
        x.val.IsHomogeneousCoordinates L.obj (Sum.elim s t) (Sum.elim v w) →
        ∀ i j, (Scheme.ΓSpecIso (.of F)).hom (v i) ≠ 0 →
          (P i j).eval₂ (MvPolynomial.aeval fun l ↦ (Scheme.ΓSpecIso (.of F)).hom (v l) /
              (Scheme.ΓSpecIso (.of F)).hom (v i) : _ →ₐ[K] F).toRingHom
            ((Scheme.ΓSpecIso (.of F)).hom (w j) / (Scheme.ΓSpecIso (.of F)).hom (v i)) = 0 := by
  -- Index both families by types in the universe of `X`, and rename the variables.
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨n, ⟨e'⟩⟩ := Finite.exists_equiv_fin κ
  let f : ULift.{u} (Fin m) ≃ ι := Equiv.ulift.trans e.symm
  let g : ULift.{u} (Fin n) ≃ κ := Equiv.ulift.trans e'.symm
  obtain ⟨P, hP, h⟩ := L.exists_monic_eval₂_eq_zero_of_field_aux K (s := s ∘ f)
    ((f.iSup_comp (g := fun l ↦ L.obj.nonvanishingLocus (s l))).trans hs) (t ∘ g)
  refine ⟨fun i j ↦ (P (f.symm i) (g.symm j)).map (MvPolynomial.rename f).toRingHom,
    fun i j ↦ (hP _ _).map _, fun {F} _ _ x {v w} hx i j hi ↦ ?_⟩
  have hx' : x.val.IsHomogeneousCoordinates L.obj (Sum.elim (s ∘ f) (t ∘ g))
      (Sum.elim (v ∘ f) (w ∘ g)) := by
    simpa only [Sum.elim_comp_map] using hx.comp_sections (Sum.map f g)
  have key := h x hx' (f.symm i) (g.symm j) (by simpa using hi)
  rw [Polynomial.eval₂_map]
  convert key using 2
  · exact MvPolynomial.ringHom_ext (fun a ↦ by simp) fun l ↦ by simp
  · simp

include hs in
/-- **Uniform local comparison of two families of sections.** Let `X` be universally
closed over a commutative ring `K`, for instance proper, let the sections `s i` of `L` have no
common zero, and let `t j` be finitely many sections of `L`. There are a finite set `S` of elements
of `K` containing `1` and a natural number `N`, such that the following holds for every point `x` of
`X` over `K` with values in a field `F` and every absolute value `w` of `F`: if `a` and `b` are
homogeneous coordinates of `x` for the `s i` and the `t j`, in the same trivialization, then the
largest `w (b j)` is at most `N` times the largest `w (c * a i)` with `c ∈ S`, and the factor `N` is
not needed if `w` is nonarchimedean. So at an absolute value whose restriction to `K` is
nonarchimedean and at most `1` on `S`, the largest `w (b j)` is at most the largest `w (a i)`. -/
theorem exists_iSup_abv_le_of_isHomogeneousCoordinates :
    ∃ (S : Finset K) (N : ℕ), 1 ∈ S ∧ 1 ≤ N ∧
      ∀ {F : Type u} [Field F] [Algebra K F] (w : AbsoluteValue F ℝ)
        (x : Points (R := F) (X ↘ Spec (.of K)))
        {a : ι → Γ(Spec (.of F), ⊤)} {b : κ → Γ(Spec (.of F), ⊤)},
        x.val.IsHomogeneousCoordinates L.obj (Sum.elim s t) (Sum.elim a b) →
        (⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) ≤
          N * ⨆ p : S × ι, w (algebraMap K F p.1 * (Scheme.ΓSpecIso (.of F)).hom (a p.2))) ∧
        (IsNonarchimedean w → ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) ≤
          ⨆ p : S × ι, w (algebraMap K F p.1 * (Scheme.ΓSpecIso (.of F)).hom (a p.2))) := by
  obtain ⟨P, hP, h⟩ := L.exists_monic_eval₂_eq_zero_of_field K hs t
  obtain ⟨S, N, h1, hN, hloc⟩ := TauCeti.exists_iSup_abv_le_of_monic P hP
  exact ⟨S, N, h1, hN, fun {F} _ _ w x {a b} hx ↦ hloc w
    ((hx.comp_sections Sum.inl).ΓSpecIso_hom_comp_ne_zero hs) (h x hx)⟩

end Local

section LocalField

variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [UniversallyClosed (X ↘ Spec (.of K))] (L : InvertibleSheaf X)
  {ι κ : Type*} [Finite ι] [Finite κ] {s : ι → Γ(L.obj, ⊤)}

/-- One direction of `exists_abs_log_iSup_abv_div_le`. -/
private theorem exists_iSup_abv_le_exp_mul [Height.AdmissibleAbsValues K]
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (t : κ → Γ(L.obj, ⊤)) :
    ∃ c : AbsoluteValue K ℝ → ℝ, (∀ v, 0 ≤ c v) ∧
      {v ∈ Height.AdmissibleAbsValues.nonarchAbsVal | c v ≠ 0}.Finite ∧
      ∀ {F : Type u} [Field F] [Algebra K F] (v : AbsoluteValue K ℝ) (w : AbsoluteValue F ℝ)
        [w.LiesOver v] (x : Points (R := F) (X ↘ Spec (.of K)))
        {a : ι → Γ(Spec (.of F), ⊤)} {b : κ → Γ(Spec (.of F), ⊤)},
        x.val.IsHomogeneousCoordinates L.obj (Sum.elim s t) (Sum.elim a b) →
        ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)) ≤
          Real.exp (c v) * ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i)) := by
  classical
  obtain ⟨S, N, h1, hN, h⟩ := L.exists_iSup_abv_le_of_isHomogeneousCoordinates K hs t
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  -- `m v` is the largest value of `v` on `S`.
  let m (v : AbsoluteValue K ℝ) : ℝ := ⨆ c : S, v c
  have hm (v : AbsoluteValue K ℝ) : 1 ≤ m v := by
    simpa using Finite.le_ciSup (fun c : S ↦ v c) ⟨1, h1⟩
  refine ⟨fun v ↦ Real.log (m v) + if IsNonarchimedean v then 0 else Real.log N,
    fun v ↦ add_nonneg (Real.log_nonneg (hm v)) ?_, ?_, fun {F} _ _ v w _ x {a b} hx ↦ ?_⟩
  · split_ifs
    exacts [le_rfl, Real.log_nonneg hN']
  · -- `m v` is the local factor at `v` of the height of the tuple of the elements of `S`.
    refine ((Height.hasFiniteMulSupport_iSup_nonarchAbsVal (x := fun c : S ↦ (c : K))
      fun h0 ↦ one_ne_zero (congrFun h0 ⟨1, h1⟩)).image Subtype.val).subset ?_
    rintro v ⟨hv, hvc⟩
    refine ⟨⟨v, hv⟩, fun hm1 : m v = 1 ↦ hvc ?_, rfl⟩
    simp [hm1, Height.AdmissibleAbsValues.isNonarchimedean v hv]
  · set A := ⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i))
    have hA : 0 ≤ A := Real.iSup_nonneg fun _ ↦ w.nonneg _
    have hm0 : 0 < m v := zero_lt_one.trans_le (hm v)
    have hle : ⨆ p : S × ι, w (algebraMap K F p.1 * (Scheme.ΓSpecIso (.of F)).hom (a p.2)) ≤
        m v * A := by
      refine Real.iSup_le (fun p ↦ ?_) (mul_nonneg hm0.le hA)
      rw [map_mul, AbsoluteValue.LiesOver.apply_algebraMap v]
      exact mul_le_mul (Finite.le_ciSup (fun c : S ↦ v c) p.1)
        (Finite.le_ciSup (fun i ↦ w ((Scheme.ΓSpecIso (.of F)).hom (a i))) p.2)
        (w.nonneg _) hm0.le
    rw [Real.exp_add, Real.exp_log hm0]
    split_ifs with hna
    · rw [Real.exp_zero, mul_one]
      exact ((h w x hx).2 (AbsoluteValue.isNonarchimedean_of_liesOver hna)).trans hle
    · rw [Real.exp_log (zero_lt_one.trans_le hN'), mul_comm (m v), mul_assoc]
      exact (h w x hx).1.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- **Uniform local comparison with constants at the places of `K`.** Let `X` be universally closed
over a field `K`, for instance proper, with a family of absolute values of `K` satisfying the
product formula, and let `s i` and `t j` be two finite families of sections of one line bundle `L`,
each without common zero. There are constants `c v ≥ 0` for the absolute values `v` of `K`, zero for
almost all nonarchimedean `v` in the family, such that for every point `x` of `X` over `K` with
values in a field `F`, and every absolute value `w` of `F` over an absolute value `v` of `K`,

`|log (max_i |s_i(x)|_w / max_j |t_j(x)|_w)| ≤ c v`.

The values of the sections at `x` are taken in one trivialization: they are homogeneous coordinates
of `x` for the combined family. The quotient does not depend on the trivialization. -/
theorem exists_abs_log_iSup_abv_div_le [Height.AdmissibleAbsValues K] {t : κ → Γ(L.obj, ⊤)}
    (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
    (ht : ⨆ j, L.obj.nonvanishingLocus (t j) = ⊤) :
    ∃ c : AbsoluteValue K ℝ → ℝ, (∀ v, 0 ≤ c v) ∧
      {v ∈ Height.AdmissibleAbsValues.nonarchAbsVal | c v ≠ 0}.Finite ∧
      ∀ {F : Type u} [Field F] [Algebra K F] (v : AbsoluteValue K ℝ) (w : AbsoluteValue F ℝ)
        [w.LiesOver v] (x : Points (R := F) (X ↘ Spec (.of K)))
        {a : ι → Γ(Spec (.of F), ⊤)} {b : κ → Γ(Spec (.of F), ⊤)},
        x.val.IsHomogeneousCoordinates L.obj (Sum.elim s t) (Sum.elim a b) →
        |Real.log ((⨆ i, w ((Scheme.ΓSpecIso (.of F)).hom (a i))) /
            ⨆ j, w ((Scheme.ΓSpecIso (.of F)).hom (b j)))| ≤ c v := by
  obtain ⟨c₁, h₁, hf₁, hc₁⟩ := L.exists_iSup_abv_le_exp_mul K hs t
  obtain ⟨c₂, h₂, hf₂, hc₂⟩ := L.exists_iSup_abv_le_exp_mul K ht s
  refine ⟨fun v ↦ c₁ v + c₂ v, fun v ↦ add_nonneg (h₁ v) (h₂ v),
    (hf₁.union hf₂).subset ?_, fun {F} _ _ v w _ x {a b} hx ↦ ?_⟩
  · rintro v ⟨hv, hvc⟩
    by_cases h : c₁ v = 0
    · exact .inr ⟨hv, fun h' ↦ hvc (by simp [h, h'])⟩
    · exact .inl ⟨hv, h⟩
  · have ha := L.iSup_abv_pos w hs (hx.comp_sections Sum.inl)
    have hb := L.iSup_abv_pos w ht (hx.comp_sections Sum.inr)
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at ha hb
    have hx' : x.val.IsHomogeneousCoordinates L.obj (Sum.elim t s) (Sum.elim b a) := by
      convert hx.comp_sections Sum.swap using 1 <;> ext (_ | _) <;> rfl
    have k₁ := Real.log_le_log hb (hc₁ v w x hx)
    have k₂ := Real.log_le_log ha (hc₂ v w x hx')
    rw [Real.log_mul (Real.exp_ne_zero _) ha.ne', Real.log_exp] at k₁
    rw [Real.log_mul (Real.exp_ne_zero _) hb.ne', Real.log_exp] at k₂
    rw [Real.log_div ha.ne' hb.ne', abs_le]
    constructor <;> linarith [h₁ v, h₂ v]

end LocalField

variable (K : Type u) [Field K] [Height.GeneralizedGlobalField K] {X : Scheme.{u}}
  [X.Over (Spec (.of K))] [UniversallyClosed (X ↘ Spec (.of K))] (L : InvertibleSheaf X)
  (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {ι κ : Type*} [Finite ι]
  [Finite κ] {s : ι → Γ(L.obj, ⊤)}
  (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) (t : κ → Γ(L.obj, ⊤))

include hs in
/-- **Heights for sections without common zero dominate.** Let `X` be universally
closed over a generalized global field `K`, for instance proper, let the sections `s i` of `L` have
no common zero, and let `t j` be finitely many sections of `L`. Then the height for the `t j` is at
most the height for the `s i` plus a constant, at all points of `X` over `K` with values in the
algebraic extension `Ω` of `K`. -/
theorem exists_sectionsHeight_le_add :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Points (R := Ω) (X ↘ Spec (.of K)),
      L.sectionsHeight K t x.val ≤ L.sectionsHeight K s x.val + C := by
  obtain ⟨P, hP, h⟩ := L.exists_monic_eval₂_eq_zero_of_field K hs t
  obtain ⟨C, hC, hle⟩ := exists_normalizedHeight_le_add_of_monic (Ω := Ω) P hP
  refine ⟨C, hC, fun x ↦ ?_⟩
  obtain ⟨v, hv⟩ := x.val.exists_isHomogeneousCoordinates_of_isLocalRing L (Sum.elim s t)
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
  have ha : x.val.IsHomogeneousCoordinates L.obj s a := hv.comp_sections Sum.inl
  have hb : x.val.IsHomogeneousCoordinates L.obj t b := hv.comp_sections Sum.inr
  rw [sectionsHeight_eq K ha, sectionsHeight_eq K hb]
  exact hle (ha.ΓSpecIso_hom_comp_ne_zero hs) (h x hv)

variable {t}

include hs in
/-- **Two families without common zero have boundedly different heights.** Let `X` be
universally closed over a generalized global field `K`, for instance proper, and let `s i` and `t j`
be two finite families of sections of one line bundle `L`, each without common zero. The heights of
the points of `X` over `K` with values in `Ω` for the two families, that is the heights of the
images under the two morphisms to projective space, differ by a bounded function. -/
theorem exists_abs_sectionsHeight_sub_le (ht : ⨆ j, L.obj.nonvanishingLocus (t j) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Points (R := Ω) (X ↘ Spec (.of K)),
      |L.sectionsHeight K s x.val - L.sectionsHeight K t x.val| ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := L.exists_sectionsHeight_le_add K Ω hs t
  obtain ⟨C₂, -, h₂⟩ := L.exists_sectionsHeight_le_add K Ω ht s
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun x ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [h₂ x, le_max_right C₁ C₂]
  · linarith [h₁ x, le_max_left C₁ C₂]

include hs in
/-- Two finite families of sections without common zero, of isomorphic line bundles on
a scheme universally closed over `K`, define the same height class. -/
theorem mk_sectionsHeight_eq_of_iso {L' : InvertibleSheaf X} (e : L.obj ≅ L'.obj)
    {t : κ → Γ(L'.obj, ⊤)} (ht : ⨆ j, L'.obj.nonvanishingLocus (t j) = ⊤) :
    HeightClass.mk (fun x : Points (R := Ω) (X ↘ Spec (.of K)) ↦ L.sectionsHeight K s x.val) =
      HeightClass.mk fun x : Points (R := Ω) (X ↘ Spec (.of K)) ↦ L'.sectionsHeight K t x.val := by
  have hs' : ⨆ i, L'.obj.nonvanishingLocus (e.hom.app ⊤ (s i)) = ⊤ := by
    simpa only [Scheme.Modules.nonvanishingLocus_hom_app] using hs
  obtain ⟨C, -, hC⟩ := L'.exists_abs_sectionsHeight_sub_le K Ω hs' ht
  exact HeightClass.mk_eq_mk_iff.2 ⟨C, fun x ↦ by simpa only [sectionsHeight_iso] using hC x⟩

end Comparison

end InvertibleSheaf

end TauCeti.AlgebraicGeometry
