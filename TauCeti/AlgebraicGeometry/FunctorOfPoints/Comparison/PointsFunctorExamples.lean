/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor
import Mathlib.Data.Set.Card

/-!
# Examples of LRS points functors

This file computes the LRS points functor `TauCeti.CommAlgCat.pointsFunctor` on three LRS-schemes
over `Spec R`.

## Main declarations

* `TauCeti.CommAlgCat.pointsFunctorAffineSpaceEquiv`: the `A`-valued points of affine space
  `𝔸(σ; Spec R)` are the families `σ → A`, naturally in `A`
  (`TauCeti.CommAlgCat.pointsFunctorAffineSpaceEquiv_map`). For `σ = Fin n` this is
  `𝔸ⁿ(A) ≃ Aⁿ`.
* `TauCeti.CommAlgCat.isEmpty_pointsFunctor_obj_emptyOver`,
  `TauCeti.CommAlgCat.uniquePointsFunctorObjEmptyOver`: the empty LRS-scheme has no points over a
  nonzero algebra and one point over the zero algebra.
* `TauCeti.CommAlgCat.pointsFunctorSpecCoprodSpecEquiv`: the `A`-valued points of
  `Spec R ⊔ Spec R` are the idempotents of `A`. So it has four points over `R × R` when `R ≠ 0` has
  no nontrivial idempotents (`TauCeti.CommAlgCat.natCard_pointsFunctor_obj_specCoprodSpecOver_prod`)
  and one point over the zero algebra
  (`TauCeti.CommAlgCat.natCard_pointsFunctor_obj_specCoprodSpecOver_of_subsingleton`).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace TauCeti.CommAlgCat

variable (R : Type u) [CommRing R]

section AffineSpace

variable (σ : Type u)

/-- Affine space `𝔸(σ; Spec R)` over `Spec R` is the relative spectrum of the polynomial algebra
`R[Xᵢ | i ∈ σ]`, by Mathlib's `AffineSpace.SpecIso`. -/
noncomputable def affineSpaceAsOverIsoAlgSpec :
    (𝔸(σ; Spec (CommRingCat.of R))).asOver (Spec (CommRingCat.of R)) ≅
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (MvPolynomial σ R))) :=
  Over.isoMk (AffineSpace.SpecIso σ (CommRingCat.of R))
    ((congrArg ((AffineSpace.SpecIso σ (CommRingCat.of R)).hom ≫ ·)
      (AffineSpace.SpecIso_inv_over (n := σ) (CommRingCat.of R))).symm.trans
        ((AffineSpace.SpecIso σ (CommRingCat.of R)).hom_inv_id_assoc _))

/-- `R`-algebra maps out of the polynomial algebra `R[Xᵢ | i ∈ σ]` are their values on the
variables. -/
noncomputable def mvPolynomialAlgHomEquiv (A : Type u) [CommRing A] [Algebra R A] :
    (MvPolynomial σ R →ₐ[R] A) ≃ (σ → A) where
  toFun f i := f (MvPolynomial.X i)
  invFun v := MvPolynomial.aeval v
  left_inv _ := MvPolynomial.algHom_ext fun i ↦ MvPolynomial.aeval_X _ i
  right_inv v := funext fun i ↦ MvPolynomial.aeval_X v i

variable {R σ}

/-- **Points of affine space.** The `A`-valued points of `𝔸(σ; Spec R)` over `Spec R` are the
families `σ → A`. -/
noncomputable def pointsFunctorAffineSpaceEquiv (A : CommAlgCat.{u} R) :
    ((pointsFunctor R).obj ((𝔸(σ; Spec (CommRingCat.of R))).asOver
      (Spec (CommRingCat.of R)))).obj (op (op A)) ≃ (σ → A) :=
  (((pointsFunctor R).mapIso (affineSpaceAsOverIsoAlgSpec R σ)).app (op (op A))).toEquiv.trans <|
    (AlgebraicGeometry.algSpecHomEquivAlgHom (R := CommRingCat.of R)
      (CommAlgCat.of R (MvPolynomial σ R)) A).trans (mvPolynomialAlgHomEquiv R σ A)

/-- `pointsFunctorAffineSpaceEquiv` is natural in the value algebra: changing the value algebra
along `φ` applies `φ` to each coordinate. -/
theorem pointsFunctorAffineSpaceEquiv_map {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶
      (𝔸(σ; Spec (CommRingCat.of R))).asOver (Spec (CommRingCat.of R))) :
    pointsFunctorAffineSpaceEquiv B (((pointsFunctor R).obj _).map φ.op.op x) =
      φ ∘ pointsFunctorAffineSpaceEquiv A x := by
  ext i
  change mvPolynomialAlgHomEquiv R σ B (AlgebraicGeometry.algSpecHomEquivAlgHom
      (R := CommRingCat.of R) (CommAlgCat.of R (MvPolynomial σ R)) B
      (((algSpec (CommRingCat.of R)).map φ.op ≫ x) ≫ (affineSpaceAsOverIsoAlgSpec R σ).hom)) i =
    φ (mvPolynomialAlgHomEquiv R σ A (AlgebraicGeometry.algSpecHomEquivAlgHom
      (R := CommRingCat.of R) (CommAlgCat.of R (MvPolynomial σ R)) A
      (x ≫ (affineSpaceAsOverIsoAlgSpec R σ).hom)) i)
  rw [Category.assoc, AlgebraicGeometry.algSpecHomEquivAlgHom_map_comp]
  rfl

end AffineSpace

section Empty

variable {R}

/-- The empty LRS-scheme `∅` over `Spec R`. -/
noncomputable abbrev emptyOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (Scheme.emptyTo (Spec (CommRingCat.of R)))

/-- The empty LRS-scheme has no points with values in a nonzero algebra, since `Spec A` is then
nonempty. -/
theorem isEmpty_pointsFunctor_obj_emptyOver (A : CommAlgCat.{u} R) [Nontrivial A] :
    IsEmpty (((pointsFunctor R).obj (emptyOver (R := R))).obj (op (op A))) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  exact (x.left p).elim

/-- The empty LRS-scheme has exactly one point with values in the zero algebra, since `Spec 0` is
empty and hence initial. -/
@[instance_reducible]
noncomputable def uniquePointsFunctorObjEmptyOver (A : CommAlgCat.{u} R) [Subsingleton A] :
    Unique (((pointsFunctor R).obj (emptyOver (R := R))).obj (op (op A))) :=
  let hA : IsInitial ((algSpec (CommRingCat.of R)).obj (op A)).left :=
    @isInitialOfIsEmpty _ (inferInstanceAs (IsEmpty (PrimeSpectrum A)))
  { default := Over.homMk (hA.to _) (hA.hom_ext _ _)
    uniq := fun _ ↦ Over.OverMorphism.ext (hA.hom_ext _ _) }

end Empty

section Idempotent

variable {R}

/-- `R`-algebra maps `R × R →ₐ[R] A` are the idempotents of `A`: a map is determined by the image
`e` of `(1, 0)`, and an idempotent `e` gives `(a, b) ↦ a e + b (1 - e)`. -/
noncomputable def prodAlgHomEquivIdempotent (A : Type u) [CommRing A] [Algebra R A] :
    (R × R →ₐ[R] A) ≃ {e : A // IsIdempotentElem e} where
  toFun f := ⟨f (1, 0), by rw [IsIdempotentElem, ← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]⟩
  invFun e :=
    { toFun p := algebraMap R A p.1 * e + algebraMap R A p.2 * (1 - e)
      map_one' := by simp
      map_mul' p q := by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        linear_combination (algebraMap R A p.1 - algebraMap R A p.2) *
          (algebraMap R A q.2 - algebraMap R A q.1) * e.property.eq
      map_zero' := by simp
      map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      commutes' r := by
        simp only [Prod.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
        rw [← mul_add, add_sub_cancel, mul_one] }
  left_inv f := by
    ext p
    have hp : p = algebraMap R (R × R) p.1 * (1, 0) + algebraMap R (R × R) p.2 * (1 - (1, 0)) := by
      ext <;> simp
    conv_rhs => rw [hp]
    rw [map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, map_sub, map_one]
    rfl
  right_inv e := by ext; simp

variable (R) in
/-- The LRS-scheme `Spec R ⊔ Spec R` over `Spec R`, with the codiagonal structure morphism. -/
noncomputable abbrev specCoprodSpecOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (coprod.desc (𝟙 (Spec (CommRingCat.of R))) (𝟙 _))

variable (R) in
/-- `Spec R ⊔ Spec R` is the relative spectrum of `R × R` over `Spec R`, by Mathlib's
`coprodSpec`. -/
noncomputable def specCoprodSpecOverIsoAlgSpec :
    specCoprodSpecOver R ≅ (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (R × R))) :=
  have w : coprodSpec R R ≫ Spec.map (CommRingCat.ofHom (algebraMap R (R × R))) =
      coprod.desc (𝟙 _) (𝟙 _) := by
    apply coprod.hom_ext
    · rw [coprodSpec_inl_assoc, coprod.inl_desc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact Spec.map_id _
    · rw [coprodSpec_inr_assoc, coprod.inr_desc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact Spec.map_id _
  let e : Spec (CommRingCat.of R) ⨿ Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of (R × R)) :=
    asIso (coprodSpec R R)
  Over.isoMk e w

/-- **Points of `Spec R ⊔ Spec R`.** The `A`-valued points of `Spec R ⊔ Spec R` over `Spec R` are
the idempotents of `A`, not the two-element set: a point decomposes `Spec A` into two clopen
pieces. -/
noncomputable def pointsFunctorSpecCoprodSpecEquiv (A : CommAlgCat.{u} R) :
    ((pointsFunctor R).obj (specCoprodSpecOver R)).obj (op (op A)) ≃
      {e : A // IsIdempotentElem e} :=
  (((pointsFunctor R).mapIso (specCoprodSpecOverIsoAlgSpec R)).app (op (op A))).toEquiv.trans <|
    (AlgebraicGeometry.algSpecHomEquivAlgHom (R := CommRingCat.of R)
      (CommAlgCat.of R (R × R)) A).trans (prodAlgHomEquivIdempotent A)

/-- `Spec R ⊔ Spec R` has one point with values in the zero algebra. -/
theorem natCard_pointsFunctor_obj_specCoprodSpecOver_of_subsingleton (A : CommAlgCat.{u} R)
    [Subsingleton A] :
    Nat.card (((pointsFunctor R).obj (specCoprodSpecOver R)).obj (op (op A))) = 1 := by
  rw [Nat.card_congr (pointsFunctorSpecCoprodSpecEquiv A), Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨⟨0, IsIdempotentElem.zero⟩⟩⟩

/-- If `R ≠ 0` has no idempotents other than `0` and `1`, then `Spec R ⊔ Spec R` has four points
with values in `R × R`, one for each idempotent `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
theorem natCard_pointsFunctor_obj_specCoprodSpecOver_prod [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Nat.card (((pointsFunctor R).obj (specCoprodSpecOver R)).obj
      (op (op (CommAlgCat.of R (R × R))))) = 4 := by
  rw [Nat.card_congr (pointsFunctorSpecCoprodSpecEquiv _)]
  have hs : {e : R × R | IsIdempotentElem e} = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, IsIdempotentElem, Prod.mk_mul_mk, Prod.ext_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha, hb⟩
      rcases h a ha with rfl | rfl <;> rcases h b hb with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  change Nat.card {e : R × R | IsIdempotentElem e} = 4
  rw [hs, Nat.card_coe_set_eq]
  simp [Set.ncard_insert_of_notMem, Prod.ext_iff]

end Idempotent

end TauCeti.CommAlgCat
