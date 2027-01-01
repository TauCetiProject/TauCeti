/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.RingHom.Surjective
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.TensorProduct.Pi
import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Pushouts in `CommRingCat`: finite products, generation, quotients, and localization

If `Pᵢ = A' ⊗_A Bᵢ` are pushouts in `CommRingCat` along a common map `A → A'`, then `∏ Pᵢ` is the
pushout of `∏ Bᵢ` along `A → A'` (`TauCeti.isPushout_pi`), so faithful flatness of a map
`A → ∏ Bᵢ` passes to the cobase-changed map `A' → ∏ Pᵢ`, although the factors `A → Bᵢ` need not
be faithfully flat individually.

The same holds for bijectivity: if `A → ∏ Bᵢ` is bijective, exhibiting `A` as a finite product,
then so is `A' → ∏ Pᵢ`. Injectivity follows from faithful flatness. For surjectivity, each
`A' → Pᵢ` is surjective as a cobase change of the surjection `A → Bᵢ`, and the images in `A'` of
the idempotents of `A` lifting the unit vectors of `∏ Bᵢ` glue the preimages of the components.

A pushout is generated as a ring by the images of its two components. If an ideal of `B` is the
extension of an ideal `P` of `A`, the square `A → B`, `A ⧸ P → B ⧸ P B` is also a pushout. This
quotient comparison is `CommRingCat.isPushout_quotient`. The cobase change of a localization at a
submonoid `M` is the localization at the image of `M`.

## Main statements

* `RingHom.FaithfullyFlat.pi_of_isPushout`: cobase change in `CommRingCat` of a faithfully flat
  map into a finite product.
* `RingHom.IsVCover.pi_of_isPushout`: cobase change in `CommRingCat` of a v-cover into a finite
  product.
* `CommRingCat.bijective_pi_of_isPushout`: cobase change in `CommRingCat` of a decomposition of a
  ring as a finite product.
* `CommRingCat.surjective_productMap_of_isPushout`: the tensor product over `ℤ` of the two
  components surjects onto a pushout in `CommRingCat`.
* `CommRingCat.isPushout_quotient`: the quotient square for an extended ideal is a pushout.
* `CommRingCat.isLocalization_of_isPushout`: cobase change in `CommRingCat` of a localization.
-/

public section

open CategoryTheory TensorProduct

universe u w

namespace RingHom.FaithfullyFlat

/-- **Cobase change of a faithfully flat map into a finite product.** If `A → ∏ Bᵢ` is faithfully
flat and the squares `A ⟶ Bᵢ ⟶ Pᵢ`, `A ⟶ A' ⟶ Pᵢ` are pushouts in `CommRingCat`, then
`A' → ∏ Pᵢ` is faithfully flat. -/
theorem pi_of_isPushout {ι : Type*} [_root_.Finite ι] {A A' : CommRingCat.{u}}
    {B P : ι → CommRingCat.{u}} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'} {inl : ∀ i, B i ⟶ P i}
    {inr : ∀ i, A' ⟶ P i} (hf : (RingHom.pi fun i ↦ (f i).hom).FaithfullyFlat)
    (h : ∀ i, IsPushout (f i) g (inl i) (inr i)) :
    (RingHom.pi fun i ↦ (inr i).hom).FaithfullyFlat := by
  let _ : Algebra A A' := g.hom.toAlgebra
  let _ (i : ι) : Algebra A (B i) := (f i).hom.toAlgebra
  let _ (i : ι) : Algebra A' (P i) := (inr i).hom.toAlgebra
  let _ (i : ι) : Algebra (B i) (P i) := (inl i).hom.toAlgebra
  let _ (i : ι) : Algebra A (P i) := ((inl i).hom.comp (f i).hom).toAlgebra
  let _ : Algebra (∀ i, B i) (∀ i, P i) :=
    (RingHom.pi fun i ↦ (inl i).hom.comp (Pi.evalRingHom (fun i ↦ B i) i)).toAlgebra
  -- All scalar towers hold by the definitions of the algebra structures, except `A → A' → Pᵢ`,
  -- which is the commutativity of the pushout squares. The action of `∏ Bᵢ` on `∏ Pᵢ` is the
  -- one of the algebra structure, not the pointwise action `Pi.smul'`; the two agree only up to
  -- unfolding, so it is named explicitly.
  have _ (i : ι) : IsScalarTower A (B i) (P i) := .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : IsScalarTower A A' (P i) :=
    .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.hom a) (h i).w
  have : @IsScalarTower A (∀ i, B i) (∀ i, P i) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : Algebra.IsPushout A (B i) A' (P i) :=
    CommRingCat.isPushout_iff_isPushout.mp (h i)
  have hpo := TauCeti.isPushout_pi (R := A) (R' := A') (S := fun i ↦ B i) (S' := fun i ↦ P i)
    fun _ _ ↦ rfl
  have := (TauCeti.faithfullyFlat_pi_iff_module _).mp hf
  exact (TauCeti.faithfullyFlat_pi_iff_module _).mpr
    (.of_linearEquiv _ _ hpo.symm.out.equiv.symm)

end RingHom.FaithfullyFlat

namespace RingHom.IsVCover

/-- **Cobase change of a v-covering family.** If `A → ∏ Bᵢ` is a v-cover, for finitely many `Bᵢ`,
and the squares `A ⟶ Bᵢ ⟶ Pᵢ`, `A ⟶ A' ⟶ Pᵢ` are pushouts in `CommRingCat`, then `A' → ∏ Pᵢ` is a
v-cover. -/
theorem pi_of_isPushout {ι : Type w} [_root_.Finite ι] {A A' : CommRingCat.{max u w}}
    {B P : ι → CommRingCat.{max u w}} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'} {inl : ∀ i, B i ⟶ P i}
    {inr : ∀ i, A' ⟶ P i} (hf : (RingHom.pi fun i ↦ (f i).hom).IsVCover)
    (h : ∀ i, IsPushout (f i) g (inl i) (inr i)) :
    (RingHom.pi fun i ↦ (inr i).hom).IsVCover := by
  refine isVCover_pi_iff.{u}.2 fun V _ _ _ φ ↦ ?_
  obtain ⟨i, W, _, _, _, e, ψ, he, he', hψ⟩ := isVCover_pi_iff.{u}.1 hf V (φ.comp g.hom)
  refine ⟨i, W, ‹_›, ‹_›, ‹_›, e, ((h i).desc (CommRingCat.ofHom ψ) (CommRingCat.ofHom (e.comp φ))
    (CommRingCat.hom_ext hψ)).hom, he, he', ?_⟩
  exact congrArg CommRingCat.Hom.hom ((h i).inr_desc _ _ _)

end RingHom.IsVCover

namespace CommRingCat

/-- **Cobase change of a finite product decomposition.** If `A → ∏ Bᵢ` is bijective and the
squares `A ⟶ Bᵢ ⟶ Pᵢ`, `A ⟶ A' ⟶ Pᵢ` are pushouts in `CommRingCat`, then `A' → ∏ Pᵢ` is
bijective. -/
theorem bijective_pi_of_isPushout {ι : Type*} [_root_.Finite ι] {A A' : CommRingCat.{u}}
    {B P : ι → CommRingCat.{u}} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'} {inl : ∀ i, B i ⟶ P i}
    {inr : ∀ i, A' ⟶ P i} (hf : Function.Bijective (RingHom.pi fun i ↦ (f i).hom))
    (h : ∀ i, IsPushout (f i) g (inl i) (inr i)) :
    Function.Bijective (RingHom.pi fun i ↦ (inr i).hom) := by
  classical
  cases nonempty_fintype ι
  refine ⟨((RingHom.FaithfullyFlat.of_bijective hf).pi_of_isPushout h).injective, fun y ↦ ?_⟩
  -- Each `A' → Pᵢ` is surjective, as a cobase change of the surjection `A → Bᵢ`.
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.surjective_isStableUnderBaseChange
  have hsurj (i : ι) : Function.Surjective (inr i) :=
    MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty
      fun {X Y : Type u} [CommRing X] [CommRing Y] (φ : X →+* Y) ↦ Function.Surjective φ)
      (h i).flip ((Function.surjective_eval i).comp hf.2)
  choose x hx using fun i ↦ hsurj i (y i)
  -- The idempotent `e i` of `A` maps to `1` in `Bᵢ` and to `0` in the other factors.
  choose e he using fun i ↦ hf.2 (Pi.single i 1)
  have hinr (i j : ι) : inr j (g (e i)) = Pi.single (M := fun i ↦ P i) i 1 j := by
    rw [← CommRingCat.comp_apply, ← (h j).w, CommRingCat.comp_apply]
    have hj := congrFun (he i) j
    simp only [RingHom.pi_apply] at hj
    rw [hj]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij]
  refine ⟨∑ i, g (e i) * x i, funext fun j ↦ ?_⟩
  simp only [RingHom.pi_apply, map_sum, map_mul, hinr]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [Pi.single_eq_of_ne' hij, zero_mul])
    (by simp), Pi.single_eq_same, one_mul, hx]

/-- A pushout of commutative rings is generated, as a ring, by the images of its two components:
the ring homomorphism from the tensor product over `ℤ` is surjective. -/
theorem surjective_productMap_of_isPushout {R A B C : CommRingCat.{u}} {f : R ⟶ A}
    {g : R ⟶ B} {i : A ⟶ C} {j : B ⟶ C} (h : IsPushout f g i j) :
    Function.Surjective
      (Algebra.TensorProduct.productMap i.hom.toIntAlgHom j.hom.toIntAlgHom) := by
  rw [← AlgHom.coe_toRingHom, ← RingHom.range_eq_top, ← top_le_iff,
    ← closure_range_union_range_eq_top_of_isPushout h, Subring.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
  · exact ⟨a ⊗ₜ 1, by simp⟩
  · exact ⟨1 ⊗ₜ b, by simp⟩

/-- **Cobase change of a localization.** A pushout square in `CommRingCat` along a localization
`R ⟶ S'` at `M` exhibits its corner `T` as the localization of `R'` at the image of `M`. -/
theorem isLocalization_of_isPushout {R R' S' T : CommRingCat.{u}} {a : R ⟶ R'}
    {b : R ⟶ S'} {c : R' ⟶ T} {d : S' ⟶ T} (h : IsPushout a b c d) (M : Submonoid R)
    (hM : letI := b.hom.toAlgebra; IsLocalization M S') :
    letI := a.hom.toAlgebra; letI := c.hom.toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid R' M) T := by
  algebraize [a.hom, b.hom, c.hom, d.hom, (a ≫ c).hom]
  have : IsScalarTower R R' T := .of_algebraMap_eq' rfl
  have : IsScalarTower R S' T := .of_algebraMap_eq' (by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      ← CommRingCat.hom_comp, h.w, CommRingCat.hom_comp])
  exact (Algebra.isLocalization_iff_isPushout M S').mpr
    (CommRingCat.isPushout_iff_isPushout.mp h)

/-- The quotient square of an algebra map is a pushout when the target ideal is the
extended ideal and the specified quotient homomorphism agrees on representatives. -/
theorem isPushout_quotient {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (P : Ideal A) (Q : Ideal B) (hQ : P.map (algebraMap A B) = Q)
    (q : A ⧸ P →+* B ⧸ Q) (hq : ∀ a, q (Ideal.Quotient.mk P a) =
      Ideal.Quotient.mk Q (algebraMap A B a)) :
    IsPushout (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (Ideal.Quotient.mk P))
      (CommRingCat.ofHom (Ideal.Quotient.mk Q)) (CommRingCat.ofHom q) := by
  subst Q
  have eq : q = algebraMap (A ⧸ P) (B ⧸ P.map (algebraMap A B)) := by
    apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun a ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]
    exact hq a
  rw [eq]
  exact CommRingCat.isPushout_iff_isPushout.mpr (TauCeti.quotient_map_isPushout B P)

end CommRingCat
