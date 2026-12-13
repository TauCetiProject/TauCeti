/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Quotient maps of bundled commutative algebras

For an ideal `I` of a commutative `R`-algebra `A`, the quotient map `A ⟶ A ⧸ I` in
`CommAlgCat R` is `CommAlgCat.quotientMk I`; it extends ideals as `Ideal.Quotient.mk I`
(`CommAlgCat.ideal_map_quotientMk`). It is an epimorphism, since algebra maps out of
`A ⧸ I` are determined by their composite with it (`Ideal.Quotient.algHom_ext`), and an algebra
map killing `I` factors through it as `CommAlgCat.quotientLift`. For ideals
`I ≤ J`, `CommAlgCat.quotientMk_comp_quotientMk_comp_hom` factors `quotientMk J` through
`quotientMk I` and Mathlib's third isomorphism theorem `DoubleQuot.quotQuotEquivQuotOfLEₐ`.

We also record the field criterion `Ideal.map_eq_top_iff_forall_isField_not_le_ker`: the image of an
ideal `I` of `A` along `φ : A ⟶ B` generates the unit ideal of `B` if and only if no morphism from
`B` to a field kills `I`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/General/Geometry/EtaleCharts.lean` (`New.Variety.map_eq_top_iff_forall_isField`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted and generalized to arbitrary commutative base
  rings and universes.
-/

public section

open CategoryTheory

universe u v

namespace CommAlgCat

variable {R : Type u} [CommRing R] {A : CommAlgCat.{v} R}

/-- The quotient map `A ⟶ A ⧸ I` in `CommAlgCat R`. -/
def quotientMk (I : Ideal A) : A ⟶ of R (A ⧸ I) :=
  ofHom (Ideal.Quotient.mkₐ R I)

/-- The underlying algebra map of `A ⟶ A ⧸ I` is `Ideal.Quotient.mkₐ`. -/
@[simp]
lemma hom_quotientMk (I : Ideal A) : (quotientMk I).hom = Ideal.Quotient.mkₐ R I := (rfl)

/-- The quotient map `A ⟶ A ⧸ J` extends ideals as `Ideal.Quotient.mk J` does. -/
lemma ideal_map_quotientMk (I J : Ideal A) :
    I.map (quotientMk J).hom = I.map (Ideal.Quotient.mk J) := by
  rw [hom_quotientMk, ← Ideal.map_coe, ← AlgHom.toRingHom_eq_coe, Ideal.Quotient.mkₐ_toRingHom]

/-- The quotient map `A ⟶ A ⧸ I` sends `a` to its class. -/
lemma quotientMk_apply (I : Ideal A) (a : A) : (quotientMk I).hom a = Ideal.Quotient.mk I a :=
  (rfl)

/-- Morphisms out of `A ⧸ I` are determined by their composite with `A ⟶ A ⧸ I`. -/
instance (I : Ideal A) : Epi (quotientMk I) :=
  ⟨fun _ _ h ↦ hom_ext (Ideal.Quotient.algHom_ext R (by simpa using congrArg Hom.hom h))⟩

/-- The map `A ⧸ I ⟶ B` induced by an algebra map `φ : A ⟶ B` killing `I`. -/
noncomputable def quotientLift {I : Ideal A} {B : CommAlgCat.{v} R} (φ : A ⟶ B)
    (hφ : ∀ a ∈ I, φ.hom a = 0) : of R (A ⧸ I) ⟶ B :=
  ofHom (Ideal.Quotient.liftₐ I φ.hom hφ)

/-- The underlying algebra map of `quotientLift φ hφ` is `Ideal.Quotient.liftₐ`. -/
@[simp]
lemma hom_quotientLift {I : Ideal A} {B : CommAlgCat.{v} R} (φ : A ⟶ B)
    (hφ : ∀ a ∈ I, φ.hom a = 0) : (quotientLift φ hφ).hom = Ideal.Quotient.liftₐ I φ.hom hφ :=
  (rfl)

/-- `quotientLift φ hφ` sends the class of `a` to `φ a`. Not `@[simp]`: `hom_quotientLift` and
`Ideal.Quotient.liftₐ_apply` already simplify its left-hand side. -/
lemma quotientLift_apply {I : Ideal A} {B : CommAlgCat.{v} R} (φ : A ⟶ B)
    (hφ : ∀ a ∈ I, φ.hom a = 0) (a : A) :
    (quotientLift φ hφ).hom (Ideal.Quotient.mk I a) = φ.hom a :=
  (rfl)

/-- `quotientLift φ hφ` extends `φ` along the quotient map. -/
@[reassoc (attr := simp)]
lemma quotientMk_comp_quotientLift {I : Ideal A} {B : CommAlgCat.{v} R} (φ : A ⟶ B)
    (hφ : ∀ a ∈ I, φ.hom a = 0) : quotientMk I ≫ quotientLift φ hφ = φ := by
  apply hom_ext
  rw [hom_comp, hom_quotientMk, hom_quotientLift, Ideal.Quotient.liftₐ_comp]

/-- For ideals `I ≤ J`, the quotient map by `J` is the quotient map by `I`, followed by the
quotient map by the image of `J`, followed by the third isomorphism theorem. -/
lemma quotientMk_comp_quotientMk_comp_hom {I J : Ideal A} (h : I ≤ J) :
    quotientMk I ≫ quotientMk (A := of R (A ⧸ I)) (J.map (Ideal.Quotient.mk I)) ≫
      (isoMk (DoubleQuot.quotQuotEquivQuotOfLEₐ R h)).hom = quotientMk J := by
  ext a
  simpa using
    AlgHom.congr_fun (DoubleQuot.quotQuotEquivQuotOfLEₐ_comp_mkₐ R h) (Ideal.Quotient.mk I a)

end CommAlgCat

/-- The image of an ideal `I` of `A` under `φ : A ⟶ B` generates the unit ideal of `B` if and only
if no morphism from `B` to a field kills `I`. -/
lemma Ideal.map_eq_top_iff_forall_isField_not_le_ker {R : Type u} [CommRing R]
    {A B : CommAlgCat.{v} R} (I : Ideal A) (φ : A ⟶ B) :
    I.map (φ.hom : A →+* B) = ⊤ ↔
      ∀ (K : CommAlgCat.{v} R) (ψ : B ⟶ K), IsField K →
        ¬ I ≤ RingHom.ker ((φ ≫ ψ).hom : A →+* K) := by
  have hmap (K : CommAlgCat.{v} R) (ψ : B ⟶ K) :
      I.map ((φ ≫ ψ).hom : A →+* K) = (I.map (φ.hom : A →+* B)).map (ψ.hom : B →+* K) := by
    rw [CommAlgCat.hom_comp, Ideal.map_mapₐ]
  constructor
  · intro h_top K ψ hK
    let _ : Field K := hK.toField
    rw [← Ideal.map_eq_bot_iff_le_ker, hmap, h_top, Ideal.map_top]
    exact top_ne_bot
  · intro h_fields
    by_contra h_ne
    obtain ⟨m, hm, h_le⟩ := Ideal.exists_le_maximal _ h_ne
    refine h_fields (CommAlgCat.of R (B ⧸ m)) (CommAlgCat.quotientMk m)
      (Ideal.Quotient.field m).toIsField ?_
    rw [← Ideal.map_eq_bot_iff_le_ker, hmap, CommAlgCat.hom_quotientMk]
    exact Ideal.map_mk_eq_bot_of_le h_le
