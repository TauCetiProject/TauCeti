/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Sections and algebra-valued points over an affine base

The self-algebra of a commutative ring `R` gives the tensor unit over `Spec R`
(`Scheme.Spec_asOver_self_eq_tensorUnit`). For a monoid scheme over this base,
`specSectionsMulEquiv` identifies its monoid of sections with its monoid of
`R`-valued points. `algSpec` maps rational points as composition of the corresponding
algebra maps does.

## Main results

* `AlgebraicGeometry.specSectionsMulEquiv`: sections of a monoid scheme over `Spec R` and its
  points with values in the identity `R`-algebra.
* `TauCeti.comp_algSpec_map_eq_of_comp_eq`: if `p` is the composite of `t` with `p'`, then `Spec t`
  maps the rational point of `p'` to the rational point of `p`.
* `AlgHom.toSection`, `AlgHom.toUnit_comp_toSection` and `AlgHom.toSection_bijective` identify
  the sections of `Spec A` over `Spec R` with the algebra maps `A → R`.
* `AlgHom.toUnit_algSpec_comp_toSection`: the base change of such a section to an `R`-algebra.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj

universe u

namespace AlgebraicGeometry

variable (R : Type u) [CommRing R]

/-- The affine scheme `Spec R` over itself via its self-algebra is the tensor unit
in the category of schemes over `Spec R`. -/
theorem Scheme.Spec_asOver_self_eq_tensorUnit :
    (Spec (.of R)).asOver (Spec (.of R)) = 𝟙_ (Over (Spec (.of R))) := by
  simp only [Scheme.asOver, OverClass.asOver, specOverSpec_over, Algebra.algebraMap_self,
    CommRingCat.ofHom_id, Spec.map_id]
  exact congrArg Over.mk (Over.tensorUnit_hom (X := Spec (.of R))).symm

variable (G : Over (Spec (.of R))) [MonObj G]

/-- The sections of a monoid scheme over `Spec R` are its points with values in
the identity `R`-algebra. -/
noncomputable def specSectionsMulEquiv :
    (𝟙_ (Over (Spec (.of R))) ⟶ G) ≃* ((Spec (.of R)).asOver (Spec (.of R)) ⟶ G) :=
  ((yonedaMonObj G).mapIso
    (eqToIso (Scheme.Spec_asOver_self_eq_tensorUnit R)).op).monCatIsoToMulEquiv

/-- Evaluation on the self-algebra precomposes a section with the map to the tensor unit. -/
@[simp]
theorem specSectionsMulEquiv_apply (x : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    specSectionsMulEquiv R G x = toUnit _ ≫ x := by
  let e := eqToIso (Scheme.Spec_asOver_self_eq_tensorUnit R)
  have h := (yonedaMonObj G).mapIso_hom e.op
  simp only [Iso.op_hom, yonedaMonObj_map, Quiver.Hom.unop_op] at h
  -- The multiplicative equivalence evaluates the forward monoid homomorphism.
  exact (congrArg (fun f ↦ f.hom x) h).trans
    (congrArg (· ≫ x) (toUnit_unique e.hom (toUnit _)))

/-- A section is recovered from its evaluation on the self-algebra. -/
@[simp]
theorem specSectionsMulEquiv_symm_toUnit_comp (x : 𝟙_ (Over (Spec (.of R))) ⟶ G) :
    (specSectionsMulEquiv R G).symm (toUnit _ ≫ x) = x := by
  rw [← specSectionsMulEquiv_apply R, MulEquiv.symm_apply_apply]

/-- The section associated to a point recovers it on the self-algebra. -/
@[simp]
theorem toUnit_comp_specSectionsMulEquiv_symm
    (x : (Spec (.of R)).asOver (Spec (.of R)) ⟶ G) :
    toUnit _ ≫ (specSectionsMulEquiv R G).symm x = x := by
  rw [← specSectionsMulEquiv_apply R, MulEquiv.apply_symm_apply]

end AlgebraicGeometry

namespace AlgHom

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The section of `Spec A` over `Spec R` that a homomorphism `A → R` of algebras gives. -/
noncomputable def toSection (q : A →ₐ[R] R) :
    𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) :=
  inv (toUnit ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R)))) ≫
    (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op

/-- The section of `q` is the spectrum of `q`, up to the isomorphism of `Spec R` with the unit. -/
@[reassoc (attr := simp)]
theorem toUnit_comp_toSection (q : A →ₐ[R] R) :
    toUnit ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))) ≫ q.toSection =
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op := by
  rw [toSection, IsIso.hom_inv_id_assoc]

/-- The base change of the section of `q` to an `R`-algebra `B` is the spectrum of `A → R → B`. For
`B = R`, `simp` uses `AlgHom.toUnit_comp_toSection` instead. -/
@[reassoc (attr := simp low)]
theorem toUnit_algSpec_comp_toSection {B : Type u} [CommRing B] [Algebra R B] (q : A →ₐ[R] R) :
    toUnit ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R B))) ≫ q.toSection =
      (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom ((Algebra.ofId R B).comp q)).op := by
  rw [CommAlgCat.ofHom_comp, op_comp, Functor.map_comp, ← toUnit_comp_toSection, comp_toUnit_assoc]

/-- Each section of `Spec A` over `Spec R` is the section of exactly one homomorphism `A → R`. -/
theorem toSection_bijective :
    Function.Bijective (toSection : (A →ₐ[R] R) → (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)))) := by
  let e := (algSpecHomEquivAlgHom (R := CommRingCat.of R) (CommAlgCat.of R A)
    (CommAlgCat.of R R)).symm.trans (asIso (toUnit
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))))).homFromEquiv
  have he : toSection = ⇑e := by
    funext q
    dsimp only [e]
    rw [toSection, Equiv.trans_apply, algSpecHomEquivAlgHom_symm_apply,
      Iso.homFromEquiv_apply, asIso_inv]
  rw [he]
  exact e.bijective

end AlgHom

namespace TauCeti

open _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R]

/-- Let the rational points `x` and `x'` of `Spec A` and `Spec A'` correspond to the algebra maps
`p` and `p'`. If `p` is the composite of `t : A ⟶ A'` with `p'`, then `Spec t` maps `x'` to `x`. -/
lemma comp_algSpec_map_eq_of_comp_eq {A A' : CommAlgCat.{u} R} {t : A ⟶ A'} {p : A ⟶ .of R R}
    {p' : A' ⟶ .of R R} (h : t ≫ p' = p)
    {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ (algSpec (CommRingCat.of R)).obj (op A)}
    {x' : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ (algSpec (CommRingCat.of R)).obj (op A')}
    (hx : toUnit ((algSpec (CommRingCat.of R)).obj (op (.of R R))) ≫ x =
      (algSpec (CommRingCat.of R)).map p.op)
    (hx' : toUnit ((algSpec (CommRingCat.of R)).obj (op (.of R R))) ≫ x' =
      (algSpec (CommRingCat.of R)).map p'.op) :
    x' ≫ (algSpec (CommRingCat.of R)).map t.op = x := by
  refine (cancel_epi (toUnit ((algSpec (CommRingCat.of R)).obj (op (.of R R))))).1
    (Eq.trans ?_ hx.symm)
  rw [← Category.assoc, hx']
  exact ((algSpec (CommRingCat.of R)).map_comp _ _).symm.trans
    (congrArg (fun q : A ⟶ .of R R ↦ (algSpec (CommRingCat.of R)).map q.op) h)

end TauCeti

namespace AlgHom

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

section Section

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The morphism of schemes under the section of `q` is the spectrum of `q`. -/
@[simp]
theorem toSection_left (q : A →ₐ[R] R) :
    q.toSection.left = Spec.map (CommRingCat.ofHom (q : A →+* R)) := by
  have h := congrArg Over.Hom.left q.toUnit_comp_toSection
  rw [Over.comp_left, algSpec_map_left, Over.toUnit_left] at h
  -- Expose the ring map of `q` in the under-category projection left by `algSpec_map_left`.
  simp only [commAlgCatEquivUnder, Quiver.Hom.unop_op, CommAlgCat.hom_ofHom,
    AlgHom.toUnder, Under.homMk_right] at h
  -- The structure morphism of `Spec R` over itself is `Spec.map` of `algebraMap R R`, which is the
  -- identity by definition.
  have h₁ : ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R R))).hom = 𝟙 _ :=
    Spec.map_id (CommRingCat.of R)
  rw [h₁] at h
  exact (Category.id_comp _).symm.trans h

/-- The section of a composite `A → B → R` is the image of the section of `B → R`. -/
theorem toSection_comp (q : B →ₐ[R] R) (f : A →ₐ[R] B) :
    (q.comp f).toSection =
      q.toSection ≫ (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op :=
  (comp_algSpec_map_eq_of_comp_eq R (t := CommAlgCat.ofHom f)
    (p := CommAlgCat.ofHom (q.comp f)) (p' := CommAlgCat.ofHom q)
    (CommAlgCat.ofHom_comp f q).symm (q.comp f).toUnit_comp_toSection q.toUnit_comp_toSection).symm

end Section

end AlgHom
