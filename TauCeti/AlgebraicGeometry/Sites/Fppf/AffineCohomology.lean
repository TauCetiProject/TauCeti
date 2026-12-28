/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Fppf
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology

/-!
# Fppf cohomology over an affine base on the affine fppf site

Let `R` be a commutative ring in `Type u`. Relative spectra `algSpec` make the affine fppf site
`(CommAlgCat R)ᵒᵖ` a dense subsite of the big fppf site of `Spec R`, so abelian sheaves on the two
sites are equivalent (`TauCeti.CommAlgCat.fppfSheafEquiv`), by restriction `F ↦ F(Spec -)`. This
file deduces that the fppf cohomology of an affine scheme can be computed on the affine site: for
an `R`-algebra `A` and an abelian sheaf `F` on the big fppf site of `Spec R`,

`Hⁿ_fppf(Spec A, F) = Extⁿ(ℤ_A, F(Spec -))`,

where `ℤ_A` is the free abelian sheaf on `A` on the affine site. The identification is natural in
`A` and in `F` and commutes with the connecting maps of the long exact sequences; in degree zero it
is the identity of `F(Spec A)`. The right-hand side is the form in which
`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.flatCohomology` is defined.

## Main declarations

* `AlgebraicGeometry.Scheme.fppfCohomology.algSpecEquiv`: the comparison of
  `Hⁿ_fppf(Spec A, F)` with `Ext` on the affine site;
* `AlgebraicGeometry.Scheme.fppfCohomology.zeroEquiv_algSpecEquiv`: its value in degree zero;
* `AlgebraicGeometry.Scheme.fppfCohomology.algSpecEquiv_restrict`,
  `fppfCohomology.algSpecEquiv_map` and `fppfCohomology.algSpecEquiv_δ`: its naturality in `A` and
  in `F`, and its compatibility with the connecting maps;
* `TauCeti.CommAlgCat.subsingleton_ext_uliftFreeYonedaSheaf`: over the zero algebra, the cohomology
  of every abelian sheaf on the affine site vanishes.
-/

public section

universe w u

open CategoryTheory Limits Opposite Abelian TauCeti TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme.fppfCohomology

noncomputable section

variable {R : Type u} [CommRing R]
  [HasExt.{w} (Sheaf (CommAlgCat.fppfTopology R) AddCommGrpCat.{u + 1})]

/-- **Fppf cohomology on the affine fppf site.** For an `R`-algebra `A` and an abelian sheaf `F` on
the big fppf site of `Spec R`, the group `Hⁿ_fppf(Spec A, F)` is `Extⁿ`, on the affine fppf site of
`R`, from the free abelian sheaf on `A` to the restriction of `F` along `algSpec`. -/
def algSpecEquiv (F : Sheaf (fppfTopology.over (Spec (.of R))) AddCommGrpCat.{u + 1})
    (A : CommAlgCat.{u} R) (n : ℕ) :
    fppfCohomology F ((algSpec (.of R)).obj (op A)) n ≃+
      Ext.{w} ((uliftFreeYonedaSheafFunctor.{u + 1} (CommAlgCat.fppfTopology R)).obj (op A))
        (((algSpec (.of R)).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R)))).obj F) n :=
  AddEquiv.ofBijective
    ((algSpec (.of R)).extUliftFreeYonedaSheafPushforward.{w, u + 1, u + 1}
      (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R))) F (op A) n)
    (((algSpec (.of R)).sheafPushforwardContinuous AddCommGrpCat.{u + 1} (CommAlgCat.fppfTopology R)
      (fppfTopology.over (Spec (.of R)))).asEquivalence.symm.toAdjunction
        |>.extUliftFreeYonedaSheafPushforward_bijective F (op A) n)

variable {F G : Sheaf (fppfTopology.over (Spec (.of R))) AddCommGrpCat.{u + 1}}

/-- The comparison with the affine fppf site restricts a class along `algSpec`. -/
lemma algSpecEquiv_apply {A : CommAlgCat.{u} R} {n : ℕ}
    (x : fppfCohomology F ((algSpec (.of R)).obj (op A)) n) :
    algSpecEquiv.{w} F A n x =
      (algSpec (.of R)).extUliftFreeYonedaSheafPushforward.{w, u + 1, u + 1}
        (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R))) F (op A) n x :=
  (rfl)

/-- The comparison with the affine fppf site commutes with composition with `Ext` classes of
coefficient sheaves, which are restricted to the affine site. -/
lemma algSpecEquiv_comp {A : CommAlgCat.{u} R} {n p m : ℕ}
    (x : fppfCohomology F ((algSpec (.of R)).obj (op A)) n) (β : Ext.{u + 1} F G p)
    (h : n + p = m) :
    algSpecEquiv.{w} G A m (x.comp β h) =
      (algSpecEquiv.{w} F A n x).comp
        (β.mapExactFunctor ((algSpec (.of R)).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R))))) h := by
  rw [algSpecEquiv_apply, algSpecEquiv_apply]
  exact (algSpec (.of R)).extUliftFreeYonedaSheafPushforward_comp.{w, u + 1, u + 1}
    (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R))) x β h

/-- In degree zero, the comparison with the affine fppf site is the identity of `F(Spec A)`. -/
@[simp]
lemma zeroEquiv_algSpecEquiv {A : CommAlgCat.{u} R}
    (x : fppfCohomology F ((algSpec (.of R)).obj (op A)) 0) :
    extZeroUliftFreeYonedaSheafEquiv.{w, u + 1}
        (((algSpec (.of R)).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R)))).obj F) (op A)
        (algSpecEquiv.{w} F A 0 x) =
      zeroEquiv F ((algSpec (.of R)).obj (op A)) x := by
  rw [algSpecEquiv_apply, zeroEquiv_apply]
  exact (algSpec (.of R)).extZeroUliftFreeYonedaSheafEquiv_extUliftFreeYonedaSheafPushforward.{w,
    u + 1, u + 1} (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R))) x

/-- The comparison with the affine fppf site is natural in the algebra: restriction along
`Spec B ⟶ Spec A` is precomposition with the map of free abelian sheaves induced by `A ⟶ B`. -/
lemma algSpecEquiv_restrict {A B : CommAlgCat.{u} R} (f : A ⟶ B) {n : ℕ}
    (x : fppfCohomology F ((algSpec (.of R)).obj (op A)) n) :
    algSpecEquiv.{w} F B n (restrict F ((algSpec (.of R)).map f.op) n x) =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{u + 1} (CommAlgCat.fppfTopology R)).map f.op)).comp
        (algSpecEquiv.{w} F A n x) (zero_add n) := by
  rw [restrict_apply, algSpecEquiv_apply, algSpecEquiv_apply]
  exact (algSpec (.of R)).extUliftFreeYonedaSheafPushforward_mk₀_map_comp.{w, u + 1, u + 1}
    (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R))) f.op x

/-- The comparison with the affine fppf site is natural in the coefficient sheaf. -/
lemma algSpecEquiv_map (φ : F ⟶ G) {A : CommAlgCat.{u} R} {n : ℕ}
    (x : fppfCohomology F ((algSpec (.of R)).obj (op A)) n) :
    algSpecEquiv.{w} G A n (map φ _ n x) =
      (algSpecEquiv.{w} F A n x).comp
        (Ext.mk₀ (((algSpec (.of R)).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R)))).map φ))
        (add_zero n) := by
  rw [map_apply, algSpecEquiv_comp, Ext.mapExactFunctor_mk₀]

/-- The comparison with the affine fppf site commutes with the connecting maps of the long exact
sequences. -/
lemma algSpecEquiv_δ
    {E : ShortComplex (Sheaf (fppfTopology.over (Spec (.of R))) AddCommGrpCat.{u + 1})}
    (hE : E.ShortExact) {A : CommAlgCat.{u} R} {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : fppfCohomology E.X₃ ((algSpec (.of R)).obj (op A)) n₀) :
    algSpecEquiv.{w} E.X₁ A n₁ (δ hE _ h x) =
      (algSpecEquiv.{w} E.X₃ A n₀ x).comp
        (hE.map_of_exact ((algSpec (.of R)).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          (CommAlgCat.fppfTopology R) (fppfTopology.over (Spec (.of R))))).extClass h := by
  rw [δ_apply, algSpecEquiv_comp, Ext.mapExactFunctor_extClass]

end

end AlgebraicGeometry.Scheme.fppfCohomology

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]
  [HasExt.{w} (Sheaf (fppfTopology R) AddCommGrpCat.{u + 1})]

/-- **The zero algebra has no cohomology on the affine fppf site**: if `A = 0`, then
`Extⁿ(ℤ_A, F) = 0` for every abelian sheaf `F` and every `n`. Under
`AlgebraicGeometry.Scheme.fppfCohomology.algSpecEquiv` this is the vanishing of the fppf cohomology
of the empty scheme. -/
instance subsingleton_ext_uliftFreeYonedaSheaf
    (F : Sheaf (fppfTopology R) AddCommGrpCat.{u + 1}) (A : CommAlgCat.{u} R) [Subsingleton A]
    (n : ℕ) :
    Subsingleton
      (Ext.{w} ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology R)).obj (op A)) F n) :=
  TauCeti.subsingleton_ext_of_isZero_left
    (isZero_uliftFreeYonedaSheaf_of_bot_mem _ (bot_mem_fppfTopology A)) F n

end TauCeti.CommAlgCat
