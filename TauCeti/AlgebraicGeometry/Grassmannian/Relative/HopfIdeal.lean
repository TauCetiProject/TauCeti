/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.HopfIdeal
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Comap.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.IdealLocus
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.IdealLocus.BaseChange
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pullback.Sections
public import TauCeti.Algebra.Bialgebra.BaseChange

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances

/-!
# The closed subscheme of Hopf ideals in the relative Grassmannian

Let `E` be a quasi-coherent `𝒪_X`-module on a scheme `X` whose sections over the affine opens are
Hopf algebras, compatibly with restriction: for each affine open `U` a Hopf algebra `H U` over
`Γ(X, U)` with a linear equivalence `e U : Γ(E, U) ≃ H U`, and for affine opens `V ≤ U` an
isomorphism of bialgebras `φ h : Γ(X, V) ⊗[Γ(X, U)] H U ≃ H V` extending the restriction of
sections. The motivating example is the pushforward `π_* 𝒪_G` of the structure sheaf of an affine
group scheme `π : G ⟶ X`, whose sections over `U` are the coordinate Hopf algebra of `π⁻¹ U`. The
example treated here is the pullback `f^* H~` of a Hopf algebra `H` over `R` along
`f : X ⟶ Spec R`, the case of the base change of `Spec H` to `X`: its sections over `U` are
`Γ(X, U) ⊗[R] H`, and restriction is the bialgebra isomorphism comparing the two-step and one-step
base changes of `H`.

This file cuts out the closed subscheme of the relative Grassmannian `G(k, E)` over which the
universal submodule is a Hopf ideal (`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus`).
Over each affine open `U`, the condition is Tau Ceti's closed condition
`Module.Grassmannian.hopfIdealLocus` on the points of the Grassmannian of `H U`, read through
`e U`. Being a Hopf ideal is preserved by the comparison of the Grassmannians of `Γ(E, V)` and
`Γ(E, U)` because `φ h` is an isomorphism of bialgebras
(`IsBaseChange.hopfIdealLocus_grassmannianEquiv`), so these conditions glue along the affine opens
of `X` (`AlgebraicGeometry.Scheme.Modules.grassmannianIdealLocus`). Its part over an affine open
`U` is the closed subscheme of Hopf ideals `Module.Grassmannian.schemeHopfIdealLocus` of the
Grassmannian scheme of `H U`, transported along the isomorphism `G(k, Γ(E, U)) ≅ G(k, H U)`
induced by `e U`.

For `E` of finite type the closed subscheme is proper over `X`, as a closed subscheme of the
relative Grassmannian, which is proper
(`AlgebraicGeometry.Scheme.Modules.isProper_grassmannianToBase`); instance inference finds this.
If `E` is of finite presentation, the Hopf-ideal locus is of finite presentation over `X`
(`AlgebraicGeometry.Scheme.Modules.locallyOfFinitePresentation_subschemeι_grassmannianHopfIdealLocus_toBase`).

The Hopf-ideal locus commutes with arbitrary base change `f : Y ⟶ X`, provided the Hopf algebra
structures on the sections of `E` and of `f^* E` are compatible: for affine opens `V ≤ f⁻¹ U`, the
pullback of sections `Γ(E, U) → Γ(f^* E, V)`, read through the identifications with `H U` and
`H' V`, extends to an isomorphism of bialgebras `ψ h : Γ(Y, V) ⊗[Γ(X, U)] H U ≃ H' V`. Then the
Hopf-ideal locus of `G(k, f^* E)` is the inverse image of that of `G(k, E)` along the base change
comparison `G(k, f^* E) ⟶ G(k, E)`, hence its fibre product with `Y` over `X`. This is the base
change theorem for closed loci of the relative Grassmannian
(`AlgebraicGeometry.Scheme.Hom.comap_pullbackGrassmannianHom_grassmannianIdealLocus`), applied
with `IsBaseChange.hopfIdealLocus_grassmannianCongr_grassmannianEquiv` for `ψ h`. The motivating
example is the base change `G ×_X Y` of an affine group scheme `π : G ⟶ X`, whose function algebra
is `f^* π_* 𝒪_G` because direct image along an affine morphism commutes with base change
(`CategoryTheory.IsPullback.pullbackPushforwardUnitIso`); the isomorphisms `ψ h` for that example
are constructed in `TauCeti.AlgebraicGeometry.Grassmannian.Relative.GroupScheme.BaseChange`.

The Hopf-ideal locus is also compatible with isomorphisms of modules: for `p : E' ≅ E`, the closed
immersion `G(k, E) ⟶ G(k, E')` induced by `p`, an isomorphism, carries the Hopf-ideal locus of
`G(k, E)` to that of `G(k, E')` for the Hopf algebra structures transported along `p`
(`AlgebraicGeometry.Scheme.Modules.comap_grassmannianComap_grassmannianHopfIdealLocus`). On the
part over an affine open `U`, the morphism induced by `p` is the isomorphism of Grassmannians
induced by the inverse of the sections of `p`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus E k H e φ hφ`: the closed
  subscheme of Hopf ideals in the relative Grassmannian `G(k, E)`.
* `AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocus f H k`: the closed
  subscheme of Hopf ideals in `G(k, f^* H~)` for a Hopf algebra `H` over `R`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.comap_grassmannianι_grassmannianHopfIdealLocus`: its inverse
  image on the part `G(k, Γ(E, U))` over an affine open `U` is the closed subscheme of Hopf ideals
  of `G(k, H U)`, transported along `e U`.
* `AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianHopfIdealLocus_fromSpec`: its part over
  an affine open `U` is the closed subscheme of Hopf ideals of `G(k, H U)`, over `Spec Γ(X, U)`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff`:
  **the universal property on points**; the morphism from `Spec A` classifying a point `N` over
  an affine open `U` factors through the closed subscheme exactly when the image of `N` in
  `A ⊗[Γ(X, U)] H U` underlies a two-sided Hopf ideal.
* `AlgebraicGeometry.Scheme.Hom.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus` and
  `AlgebraicGeometry.Scheme.Hom.isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus`:
  **base change of the Hopf-ideal locus** along `f : Y ⟶ X`, for compatible Hopf algebra
  structures on the sections of `E` and of `f^* E`.
* `AlgebraicGeometry.Scheme.Modules.comap_grassmannianComap_grassmannianHopfIdealLocus`: the
  Hopf-ideal locus along an isomorphism of modules.
* `AlgebraicGeometry.Scheme.Hom.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm`:
  the sections `Γ(X, U) ⊗[R] H` of `f^* H~` are compatible with restriction;
  `AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff`
  is the universal property on points in that case.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.1 and §6.5, for finite
  locally free subgroup schemes and their parameter scheme.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7 and
  (9.9.4.1), for closed conditions on the Grassmannian and its base change.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian
  Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) (k : ℕ)
  (H : X.affineOpens → Type u) [∀ U, Ring (H U)] [∀ U, HopfAlgebra Γ(X, U.val) (H U)]
  (e : ∀ U : X.affineOpens, Γ(E, U.val) ≃ₗ[Γ(X, U.val)] H U)
  (φ : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
    letI := restrictionAlgebra h
    Γ(X, V.val) ⊗[Γ(X, U.val)] H U ≃ₐc[Γ(X, V.val)] H V)
  (hφ : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val) (s : Γ(E, U.val)),
    letI := restrictionAlgebra h
    φ h (1 ⊗ₜ e U s) = e V (E.presheaf.map (homOfLE h).op s))

section

variable [E.IsQuasicoherent]

/-- The closed condition over an affine open `U`: the ideal cutting out the Hopf ideals of
`A ⊗[Γ(X, U)] H U`, at the image of a point under `A ⊗[Γ(X, U)] Γ(E, U) ≃ A ⊗[Γ(X, U)] H U`. -/
private noncomputable def hopfPointIdeal (U : X.affineOpens) {A : Type u} [CommRing A]
    [Algebra Γ(X, U.val) A] (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)) : Ideal A :=
  (((e U).baseChange Γ(X, U.val) A _ _).grassmannianCongr N).hopfIdealLocus

omit [E.IsQuasicoherent] in
private theorem hopfPointIdeal_map (U : X.affineOpens) {A B : Type u} [CommRing A]
    [Algebra Γ(X, U.val) A] [CommRing B] [Algebra Γ(X, U.val) B] (f : A →ₐ[Γ(X, U.val)] B)
    (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)) :
    hopfPointIdeal E k H e U (map f N) = Ideal.map f (hopfPointIdeal E k H e U N) := by
  rw [hopfPointIdeal, hopfPointIdeal, ← map_grassmannianCongr_baseChange, hopfIdealLocus_map]

include hφ in
/-- The closed conditions over affine opens `V ≤ U` are compatible: the restriction of sections,
read through `e U` and `e V`, extends to the bialgebra isomorphism `φ h`, so it preserves the
locus of Hopf ideals. -/
private theorem hopfPointIdeal_restrict {U V : X.affineOpens} (h : V.val ≤ U.val) :
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    ∀ {A : Type u} [CommRing A] [Algebra Γ(X, V.val) A] [Algebra Γ(X, U.val) A]
      [IsScalarTower Γ(X, U.val) Γ(X, V.val) A] (N : G(k, A ⊗[Γ(X, V.val)] Γ(E, V.val); A)),
      hopfPointIdeal E k H e U ((E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).grassmannianEquiv A N) = hopfPointIdeal E k H e V N := by
  let := restrictionAlgebra h
  let := restrictionModule E h
  have := isScalarTower_restriction E h
  intro A _ _ _ _ N
  exact (E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
    fun _ ↦ rfl).hopfIdealLocus_grassmannianCongr_grassmannianEquiv (e U) (e V) (φ h)
    (fun s ↦ by simpa using hφ h s) N

/-- The **closed subscheme of Hopf ideals in the relative Grassmannian** `G(k, E)` of a
quasi-coherent sheaf `E` whose sections over the affine opens `U` are identified with Hopf
algebras `H U` by `e U`, compatibly with restriction (`φ`, `hφ`). Its part over an affine open `U`
is the closed subscheme of Hopf ideals of the Grassmannian of `H U`
(`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianHopfIdealLocus_fromSpec`), and a point
over `U` lies in it exactly when it is a two-sided Hopf ideal of `A ⊗[Γ(X, U)] H U`
(`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff`). -/
noncomputable def grassmannianHopfIdealLocus : (grassmannian E k).IdealSheafData :=
  grassmannianIdealLocus E (fun U _ _ _ N ↦ hopfPointIdeal E k H e U N)
    (fun U _ _ _ _ _ _ f N ↦ hopfPointIdeal_map E k H e U f N)
    (fun h ↦ hopfPointIdeal_restrict E k H e φ hφ h)

/-- The inverse image of `grassmannianHopfIdealLocus` on the part `G(k, Γ(E, U))` of the relative
Grassmannian over an affine open `U` is the closed subscheme of Hopf ideals of `G(k, H U)`,
transported along the isomorphism `G(k, Γ(E, U)) ≅ G(k, H U)` induced by `e U`. -/
@[simp]
theorem comap_grassmannianι_grassmannianHopfIdealLocus (U : X.affineOpens) :
    (grassmannianHopfIdealLocus E k H e φ hφ).comap (grassmannianι E k U) =
      (schemeHopfIdealLocus Γ(X, U.val) (H U) k).comap
        (schemeIsoOfLinearEquiv k (e U)).hom := by
  rw [comap_schemeIsoOfLinearEquiv_hom_schemeHopfIdealLocus]
  exact comap_grassmannianι_grassmannianIdealLocus E _ _ (hopfPointIdeal_restrict E k H e φ hφ) U

/-- Transporting the affine chart of the relative Hopf-ideal locus to `G(k, H U)` gives the
affine Hopf-ideal locus of `H U`. -/
theorem comap_schemeIsoOfLinearEquiv_inv_grassmannianι_grassmannianHopfIdealLocus
    (U : X.affineOpens) :
    (grassmannianHopfIdealLocus E k H e φ hφ).comap
        ((schemeIsoOfLinearEquiv k (e U)).inv ≫ grassmannianι E k U) =
      schemeHopfIdealLocus Γ(X, U.val) (H U) k := by
  rw [comap_comp, comap_grassmannianι_grassmannianHopfIdealLocus, ← comap_comp,
    Iso.inv_hom_id, comap_id]

/-- **The closed subscheme of Hopf ideals over an affine open.** For an affine open `U` of `X`, the
part of `grassmannianHopfIdealLocus` over `U` is the closed subscheme of Hopf ideals of the
Grassmannian scheme `G(k, H U)` over `Spec Γ(X, U)`: the square formed by `Spec Γ(X, U) ⟶ X` and
the structure morphisms of the two closed subschemes is a pullback square. -/
theorem isPullback_grassmannianHopfIdealLocus_fromSpec (U : X.affineOpens) :
    IsPullback
      (subschemeMap (schemeHopfIdealLocus Γ(X, U.val) (H U) k)
        (grassmannianHopfIdealLocus E k H e φ hφ)
        ((schemeIsoOfLinearEquiv k (e U)).inv ≫ grassmannianι E k U)
        (le_map_iff_comap_le.2
          (comap_schemeIsoOfLinearEquiv_inv_grassmannianι_grassmannianHopfIdealLocus
            E k H e φ hφ U).le))
      ((schemeHopfIdealLocus Γ(X, U.val) (H U) k).subschemeι ≫ toSpec Γ(X, U.val) (H U) k)
      ((grassmannianHopfIdealLocus E k H e φ hφ).subschemeι ≫ grassmannianToBase E k)
      U.property.fromSpec := by
  -- the isomorphism `G(k, H U) ≅ G(k, Γ(E, U))` lies over `Spec Γ(X, U)`
  have h₁ : IsPullback (schemeIsoOfLinearEquiv k (e U)).inv (toSpec Γ(X, U.val) (H U) k)
      (toSpec Γ(X, U.val) Γ(E, U.val) k) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id, schemeIsoOfLinearEquiv_inv,
      schemeIsoOfLinearEquiv_hom_toSpec]⟩
  refine isPullback_subschemeMap_of_eq ?_ ?_
  · exact (comap_schemeIsoOfLinearEquiv_inv_grassmannianι_grassmannianHopfIdealLocus
      E k H e φ hφ U).symm
  · simpa only [Category.id_comp] using
      h₁.paste_horiz (isPullback_grassmannianι_fromSpec E k U).flip

/-- **The universal property of `grassmannianHopfIdealLocus` on points.** For an affine open `U`
of `X`, a `Γ(X, U)`-algebra `A` and a point `N` of `G(k, A ⊗[Γ(X, U)] Γ(E, U); A)`, the morphism
`Spec A ⟶ G(k, E)` classifying `N` through the part over `U` factors through the closed subscheme
of Hopf ideals exactly when the image of `N` under `A ⊗[Γ(X, U)] Γ(E, U) ≃ A ⊗[Γ(X, U)] H U`
underlies a two-sided Hopf ideal. -/
theorem grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff (U : X.affineOpens) {A : Type u}
    [CommRing A] [Algebra Γ(X, U.val) A] (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)) :
    grassmannianHopfIdealLocus E k H e φ hφ ≤ (toSchemeHom N ≫ grassmannianι E k U).ker ↔
      ∃ I : Ideal (A ⊗[Γ(X, U.val)] H U),
        I.restrictScalars A = N.toSubmodule.map ((e U).baseChange Γ(X, U.val) A _ _).toLinearMap ∧
          I.IsTwoSided ∧ I.IsHopfIdeal A := by
  refine (grassmannianIdealLocus_le_ker_toSchemeHom_comp_iff E _ _
    (hopfPointIdeal_restrict E k H e φ hφ) U N).trans ?_
  rw [hopfPointIdeal, hopfIdealLocus_eq_bot_iff, LinearEquiv.toSubmodule_grassmannianCongr_apply]

end

/-- The relative Hopf-ideal locus of a finitely presented sheaf is of finite
presentation over the base. Together with its properness, this gives the finiteness properties
of the scheme parametrising finite locally free Hopf quotients. -/
instance locallyOfFinitePresentation_subschemeι_grassmannianHopfIdealLocus_toBase
    [E.IsFinitePresentation] :
    LocallyOfFinitePresentation
      ((grassmannianHopfIdealLocus E k H e φ hφ).subschemeι ≫ grassmannianToBase E k) := by
  refine locallyOfFinitePresentation_subschemeι_grassmannianIdealLocus_toBase E _
    (fun U ↦ hopfPointIdeal_map E k H e U) (hopfPointIdeal_restrict E k H e φ hφ) ?_
  intro U A _ _ N
  have := E.finitePresentation_sections_of_isAffineOpen U.val U.property
  have : Module.Finite Γ(X, U.val) (H U) := Module.Finite.equiv (e U)
  exact hopfIdealLocus_fg (((e U).baseChange Γ(X, U.val) A _ _).grassmannianCongr N)

/-! ### Transport along an isomorphism of modules -/

section Transport

variable {E} {E' : X.Modules} (p : E' ≅ E)

include hφ in
/-- Hopf algebra structures on the sections of `E` transport along an isomorphism `p : E' ≅ E`:
the identifications `e U` composed with the sections of `p` are again compatible with
restriction. -/
theorem bialgEquiv_one_tmul_sectionsLinearEquiv_trans {U V : X.affineOpens} (h : V.val ≤ U.val)
    (s : Γ(E', U.val)) :
    letI := restrictionAlgebra h
    φ h (1 ⊗ₜ ((sectionsLinearEquiv p U.val).trans (e U)) s) =
      (sectionsLinearEquiv p V.val).trans (e V) (E'.presheaf.map (homOfLE h).op s) := by
  simp only [LinearEquiv.trans_apply, sectionsLinearEquiv_apply, hφ]
  exact congrArg (e V) (PresheafOfModules.naturality_apply p.hom.val (homOfLE h).op s).symm

variable [E.IsQuasicoherent] [E'.IsQuasicoherent]

/-- **The Hopf-ideal locus along an isomorphism of modules.** For an isomorphism `p : E' ≅ E` of
quasi-coherent modules, the closed immersion `G(k, E) ⟶ G(k, E')` induced by `p` (an isomorphism)
carries the closed subscheme of Hopf ideals of `G(k, E)` to that of `G(k, E')`, for the Hopf
algebra structures on the sections of `E'` transported along `p`. -/
theorem comap_grassmannianComap_grassmannianHopfIdealLocus :
    (grassmannianHopfIdealLocus E' k H (fun U ↦ (sectionsLinearEquiv p U.val).trans (e U)) φ
        (bialgEquiv_one_tmul_sectionsLinearEquiv_trans H e φ hφ p)).comap
        (p.hom.grassmannianComap k) =
      grassmannianHopfIdealLocus E k H e φ hφ := by
  refine grassmannian_idealSheafData_ext (iSup_affineOpens_eq_top X) fun U ↦ ?_
  -- on the part over `U`, the morphism induced by `p` is the isomorphism induced by `p⁻¹`
  have hC : (p.hom.appₗ U.val).grassmannianComap
      (p.hom.appₗ_surjective_of_epi_of_isAffineOpen U.val U.property) k =
        (schemeIsoOfLinearEquiv k (sectionsLinearEquiv p U.val).symm).hom := by
    simpa using schemeIsoOfLinearEquiv_hom_comp_grassmannianComap (k := k)
      (LinearEquiv.refl _ Γ(E, U.val)) (sectionsLinearEquiv p U.val).symm (p.hom.appₗ U.val)
      (p.hom.appₗ_surjective_of_epi_of_isAffineOpen U.val U.property)
      (LinearMap.ext fun s ↦ by simp)
  rw [← comap_comp, Hom.grassmannianι_grassmannianComap, comap_comp,
    comap_grassmannianι_grassmannianHopfIdealLocus, comap_grassmannianι_grassmannianHopfIdealLocus,
    ← comap_comp, hC, ← Iso.trans_hom, ← schemeIsoOfLinearEquiv_trans]
  congr 3
  ext s
  simp

end Transport

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Modules

/-! ### Arbitrary base change -/

section BaseChange

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) [E.IsQuasicoherent] (k : ℕ)
  (H : X.affineOpens → Type u) [∀ U, Ring (H U)] [∀ U, HopfAlgebra Γ(X, U.val) (H U)]
  (e : ∀ U : X.affineOpens, Γ(E, U.val) ≃ₗ[Γ(X, U.val)] H U)
  (φ : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
    letI := restrictionAlgebra h
    Γ(X, V.val) ⊗[Γ(X, U.val)] H U ≃ₐc[Γ(X, V.val)] H V)
  (hφ : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val) (s : Γ(E, U.val)),
    letI := restrictionAlgebra h
    φ h (1 ⊗ₜ e U s) = e V (E.presheaf.map (homOfLE h).op s))
  (H' : Y.affineOpens → Type u) [∀ V, Ring (H' V)] [∀ V, HopfAlgebra Γ(Y, V.val) (H' V)]
  (e' : ∀ V : Y.affineOpens, Γ((Modules.pullback f).obj E, V.val) ≃ₗ[Γ(Y, V.val)] H' V)
  (φ' : ∀ {V W : Y.affineOpens} (h : W.val ≤ V.val),
    letI := restrictionAlgebra h
    Γ(Y, W.val) ⊗[Γ(Y, V.val)] H' V ≃ₐc[Γ(Y, W.val)] H' W)
  (hφ' : ∀ {V W : Y.affineOpens} (h : W.val ≤ V.val) (s : Γ((Modules.pullback f).obj E, V.val)),
    letI := restrictionAlgebra h
    φ' h (1 ⊗ₜ e' V s) = e' W (((Modules.pullback f).obj E).presheaf.map (homOfLE h).op s))
  (ψ : ∀ {U : X.affineOpens} {V : Y.affineOpens} (h : V.val ≤ f ⁻¹ᵁ U.val),
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    Γ(Y, V.val) ⊗[Γ(X, U.val)] H U ≃ₐc[Γ(Y, V.val)] H' V)
  (hψ : ∀ {U : X.affineOpens} {V : Y.affineOpens} (h : V.val ≤ f ⁻¹ᵁ U.val) (s : Γ(E, U.val)),
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    ψ h (1 ⊗ₜ e U s) = e' V (f.pullbackSectionsLE E U.val V.val h s))

include hψ in
/-- The closed conditions of Hopf ideals over affine opens `V ≤ f⁻¹ U` are compatible: the
pullback of sections `Γ(E, U) → Γ(f^* E, V)`, read through `e U` and `e' V`, extends to the
bialgebra isomorphism `ψ h`, so it preserves the locus of Hopf ideals. -/
private theorem hopfPointIdeal_pullback {U : X.affineOpens} {V : Y.affineOpens}
    (h : V.val ≤ f ⁻¹ᵁ U.val) :
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    letI := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
    haveI := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
    ∀ {A : Type u} [CommRing A] [Algebra Γ(Y, V.val) A] [Algebra Γ(X, U.val) A]
      [IsScalarTower Γ(X, U.val) Γ(Y, V.val) A]
      (N : G(k, A ⊗[Γ(Y, V.val)] Γ((Modules.pullback f).obj E, V.val); A)),
      hopfPointIdeal E k H e U ((f.isBaseChange_pullbackSectionsLE_appLE E U.property V.property
        h).grassmannianEquiv A N) = hopfPointIdeal _ k H' e' V N := by
  let := (f.appLE U.val V.val h).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  intro A _ _ _ _ N
  exact (f.isBaseChange_pullbackSectionsLE_appLE E U.property V.property
    h).hopfIdealLocus_grassmannianCongr_grassmannianEquiv (e U) (e' V) (ψ h)
    (fun s ↦ by simpa [LinearMap.coe_toLinearMapOfCompHom] using hψ h s) N

include hψ in
/-- **The inverse image of the Hopf-ideal locus along base change.** If the Hopf algebra
structures on the sections of `E` and of `f^* E` are compatible, in that for affine opens
`V ≤ f⁻¹ U` the pullback of sections extends to a bialgebra isomorphism
`ψ h : Γ(Y, V) ⊗[Γ(X, U)] H U ≃ H' V`, then the inverse image along `G(k, f^* E) ⟶ G(k, E)` of the
closed subscheme of Hopf ideals of `G(k, E)` is the closed subscheme of Hopf ideals of
`G(k, f^* E)`. -/
theorem comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus :
    (grassmannianHopfIdealLocus E k H e φ hφ).comap (f.pullbackGrassmannianHom E k) =
      grassmannianHopfIdealLocus ((Modules.pullback f).obj E) k H' e' φ' hφ' :=
  f.comap_pullbackGrassmannianHom_grassmannianIdealLocus E _
    (fun U _ _ _ _ _ _ g N ↦ hopfPointIdeal_map E k H e U g N)
    (fun h ↦ hopfPointIdeal_restrict E k H e φ hφ h) _
    (fun V _ _ _ _ _ _ g N ↦ hopfPointIdeal_map _ k H' e' V g N)
    (fun h ↦ hopfPointIdeal_restrict _ k H' e' φ' hφ' h)
    (fun h ↦ hopfPointIdeal_pullback f E k H e H' e' ψ hψ h)

include hψ in
/-- **Base change of the relative Hopf-ideal locus.** Under the compatibility of
`AlgebraicGeometry.Scheme.Hom.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus`, the closed
subscheme of Hopf ideals of `G(k, f^* E)`, as a scheme over `Y`, is the base change along `f` of
the closed subscheme of Hopf ideals of `G(k, E)`, as a scheme over `X`. -/
theorem isPullback_pullbackGrassmannianHom_grassmannianHopfIdealLocus :
    IsPullback
      (subschemeMap (grassmannianHopfIdealLocus ((Modules.pullback f).obj E) k H' e' φ' hφ')
        (grassmannianHopfIdealLocus E k H e φ hφ) (f.pullbackGrassmannianHom E k)
        (le_map_iff_comap_le.2
          (f.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus E k H e φ hφ H' e' φ' hφ'
            ψ hψ).le))
      ((grassmannianHopfIdealLocus ((Modules.pullback f).obj E) k H' e' φ' hφ').subschemeι ≫
        grassmannianToBase ((Modules.pullback f).obj E) k)
      ((grassmannianHopfIdealLocus E k H e φ hφ).subschemeι ≫ grassmannianToBase E k) f :=
  isPullback_subschemeMap_of_eq
    (f.comap_pullbackGrassmannianHom_grassmannianHopfIdealLocus E k H e φ hφ H' e' φ' hφ' ψ
      hψ).symm
    (f.isPullback_pullbackGrassmannianHom E k).flip

end BaseChange

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R) (H : Type u) [Ring H]
  [HopfAlgebra R H]

/-- **The sections of a pulled-back Hopf algebra are compatible with restriction.** For a Hopf
algebra `H` over `R` and affine opens `V ≤ U` of `X`, the bialgebra isomorphism
`Γ(X, V) ⊗[Γ(X, U)] (Γ(X, U) ⊗[R] H) ≃ Γ(X, V) ⊗[R] H` extends, through the identifications
`Γ(f^* H~, U) ≃ Γ(X, U) ⊗[R] H` (`AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv`), the
restriction of sections of `f^* H~`. -/
theorem baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (s : Γ((Modules.pullback f).obj (tilde (.of R H)), U)) :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    letI := Scheme.restrictionAlgebra h
    haveI := f.isScalarTower_restrictionAlgebra h
    TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R Γ(X, U) H Γ(X, V)
        (1 ⊗ₜ (f.pullbackTildeSectionsEquiv (.of R H) hU).symm s) =
      (f.pullbackTildeSectionsEquiv (.of R H) hV).symm
        (((Modules.pullback f).obj (tilde (.of R H))).presheaf.map (homOfLE h).op s) := by
  let := f.sectionsAlgebra U
  let := f.sectionsAlgebra V
  let := Scheme.restrictionAlgebra h
  have := f.isScalarTower_restrictionAlgebra h
  -- the structure map of `Γ(X, V)` over `Γ(X, U)` is restriction of functions
  have hres : IsScalarTower.toAlgHom R Γ(X, U) Γ(X, V) = f.resₐ h :=
    AlgHom.ext fun x ↦ (RingHom.congr_fun (f.resₐ_toRingHom h) x).symm
  rw [TensorProduct.baseChangeTowerBialgEquiv_one_tmul, LinearEquiv.eq_symm_apply, hres]
  conv_rhs => rw [← (f.pullbackTildeSectionsEquiv (.of R H) hU).apply_symm_apply s]
  rw [← f.pullbackTildeSectionsEquiv_rTensor (.of R H) hU hV h]
  -- `resₐ h ⊗ id` as a map of algebras is `resₐ h ⊗ id` as a linear map
  have hmap : (Algebra.TensorProduct.map (f.resₐ h) (AlgHom.id R H)).toLinearMap =
      (f.resₐ h).toLinearMap.rTensor H := by
    rw [Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
      AlgHom.toLinearMap_id, LinearMap.rTensor]
  exact congrArg _ (LinearMap.congr_fun hmap _)

variable (k : ℕ)

/-- The **closed subscheme of Hopf ideals in the relative Grassmannian of a pulled-back Hopf
algebra**: for a Hopf algebra `H` over `R` and `f : X ⟶ Spec R`, the sections of `f^* H~` over an
affine open `U` are the Hopf algebra `Γ(X, U) ⊗[R] H`, compatibly with restriction
(`AlgebraicGeometry.Scheme.Hom.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm`),
and this is `AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus` for these Hopf algebras.
A point over an affine open `U` lies in it exactly when the corresponding submodule of
`A ⊗[Γ(X, U)] (Γ(X, U) ⊗[R] H)` is a two-sided Hopf ideal
(`pullbackTildeGrassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff`). -/
noncomputable def pullbackTildeGrassmannianHopfIdealLocus :
    (((Modules.pullback f).obj (tilde (.of R H))).grassmannian k).IdealSheafData :=
  letI (U : X.Opens) : Algebra R Γ(X, U) := f.sectionsAlgebra U
  Modules.grassmannianHopfIdealLocus _ k (fun U ↦ Γ(X, U.val) ⊗[R] H)
    (fun U ↦ (f.pullbackTildeSectionsEquiv (.of R H) U.property).symm)
    (fun h ↦
      letI := Scheme.restrictionAlgebra h
      haveI := f.isScalarTower_restrictionAlgebra h
      TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R _ H _)
    (fun h s ↦ f.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm H _ _ h s)

/-- The locus for a pulled-back Hopf algebra is the general relative Hopf-ideal locus for its
tensor-product sections, with restriction given by the tower bialgebra equivalence. -/
theorem pullbackTildeGrassmannianHopfIdealLocus_def :
    letI (U : X.Opens) : Algebra R Γ(X, U) := f.sectionsAlgebra U
    f.pullbackTildeGrassmannianHopfIdealLocus H k =
      Modules.grassmannianHopfIdealLocus _ k (fun U ↦ Γ(X, U.val) ⊗[R] H)
        (fun U ↦ (f.pullbackTildeSectionsEquiv (.of R H) U.property).symm)
        (fun h ↦
          letI := Scheme.restrictionAlgebra h
          haveI := f.isScalarTower_restrictionAlgebra h
          TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R _ H _)
        (fun h s ↦
          f.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm H _ _ h s) := (rfl)

/-- **The universal property of `pullbackTildeGrassmannianHopfIdealLocus` on points.** For an
affine open `U` of `X`, a `Γ(X, U)`-algebra `A` and a point `N` of
`G(k, A ⊗[Γ(X, U)] Γ(f^* H~, U); A)`, the morphism `Spec A ⟶ G(k, f^* H~)` classifying `N` through
the part over `U` factors through the closed subscheme of Hopf ideals exactly when the image of `N`
in `A ⊗[Γ(X, U)] (Γ(X, U) ⊗[R] H)` underlies a two-sided Hopf ideal. -/
theorem pullbackTildeGrassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff (U : X.affineOpens)
    {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A]
    (N : G(k, A ⊗[Γ(X, U.val)] Γ((Modules.pullback f).obj (tilde (.of R H)), U.val); A)) :
    letI := f.sectionsAlgebra U.val
    f.pullbackTildeGrassmannianHopfIdealLocus H k ≤
        (Module.Grassmannian.toSchemeHom N ≫ Modules.grassmannianι _ k U).ker ↔
      ∃ I : Ideal (A ⊗[Γ(X, U.val)] (Γ(X, U.val) ⊗[R] H)),
        I.restrictScalars A = N.toSubmodule.map
          ((f.pullbackTildeSectionsEquiv (.of R H) U.property).symm.baseChange Γ(X, U.val) A _
            _).toLinearMap ∧
          I.IsTwoSided ∧ I.IsHopfIdeal A :=
  letI (U : X.Opens) : Algebra R Γ(X, U) := f.sectionsAlgebra U
  Modules.grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff _ k _ _ _
    (fun h s ↦ f.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm H _ _ h s) U N

end AlgebraicGeometry.Scheme.Hom
