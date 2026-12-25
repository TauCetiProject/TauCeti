/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.Adjunction
public import TauCeti.AlgebraicGeometry.Cohomology.Support.DerivedGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections.OpenImmersion
public import TauCeti.AlgebraicGeometry.Modules.Derived.OpenImmersion
public import TauCeti.CategoryTheory.Adjunction.IsZero

/-!
# The localization triangle of cohomology with supports

Let `X` be a scheme, `Z` a closed subset with open complement `U = X ∖ Z` and inclusion
`j : U ⟶ X`. For every object `K` of the derived category `D(𝒪_X)` there is a distinguished
triangle

`RH_Z(K) ⟶ K ⟶ Rj_* (K|_U) ⟶ RH_Z(K)[1]`

whose first map is the natural map `RH_Z(K) ⟶ K` (`Scheme.Modules.supportedDerivedι`) and whose
second map is the unit of the derived adjunction `j^* ⊣ Rj_*`
(`Scheme.Modules.exists_distinguished_triangle_supportedDerivedι`; Stacks, Tag 0G6Y, Tag 0A39). It
is the derived form, for unbounded complexes of `𝒪_X`-modules, of the exact sequence
`0 ⟶ H_Z(M) ⟶ M ⟶ j_* (M|_U)` and of the long exact sequence of supports.

The triangle is characterised by its first two terms: `RH_Z(K)` is the fibre of the unit
`K ⟶ Rj_* (K|_U)`. Precisely, for any distinguished triangle `F ⟶ K ⟶ Rj_* (K|_U) ⟶ F[1]` whose
second map is the unit, `F` restricts to zero on `U`
(`Scheme.Hom.isZero_derivedRestrict_of_distinguished`), so `F ⟶ K` factors through
`RH_Z(K) ⟶ K` by the universal property of `RH_Z` as right adjoint to the inclusion of the objects
supported in `Z` (`Scheme.Modules.supportedDerivedHomEquiv`), and the factorization
`F ⟶ RH_Z(K)` is an isomorphism
(`Scheme.Modules.isIso_supportedDerivedHomEquiv_symm_of_distinguished`). Indeed both `F` and
`RH_Z(K)` are supported in `Z`
(`Scheme.Modules.isZero_derivedRestrict_rightDerivedFunctor_supportedSubsheafFunctor_obj`), and for
an object `E` supported in `Z` composition with `F ⟶ K` and with `RH_Z(K) ⟶ K` are both bijections
onto the morphisms `E ⟶ K`: for `F` this is the long exact sequence of morphisms out of `E`, since
there are no nonzero morphisms from `E` to `Rj_* (K|_U)` or to its shifts
(`CategoryTheory.Adjunction.eq_zero_of_isZero_obj`).

For `X` over a commutative ring `R`, applying derived global sections `RΓ(X, -) : D(𝒪_X) ⥤ D(R)`
to this triangle gives the global localization triangle

`RΓ_Z(X, K) ⟶ RΓ(X, K) ⟶ RΓ(U, K|_U) ⟶ RΓ_Z(X, K)[1]`

in `D(R)` (`Scheme.Modules.exists_distinguished_triangle_derivedSectionsWithSupportι`; Stacks,
Lemmas 20.34.5–20.34.7), through `RΓ(X, RH_Z(K)) ≅ RΓ_Z(X, K)`
(`Scheme.Modules.derivedSectionsWithSupportIso`) and `RΓ(X, Rj_* (K|_U)) ≅ RΓ(U, K|_U)`
(`Scheme.Hom.totalDirectImageCompDerivedGlobalSectionsIso`). Its first map is the natural map
`RΓ_Z(X, K) ⟶ RΓ(X, K)` (`Scheme.Modules.derivedSectionsWithSupportι`) and its second the
restriction to `U` (`Scheme.Hom.derivedGlobalSectionsRestrict`). Taking cohomology gives the long
exact sequence of cohomology with supports of the complex `K`,

`⋯ ⟶ Hⁿ(RΓ_Z(X, K)) ⟶ Hⁿ(RΓ(X, K)) ⟶ Hⁿ(RΓ(U, K|_U)) ⟶ Hⁿ⁺¹(RΓ_Z(X, K)) ⟶ ⋯`

(`DerivedCategory.HomologySequence` applied to the triangle; its exactness at `Hⁿ(RΓ(X, K))` is
`Scheme.Modules.exact_homologyMap_derivedSectionsWithSupportι`).

## Main declarations

* `Scheme.Modules.isIso_supportedDerivedHomEquiv_symm_of_distinguished`: the fibre of the unit
  `K ⟶ Rj_* (K|_U)` is `RH_Z(K)`.
* `Scheme.Modules.exists_distinguished_triangle_supportedDerivedι`: the distinguished triangle
  `RH_Z(K) ⟶ K ⟶ Rj_* (K|_U) ⟶ RH_Z(K)[1]`.
* `Scheme.Modules.exists_distinguished_triangle_derivedSectionsWithSupportι`: the distinguished
  triangle `RΓ_Z(X, K) ⟶ RΓ(X, K) ⟶ RΓ(U, K|_U) ⟶ RΓ_Z(X, K)[1]`.
* `Scheme.Modules.exact_homologyMap_derivedSectionsWithSupportι`: exactness of
  `Hⁿ(RΓ_Z(X, K)) ⟶ Hⁿ(RΓ(X, K)) ⟶ Hⁿ(RΓ(U, K|_U))`.

## References

* [Stacks Project, Tag 0A39](https://stacks.math.columbia.edu/tag/0A39)
* [Stacks Project, Tag 0G6Y](https://stacks.math.columbia.edu/tag/0G6Y)
* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Pretriangulated DerivedCategory

universe w w' w'' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (Z : Closeds X) [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (Scheme.Opens.toScheme Z.compl).Modules]

/-- **`RH_Z(K)` is the fibre of the unit `K ⟶ Rj_* (K|_U)`.** For the inclusion `j` of the
complement of `Z` and a distinguished triangle `F ⟶ K ⟶ Rj_* (K|_U) ⟶ F[1]` whose second map is
the unit of `j^* ⊣ Rj_*`, the object `F` is supported in `Z`, and the morphism `F ⟶ RH_Z(K)`
through which `F ⟶ K` factors (`supportedDerivedHomEquiv`) is an isomorphism. -/
theorem isIso_supportedDerivedHomEquiv_symm_of_distinguished {K F : DerivedCategory X.Modules}
    {a : F ⟶ K}
    {b : (Scheme.Opens.ι Z.compl).totalDirectImage.obj
        ((Scheme.Opens.ι Z.compl).derivedRestrict.obj K) ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a ((Scheme.Opens.ι Z.compl).derivedRestrictAdjunction.unit.app K) b ∈
      distTriang _) :
    IsIso ((supportedDerivedHomEquiv Z
      ((Scheme.Opens.ι Z.compl).isZero_derivedRestrict_of_distinguished hT) K).symm a) := by
  have hF := (Scheme.Opens.ι Z.compl).isZero_derivedRestrict_of_distinguished hT
  have hR := isZero_derivedRestrict_rightDerivedFunctor_supportedSubsheafFunctor_obj Z le_rfl K
  have hφ := supportedDerivedHomEquiv_symm_apply_comp Z hF a
  -- On objects supported in `Z`, composition with `a` is injective: a morphism killed by `a`
  -- factors through `(Rj_* (K|_U))[-1]`, which receives no nonzero morphism from such an object.
  have inj {E : DerivedCategory X.Modules}
      (hE : IsZero ((Scheme.Opens.ι Z.compl).derivedRestrict.obj E)) (f g : E ⟶ F)
      (h : f ≫ a = g ≫ a) : f = g := by
    rw [← sub_eq_zero]
    obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (f - g)
      (by simpa [Preadditive.sub_comp, sub_eq_zero] using h)
    have hc0 : c = 0 := by
      rw [← cancel_mono (((Scheme.Opens.ι Z.compl).totalDirectImage.commShiftIso
        (-1 : ℤ)).app _).inv, zero_comp]
      exact (Scheme.Opens.ι Z.compl).derivedRestrictAdjunction.eq_zero_of_isZero_obj hE _
    rw [hc, hc0, zero_comp]
  -- The map `RH_Z(K) ⟶ K` lifts along `a`, as it vanishes followed by the unit. The ascription
  -- only reads the first morphism of `Triangle.mk a _ b` as `a`.
  obtain ⟨ψ, hψ : (supportedDerivedι Z).app K = ψ ≫ a⟩ :=
    Triangle.coyoneda_exact₂ _ hT ((supportedDerivedι Z).app K)
    ((Scheme.Opens.ι Z.compl).derivedRestrictAdjunction.eq_zero_of_isZero_obj hR _)
  refine ⟨ψ, inj hF _ _ ?_, (supportedDerivedHomEquiv Z hR K).injective ?_⟩
  · rw [Category.assoc, ← hψ, hφ, Category.id_comp]
  · rw [supportedDerivedHomEquiv_apply, supportedDerivedHomEquiv_apply, Category.assoc, hφ, ← hψ,
      Category.id_comp]

/-- **The localization triangle of cohomology with supports.** For the inclusion `j` of the
complement `U` of `Z` and every object `K` of `D(𝒪_X)`, the natural map `RH_Z(K) ⟶ K` and the
unit `K ⟶ Rj_* (K|_U)` of `j^* ⊣ Rj_*` extend to a distinguished triangle
`RH_Z(K) ⟶ K ⟶ Rj_* (K|_U) ⟶ RH_Z(K)[1]`. -/
theorem exists_distinguished_triangle_supportedDerivedι (K : DerivedCategory X.Modules) :
    ∃ δ : (Scheme.Opens.ι Z.compl).totalDirectImage.obj
        ((Scheme.Opens.ι Z.compl).derivedRestrict.obj K) ⟶
          ((supportedSubsheafFunctor Z).rightDerivedFunctor.obj K)⟦(1 : ℤ)⟧,
      Triangle.mk ((supportedDerivedι Z).app K)
        ((Scheme.Opens.ι Z.compl).derivedRestrictAdjunction.unit.app K) δ ∈ distTriang _ := by
  obtain ⟨F, a, b, hT⟩ :=
    distinguished_cocone_triangle₁ ((Scheme.Opens.ι Z.compl).derivedRestrictAdjunction.unit.app K)
  have hF := (Scheme.Opens.ι Z.compl).isZero_derivedRestrict_of_distinguished hT
  let φ := (supportedDerivedHomEquiv Z hF K).symm a
  have : IsIso φ := isIso_supportedDerivedHomEquiv_symm_of_distinguished Z hT
  refine ⟨b ≫ φ⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (asIso φ).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · simp [φ]
  · simp
  · simp

section Global

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
  [HasDerivedCategory.{w''} (ModuleCat.{u} R)]

/-- **The global localization triangle of cohomology with supports.** For a scheme `X` over `R`, a
closed subset `Z` with complement `U` and every object `K` of `D(𝒪_X)`, the natural map
`RΓ_Z(X, K) ⟶ RΓ(X, K)` and the restriction `RΓ(X, K) ⟶ RΓ(U, K|_U)` extend to a distinguished
triangle `RΓ_Z(X, K) ⟶ RΓ(X, K) ⟶ RΓ(U, K|_U) ⟶ RΓ_Z(X, K)[1]` in `D(R)`. It is the image under
`RΓ(X, -)` of the triangle `RH_Z(K) ⟶ K ⟶ Rj_* (K|_U) ⟶ RH_Z(K)[1]`. -/
theorem exists_distinguished_triangle_derivedSectionsWithSupportι (K : DerivedCategory X.Modules) :
    ∃ δ : (derivedGlobalSections R Z.compl).obj
        ((Scheme.Opens.ι Z.compl).derivedRestrict.obj K) ⟶
          ((derivedSectionsWithSupport R Z).obj K)⟦(1 : ℤ)⟧,
      Triangle.mk ((derivedSectionsWithSupportι R Z).app K)
        (((Scheme.Opens.ι Z.compl).derivedGlobalSectionsRestrict R).app K) δ ∈ distTriang _ := by
  obtain ⟨δ, hT⟩ := exists_distinguished_triangle_supportedDerivedι Z K
  let e₁ := (derivedSectionsWithSupportIso R Z).app K
  let e₃ := ((Scheme.Opens.ι Z.compl).totalDirectImageCompDerivedGlobalSectionsIso R).app
    ((Scheme.Opens.ι Z.compl).derivedRestrict.obj K)
  refine ⟨e₃.inv ≫ (derivedGlobalSections R X).map δ ≫
      ((derivedGlobalSections R X).commShiftIso (1 : ℤ)).hom.app _ ≫ e₁.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ ((derivedGlobalSections R X).map_distinguished _ hT) _
      (Triangle.isoMk _ _ e₁ (Iso.refl _) e₃.symm ?_ ?_ ?_)⟩
  · simp [e₁, derivedSectionsWithSupportι_app]
  · simp [e₃, Hom.derivedGlobalSectionsRestrict_app]
  · simp [e₁, e₃, ← Functor.map_comp]

/-- The natural map `RΓ_Z(X, K) ⟶ RΓ(X, K)` followed by the restriction `RΓ(X, K) ⟶ RΓ(U, K|_U)`
to the complement `U` of `Z` is zero. -/
@[reassoc (attr := simp)]
theorem derivedSectionsWithSupportι_app_comp_derivedGlobalSectionsRestrict_app
    (K : DerivedCategory X.Modules) :
    (derivedSectionsWithSupportι R Z).app K ≫
      ((Scheme.Opens.ι Z.compl).derivedGlobalSectionsRestrict R).app K = 0 := by
  obtain ⟨δ, hT⟩ := exists_distinguished_triangle_derivedSectionsWithSupportι Z R K
  exact comp_distTriang_mor_zero₁₂ _ hT

/-- **The long exact sequence of cohomology with supports, at `Hⁿ(RΓ(X, K))`**: for every object
`K` of `D(𝒪_X)` and `n : ℤ`, the sequence `Hⁿ(RΓ_Z(X, K)) ⟶ Hⁿ(RΓ(X, K)) ⟶ Hⁿ(RΓ(U, K|_U))` of
`R`-modules, given by the natural map and the restriction to the complement `U` of `Z`, is exact.
The connecting maps and exactness at the other two terms are those of
`DerivedCategory.HomologySequence` for the triangle of
`exists_distinguished_triangle_derivedSectionsWithSupportι`. -/
theorem exact_homologyMap_derivedSectionsWithSupportι (K : DerivedCategory X.Modules) (n : ℤ) :
    (ShortComplex.mk ((homologyFunctor (ModuleCat.{u} R) n).map
        ((derivedSectionsWithSupportι R Z).app K))
      ((homologyFunctor (ModuleCat.{u} R) n).map
        (((Scheme.Opens.ι Z.compl).derivedGlobalSectionsRestrict R).app K))
      (by rw [← Functor.map_comp,
        derivedSectionsWithSupportι_app_comp_derivedGlobalSectionsRestrict_app,
        Functor.map_zero])).Exact := by
  obtain ⟨δ, hT⟩ := exists_distinguished_triangle_derivedSectionsWithSupportι Z R K
  exact HomologySequence.exact₂ _ hT n

end Global

end AlgebraicGeometry.Scheme.Modules
