/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.Derived
public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact
public import TauCeti.Examples.AlgebraicGeometry.Sites.Etale.ExtensionByZero

/-!
# Lisse and non-lisse objects of `Dᵇ_c(𝔸¹, Λ)`

Let `k` be a field, `j : 𝔾_m ⟶ 𝔸¹` the inclusion and `Λ` a nonzero ring. The extension by zero
`j_! Λ`, placed in any degree, is a bounded constructible object of `D(𝔸¹, Λ)`
(`TauCeti.Examples.ExtensionByZeroAffineLine.boundedConstructible_extensionByZero`) which is not
lisse (`TauCeti.Examples.ExtensionByZeroAffineLine.not_isLisse_extensionByZero`), while the shift
`Λ⟦3⟧` of the constant sheaf is lisse
(`TauCeti.Examples.ExtensionByZeroAffineLine.isLisse_shift_three`).

On any scheme `X` and for `Λ` Noetherian, the truncations of an object of `Dᵇ_c(X, Λ)` in the
induced t-structure are its truncations in `D(X, Λ)`, compatibly with the canonical maps: the
inclusion of `Dᵇ_c(X, Λ)` is t-exact, so `CategoryTheory.Functor.truncLECompIso` and
`CategoryTheory.Functor.truncGECompIso` apply to it.
-/

public section

universe w u

open CategoryTheory AlgebraicGeometry Scheme DerivedCategory Polynomial

namespace TauCeti.Examples.ExtensionByZeroAffineLine

variable (k : Type u) [Field k] (Λ : Type u) [Ring Λ]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology (Spec (.of k[X]))) (ModuleCat.{u} Λ))]

/-- `j_! Λ`, placed in any degree, is in `Dᵇ_c(𝔸¹, Λ)`. -/
theorem boundedConstructible_extensionByZero (n : ℤ) :
    (Spec (.of k[X])).boundedConstructible Λ
      ((singleFunctor _ n).obj (extensionByZero k Λ)) :=
  (boundedConstructible_singleFunctor_obj_iff _ n).2 (constructibleSheaf_extensionByZero k Λ)

/-- For `Λ ≠ 0`, `j_! Λ` is not lisse, in any degree. -/
theorem not_isLisse_extensionByZero [Nontrivial Λ] (n : ℤ) :
    ¬ (Spec (.of k[X])).isLisse Λ ((singleFunctor _ n).obj (extensionByZero k Λ)) := fun h ↦
  not_isLocallyConstantIn_extensionByZero k Λ _ ((isLisse_singleFunctor_obj_iff _ n).1 h)

/-- The complex `Λ⟦3⟧` on `𝔸¹` is lisse. -/
theorem isLisse_shift_three :
    (Spec (.of k[X])).isLisse Λ (((singleFunctor _ 0).obj
      ((constantSheaf (smallEtaleTopology _) (ModuleCat.{u} Λ)).obj (.of Λ Λ)))⟦(3 : ℤ)⟧) :=
  isLisse_shift_constantSheaf _ 3

end TauCeti.Examples.ExtensionByZeroAffineLine

namespace TauCeti.Examples.BoundedConstructibleTruncation

variable (X : Scheme.{u}) (Λ : Type u) [Ring Λ] [IsNoetherianRing Λ]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]

/- The truncation `τ^{≤ n}` of `Dᵇ_c(X, Λ)` is that of `D(X, Λ)`, compatibly with the maps to the
identity. -/
noncomputable example (n : ℤ) :
    ((X.boundedConstructible Λ).tStructure TStructure.t).truncLE n ⋙ (X.boundedConstructible Λ).ι ≅
      (X.boundedConstructible Λ).ι ⋙ TStructure.t.truncLE n :=
  (X.boundedConstructible Λ).ι.truncLECompIso _ _ n

example (n : ℤ) (K : (X.boundedConstructible Λ).FullSubcategory) :
    ((X.boundedConstructible Λ).ι.truncLECompIso _ TStructure.t n).hom.app K ≫
        (TStructure.t.truncLEι n).app K.obj =
      ((((X.boundedConstructible Λ).tStructure TStructure.t).truncLEι n).app K).hom :=
  (X.boundedConstructible Λ).ι.truncLECompIso_hom_app_truncLEι_app _ _ n K

/- The truncation `τ^{≥ n}` of `Dᵇ_c(X, Λ)` is that of `D(X, Λ)`, compatibly with the maps from
the identity. -/
noncomputable example (n : ℤ) :
    ((X.boundedConstructible Λ).tStructure TStructure.t).truncGE n ⋙ (X.boundedConstructible Λ).ι ≅
      (X.boundedConstructible Λ).ι ⋙ TStructure.t.truncGE n :=
  (X.boundedConstructible Λ).ι.truncGECompIso _ _ n

example (n : ℤ) (K : (X.boundedConstructible Λ).FullSubcategory) :
    ((((X.boundedConstructible Λ).tStructure TStructure.t).truncGEπ n).app K).hom ≫
        ((X.boundedConstructible Λ).ι.truncGECompIso _ TStructure.t n).hom.app K =
      (TStructure.t.truncGEπ n).app K.obj :=
  (X.boundedConstructible Λ).ι.map_truncGEπ_app_truncGECompIso_hom_app _ _ n K

end TauCeti.Examples.BoundedConstructibleTruncation
