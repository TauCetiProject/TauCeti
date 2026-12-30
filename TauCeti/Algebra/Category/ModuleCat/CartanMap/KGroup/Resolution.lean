/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KGroup.Basic
import TauCeti.Algebra.Category.ModuleCat.CartanMap.ProjectiveDimension
import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.Resolution

/-!
# The K-groups of a ring and finite projective resolutions

Let `R` be a ring. The K-groups `K_n(R)` are defined by the finitely generated projective
`R`-modules. By Quillen's Resolution theorem they are also the K-groups of the exact category of the
modules with a finite resolution by finitely generated projective modules.

The K-groups of the exact category of all finitely generated `R`-modules are the G-groups `G_n(R)`
when `R` is left Noetherian. The inclusion of the projective modules induces the Cartan map
`K_n(R) →* G_n(R)`. If every finitely generated `R`-module has a finite resolution by finitely
generated projective modules, then the Cartan map is an isomorphism for all `n`. This applies to a
left Noetherian ring over which every finitely generated module has finite projective dimension,
for example to a commutative regular Noetherian ring of finite Krull dimension.

## Main definitions

* `TauCeti.AlgebraicKGroup.resolutionEquiv`: the isomorphism from `K_n(R)` to the K-groups of the
  modules with a finite resolution by finitely generated projective modules.
* `TauCeti.AlgebraicKGroup.cartanMap`: the Cartan map from `K_n(R)` to the K-groups of the finitely
  generated modules.
* `TauCeti.AlgebraicKGroup.cartanEquiv`: the Cartan map as an isomorphism, when every finitely
  generated module has a finite resolution by finitely generated projective modules.

## Main results

* `TauCeti.AlgebraicKGroup.resolutionEquiv_exactK0MulEquiv`: in degree zero, the isomorphism
  `resolutionEquiv` is `TauCeti.moduleResolutionEquiv`.
* `TauCeti.AlgebraicKGroup.cartanMap_exactK0MulEquiv` and
  `TauCeti.AlgebraicKGroup.cartanMap_loopClass`: in degree zero, the Cartan map is the map
  `TauCeti.cartanMap` of Grothendieck groups, which sends `[P]` to `[P]`.
* `TauCeti.AlgebraicKGroup.cartanMap_bijective` and
  `TauCeti.AlgebraicKGroup.cartanMap_bijective_of_finite_projectiveDimension`: the Cartan map is
  bijective if finitely generated modules have finite projective resolutions, or finite projective
  dimension over a left Noetherian ring.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §4, Theorem 3 and its corollaries.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V, Section 3.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicKGroup

open ExactStructure

variable (R : Type u) [Ring R] (n : ℕ)

variable {R} in
/-- If `Q` is the property of having a finite resolution by finitely generated projective modules,
then the finitely generated projective modules are resolving in the exact category of the modules
satisfying `Q`, with the short exact sequences. -/
private theorem isResolving_essImage_ιOfLE {Q : ObjectProperty (ModuleCat.{u} R)}
    [Q.ContainsZero] [Q.IsClosedUnderBinaryProducts]
    (hQ : (abelian (ModuleCat.{u} R)).IsExtensionClosed Q)
    (h : (abelian (ModuleCat.{u} R)).admitsFiniteResolution (finiteProjectiveModules R) = Q)
    (hle : finiteProjectiveModules R ≤ Q) {E : ExactStructure Q.FullSubcategory}
    (hE : ∀ S, E.Conflation S ↔ (S.map Q.ι).ShortExact) :
    E.IsResolving (ObjectProperty.ιOfLE hle).essImage := by
  obtain rfl : E = (abelian (ModuleCat.{u} R)).fullSubcategory Q hQ := by
    apply ExactStructure.ext
    intro S
    rw [hE, fullSubcategory_conflation_iff, abelian_conflation]
  have := isPreresolving_of_le_isProjective (finiteProjectiveModules_le_isProjective R)
  exact IsPreresolving.isResolving_essImage_ιOfLE _ _ hQ h hle

/-! ### Modules with finite projective resolutions -/

/-- **The Resolution theorem for the K-groups of a ring** (Quillen). The group `K_n(R)` is the
`n`-th K-group of the exact category of the modules with a finite resolution by finitely generated
projective modules. -/
def resolutionEquiv :
    AlgebraicKGroup R n ≃* (finiteProjectiveResolutionExactStructure R).SmallKGroup.{u} n :=
  have := isResolving_essImage_ιOfLE
    (isExtensionClosed_admitsFiniteResolution (finiteProjectiveModules_le_isProjective R)) rfl
    (le_admitsFiniteResolution _ _) (finiteProjectiveResolutionExactStructure_conflation_iff R)
  SmallKGroup.mapEquivOfIsResolving.{u} (isConflationExact_ιOfLE_finiteProjectiveResolution R)
    -- An inclusion of full subcategories does not change the underlying short complex of modules,
    -- by definition.
    ⟨fun hS ↦ (finiteProjectiveModulesExactStructure_conflation_iff R _).2
      ((finiteProjectiveResolutionExactStructure_conflation_iff R _).1 hS)⟩ n

/-- The isomorphism `resolutionEquiv` is induced by the inclusion of the finitely generated
projective modules. -/
@[simp]
theorem resolutionEquiv_apply (x : AlgebraicKGroup R n) :
    resolutionEquiv R n x =
      SmallKGroup.map.{u} (isConflationExact_ιOfLE_finiteProjectiveResolution R) n x := by
  simp [resolutionEquiv]

/-- In degree zero, the isomorphism `resolutionEquiv` is the isomorphism
`TauCeti.moduleResolutionEquiv` of Grothendieck groups, whose inverse is given by Euler classes. -/
theorem resolutionEquiv_exactK0MulEquiv
    (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    resolutionEquiv R 0 (SmallKGroup.exactK0MulEquiv.{u} _ (Multiplicative.ofAdd x)) =
      SmallKGroup.exactK0MulEquiv.{u} _ (Multiplicative.ofAdd (moduleResolutionEquiv R x)) := by
  simp

/-! ### The Cartan map -/

/-- **The Cartan map** from `K_n(R)` to the `n`-th K-group of the exact category of the finitely
generated modules, which is `G_n(R)` for a left Noetherian ring `R`. It is induced by the inclusion
of the finitely generated projective modules. -/
def cartanMap : AlgebraicKGroup R n →* (finiteModulesExactStructure R).SmallKGroup.{u} n :=
  SmallKGroup.map.{u} (isConflationExact_ιOfLE_finiteModules R) n

/-- The Cartan map is the map of K-groups induced by the inclusion. -/
theorem cartanMap_def :
    cartanMap R n = SmallKGroup.map.{u} (isConflationExact_ιOfLE_finiteModules R) n :=
  (rfl)

/-- In degree zero, the Cartan map is the map `TauCeti.cartanMap` of Grothendieck groups. -/
@[simp]
theorem cartanMap_exactK0MulEquiv (x : ExactK0.{u} (finiteProjectiveModulesExactStructure R)) :
    cartanMap R 0 (SmallKGroup.exactK0MulEquiv.{u} _ (Multiplicative.ofAdd x)) =
      SmallKGroup.exactK0MulEquiv.{u} _ (Multiplicative.ofAdd (TauCeti.cartanMap R x)) := by
  rw [cartanMap_def, SmallKGroup.map_exactK0MulEquiv, TauCeti.cartanMap_def]

/-- In degree zero, the Cartan map sends the loop class of a finitely generated projective module to
the loop class of the same module, as a finitely generated module. -/
@[simp]
theorem cartanMap_loopClass (P : (finiteProjectiveModules R).FullSubcategory) :
    cartanMap R 0 ((SmallExactModel.ofEssentiallySmall.{u}
        (finiteProjectiveModulesExactStructure R)).exactStructure.loopClass
          ((SmallExactModel.ofEssentiallySmall.{u}
            (finiteProjectiveModulesExactStructure R)).exactEquiv.equiv.functor.obj P)) =
      (SmallExactModel.ofEssentiallySmall.{u}
        (finiteModulesExactStructure R)).exactStructure.loopClass
          ((SmallExactModel.ofEssentiallySmall.{u}
            (finiteModulesExactStructure R)).exactEquiv.equiv.functor.obj
              ((ObjectProperty.ιOfLE (finiteProjectiveModules_le_finiteModules R)).obj P)) := by
  rw [cartanMap_def, SmallKGroup.map_loopClass]

variable {R}

/-- **The Cartan map is bijective** if every finitely generated module has a finite resolution by
finitely generated projective modules (Quillen). -/
theorem cartanMap_bijective (h : ModuleCat.isFG R ≤
    (abelian (ModuleCat.{u} R)).admitsFiniteResolution (finiteProjectiveModules R)) :
    Function.Bijective (cartanMap R n) :=
  have := isResolving_essImage_ιOfLE (isExtensionClosed_finiteModules R)
    ((admitsFiniteResolution_le_finiteModules R).antisymm h)
    (finiteProjectiveModules_le_finiteModules R) (finiteModulesExactStructure_conflation_iff R)
  SmallKGroup.map_bijective_of_isResolving.{u} (isConflationExact_ιOfLE_finiteModules R)
    -- As in `resolutionEquiv`, the underlying short complexes of modules agree by definition.
    ⟨fun hS ↦ (finiteProjectiveModulesExactStructure_conflation_iff R _).2
      ((finiteModulesExactStructure_conflation_iff R _).1 hS)⟩ n

/-- The Cartan map as an isomorphism, if every finitely generated module has a finite resolution by
finitely generated projective modules. -/
def cartanEquiv (h : ModuleCat.isFG R ≤
    (abelian (ModuleCat.{u} R)).admitsFiniteResolution (finiteProjectiveModules R)) :
    AlgebraicKGroup R n ≃* (finiteModulesExactStructure R).SmallKGroup.{u} n :=
  .ofBijective (cartanMap R n) (cartanMap_bijective n h)

/-- The isomorphism `cartanEquiv` is the Cartan map. -/
@[simp]
theorem cartanEquiv_apply (h : ModuleCat.isFG R ≤
    (abelian (ModuleCat.{u} R)).admitsFiniteResolution (finiteProjectiveModules R))
    (x : AlgebraicKGroup R n) : cartanEquiv n h x = cartanMap R n x :=
  (rfl)

/-- **The Cartan map of a left Noetherian ring is bijective** if every finitely generated module has
finite projective dimension. The dimensions need not have a common bound. -/
theorem cartanMap_bijective_of_finite_projectiveDimension [IsNoetherianRing R]
    (h : ∀ M : ModuleCat.{u} R, Module.Finite R M → ∃ d, HasProjectiveDimensionLE M d) :
    Function.Bijective (cartanMap R n) :=
  cartanMap_bijective n (finiteModules_le_admitsFiniteResolution_of_finite_projectiveDimension h)

end TauCeti.AlgebraicKGroup
