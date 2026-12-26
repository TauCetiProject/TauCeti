/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.IdealLocus
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.BaseChange

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Arbitrary base change of closed subschemes of the relative Grassmannian

Let `f : Y ⟶ X` be a morphism of schemes, `E` a quasi-coherent `𝒪_X`-module and `k` a natural
number. The relative Grassmannian `G(k, f^* E)` is the base change `Y ×_X G(k, E)`, through the
comparison morphism `AlgebraicGeometry.Scheme.Hom.pullbackGrassmannianHom f E k`
(`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackGrassmannianHom`). This file proves that closed
subschemes of relative Grassmannians cut out by closed conditions on points
(`AlgebraicGeometry.Scheme.Modules.grassmannianIdealLocus`) are compatible with this base change.

Let `I` be such a closed condition for `E`, and `I'` one for `f^* E`. Over an affine open `V` of
`Y` lying over an affine open `U` of `X`, the sections `Γ(f^* E, V)` are the base change of
`Γ(E, U)` along `Γ(X, U) → Γ(Y, V)`
(`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE_appLE`), so a point of the
Grassmannian of `Γ(f^* E, V)` over a `Γ(Y, V)`-algebra `A` is also a point of the Grassmannian of
`Γ(E, U)` over `A` (`IsBaseChange.grassmannianEquiv`). Suppose that `I'` of a point is `I` of the
same point read in this way. Then the inverse image of the closed subscheme cut out by `I` in
`G(k, E)` is the closed subscheme cut out by `I'` in `G(k, f^* E)`
(`AlgebraicGeometry.Scheme.Hom.comap_pullbackGrassmannianHom_grassmannianIdealLocus`), and the
latter is the base change of the former along `f`
(`AlgebraicGeometry.Scheme.Hom.isPullback_pullbackGrassmannianHom_grassmannianIdealLocus`).

The affine opens `V` of `Y` mapping into an affine open of `X` cover `Y`, but an arbitrary affine
open of `Y` need not map into an affine open of `X`. So the comparison is made on the parts of
`G(k, f^* E)` over such `V` only, which cover it
(`AlgebraicGeometry.Scheme.Hom.grassmannian_idealSheafData_ext_of_affinePairs`). On the part over
`V` the comparison morphism is the base change morphism of Grassmannian schemes over `Spec Γ(Y, V)`
(`AlgebraicGeometry.Scheme.Hom.grassmannianι_pullbackGrassmannianHom`), along which the affine
statement is `IsBaseChange.comap_grassmannianSchemeHom_schemeIdealLocus`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.comap_pullbackGrassmannianHom_grassmannianIdealLocus`: the inverse
  image of a closed locus along `G(k, f^* E) ⟶ G(k, E)`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_pullbackGrassmannianHom_grassmannianIdealLocus`: **base
  change of closed loci**; the closed locus in `G(k, f^* E)` is its fibre product with `Y` over `X`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7 and
  (9.9.4.1), for closed conditions on the Grassmannian and its base change.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian
  Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

open Modules

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (E : X.Modules) [E.IsQuasicoherent] {k : ℕ}
  (I : ∀ (U : X.affineOpens) {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A],
    G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A) → Ideal A)
  (hI : ∀ (U : X.affineOpens) {A B : Type u} [CommRing A] [Algebra Γ(X, U.val) A] [CommRing B]
    [Algebra Γ(X, U.val) B] (g : A →ₐ[Γ(X, U.val)] B)
    (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)), I U (map g N) = Ideal.map g (I U N))
  (hres : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    ∀ {A : Type u} [CommRing A] [Algebra Γ(X, V.val) A] [Algebra Γ(X, U.val) A]
      [IsScalarTower Γ(X, U.val) Γ(X, V.val) A] (N : G(k, A ⊗[Γ(X, V.val)] Γ(E, V.val); A)),
      I U ((E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).grassmannianEquiv A N) = I V N)
  (I' : ∀ (V : Y.affineOpens) {A : Type u} [CommRing A] [Algebra Γ(Y, V.val) A],
    G(k, A ⊗[Γ(Y, V.val)] Γ((Modules.pullback f).obj E, V.val); A) → Ideal A)
  (hI' : ∀ (V : Y.affineOpens) {A B : Type u} [CommRing A] [Algebra Γ(Y, V.val) A] [CommRing B]
    [Algebra Γ(Y, V.val) B] (g : A →ₐ[Γ(Y, V.val)] B)
    (N : G(k, A ⊗[Γ(Y, V.val)] Γ((Modules.pullback f).obj E, V.val); A)),
      I' V (map g N) = Ideal.map g (I' V N))
  (hres' : ∀ {V W : Y.affineOpens} (h : W.val ≤ V.val),
    letI := restrictionAlgebra h
    letI := restrictionModule ((Modules.pullback f).obj E) h
    haveI := isScalarTower_restriction ((Modules.pullback f).obj E) h
    ∀ {A : Type u} [CommRing A] [Algebra Γ(Y, W.val) A] [Algebra Γ(Y, V.val) A]
      [IsScalarTower Γ(Y, V.val) Γ(Y, W.val) A]
      (N : G(k, A ⊗[Γ(Y, W.val)] Γ((Modules.pullback f).obj E, W.val); A)),
      I' V ((((Modules.pullback f).obj E).isBaseChange_sectionsRestrictionLinearMap V.property
        W.property h fun _ ↦ rfl).grassmannianEquiv A N) = I' W N)
  (hII' : ∀ {U : X.affineOpens} {V : Y.affineOpens} (h : V.val ≤ f ⁻¹ᵁ U.val),
    letI := (f.appLE U.val V.val h).hom.toAlgebra
    letI := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val h).hom
    haveI := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
    ∀ {A : Type u} [CommRing A] [Algebra Γ(Y, V.val) A] [Algebra Γ(X, U.val) A]
      [IsScalarTower Γ(X, U.val) Γ(Y, V.val) A]
      (N : G(k, A ⊗[Γ(Y, V.val)] Γ((Modules.pullback f).obj E, V.val); A)),
      I U ((f.isBaseChange_pullbackSectionsLE_appLE E U.property V.property h).grassmannianEquiv
        A N) = I' V N)

include hII' in
/-- **The inverse image of a closed locus along base change.** Let `I` be a closed condition on the
points of the Grassmannians of the sections of `E`, and `I'` one for `f^* E`, such that over affine
opens `V ≤ f⁻¹ U` the condition `I' V` on a point is the condition `I U` on the same point read
through `Γ(f^* E, V) = Γ(Y, V) ⊗[Γ(X, U)] Γ(E, U)`. Then the inverse image along
`G(k, f^* E) ⟶ G(k, E)` of the closed subscheme cut out by `I` is the closed subscheme cut out by
`I'`. -/
theorem comap_pullbackGrassmannianHom_grassmannianIdealLocus :
    (grassmannianIdealLocus E I hI hres).comap (f.pullbackGrassmannianHom E k) =
      grassmannianIdealLocus ((Modules.pullback f).obj E) I' hI' hres' := by
  refine f.grassmannian_idealSheafData_ext_of_affinePairs fun V U hVU ↦ ?_
  rw [← comap_comp, f.grassmannianι_pullbackGrassmannianHom E k hVU, comap_comp,
    comap_grassmannianι_grassmannianIdealLocus, comap_grassmannianι_grassmannianIdealLocus]
  let := (f.appLE U.val V.val hVU).hom.toAlgebra
  let := Module.compHom Γ((Modules.pullback f).obj E, V.val) (f.appLE U.val V.val hVU).hom
  have := IsScalarTower.of_compHom Γ(X, U.val) Γ(Y, V.val) Γ((Modules.pullback f).obj E, V.val)
  exact IsBaseChange.comap_grassmannianSchemeHom_schemeIdealLocus _ (I U) (hI U) (I' V) (hI' V)
    (hII' hVU)

include hII' in
/-- **Base change of closed loci of the relative Grassmannian.** Under the hypothesis of
`AlgebraicGeometry.Scheme.Hom.comap_pullbackGrassmannianHom_grassmannianIdealLocus`, the closed
subscheme of `G(k, f^* E)` cut out by `I'`, as a scheme over `Y`, is the base change along `f` of
the closed subscheme of `G(k, E)` cut out by `I`, as a scheme over `X`. -/
theorem isPullback_pullbackGrassmannianHom_grassmannianIdealLocus :
    IsPullback
      (subschemeMap (grassmannianIdealLocus ((Modules.pullback f).obj E) I' hI' hres')
        (grassmannianIdealLocus E I hI hres) (f.pullbackGrassmannianHom E k)
        (le_map_iff_comap_le.2
          (f.comap_pullbackGrassmannianHom_grassmannianIdealLocus E I hI hres I' hI' hres'
            hII').le))
      ((grassmannianIdealLocus ((Modules.pullback f).obj E) I' hI' hres').subschemeι ≫
        grassmannianToBase ((Modules.pullback f).obj E) k)
      ((grassmannianIdealLocus E I hI hres).subschemeι ≫ grassmannianToBase E k) f :=
  isPullback_subschemeMap_of_eq
    (f.comap_pullbackGrassmannianHom_grassmannianIdealLocus E I hI hres I' hI' hres' hII').symm
    (f.isPullback_pullbackGrassmannianHom E k).flip

end AlgebraicGeometry.Scheme.Hom
