/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.ExtTransposeTensor
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.InverseTranslate.Ext
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.RegularExtTensor
import TauCeti.RingTheory.GlobalDimension.MulOpposite

/-!
# The inverse Auslander–Reiten translate as a tensor product

Let `A` be an Artin algebra over `R`, and let `D = Hom_R(-, E)` be the duality given by a finite
injective `R`-module `E` with `length_R Hom_R(R/𝔪, E) = 1` for every maximal ideal `𝔪`. Suppose the
dual `D A` of the regular module has a finite projective resolution `0 → P₁ → P₀ → D A → 0`, and let
`Tr (D A)` be its Auslander–Reiten transpose, a right `A`-module; taking `M = A` in
`TauCeti.transposeTensorEquivExt` gives an `R`-linear equivalence
`Tr (D A) ⊗_A A ≃ Ext¹_A(D A, A)`. This file proves that for every finitely generated left
module `M` whose right dual `D M` has projective dimension at most one there is an `R`-linear
equivalence

`τ⁻ M ≃ Tr (D A) ⊗_A M`

(`ModuleCat.nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct`). It combines
`τ⁻ M ≃ Ext¹_A(D A, M)` (`ModuleCat.nonempty_baseLinearEquiv_arInverseTranslate_ext`) with the
computation of `Ext¹` by the transpose (`TauCeti.transposeTensorEquivExt`). Such a resolution exists
when `D A` has projective dimension at most one
(`ModuleCat.exists_finiteProjectivePresentation_matlisDualOpObj_injective_p`).

Over a hereditary Artin algebra, for instance the path algebra of a finite quiver without oriented
cycles over a field, both projective dimension bounds hold, so `τ⁻ M ≃ Tr (D A) ⊗_A M` for every
finitely generated `M` (`ModuleCat` theorem
`exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct_of_hereditary`).

The transpose depends on the chosen resolution. Replacing it by `Ext¹_A(D A, A)`, a right
`A`-module through right multiplication on `A` (`ModuleCat.LeftRegularExt`), gives the canonical
form

`τ⁻ M ≃ Ext¹_A(D A, A) ⊗_A M`

(`ModuleCat.nonempty_linearEquiv_arInverseTranslate_regularExtTensor`, and
`ModuleCat.nonempty_linearEquiv_arInverseTranslate_regularExtTensor_of_hereditary` over a
hereditary Artin algebra), through the comparison `Ext¹_A(D A, A) ⊗_A M ≃ Ext¹_A(D A, M)` of
`TauCeti.regularExtTensorEquivExt`, which is natural in `M`. This is the hereditary description of
the inverse translate by tensoring with `Ext¹_A(D A, A)`, which underlies the identification of the
preprojective algebra of a quiver with the tensor algebra of `Ext¹_{kQ}(D(kQ), kQ)`.

With both actions, `Ext¹_A(D A, A)` is an `A`-bimodule: `A` acts on the left by precomposition
through the right `A`-module structure of `D A` (`TauCeti.matlisDualRightRegularEnd`). Then
`τ⁻ M` is isomorphic as a left `A`-module to `Ext¹_A(D A, A) ⊗_A M`, the value at `M` of the
tensor functor `TauCeti.BalancedTensorProduct.bimodLeftFunctor`
(`ModuleCat.nonempty_iso_arInverseTranslate_bimodLeftFunctor_obj`, and
`ModuleCat.nonempty_iso_arInverseTranslate_bimodLeftFunctor_obj_of_hereditary` over a hereditary
Artin algebra). The underlying identification `Ext¹_A(D A, -) ≅ Ext¹_A(D A, A) ⊗_A -` is a natural
isomorphism of functors to left `A`-modules (`TauCeti.bimodLeftFunctorRegularExtIso`), and
`Ext¹_A(D A, -)` is left adjoint to `Hom_A(Ext¹_A(D A, A), -)`
(`TauCeti.extWithSourceActionFunctorAdjunction`). The isomorphism with `τ⁻ M` itself is still
chosen for each `M` separately.

## References

* J. Grant, *The Nakayama automorphism of a self-injective preprojective algebra*,
  https://arxiv.org/abs/1906.11817, Proposition 2.5.
* W. Crawley-Boevey, *Preprojective algebras, differential operators and a Conze embedding for
  deformations of Kleinian singularities*, Comment. Math. Helv. 74 (1999), Lemma 2.2.
* C. M. Ringel, *The preprojective algebra of a quiver*, in *Algebras and modules II*, CMS Conf.
  Proc. 24 (1998), 467--480.
-/

public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Abelian TauCeti TauCeti.Abelian
open scoped ModuleCat.Algebra

universe u w a

attribute [local instance] moduleOfAlgebra isScalarTower_moduleOfAlgebra

variable (R : Type w) [CommRing R] (E : Type w) [AddCommGroup E] [Module R E]
  {A : Type a} [Ring A] [Algebra R A]

variable [IsArtinianRing R] [Module.Finite R E] [Module.Finite R A]

/-- If the dual `D A` of the regular module has projective dimension at most one, it has a finite
projective resolution `0 → P₁ → P₀ → D A → 0` of length one: a finite projective presentation
whose relation map is injective. -/
theorem exists_finiteProjectivePresentation_matlisDualOpObj_injective_p
    [HasProjectiveDimensionLE (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))) 1] :
    ∃ Q : FiniteProjectivePresentation
      (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))), Function.Injective Q.p := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have : Module.Finite Aᵐᵒᵖ A := Module.Finite.of_restrictScalars_finite R Aᵐᵒᵖ A
  have : Module.Finite Aᵐᵒᵖ (ULift.{max u w} A) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := Aᵐᵒᵖ) (M := A)).symm
  have := finite_matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))
  have : Module.FinitePresentation A
      (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))) :=
    Module.finitePresentation_of_finite A _
  exact FiniteProjectivePresentation.exists_injective_p_of_hasProjectiveDimensionLE_one
    inferInstance

variable [Module.Injective R E]

/-- **The inverse Auslander–Reiten translate as a tensor product.** Let
`0 → P₁ → P₀ → D A → 0` be a finite projective resolution of the dual of the regular module, given
by a finite projective presentation `Q` with injective relation map, and let `M` be a finitely
generated left module whose right dual `D M` has projective dimension at most one, as holds for
every `M` over a hereditary Artin algebra. Then the inverse translate `τ⁻ M` is `R`-linearly
equivalent to the tensor product with `M` of the Auslander–Reiten transpose `Tr (D A)` of `Q`. -/
theorem nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct
    (Q : FiniteProjectivePresentation
      (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))))
    (hp : Function.Injective Q.p) (M : ModuleCat.{max a u w} A) [Module.Finite A M]
    [HasProjectiveDimensionLE (matlisDualObj R E M) 1]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≃ₗ[R]
      BalancedTensorProduct R A (AuslanderReitenTranspose Q.p) M) := by
  obtain ⟨e⟩ := nonempty_baseLinearEquiv_arInverseTranslate_ext.{u, w, a} R E M hE
  exact ⟨e.trans (transposeTensorEquivExt R (Q.shortExact_shortComplex hp) M).symm⟩

/-- **The inverse Auslander–Reiten translate over a hereditary Artin algebra.** If every left
`A`-module has projective dimension at most one, the dual `D A` of the regular module has a finite
projective resolution `0 → P₁ → P₀ → D A → 0`, and for every finitely generated left module `M` the
inverse translate `τ⁻ M` is `R`-linearly equivalent to the tensor product with `M` of the
Auslander–Reiten transpose `Tr (D A)` of this resolution. -/
theorem exists_forall_nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct_of_hereditary
    [∀ N : ModuleCat.{max a u w} A, HasProjectiveDimensionLE N 1]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    ∃ Q : FiniteProjectivePresentation
      (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))),
      Function.Injective Q.p ∧ ∀ (M : ModuleCat.{max a u w} A) [Module.Finite A M],
        Nonempty (arInverseTranslate.{w, a, u} R E M ≃ₗ[R]
          BalancedTensorProduct R A (AuslanderReitenTranspose Q.p) M) := by
  obtain ⟨Q, hQ⟩ := exists_finiteProjectivePresentation_matlisDualOpObj_injective_p.{u, w, a} R E
    (A := A)
  refine ⟨Q, hQ, fun M _ ↦ ?_⟩
  have := hasProjectiveDimensionLE_mulOpposite_of_moduleFinite.{max a u w} R (n := 1)
    (fun _ ↦ inferInstance) (matlisDualObj R E M)
  exact nonempty_linearEquiv_arInverseTranslate_balancedTensorProduct R E Q hQ M hE

open scoped ModuleCat.LeftRegularExt in
/-- **The inverse Auslander–Reiten translate is tensoring with `Ext¹_A(D A, A)`.** If the dual
`D A` of the regular module and the right dual `D M` of a finitely generated left module `M` have
projective dimension at most one, then `τ⁻ M` is `R`-linearly equivalent to
`Ext¹_A(D A, A) ⊗_A M`, where `A` acts on the right of `Ext¹_A(D A, A)` through right
multiplication on the regular module. -/
theorem nonempty_linearEquiv_arInverseTranslate_regularExtTensor
    [HasProjectiveDimensionLE (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))) 1]
    (M : ModuleCat.{max a u w} A) [Module.Finite A M]
    [HasProjectiveDimensionLE (matlisDualObj R E M) 1]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≃ₗ[R]
      BalancedTensorProduct R A
        (Ext (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A)))
          (ModuleCat.of A (ULift.{max u w} A)) 1) M) := by
  obtain ⟨Q, hQ⟩ := exists_finiteProjectivePresentation_matlisDualOpObj_injective_p.{u, w, a} R E
    (A := A)
  obtain ⟨e⟩ := nonempty_baseLinearEquiv_arInverseTranslate_ext.{u, w, a} R E M hE
  exact ⟨e.trans (regularExtTensorEquivExt R (Q.shortExact_shortComplex hQ) M).symm⟩

open scoped ModuleCat.LeftRegularExt in
/-- **The inverse Auslander–Reiten translate over a hereditary Artin algebra is tensoring with
`Ext¹_A(D A, A)`.** If every left `A`-module has projective dimension at most one, then for every
finitely generated left module `M` the inverse translate `τ⁻ M` is `R`-linearly equivalent to
`Ext¹_A(D A, A) ⊗_A M`, where `A` acts on the right of `Ext¹_A(D A, A)` through right
multiplication on the regular module. -/
theorem nonempty_linearEquiv_arInverseTranslate_regularExtTensor_of_hereditary
    [∀ N : ModuleCat.{max a u w} A, HasProjectiveDimensionLE N 1]
    (M : ModuleCat.{max a u w} A) [Module.Finite A M]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≃ₗ[R]
      BalancedTensorProduct R A
        (Ext (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A)))
          (ModuleCat.of A (ULift.{max u w} A)) 1) M) := by
  have := hasProjectiveDimensionLE_mulOpposite_of_moduleFinite.{max a u w} R (n := 1)
    (fun _ ↦ inferInstance) (matlisDualObj R E M)
  exact nonempty_linearEquiv_arInverseTranslate_regularExtTensor R E M hE

open scoped ModuleCat.LeftRegularExt in
/-- **The inverse Auslander–Reiten translate is tensoring with the bimodule `Ext¹_A(D A, A)`.** If
the dual `D A` of the regular module and the right dual `D M` of a finitely generated left module
`M` have projective dimension at most one, then `τ⁻ M` is isomorphic, as a left `A`-module, to
`Ext¹_A(D A, A) ⊗_A M`. Here `Ext¹_A(D A, A)` is an `A`-bimodule: `A` acts on the left by
precomposition through the right `A`-module structure of `D A`
(`TauCeti.matlisDualRightRegularEnd`), and on the right through right multiplication on the
regular module; the tensor product is the value at `M` of the functor
`TauCeti.BalancedTensorProduct.bimodLeftFunctor`, which is left adjoint to
`Hom_A(Ext¹_A(D A, A), -)`. -/
theorem nonempty_iso_arInverseTranslate_bimodLeftFunctor_obj
    [HasProjectiveDimensionLE (matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ (ULift.{max u w} A))) 1]
    (M : ModuleCat.{max a u w} A) [Module.Finite A M]
    [HasProjectiveDimensionLE (matlisDualObj R E M) 1]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≅
      (BalancedTensorProduct.bimodLeftFunctor A A
        (ExtWithSourceAction (matlisDualRightRegularEnd.{u, w, w, a} R E (A := A))
          (ModuleCat.of A (ULift.{max u w} A)) 1)).obj M) := by
  obtain ⟨Q, hQ⟩ := exists_finiteProjectivePresentation_matlisDualOpObj_injective_p.{u, w, a} R E
    (A := A)
  obtain ⟨e⟩ := nonempty_linearEquiv_arInverseTranslate_ext.{u, w, a} R E M hE
  exact ⟨e.toModuleIso ≪≫
    ((bimodLeftFunctorRegularExtIso (Q.shortExact_shortComplex hQ) _).app M).symm⟩

open scoped ModuleCat.LeftRegularExt in
/-- **The inverse Auslander–Reiten translate over a hereditary Artin algebra is tensoring with the
bimodule `Ext¹_A(D A, A)`.** If every left `A`-module has projective dimension at most one, then for
every finitely generated left module `M` the inverse translate `τ⁻ M` is isomorphic, as a left
`A`-module, to `Ext¹_A(D A, A) ⊗_A M`, the value at `M` of
`TauCeti.BalancedTensorProduct.bimodLeftFunctor` for the bimodule `Ext¹_A(D A, A)`. -/
theorem nonempty_iso_arInverseTranslate_bimodLeftFunctor_obj_of_hereditary
    [∀ N : ModuleCat.{max a u w} A, HasProjectiveDimensionLE N 1]
    (M : ModuleCat.{max a u w} A) [Module.Finite A M]
    (hE : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Module.length R (R ⧸ 𝔪 →ₗ[R] E) = 1) :
    Nonempty (arInverseTranslate.{w, a, u} R E M ≅
      (BalancedTensorProduct.bimodLeftFunctor A A
        (ExtWithSourceAction (matlisDualRightRegularEnd.{u, w, w, a} R E (A := A))
          (ModuleCat.of A (ULift.{max u w} A)) 1)).obj M) := by
  have := hasProjectiveDimensionLE_mulOpposite_of_moduleFinite.{max a u w} R (n := 1)
    (fun _ ↦ inferInstance) (matlisDualObj R E M)
  exact nonempty_iso_arInverseTranslate_bimodLeftFunctor_obj R E M hE

end ModuleCat
