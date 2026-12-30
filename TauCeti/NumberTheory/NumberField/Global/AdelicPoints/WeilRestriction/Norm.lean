/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.WeilRestriction.Norm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.WeilRestriction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.BaseChange

/-!
# The relative norm of Weil restrictions on ideles

Let `L/E/F` be a tower of number fields. The adelic points of `Res_{E/F} 𝔾ₘ` over `F` are the ideles
of `E`, and those of `Res_{L/F} 𝔾ₘ` are the ideles of `L`. Under these identifications the
homomorphism `N_{L/E} : Res_{L/F} 𝔾ₘ → Res_{E/F} 𝔾ₘ` over `F`
(`TauCeti.Algebra.WeilRestriction.multiplicativeGroupNorm`) is the idele norm of `L/E`, and
similarly on finite ideles.

Consequently, for a homomorphism `f : Res_{E/F} 𝔾ₘ → G` over `F`, the homomorphism induced by
`f ∘ N_{L/E}` from the ideles of `L` to `G(𝔸_F)` is the idele norm followed by the homomorphism
induced by `f`.

## Main results

* `multiplicativeGroupAdelicPointsContinuousMulEquiv_mapDomain_multiplicativeGroupNorm` and
  `multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv_mapDomain_multiplicativeGroupNorm`, in
  the namespace `TauCeti.Algebra.WeilRestriction`: on adelic points `N_{L/E}` is the idele norm.
* `TauCeti.Algebra.WeilRestriction.idelePointsHom_multiplicativeGroupNorm_comp` and
  `TauCeti.Algebra.WeilRestriction.finiteIdelePointsHom_multiplicativeGroupNorm_comp`: the
  homomorphisms on ideles induced by `f ∘ N_{L/E}`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §12, p. 114.
-/

public section

open IsDedekindDomain NumberField WithConv TauCeti.GlobalNumberFields
open scoped LaurentPolynomial TensorProduct TauCeti.PointTopology

namespace TauCeti.Algebra.WeilRestriction

variable {F E L : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Field L]
  [NumberField L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]

/-- **On adelic points, the relative norm is the idele norm.** The idele of `E` attached to the
image under `N_{L/E}` of an `𝔸_F`-point `x` of `Res_{L/F} 𝔾ₘ` is the norm of the idele of `L`
attached to `x`. -/
theorem multiplicativeGroupAdelicPointsContinuousMulEquiv_mapDomain_multiplicativeGroupNorm
    (x : AdelicPoints (𝓞 F) F (WeilRestriction F L L[T;T⁻¹])) :
    multiplicativeGroupAdelicPointsContinuousMulEquiv F E
        (BialgHom.mapDomain (multiplicativeGroupNorm F E L) x) =
      ideleNormMap E L (multiplicativeGroupAdelicPointsContinuousMulEquiv F L x) := by
  rw [multiplicativeGroupAdelicPointsContinuousMulEquiv_apply (E := L),
    ← adelicPointsContinuousMulEquiv_mapDomain_compBialgEquiv (E := E),
    ← multiplicativeGroupAdelicPointsContinuousMulEquiv_apply,
    multiplicativeGroupNorm_eq_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    multiplicativeGroupAdelicPointsContinuousMulEquiv_apply,
    adelicPointsContinuousMulEquiv_mapDomain_mapBialgHom,
    NormTorus.pointsMulEquiv_mapDomain_normBialgHom]
  apply Units.ext
  rw [coe_ideleNormMap, val_multiplicativeGroupAdelicPointsContinuousMulEquiv_apply,
    adeleNorm_adeleBaseChangeAlgEquiv]
  exact NormTorus.coe_norm _

/-- **On finite adelic points, the relative norm is the norm of finite ideles.** The finite idele of
`E` attached to the image under `N_{L/E}` of an `𝔸_F^f`-point `x` of `Res_{L/F} 𝔾ₘ` is the norm of
the finite idele of `L` attached to `x`. -/
theorem multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv_mapDomain_multiplicativeGroupNorm
    (x : AdelicPoints.FiniteAdelicPoints (𝓞 F) F (WeilRestriction F L L[T;T⁻¹])) :
    multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv F E
        (BialgHom.mapDomain (multiplicativeGroupNorm F E L) x) =
      Units.map (finiteAdeleNorm E L)
        (multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv F L x) := by
  rw [multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv_apply (E := L),
    ← finiteAdelicPointsContinuousMulEquiv_mapDomain_compBialgEquiv (E := E),
    ← multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv_apply,
    multiplicativeGroupNorm_eq_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv_apply,
    finiteAdelicPointsContinuousMulEquiv_mapDomain_mapBialgHom,
    NormTorus.pointsMulEquiv_mapDomain_normBialgHom]
  apply Units.ext
  rw [Units.coe_map, val_multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv_apply,
    finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv]
  exact NormTorus.coe_norm _

variable {H : Type*} [Semiring H] [Bialgebra F H]

/-- **The relative norm on ideles.** Let `f : Res_{E/F} 𝔾ₘ → G` be a homomorphism over `F`. On the
ideles of `L`, the homomorphism induced by `f ∘ N_{L/E}` is the idele norm of `L/E` followed by the
homomorphism induced by `f`. -/
@[simp]
theorem idelePointsHom_multiplicativeGroupNorm_comp (f : H →ₐc[F] WeilRestriction F E E[T;T⁻¹])
    (a : IdeleGroup (𝓞 L) L) :
    idelePointsHom ((multiplicativeGroupNorm F E L).comp f) a =
      idelePointsHom f (ideleNormMap E L a) := by
  rw [idelePointsHom_apply, idelePointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  congr 1
  rw [ContinuousMulEquiv.eq_symm_apply,
    multiplicativeGroupAdelicPointsContinuousMulEquiv_mapDomain_multiplicativeGroupNorm,
    ContinuousMulEquiv.apply_symm_apply]

/-- **The relative norm on finite ideles.** Let `f : Res_{E/F} 𝔾ₘ → G` be a homomorphism over `F`.
On the finite ideles of `L`, the homomorphism induced by `f ∘ N_{L/E}` is the norm of finite ideles
of `L/E` followed by the homomorphism induced by `f`. -/
@[simp]
theorem finiteIdelePointsHom_multiplicativeGroupNorm_comp
    (f : H →ₐc[F] WeilRestriction F E E[T;T⁻¹]) (a : (FiniteAdeleRing (𝓞 L) L)ˣ) :
    finiteIdelePointsHom ((multiplicativeGroupNorm F E L).comp f) a =
      finiteIdelePointsHom f (Units.map (finiteAdeleNorm E L) a) := by
  rw [finiteIdelePointsHom_apply, finiteIdelePointsHom_apply, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply]
  congr 1
  rw [ContinuousMulEquiv.eq_symm_apply,
    multiplicativeGroupFiniteAdelicPointsContinuousMulEquiv_mapDomain_multiplicativeGroupNorm,
    ContinuousMulEquiv.apply_symm_apply]

end TauCeti.Algebra.WeilRestriction
