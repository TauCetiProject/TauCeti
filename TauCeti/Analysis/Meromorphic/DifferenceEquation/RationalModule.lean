/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Patching
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.EndpointCharts
import TauCeti.Analysis.Meromorphic.DifferenceEquation.Extension

/-!
# Rational q-difference modules and their connection data

Fix `q : ℂˣ`. Extending the scalars of a finite-dimensional `q`-difference module over `ℂ(z)` to
the meromorphic functions on `ℂ` and on `ℙ¹ \ {0}` gives two modules, together with an
isomorphism of their extensions to the meromorphic functions on `ℂˣ`. This file studies the
resulting functor `connectionDataFunctor q`, whose target is the categorical pullback of the two
restrictions to `ℂˣ`. No condition is put on the slopes of the module at `0` or at `∞`.

The functor is fully faithful (`fullyFaithfulConnectionDataFunctor`): a pair of horizontal maps over
the two charts which agree on `ℂˣ` is the same as one rational horizontal map. In particular two
rational modules are isomorphic exactly when their connection data are.

An object of the target whose two components have bases with the same finite index type is
isomorphic to the connection data of a rational module exactly when the matrix `P` of its comparison
isomorphism in these bases has a Birkhoff factorization `P = F_∞⁻¹ F₀`, with `F₀` invertible over
the meromorphic functions on `ℂ` and `F_∞` invertible over those on `ℙ¹ \ {0}`
(`essImage_connectionDataFunctor_iff`). If `B₀` and `B_∞` are the system matrices of the two
components, the rational module then has a system matrix `A` with
`A = σ_q(F₀) B₀ F₀⁻¹ = σ_q(F_∞) B_∞ F_∞⁻¹` (`exists_connectionDataFunctor_iso_of_mul_toMatrix_eq`).
Whether every `P` has such a factorization is not discussed here.

For `‖q‖ < 1` the modules over the two charts carry the same maps as their germs: extension of
scalars to the meromorphic germs at `0` (`fullyFaithfulExtendScalarsGermAtZero`) and at `∞`
(`fullyFaithfulExtendScalarsGermAtInfty`) is fully faithful, because the functional equation
continues a local horizontal map along the orbits of `z ↦ q z`.

## References

* T. Bridgeland and M. van der Put, *Riemann–Hilbert for linear q-difference equations*
  ([arXiv:2612.33045](https://arxiv.org/abs/2612.33045)), Lemmas 5.1–5.3 and Theorem 5.4.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. **16** (2007), §4, Lemma 4.2 and Theorem 4.3.
* J. Sauloy, *Galois theory of Fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Supér. **36**
  (2003), Proposition 3.1.1.3.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Module OnePoint
open Matrix (GeneralLinearGroup)
open TauCeti.FrobeniusModuleCat
open scoped CategoricalPullback

namespace TauCeti.RiemannSurface.MeromorphicFunction

/-! ### The connection data of a rational module -/

/-- The **connection data** of a finite-dimensional `q`-difference module over `ℂ(z)`: its
extensions to the meromorphic functions on `ℂ` and on `ℙ¹ \ {0}`, with the canonical isomorphism of
their extensions to the meromorphic functions on `ℂˣ`. A morphism of the target is a pair of
horizontal maps over the two charts which agree on `ℂˣ`. -/
abbrev connectionDataFunctor (q : ℂˣ) :
    (isFiniteProjective (TauCeti.RatFunc.rescale q).toRingHom).FullSubcategory ⥤
      (extendScalarsFiniteProjective _ (restrictPlaneToUnits_comp_rescalePlane q)) ⊡
        (extendScalarsFiniteProjective _ (restrictComplZeroToUnits_comp_rescaleComplZero q)) :=
  finiteProjectivePatchingFunctor (restrictRatFuncPlane_comp_rescale q)
    (restrictPlaneToUnits_comp_rescalePlane q) (restrictRatFuncComplZero_comp_rescale q)
    (restrictComplZeroToUnits_comp_rescaleComplZero q)
    restrictPlaneToUnits_comp_restrictRatFuncPlane

/-- **Rational horizontal maps are maps of connection data**: a pair of horizontal maps over `ℂ` and
over `ℙ¹ \ {0}` between the extensions of two rational `q`-difference modules which agree on `ℂˣ`
comes from exactly one rational horizontal map. -/
def fullyFaithfulConnectionDataFunctor (q : ℂˣ) : (connectionDataFunctor q).FullyFaithful :=
  fullyFaithfulFiniteProjectivePatchingFunctor _ fun _ _ ↦ existsUnique_ratFunc_of_restrict_eq

section Birkhoff

variable {q : ℂˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : (extendScalarsFiniteProjective _ (restrictPlaneToUnits_comp_rescalePlane q)) ⊡
    (extendScalarsFiniteProjective _ (restrictComplZeroToUnits_comp_rescaleComplZero q))}
  (b : Basis ι (MeromorphicFunction ℂ) T.fst.obj.carrier)
  (c : Basis ι (MeromorphicFunction (complZero ℂ)) T.snd.obj.carrier)

/-- **The rational module of a Birkhoff factorization.** Let `T` consist of `q`-difference modules
over the meromorphic functions on `ℂ` and on `ℙ¹ \ {0}`, with system matrices `B₀` and `B_∞` in
bases `b` and `c` with the same finite index type, and of an isomorphism over `ℂˣ` with matrix `P`
in these bases. If `F_∞ P = F₀` on `ℂˣ` for invertible matrices `F₀` over `ℂ` and `F_∞` over
`ℙ¹ \ {0}`, then `T` is isomorphic to the connection data of a rational module with a basis `d` in
which its system matrix `A` satisfies `A = σ_q(F₀) B₀ F₀⁻¹` on `ℂ` and `A = σ_q(F_∞) B_∞ F_∞⁻¹` on
`ℙ¹ \ {0}`. The isomorphism from `T` to the connection data has matrix `F₀` in the bases `b` and
`1 ⊗ dₖ`, and matrix `F_∞` in the bases `c` and `1 ⊗ dₖ`. -/
theorem exists_connectionDataFunctor_iso_of_mul_toMatrix_eq
    {F₀ : GL ι (MeromorphicFunction ℂ)}
    {FInfty : GL ι (MeromorphicFunction (complZero ℂ))}
    (h : FInfty.val.map restrictComplZeroToUnits.toRingHom *
        LinearMap.toMatrix (extendScalarsBasis _ (restrictPlaneToUnits_comp_rescalePlane q) b)
          (extendScalarsBasis _ (restrictComplZeroToUnits_comp_rescaleComplZero q) c)
          T.iso.hom.hom.hom.f.hom =
      F₀.val.map restrictPlaneToUnits.toRingHom) :
    ∃ (M : (isFiniteProjective (TauCeti.RatFunc.rescale q).toRingHom).FullSubcategory)
      (d : Basis ι (RatFunc ℂ) M.obj.carrier) (e : (connectionDataFunctor q).obj M ≅ T),
      GeneralLinearGroup.map restrictRatFuncPlane.toRingHom (M.obj.systemMatrix d) =
          GeneralLinearGroup.map (rescalePlane q).toRingHom F₀ * T.fst.obj.systemMatrix b * F₀⁻¹ ∧
        GeneralLinearGroup.map restrictRatFuncComplZero.toRingHom (M.obj.systemMatrix d) =
          GeneralLinearGroup.map (rescaleComplZero q).toRingHom FInfty *
            T.snd.obj.systemMatrix c * FInfty⁻¹ ∧
        LinearMap.toMatrix b (extendScalarsBasis _ (restrictRatFuncPlane_comp_rescale q) d)
          e.inv.fst.hom.hom.f.hom = F₀.val ∧
        LinearMap.toMatrix c (extendScalarsBasis _ (restrictRatFuncComplZero_comp_rescale q) d)
          e.inv.snd.hom.hom.f.hom = FInfty.val :=
  exists_finiteProjectivePatchingFunctor_iso_of_mul_toMatrix_eq _
    (fun _ _ ↦ existsUnique_ratFunc_of_restrict_eq) b c h

/-- **Connection data and Birkhoff factorization.** Let `T` consist of `q`-difference modules over
the meromorphic functions on `ℂ` and on `ℙ¹ \ {0}`, with bases `b` and `c` with the same finite
index type, and of an isomorphism over `ℂˣ` with matrix `P` in these bases. Then `T` is isomorphic
to the connection data of a rational `q`-difference module exactly when `F_∞ P = F₀` for some
invertible matrices `F₀` over the meromorphic functions on `ℂ` and `F_∞` over those on
`ℙ¹ \ {0}`. -/
theorem essImage_connectionDataFunctor_iff :
    (connectionDataFunctor q).essImage T ↔
      ∃ (F₀ : GL ι (MeromorphicFunction ℂ))
        (FInfty : GL ι (MeromorphicFunction (complZero ℂ))),
        FInfty.val.map restrictComplZeroToUnits.toRingHom *
            LinearMap.toMatrix
              (extendScalarsBasis _ (restrictPlaneToUnits_comp_rescalePlane q) b)
              (extendScalarsBasis _ (restrictComplZeroToUnits_comp_rescaleComplZero q) c)
              T.iso.hom.hom.hom.f.hom =
          F₀.val.map restrictPlaneToUnits.toRingHom :=
  essImage_finiteProjectivePatchingFunctor_iff _ (fun _ _ ↦ existsUnique_ratFunc_of_restrict_eq) b c

end Birkhoff

/-! ### Germs at the endpoints -/

/-- For `‖q‖ < 1`, a horizontal map between the germs at `0` of two `q`-difference modules over the
meromorphic functions on `ℂ` extends uniquely to a horizontal map between the modules. -/
def fullyFaithfulExtendScalarsGermAtZero {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (extendScalarsFiniteProjective _ (germAtZero_comp_rescalePlane q)).FullyFaithful :=
  fullyFaithfulExtendScalarsFiniteProjective _ _ fun M N ↦
    have := (isFiniteProjective_iff.mp M.property).1
    have := (isFiniteProjective_iff.mp N.property).1
    bijective_extendScalars_map_of_basis (Module.finBasis _ _) (Module.finBasis _ _) _ _
      germAtZero.toRingHom.injective fun H₀ hH₀ ↦
        (existsUnique_horizontalOnPlane_of_map_germAtZero hq _ _
          ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)) H₀ hH₀).exists.imp fun _ h ↦ h.1

/-- For `‖q‖ < 1`, a horizontal map between the germs at `∞` of two `q`-difference modules over the
meromorphic functions on `ℙ¹ \ {0}` extends uniquely to a horizontal map between the modules. In the
coordinate `w = z⁻¹` the germs are modules for `w ↦ q⁻¹ w`. -/
def fullyFaithfulExtendScalarsGermAtInfty {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) :
    (extendScalarsFiniteProjective _ (germAtInfty_comp_rescaleComplZero q)).FullyFaithful :=
  fullyFaithfulExtendScalarsFiniteProjective _ _ fun M N ↦
    have := (isFiniteProjective_iff.mp M.property).1
    have := (isFiniteProjective_iff.mp N.property).1
    bijective_extendScalars_map_of_basis (Module.finBasis _ _) (Module.finBasis _ _) _ _
      germAtInfty.toRingHom.injective fun H₀ hH₀ ↦
        (existsUnique_horizontalOnComplZero_of_map_germAtInfty hq _
          ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)) _ H₀ hH₀).exists.imp
            fun _ h ↦ h.1

end TauCeti.RiemannSurface.MeromorphicFunction
