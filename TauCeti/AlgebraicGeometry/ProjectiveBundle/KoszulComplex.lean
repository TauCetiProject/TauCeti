/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Twist
public import TauCeti.AlgebraicGeometry.Modules.KoszulComplex.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Basic

/-!
# The Koszul complex of a projective bundle

Let `E` be a quasi-coherent module on a scheme `S` and `π : P(E) ⟶ S` its projective bundle, which
parametrizes line bundle quotients of `E`. Twisting the universal quotient `π^* E ⟶ 𝒪(1)` by
`𝒪(-1)` gives an epimorphism `π^* E ⊗ 𝒪(-1) ⟶ 𝒪`. Its Koszul complex

`⋯ ⟶ π^*(⋀² E) ⊗ 𝒪(-2) ⟶ π^* E ⊗ 𝒪(-1) ⟶ 𝒪 ⟶ 0`

is exact, and this file identifies its terms.

## Main declarations

* `projectiveBundle.twistedUniversalQuotient`: the epimorphism `π^* E ⊗ 𝒪(-1) ⟶ 𝒪`;
* `projectiveBundle.exteriorPowerTensorTwistingSheafIso`: the isomorphism
  `⋀ⁿ(π^* E ⊗ 𝒪(-1)) ≅ π^*(⋀ⁿ E) ⊗ 𝒪(-n)`;
* `projectiveBundle.isZero_koszulComplex_X`: for a vector bundle the terms above the rank
  at every point vanish.

## References

* D. Quillen, *Higher algebraic K-theory: I*, §8.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived categories*,
  §4.6.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable (S : Scheme.{u}) (E : S.Modules) [E.IsQuasicoherent]

/-- The universal quotient `π^* E ⟶ 𝒪(1)` of the projective bundle `P(E)`, twisted by `𝒪(-1)`: the
epimorphism `π^* E ⊗ 𝒪(-1) ⟶ 𝒪(1) ⊗ 𝒪(-1) ≅ 𝒪`. -/
def twistedUniversalQuotient :
    (Scheme.Modules.pullback (projection S E)).obj E ⊗ (twistingSheaf S E (-1)).obj ⟶
      𝟙_ (projectiveBundle S E).Modules :=
  universalQuotient S E ▷ (twistingSheaf S E (-1)).obj ≫
    (twistingSheafObjTensorIso S E (add_neg_cancel 1)).hom ≫
      ((SheafOfModules.isInvertible _).ι.mapIso (tensorUnitIsoTwistingSheafZero S E)).inv

/-- `twistedUniversalQuotient` is the universal quotient tensored with `𝒪(-1)`, followed by the
identification `𝒪(1) ⊗ 𝒪(-1) ≅ 𝒪(0) ≅ 𝒪`. -/
theorem twistedUniversalQuotient_def :
    twistedUniversalQuotient S E =
      universalQuotient S E ▷ (twistingSheaf S E (-1)).obj ≫
        (twistingSheafObjTensorIso S E (add_neg_cancel 1)).hom ≫
          ((SheafOfModules.isInvertible _).ι.mapIso (tensorUnitIsoTwistingSheafZero S E)).inv :=
  (rfl)

instance epi_twistedUniversalQuotient : Epi (twistedUniversalQuotient S E) := by
  have : Epi (universalQuotient S E ▷ (twistingSheaf S E (-1)).obj) :=
    (tensorRight (twistingSheaf S E (-1)).obj).map_epi (universalQuotient S E)
  exact epi_comp _ _

variable {S}

/-- **The terms of the Koszul complex of a projective bundle.** The isomorphism
`⋀ⁿ(π^* E ⊗ 𝒪(-1)) ≅ π^*(⋀ⁿ E) ⊗ 𝒪(-n)`. -/
def exteriorPowerTensorTwistingSheafIso (n : ℕ) :
    (exteriorPower n).obj
        ((Scheme.Modules.pullback (projection S E)).obj E ⊗ (twistingSheaf S E (-1)).obj) ≅
      (Scheme.Modules.pullback (projection S E)).obj ((exteriorPower n).obj E) ⊗
        (twistingSheaf S E (-n)).obj :=
  exteriorPowerTensorLineIso _ _ n ≪≫
    ((E.pullbackExteriorPowerIso (projection S E) n).symm ⊗ᵢ
      (tensorPowTwistingSheafIso S E (-1) n ≪≫ eqToIso (by rw [mul_neg_one])))

/-- `exteriorPowerTensorTwistingSheafIso` is `⋀ⁿ(π^* E ⊗ 𝒪(-1)) ≅ ⋀ⁿ(π^* E) ⊗ 𝒪(-1)ⁿ`, followed by
the identifications `⋀ⁿ(π^* E) ≅ π^*(⋀ⁿ E)` and `𝒪(-1)ⁿ ≅ 𝒪(n * -1) = 𝒪(-n)` of the factors. -/
theorem exteriorPowerTensorTwistingSheafIso_def (n : ℕ) :
    exteriorPowerTensorTwistingSheafIso E n =
      exteriorPowerTensorLineIso _ _ n ≪≫
        ((E.pullbackExteriorPowerIso (projection S E) n).symm ⊗ᵢ
          (tensorPowTwistingSheafIso S E (-1) n ≪≫ eqToIso (by rw [mul_neg_one]))) :=
  (rfl)

/-- For a finite locally free sheaf `V`, the `i`-th term of the Koszul complex of the twisted
universal quotient vanishes if `i` exceeds the rank of `V` at every point. -/
theorem isZero_koszulComplex_X (V : FiniteLocallyFreeSheaf S) {i : ℕ}
    (hi : ∀ x, V.rank x < i) :
    Limits.IsZero ((Scheme.Modules.koszulComplex (twistedUniversalQuotient S V.obj)).X i) := by
  have h := (FiniteLocallyFreeSheaf.isZero_exteriorPower_obj_iff_forall_rank_lt V i).2 hi
  have hπ := (Scheme.Modules.pullback (projection S V.obj)).map_isZero h
  exact ((tensorRight (twistingSheaf S V.obj (-i)).obj).map_isZero hπ).of_iso
    (exteriorPowerTensorTwistingSheafIso V.obj i)

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
