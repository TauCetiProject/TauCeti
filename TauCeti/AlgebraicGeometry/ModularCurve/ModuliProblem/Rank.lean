/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Comma.Over

/-!
# The rank of a finite étale moduli problem

Let `𝒫` be a relatively representable moduli problem over `Ell/B` which is finite étale over
`Ell/B`. For an object `(E/S)`, the rank of the representing scheme `𝒫_{E/S}` at a point `s` of `S`
is the number of its points over a geometric point at `s`, that is, the number of `𝒫`-structures on
the geometric fibre of `E` at `s`. So the rank may be computed by counting level structures on
elliptic curves over algebraically closed fields.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.finrank_rep_hom_apply`: the rank of `𝒫_{E/S}`
  at the image of a geometric point `t` is the number of `𝒫`-structures on the fibre of `E` at `t`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.finrank_rep_hom_eq`: if every elliptic curve
  over an algebraically closed field over `B` has `n` structures, then `𝒫` has rank `n`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 3.7.1 and Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData

variable {B : Scheme.{u}} {P : ModuliProblem B} (D : P.RelRepData)

/-- **The rank counts level structures on geometric fibres.** Let the scheme representing `𝒫` over
`X = (E/S)` be finite étale over `S`. For a point `t` of `S` with values in a separably closed
field, its rank at the image of `t` is the number of `𝒫`-structures on the fibre `E_t`. -/
theorem finrank_rep_hom_apply (X : EllObj B) [IsFinite (D.rep X).hom] [Etale (D.rep X).hom]
    {K : Type u} [Field K] [IsSepClosed K] (t : Spec (.of K) ⟶ X.base) (p : Spec (.of K)) :
    (D.rep X).hom.finrank (t p) = Nat.card (P.obj (op (X.baseChangeFunctor.obj (Over.mk t)))) := by
  rw [← (D.rep X).hom.finrank_pullback_snd t p, ← Scheme.Hom.natCard_eq_finrank_of_etale]
  -- the unit of `Over (Spec K)` is the identity of `Spec K`, which `Over.map t` sends to `t`
  let e : (Over.map t).obj (𝟙_ _) ≅ Over.mk t :=
    (Over.map t).mapIso
        (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso Over.mkIdTerminal) ≪≫
      Over.mapMkIso (Z := Over.mk t) (𝟙 _) (Category.id_comp t)
  -- sections of the base change of `𝒫_{E/S}` along `t` are its points over `t`; that base change is
  -- `Over.mk (pullback.snd _ t)` by the definition of `Over.pullback` (`Over.pullback_obj_hom`)
  exact Nat.card_congr <| ((Over.mapPullbackAdj t).homEquiv (𝟙_ _) (D.rep X)).symm.trans <|
    (Iso.homCongr e (Iso.refl _)).trans (D.representableBy X).homEquiv

/-- **Computing the rank on algebraically closed fields.** If `𝒫` is finite étale over `Ell/B` and
every elliptic curve over an algebraically closed field over `B` has `n` structures, then every
representing scheme `𝒫_{E/S}` has rank `n` at every point of `S`. -/
theorem finrank_rep_hom_eq (hf : D.HasProperty @IsFinite) (he : D.HasProperty @Etale) {n : ℤ}
    (hn : ∀ {K : Type u} [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ B)
      (E : EllipticCurveGeom (Spec (.of K))), (Nat.card (P.obj (op ⟨_, b, E⟩)) : ℤ) = n)
    (X : EllObj B) (s : X.base) : ((D.rep X).hom.finrank s : ℤ) = n := by
  have := D.hasProperty_iff.mp hf X
  have := D.hasProperty_iff.mp he X
  obtain ⟨p⟩ : Nonempty (Spec (.of (AlgebraicClosure (X.base.residueField s)))) := inferInstance
  have h := D.finrank_rep_hom_apply X (X.base.fromSpecAlgebraicClosure s) p
  rw [Scheme.fromSpecAlgebraicClosure_apply] at h
  rw [h]
  -- by definition the base change of `X` to the geometric point is an object of `Ell/B` with base
  -- `Spec` of the algebraic closure, so it is the triple of that base, a structure map and a curve
  exact hn _ _

end TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData
