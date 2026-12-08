/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.HomLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ZModProdAut
import TauCeti.Data.ZMod.MonoidHomEquiv

/-!
# The moduli problem `[Γ(N)]`

Following Katz and Mazur, a `[Γ(N)]`-structure on an elliptic curve `E` over a scheme `S` is a
Drinfeld basis of `E[N]`: a homomorphism `φ : (ℤ/Nℤ)² →* E(S)` such that the divisor
`∑_{a ∈ (ℤ/Nℤ)²} [φ a]` on `E` is the closed subscheme `E[N]`
(`EllipticCurveGeom.IsDrinfeldBasis`). This is the notion of full level-`N` structure over every
base, including bases on which `N` is not invertible; there the naive `[Γ(N)]`-structures
(`ModuliProblem.gammaNaive`) are not the right notion.

An arrow `(E'/S') ⟶ (E/S)` of `Ell/B` exhibits `E'` as the base change of `E`, and Drinfeld bases
pull back to Drinfeld bases under base change of points
(`EllipticCurveGeom.IsDrinfeldBasis.pointsPullback`). Base change of points is functorial, so the
`[Γ(N)]`-structures form a moduli problem over `Ell/B` (`ModuliProblem.gamma`), an instance of
`ModuliProblem.homLevel`. Precomposing a Drinfeld basis with an automorphism of `(ℤ/Nℤ)²` gives
another Drinfeld basis (`EllipticCurveGeom.isDrinfeldBasis_comp_mulEquiv_iff`), which defines the
right action of `GL₂(ℤ/Nℤ)` on `[Γ(N)]` (`ModuliProblem.gammaAction`), the adjugate right action:
a matrix `g` precomposes with the automorphism `adj(g)ᵀ` of `(ℤ/Nℤ)²`
(`Matrix.GeneralLinearGroup.adjugateTranspose`), sending the column frame `F = (P, Q)ᵀ` to
`F · g = adj(g) F = (dP - bQ, -cP + aQ)ᵀ` for `g = !![a, b; c, d]`. For `N = 1` every
homomorphism from the trivial group is a Drinfeld basis, so `[Γ(1)]` is the trivial moduli problem
(`ModuliProblem.gammaLevelOneIso`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gamma B N`: the moduli problem `[Γ(N)]` over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv`: the `[Γ(N)]`-structures on an object
  `(E/S)` of `Ell/B` are the Drinfeld bases of `E[N]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaAction B N`: the right action of `GL₂(ℤ/Nℤ)` on
  `[Γ(N)]`, `F · g = adj(g) F` on column frames `F = (P, Q)ᵀ`.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.Hom.isDrinfeldBasis_pointsPullback`: Drinfeld bases pull back
  along arrows of `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv_map`: the pull-back of a `[Γ(N)]`-structure
  along an arrow of `Ell/B` is its composite with base change of points.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv_gammaAction_hom_app`: a matrix `g` in
  `GL₂(ℤ/Nℤ)` sends a `[Γ(N)]`-structure `φ` to `φ ∘ adj(g)ᵀ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv_gammaAction_hom_app_apply`: the structure
  `(P, Q)ᵀ · g` sends `(x, y)` to `(dx - cy) P + (ay - bx) Q` for `g = !![a, b; c, d]`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaEquiv_gammaAction_hom_app_apply_ofAdd_one_zero`
  and its `zero_one` analogue: `(P, Q)ᵀ · g = (dP - bQ, -cP + aQ)ᵀ`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaLevelOneIso`: `[Γ(1)]` is the trivial moduli
  problem.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §3.1 (the moduli problem `[Γ(N)]`), Chapter 4, and §7.1
  (the action of `GL₂(ℤ/Nℤ)` on `[Γ(N)]`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj

universe u

namespace TauCeti.AlgebraicGeometry

variable {B : Scheme.{u}}

/-- **Drinfeld bases pull back along arrows of `Ell/B`**: an arrow `f : X ⟶ Y` exhibits `X` as a
base change of `Y`, and a Drinfeld basis `(ℤ/Nℤ)² →* E(S)` of `E[N]` stays one after composing
with base change of points along `f`. -/
theorem EllObj.Hom.isDrinfeldBasis_pointsPullback {X Y : EllObj B} {N : ℕ} [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap)}
    (f : X ⟶ Y) (h : Y.curve.IsDrinfeldBasis N φ) :
    X.curve.IsDrinfeldBasis N
      ((EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp φ) :=
  h.pointsPullback f.isPullback f.zero_total

namespace ModuliProblem

variable (B) (N : ℕ) [NeZero N]

/-- **The moduli problem `[Γ(N)]`** over `Ell/B` (Katz–Mazur, §3.1). A `[Γ(N)]`-structure on an
object `(E/S)` of `Ell/B` is a Drinfeld basis `φ : (ℤ/Nℤ)² →* E(S)` of `E[N]` (`gammaEquiv`), and
it pulls back along an arrow of `Ell/B` by base change of points (`gammaEquiv_map`). -/
noncomputable def gamma : ModuliProblem B :=
  homLevel B (Multiplicative (ZMod N × ZMod N)) (fun X φ ↦ X.curve.IsDrinfeldBasis N φ)
    EllObj.Hom.isDrinfeldBasis_pointsPullback

variable {B N}

/-- The `[Γ(N)]`-structures on an object `(E/S)` of `Ell/B` are the Drinfeld bases
`(ℤ/Nℤ)² →* E(S)` of `E[N]`. -/
noncomputable def gammaEquiv (X : EllObj B) :
    (gamma B N).obj (op X) ≃
      {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap) //
        X.curve.IsDrinfeldBasis N φ} :=
  homLevelEquiv (hp := EllObj.Hom.isDrinfeldBasis_pointsPullback) X

/-- The pull-back of a `[Γ(N)]`-structure along an arrow `φ` of `Ell/B` is its composite with base
change of points along `φ`. -/
@[simp]
theorem gammaEquiv_map {X Y : EllObj B} (φ : X ⟶ Y) (α : (gamma B N).obj (op Y)) :
    (gammaEquiv X ((gamma B N).map φ.op α)).val =
      (EllipticCurveGeom.pointsPullback φ.isPullback φ.zero_total).comp (gammaEquiv Y α).val :=
  homLevelEquiv_map φ α

/-- Two morphisms of moduli problems into `[Γ(N)]` agree once they assign the same homomorphism
`(ℤ/Nℤ)² →* E(S)` to every structure. -/
@[ext]
theorem gamma_hom_ext {P : ModuliProblem B} {f g : P ⟶ gamma B N}
    (h : ∀ (X : EllObj B) (α : P.obj (op X)),
      (gammaEquiv X (f.app (op X) α)).val = (gammaEquiv X (g.app (op X) α)).val) :
    f = g :=
  homLevel_hom_ext h

variable (B N) in
/-- **The adjugate right action of `GL₂(ℤ/Nℤ)` on the moduli problem `[Γ(N)]`** (Katz–Mazur, §3.1
and §7.1). A `[Γ(N)]`-structure `φ : (ℤ/Nℤ)² →* E(S)` is read as the column frame `F = (P, Q)ᵀ`
with `P = φ (1, 0)` and `Q = φ (0, 1)`, and a matrix `g = !![a, b; c, d]` sends it to `φ ∘ adj(g)ᵀ`,
where `adj(g)ᵀ` (`Matrix.GeneralLinearGroup.adjugateTranspose`) acts on `(ℤ/Nℤ)²` by
multiplication of column vectors (`TauCeti.zmodProdMulAutEquiv`): the frame
`F · g = adj(g) F = (dP - bQ, -cP + aQ)ᵀ` (`gammaEquiv_gammaAction_hom_app_apply`). Precomposing a
Drinfeld basis with an automorphism of `(ℤ/Nℤ)²` gives another Drinfeld basis
(`EllipticCurveGeom.isDrinfeldBasis_comp_mulEquiv_iff`). Since `adj(g h)ᵀ = adj(g)ᵀ adj(h)ᵀ`,
`(F · g) · h = F · (g h)`: this is a right action, that is, a homomorphism from `(GL₂(ℤ/Nℤ))ᵐᵒᵖ` to
`Aut (gamma B N)`. The composition and identity laws are `map_mul` and `map_one` of this
homomorphism: as `MulOpposite.op (g * h) = .op h * .op g` and `Aut.mul_asIso`, the automorphism of
`g * h` is that of `g` followed by that of `h`. Each automorphism is a natural transformation, and
its naturality (`CategoryTheory.NatTrans.naturality_apply`) is the compatibility of the action with
pull-back along arrows of `Ell/B`. On the source coordinates, the row `(Q, -P)`, it is the right
action on row vectors used by Katz and Mazur: `(Q, -P) g = (aQ - cP, bQ - dP)`. No invertibility
hypothesis on `N` is needed. -/
noncomputable def gammaAction : (GL (Fin 2) (ZMod N))ᵐᵒᵖ →* Aut (gamma B N) :=
  (homLevelAction (hp := EllObj.Hom.isDrinfeldBasis_pointsPullback) B _
    (fun _ _ σ h ↦ (EllipticCurveGeom.isDrinfeldBasis_comp_mulEquiv_iff σ).mpr h)).comp
      (MonoidHom.op
        ((zmodProdMulAutEquiv N).toMonoidHom.comp Matrix.GeneralLinearGroup.adjugateTranspose))

/-- A matrix `g` sends a `[Γ(N)]`-structure `φ : (ℤ/Nℤ)² →* E(S)` to `φ ∘ adj(g)ᵀ`. -/
@[simp]
theorem gammaEquiv_gammaAction_hom_app (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) (X : EllObj B)
    (α : (gamma B N).obj (op X)) :
    (gammaEquiv X ((gammaAction B N g).asIso.hom.app (op X) α)).val =
      (gammaEquiv X α).val.comp
        (zmodProdMulAutEquiv N (Matrix.GeneralLinearGroup.adjugateTranspose g.unop)).toMonoidHom :=
  homLevelEquiv_homLevelAction_hom_app _ _ X α

/-- The inverse of the automorphism of `[Γ(N)]` given by a matrix `g` sends a `[Γ(N)]`-structure
`φ : (ℤ/Nℤ)² →* E(S)` to `φ ∘ (adj(g)ᵀ)⁻¹`. -/
@[simp]
theorem gammaEquiv_gammaAction_inv_app (g : (GL (Fin 2) (ZMod N))ᵐᵒᵖ) (X : EllObj B)
    (α : (gamma B N).obj (op X)) :
    (gammaEquiv X ((gammaAction B N g).asIso.inv.app (op X) α)).val =
      (gammaEquiv X α).val.comp
        (zmodProdMulAutEquiv N
          (Matrix.GeneralLinearGroup.adjugateTranspose g.unop)).symm.toMonoidHom :=
  homLevelEquiv_homLevelAction_inv_app _ _ X α

/-- **The adjugate action in coordinates.** Let `P = φ (1, 0)` and `Q = φ (0, 1)` for a
`[Γ(N)]`-structure `φ`. For `g = !![a, b; c, d]`, the structure `φ · g` sends `(x, y)` to
`(dx - cy) P + (ay - bx) Q`. -/
theorem gammaEquiv_gammaAction_hom_app_apply (g : GL (Fin 2) (ZMod N)) (X : EllObj B)
    (α : (gamma B N).obj (op X)) (x y : ZMod N) :
    (gammaEquiv X ((gammaAction B N (.op g)).asIso.hom.app (op X) α)).val (.ofAdd (x, y)) =
      (gammaEquiv X α).val (.ofAdd (1, 0)) ^ (g 1 1 * x - g 1 0 * y).val *
        (gammaEquiv X α).val (.ofAdd (0, 1)) ^ (g 0 0 * y - g 0 1 * x).val := by
  rw [← coe_zmodProdMonoidHomEquiv_apply_fst (gammaEquiv X α).val,
    ← coe_zmodProdMonoidHomEquiv_apply_snd (gammaEquiv X α).val,
    ← zmodProdMonoidHomEquiv_symm_apply, Equiv.symm_apply_apply]
  simp [Matrix.adjugate_fin_two, sub_eq_add_neg, add_comm]

/-- **The adjugate action, first point.** The first point `φ (1, 0)` of the `[Γ(N)]`-structure
`(P, Q)ᵀ · g` is `dP - bQ`, for `g = !![a, b; c, d]` and `(P, Q) = (φ (1, 0), φ (0, 1))`. -/
theorem gammaEquiv_gammaAction_hom_app_apply_ofAdd_one_zero (g : GL (Fin 2) (ZMod N))
    (X : EllObj B) (α : (gamma B N).obj (op X)) :
    (gammaEquiv X ((gammaAction B N (.op g)).asIso.hom.app (op X) α)).val (.ofAdd (1, 0)) =
      (gammaEquiv X α).val (.ofAdd (1, 0)) ^ (g 1 1).val *
        (gammaEquiv X α).val (.ofAdd (0, 1)) ^ (-g 0 1).val := by
  simpa using gammaEquiv_gammaAction_hom_app_apply g X α 1 0

/-- **The adjugate action, second point.** The second point `φ (0, 1)` of the `[Γ(N)]`-structure
`(P, Q)ᵀ · g` is `-cP + aQ`, for `g = !![a, b; c, d]` and `(P, Q) = (φ (1, 0), φ (0, 1))`. -/
theorem gammaEquiv_gammaAction_hom_app_apply_ofAdd_zero_one (g : GL (Fin 2) (ZMod N))
    (X : EllObj B) (α : (gamma B N).obj (op X)) :
    (gammaEquiv X ((gammaAction B N (.op g)).asIso.hom.app (op X) α)).val (.ofAdd (0, 1)) =
      (gammaEquiv X α).val (.ofAdd (1, 0)) ^ (-g 1 0).val *
        (gammaEquiv X α).val (.ofAdd (0, 1)) ^ (g 0 0).val := by
  simpa using gammaEquiv_gammaAction_hom_app_apply g X α 0 1

/-- Every homomorphism from the trivial group `(ℤ/1ℤ)²` is a Drinfeld basis of `E[1]`, so an object
of `Ell/B` has exactly one `[Γ(1)]`-structure. -/
noncomputable instance (X : (EllObj B)ᵒᵖ) : Unique ((gamma B 1).obj X) where
  default := (gammaEquiv X.unop).symm ⟨1, EllipticCurveGeom.isDrinfeldBasis_one 1⟩
  uniq α := (gammaEquiv X.unop).injective <| Subtype.ext <| MonoidHom.ext fun a ↦ by
    rw [Subsingleton.elim a 1, map_one, map_one]

variable (B) in
/-- **`[Γ(1)]` is the trivial moduli problem**: every homomorphism from the trivial group is a
Drinfeld basis of `E[1]`. -/
noncomputable def gammaLevelOneIso : gamma B 1 ≅ 𝟙_ (ModuliProblem B) :=
  isoTensorUnitOfUnique _

end ModuliProblem

end TauCeti.AlgebraicGeometry
