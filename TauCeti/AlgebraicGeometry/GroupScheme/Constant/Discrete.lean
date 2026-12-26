/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Sections
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Constant
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

/-!
# Constant group schemes of arbitrary groups

For a group `Γ`, possibly infinite, and a scheme `S`, the constant group scheme `Γ_S` is the
disjoint union of copies of `S` indexed by `Γ`. Its points with values in a scheme `T` over `S` are
the locally constant functions `T → Γ`, multiplied pointwise. The underlying scheme over `S` is
`TauCeti.AlgebraicGeometry.sigmaConstOver Γ`; this file gives it its group structure.

`Γ_S` is locally of finite presentation over `S`, but it is not quasi-compact when `Γ` is infinite
and `S` is nonempty (`TauCeti.AlgebraicGeometry.not_compactSpace_sigmaConstOver`); the basic example
is `ℤ_S`. For finite `Γ`, `TauCeti.GroupScheme.constant` constructs the constant group scheme as the
base change to `S` of the spectrum of the ring of functions on `Γ`; for infinite `Γ` that spectrum
is not the disjoint union.

The sections of `Γ_S` at the elements of `Γ` split it in the sense of
`TauCeti.GroupScheme.IsSplitBy`. Hence an action of `Γ_S` on a scheme `X` over `S` is the same as a
homomorphism `Γ →* Aut X`, by `TauCeti.GroupScheme.IsSplitBy.sectionsCover` and
`TauCeti.ModObj.equivMonoidHomAut`.

## References

* M. Demazure, A. Grothendieck et al., *Schémas en groupes* (SGA 3), Exp. I, 4.1: constant group
  schemes over a base.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open scoped MonObj

namespace TauCeti.GroupScheme

open TauCeti.AlgebraicGeometry

universe u v

noncomputable section

variable (S : Scheme.{u}) (Γ : Type v) [Small.{u} Γ] [Group Γ]

/-- The presheaf of groups sending a scheme `T` over `S` to the locally constant functions
`T → Γ`. -/
private def locallyConstantPresheaf : (Over S)ᵒᵖ ⥤ GrpCat.{max u v} where
  obj T := .of (LocallyConstant T.unop.left Γ)
  map f := GrpCat.ofHom (LocallyConstant.comapMonoidHom f.unop.left.base.hom)

private def representableBy :
    (locallyConstantPresheaf S Γ ⋙ forget _).RepresentableBy (sigmaConstOver Γ) where
  homEquiv {T} := sigmaConstOverHomEquiv T
  homEquiv_comp f g := sigmaConstOverHomEquiv_comp f g

/-- **The constant group scheme `Γ_S`** of a group `Γ`, which may be infinite: the disjoint union of
copies of `S` indexed by `Γ`, with the group law for which the points over `T` are the locally
constant functions `T → Γ` (`sigmaConstOverMulEquiv`). -/
@[no_expose]
instance grpObjSigmaConstOver : GrpObj (sigmaConstOver (S := S) Γ) :=
  .ofRepresentableBy _ _ (representableBy S Γ)

variable {S Γ} in
/-- **Points of a constant group scheme.** The points of `Γ_S` with values in a scheme `T` over `S`
are the locally constant functions `T → Γ`, as groups. The bijection is
`TauCeti.AlgebraicGeometry.sigmaConstOverHomEquiv`. -/
def sigmaConstOverMulEquiv (T : Over S) :
    (T ⟶ sigmaConstOver (S := S) Γ) ≃* LocallyConstant T.left Γ :=
  (representableBy S Γ).homMulEquiv T

/-- As a bijection, `sigmaConstOverMulEquiv T` is
`TauCeti.AlgebraicGeometry.sigmaConstOverHomEquiv T`. -/
@[simp]
theorem sigmaConstOverMulEquiv_apply {T : Over S} (f : T ⟶ sigmaConstOver (S := S) Γ) :
    sigmaConstOverMulEquiv T f = sigmaConstOverHomEquiv T f :=
  (representableBy S Γ).homMulEquiv_apply f

/-- The sections of `Γ_S` at the elements of `Γ`, as a homomorphism to the group of sections. -/
def sigmaConstOverSection : Γ →* (𝟙_ (Over S) ⟶ sigmaConstOver (S := S) Γ) :=
  (sigmaConstOverMulEquiv (𝟙_ (Over S))).symm.toMonoidHom.comp LocallyConstant.constMonoidHom

/-- The section of `Γ_S` at `g` corresponds to the constant function `g`. -/
-- Not `@[simp]`: `Over.tensorUnit_left` simplifies the type of the left-hand side.
theorem sigmaConstOverMulEquiv_section (g : Γ) :
    sigmaConstOverMulEquiv (𝟙_ (Over S)) (sigmaConstOverSection S Γ g) = .const _ g :=
  MulEquiv.apply_symm_apply _ _

/-- The section of `Γ_S` at `g` is the inclusion `sigmaConstOverι g` of the copy of `S` indexed by
`g`. The tensor unit of `Over S` is `S` itself, the source of `sigmaConstOverι g`. -/
theorem sigmaConstOverSection_eq_sigmaConstOverι (g : Γ) :
    sigmaConstOverSection S Γ g = sigmaConstOverι (S := S) g :=
  (MulEquiv.symm_apply_eq _).mpr
    ((sigmaConstOverMulEquiv_apply S Γ _).trans (sigmaConstOverHomEquiv_ι g)).symm

/-- The scheme morphism underlying the section of `Γ_S` at `g` is the inclusion of the copy of `S`
indexed by `g`. -/
@[simp]
theorem sigmaConstOverSection_left (g : Γ) :
    (sigmaConstOverSection S Γ g).left = Sigma.ι (fun _ : Γ ↦ S) g := by
  rw [sigmaConstOverSection_eq_sigmaConstOverι]
  exact sigmaConstOverι_left g

/-- The constant group scheme `Γ_S` is split by its sections at the elements of `Γ`. -/
theorem isSplitBy_sigmaConstOverSection : IsSplitBy (sigmaConstOverSection S Γ) := by
  rw [isSplitBy_iff, funext (sigmaConstOverSection_left S Γ)]
  exact inferInstanceAs (IsIso (Sigma.desc (Sigma.ι fun _ : Γ ↦ S)))

end

end TauCeti.GroupScheme
