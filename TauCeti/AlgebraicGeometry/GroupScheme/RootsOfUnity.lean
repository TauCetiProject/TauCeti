/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable
public import TauCeti.AlgebraicGeometry.GroupScheme.OfSpecZ.BaseChangeMap

/-!
# The group scheme `μ_N` of roots of unity over a base

For a scheme `S` and an integer `N ≥ 1`, the group scheme `μ_{N,S}` of `N`-th roots of unity is the
diagonalizable group scheme `D_S(ℤ/Nℤ)`, the spectrum of `O_S[t]/(t^N - 1)`
(`TauCeti.GroupScheme.mu`). For `a ∈ ℤ/Nℤ` the power map `[a] : ζ ↦ ζ^a` is the homomorphism
induced by multiplication by `a` on the character group `ℤ/Nℤ` (`TauCeti.GroupScheme.muPow`);
`[1]` is the identity and `[ab] = [a] ≫ [b]`, so `[a]` is an automorphism when `a` is a unit.

A morphism `f : S' ⟶ S` induces the morphism `μ_{N,S'} ⟶ μ_{N,S}`, which exhibits `μ_{N,S'}` as
the base change of `μ_{N,S}` along `f`, is compatible with the group laws, is functorial in `f`
and commutes with the power maps (`TauCeti.GroupScheme.muBaseChangeMap`). These are the facts
used to pull back homomorphisms `μ_{N,S} ⟶ E[N]` along base change.

## Main declarations

* `TauCeti.GroupScheme.mu S N`: the group scheme `μ_{N,S}`.
* `TauCeti.GroupScheme.muPow S N a`: the power map `[a]` of `μ_{N,S}`, with `muPow_one`,
  `muPow_mul` and, for a unit `a`, the automorphism `muPowIso`.
* `TauCeti.GroupScheme.muBaseChangeMap N f`: the morphism `μ_{N,S'} ⟶ μ_{N,S}` over
  `f : S' ⟶ S`, with `isPullback_muBaseChangeMap`, `mul_left_muBaseChangeMap`,
  `one_left_muBaseChangeMap`, `muBaseChangeMap_id`, `muBaseChangeMap_comp` and
  `muPow_left_muBaseChangeMap`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable (S : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **The group scheme `μ_{N,S}` of `N`-th roots of unity** over a scheme `S`: the diagonalizable
group scheme `D_S(ℤ/Nℤ)`, the spectrum of `O_S[t]/(t^N - 1)`. -/
noncomputable abbrev mu : Grp (Over S) :=
  diagonalizable S (ULift.{u} (ZMod N))

/-- **The power map `[a] : ζ ↦ ζ^a`** of `μ_{N,S}`, for `a ∈ ℤ/Nℤ`: the homomorphism induced by
multiplication by `a` on the character group `ℤ/Nℤ`. -/
noncomputable def muPow (a : ZMod N) : mu S N ⟶ mu S N :=
  diagonalizableMap S (AddMonoidHom.mulLeft (ULift.up a))

/-- The power map `[1]` is the identity. -/
@[simp]
theorem muPow_one : muPow S N 1 = 𝟙 _ := by
  have : AddMonoidHom.mulLeft (ULift.up (1 : ZMod N)) = AddMonoidHom.id (ULift.{u} (ZMod N)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by simp)
  rw [muPow, this, diagonalizableMap_id]

/-- The power maps compose by multiplying exponents: `[ab] = [a] ≫ [b]`. -/
theorem muPow_mul (a b : ZMod N) : muPow S N (a * b) = muPow S N a ≫ muPow S N b := by
  have : AddMonoidHom.mulLeft (ULift.up (a * b)) =
      (AddMonoidHom.mulLeft (ULift.up a)).comp (AddMonoidHom.mulLeft (ULift.up.{u} b)) :=
    AddMonoidHom.ext fun x ↦ ULift.ext (by simp [mul_assoc])
  rw [muPow, this, diagonalizableMap_comp, muPow, muPow]

/-- For a unit `a` of `ℤ/Nℤ`, the power map `[a]` is an automorphism of `μ_{N,S}`, with inverse
`[a⁻¹]`. -/
noncomputable def muPowIso (a : (ZMod N)ˣ) : mu S N ≅ mu S N where
  hom := muPow S N a
  inv := muPow S N ↑a⁻¹
  hom_inv_id := by rw [← muPow_mul, Units.mul_inv, muPow_one]
  inv_hom_id := by rw [← muPow_mul, Units.inv_mul, muPow_one]

/-- For a unit `a` of `ℤ/Nℤ`, the power map `[a]` is an isomorphism of schemes. -/
instance isIso_muPow_left (a : (ZMod N)ˣ) : IsIso (muPow S N a).hom.hom.left :=
  inferInstanceAs <| IsIso ((Grp.forget _ ⋙ Over.forget _).map (muPowIso S N a).hom)

section BaseChange

variable {S} {S' S'' : Scheme.{u}}

/-- The morphism `μ_{N,S'} ⟶ μ_{N,S}` induced by `f : S' ⟶ S`: both are base changes of `μ_N`
from `Spec ℤ`, and it is the identity on the factor `μ_N`. -/
noncomputable def muBaseChangeMap (f : S' ⟶ S) : (mu S' N).X.left ⟶ (mu S N).X.left :=
  ofSpecZBaseChangeMap _ f

/-- **`μ_{N,S'}` is the base change of `μ_{N,S}` along `f : S' ⟶ S`.** -/
theorem isPullback_muBaseChangeMap (f : S' ⟶ S) :
    IsPullback (muBaseChangeMap N f) (mu S' N).X.hom (mu S N).X.hom f :=
  isPullback_ofSpecZBaseChangeMap _ f

/-- The morphism `μ_{N,S'} ⟶ μ_{N,S}` lies over `f`. -/
@[reassoc]
theorem muBaseChangeMap_hom (f : S' ⟶ S) :
    muBaseChangeMap N f ≫ (mu S N).X.hom = (mu S' N).X.hom ≫ f :=
  (isPullback_muBaseChangeMap N f).w

/-- The morphism `μ_{N,S'} ⟶ μ_{N,S}` carries the multiplication of `μ_{N,S'}` to that of
`μ_{N,S}`. -/
@[reassoc]
theorem mul_left_muBaseChangeMap (f : S' ⟶ S) :
    μ[(mu S' N).X].left ≫ muBaseChangeMap N f =
      pullback.map _ _ _ _ (muBaseChangeMap N f) (muBaseChangeMap N f) f
          (muBaseChangeMap_hom N f).symm (muBaseChangeMap_hom N f).symm ≫ μ[(mu S N).X].left :=
  mul_left_ofSpecZBaseChangeMap _ f

/-- The morphism `μ_{N,S'} ⟶ μ_{N,S}` carries the identity of `μ_{N,S'}` to that of `μ_{N,S}`. -/
@[reassoc]
theorem one_left_muBaseChangeMap (f : S' ⟶ S) :
    η[(mu S' N).X].left ≫ muBaseChangeMap N f = f ≫ η[(mu S N).X].left :=
  one_left_ofSpecZBaseChangeMap _ f

/-- The morphism induced by the identity of `S` is the identity. -/
@[simp]
theorem muBaseChangeMap_id : muBaseChangeMap N (𝟙 S) = 𝟙 _ :=
  ofSpecZBaseChangeMap_id _

/-- The morphism induced by a composite is the composite of the induced morphisms. -/
@[reassoc]
theorem muBaseChangeMap_comp (f' : S'' ⟶ S') (f : S' ⟶ S) :
    muBaseChangeMap N (f' ≫ f) = muBaseChangeMap N f' ≫ muBaseChangeMap N f :=
  ofSpecZBaseChangeMap_comp _ f' f

/-- The morphisms `μ_{N,S'} ⟶ μ_{N,S}` commute with the power maps. -/
@[reassoc]
theorem muPow_left_muBaseChangeMap (a : ZMod N) (f : S' ⟶ S) :
    (muPow S' N a).hom.hom.left ≫ muBaseChangeMap N f =
      muBaseChangeMap N f ≫ (muPow S N a).hom.hom.left := by
  rw [muPow, muPow, diagonalizableMap_def, diagonalizableMap_def]
  exact ofSpecZBaseChangeMap_naturality _ _ f

end BaseChange

end TauCeti.GroupScheme
