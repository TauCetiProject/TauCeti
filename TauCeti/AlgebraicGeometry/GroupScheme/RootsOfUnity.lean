/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable

/-!
# The group scheme `μ_N` of roots of unity over a base

For a scheme `S` and an integer `N ≥ 1`, the group scheme `μ_{N,S}` of `N`-th roots of unity is the
diagonalizable group scheme `D_S(ℤ/Nℤ)`, the spectrum of `O_S[t]/(t^N - 1)`
(`TauCeti.GroupScheme.mu`). For `a ∈ ℤ/Nℤ` the power map `[a] : ζ ↦ ζ^a` is the homomorphism
induced by multiplication by `a` on the character group `ℤ/Nℤ` (`TauCeti.GroupScheme.muPow`);
`[1]` is the identity and `[ab] = [a] ≫ [b]`, so `[a]` is an automorphism when `a` is a unit.

A morphism `f : S' ⟶ S` induces the morphism `μ_{N,S'} ⟶ μ_{N,S}`, which exhibits `μ_{N,S'}` as
the base change of `μ_{N,S}`: it is the case `M = ℤ/Nℤ` of
`TauCeti.GroupScheme.diagonalizableBaseChangeMap`. It commutes with the power maps, by
`TauCeti.GroupScheme.diagonalizableMap_left_diagonalizableBaseChangeMap` and `muPow_def`.

## Main declarations

* `TauCeti.GroupScheme.mu S N`: the group scheme `μ_{N,S}`.
* `TauCeti.GroupScheme.muPow S N a`: the power map `[a]` of `μ_{N,S}`, with `muPow_def`,
  `muPow_one`, `muPow_mul` and, for a unit `a`, the automorphism `muPowIso` (`muPowIso_hom`,
  `muPowIso_inv`).
-/

public section

open CategoryTheory AlgebraicGeometry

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

/-- The power map `[a]` is `diagonalizableMap` of multiplication by `a` on `ℤ/Nℤ`. -/
theorem muPow_def (a : ZMod N) :
    muPow S N a = diagonalizableMap S (AddMonoidHom.mulLeft (ULift.up a)) :=
  (rfl)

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

/-- The automorphism `muPowIso S N a` is the power map `[a]`. -/
@[simp]
theorem muPowIso_hom (a : (ZMod N)ˣ) : (muPowIso S N a).hom = muPow S N a :=
  (rfl)

/-- The inverse of the automorphism `muPowIso S N a` is the power map `[a⁻¹]`. -/
@[simp]
theorem muPowIso_inv (a : (ZMod N)ˣ) : (muPowIso S N a).inv = muPow S N ↑a⁻¹ :=
  (rfl)

/-- For a unit `a` of `ℤ/Nℤ`, the power map `[a]` is an isomorphism of schemes. -/
instance isIso_muPow_left (a : (ZMod N)ˣ) : IsIso (muPow S N a).hom.hom.left :=
  inferInstanceAs <| IsIso ((Grp.forget _ ⋙ Over.forget _).map (muPowIso S N a).hom)

end TauCeti.GroupScheme
