/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-!
# Connections on modules over a scheme

Let `X` be a scheme, `d : 𝒪_X → Ω` a derivation into an `𝒪_X`-module and `M` an `𝒪_X`-module. A
connection on `M` along `d` is an additive map of sheaves `∇ : M → Ω ⊗ M` with
`∇ (a • m) = da ⊗ m + a • ∇ m` for local sections `a` of `𝒪_X` and `m` of `M`. It is linear over
the functions `a` with `da = 0`.

For a morphism of schemes `f : X ⟶ S` and the universal derivation `d : 𝒪_X → Ω¹_{X/S}` this is a
connection relative to `f`, which is linear over functions pulled back from `S`. Such connections
are the coefficients of relative de Rham cohomology, and the Gauss-Manin connection is one of them.
Other derivations give other notions, for example connections with logarithmic poles.

The forms stand on the left, as in the references. The analogous notion for a module over a ring is
`TauCeti.ModuleConnection`, which has the forms on the right.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Connection`: connections on an `𝒪_X`-module along a derivation
  of `𝒪_X`.
* `AlgebraicGeometry.Scheme.Modules.Connection.unit`: the connection `a ↦ da ⊗ 1` on `𝒪_X`.
* `AlgebraicGeometry.Scheme.Hom.Connection`: connections on an `𝒪_X`-module relative to a morphism.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199--213, §1.
* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §1.0.
-/

public section

open CategoryTheory MonoidalCategory Opposite PresheafOfModulesOfCommRing

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {Ω : X.Modules} {F : X.Opensᵒᵖ ⥤ CommRingCat.{u}} {φ : F ⟶ X.presheaf}

/-- A connection on the `𝒪_X`-module `M` along a derivation `D : 𝒪_X → Ω`: an additive map of
sheaves `M → Ω ⊗ M` that satisfies the Leibniz rule. -/
@[ext]
structure Connection (D : Derivation' (R := X.presheaf) Ω.val φ) (M : X.Modules) where
  /-- The underlying additive map of sheaves. -/
  hom : M.presheaf ⟶ (Ω ⊗ M).presheaf
  /-- The Leibniz rule. -/
  leibniz (U : X.Opens) (a : Γ(X, U)) (m : Γ(M, U)) :
    hom.app (op U) (a • m) = tmulRight Ω m (D.d (X := op U) a) + a • hom.app (op U) m

namespace Connection

attribute [simp] leibniz

variable {D : Derivation' (R := X.presheaf) Ω.val φ} {M : X.Modules}

/-- A connection along `D` is linear over the functions that `D` kills. -/
theorem hom_app_smul_of_d_eq_zero (c : Connection D M) {U : X.Opens} {a : Γ(X, U)}
    (ha : D.d (X := op U) a = 0) (m : Γ(M, U)) :
    c.hom.app (op U) (a • m) = a • c.hom.app (op U) m := by
  rw [c.leibniz, add_eq_right]
  exact (congrArg (tmulRight Ω m) ha).trans (map_zero _)

section Relative

variable {S : Scheme.{u}} {f : X ⟶ S}
  {D : Derivation' (R := X.presheaf) Ω.val f.inverseImageStructurePresheafHom}

/-- A connection along a derivation relative to `f : X ⟶ S` is linear over restrictions of
functions pulled back from `S`. -/
@[simp↓] -- Use linearity before the general Leibniz rule applies.
theorem hom_app_appLE_smul (c : Connection D M) (V : S.Opens) (U : X.Opens) (h : U ≤ f ⁻¹ᵁ V)
    (s : Γ(S, V)) (m : Γ(M, U)) :
    c.hom.app (op U) (f.appLE V U h s • m) = f.appLE V U h s • c.hom.app (op U) m :=
  c.hom_app_smul_of_d_eq_zero (D.d_hom_appLE V U h s) m

/-- A connection along a derivation relative to `f : X ⟶ S` is linear over functions pulled back
from `S`. -/
@[simp↓] -- Use linearity before the general Leibniz rule applies.
theorem hom_app_app_smul (c : Connection D M) (V : S.Opens) (s : Γ(S, V)) (m : Γ(M, f ⁻¹ᵁ V)) :
    c.hom.app (op (f ⁻¹ᵁ V)) (f.app V s • m) = f.app V s • c.hom.app (op (f ⁻¹ᵁ V)) m :=
  c.hom_app_smul_of_d_eq_zero (D.d_hom_app V s) m

end Relative

variable (D) in
/-- The derivation `D` as a map of sheaves of abelian groups. The sections of the unit module
are the functions, on which `D` is defined. -/
private def derivationHom : (𝟙_ X.Modules).presheaf ⟶ Ω.presheaf where
  app U := AddCommGrpCat.ofHom (D.d (X := U))
  naturality _ _ i := by
    ext a
    exact D.d_map i a

variable (D) in
/-- The map `a ↦ da ⊗ 1` of sheaves of abelian groups. -/
private def unitHom : (𝟙_ X.Modules).presheaf ⟶ (Ω ⊗ 𝟙_ X.Modules).presheaf :=
  derivationHom D ≫ (ρ_ Ω).inv.mapPresheaf

private theorem unitHom_app (U : X.Opens) (a : Γ(X, U)) :
    (unitHom D).app (op U) a =
      tmulRight Ω (L := 𝟙_ X.Modules) (1 : Γ(X, U)) (D.d (X := op U) a) :=
  rightUnitor_inv_app_eq_tmulRight Ω _

variable (D) in
/-- The connection `a ↦ da ⊗ 1` on the structure sheaf. -/
def unit : Connection D (𝟙_ X.Modules) where
  hom := unitHom D
  leibniz U a m := by
    -- A section `m` of the unit module is a function `r`, and `a • m` is the product `a * r`.
    obtain ⟨r, rfl⟩ : ∃ r : Γ(X, U), r = m := ⟨m, rfl⟩
    have hr (t : Γ(Ω, U)) : tmulRight Ω (L := 𝟙_ X.Modules) r t =
        r • tmulRight Ω (L := 𝟙_ X.Modules) (1 : Γ(X, U)) t :=
      (congrArg (fun x ↦ tmulRight Ω (L := 𝟙_ X.Modules) x t)
        ((unit_smul_eq_mul X U r (1 : Γ(X, U))).trans (mul_one r)).symm).trans
        (tmulRight_smul Ω (L := 𝟙_ X.Modules) r (1 : Γ(X, U)) t)
    refine (congrArg ((unitHom D).app (op U)) (unit_smul_eq_mul X U a r)).trans ?_
    rw [unitHom_app, unitHom_app]
    refine (congrArg (tmulRight Ω (L := 𝟙_ X.Modules) (1 : Γ(X, U)))
      (D.d_mul (X := op U) a r)).trans ?_
    refine (map_add _ _ _).trans ((add_comm _ _).trans
      (congrArg₂ (· + ·) ?_ (_root_.map_smul _ a _)))
    exact (_root_.map_smul _ r _).trans (hr _).symm

/-- The connection on the structure sheaf sends `a` to `da ⊗ 1`. -/
@[simp]
theorem unit_hom_app (U : X.Opens) (a : Γ(X, U)) :
    (unit D).hom.app (op U) a =
      tmulRight Ω (L := 𝟙_ X.Modules) (1 : Γ(X, U)) (D.d (X := op U) a) :=
  unitHom_app U a

end Connection

end Modules

/-- A connection on the `𝒪_X`-module `M` relative to `f : X ⟶ S`: a connection along the universal
derivation `𝒪_X → Ω¹_{X/S}`. -/
abbrev Hom.Connection {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules) :=
  Modules.Connection f.universalDerivation M

end AlgebraicGeometry.Scheme
