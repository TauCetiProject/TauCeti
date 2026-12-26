/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Connections on modules over a scheme

Let `f : X ⟶ S` be a morphism of schemes and `M` an `𝒪_X`-module. A connection on `M` relative to
`f` is an additive map of sheaves `∇ : M → Ω¹_{X/S} ⊗ M` with `∇ (a • m) = da ⊗ m + a • ∇ m` for
local sections `a` of `𝒪_X` and `m` of `M`. It is linear over functions pulled back from `S`.

The forms stand on the left, as in the references. The analogous notion for a module over a ring is
`TauCeti.ModuleConnection`, which has the forms on the right.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.Connection`: connections on an `𝒪_X`-module relative to `f`.
* `AlgebraicGeometry.Scheme.Hom.Connection.unit`: the connection `a ↦ da ⊗ 1` on `𝒪_X`.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199--213, §1.
* N. M. Katz, *Nilpotent connections and the monodromy theorem: applications of a result of
  Turrittin*, Publ. Math. IHÉS **39** (1970), 175--232, §1.0.
-/

public section

open CategoryTheory MonoidalCategory Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A connection on the `𝒪_X`-module `M` relative to `f : X ⟶ S`: an additive map of sheaves
`M → Ω¹_{X/S} ⊗ M` that satisfies the Leibniz rule. -/
@[ext]
structure Connection (M : X.Modules) where
  /-- The underlying additive map of sheaves. -/
  hom : M.presheaf ⟶ (f.relativeDifferentials ⊗ M).presheaf
  /-- The Leibniz rule. -/
  leibniz (U : X.Opens) (a : Γ(X, U)) (m : Γ(M, U)) :
    hom.app (op U) (a • m) =
      Modules.tmulRight f.relativeDifferentials m (f.universalDerivation.d (X := op U) a) +
        a • hom.app (op U) m

namespace Connection

variable {f} {M : X.Modules}

/-- A connection relative to `f : X ⟶ S` is linear over functions pulled back from `S`. -/
@[simp]
theorem hom_app_appLE_smul (c : f.Connection M) (V : S.Opens) (U : X.Opens) (h : U ≤ f ⁻¹ᵁ V)
    (s : Γ(S, V)) (m : Γ(M, U)) :
    c.hom.app (op U) (f.appLE V U h s • m) = f.appLE V U h s • c.hom.app (op U) m := by
  rw [c.leibniz, add_eq_right]
  exact (congrArg (Modules.tmulRight f.relativeDifferentials m)
    (f.universalDerivation.d_hom_appLE V U h s)).trans (map_zero _)

variable (f) in
/-- The connection `a ↦ da ⊗ 1` on the structure sheaf. -/
def unit : f.Connection (𝟙_ X.Modules) where
  hom :=
    { app U := AddCommGrpCat.ofHom ((Modules.tmulRight f.relativeDifferentials
        (L := 𝟙_ X.Modules) (U := U.unop) (1 : Γ(X, U.unop))).toAddMonoidHom.comp
          (f.universalDerivation.d (X := U)))
      naturality U V i := by
        ext a
        have h1 : (𝟙_ X.Modules).presheaf.map i (1 : Γ(X, U.unop)) = (1 : Γ(X, V.unop)) :=
          map_one (X.presheaf.map i).hom
        refine Eq.trans ?_ (Modules.map_tmulRight f.relativeDifferentials (L := 𝟙_ X.Modules)
          i.unop (1 : Γ(X, U.unop)) (f.universalDerivation.d (X := U) a)).symm
        exact congrArg₂ (fun x y ↦ Modules.tmulRight f.relativeDifferentials
          (L := 𝟙_ X.Modules) x y) h1.symm (f.universalDerivation.d_map i a) }
  leibniz U a r := by
    -- Read `r` as a function, so that it can act on forms.
    let r : Γ(X, U) := r
    let T (r : Γ(X, U)) := Modules.tmulRight f.relativeDifferentials (L := 𝟙_ X.Modules) (U := U) r
    have hb (t : Γ(f.relativeDifferentials, U)) : T r t = r • T 1 t := by
      refine (congrArg (fun x ↦ T x t) (mul_one r).symm).trans ?_
      exact Modules.tmulRight_smul f.relativeDifferentials (L := 𝟙_ X.Modules) r (1 : Γ(X, U)) t
    refine (congrArg (T 1) (f.universalDerivation.d_mul (X := op U) a r)).trans ?_
    refine (map_add (T 1) _ _).trans ?_
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ (map_smul (T 1) a _))
    exact (map_smul (T 1) r _).trans (hb _).symm

/-- The connection on the structure sheaf sends `a` to `da ⊗ 1`. -/
@[simp]
theorem unit_hom_app (U : X.Opens) (a : Γ(X, U)) :
    (unit f).hom.app (op U) a = Modules.tmulRight f.relativeDifferentials (L := 𝟙_ X.Modules)
      (1 : Γ(X, U)) (f.universalDerivation.d (X := op U) a) :=
  (rfl)

end Connection

end AlgebraicGeometry.Scheme.Hom
