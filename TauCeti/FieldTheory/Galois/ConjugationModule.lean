/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.FieldTheory.Galois.GroupExtension
public import TauCeti.Topology.Algebra.GroupExtension.Conjugation

/-!
# The completed conjugation module of a Galois tower

For a Galois tower E/L/K with abelian pro-p relative group, the exact sequence of Galois
groups gives the relative group a continuous module over the completed group algebra
of Gal(L/K). Group elements act by conjugation by a lift in Gal(E/K).

See Sharifi, *Iwasawa Theory*, Definition 3.2.2 and Remark 3.2.5.

The continuous conjugation action was informed by Jz Pan's lean-iwasawa formalization
(<https://github.com/acmepjz/lean-iwasawa>, commit `07c82683ec20b663a8dfabe59a0c64450c289a32`,
Apache 2.0), specifically `XinfConjQuotient` and `continuous_XinfConjQuotient` in
`Iwasawalib/NumberTheory/ZpExtension/Linf.lean`.
-/

public section

open scoped IsMulCommutative

namespace TauCeti

variable (K L E : Type*) [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

variable [Normal K L] [Normal K E] [IsMulCommutative Gal(E/L)] {p : ℕ} [Fact p.Prime]

/-- The module structure over `ℤ_p[[Gal(L/K)]]` on the additive form of the abelian
pro-`p` group `Gal(E/L)`, where each group element acts by conjugation by any lift
to `Gal(E/K)`. See `isScalarTower_arithmeticCompletedAction` for compatibility with
the p-adic scalar action. -/
@[instance_reducible]
noncomputable def arithmeticCompletedAction (hX : IsProP p Gal(E/L)) :
    Module (completedGroupAlgebra ℤ_[p] Gal(L/K)) (Additive Gal(E/L)) :=
  letI := Normal.tower_top_of_normal K L E
  (galoisGroupExtension K L E).conjugationModule
    (isInducing_galoisGroupExtension_inl K L E)
    (isQuotientMap_galoisGroupExtension_rightHom K L E) hX

/-- The arithmetic completed action is the completed conjugation module of the Galois
group extension. This identifies the arithmetic action in equivariance lemmas for maps
of group extensions. -/
theorem arithmeticCompletedAction_eq (hX : IsProP p Gal(E/L)) :
    letI := Normal.tower_top_of_normal K L E
    arithmeticCompletedAction K L E hX =
      (galoisGroupExtension K L E).conjugationModule
        (isInducing_galoisGroupExtension_inl K L E)
        (isQuotientMap_galoisGroupExtension_rightHom K L E) hX := (rfl)

/-- A group element in the arithmetic completed action acts by conjugation by a lift. -/
theorem arithmeticCompletedAction_of_smul (hX : IsProP p Gal(E/L))
    (σ : Gal(E/K)) (x : Gal(E/L)) :
    letI := arithmeticCompletedAction K L E hX
    completedGroupAlgebra.of ℤ_[p] Gal(L/K) (AlgEquiv.restrictNormalHom L σ) • Additive.ofMul x =
      Additive.ofMul ((galoisGroupExtension K L E).conjAct σ x) := by
  have := Normal.tower_top_of_normal K L E
  simpa only [galoisGroupExtension_rightHom] using
    (galoisGroupExtension K L E).conjugationModule_of_smul
      (isInducing_galoisGroupExtension_inl K L E)
      (isQuotientMap_galoisGroupExtension_rightHom K L E) hX σ x

/-- The arithmetic completed action is jointly continuous for the Krull topology. -/
theorem continuousSMul_arithmeticCompletedAction (hX : IsProP p Gal(E/L)) :
    letI := arithmeticCompletedAction K L E hX
    ContinuousSMul (completedGroupAlgebra ℤ_[p] Gal(L/K)) (Additive Gal(E/L)) :=
  letI := Normal.tower_top_of_normal K L E
  (galoisGroupExtension K L E).continuousSMul_conjugationModule
    (isInducing_galoisGroupExtension_inl K L E)
    (isQuotientMap_galoisGroupExtension_rightHom K L E) hX

/-- The arithmetic action extends the p-adic scalar action. -/
theorem isScalarTower_arithmeticCompletedAction (hX : IsProP p Gal(E/L)) :
    letI := Normal.tower_top_of_normal K L E
    letI := hX.module
    letI := arithmeticCompletedAction K L E hX
    IsScalarTower ℤ_[p] (completedGroupAlgebra ℤ_[p] Gal(L/K)) (Additive Gal(E/L)) :=
  letI := Normal.tower_top_of_normal K L E
  (galoisGroupExtension K L E).isScalarTower_conjugationModule
    (isInducing_galoisGroupExtension_inl K L E)
    (isQuotientMap_galoisGroupExtension_rightHom K L E) hX

/-- The arithmetic representation on the relative Galois group, restricted from the
completed action to the group elements. -/
noncomputable def arithmeticRepresentation (hX : IsProP p Gal(E/L)) :
    letI := Normal.tower_top_of_normal K L E
    letI := hX.module
    Representation ℤ_[p] Gal(L/K) (Additive Gal(E/L)) :=
  letI := Normal.tower_top_of_normal K L E
  letI := hX.module
  letI := arithmeticCompletedAction K L E hX
  letI := isScalarTower_arithmeticCompletedAction K L E hX
  (Module.toModuleEnd ℤ_[p] (Additive Gal(E/L))).toMonoidHom.comp
    (completedGroupAlgebra.of ℤ_[p] Gal(L/K))

/-- The arithmetic representation acts through the group elements of the completed algebra. -/
theorem arithmeticRepresentation_apply (hX : IsProP p Gal(E/L))
    (σ : Gal(L/K)) (x : Additive Gal(E/L)) :
    letI := arithmeticCompletedAction K L E hX
    arithmeticRepresentation K L E hX σ x =
      completedGroupAlgebra.of ℤ_[p] Gal(L/K) σ • x := (rfl)

/-- A restriction acts on the relative group by conjugation by the given lift. -/
@[simp]
theorem arithmeticRepresentation_restrictNormalHom (hX : IsProP p Gal(E/L))
    (σ : Gal(E/K)) (x : Gal(E/L)) :
    arithmeticRepresentation K L E hX (AlgEquiv.restrictNormalHom L σ) (Additive.ofMul x) =
      Additive.ofMul ((galoisGroupExtension K L E).conjAct σ x) :=
  (arithmeticRepresentation_apply K L E hX _ _).trans
    (arithmeticCompletedAction_of_smul K L E hX σ x)

end TauCeti
