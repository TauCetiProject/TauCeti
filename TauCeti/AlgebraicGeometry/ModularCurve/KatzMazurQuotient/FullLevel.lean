/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.MulOpposite
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free
public import TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel

/-!
# Quotients of the naive full level problem

Let `N ≠ 0`. The group `GL₂(ℤ/Nℤ)` acts on the naive moduli problem `[Γ(N)]` over `Ell/B` by change
of basis, on the right, and the action is free
(`TauCeti.AlgebraicGeometry.ModuliProblem.actsFreely_gammaNaiveAction`): a basis of the
`N`-torsion over a nonempty base is fixed only by the identity matrix. Since `[Γ(N)]` is affine
over `Ell/B`, every subgroup `H` of `GL₂(ℤ/Nℤ)` has a Katz–Mazur quotient `[Γ(N)]/H`. It is affine
and étale over `Ell/B`, and finite and surjective over `Ell/B` when `N` is invertible on `B`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveQuotient B H`: the moduli problem
  `[Γ(N)]/H` over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveQuotientRelRepData H`: its representing
  schemes, the quotients of those of `[Γ(N)]` by `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveQuotientπ B H`: the projection
  `[Γ(N)] ⟶ [Γ(N)]/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveKatzMazurQuotientData H`: it is the
  Katz–Mazur quotient of `[Γ(N)]` by `H`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.existsUnique_gammaNaiveQuotientπ_comp_eq`: the universal
  property of `[Γ(N)]/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.etale_mapRep_gammaNaiveQuotientπ_left`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.isFinite_mapRep_gammaNaiveQuotientπ_left`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.isPullback_mapRep_gammaNaiveQuotientπ_left`: on
  representing schemes, the projection is a finite étale `H`-torsor.
* `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_isFinite_gammaNaiveQuotientRelRepData`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_etale_gammaNaiveQuotientRelRepData`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.hasProperty_surjective_gammaNaiveQuotientRelRepData`:
  `[Γ(N)]/H` is étale over `Ell/B`, and finite and surjective when `N` is invertible on `B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Theorem 3.7.1 and §7.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {N : ℕ}

/-- **`GL₂(ℤ/Nℤ)` acts freely on naive full level-`N` structures**, by change of basis. -/
theorem actsFreely_gammaNaiveAction : ActsFreely (gammaNaiveAction B N) :=
  actsFreely_iff.mpr fun _ _ _ _ ↦ eq_one_of_gammaNaiveAction_hom_app_eq_self

variable [NeZero N] (H : Subgroup (GL (Fin 2) (ZMod N)))

variable (B) in
/-- The moduli problem `[Γ(N)]/H` over `Ell/B`, for a subgroup `H` of `GL₂(ℤ/Nℤ)` acting on naive
full level-`N` structures by change of basis. As the action of `GL₂(ℤ/Nℤ)` is on the right, `H`
enters through its opposite group `H.op`. -/
noncomputable def gammaNaiveQuotient : ModuliProblem B :=
  freeQuotient (B := B) hasProperty_isAffineHom_gammaNaiveRelRepData
    (actsFreely_gammaNaiveAction.comp H.op.subtype_injective)

variable (B) in
/-- The **projection** `[Γ(N)] ⟶ [Γ(N)]/H`. -/
noncomputable def gammaNaiveQuotientπ : gammaNaive B N ⟶ gammaNaiveQuotient B H :=
  freeQuotientπ _ _

/-- The moduli problem `[Γ(N)]/H` is relatively representable, by the quotients by `H` of the
schemes representing `[Γ(N)]`. -/
noncomputable def gammaNaiveQuotientRelRepData : (gammaNaiveQuotient B H).RelRepData :=
  freeQuotientRelRepData _ _

/-- The representing scheme of `[Γ(N)]/H` over `(E/S)` is the quotient by `H` of the one of
`[Γ(N)]`. -/
@[simp]
theorem gammaNaiveQuotientRelRepData_rep (X : EllObj B) :
    (gammaNaiveQuotientRelRepData H).rep X = Over.mk ((gammaNaiveRelRepData (B := B)
      (N := N)).quotientToBase ((gammaNaiveAction B N).comp H.op.subtype) X) :=
  (rfl)

/-- The moduli problem `[Γ(N)]/H` is the Katz–Mazur quotient of `[Γ(N)]` by `H`. -/
noncomputable def gammaNaiveKatzMazurQuotientData :
    KatzMazurQuotientData (gammaNaive B N) (gammaNaiveQuotient B H) H.op :=
  katzMazurQuotientDataOfFree _ _

/-- The quotient morphism of `gammaNaiveKatzMazurQuotientData` is the projection. -/
@[simp]
theorem gammaNaiveKatzMazurQuotientData_q :
    (gammaNaiveKatzMazurQuotientData (B := B) H).q = gammaNaiveQuotientπ B H :=
  (rfl)

/-- The action of `gammaNaiveKatzMazurQuotientData` is the change of basis by matrices in `H`. -/
@[simp]
theorem gammaNaiveKatzMazurQuotientData_act :
    (gammaNaiveKatzMazurQuotientData (B := B) H).act =
      (gammaNaiveAction B N).comp H.op.subtype :=
  (rfl)

/-- The representing schemes of `[Γ(N)]` in `gammaNaiveKatzMazurQuotientData`. -/
@[simp]
theorem gammaNaiveKatzMazurQuotientData_relRep :
    (gammaNaiveKatzMazurQuotientData (B := B) H).relRep = gammaNaiveRelRepData :=
  (rfl)

/-- The representing schemes of `[Γ(N)]/H` in `gammaNaiveKatzMazurQuotientData`. -/
@[simp]
theorem gammaNaiveKatzMazurQuotientData_relRep' :
    (gammaNaiveKatzMazurQuotientData (B := B) H).relRep' = gammaNaiveQuotientRelRepData H :=
  (rfl)

/-- The projection `[Γ(N)] ⟶ [Γ(N)]/H` is invariant under change of basis by matrices in `H`. -/
@[reassoc (attr := simp)]
theorem gammaNaiveAction_asIso_hom_comp_gammaNaiveQuotientπ (h : H.op) :
    (gammaNaiveAction B N h).asIso.hom ≫ gammaNaiveQuotientπ B H = gammaNaiveQuotientπ B H :=
  asIso_hom_comp_freeQuotientπ _ _ h

/-- **The universal property of `[Γ(N)]/H`**: a morphism from `[Γ(N)]` to a relatively representable
moduli problem which is invariant under change of basis by matrices in `H` factors uniquely through
the projection `[Γ(N)] ⟶ [Γ(N)]/H`. -/
theorem existsUnique_gammaNaiveQuotientπ_comp_eq {P : ModuliProblem B} (D : P.RelRepData)
    (φ : gammaNaive B N ⟶ P) (hφ : ∀ h : H.op, (gammaNaiveAction B N h).asIso.hom ≫ φ = φ) :
    ∃! ψ : gammaNaiveQuotient B H ⟶ P, gammaNaiveQuotientπ B H ≫ ψ = φ :=
  existsUnique_freeQuotientπ_comp_eq _ _ D φ hφ

/-! ### The projection is a torsor -/

/-- The scheme representing `[Γ(N)]` over `(E/S)` is étale over the one representing `[Γ(N)]/H`. -/
theorem etale_mapRep_gammaNaiveQuotientπ_left (X : EllObj B) :
    Etale (gammaNaiveRelRepData.mapRep (gammaNaiveQuotientRelRepData H)
      (gammaNaiveQuotientπ B H) X).left :=
  etale_mapRep_freeQuotientπ_left _ _ X

/-- The scheme representing `[Γ(N)]` over `(E/S)` is finite over the one representing `[Γ(N)]/H`. -/
theorem isFinite_mapRep_gammaNaiveQuotientπ_left (X : EllObj B) :
    IsFinite (gammaNaiveRelRepData.mapRep (gammaNaiveQuotientRelRepData H)
      (gammaNaiveQuotientπ B H) X).left :=
  isFinite_mapRep_freeQuotientπ_left _ _ X

/-- The morphism from the scheme representing `[Γ(N)]` over `(E/S)` to the one representing
`[Γ(N)]/H` is surjective. -/
theorem surjective_mapRep_gammaNaiveQuotientπ_left (X : EllObj B) :
    Surjective (gammaNaiveRelRepData.mapRep (gammaNaiveQuotientRelRepData H)
      (gammaNaiveQuotientπ B H) X).left :=
  surjective_mapRep_freeQuotientπ_left _ _ X

/-- The scheme representing `[Γ(N)]` over `(E/S)` is an `H`-**torsor** over the one representing
`[Γ(N)]/H`: the identity and the action of `h` on the component of `h` exhibit the coproduct of
copies of it indexed by `H` as the kernel pair of the projection. -/
theorem isPullback_mapRep_gammaNaiveQuotientπ_left (X : EllObj B) :
    IsPullback (Sigma.desc fun _ : H.op ↦ 𝟙 (gammaNaiveRelRepData.rep X).left)
      (Sigma.desc fun h : H.op ↦ (gammaNaiveRelRepData.schemeAction
        ((gammaNaiveAction B N).comp H.op.subtype) X h).asIso.hom)
      (gammaNaiveRelRepData.mapRep (gammaNaiveQuotientRelRepData H)
        (gammaNaiveQuotientπ B H) X).left
      (gammaNaiveRelRepData.mapRep (gammaNaiveQuotientRelRepData H)
        (gammaNaiveQuotientπ B H) X).left :=
  isPullback_mapRep_freeQuotientπ_left _ _ X

/-! ### Properties of the quotient over `Ell/B` -/

/-- The moduli problem `[Γ(N)]/H` is affine over `Ell/B`, over every base `B`. -/
theorem hasProperty_isAffineHom_gammaNaiveQuotientRelRepData :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @IsAffineHom :=
  hasProperty_isAffineHom_freeQuotientRelRepData _ _

/-- The moduli problem `[Γ(N)]/H` is finite over `Ell/B` when `N` is invertible on `B`. -/
theorem hasProperty_isFinite_gammaNaiveQuotientRelRepData
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @IsFinite :=
  hasProperty_isFinite_freeQuotientRelRepData _ _ (hasProperty_isFinite_gammaNaiveRelRepData hN)

/-- The moduli problem `[Γ(N)]/H` is étale over `Ell/B`, over every base `B`. -/
theorem hasProperty_etale_gammaNaiveQuotientRelRepData :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @Etale :=
  hasProperty_etale_freeQuotientRelRepData _ _ hasProperty_etale_gammaNaiveRelRepData

/-- The moduli problem `[Γ(N)]/H` is surjective over `Ell/B` when `N` is invertible on `B`. -/
theorem hasProperty_surjective_gammaNaiveQuotientRelRepData
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    (gammaNaiveQuotientRelRepData (B := B) H).HasProperty @Surjective :=
  hasProperty_surjective_freeQuotientRelRepData _ _
    (hasProperty_surjective_gammaNaiveRelRepData hN)

end TauCeti.AlgebraicGeometry.ModuliProblem
