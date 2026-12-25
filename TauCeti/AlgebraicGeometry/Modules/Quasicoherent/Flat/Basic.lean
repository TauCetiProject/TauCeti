/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.RingTheory.Flat.TensorProduct
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.Localization

/-!
# Flatness of sections over affine opens

For a quasi-coherent module on a scheme over `Spec R`, flatness over `R` of the
sections on an affine open is equivalent to flatness over `R` of all stalks on that
open. In particular, a sheaf flat over the base has flat modules of sections on
affine opens. No flatness of the scheme over the base, finiteness, or Noetherian
hypothesis is needed.

This is the geometric input for constructing flat Čech complexes used in cohomology
and base change. The base action on a stalk is through the canonical map
`R → 𝒪_{X,x}`; localization at the image point of `Spec R` gives the usual
relative-flatness condition. The base-ring action and its compatibility with the
local-ring and section-ring actions are provided by `Modules.BaseStalk`.

On sections `Γ(M, U)`, `R` acts through `Scheme.baseRingToStructurePresheaf` via
`Scheme.Modules.sectionsBaseModule`, the module structure used by
`(Scheme.Modules.sectionsBasePresheafFunctor R).obj M` at `U`. Callers must activate
this instance locally with
`attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule`
to state and use the flatness criteria below.

Over an arbitrary base scheme `S`, flatness is the predicate
`AlgebraicGeometry.Scheme.Modules.IsFlatOver`, on sections over affine opens. A flat module sheaf on
a scheme flat over `S` is flat over `S` (`AlgebraicGeometry.Scheme.Modules.IsFlatOver.of_flat`).

## References

* The Stacks Project, Section 17.17 (Tag 05NC), flat modules on ringed spaces.
* R. Hartshorne, *Algebraic Geometry*, III, Proposition 12.2.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) {U : X.Opens}

/-- Flat sections of a quasi-coherent sheaf on an affine open have flat stalks there,
even when the affine coordinate ring is not flat over the base. -/
theorem flat_stalk_of_flat_sections [M.IsQuasicoherent] (hU : IsAffineOpen U)
    [Module.Flat R Γ(M, U)] (x : U) : Module.Flat R (M.presheaf.stalk x) := by
  let : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(M, U) := IsScalarTower.of_compHom _ _ _
  have := X.isScalarTower_base_section_stalk R x
  have := M.isScalarTower_base_section_moduleStalk R x
  have := hU.isLocalization_stalk x
  have := IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf x).asIdeal.primeCompl
  have := Module.Flat.tensorProduct_of_flat (R := R) (B := Γ(X, U))
    (M := Γ(M, U)) (X.presheaf.stalk x)
  exact Module.Flat.of_linearEquiv ((M.isBaseChange_germₗ x hU).equiv.restrictScalars R).symm

/-- If every stalk on an affine open is flat over the base ring, its sections are flat
over the base ring. Quasi-coherence is essential for identifying stalks with localizations. -/
theorem flat_sections_of_flat_stalk [M.IsQuasicoherent] (hU : IsAffineOpen U)
    (hM : ∀ x : U, Module.Flat R (M.presheaf.stalk x)) : Module.Flat R Γ(M, U) := by
  let : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(M, U) := IsScalarTower.of_compHom _ _ _
  let x (P : Ideal Γ(X, U)) [P.IsMaximal] : U := hU.isoSpec.inv ⟨P, inferInstance⟩
  have hx (P : Ideal Γ(X, U)) [P.IsMaximal] : (hU.primeIdealOf (x P)).asIdeal = P := by
    exact congrArg PrimeSpectrum.asIdeal (Scheme.inv_hom_apply hU.isoSpec ⟨P, inferInstance⟩)
  have hTower : ∀ (P : Ideal Γ(X, U)) [P.IsMaximal],
      IsScalarTower R Γ(X, U) (M.presheaf.stalk (x P)) :=
    fun P _ ↦ M.isScalarTower_base_section_moduleStalk R (x P)
  have hloc : ∀ (P : Ideal Γ(X, U)) [P.IsMaximal],
      IsLocalizedModule.AtPrime P (M.germₗ (x P)) := fun P _ ↦ by
    simpa only [hx P] using M.isLocalizedModule_germₗ (x P) hU
  -- Specify the actions on this dependent family: instance inference cannot recover
  -- the affine neighbourhood from the underlying points of its stalks.
  exact @Module.flat_of_isLocalized_maximal R Γ(X, U) _ _ _ Γ(M, U) _ _ _
    inferInstance (fun P _ ↦ M.presheaf.stalk (x P)) _
    (fun P _ ↦ M.stalkBaseModule (x P) R) (fun P _ ↦ M.moduleSectionStalk (x P))
    hTower (fun P _ ↦ M.germₗ (x P)) hloc (fun P _ ↦ hM (x P))

/-- Over an affine open, flatness of sections is equivalent to flatness of all stalks
over the base ring. -/
theorem flat_sections_iff [M.IsQuasicoherent] (hU : IsAffineOpen U) :
    Module.Flat R Γ(M, U) ↔ ∀ x : U, Module.Flat R (M.presheaf.stalk x) :=
  ⟨fun _ x ↦ flat_stalk_of_flat_sections R M hU x, flat_sections_of_flat_stalk R M hU⟩

/-- Flatness of sections passes to a smaller affine open by restriction to its stalks. -/
theorem flat_sections_of_le [M.IsQuasicoherent] {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) [Module.Flat R Γ(M, U)] :
    Module.Flat R Γ(M, V) :=
  (flat_sections_iff R M hV).mpr fun x ↦ (flat_sections_iff R M hU).mp inferInstance
    ⟨x, hVU x.property⟩

/-- A module sheaf `M` on `X` is **flat over** `S` along `π : X ⟶ S` if its sections over every
affine open of `X` lying over an affine open `W` of `S` are flat over `Γ(S, W)`. -/
def IsFlatOver {X S : Scheme.{u}} (M : X.Modules) (π : X ⟶ S) : Prop :=
  ∀ (W : S.affineOpens) (U : X.affineOpens) (e : U.val ≤ π ⁻¹ᵁ W.val),
    letI : Module Γ(S, W.val) Γ(M, U.val) := Module.compHom _ (π.appLE W U e).hom
    Module.Flat Γ(S, W.val) Γ(M, U.val)

/-- The definition of flatness over the base, on sections over affine opens. -/
theorem isFlatOver_iff {X S : Scheme.{u}} {M : X.Modules} {π : X ⟶ S} :
    M.IsFlatOver π ↔ ∀ (W : S.affineOpens) (U : X.affineOpens) (e : U.val ≤ π ⁻¹ᵁ W.val),
      letI : Module Γ(S, W.val) Γ(M, U.val) := Module.compHom _ (π.appLE W U e).hom
      Module.Flat Γ(S, W.val) Γ(M, U.val) :=
  .rfl

/-- If `X` is flat over `S`, then a module sheaf on `X` whose sections over every affine open `U`
are flat over `Γ(X, U)` is flat over `S`. -/
theorem IsFlatOver.of_flat {X S : Scheme.{u}} {M : X.Modules} (π : X ⟶ S) [Flat π]
    (hM : ∀ U : X.affineOpens, Module.Flat Γ(X, U.val) Γ(M, U.val)) : M.IsFlatOver π := by
  intro W U e
  let : Algebra Γ(S, W.val) Γ(X, U.val) := (π.appLE W U e).hom.toAlgebra
  let : Module Γ(S, W.val) Γ(M, U.val) := Module.compHom _ (π.appLE W U e).hom
  have : IsScalarTower Γ(S, W.val) Γ(X, U.val) Γ(M, U.val) := .of_compHom ..
  have : Module.Flat Γ(S, W.val) Γ(X, U.val) := π.flat_appLE W.property U.property e
  have := hM U
  exact Module.Flat.trans Γ(S, W.val) Γ(X, U.val) Γ(M, U.val)

end AlgebraicGeometry.Scheme.Modules
