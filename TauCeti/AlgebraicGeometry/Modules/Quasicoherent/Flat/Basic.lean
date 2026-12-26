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
`AlgebraicGeometry.Scheme.Modules.IsFlatOver`: the stalk at `x` is flat over the local ring of `S`
at the image of `x`. For a quasi-coherent sheaf this can be tested on sections over affine opens
(`AlgebraicGeometry.Scheme.Modules.isFlatOver_iff_flat_sections`), and over `Spec R` it is flatness
of the stalks over `R` (`AlgebraicGeometry.Scheme.Modules.isFlatOver_over_iff`). If `X` is flat over
`S`, then a module sheaf with stalks flat over the local rings of `X` is flat over `S`
(`AlgebraicGeometry.Scheme.Modules.IsFlatOver.of_flat`).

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

/-- Let `U` be an affine open of `X` and let `A` be a ring over which `Γ(X, U)` is an algebra. The
sections over `U` of a quasi-coherent sheaf are flat over `A` exactly when all its stalks at points
of `U` are. Quasi-coherence is essential for identifying stalks with localizations. -/
theorem flat_sections_iff_of_isScalarTower [M.IsQuasicoherent] (hU : IsAffineOpen U) (A : Type*)
    [CommRing A] [Algebra A Γ(X, U)] [Module A Γ(M, U)] [IsScalarTower A Γ(X, U) Γ(M, U)]
    [∀ x : U, Module A (M.presheaf.stalk x)]
    [∀ x : U, IsScalarTower A Γ(X, U) (M.presheaf.stalk x)] :
    Module.Flat A Γ(M, U) ↔ ∀ x : U, Module.Flat A (M.presheaf.stalk x) := by
  refine ⟨fun _ x ↦ ?_, fun hM ↦ ?_⟩
  · let : Module A (X.presheaf.stalk x) :=
      Module.compHom _ (algebraMap A Γ(X, U))
    have : IsScalarTower A Γ(X, U) (X.presheaf.stalk x) := .of_compHom _ _ _
    have := hU.isLocalization_stalk x
    have := IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf x).asIdeal.primeCompl
    have := Module.Flat.tensorProduct_of_flat (R := A) (B := Γ(X, U))
      (M := Γ(M, U)) (X.presheaf.stalk x)
    exact .of_linearEquiv ((M.isBaseChange_germₗ x hU).equiv.restrictScalars Γ(X, U)
      |>.restrictScalars A).symm
  · let x (P : Ideal Γ(X, U)) [P.IsMaximal] : U := hU.isoSpec.inv ⟨P, inferInstance⟩
    have hx (P : Ideal Γ(X, U)) [P.IsMaximal] : (hU.primeIdealOf (x P)).asIdeal = P := by
      exact congrArg PrimeSpectrum.asIdeal (Scheme.inv_hom_apply hU.isoSpec ⟨P, inferInstance⟩)
    have hloc : ∀ (P : Ideal Γ(X, U)) [P.IsMaximal],
        IsLocalizedModule.AtPrime P (M.germₗ (x P)) := fun P _ ↦ by
      simpa only [hx P] using M.isLocalizedModule_germₗ (x P) hU
    -- Specify the actions on this dependent family: instance inference cannot recover
    -- the affine neighbourhood from the underlying points of its stalks.
    exact @Module.flat_of_isLocalized_maximal A Γ(X, U) _ _ _ Γ(M, U) _ _ _
      inferInstance (fun P _ ↦ M.presheaf.stalk (x P)) _
      (fun P _ ↦ inferInstanceAs (Module A (M.presheaf.stalk (x P))))
      (fun P _ ↦ M.moduleSectionStalk (x P))
      (fun P _ ↦ inferInstanceAs (IsScalarTower A Γ(X, U) (M.presheaf.stalk (x P))))
      (fun P _ ↦ M.germₗ (x P)) hloc (fun P _ ↦ hM (x P))

/-- Over an affine open, flatness of sections is equivalent to flatness of all stalks
over the base ring. The affine coordinate ring need not be flat over the base. -/
theorem flat_sections_iff [M.IsQuasicoherent] (hU : IsAffineOpen U) :
    Module.Flat R Γ(M, U) ↔ ∀ x : U, Module.Flat R (M.presheaf.stalk x) := by
  let : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have : IsScalarTower R Γ(X, U) Γ(M, U) := IsScalarTower.of_compHom _ _ _
  have (x : U) := M.isScalarTower_base_section_moduleStalk R x
  exact M.flat_sections_iff_of_isScalarTower hU R

/-- Flat sections of a quasi-coherent sheaf on an affine open have flat stalks there,
even when the affine coordinate ring is not flat over the base. -/
theorem flat_stalk_of_flat_sections [M.IsQuasicoherent] (hU : IsAffineOpen U)
    [Module.Flat R Γ(M, U)] (x : U) : Module.Flat R (M.presheaf.stalk x) :=
  (flat_sections_iff R M hU).mp inferInstance x

/-- If every stalk on an affine open is flat over the base ring, its sections are flat
over the base ring. -/
theorem flat_sections_of_flat_stalk [M.IsQuasicoherent] (hU : IsAffineOpen U)
    (hM : ∀ x : U, Module.Flat R (M.presheaf.stalk x)) : Module.Flat R Γ(M, U) :=
  (flat_sections_iff R M hU).mpr hM

/-- Flatness of sections passes to a smaller affine open by restriction to its stalks. -/
theorem flat_sections_of_le [M.IsQuasicoherent] {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) [Module.Flat R Γ(M, U)] :
    Module.Flat R Γ(M, V) :=
  (flat_sections_iff R M hV).mpr fun x ↦ (flat_sections_iff R M hU).mp inferInstance
    ⟨x, hVU x.property⟩

section IsFlatOver

variable {S : Scheme.{u}}

/-- A module sheaf `M` on `X` is **flat over** `S` along `π : X ⟶ S` if at every point `x` of `X`
its stalk is flat over the local ring of `S` at `π x`, which acts through the stalk map of `π`. -/
def IsFlatOver (M : X.Modules) (π : X ⟶ S) : Prop :=
  ∀ x : X,
    letI : Module (S.presheaf.stalk (π x)) (M.presheaf.stalk x) :=
      Module.compHom _ (π.stalkMap x).hom
    Module.Flat (S.presheaf.stalk (π x)) (M.presheaf.stalk x)

/-- The definition of flatness over the base, on stalks. -/
theorem isFlatOver_iff {M : X.Modules} {π : X ⟶ S} :
    M.IsFlatOver π ↔ ∀ x : X,
      letI : Module (S.presheaf.stalk (π x)) (M.presheaf.stalk x) :=
        Module.compHom _ (π.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (π x)) (M.presheaf.stalk x) :=
  .rfl

/-- If `X` is flat over `S`, then a module sheaf on `X` whose stalks are flat over the local rings
of `X` is flat over `S`. -/
theorem IsFlatOver.of_flat {M : X.Modules} (π : X ⟶ S) [Flat π]
    [∀ x : X, Module.Flat (X.presheaf.stalk x) (M.presheaf.stalk x)] : M.IsFlatOver π :=
  fun x ↦ M.flat_stalk_over_target π x

/-- Flatness over the base is invariant under isomorphisms of module sheaves. -/
theorem IsFlatOver.of_iso {M N : X.Modules} {π : X ⟶ S} (e : M ≅ N) (hM : M.IsFlatOver π) :
    N.IsFlatOver π := fun x ↦ by
  let (K : X.Modules) : Module (S.presheaf.stalk (π x)) (K.presheaf.stalk x) :=
    Module.compHom _ (π.stalkMap x).hom
  let e' : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] N.presheaf.stalk x :=
    _root_.PresheafOfModules.stalkLinearEquivCommRing x ((toPresheafOfModules X).mapIso e)
  have := hM x
  exact .of_linearEquiv
    { e'.symm with map_smul' r m := e'.symm.map_smul ((π.stalkMap x).hom r) m }

/-- A quasi-coherent sheaf on `X` is flat over `S` exactly when its sections over every affine open
of `X` lying over an affine open `W` of `S` are flat over `Γ(S, W)`. -/
theorem isFlatOver_iff_flat_sections {M : X.Modules} [M.IsQuasicoherent] {π : X ⟶ S} :
    M.IsFlatOver π ↔ ∀ (W : S.affineOpens) (U : X.affineOpens) (e : U.val ≤ π ⁻¹ᵁ W.val),
      letI : Module Γ(S, W.val) Γ(M, U.val) := Module.compHom _ (π.appLE W U e).hom
      Module.Flat Γ(S, W.val) Γ(M, U.val) := by
  have key (W : S.affineOpens) (U : X.affineOpens) (e : U.val ≤ π ⁻¹ᵁ W.val) :
      letI : Module Γ(S, W.val) Γ(M, U.val) := Module.compHom _ (π.appLE W U e).hom
      Module.Flat Γ(S, W.val) Γ(M, U.val) ↔ ∀ x : U.val,
        letI : Module (S.presheaf.stalk (π x)) (M.presheaf.stalk x) :=
          Module.compHom _ (π.stalkMap x).hom
        Module.Flat (S.presheaf.stalk (π x)) (M.presheaf.stalk x) := by
    let : Algebra Γ(S, W.val) Γ(X, U.val) := (π.appLE W U e).hom.toAlgebra
    let : Module Γ(S, W.val) Γ(M, U.val) := Module.compHom _ (π.appLE W U e).hom
    have : IsScalarTower Γ(S, W.val) Γ(X, U.val) Γ(M, U.val) := .of_compHom ..
    let (x : U.val) : Module Γ(S, W.val) (M.presheaf.stalk x) :=
      Module.compHom _ (algebraMap Γ(S, W.val) Γ(X, U.val))
    have (x : U.val) : IsScalarTower Γ(S, W.val) Γ(X, U.val) (M.presheaf.stalk x) :=
      .of_compHom ..
    rw [M.flat_sections_iff_of_isScalarTower U.property Γ(S, W.val)]
    refine forall_congr' fun x ↦ ?_
    -- `Γ(S, W)` acts on `M_x` through its localization at `π x`.
    let y : W.val := ⟨π x, e x.property⟩
    let : Algebra Γ(S, W.val) (S.presheaf.stalk (y : S)) :=
      TopCat.Presheaf.algebra_section_stalk S.presheaf y
    let : Module (S.presheaf.stalk (y : S)) (M.presheaf.stalk x) :=
      Module.compHom _ (π.stalkMap x).hom
    have : IsScalarTower Γ(S, W.val) (S.presheaf.stalk (y : S)) (M.presheaf.stalk x) := by
      have h (r : Γ(S, W.val)) : π.stalkMap x (S.presheaf.germ W.val (π x) y.property r) =
          X.presheaf.germ U.val x x.property (π.appLE W U e r) := by
        rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply]
        exact (X.presheaf.germ_res_apply (homOfLE e) x x.property _).symm
      exact .of_algebraMap_smul fun r m ↦ congrArg (· • m) (h r)
    have := W.property.isLocalization_stalk y
    exact (Module.flat_iff_of_isLocalization (S.presheaf.stalk (y : S))
      (W.property.primeIdealOf y).asIdeal.primeCompl _).symm
  refine ⟨fun h W U e ↦ (key W U e).mpr fun x ↦ h x, fun h x ↦ ?_⟩
  obtain ⟨W, hW, hxW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (π x))
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (U := π ⁻¹ᵁ W) hxW
  exact (key ⟨W, hW⟩ ⟨U, hU⟩ hUW).mp (h _ _ _) ⟨x, hxU⟩

/-- Over an affine base `Spec R`, a module sheaf is flat over the base exactly when its stalks are
flat over `R`. -/
theorem isFlatOver_over_iff :
    M.IsFlatOver (X ↘ Spec (.of R)) ↔ ∀ x : X, Module.Flat R (M.presheaf.stalk x) := by
  refine forall_congr' fun x ↦ ?_
  let p : PrimeSpectrum R := (X ↘ Spec (.of R)) x
  let i := (Spec.stalkIso (.of R) p).symm.commRingCatIsoToRingEquiv
  let A := (Spec (.of R)).presheaf.stalk ((X ↘ Spec (.of R)) x)
  let : Algebra R A := (i.toRingHom.comp (algebraMap R (Localization.AtPrime p.asIdeal))).toAlgebra
  let : Module A (M.presheaf.stalk x) := Module.compHom _ ((X ↘ Spec (.of R)).stalkMap x).hom
  have : IsScalarTower R A (M.presheaf.stalk x) := .of_algebraMap_smul fun r m ↦ by
    rw [base_smul_stalk_def, TauCeti.AlgebraicGeometry.Scheme.baseRingToStalk_eq_stalkMap_comp]
    rfl
  let j : Localization.AtPrime p.asIdeal ≃ₐ[R] A := .ofCommutes i fun _ ↦ rfl
  have : IsLocalization.AtPrime A p.asIdeal :=
    IsLocalization.isLocalization_of_algEquiv p.asIdeal.primeCompl j
  exact Module.flat_iff_of_isLocalization A p.asIdeal.primeCompl _

end IsFlatOver

end AlgebraicGeometry.Scheme.Modules
