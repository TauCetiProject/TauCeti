/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rational
public import TauCeti.AlgebraicGeometry.Modules.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import Mathlib.RingTheory.Etale.Field
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Invertible
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.LinearAlgebra.Dimension.BaseChange
import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.Kaehler.UnramifiedBase

/-!
# The ramification ideal sheaf and the Picard-group Riemann–Hurwitz relation

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R`. The cotangent map
`cotangentMap R f : f^* Ω_{Y/R} ⟶ Ω_{X/R}` has quasi-coherent cokernel whose sections over
compatible affine opens `V ⊆ Y` and `U ⊆ f⁻¹(V)` are the relative Kähler differentials
`Ω[Γ(X, U)⁄Γ(Y, V)]` (`cotangentCokernelSectionsEquiv`), and whose formation commutes with
arbitrary base change `R → S` (`cotangentCokernelBaseChangeIso`).

Whenever `cokernel (cotangentMap R f)` is of finite type (in particular whenever `Ω_{X/R}` is of
finite type, or whenever `f` is locally of finite type, `isFiniteType_cokernel_cotangentMap`),
its zeroth Fitting ideal sheaf is the **ramification ideal sheaf**
`ramificationIdealSheaf R f ⊆ 𝒪_X`. It restricts on compatible affine opens to
`Fitt₀(Ω[Γ(X, U)⁄Γ(Y, V)])` (`ramificationIdealSheaf_ideal_eq_fittingIdeal_kaehlerDifferential`)
and commutes with arbitrary base change `R → S` (`comap_ramificationIdealSheaf`). For `f` locally
of finite type, its stalk at a point `x` is the **local Kähler different**
`Fitt₀(Ω[𝒪_{X,x}⁄𝒪_{Y,f x}])` (`stalkIdeal_ramificationIdealSheaf`): the ramification ideal sheaf
is computed by the local rings alone. When `Ω_{X/R}`
and `Ω_{Y/R}` are invertible sheaves (for instance on smooth relative curves over `Spec R`),
`ramificationIdealSheaf R f` also equals the image ideal sheaf of `cotangentMap R f` twisted by
`(Ω_{X/R})∨` (`ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit`).

When `Ω_{X/R}` and `Ω_{Y/R}` are invertible and `cotangentMap R f` is a monomorphism on an
arbitrary scheme `X`, `ramificationIdealSheaf R f` is an effective Cartier divisor `R_f`
(`isEffectiveCartier_ramificationIdealSheaf`) satisfying the Picard-group Riemann–Hurwitz identity
`[Ω_{X/R}] = f^* [Ω_{Y/R}] · [𝒪_X(-R_f)]⁻¹`
(`mk_relativeDifferentials_eq_pullback_mul_inv_ramification`). On an integral scheme `X`,
`cotangentMap R f ≠ 0` suffices for `Mono (cotangentMap R f)` (`mono_cotangentMap_of_ne_zero`),
and non-vanishing holds automatically for any dominant morphism of integral schemes whose
function-field extension is formally smooth and whose target has nontrivial rational differentials
(`cotangentMap_ne_zero_of_isDominant_of_formallySmooth`, specializing to separable extensions when
`Ω_{Y/R}` is invertible in `cotangentMap_ne_zero_of_isDominant_of_isSeparable`).

The Euler-characteristic degree specialization for proper integral curves over a field lives in
`TauCeti.AlgebraicGeometry.Curves.Degree.RiemannHurwitz`.

On an affine chart `j : Spec B ⟶ X` whose composite with `f` factors through
`Spec B ⟶ Spec Γ(Y, V)` for an affine open `V ⊆ Y`, the pullback of the ramification ideal sheaf
along `j` is the ideal sheaf of `Fitt₀(Ω[B⁄Γ(Y, V)])`
(`comap_ramificationIdealSheaf_eq_ofIdealTop_fittingIdeal`). In particular the pullback along an
open immersion `j : Z ⟶ X` is the unit ideal when `j ≫ f` is an open immersion
(`comap_ramificationIdealSheaf_eq_top_of_isOpenImmersion_comp`).
This affine coordinate comparison is adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Ramification.lean

## References

* [The Stacks Project, Tag 02K4](https://stacks.math.columbia.edu/tag/02K4)
* [The Stacks Project, Tag 0C1B](https://stacks.math.columbia.edu/tag/0C1B)
* [The Stacks Project, Tag 0C3C](https://stacks.math.columbia.edu/tag/0C3C) (Fitting ideals of
  finite-type quasi-coherent modules)
* R. Hartshorne, *Algebraic Geometry*, Proposition IV.2.1 and Theorem IV.2.3
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-! ### Cokernel of the cotangent map -/

section CotangentCokernel

/-- Over compatible affine opens `V` of `Y` and `U ≤ f⁻¹ V` of `X`, the sections of
`cokernel (cotangentMap R f)` over `U` identify with the relative Kähler differentials
`Ω[Γ(X, U)⁄Γ(Y, V)]`. -/
def cotangentCokernelSectionsEquiv (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (V : Y.affineOpens) (U : X.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    letI : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
    Ω[Γ(X, U)⁄Γ(Y, V)] ≃ₗ[Γ(X, U)] Γ(cokernel (cotangentMap R f), U.val) := by
  letI : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  letI : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
  haveI : IsScalarTower R Γ(Y, V) Γ(X, U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R f V.val U.val hUV
  let F := Scheme.Modules.sectionsFunctor U.val
  let eSrc := pullbackRelativeDifferentialsSectionsEquiv R f V U hUV
  let eTgt : Ω[Γ(X, U)⁄R] ≃ₗ[Γ(X, U)] F.obj (X.relativeDifferentials R) :=
    relativeDifferentialsSectionsEquiv R X U
  have hker : Submodule.map eTgt.toLinearMap
      (LinearMap.ker (KaehlerDifferential.map R Γ(Y, V) Γ(X, U) Γ(X, U))) =
      LinearMap.range (F.map (cotangentMap R f)).hom := by
    rw [← KaehlerDifferential.range_mapBaseChange R Γ(Y, V) Γ(X, U)]
    ext s
    constructor
    · rintro ⟨_, ⟨η, rfl⟩, rfl⟩
      exact ⟨eSrc η, cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R f V U hUV η⟩
    · rintro ⟨t, rfl⟩
      refine ⟨KaehlerDifferential.mapBaseChange R Γ(Y, V) Γ(X, U) (eSrc.symm t),
        ⟨eSrc.symm t, rfl⟩, ?_⟩
      exact (cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R f V U hUV
        (eSrc.symm t)).symm.trans
        (congrArg ((cotangentMap R f).app U.val) (eSrc.apply_symm_apply t))
  let eQuot := Submodule.Quotient.equiv
    (LinearMap.ker (KaehlerDifferential.map R Γ(Y, V) Γ(X, U) Γ(X, U)))
    (LinearMap.range (F.map (cotangentMap R f)).hom) eTgt hker
  exact (LinearMap.quotKerEquivOfSurjective _
    (KaehlerDifferential.map_surjective R Γ(Y, V) Γ(X, U))).symm.trans
      (eQuot.trans (cokernelSectionsEquiv (cotangentMap R f) U))

/-- `cotangentCokernelSectionsEquiv` sends the relative Kähler differential `D a` of `a ∈ Γ(X, U)`
to the image of `(X.universalDerivation R).d a` in `Γ(cokernel (cotangentMap R f), U)`. -/
@[simp]
theorem cotangentCokernelSectionsEquiv_D (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (V : Y.affineOpens) (U : X.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) (a : Γ(X, U)) :
    letI : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
    cotangentCokernelSectionsEquiv R f V U hUV (KaehlerDifferential.D Γ(Y, V) Γ(X, U) a) =
      (cokernel.π (cotangentMap R f)).app U.val ((X.universalDerivation R).d (X := op U.val) a)
          := by
  let : Algebra R Γ(Y, V) := ((Y.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
  let : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
  have : IsScalarTower R Γ(Y, V) Γ(X, U) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R f V.val U.val hUV
  have hmk : (LinearMap.quotKerEquivOfSurjective
      (KaehlerDifferential.map R Γ(Y, V) Γ(X, U) Γ(X, U))
      (KaehlerDifferential.map_surjective R Γ(Y, V) Γ(X, U))).symm
        (KaehlerDifferential.D Γ(Y, V) Γ(X, U) a) =
      Submodule.Quotient.mk (KaehlerDifferential.D R Γ(X, U) a) :=
    LinearEquiv.symm_apply_eq _ |>.mpr (KaehlerDifferential.map_D R Γ(Y, V) Γ(X, U) Γ(X, U) a).symm
  dsimp only [cotangentCokernelSectionsEquiv, LinearEquiv.trans_apply]
  rw [hmk]
  let eTgt : Ω[Γ(X, U)⁄R] ≃ₗ[Γ(X, U)]
      (Scheme.Modules.sectionsFunctor U.val).obj (X.relativeDifferentials R) :=
    relativeDifferentialsSectionsEquiv R X U
  exact (congrArg (cokernelSectionsEquiv (cotangentMap R f) U)
    ((Submodule.Quotient.equiv_apply _ _ eTgt _ _).trans (Submodule.mapQ_apply _ _ _ _))).trans
    ((cokernelSectionsEquiv_mk (cotangentMap R f) U _).trans
      (congrArg ((cokernel.π (cotangentMap R f)).app U.val)
        (relativeDifferentialsSectionsEquiv_D R X U a)))

/-- The inverse of `cotangentCokernelSectionsEquiv` sends the image of
`(X.universalDerivation R).d a` in `Γ(cokernel (cotangentMap R f), U)` to the relative Kähler
differential `D a`. -/
@[simp]
theorem cotangentCokernelSectionsEquiv_symm_π_d (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (V : Y.affineOpens) (U : X.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) (a : Γ(X, U)) :
    letI : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
    (cotangentCokernelSectionsEquiv R f V U hUV).symm
        ((cokernel.π (cotangentMap R f)).app U.val ((X.universalDerivation R).d (X
            := op U.val) a)) =
      KaehlerDifferential.D Γ(Y, V) Γ(X, U) a := by
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
  exact (LinearEquiv.symm_apply_eq _).mpr (cotangentCokernelSectionsEquiv_D R f V U hUV a).symm

/-- If `f` is locally of finite type, `cokernel (cotangentMap R f)` is of finite type: over
compatible affine opens its sections are the relative Kähler differentials of a finite type
algebra. In particular the ramification ideal sheaf of `f` is defined. -/
instance isFiniteType_cokernel_cotangentMap (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [LocallyOfFiniteType f] : (cokernel (cotangentMap R f)).IsFiniteType := by
  refine Scheme.Modules.isFiniteType_of_forall_exists_finite_sections _ fun x ↦ ?_
  obtain ⟨V, hV, hfxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hfxV)
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  have : Algebra.FiniteType Γ(Y, V) Γ(X, U) :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f ‹_› ⟨V, hV⟩ ⟨U, hU⟩ hUV
  exact ⟨U, hU, hxU, Module.Finite.equiv
    (cotangentCokernelSectionsEquiv R f ⟨V, hV⟩ ⟨U, hU⟩ hUV)⟩

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y X' Y' : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [X'.Over (Spec (.of S))] [Y'.Over (Spec (.of S))]
  {f : X ⟶ Y} [f.IsOver (Spec (.of R))] {f' : X' ⟶ Y'} [f'.IsOver (Spec (.of S))]
  {g_X : X' ⟶ X} {g_Y : Y' ⟶ Y}
  (H_X : IsPullback g_X (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  (H_Y : IsPullback g_Y (Y' ↘ Spec (.of S)) (Y ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  (w : g_X ≫ f = f' ≫ g_Y)

/-- Base change of `cokernel (cotangentMap R f)` along a ring map `R → S` for a commutative
diagram of pullbacks over `Spec S ⟶ Spec R`. -/
def cotangentCokernelBaseChangeIso :
    (Scheme.Modules.pullback g_X).obj (cokernel (cotangentMap R f)) ≅
      cokernel (cotangentMap S f') :=
  PreservesCokernel.iso (Scheme.Modules.pullback g_X) (cotangentMap R f) ≪≫
    cokernel.mapIso _ _ (cotangentSourceBaseChangeIso H_Y w)
      (relativeDifferentialsBaseChangeIso H_X)
      (cotangentSourceBaseChangeIso_hom_comp_cotangentMap H_X H_Y w).symm

/-- `cotangentCokernelBaseChangeIso` intertwines the pulled-back cokernel projection with
`relativeDifferentialsBaseChangeIso` followed by `cokernel.π (cotangentMap S f')`. -/
@[reassoc (attr := simp)]
theorem π_comp_cotangentCokernelBaseChangeIso_hom :
    (Scheme.Modules.pullback g_X).map (cokernel.π (cotangentMap R f)) ≫
        (cotangentCokernelBaseChangeIso H_X H_Y w).hom =
      (relativeDifferentialsBaseChangeIso H_X).hom ≫ cokernel.π (cotangentMap S f') := by
  dsimp [cotangentCokernelBaseChangeIso]
  rw [PreservesCokernel.π_iso_hom_assoc, cokernel.mapIso_hom, cokernel.π_desc]

/-- The inverse of `cotangentCokernelBaseChangeIso` intertwines `cokernel.π (cotangentMap S f')`
with `(relativeDifferentialsBaseChangeIso H_X).inv` followed by the pulled-back cokernel
projection. -/
@[reassoc (attr := simp)]
theorem π_comp_cotangentCokernelBaseChangeIso_inv :
    cokernel.π (cotangentMap S f') ≫ (cotangentCokernelBaseChangeIso H_X H_Y w).inv =
      (relativeDifferentialsBaseChangeIso H_X).inv ≫
        (Scheme.Modules.pullback g_X).map (cokernel.π (cotangentMap R f)) := by
  rw [Iso.comp_inv_eq, Category.assoc, π_comp_cotangentCokernelBaseChangeIso_hom,
    Iso.inv_hom_id_assoc]

end BaseChange

end CotangentCokernel

/-! ### The ramification ideal sheaf and base change -/

section RamificationIdealSheaf

section FixedBase

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]

/-- For a morphism `f : X ⟶ Y` over `Spec R` whose relative differential sheaf
`cokernel (cotangentMap R f)` is of finite type, the **ramification ideal sheaf**
`ramificationIdealSheaf R f` on `X` is the zeroth Fitting ideal sheaf of
`cokernel (cotangentMap R f)`. -/
def ramificationIdealSheaf [(cokernel (cotangentMap R f)).IsFiniteType] : X.IdealSheafData :=
  (cokernel (cotangentMap R f)).fittingIdeal
    (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0

/-- The ramification ideal sheaf equals the zeroth Fitting ideal sheaf of
`cokernel (cotangentMap R f)`. -/
theorem ramificationIdealSheaf_eq_fittingIdeal_cokernel
    [(cokernel (cotangentMap R f)).IsFiniteType] :
    ramificationIdealSheaf R f =
      (cokernel (cotangentMap R f)).fittingIdeal
        (fun U ↦ Scheme.Modules.finite_sections_of_isAffineOpen _ U.val U.property) 0 := by
  rfl

/-- When `Ω_{X/R}` and `Ω_{Y/R}` are invertible sheaves, `ramificationIdealSheaf R f` equals the
image ideal sheaf of `cotangentMap R f` twisted by `(Ω_{X/R})∨`. -/
theorem ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit
    [SheafOfModules.isInvertible X (X.relativeDifferentials R)]
    [SheafOfModules.isInvertible Y (Y.relativeDifferentials R)] :
    ramificationIdealSheaf R f =
      Scheme.Modules.Hom.imageIdealSheaf
        (InvertibleSheaf.twistedToUnit
          ((InvertibleSheaf.pullback f).obj ⟨Y.relativeDifferentials R, inferInstance⟩)
          ⟨X.relativeDifferentials R, inferInstance⟩
          (cotangentMap R f)) :=
  (ramificationIdealSheaf_eq_fittingIdeal_cokernel R f).trans
    (InvertibleSheaf.imageIdealSheaf_twistedToUnit
      ((InvertibleSheaf.pullback f).obj ⟨Y.relativeDifferentials R, inferInstance⟩)
      ⟨X.relativeDifferentials R, inferInstance⟩ (cotangentMap R f)).symm

/-- When `cokernel (cotangentMap R f)` is of finite type, over compatible affine opens `V` of `Y`
and `U ≤ f⁻¹ V` of `X`, the ideal of `ramificationIdealSheaf R f` on `U` is the zeroth Fitting
ideal `Fitt₀(Ω[Γ(X, U)⁄Γ(Y, V)])`. -/
theorem ramificationIdealSheaf_ideal_eq_fittingIdeal_kaehlerDifferential
    [(cokernel (cotangentMap R f)).IsFiniteType]
    (V : Y.affineOpens) (U : X.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    letI : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
    haveI : Module.Finite Γ(X, U) Ω[Γ(X, U)⁄Γ(Y, V)] :=
      letI := Scheme.Modules.finite_sections_of_isAffineOpen (cokernel
          (cotangentMap R f)) U.val U.property
      Module.Finite.equiv (cotangentCokernelSectionsEquiv R f V U hUV).symm
    (ramificationIdealSheaf R f).ideal U =
      TauCeti.fittingIdeal Γ(X, U) Ω[Γ(X, U)⁄Γ(Y, V)] 0 := by
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
  have := Scheme.Modules.finite_sections_of_isAffineOpen (cokernel
      (cotangentMap R f)) U.val U.property
  have : Module.Finite Γ(X, U) Ω[Γ(X, U)⁄Γ(Y, V)] :=
    Module.Finite.equiv (cotangentCokernelSectionsEquiv R f V U hUV).symm
  rw [ramificationIdealSheaf_eq_fittingIdeal_cokernel R f, Scheme.Modules.fittingIdeal_ideal]
  exact (TauCeti.fittingIdeal_congr (cotangentCokernelSectionsEquiv R f V U hUV) 0).symm

end FixedBase

open Scheme.IdealSheafData in
/-- On a specified affine chart `Spec B` mapping into an affine open `V` of the target, the
ramification ideal is the zeroth Fitting ideal of the relative differentials of `B` over
`Γ(Y, V)`, transported to the global sections of `Spec B`. -/
theorem comap_ramificationIdealSheaf_eq_ofIdealTop_fittingIdeal
    (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [(cokernel (cotangentMap R f)).IsFiniteType]
    (V : Y.affineOpens) {B : Type u} [CommRing B] [Algebra Γ(Y, V) B]
    [Module.Finite B Ω[B⁄Γ(Y, V)]]
    (j : Spec (.of B) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) B)) ≫ V.property.fromSpec) :
    (ramificationIdealSheaf R f).comap j =
      ofIdealTop ((fittingIdeal B Ω[B⁄Γ(Y, V)] 0).map (Scheme.ΓSpecIso (.of B)).inv.hom) := by
  let U : X.affineOpens := ⟨j ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion j⟩
  have ej : ⊤ ≤ j ⁻¹ᵁ U.val := (j.preimage_image_eq _).ge
  have hpre := V.property.fromSpec_preimage_self
  have ev : ⊤ ≤ (j ≫ f) ⁻¹ᵁ V.val := by
    rw [hj, Scheme.Hom.comp_preimage, hpre, Scheme.Hom.preimage_top]
  have e : U.val ≤ f ⁻¹ᵁ V.val := by
    rintro x ⟨y, -, rfl⟩
    exact ev (TopologicalSpace.Opens.mem_top y)
  let : Algebra Γ(Y, V) Γ(X, U) := (f.appLE V.val U.val e).hom.toAlgebra
  have := Scheme.Modules.finite_sections_of_isAffineOpen (cokernel (cotangentMap R f))
    U.val U.property
  have hf : Module.Finite Γ(X, U) Ω[Γ(X, U)⁄Γ(Y, V)] :=
    Module.Finite.equiv (cotangentCokernelSectionsEquiv R f V U e).symm
  let g := (j.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of B)
  have hcomp : f.appLE V.val U.val e ≫ g.hom =
      CommRingCat.ofHom (algebraMap Γ(Y, V) B) := by
    have hv : V.property.fromSpec.appLE V.val ⊤ hpre.ge ≫
        (Scheme.ΓSpecIso Γ(Y, V)).hom = 𝟙 _ := by
      rw [V.property.fromSpec_appLE_self, Iso.inv_hom_id]
    have hnat := Scheme.Hom.appLE_ΓSpecIso_hom_naturality V.property.fromSpec
      (CommRingCat.ofHom (algebraMap Γ(Y, V) B)) hj hpre.ge ev
    rw [hv, Category.id_comp] at hnat
    simpa only [g, Iso.trans_hom, ← Category.assoc, j.appIso_hom', ←
      Scheme.Hom.appLE_comp_appLE j f V.val U.val ⊤ e ej] using hnat
  have hcomm (x : Γ(Y, V)) :
      g.commRingCatIsoToRingEquiv (algebraMap Γ(Y, V) Γ(X, U) x) = algebraMap Γ(Y, V) B x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) x
  let a : Γ(X, U) ≃ₐ[Γ(Y, V)] B := AlgEquiv.ofCommutes g.commRingCatIsoToRingEquiv hcomm
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [ideal_comap_of_le _ j U ⟨⊤, isAffineOpen_top _⟩ ej,
    ramificationIdealSheaf_ideal_eq_fittingIdeal_kaehlerDifferential R f V U e]
  have ha := fittingIdeal_kaehlerDifferential_eq_map_algEquiv a 0
  have hmap : (a : Γ(X, U) →+* B) = (Scheme.ΓSpecIso (.of B)).hom.hom.comp
      (j.appLE U.val ⊤ ej).hom := by
    rw [← CommRingCat.hom_comp, ← j.appIso_hom']
    ext x
    rw [RingHom.coe_coe, AlgEquiv.ofCommutes_apply _ hcomm, ← RingHom.coe_coe,
      Iso.commRingCatIsoToRingEquiv_toRingHom, Iso.trans_hom]
  rw [hmap, ← Ideal.map_map] at ha
  have hcancel := congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of B)).hom_inv_id
  simp only [CommRingCat.hom_comp, CommRingCat.hom_id] at hcancel
  simp only [ofIdealTop_ideal, homOfLE_refl, op_id, (Spec (.of B)).presheaf.map_id,
    ha, Ideal.map_map, ← RingHom.comp_assoc, hcancel, CommRingCat.hom_id, RingHom.id_comp]

open Scheme.IdealSheafData in
/-- On an affine chart where the composite is an open immersion, the relative differentials
vanish, so the ramification ideal restricts to the unit ideal. -/
private theorem comap_ramificationIdealSheaf_eq_top_of_isOpenImmersion_comp_spec
    (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [(cokernel (cotangentMap R f)).IsFiniteType] {B : Type u} [CommRing B]
    (j : Spec (.of B) ⟶ X) [IsOpenImmersion j] [IsOpenImmersion (j ≫ f)] :
    (ramificationIdealSheaf R f).comap j = ⊤ := by
  let g := j ≫ f
  let V : Y.affineOpens := ⟨g ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion g⟩
  let i := (g.appIso ⊤) ≪≫ Scheme.ΓSpecIso (.of B)
  let : Algebra Γ(Y, V) B := i.hom.hom.toAlgebra
  have hi : Function.Surjective (algebraMap Γ(Y, V) B) :=
    (ConcreteCategory.bijective_of_isIso i.hom).surjective
  have : Algebra.FormallyUnramified Γ(Y, V) B :=
    .of_surjective (Algebra.ofId _ _) hi
  have hV := IsAffineOpen.SpecMap_appLE_fromSpec g V.property (isAffineOpen_top _)
    (g.preimage_image_eq ⊤).ge
  rw [← g.appIso_hom', IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at hV
  have hg : g = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) B)) ≫ V.property.fromSpec := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Iso.trans_hom,
      Spec.map_comp, Category.assoc, hV]
    simp
  rw [comap_ramificationIdealSheaf_eq_ofIdealTop_fittingIdeal R f V j hg,
    (fittingIdeal_zero_eq_top_iff).mpr inferInstance, Ideal.map_top]
  exact (equivOfIsAffine (X := Spec (.of B))).symm.toOrderIso.map_top

open Scheme.IdealSheafData in
/-- The ramification ideal is the unit ideal on an open subscheme of the source on which the
morphism restricts to an open immersion. -/
@[simp]
theorem comap_ramificationIdealSheaf_eq_top_of_isOpenImmersion_comp
    (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [(cokernel (cotangentMap R f)).IsFiniteType] {Z : Scheme.{u}}
    (j : Z ⟶ X) [IsOpenImmersion j] [IsOpenImmersion (j ≫ f)] :
    (ramificationIdealSheaf R f).comap j = ⊤ := by
  rw [comap_eq_top_iff, eq_top_iff]
  intro z _
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top z)
  obtain ⟨w, rfl⟩ : z ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hzV
  have : IsOpenImmersion ((hV.fromSpec ≫ j) ≫ f) := by
    rw [Category.assoc]
    infer_instance
  have h := comap_ramificationIdealSheaf_eq_top_of_isOpenImmersion_comp_spec R f (hV.fromSpec ≫ j)
  rw [comap_eq_top_iff, Scheme.Hom.comp_preimage] at h
  exact hV.fromSpec.mem_preimage.mp (h.ge (TopologicalSpace.Opens.mem_top w))

/-- **Base-change invariance of the ramification ideal sheaf.** Under any ring map `R → S`, when
`cokernel (cotangentMap R f)` is of finite type, pulling back `ramificationIdealSheaf R f` along
`g_X : X' ⟶ X` gives `ramificationIdealSheaf S f'`. -/
theorem comap_ramificationIdealSheaf {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y X' Y' : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [X'.Over (Spec (.of S))] [Y'.Over (Spec (.of S))]
    {f : X ⟶ Y} [f.IsOver (Spec (.of R))] {f' : X' ⟶ Y'} [f'.IsOver (Spec (.of S))]
    {g_X : X' ⟶ X} {g_Y : Y' ⟶ Y}
    [(cokernel (cotangentMap R f)).IsFiniteType]
    (H_X : IsPullback g_X (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (H_Y : IsPullback g_Y (Y' ↘ Spec (.of S)) (Y ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (w : g_X ≫ f = f' ≫ g_Y) :
    haveI : (cokernel (cotangentMap S f')).IsFiniteType :=
      SheafOfModules.IsFiniteType.of_iso (R := X'.ringCatSheaf)
        (cotangentCokernelBaseChangeIso H_X H_Y w)
    (ramificationIdealSheaf R f).comap g_X = ramificationIdealSheaf S f' := by
  have : (cokernel (cotangentMap S f')).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso (R := X'.ringCatSheaf)
      (cotangentCokernelBaseChangeIso H_X H_Y w)
  rw [ramificationIdealSheaf_eq_fittingIdeal_cokernel R f,
    ramificationIdealSheaf_eq_fittingIdeal_cokernel S f',
    ← Scheme.Modules.fittingIdeal_pullback g_X (cokernel (cotangentMap R f)) 0]
  exact Scheme.Modules.fittingIdeal_congr _ (cotangentCokernelBaseChangeIso H_X H_Y w) 0

private theorem isPullback_specMap_self_of_isIso {R : Type u} [CommRing R]
    {X X' : Scheme.{u}} [X.Over (Spec (.of R))] [X'.Over (Spec (.of R))]
    (e : X' ⟶ X) [IsIso e] [e.IsOver (Spec (.of R))] :
    IsPullback e (X' ↘ Spec (.of R)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  exact IsPullback.of_horiz_isIso ⟨by rw [HomIsOver.comp_over, Category.comp_id]⟩

/-- The ramification ideal of a composite with a source isomorphism over the base is the
pullback of the ramification ideal of the original morphism. -/
theorem comap_ramificationIdealSheaf_of_comp_eq {R : Type u} [CommRing R]
    {X X' Y : Scheme.{u}} [X.Over (Spec (.of R))] [X'.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] (e : X' ⟶ X) [IsIso e] [e.IsOver (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (g : X' ⟶ Y) [g.IsOver (Spec (.of R))]
    [(cokernel (cotangentMap R f)).IsFiniteType] [(cokernel (cotangentMap R g)).IsFiniteType]
    (h : e ≫ f = g) :
    (ramificationIdealSheaf R f).comap e = ramificationIdealSheaf R g :=
  comap_ramificationIdealSheaf (isPullback_specMap_self_of_isIso (R := R) e)
    (isPullback_specMap_self_of_isIso (R := R) (𝟙 Y)) (h.trans (Category.comp_id g).symm)

end RamificationIdealSheaf

/-! ### Generic non-vanishing, Cartier property, and Riemann–Hurwitz formulas -/

section RiemannHurwitz

section GenericNonvanishing

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of R))]

/-- For a dominant morphism `f : X ⟶ Y` of integral schemes over `Spec R` whose target has
nontrivial rational differentials `Ω[Y.functionField⁄R]`, if `X.functionField` is formally smooth
over `Y.functionField` along `f.functionFieldMap`, then `cotangentMap R f ≠ 0`. -/
theorem cotangentMap_ne_zero_of_isDominant_of_formallySmooth [IsIntegral X] [IsIntegral Y]
    [IsDominant f] [Nontrivial Ω[Y.functionField⁄R]]
    (hsm : letI : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
      Algebra.FormallySmooth Y.functionField X.functionField) :
    cotangentMap R f ≠ 0 := by
  let : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  have : IsScalarTower R Y.functionField X.functionField :=
    .of_algebraMap_eq fun r ↦ (f.functionFieldMap_algebraMap R r).symm
  have : Algebra.FormallySmooth Y.functionField X.functionField := hsm
  have hne : ∃ z : Y.functionField, KaehlerDifferential.D R Y.functionField z ≠ 0 := by
    by_contra! hall
    exact (top_ne_bot (α := Submodule Y.functionField Ω[Y.functionField⁄R])) <| by
      rw [← KaehlerDifferential.span_range_derivation R Y.functionField, Submodule.span_eq_bot]
      rintro _ ⟨z, rfl⟩
      exact hall z
  obtain ⟨z, hz⟩ := hne
  obtain ⟨V, hV, b, rfl⟩ := Y.presheaf.exists_germ_eq z
  let _ : Nonempty V := ⟨⟨genericPoint Y, hV⟩⟩
  let _ : Nonempty (f ⁻¹ᵁ V) := f.nonempty_preimage_of_isDominant V
  intro hzero
  have hd : (X.universalDerivation R).d (X := op (f ⁻¹ᵁ V)) (f.app V b) = 0 := by
    have h0 : (cotangentMap R f).app (f ⁻¹ᵁ V) = 0 := by
      rw [hzero, Scheme.Modules.Hom.zero_app]
    exact (cotangentMap_app_pullbackSections_d R f V b).symm.trans <|
      (congr($h0 _)).trans <|
        (congrArg (fun f : _ →+ _ ↦ f _) AddCommGrpCat.hom_zero).trans (AddMonoidHom.zero_apply _)
  have hrat : rationalDifferential R (f ⁻¹ᵁ V)
      ((X.universalDerivation R).d (X := op (f ⁻¹ᵁ V)) (f.app V b)) = 0 :=
    (congrArg (rationalDifferential R (f ⁻¹ᵁ V)) hd).trans (map_zero _)
  have hgf : X.germToFunctionField (f ⁻¹ᵁ V) (f.app V b) =
      algebraMap Y.functionField X.functionField (Y.germToFunctionField V b) :=
    congr($(f.germToFunctionField_functionFieldMap V) b).symm
  rw [rationalDifferential_d, hgf,
    ← KaehlerDifferential.map_D R R Y.functionField X.functionField] at hrat
  exact hz ((map_eq_zero_iff _
    (TauCeti.injective_kaehlerDifferential_map_of_subsingleton_h1Cotangent
      R Y.functionField X.functionField)).mp hrat)

/-- For a dominant morphism `f : X ⟶ Y` of integral schemes over `Spec R` with invertible `Ω_{Y/R}`,
if `X.functionField` is separable over `Y.functionField` along `f.functionFieldMap`, then
`cotangentMap R f ≠ 0`. -/
theorem cotangentMap_ne_zero_of_isDominant_of_isSeparable [IsIntegral X] [IsIntegral Y]
    [IsDominant f] [SheafOfModules.isInvertible Y (Y.relativeDifferentials R)]
    (hsep : letI : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
      Algebra.IsSeparable Y.functionField X.functionField) :
    cotangentMap R f ≠ 0 := by
  have hfin : 0 < Module.finrank Y.functionField Ω[Y.functionField⁄R] := by
    rw [finrank_kaehlerDifferential_functionField_of_isInvertible (X := Y) R]
    exact Nat.zero_lt_one
  have : Nontrivial Ω[Y.functionField⁄R] := Module.nontrivial_of_finrank_pos hfin
  exact cotangentMap_ne_zero_of_isDominant_of_formallySmooth R f (by
    let : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
    have : Algebra.IsSeparable Y.functionField X.functionField := hsep
    have : Algebra.FormallyEtale Y.functionField X.functionField := .of_isSeparable _ _
    infer_instance)

end GenericNonvanishing

section OverCommRing

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
  [SheafOfModules.isInvertible X (X.relativeDifferentials R)]
  [SheafOfModules.isInvertible Y (Y.relativeDifferentials R)]

/-- When `Ω_{X/R}` and `Ω_{Y/R}` are invertible and `cotangentMap R f` is a monomorphism,
`ramificationIdealSheaf R f` is an effective Cartier divisor on `X`. -/
theorem isEffectiveCartier_ramificationIdealSheaf [Mono (cotangentMap R f)] :
    (ramificationIdealSheaf R f).IsEffectiveCartier := by
  let L₁ := (InvertibleSheaf.pullback f).obj ⟨Y.relativeDifferentials R, inferInstance⟩
  let L₂ : InvertibleSheaf X := ⟨X.relativeDifferentials R, inferInstance⟩
  let L := InvertibleSheaf.tensorProduct L₁ (InvertibleSheaf.dual L₂)
  have : Mono (InvertibleSheaf.twistedToUnit L₁ L₂ (cotangentMap R f)) :=
    (InvertibleSheaf.mono_twistedToUnit_iff L₁ L₂ (cotangentMap R f)).mpr ‹_›
  rw [ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit R f]
  exact L.isEffectiveCartier_imageIdealSheaf
    (InvertibleSheaf.twistedToUnit L₁ L₂ (cotangentMap R f))

/-- **The Picard-group Riemann–Hurwitz relation** for `𝒪_X(-R_f)`: when `Ω_{X/R}` and `Ω_{Y/R}` are
invertible and `cotangentMap R f` is a monomorphism, the line-bundle class of the ramification
ideal sheaf is `f^* [Ω_{Y/R}] · [Ω_{X/R}]⁻¹`. -/
@[simp]
theorem mk_toInvertibleSheaf_ramificationIdealSheaf [Mono (cotangentMap R f)] :
    LineBundleClass.mk (isEffectiveCartier_ramificationIdealSheaf R f).toInvertibleSheaf =
      LineBundleClass.pullback f
        (LineBundleClass.mk ⟨Y.relativeDifferentials R, inferInstance⟩) *
        (LineBundleClass.mk ⟨X.relativeDifferentials R, inferInstance⟩)⁻¹ := by
  let L₁ := (InvertibleSheaf.pullback f).obj ⟨Y.relativeDifferentials R, inferInstance⟩
  let L₂ : InvertibleSheaf X := ⟨X.relativeDifferentials R, inferInstance⟩
  let L := InvertibleSheaf.tensorProduct L₁ (InvertibleSheaf.dual L₂)
  have : Mono (InvertibleSheaf.twistedToUnit L₁ L₂ (cotangentMap R f)) :=
    (InvertibleSheaf.mono_twistedToUnit_iff L₁ L₂ (cotangentMap R f)).mpr ‹_›
  suffices ∀ hI : (ramificationIdealSheaf R f).IsEffectiveCartier,
      LineBundleClass.mk hI.toInvertibleSheaf =
        LineBundleClass.pullback f
          (LineBundleClass.mk ⟨Y.relativeDifferentials R, inferInstance⟩) *
          (LineBundleClass.mk ⟨X.relativeDifferentials R, inferInstance⟩)⁻¹ from
    this (isEffectiveCartier_ramificationIdealSheaf R f)
  rw [ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit R f]
  intro _
  exact (L.mk_toInvertibleSheaf_imageIdealSheaf
    (InvertibleSheaf.twistedToUnit L₁ L₂ (cotangentMap R f))).trans
    (by rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      ← LineBundleClass.pullback_mk])

/-- **The Picard-group Riemann–Hurwitz formula**: when `Ω_{X/R}` and `Ω_{Y/R}` are invertible and
`cotangentMap R f` is a monomorphism, `[Ω_{X/R}] = f^* [Ω_{Y/R}] · [𝒪_X(-R_f)]⁻¹`. -/
theorem mk_relativeDifferentials_eq_pullback_mul_inv_ramification [Mono (cotangentMap R f)] :
    LineBundleClass.mk ⟨X.relativeDifferentials R, inferInstance⟩ =
      LineBundleClass.pullback f
        (LineBundleClass.mk ⟨Y.relativeDifferentials R, inferInstance⟩) *
        (LineBundleClass.mk
          (isEffectiveCartier_ramificationIdealSheaf R f).toInvertibleSheaf)⁻¹ := by
  rw [mk_toInvertibleSheaf_ramificationIdealSheaf R f, mul_inv_rev, inv_inv,
    mul_comm _ (LineBundleClass.pullback f _)⁻¹, mul_inv_cancel_left]

/-- On an integral scheme `X` with invertible `Ω_{X/R}` and `Ω_{Y/R}`, a nonzero cotangent map
`cotangentMap R f ≠ 0` is automatically a monomorphism. -/
theorem mono_cotangentMap_of_ne_zero [IsIntegral X] (hf : cotangentMap R f ≠ 0) :
    Mono (cotangentMap R f) := by
  let L₁ := (InvertibleSheaf.pullback f).obj ⟨Y.relativeDifferentials R, inferInstance⟩
  let L₂ : InvertibleSheaf X := ⟨X.relativeDifferentials R, inferInstance⟩
  exact L₁.mono_of_ne_zero L₂ hf

/-- For a dominant morphism of integral schemes over `Spec R` with separable function-field
extension and invertible relative differential sheaves `Ω_{X/R}` and `Ω_{Y/R}`,
`ramificationIdealSheaf R f` is effective Cartier. -/
theorem isEffectiveCartier_ramificationIdealSheaf_of_isSeparable [IsIntegral X] [IsIntegral Y]
    [IsDominant f]
    (hsep : letI : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
      Algebra.IsSeparable Y.functionField X.functionField) :
    (ramificationIdealSheaf R f).IsEffectiveCartier :=
  have := mono_cotangentMap_of_ne_zero R f
    (cotangentMap_ne_zero_of_isDominant_of_isSeparable R f hsep)
  isEffectiveCartier_ramificationIdealSheaf R f

end OverCommRing

end RiemannHurwitz

/-! ### The stalks of the ramification ideal sheaf -/

/-- Produce the finiteness witness together with the stalk formula, so both public results
share the same affine localization argument. -/
private theorem exists_finite_stalkKaehlerDifferential_and_ramificationIdeal
    (R : Type u) [CommRing R]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] [(cokernel (cotangentMap R f)).IsFiniteType]
    {x : X} {y : Y} (h : f x = y) :
    letI := f.stalkAlgebraOfApplyEq h
    ∃ hfin : Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄Y.presheaf.stalk y],
      letI := hfin
      (ramificationIdealSheaf R f).stalkIdeal x =
        fittingIdeal (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄Y.presheaf.stalk y] 0 := by
  let _ := f.stalkAlgebraOfApplyEq h
  -- Affine neighbourhoods `V ∋ y` and `U ∋ x` with `U ≤ f⁻¹ V`, where the ramification ideal is
  -- `Fitt₀(Ω[Γ(X, U)⁄Γ(Y, V)])`.
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  obtain ⟨U, hU, hxU, hUV⟩ :=
    exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr (h ▸ hyV : f x ∈ V))
  let A := Γ(Y, V)
  let B := Γ(X, U)
  let _ : Algebra A B := (f.appLE V U hUV).hom.toAlgebra
  let _ : Algebra A (X.presheaf.stalk x) :=
    ((X.presheaf.germ U x hxU).hom.comp (f.appLE V U hUV).hom).toAlgebra
  let _ : Algebra B (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let _ : Algebra A (Y.presheaf.stalk y) := Y.presheaf.algebra_section_stalk ⟨y, hyV⟩
  have : IsScalarTower A B (X.presheaf.stalk x) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (Y.presheaf.stalk y) (X.presheaf.stalk x) :=
    .of_algebraMap_eq fun a ↦ (congrArg (fun φ ↦ φ a)
      (f.algebraMap_stalkAlgebraOfApplyEq_comp_germ V U hUV h hxU hyV)).symm
  -- Both stalks are localizations of the section rings, hence formally étale over them.
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have := hV.isLocalization_stalk ⟨y, hyV⟩
  have : Algebra.FormallyEtale B (X.presheaf.stalk x) :=
    .of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  have : Algebra.FormallyEtale A (Y.presheaf.stalk y) :=
    .of_isLocalization (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl
  have : Module.Finite B Ω[B⁄A] :=
    have := Scheme.Modules.finite_sections_of_isAffineOpen (cokernel (cotangentMap R f)) U hU
    Module.Finite.equiv (cotangentCokernelSectionsEquiv R f ⟨V, hV⟩ ⟨U, hU⟩ hUV).symm
  have : Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄A] :=
    (KaehlerDifferential.isBaseChange_of_formallyEtale A B (X.presheaf.stalk x)).finite
  have : Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄Y.presheaf.stalk y] :=
    .equiv (KaehlerDifferential.equivOfFormallyUnramifiedBase A (Y.presheaf.stalk y) _)
  refine ⟨inferInstance, ?_⟩
  -- Localize at `x`, then replace the base `Γ(Y, V)` by its localization `𝒪_{Y,y}`.
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ x hxU,
    ramificationIdealSheaf_ideal_eq_fittingIdeal_kaehlerDifferential R f ⟨V, hV⟩ ⟨U, hU⟩ hUV,
    ← fittingIdeal_congr
      (KaehlerDifferential.equivOfFormallyUnramifiedBase A (Y.presheaf.stalk y) _),
    (KaehlerDifferential.isBaseChange_of_formallyEtale A B
      (X.presheaf.stalk x)).fittingIdeal_eq_map 0]
  -- The algebra `B → 𝒪_{X,x}` is the germ map (`TopCat.Presheaf.stalk_open_algebraMap`).
  rfl

/-- A finite-type cotangent cokernel gives finite Kähler differentials on the local rings,
with the algebra structure induced by the stalk map. -/
theorem finite_kaehlerDifferential_stalkAlgebraOfApplyEq (R : Type u) [CommRing R]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] [(cokernel (cotangentMap R f)).IsFiniteType]
    {x : X} {y : Y} (h : f x = y) :
    letI := f.stalkAlgebraOfApplyEq h
    Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄Y.presheaf.stalk y] :=
  (exists_finite_stalkKaehlerDifferential_and_ramificationIdeal R f h).choose

/-- **The stalk of the ramification ideal sheaf is the local Kähler different.** For `f : X ⟶ Y`
over `Spec R` with finite-type cotangent cokernel and a point `y = f x`, the stalk at `x` of
`ramificationIdealSheaf R f` is the zeroth Fitting ideal of `Ω[𝒪_{X,x}⁄𝒪_{Y,y}]`, for the algebra
structure `AlgebraicGeometry.Scheme.Hom.stalkAlgebraOfApplyEq` given by the stalk map. -/
theorem stalkIdeal_ramificationIdealSheaf (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [(cokernel (cotangentMap R f)).IsFiniteType] {x : X} {y : Y} (h : f x = y) :
    letI := f.stalkAlgebraOfApplyEq h
    haveI := finite_kaehlerDifferential_stalkAlgebraOfApplyEq R f h
    (ramificationIdealSheaf R f).stalkIdeal x =
      fittingIdeal (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄Y.presheaf.stalk y] 0 :=
  (exists_finite_stalkKaehlerDifferential_and_ramificationIdeal R f h).choose_spec

end TauCeti.AlgebraicGeometry

end
