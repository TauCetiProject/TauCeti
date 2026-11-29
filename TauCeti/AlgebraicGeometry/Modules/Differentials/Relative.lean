/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Restrict
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.Kaehler.UnramifiedBase

/-!
# Relative differentials for morphisms of schemes

For a morphism `f : X ⟶ S`, the sheaf of relative differentials is the cokernel of the
absolute cotangent map `f^* Ω_{S/ℤ} ⟶ Ω_{X/ℤ}`. Over compatible affine opens, the
Jacobi–Zariski sequence identifies its sections with the Kähler differentials of the
coordinate-ring map (`Scheme.Hom.relativeDifferentialsSectionsEquiv`). The underlying
`TauCeti.AlgebraicGeometry.cotangentCokernelSectionsEquiv` works over any base ring.
`Scheme.Hom.cotangentCokernelIsoRelativeDifferentials` identifies the cotangent cokernel over
any such ring with the relative differential sheaf, connecting it to the ramification API.

The sheaf represents relative derivations (`Scheme.Hom.relativeDifferentialsHomEquiv`).
For a scheme over `Spec R`, `Scheme.relativeDifferentialsIsoOverSpec` compares it with the
sheaf of differentials over `R`, compatibly with the canonical pullback maps
(`Scheme.Hom.relativeDifferentialsPullbackHom_comp_isoOverSpec`). Restriction to an arbitrary
source open immersion is given by `Scheme.Hom.relativeDifferentialsRestrictSourceIso`.
Over the inverse image of an affine open in the base,
`Scheme.Hom.relativeDifferentialsRestrictPreimageIso` gives the corresponding local comparison.
The sheaf is quasi-coherent and is of finite type or finite presentation when the morphism
is locally of finite type or locally of finite presentation, respectively.

A commutative square induces the canonical map `g'^* Ω_{X/S} ⟶ Ω_{X'/S'}`
(`Scheme.Hom.relativeDifferentialsPullbackHom`). For a cartesian square this map is an
isomorphism (`Scheme.Hom.relativeDifferentialsBaseChangeIso`).

## References

* The Stacks Project, [Section 29.33, Sheaf of differentials of a morphism](
  https://stacks.math.columbia.edu/tag/01UM).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry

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

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

attribute [local instance] Scheme.absoluteOver absoluteIsOver

variable {X S X' S' : Scheme.{u}}

/-- The sheaf `Ω_{X/S}` of relative differentials of a morphism `f : X ⟶ S`. -/
def relativeDifferentials (f : X ⟶ S) : X.Modules :=
  cokernel (cotangentMap (ULift.{u} ℤ) f)

/-- Relative differentials are quasi-coherent for any morphism of schemes. -/
instance isQuasicoherent_relativeDifferentials (f : X ⟶ S) :
    f.relativeDifferentials.IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_cokernel _

private def absoluteToRelative (f : X ⟶ S) :
    X.relativeDifferentials (ULift.{u} ℤ) ⟶ f.relativeDifferentials :=
  cokernel.π (cotangentMap (ULift.{u} ℤ) f)

/-- The relative differential of a local function for a morphism `f : X ⟶ S`. -/
def relativeDifferential (f : X ⟶ S) (U : X.Opens) (a : Γ(X, U)) :
    Γ(f.relativeDifferentials, U) :=
  (absoluteToRelative f).app U
    ((X.universalDerivation (ULift.{u} ℤ)).d (X := op U) a)

/-- On affine opens `U ⊆ X` and `V ⊆ S` with `f(U) ⊆ V`, the sections of `Ω_{X/S}`
are the Kähler differentials of `Γ(X,U)` over `Γ(S,V)`. -/
def relativeDifferentialsSectionsEquiv (f : X ⟶ S)
    (V : S.affineOpens) (U : X.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
    Ω[Γ(X, U)⁄Γ(S, V)] ≃ₗ[Γ(X, U)] Γ(f.relativeDifferentials, U.val) :=
  cotangentCokernelSectionsEquiv (ULift.{u} ℤ) f V U hUV

/-- The affine comparison sends the Kähler differential of a function to its sheaf differential. -/
@[simp]
theorem relativeDifferentialsSectionsEquiv_D (f : X ⟶ S)
    (V : S.affineOpens) (U : X.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) (a : Γ(X, U)) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
    f.relativeDifferentialsSectionsEquiv V U hUV (KaehlerDifferential.D Γ(S, V) Γ(X, U) a) =
      f.relativeDifferential U.val a :=
  cotangentCokernelSectionsEquiv_D (ULift.{u} ℤ) f V U hUV a

/-- The inverse affine comparison sends a sheaf differential to the Kähler differential. -/
@[simp]
theorem relativeDifferentialsSectionsEquiv_symm_relativeDifferential (f : X ⟶ S)
    (V : S.affineOpens) (U : X.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) (a : Γ(X, U)) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
    (f.relativeDifferentialsSectionsEquiv V U hUV).symm (f.relativeDifferential U.val a) =
      KaehlerDifferential.D Γ(S, V) Γ(X, U) a := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
  rw [← f.relativeDifferentialsSectionsEquiv_D V U hUV a, LinearEquiv.symm_apply_apply]

private theorem cotangentCokernel_π_app_d_appLE (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [S.Over (Spec (.of R))] (f : X ⟶ S)
    [f.IsOver (Spec (.of R))] (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (b : Γ(S, V)) :
    (cokernel.π (cotangentMap R f)).app U
      ((X.universalDerivation R).d (X := op U) (f.appLE V U hUV b)) = 0 := by
  have h := cokernel.condition (cotangentMap R f)
  let t := f.pullbackSectionsLE (S.relativeDifferentials R) V U hUV
    ((S.universalDerivation R).d (X := op V) b)
  have e := congr(($h).app U t)
  refine (congrArg ((cokernel.π (cotangentMap R f)).app U)
    (cotangentMap_app_pullbackSectionsLE_d R f V U hUV b).symm).trans ?_
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply] using e

/-- The relative differential vanishes on functions pulled back from the base. -/
@[simp]
theorem relativeDifferential_appLE (f : X ⟶ S) (V : S.Opens) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (b : Γ(S, V)) :
    f.relativeDifferential U (f.appLE V U hUV b) = 0 :=
  cotangentCokernel_π_app_d_appLE (ULift.{u} ℤ) f V U hUV b

private def cotangentCokernelDerivation (f : X ⟶ S) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [S.Over (Spec (.of R))] [f.IsOver (Spec (.of R))] :
    PresheafOfModulesOfCommRing.Derivation (cokernel (cotangentMap R f)).val f.c where
  d := ((X.universalDerivation R).postcomp (cokernel.π (cotangentMap R f)).val).d
  d_mul := ((X.universalDerivation R).postcomp (cokernel.π (cotangentMap R f)).val).d_mul
  d_map := ((X.universalDerivation R).postcomp (cokernel.π (cotangentMap R f)).val).d_map
  d_app {V} b := by
    rw [PresheafOfModulesOfCommRing.Derivation.postcomp_val_d_apply]
    have h := cotangentCokernel_π_app_d_appLE R f V.unop (f ⁻¹ᵁ V.unop) le_rfl b
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h

private theorem cotangentCokernelDerivation_d (f : X ⟶ S) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [S.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]
    (U : X.Opens) (a : Γ(X, U)) :
    (cotangentCokernelDerivation f R).d (X := op U) a =
      (cokernel.π (cotangentMap R f)).app U ((X.universalDerivation R).d (X := op U) a) := by
  dsimp only [cotangentCokernelDerivation]
  rw [PresheafOfModulesOfCommRing.Derivation.postcomp_val_d_apply]

/-- The universal relative derivation of the structure sheaf for a morphism of schemes. -/
def universalDerivation (f : X ⟶ S) :
    PresheafOfModulesOfCommRing.Derivation f.relativeDifferentials.val f.c :=
  cotangentCokernelDerivation f (ULift.{u} ℤ)

/-- The universal relative derivation sends a local function to its relative differential. -/
@[simp]
theorem universalDerivation_d (f : X ⟶ S) (U : X.Opens) (a : Γ(X, U)) :
    dsimp% only [CategoryTheory.ObjectProperty.ι_obj]
    (f.universalDerivation.d (X := op U) a = f.relativeDifferential U a) :=
  cotangentCokernelDerivation_d f (ULift.{u} ℤ) U a

/-- Relative differentiation commutes with restriction to a smaller open. -/
@[simp]
theorem relativeDifferential_restrict (f : X ⟶ S) {U V : X.Opens} (i : V ⟶ U)
    (a : Γ(X, U)) :
    f.relativeDifferential V (X.presheaf.map i.op a) =
      f.relativeDifferentials.presheaf.map i.op (f.relativeDifferential U a) := by
  refine (f.universalDerivation_d V _).symm.trans ?_
  exact (f.universalDerivation.d_map i.op a).trans
    (congrArg (f.relativeDifferentials.presheaf.map i.op) (f.universalDerivation_d U a))

/-- The relative differential is additive. -/
@[simp]
theorem relativeDifferential_add (f : X ⟶ S) (U : X.Opens) (a b : Γ(X, U)) :
    f.relativeDifferential U (a + b) = f.relativeDifferential U a +
      f.relativeDifferential U b := by
  exact (f.universalDerivation_d U (a + b)).symm.trans
    ((map_add (f.universalDerivation.d (X := op U)) a b).trans
      (congrArg₂ (· + ·) (f.universalDerivation_d U a) (f.universalDerivation_d U b)))

/-- The relative differential satisfies the Leibniz rule. -/
@[simp]
theorem relativeDifferential_mul (f : X ⟶ S) (U : X.Opens) (a b : Γ(X, U)) :
    f.relativeDifferential U (a * b) = a • f.relativeDifferential U b +
      b • f.relativeDifferential U a := by
  exact (f.universalDerivation_d U (a * b)).symm.trans
    ((f.universalDerivation.d_mul (X := op U) a b).trans
      (congrArg₂ (· + ·) (congrArg (a • ·) (f.universalDerivation_d U b))
        (congrArg (b • ·) (f.universalDerivation_d U a))))

/-- The relative differential of zero vanishes. -/
@[simp]
theorem relativeDifferential_zero (f : X ⟶ S) (U : X.Opens) :
    f.relativeDifferential U 0 = 0 :=
  (f.universalDerivation_d U 0).symm.trans (map_zero (f.universalDerivation.d (X := op U)))

/-- The relative differential of one vanishes. -/
@[simp]
theorem relativeDifferential_one (f : X ⟶ S) (U : X.Opens) :
    f.relativeDifferential U 1 = 0 :=
  (f.universalDerivation_d U 1).symm.trans (f.universalDerivation.d_one (op U))

/-- A morphism out of the sheaf of relative differentials is determined by its values on the
differentials of local functions. -/
@[ext]
theorem relativeDifferentials_hom_ext (f : X ⟶ S) {M : X.Modules}
    {φ ψ : f.relativeDifferentials ⟶ M}
    (h : ∀ (U : X.Opens) (a : Γ(X, U)),
      φ.app U (f.relativeDifferential U a) = ψ.app U (f.relativeDifferential U a)) : φ = ψ := by
  have : Epi (absoluteToRelative f) :=
    inferInstanceAs (Epi (cokernel.π (cotangentMap (ULift.{u} ℤ) f)))
  apply (cancel_epi (absoluteToRelative f)).mp
  apply X.relativeDifferentials_hom_ext (ULift.{u} ℤ)
  intro U a
  refine (Scheme.Modules.Hom.app_apply (absoluteToRelative f ≫ φ) U.unop _).symm.trans ?_
  refine Eq.trans ?_ (Scheme.Modules.Hom.app_apply (absoluteToRelative f ≫ ψ) U.unop _)
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  exact (ConcreteCategory.comp_apply _ _ _).trans
    ((h U.unop a).trans (ConcreteCategory.comp_apply _ _ _).symm)

private def absoluteDerivation {f : X ⟶ S} {M : X.Modules}
    (D : PresheafOfModulesOfCommRing.Derivation M.val f.c) : M.Derivation (ULift.{u} ℤ) where
  d := D.d
  d_mul := D.d_mul
  d_map := D.d_map
  d_app {U} a := by
    obtain ⟨n⟩ := a
    have h := map_intCast (((X.baseRingToStructurePresheaf (ULift.{u} ℤ)).app U).hom.comp
      ULift.ringEquiv.symm.toRingHom) n
    refine (congrArg (D.d (X := U)) h).trans ?_
    rw [← zsmul_one, map_zsmul, D.d_one, smul_zero]

private theorem cotangentMap_comp_of_derivation {f : X ⟶ S} {M : X.Modules}
    (D : PresheafOfModulesOfCommRing.Derivation M.val f.c) :
    cotangentMap (ULift.{u} ℤ) f ≫
      (X.relativeDifferentialsHomEquiv (ULift.{u} ℤ) M).symm (absoluteDerivation D) = 0 := by
  apply pullback_relativeDifferentials_hom_ext (R := ULift.{u} ℤ) (f := f)
  intro V b
  let φ := (X.relativeDifferentialsHomEquiv (ULift.{u} ℤ) M).symm (absoluteDerivation D)
  have he := X.relativeDifferentialsHomEquiv_symm_app_d (ULift.{u} ℤ)
    (absoluteDerivation D) (f ⁻¹ᵁ V) (f.app V b)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.zero_app, AddCommGrpCat.hom_zero, AddMonoidHom.zero_apply]
  exact (congrArg (φ.app (f ⁻¹ᵁ V))
    (cotangentMap_app_pullbackSections_d (ULift.{u} ℤ) f V b)).trans
    (he.trans (D.d_app (X := op V) b))

private def relativeDifferentialsDesc {f : X ⟶ S} {M : X.Modules}
    (D : PresheafOfModulesOfCommRing.Derivation M.val f.c) : f.relativeDifferentials ⟶ M :=
  cokernel.desc (cotangentMap (ULift.{u} ℤ) f)
    ((X.relativeDifferentialsHomEquiv (ULift.{u} ℤ) M).symm (absoluteDerivation D))
    (cotangentMap_comp_of_derivation D)

private theorem relativeDifferentialsDesc_app_d {f : X ⟶ S} {M : X.Modules}
    (D : PresheafOfModulesOfCommRing.Derivation M.val f.c) (U : X.Opens) (a : Γ(X, U)) :
    (relativeDifferentialsDesc D).app U (f.relativeDifferential U a) = D.d (X := op U) a := by
  have hπ := cokernel.π_desc (cotangentMap (ULift.{u} ℤ) f)
    ((X.relativeDifferentialsHomEquiv (ULift.{u} ℤ) M).symm (absoluteDerivation D))
    (cotangentMap_comp_of_derivation D)
  have he := congr(($hπ).app U ((X.universalDerivation (ULift.{u} ℤ)).d (X := op U) a))
  rw [Scheme.Modules.Hom.comp_app] at he
  have hd := X.relativeDifferentialsHomEquiv_symm_app_d (ULift.{u} ℤ)
    (absoluteDerivation D) U a
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans (he.trans hd)

/-- Morphisms from the relative differential sheaf to a module correspond to derivations over
the base with values in that module, by composition with the universal derivation. -/
def relativeDifferentialsHomEquiv (f : X ⟶ S) (M : X.Modules) :
    (f.relativeDifferentials ⟶ M) ≃ PresheafOfModulesOfCommRing.Derivation M.val f.c where
  toFun φ := f.universalDerivation.postcomp φ.val
  invFun := relativeDifferentialsDesc
  left_inv φ := f.relativeDifferentials_hom_ext fun U a ↦ by
    rw [relativeDifferentialsDesc_app_d,
      PresheafOfModulesOfCommRing.Derivation.postcomp_val_d_apply, universalDerivation_d]
  right_inv D := by
    ext U a
    rw [PresheafOfModulesOfCommRing.Derivation.postcomp_val_d_apply, universalDerivation_d,
      relativeDifferentialsDesc_app_d]

/-- The equivalence sends a morphism to its composition with the universal derivation. -/
@[simp]
theorem relativeDifferentialsHomEquiv_apply (f : X ⟶ S) {M : X.Modules}
    (φ : f.relativeDifferentials ⟶ M) :
    f.relativeDifferentialsHomEquiv M φ = f.universalDerivation.postcomp φ.val := (rfl)

/-- The morphism associated to a derivation sends the differential of a function to its value
under that derivation. -/
@[simp]
theorem relativeDifferentialsHomEquiv_symm_app_relativeDifferential (f : X ⟶ S) {M : X.Modules}
    (D : PresheafOfModulesOfCommRing.Derivation M.val f.c) (U : X.Opens) (a : Γ(X, U)) :
    ((f.relativeDifferentialsHomEquiv M).symm D).app U (f.relativeDifferential U a) =
      D.d (X := op U) a :=
  relativeDifferentialsDesc_app_d D U a

/-- Maps out of pulled-back relative differentials are determined by the pullbacks of
local differentials. -/
theorem pullback_relativeDifferentials_hom_ext (f : X ⟶ S) (g' : X' ⟶ X) {M : X'.Modules}
    {φ ψ : (Scheme.Modules.pullback g').obj f.relativeDifferentials ⟶ M}
    (h : ∀ (U : X.Opens) (a : Γ(X, U)),
      φ.app (g' ⁻¹ᵁ U) (g'.pullbackSections f.relativeDifferentials U
        (f.relativeDifferential U a)) =
      ψ.app (g' ⁻¹ᵁ U) (g'.pullbackSections f.relativeDifferentials U
        (f.relativeDifferential U a))) : φ = ψ := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g').homEquiv _ _).injective
  apply f.relativeDifferentials_hom_ext
  intro U a
  exact (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply g' φ U _).trans
    ((h U a).trans
      (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply g' ψ U _).symm)

section CotangentCokernelComparison

variable (f : X ⟶ S) (R : Type u) [CommRing R]
  [X.Over (Spec (.of R))] [S.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]

private def relativeDifferentialsToCotangentCokernel :
    f.relativeDifferentials ⟶ cokernel (cotangentMap R f) :=
  (f.relativeDifferentialsHomEquiv _).symm (cotangentCokernelDerivation f R)

private theorem relativeDifferentialsToCotangentCokernel_app_relativeDifferential
    (U : X.Opens) (a : Γ(X, U)) :
    (relativeDifferentialsToCotangentCokernel f R).app U (f.relativeDifferential U a) =
      (cokernel.π (cotangentMap R f)).app U ((X.universalDerivation R).d (X := op U) a) := by
  rw [relativeDifferentialsToCotangentCokernel,
    relativeDifferentialsHomEquiv_symm_app_relativeDifferential, cotangentCokernelDerivation_d]

private theorem bijective_relativeDifferentialsToCotangentCokernel_app
    (V : S.affineOpens) (U : X.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    Function.Bijective ((relativeDifferentialsToCotangentCokernel f R).app U.val) := by
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V.val U.val hUV).hom.toAlgebra
  let e := f.relativeDifferentialsSectionsEquiv V U hUV
  let e' := cotangentCokernelSectionsEquiv R f V U hUV
  let φ : Γ(f.relativeDifferentials, U.val) →ₗ[Γ(X, U)]
      Γ(cokernel (cotangentMap R f), U.val) :=
    ((Scheme.Modules.sectionsFunctor U.val).map (relativeDifferentialsToCotangentCokernel f R)).hom
  have he : φ.comp e.toLinearMap = e'.toLinearMap := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation Γ(S, V) Γ(X, U))
    intro a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    refine (congrArg φ (f.relativeDifferentialsSectionsEquiv_D V U hUV a)).trans ?_
    refine (Scheme.Modules.sectionsFunctor_map_hom_apply U.val
      (relativeDifferentialsToCotangentCokernel f R) _).trans ?_
    exact (relativeDifferentialsToCotangentCokernel_app_relativeDifferential f R U.val a).trans
      (cotangentCokernelSectionsEquiv_D R f V U hUV a).symm
  exact (Function.Bijective.of_comp_iff φ e.bijective).mp
    (he ▸ e'.bijective : Function.Bijective (φ.comp e.toLinearMap))

/-- Over any affine base ring for `f`, the cotangent cokernel is canonically the sheaf
`Ω_{X/S}`. This identifies the cokernel used by the ramification API with relative differentials.
-/
def cotangentCokernelIsoRelativeDifferentials :
    cokernel (cotangentMap R f) ≅ f.relativeDifferentials := by
  let I := Σ V : S.affineOpens, {U : X.affineOpens // U.val ≤ f ⁻¹ᵁ V.val}
  have hcover : ⨆ i : I, i.2.val.val = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
      (x := f x) (U := ⊤) trivial
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) hxV
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨⟨U, hU⟩, hUV⟩⟩, hxU⟩
  have := Scheme.Modules.Hom.isIso_of_bijective_app
    (relativeDifferentialsToCotangentCokernel f R) (fun i : I ↦ i.2.val.property) hcover
    (fun i ↦ bijective_relativeDifferentialsToCotangentCokernel_app f R i.1 i.2.val i.2.property)
  exact (asIso (relativeDifferentialsToCotangentCokernel f R)).symm

/-- The cotangent-cokernel comparison sends a projected differential over `R` to the relative
differential of the same function. -/
@[simp]
theorem cotangentCokernelIsoRelativeDifferentials_hom_app_π_d (U : X.Opens) (a : Γ(X, U)) :
    (f.cotangentCokernelIsoRelativeDifferentials R).hom.app U
      ((cokernel.π (cotangentMap R f)).app U ((X.universalDerivation R).d (X := op U) a)) =
      f.relativeDifferential U a := by
  let e := f.cotangentCokernelIsoRelativeDifferentials R
  have h : e.inv = relativeDifferentialsToCotangentCokernel f R := by
    simp only [e, cotangentCokernelIsoRelativeDifferentials, Iso.symm_inv, asIso_hom]
  rw [← relativeDifferentialsToCotangentCokernel_app_relativeDifferential, ← h]
  simpa only [Scheme.Modules.sectionsLinearEquiv_apply,
    Scheme.Modules.sectionsLinearEquiv_symm_apply] using
    (Scheme.Modules.sectionsLinearEquiv e U).apply_symm_apply (f.relativeDifferential U a)

/-- The inverse cotangent-cokernel comparison sends a relative differential to the projected
differential over `R`. -/
@[simp]
theorem cotangentCokernelIsoRelativeDifferentials_inv_app_relativeDifferential
    (U : X.Opens) (a : Γ(X, U)) :
    (f.cotangentCokernelIsoRelativeDifferentials R).inv.app U (f.relativeDifferential U a) =
      (cokernel.π (cotangentMap R f)).app U ((X.universalDerivation R).d (X := op U) a) := by
  simp only [cotangentCokernelIsoRelativeDifferentials, Iso.symm_inv, asIso_hom]
  exact relativeDifferentialsToCotangentCokernel_app_relativeDifferential f R U a

end CotangentCokernelComparison

section AffineBase

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

private def universalDerivationOverSpec :
    ((X ↘ Spec (.of R)).relativeDifferentials).Derivation R where
  d := (X ↘ Spec (.of R)).universalDerivation.d
  d_mul := (X ↘ Spec (.of R)).universalDerivation.d_mul
  d_map := (X ↘ Spec (.of R)).universalDerivation.d_map
  d_app {U} b := by
    have h := X.baseRingToStructurePresheaf_app_eq_appLE R U.unop
    rw [universalDerivation_d]
    exact (congrArg ((X ↘ Spec (.of R)).relativeDifferential U.unop)
      (congr($h b))).trans
      (relativeDifferential_appLE (X ↘ Spec (.of R)) ⊤ U.unop le_top
        ((Scheme.ΓSpecIso (.of R)).inv b))

private def relativeDifferentialsHomOverSpec :
    X.relativeDifferentials R ⟶ (X ↘ Spec (.of R)).relativeDifferentials :=
  (X.relativeDifferentialsHomEquiv R _).symm (universalDerivationOverSpec R X)

private theorem relativeDifferentialsHomOverSpec_app_d (U : X.Opens) (a : Γ(X, U)) :
    (relativeDifferentialsHomOverSpec R X).app U ((X.universalDerivation R).d (X := op U) a) =
      (X ↘ Spec (.of R)).relativeDifferential U a := by
  exact (X.relativeDifferentialsHomEquiv_symm_app_d R (universalDerivationOverSpec R X) U a).trans
    ((X ↘ Spec (.of R)).universalDerivation_d U a)

private theorem bijective_relativeDifferentialsHomOverSpec_app (U : X.affineOpens) :
    Function.Bijective ((relativeDifferentialsHomOverSpec R X).app U.val) := by
  let f := X ↘ Spec (.of R)
  let V : (Spec (.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let B := Γ(Spec (.of R), ⊤)
  let A := Γ(X, U)
  let : Algebra R A := ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
  let : Algebra R B := (Scheme.ΓSpecIso (.of R)).inv.hom.toAlgebra
  let : Algebra B A := (f.appLE ⊤ U.val le_top).hom.toAlgebra
  have : IsScalarTower R B A := .of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (X.baseRingToStructurePresheaf_app_eq_appLE R U.val))
  have hsurj : Function.Surjective (algebraMap R B) :=
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.surjective
  have : Algebra.FormallyUnramified R B := .of_surjective (Algebra.ofId R B) hsurj
  have hmap := KaehlerDifferential.map_bijective_of_formallyUnramified_base R B A
  let e := TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv R X U
  let e' := f.relativeDifferentialsSectionsEquiv V U le_top
  let φ : Γ(X.relativeDifferentials R, U.val) →ₗ[A] Γ(f.relativeDifferentials, U.val) :=
    ((Scheme.Modules.sectionsFunctor U.val).map (relativeDifferentialsHomOverSpec R X)).hom
  have he : φ.comp e.toLinearMap =
      e'.toLinearMap.comp (KaehlerDifferential.map R B A A) := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R A)
    intro a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, KaehlerDifferential.map_D]
    refine (congrArg φ
      (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D R X U a)).trans ?_
    refine (Scheme.Modules.sectionsFunctor_map_hom_apply U.val
      (relativeDifferentialsHomOverSpec R X) _).trans ?_
    exact (relativeDifferentialsHomOverSpec_app_d R X U.val a).trans
      (f.relativeDifferentialsSectionsEquiv_D V U le_top a).symm
  exact (Function.Bijective.of_comp_iff φ e.bijective).mp
    (he.symm ▸ e'.bijective.comp hmap :
      Function.Bijective (φ.comp e.toLinearMap))

/-- For a scheme over an affine base, its relative differentials agree with the sheaf of
differentials over the base ring. -/
def _root_.AlgebraicGeometry.Scheme.relativeDifferentialsIsoOverSpec :
    X.relativeDifferentials R ≅ (X ↘ Spec (.of R)).relativeDifferentials :=
  letI := Scheme.Modules.Hom.isIso_of_bijective_app (relativeDifferentialsHomOverSpec R X)
    (fun U : X.affineOpens ↦ U.property) (iSup_affineOpens_eq_top X)
    (bijective_relativeDifferentialsHomOverSpec_app R X)
  asIso (relativeDifferentialsHomOverSpec R X)

/-- The affine-base comparison preserves the differential of every local function. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.relativeDifferentialsIsoOverSpec_hom_app_d
    (U : X.Opens) (a : Γ(X, U)) :
    (Scheme.relativeDifferentialsIsoOverSpec R X).hom.app U
        ((X.universalDerivation R).d (X := op U) a) =
      (X ↘ Spec (.of R)).relativeDifferential U a :=
  relativeDifferentialsHomOverSpec_app_d R X U a

/-- The inverse affine-base comparison sends a relative differential to the differential
over the base ring. -/
@[simp]
theorem
    _root_.AlgebraicGeometry.Scheme.relativeDifferentialsIsoOverSpec_inv_app_relativeDifferential
    (U : X.Opens) (a : Γ(X, U)) :
    (Scheme.relativeDifferentialsIsoOverSpec R X).inv.app U
        ((X ↘ Spec (.of R)).relativeDifferential U a) =
      (X.universalDerivation R).d (X := op U) a := by
  let e := Scheme.relativeDifferentialsIsoOverSpec R X
  refine (congrArg (e.inv.app U)
    (Scheme.relativeDifferentialsIsoOverSpec_hom_app_d R X U a).symm).trans ?_
  refine (congrArg (e.inv.app U) (Scheme.Modules.sectionsLinearEquiv_apply e U _).symm).trans ?_
  exact (Scheme.Modules.sectionsLinearEquiv_symm_apply e U _).symm.trans
    ((Scheme.Modules.sectionsLinearEquiv e U).symm_apply_apply _)

end AffineBase

section CommSq

variable (g' : X' ⟶ X) {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S}
  (H : CommSq g' f' f g)

include H in
private theorem cotangentMap_comp_π_of_commSq :
    (Scheme.Modules.pullback g').map (cotangentMap (ULift.{u} ℤ) f) ≫
      cotangentMap (ULift.{u} ℤ) g' ≫ cokernel.π (cotangentMap (ULift.{u} ℤ) f') = 0 := by
  rw [← cancel_epi ((Scheme.Modules.pullbackComp g' f).inv.app
    (S.relativeDifferentials (ULift.{u} ℤ))), comp_zero, ← cotangentMap_comp_assoc,
    ← cotangentMap_congr_assoc (ULift.{u} ℤ) H.w, cotangentMap_comp_assoc]
  simp only [cokernel.condition, comp_zero]

/-- The canonical map `g'^* Ω_{X/S} ⟶ Ω_{X'/S'}` associated to a commutative square. -/
def relativeDifferentialsPullbackHom :
    (Scheme.Modules.pullback g').obj f.relativeDifferentials ⟶ f'.relativeDifferentials :=
  (PreservesCokernel.iso (Scheme.Modules.pullback g') (cotangentMap (ULift.{u} ℤ) f)).hom ≫
    cokernel.desc _ (cotangentMap (ULift.{u} ℤ) g' ≫ cokernel.π (cotangentMap (ULift.{u} ℤ) f'))
      (cotangentMap_comp_π_of_commSq g' H)

private theorem pullback_π_comp_relativeDifferentialsPullbackHom :
    (Scheme.Modules.pullback g').map (absoluteToRelative f) ≫
        relativeDifferentialsPullbackHom g' H =
      cotangentMap (ULift.{u} ℤ) g' ≫ absoluteToRelative f' := by
  -- Work in the cokernel presentation so that the preservation lemma can match the projection.
  change (Scheme.Modules.pullback g').map (cokernel.π (cotangentMap (ULift.{u} ℤ) f)) ≫
      (PreservesCokernel.iso (Scheme.Modules.pullback g') (cotangentMap (ULift.{u} ℤ) f)).hom ≫
        cokernel.desc _ _ (cotangentMap_comp_π_of_commSq g' H) = _
  rw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]
  rfl

/-- The map on relative differentials sends the pullback of a differential to the differential
of the pulled-back function, also after restricting to a smaller open. -/
@[simp]
theorem relativeDifferentialsPullbackHom_app_pullbackSectionsLE_relativeDifferential
    (U : X.Opens) (U' : X'.Opens) (hU : U' ≤ g' ⁻¹ᵁ U) (a : Γ(X, U)) :
    (relativeDifferentialsPullbackHom g' H).app U'
        (g'.pullbackSectionsLE f.relativeDifferentials U U' hU (f.relativeDifferential U a)) =
      f'.relativeDifferential U' (g'.appLE U U' hU a) := by
  let R := ULift.{u} ℤ
  let d := (X.universalDerivation R).d (X := op U) a
  have h := g'.pullbackSectionsLE_naturality (X.relativeDifferentials R) U U' hU
    (absoluteToRelative f) d
  refine (congrArg ((relativeDifferentialsPullbackHom g' H).app U') h.symm).trans ?_
  have hπ := congr($(pullback_π_comp_relativeDifferentialsPullbackHom g' H).app U'
    (g'.pullbackSectionsLE (X.relativeDifferentials R) U U' hU d))
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hπ
  refine hπ.trans ?_
  exact congrArg ((absoluteToRelative f').app U')
    (cotangentMap_app_pullbackSectionsLE_d R g' U U' hU a)

/-- On a full inverse image, the canonical map sends a pulled-back differential to the
differential of the pulled-back function. -/
@[simp]
theorem relativeDifferentialsPullbackHom_app_pullbackSections_relativeDifferential
    (U : X.Opens) (a : Γ(X, U)) :
    (relativeDifferentialsPullbackHom g' H).app (g' ⁻¹ᵁ U)
        (g'.pullbackSections f.relativeDifferentials U (f.relativeDifferential U a)) =
      f'.relativeDifferential (g' ⁻¹ᵁ U) (g'.app U a) := by
  simpa only [Scheme.Hom.appLE_eq_app, Scheme.Hom.pullbackSectionsLE_self] using
    relativeDifferentialsPullbackHom_app_pullbackSectionsLE_relativeDifferential
      g' H U (g' ⁻¹ᵁ U) le_rfl a

end CommSq

/-- Over affine bases, the comparison with ring-relative differentials intertwines the
canonical maps for a commutative square over the spectra of the base rings. -/
theorem relativeDifferentialsPullbackHom_comp_isoOverSpec
    {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [X.Over (Spec (.of R))] [X'.Over (Spec (.of R'))] (g' : X' ⟶ X)
    (H : CommSq g' (X' ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    (Scheme.Modules.pullback g').map (X.relativeDifferentialsIsoOverSpec R).hom ≫
        relativeDifferentialsPullbackHom g' H =
      TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackHom H ≫
        (X'.relativeDifferentialsIsoOverSpec R').hom := by
  apply TauCeti.AlgebraicGeometry.pullback_relativeDifferentials_hom_ext
  intro U a
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg ((relativeDifferentialsPullbackHom g' H).app (g' ⁻¹ᵁ U))
    (g'.pullbackSections_naturality (X.relativeDifferentials R) U
      (X.relativeDifferentialsIsoOverSpec R).hom _)).trans ?_
  simp only [Scheme.relativeDifferentialsIsoOverSpec_hom_app_d,
    relativeDifferentialsPullbackHom_app_pullbackSections_relativeDifferential,
    TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackHom_app_pullbackSections_d]

/-- Pullback along an identity square is the canonical identity comparison. -/
@[simp]
theorem relativeDifferentialsPullbackHom_id (f : X ⟶ S)
    (H : CommSq (𝟙 X) f f (𝟙 S)) :
    relativeDifferentialsPullbackHom (𝟙 X) H =
      (Scheme.Modules.pullbackId X).hom.app f.relativeDifferentials := by
  apply f.pullback_relativeDifferentials_hom_ext
  intro U a
  refine (relativeDifferentialsPullbackHom_app_pullbackSections_relativeDifferential
    (𝟙 X) H U a).trans ?_
  exact (congrArg (f.relativeDifferential U)
    (congr($(Scheme.Hom.id_app U) a))).trans
    (Scheme.Hom.pullbackSections_id f.relativeDifferentials U
      (f.relativeDifferential U a)).symm

/-- The map on relative differentials respects pasting of commutative squares, through the
canonical comparison between a composite pullback and the iterated pullback. -/
@[reassoc]
theorem relativeDifferentialsPullbackHom_comp {X'' S'' : Scheme.{u}}
    {f : X ⟶ S} {f' : X' ⟶ S'} {f'' : X'' ⟶ S''}
    (g' : X' ⟶ X) {g : S' ⟶ S} {h' : X'' ⟶ X'} {h : S'' ⟶ S'}
    (H : CommSq g' f' f g) (K : CommSq h' f'' f' h) :
    relativeDifferentialsPullbackHom (h' ≫ g') (K.horiz_comp H) =
      (Scheme.Modules.pullbackComp h' g').inv.app f.relativeDifferentials ≫
        (Scheme.Modules.pullback h').map (relativeDifferentialsPullbackHom g' H) ≫
          relativeDifferentialsPullbackHom h' K := by
  apply f.pullback_relativeDifferentials_hom_ext
  intro U a
  refine (relativeDifferentialsPullbackHom_app_pullbackSections_relativeDifferential
    (h' ≫ g') (K.horiz_comp H) U a).trans ?_
  refine Eq.trans ?_
    (Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections h' g'
      (relativeDifferentialsPullbackHom g' H) (relativeDifferentialsPullbackHom h' K) U _).symm
  refine Eq.trans ?_
    (congrArg (fun x ↦ (relativeDifferentialsPullbackHom h' K).app (h' ⁻¹ᵁ g' ⁻¹ᵁ U)
      (h'.pullbackSections _ (g' ⁻¹ᵁ U) x))
      (relativeDifferentialsPullbackHom_app_pullbackSections_relativeDifferential g' H U a)).symm
  have ha : (h' ≫ g').app U a = h'.app (g' ⁻¹ᵁ U) (g'.app U a) :=
    (congrArg (fun φ ↦ φ a) (Scheme.Hom.comp_app h' g' U)).trans
      (CommRingCat.comp_apply _ _ a)
  exact (congrArg (f''.relativeDifferential (h' ⁻¹ᵁ g' ⁻¹ᵁ U)) ha).trans
    (relativeDifferentialsPullbackHom_app_pullbackSections_relativeDifferential
      h' K (g' ⁻¹ᵁ U) (g'.app U a)).symm

section BaseChange

open TensorProduct

variable {g' : X' ⟶ X} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S}

private theorem bijective_relativeDifferentialsPullbackHom_app (H : IsPullback g' f' f g)
    (V : S.affineOpens) (U : X.affineOpens) (V' : S'.affineOpens)
    (hU : U.val ≤ f ⁻¹ᵁ V.val) (hV' : V'.val ≤ g ⁻¹ᵁ V.val)
    (hW : IsAffineOpen (g' ⁻¹ᵁ U.val ⊓ f' ⁻¹ᵁ V'.val)) :
    Function.Bijective ((relativeDifferentialsPullbackHom g' H.toCommSq).app
      (g' ⁻¹ᵁ U.val ⊓ f' ⁻¹ᵁ V'.val)) := by
  let W := g' ⁻¹ᵁ U.val ⊓ f' ⁻¹ᵁ V'.val
  let R := Γ(S, V)
  let R' := Γ(S', V')
  let A := Γ(X, U)
  let B := Γ(X', W)
  let : Algebra R A := (f.appLE V.val U.val hU).hom.toAlgebra
  let : Algebra R R' := (g.appLE V.val V'.val hV').hom.toAlgebra
  let : Algebra A B := (g'.appLE U.val W inf_le_left).hom.toAlgebra
  let : Algebra R' B := (f'.appLE V'.val W inf_le_right).hom.toAlgebra
  let : Algebra R B := ((f.appLE V.val U.val hU ≫ g'.appLE U.val W inf_le_left).hom).toAlgebra
  have hP := (isIso_pushoutSection_iff H hV' hU (UY := W) rfl).mp
    (isIso_pushoutSection_of_isAffineOpen H hV' hU rfl V.property V'.property U.property)
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  have : IsScalarTower R R' B := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hP.w)
  have : Algebra.IsPushout R R' A B := CommRingCat.isPushout_iff_isPushout.mp hP.flip
  let M := f.relativeDifferentials
  let N := (Scheme.Modules.pullback g').obj M
  let : Module A Γ(N, W) := Module.compHom _ (algebraMap A B)
  have : IsScalarTower A B Γ(N, W) := .of_algebraMap_smul fun _ _ ↦ rfl
  let ρ : Γ(M, U.val) →ₗ[A] Γ(N, W) :=
    { toFun := g'.pullbackSectionsLE M U.val W inf_le_left
      map_add' := map_add _
      map_smul' := (g'.pullbackSectionsLE M U.val W inf_le_left).map_smulₛₗ }
  have hρ := g'.isBaseChange_pullbackSectionsLE M U.property hW inf_le_left
    (fun _ ↦ rfl) ρ (fun _ ↦ rfl)
  let e := ((f.relativeDifferentialsSectionsEquiv V U hU).baseChange A B).trans hρ.equiv
  let e' := (KaehlerDifferential.tensorKaehlerEquiv R R' A B).trans
    (f'.relativeDifferentialsSectionsEquiv V' ⟨W, hW⟩ inf_le_right)
  let φ : Γ(N, W) →ₗ[B] Γ(f'.relativeDifferentials, W) :=
    ((Scheme.Modules.sectionsFunctor W).map
      (relativeDifferentialsPullbackHom g' H.toCommSq)).hom
  have he : φ.comp e.toLinearMap = e'.toLinearMap := by
    apply TauCeti.kaehlerBaseChange_linearMap_ext
    intro a
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, e', LinearEquiv.trans_apply,
      LinearEquiv.baseChange_tmul]
    refine (congrArg φ ((hρ.equiv_tmul 1 _).trans ((one_smul B _).trans
      (congrArg ρ (f.relativeDifferentialsSectionsEquiv_D V U hU a))))).trans ?_
    refine (Scheme.Modules.sectionsFunctor_map_hom_apply W
      (relativeDifferentialsPullbackHom g' H.toCommSq) _).trans ?_
    refine (relativeDifferentialsPullbackHom_app_pullbackSectionsLE_relativeDifferential
      g' H.toCommSq U.val W inf_le_left a).trans ?_
    refine ((f'.relativeDifferentialsSectionsEquiv_D V' ⟨W, hW⟩ inf_le_right
      (g'.appLE U.val W inf_le_left a)).symm).trans ?_
    exact (congrArg (f'.relativeDifferentialsSectionsEquiv V' ⟨W, hW⟩ inf_le_right)
      ((KaehlerDifferential.tensorKaehlerEquiv_tmul_D R R' A B 1 a).trans
        (one_smul B _))).symm
  exact (Function.Bijective.of_comp_iff φ e.bijective).mp
    (he ▸ e'.bijective : Function.Bijective (φ.comp e.toLinearMap))

variable (g') in
/-- The canonical map on relative differentials for a cartesian square is an isomorphism.
The base-change morphism is arbitrary. -/
theorem isIso_relativeDifferentialsPullbackHom (H : IsPullback g' f' f g) :
    IsIso (relativeDifferentialsPullbackHom g' H.toCommSq) := by
  let I := Σ V : S.affineOpens,
    {U : X.affineOpens // U.val ≤ f ⁻¹ᵁ V.val} × {V' : S'.affineOpens // V'.val ≤ g ⁻¹ᵁ V.val}
  let W (i : I) := g' ⁻¹ᵁ i.2.1.val.val ⊓ f' ⁻¹ᵁ i.2.2.val.val
  have hW (i : I) : IsAffineOpen (W i) :=
    .of_isIso (isPullback_resLE H i.2.2.property i.2.1.property (UY := W i) rfl).isoPullback.hom
  refine Scheme.Modules.Hom.isIso_of_bijective_app _ hW ?_ (fun i ↦ ?_)
  · refine top_unique fun x _ ↦ ?_
    obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
      (x := f (g' x)) (U := ⊤) trivial
    have hxV' : g (f' x) ∈ V :=
      (congrArg (fun k : X' ⟶ S ↦ k x) H.w).symm ▸ hxV
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (U := f ⁻¹ᵁ V) hxV
    obtain ⟨V', hV', hxV', hV'V⟩ := exists_isAffineOpen_mem_and_subset
      (U := g ⁻¹ᵁ V) hxV'
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨⟨U, hU⟩, hUV⟩, ⟨⟨V', hV'⟩, hV'V⟩⟩,
      TopologicalSpace.Opens.mem_inf.mpr ⟨hxU, hxV'⟩⟩
  · exact bijective_relativeDifferentialsPullbackHom_app H i.1 i.2.1.val i.2.2.val
      i.2.1.property i.2.2.property (hW i)

variable (g') in
/-- Canonical base change of the sheaf of relative differentials along a cartesian square. -/
def relativeDifferentialsBaseChangeIso (H : IsPullback g' f' f g) :
    (Scheme.Modules.pullback g').obj f.relativeDifferentials ≅ f'.relativeDifferentials :=
  let := isIso_relativeDifferentialsPullbackHom g' H
  asIso (relativeDifferentialsPullbackHom g' H.toCommSq)

variable (g') in
/-- The base-change isomorphism is given by the canonical map on relative differentials. -/
@[simp]
theorem relativeDifferentialsBaseChangeIso_hom (H : IsPullback g' f' f g) :
    (relativeDifferentialsBaseChangeIso g' H).hom =
      relativeDifferentialsPullbackHom g' H.toCommSq :=
  (rfl)

variable (g') in
/-- The inverse base-change comparison carries the differential of a pulled-back function
to the pullback of its differential, on any smaller open. -/
@[simp]
theorem relativeDifferentialsBaseChangeIso_inv_app_relativeDifferential_appLE
    (H : IsPullback g' f' f g) (U : X.Opens) (U' : X'.Opens)
    (hU : U' ≤ g' ⁻¹ᵁ U) (a : Γ(X, U)) :
    (relativeDifferentialsBaseChangeIso g' H).inv.app U'
        (f'.relativeDifferential U' (g'.appLE U U' hU a)) =
      g'.pullbackSectionsLE f.relativeDifferentials U U' hU (f.relativeDifferential U a) := by
  let e := relativeDifferentialsBaseChangeIso g' H
  have he := relativeDifferentialsPullbackHom_app_pullbackSectionsLE_relativeDifferential
    g' H.toCommSq U U' hU a
  rw [← relativeDifferentialsBaseChangeIso_hom g' H] at he
  refine (congrArg (e.inv.app U') he.symm).trans ?_
  simpa only [Scheme.Modules.sectionsLinearEquiv_apply,
    Scheme.Modules.sectionsLinearEquiv_symm_apply] using
    (Scheme.Modules.sectionsLinearEquiv e U').symm_apply_apply
      (g'.pullbackSectionsLE f.relativeDifferentials U U' hU (f.relativeDifferential U a))

variable (g') in
/-- On a full inverse image, the inverse base-change comparison preserves differentials. -/
@[simp]
theorem relativeDifferentialsBaseChangeIso_inv_app_relativeDifferential
    (H : IsPullback g' f' f g) (U : X.Opens) (a : Γ(X, U)) :
    (relativeDifferentialsBaseChangeIso g' H).inv.app (g' ⁻¹ᵁ U)
        (f'.relativeDifferential (g' ⁻¹ᵁ U) (g'.app U a)) =
      g'.pullbackSections f.relativeDifferentials U (f.relativeDifferential U a) := by
  simpa only [Scheme.Hom.appLE_eq_app, Scheme.Hom.pullbackSectionsLE_self] using
    relativeDifferentialsBaseChangeIso_inv_app_relativeDifferential_appLE g' H U (g' ⁻¹ᵁ U) le_rfl a

end BaseChange

section RestrictSource

variable (f : X ⟶ S) (j : X' ⟶ X) [IsOpenImmersion j]

/-- Restricting relative differentials to an open subscheme gives the relative differentials
of the restricted morphism over the same base. -/
def relativeDifferentialsRestrictSourceIso :
    f.relativeDifferentials.restrict j ≅ (j ≫ f).relativeDifferentials :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app f.relativeDifferentials ≪≫
    PreservesCokernel.iso (Scheme.Modules.pullback j) (cotangentMap (ULift.{u} ℤ) f) ≪≫
      cokernel.mapIso _ _
        ((Scheme.Modules.pullbackComp j f).app (S.relativeDifferentials (ULift.{u} ℤ)))
        (asIso (cotangentMap (ULift.{u} ℤ) j)) (by simp [cotangentMap_comp])

/-- The source-restriction comparison is the canonical map on relative differentials,
after identifying restriction with pullback. -/
theorem relativeDifferentialsRestrictSourceIso_hom :
    (f.relativeDifferentialsRestrictSourceIso j).hom =
      (Scheme.Modules.restrictFunctorIsoPullback j).hom.app f.relativeDifferentials ≫
        relativeDifferentialsPullbackHom j (⟨by simp⟩ : CommSq j (j ≫ f) f (𝟙 S)) := by
  apply (cancel_epi ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app
    f.relativeDifferentials)).mp
  simp only [relativeDifferentialsRestrictSourceIso, Iso.trans_hom, Iso.app_hom,
    Iso.inv_hom_id_app_assoc]
  have : Epi (absoluteToRelative f) :=
    inferInstanceAs (Epi (cokernel.π (cotangentMap (ULift.{u} ℤ) f)))
  apply (cancel_epi ((Scheme.Modules.pullback j).map (absoluteToRelative f))).mp
  rw [pullback_π_comp_relativeDifferentialsPullbackHom]
  dsimp only [relativeDifferentials, absoluteToRelative, Iso.trans_hom]
  rw [PreservesCokernel.π_iso_hom_assoc, cokernel.mapIso_hom]
  exact cokernel.π_desc _ _ _

/-- On an open of the source chart, the restriction comparison sends the restriction of a
local differential to the differential of the corresponding function on the chart. -/
@[simp]
theorem relativeDifferentialsRestrictSourceIso_hom_app_relativeDifferential
    (W : X'.Opens) (a : Γ(X, j ''ᵁ W)) :
    (f.relativeDifferentialsRestrictSourceIso j).hom.app W
        ((f.relativeDifferentials.restrictAppIso j W).inv
          (f.relativeDifferential (j ''ᵁ W) a)) =
      (j ≫ f).relativeDifferential W ((j.appIso W).hom a) := by
  simp only [relativeDifferentialsRestrictSourceIso_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply,
    Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv,
    relativeDifferentialsPullbackHom_app_pullbackSectionsLE_relativeDifferential,
    Scheme.Hom.appIso_hom']

/-- The inverse source-restriction comparison sends a differential on the chart to the
restriction of the differential of the corresponding function on its image. -/
@[simp]
theorem relativeDifferentialsRestrictSourceIso_inv_app_relativeDifferential
    (W : X'.Opens) (a : Γ(X', W)) :
    (f.relativeDifferentialsRestrictSourceIso j).inv.app W
        ((j ≫ f).relativeDifferential W a) =
      (f.relativeDifferentials.restrictAppIso j W).inv
        (f.relativeDifferential (j ''ᵁ W) ((j.appIso W).inv a)) := by
  have h := f.relativeDifferentialsRestrictSourceIso_hom_app_relativeDifferential j W
    ((j.appIso W).inv a)
  simp only [Iso.inv_hom_id_apply] at h
  let e := f.relativeDifferentialsRestrictSourceIso j
  refine (congrArg (e.inv.app W) h.symm).trans ?_
  simpa only [Scheme.Modules.sectionsLinearEquiv_apply,
    Scheme.Modules.sectionsLinearEquiv_symm_apply] using
    (Scheme.Modules.sectionsLinearEquiv e W).symm_apply_apply _

end RestrictSource

section RestrictPreimage

variable (f : X ⟶ S) (V : S.affineOpens)

/-- On the inverse image of an affine open `V` of the base, the relative differentials are the
differentials over `Γ(S, V)` with the induced structure morphism. -/
def relativeDifferentialsRestrictPreimageIso :
    f.relativeDifferentials.restrict (f ⁻¹ᵁ V.val).ι ≅
      @Scheme.relativeDifferentials Γ(S, V) _ _ (f.restrictPreimageOverSpec V) :=
  (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ V.val).ι).app f.relativeDifferentials ≪≫
    relativeDifferentialsBaseChangeIso (f ⁻¹ᵁ V.val).ι (isPullback_restrictPreimageOverSpec f V) ≪≫
      (@Scheme.relativeDifferentialsIsoOverSpec Γ(S, V) _ _ (f.restrictPreimageOverSpec V)).symm

/-- Restriction over an affine open of the base carries the differential of a local function
to the differential of its pullback to the inverse-image scheme. -/
@[simp]
theorem relativeDifferentialsRestrictPreimageIso_hom_app_relativeDifferential
    (W : (f ⁻¹ᵁ V.val).toScheme.Opens) (a : Γ(X, (f ⁻¹ᵁ V.val).ι ''ᵁ W)) :
    (f.relativeDifferentialsRestrictPreimageIso V).hom.app W
        ((f.relativeDifferentials.restrictAppIso (f ⁻¹ᵁ V.val).ι W).inv
          (f.relativeDifferential ((f ⁻¹ᵁ V.val).ι ''ᵁ W) a)) =
      (@Scheme.universalDerivation Γ(S, V) _ _ (f.restrictPreimageOverSpec V)).d
        (X := op W) (((f ⁻¹ᵁ V.val).ι.appIso W).hom a) := by
  let j := (f ⁻¹ᵁ V.val).ι
  let e := @Scheme.relativeDifferentialsIsoOverSpec Γ(S, V) _ _ (f.restrictPreimageOverSpec V)
  let b := (j.appIso W).hom a
  trans e.inv.app W ((CategoryTheory.over _ _ (f.restrictPreimageOverSpec V)).relativeDifferential
    W b)
  · simp only [relativeDifferentialsRestrictPreimageIso, Iso.trans_hom, Iso.app_hom,
      Scheme.Modules.Hom.comp_app, Iso.symm_hom, ConcreteCategory.comp_apply,
      Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv,
      relativeDifferentialsBaseChangeIso_hom,
      relativeDifferentialsPullbackHom_app_pullbackSectionsLE_relativeDifferential,
      e, b, j, Scheme.Hom.appIso_hom']
  · exact @Scheme.relativeDifferentialsIsoOverSpec_inv_app_relativeDifferential Γ(S, V) _ _
      (f.restrictPreimageOverSpec V) W b

/-- The inverse comparison sends a differential to the restriction of the differential of the
corresponding function on the image open. -/
@[simp]
theorem relativeDifferentialsRestrictPreimageIso_inv_app_d
    (W : (f ⁻¹ᵁ V.val).toScheme.Opens) (a : Γ((f ⁻¹ᵁ V.val).toScheme, W)) :
    (f.relativeDifferentialsRestrictPreimageIso V).inv.app W
        ((@Scheme.universalDerivation Γ(S, V) _ _ (f.restrictPreimageOverSpec V)).d (X := op W) a) =
      (f.relativeDifferentials.restrictAppIso (f ⁻¹ᵁ V.val).ι W).inv
        (f.relativeDifferential ((f ⁻¹ᵁ V.val).ι ''ᵁ W) (((f ⁻¹ᵁ V.val).ι.appIso W).inv a)) := by
  have h := f.relativeDifferentialsRestrictPreimageIso_hom_app_relativeDifferential V W
    (((f ⁻¹ᵁ V.val).ι.appIso W).inv a)
  simp only [Iso.inv_hom_id_apply] at h
  let e := f.relativeDifferentialsRestrictPreimageIso V
  refine (congrArg (e.inv.app W) h.symm).trans ?_
  simpa only [Scheme.Modules.sectionsLinearEquiv_apply,
    Scheme.Modules.sectionsLinearEquiv_symm_apply] using
    (Scheme.Modules.sectionsLinearEquiv e W).symm_apply_apply _

end RestrictPreimage

/-- Relative differentials of a morphism locally of finite type are of finite type. -/
instance isFiniteType_relativeDifferentials (f : X ⟶ S) [LocallyOfFiniteType f] :
    f.relativeDifferentials.IsFiniteType := by
  refine isFiniteType_of_isFiniteType_restrict _ (fun V : S.affineOpens ↦ f ⁻¹ᵁ V.val)
    (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) fun V ↦ ?_
  let U := f ⁻¹ᵁ V.val
  let : U.toScheme.Over (Spec (.of Γ(S, V))) := f.restrictPreimageOverSpec V
  have : LocallyOfFiniteType (U.toScheme ↘ Spec (.of Γ(S, V))) := by
    rw [restrictPreimageOverSpec_over]
    infer_instance
  have : (U.toScheme.relativeDifferentials Γ(S, V)).IsFiniteType :=
    Scheme.Modules.isFiniteType_of_finite_sections _ fun W hW ↦
      finite_relativeDifferentials_sections Γ(S, V) U.toScheme ⟨W, hW⟩
  exact SheafOfModules.IsFiniteType.of_iso (R := U.toScheme.ringCatSheaf)
    (f.relativeDifferentialsRestrictPreimageIso V).symm

/-- Relative differentials of a morphism locally of finite presentation are finitely presented. -/
instance isFinitePresentation_relativeDifferentials (f : X ⟶ S) [LocallyOfFinitePresentation f] :
    f.relativeDifferentials.IsFinitePresentation := by
  refine Scheme.Modules.isFinitePresentation_of_isFinitePresentation_restrict _
    (fun V : S.affineOpens ↦ f ⁻¹ᵁ V.val)
    (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) fun V ↦ ?_
  let U := f ⁻¹ᵁ V.val
  let : U.toScheme.Over (Spec (.of Γ(S, V))) := f.restrictPreimageOverSpec V
  have : LocallyOfFinitePresentation (U.toScheme ↘ Spec (.of Γ(S, V))) := by
    rw [restrictPreimageOverSpec_over]
    infer_instance
  exact (SheafOfModules.isFinitePresentation U.toScheme.ringCatSheaf).prop_of_iso
    (f.relativeDifferentialsRestrictPreimageIso V).symm inferInstance

end AlgebraicGeometry.Scheme.Hom

end
