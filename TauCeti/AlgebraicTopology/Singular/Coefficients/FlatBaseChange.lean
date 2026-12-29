/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Module.Torsion.Localization
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Coefficients
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible

/-!
# Flat base change in singular homology

Let `S` be a flat `R`-algebra. Extension of scalars `M ↦ S ⊗[R] M` is then an exact functor
from `R`-modules to `S`-modules which preserves coproducts, so it commutes with singular homology:

`S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)`

(`TauCeti.singularHomologyTensorIso`). This is the universal coefficient theorem for flat
coefficients, where the `Tor` term vanishes. It is the simplicial comparison
`SSet.homologyExtendScalarsIso` applied to the singular simplicial set. The exactness of
`S ⊗[R] -` is the instance `ModuleCat.preservesFiniteLimits_extendScalars_algebraMap`.

The main example is a localization `S = M⁻¹R` of `R` at a submonoid `M`, for instance
`ℚ = (ℤ ∖ 0)⁻¹ℤ` or `ℤ[1/d]`. Since `M⁻¹R ⊗[R] N` vanishes exactly when every element of `N` is
killed by an element of `M`, the homology with coefficients in `M⁻¹R` vanishes in a degree exactly
when the homology with coefficients in `R` is `M`-torsion there
(`TauCeti.isTorsion'_singularChains_homology_iff`). For `R = ℤ` and `S = ℚ`: the rational homology
of a space vanishes in a degree exactly when its integral homology is a torsion group there
(`TauCeti.isAddTorsion_singularChains_homology_iff`).

## Main declarations

* `TauCeti.singularHomologyTensorIso`: `S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)` for a flat `R`-algebra `S`,
  natural in `X` (`TauCeti.singularHomologyTensorIso_hom_naturality`), with components given by
  `TauCeti.singularHomologyTensorIso_hom`.
* `TauCeti.isTorsion'_singularChains_homology_iff`: `Hₙ(X; R)` is `M`-torsion exactly when
  `Hₙ(X; M⁻¹R)` vanishes; `TauCeti.isTorsion'_singularChains_int_homology_iff` is the case
  `R = ℤ`.
* A path-connected space whose reduced integral homology is `S`-torsion up to degree `N` has the
  `S⁻¹ℤ`-homology of a point up to degree `N`:
  `isIso_singularHomologyMap_isTerminalPUnit_from_of_forall_isTorsion'_reducedSingularHomology`.
* `TauCeti.isAddTorsion_singularChains_homology_iff`: `Hₙ(X; ℤ)` is a torsion group exactly when
  `Hₙ(X; ℚ)` vanishes.
* `TauCeti.bijective_singularHomologyMap_baseChange_iff_isIso`,
  `TauCeti.isIso_singularHomologyMap_localization_iff`: characterization of when a continuous map
  induces an isomorphism on homology with localized coefficients.
* `TauCeti.isIso_singularHomologyMap_iff_of_faithfullyFlat`: isomorphisms on homology are detected
  after a faithfully flat change of coefficients, such as a field extension.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TensorProduct

universe u

namespace TauCeti

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- **Flat base change in singular homology.** For a flat `R`-algebra `S`, singular homology with
coefficients in `S` is the extension of scalars of singular homology with coefficients in `R`:
`S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)`, as `S`-modules. It is the simplicial comparison
`SSet.homologyExtendScalarsIso` for the singular simplicial set of `X`. -/
def singularHomologyTensorIso [Module.Flat R S] (X : TopCat.{u}) (n : ℕ) :
    ModuleCat.of S (S ⊗[R] ((singularChains R).obj X).homology n) ≅
      ((singularChains S).obj X).homology n :=
  (ModuleCat.extendScalarsAlgebraMapIso _).symm ≪≫
    -- The simplicial comparison takes its `R`-coefficients in `ULift R`.
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).mapIso
      (HomologicalComplex.homologyMapIso (((SSet.chainComplexFunctor (ModuleCat.{u} R)).flip.obj
        (TopCat.toSSet.obj X)).mapIso ULift.moduleEquiv.toModuleIso) n).symm ≪≫
    (TopCat.toSSet.obj X).homologyExtendScalarsIso (algebraMap R S) n

/-- The identification `S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)` identifies `S ⊗[R] Hₙ(X; R)` with the
extension of scalars of `Hₙ(X; R)`, changes the coefficients `R` into `ULift R`, and then applies
the simplicial comparison `SSet.homologyExtendScalarsIso`. -/
theorem singularHomologyTensorIso_hom [Module.Flat R S] (X : TopCat.{u}) (n : ℕ) :
    (singularHomologyTensorIso R S X n).hom =
      (ModuleCat.extendScalarsAlgebraMapIso _).inv ≫
        (ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).map
          (HomologicalComplex.homologyMap (((SSet.chainComplexFunctor (ModuleCat.{u} R)).flip.obj
            (TopCat.toSSet.obj X)).map ULift.moduleEquiv.toModuleIso.inv) n) ≫
        ((TopCat.toSSet.obj X).homologyExtendScalarsIso (algebraMap R S) n).hom :=
  (rfl)

/-- The identification `S ⊗[R] Hₙ(X; R) ≅ Hₙ(X; S)` is natural in the space `X`. -/
@[reassoc]
theorem singularHomologyTensorIso_hom_naturality [Module.Flat R S] {X Y : TopCat.{u}} (f : X ⟶ Y)
    (n : ℕ) :
    ModuleCat.ofHom ((HomologicalComplex.homologyMap ((singularChains R).map f) n).hom.baseChange
        S) ≫ (singularHomologyTensorIso R S Y n).hom =
      (singularHomologyTensorIso R S X n).hom ≫
        HomologicalComplex.homologyMap ((singularChains S).map f) n := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  -- Changing the coefficients `R` into `ULift R` is natural in the space.
  let e : ModuleCat.of R (ULift.{u} R) ≅ ModuleCat.of R R := ULift.moduleEquiv.toModuleIso
  have h := congrArg (fun g ↦ F.map (HomologicalComplex.homologyMap g n))
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map e.inv).naturality (TopCat.toSSet.map f))
  simp only [HomologicalComplex.homologyMap_comp, F.map_comp] at h
  rw [singularHomologyTensorIso_hom, singularHomologyTensorIso_hom]
  -- The three squares name the same objects in different unfolded forms, so `rw` cannot match
  -- them in the goal, and they are chained explicitly.
  exact (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality_assoc _ _).trans <|
    congrArg (_ ≫ ·) <| ((reassoc_of% h) _).trans <|
      congrArg (_ ≫ ·) (SSet.homologyExtendScalarsIso_hom_naturality _ (algebraMap R S) n)

/-- For a flat `R`-algebra `S`, the homology with coefficients in `S` vanishes exactly when the
extension of scalars of the homology with coefficients in `R` does. -/
theorem subsingleton_singularChains_homology_iff_tensorProduct [Module.Flat R S]
    (X : TopCat.{u}) (n : ℕ) :
    Subsingleton (((singularChains S).obj X).homology n) ↔
      Subsingleton (S ⊗[R] ((singularChains R).obj X).homology n) :=
  (singularHomologyTensorIso R S X n).toLinearEquiv.toEquiv.subsingleton_congr.symm

/-- **Homology with localized coefficients detects torsion.** For a localization `S` of `R` at a
submonoid `M`, the singular homology `Hₙ(X; R)` is `M`-torsion, every class being killed by an
element of `M`, exactly when `Hₙ(X; S)` vanishes. -/
theorem isTorsion'_singularChains_homology_iff (M : Submonoid R) [IsLocalization M S]
    (X : TopCat.{u}) (n : ℕ) :
    Module.IsTorsion' (((singularChains R).obj X).homology n) M ↔
      Subsingleton (((singularChains S).obj X).homology n) := by
  have := IsLocalization.flat S M
  rw [subsingleton_singularChains_homology_iff_tensorProduct R S]
  exact M.isTorsion'_iff_subsingleton_tensorProduct S

/-- The case `R = ℤ` of `TauCeti.isTorsion'_singularChains_homology_iff`, for the canonical action
of `ℤ` on the abelian group `Hₙ(X; ℤ)`: for a localization `k` of `ℤ` at a submonoid `S`, every
class of `Hₙ(X; ℤ)` is killed by an element of `S` exactly when `Hₙ(X; k)` vanishes. -/
theorem isTorsion'_singularChains_int_homology_iff (S : Submonoid ℤ) (k : Type) [CommRing k]
    [Algebra ℤ k] [IsLocalization S k] (X : TopCat.{0}) (n : ℕ) :
    Module.IsTorsion' (((singularChains ℤ).obj X).homology n) S ↔
      Subsingleton (((singularChains k).obj X).homology n) := by
  rw [← isTorsion'_singularChains_homology_iff ℤ k S X n]
  -- An element of `S` acts through its value in `ℤ`, and the scalar action of `ℤ` from
  -- `ModuleCat ℤ` is the canonical action of the abelian group.
  refine ⟨fun h x ↦ (@h x).imp fun _ ha ↦ ?_, fun h x ↦ (@h x).imp fun _ ha ↦ ?_⟩
  · simp only [Submonoid.smul_def] at ha ⊢
    exact (int_smul_eq_zsmul _ _ _).trans ha
  · simp only [Submonoid.smul_def] at ha ⊢
    exact (int_smul_eq_zsmul _ _ _).symm.trans ha

/-- If a path-connected space `W` has `S`-torsion reduced integral singular homology up to degree
`N`, then the map to a point induces an isomorphism on `H_q(-; A)` for all `q ≤ N`, for every
localization `A` of `ℤ` at `S`. -/
theorem isIso_singularHomologyMap_isTerminalPUnit_from_of_forall_isTorsion'_reducedSingularHomology
    (S : Submonoid ℤ) (A : Type) [CommRing A] [Algebra ℤ A] [IsLocalization S A]
    (W : TopCat.{0}) [PathConnectedSpace W] (N : ℕ)
    (hW : ∀ q ≤ N, Module.IsTorsion'
      ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) q).obj W) S)
    {q : ℕ} (hq : q ≤ N) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} A) q).obj (ModuleCat.of A A)).map
      (TopCat.isTerminalPUnit.from W)) := by
  cases q with
  | zero =>
    -- In degree `0`, path-connectedness identifies `H₀(W; A)` with `A ≅ H₀(*; A)`.
    exact isIso_singularHomologyMap_zero_of_pathConnectedSpace (ModuleCat.of A A)
      (TopCat.isTerminalPUnit.from W)
  | succ r =>
    -- In positive degrees, reduced and ordinary homology agree, so flat base change turns
    -- `S`-torsion in `H~_{r + 1}(W; ℤ)` into vanishing of `H_{r + 1}(W; A)`.
    have hsub : Subsingleton (((singularChains A).obj W).homology (r + 1)) :=
      (isTorsion'_singularChains_int_homology_iff S A W (r + 1)).1 <|
        ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) r).app
          W).symm.toLinearEquiv.toAddEquiv.isTorsion'_iff.2 (hW (r + 1) hq)
    exact (isIso_singularHomologyMap_isTerminalPUnit_from_succ_iff
      (ModuleCat.of A A) W r).2 hsub

/-- **Rational homology detects torsion in integral homology.** The integral singular homology
`Hₙ(X; ℤ)` of a space in the lowest universe is a torsion group exactly when its rational homology
`Hₙ(X; ℚ)` vanishes. -/
theorem isAddTorsion_singularChains_homology_iff (X : TopCat.{0}) (n : ℕ) :
    IsAddTorsion (((singularChains ℤ).obj X).homology n) ↔
      Subsingleton (((singularChains ℚ).obj X).homology n) :=
  isAddTorsion_iff_isTorsion_int.trans
    (isTorsion'_singularChains_int_homology_iff (nonZeroDivisors ℤ) ℚ X n)

/-- The base-changed homology map `Hₙ(f; R).baseChange S` is bijective if and only if `Hₙ(f; S)`
is an isomorphism. -/
theorem bijective_singularHomologyMap_baseChange_iff_isIso [Module.Flat R S] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    Function.Bijective
        ((HomologicalComplex.homologyMap ((singularChains R).map f) n).hom.baseChange S) ↔
      IsIso (HomologicalComplex.homologyMap ((singularChains S).map f) n) := by
  let g := (HomologicalComplex.homologyMap ((singularChains R).map f) n).hom.baseChange S
  refine (ConcreteCategory.isIso_iff_bijective (ModuleCat.ofHom g)).symm.trans ?_
  rw [← isIso_comp_right_iff _ (singularHomologyTensorIso R S Y n).hom,
    singularHomologyTensorIso_hom_naturality, isIso_comp_left_iff]

/-- **Faithfully flat base change detects isomorphisms on homology.** For a faithfully flat
`R`-algebra `S`, for instance a field extension, a continuous map induces an isomorphism on
`Hₙ(-; S)` if and only if it induces one on `Hₙ(-; R)`. -/
theorem isIso_singularHomologyMap_iff_of_faithfullyFlat [Module.FaithfullyFlat R S]
    {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap ((singularChains S).map f) n) ↔
      IsIso (HomologicalComplex.homologyMap ((singularChains R).map f) n) :=
  (bijective_singularHomologyMap_baseChange_iff_isIso R S f n).symm.trans <|
    (LinearMap.baseChange_bijective_iff R _).trans (ConcreteCategory.isIso_iff_bijective _).symm

/-- A continuous map `f : X ⟶ Y` induces an isomorphism on `Hₙ(-; A)`, for a localization `A` of
`R` at `M`, if and only if the kernel and cokernel of `Hₙ(f; R)` are `M`-torsion. -/
theorem isIso_singularHomologyMap_localization_iff {R : Type u} [CommRing R] (M : Submonoid R)
    (A : Type u) [CommRing A] [Algebra R A] [IsLocalization M A] {X Y : TopCat.{u}} (f : X ⟶ Y)
    (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap ((singularChains A).map f) n) ↔
      Module.IsTorsion'
          (LinearMap.ker (HomologicalComplex.homologyMap ((singularChains R).map f) n).hom) M ∧
        Module.IsTorsion'
          ((((singularChains R).obj Y).homology n) ⧸
            LinearMap.range (HomologicalComplex.homologyMap ((singularChains R).map f) n).hom)
          M := by
  have := IsLocalization.flat A M
  rw [← bijective_singularHomologyMap_baseChange_iff_isIso R A f n, Function.Bijective,
    LinearMap.baseChange_injective_iff_isTorsion'_ker _ M A,
    LinearMap.baseChange_surjective_iff_isTorsion'_coker _ M A]

end TauCeti
