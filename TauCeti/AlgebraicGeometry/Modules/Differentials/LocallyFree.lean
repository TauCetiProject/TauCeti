/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Finite local freeness of smooth relative differentials

For a smooth morphism of schemes, its sheaf of relative differentials is finite locally free.
On compatible affine charts the sheaf is associated with the Kähler module, which is finite
projective for a smooth algebra; the open-cover criterion then gives finite local freeness.
The affine-base version follows by `Scheme.relativeDifferentialsOverSpecIso`.

This produces the cotangent bundle of a smooth scheme without any Noetherian or field
hypothesis, packaged as the finite locally free sheaves `Scheme.Hom.relativeDifferentialsBundle`,
for a smooth morphism, and `FiniteLocallyFreeSheaf.relativeDifferentials`, over `Spec R`. Their
rank, and the invertibility of the sheaf `Ω_{X/R}` over `Spec R` in relative dimension one, are in
`TauCeti.AlgebraicGeometry.Modules.Differentials.Rank`.

## References

* The Stacks Project, *Morphisms of Schemes*, Lemma 29.34.12 (Tag 02G1).
* R. Hartshorne, *Algebraic Geometry*, Section II.8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- Relative differentials of a smooth morphism of schemes are finite locally free. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isFiniteLocallyFree_relativeDifferentials
    {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    Scheme.Modules.isFiniteLocallyFree X f.relativeDifferentials := by
  choose U hU V hV hx e hsm using Smooth.exists_isStandardSmooth f
  let 𝒰 := (Scheme.AffineOpenCover.ofIsOpenCover V
    (top_le_iff.mp fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩) hV).openCover
  refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰
    f.relativeDifferentials).mpr fun (x : X) ↦ ?_
  let φ := f.appLE (U x) (V x) (e x)
  let : Algebra Γ(S, U x) Γ(X, V x) := φ.hom.toAlgebra
  have : Algebra.IsStandardSmooth Γ(S, U x) Γ(X, V x) := hsm x
  let T := ((Scheme.Modules.restrictFunctorIsoPullback (hV x).fromSpec).app
    f.relativeDifferentials).symm ≪≫ f.relativeDifferentialsRestrictFromSpecIso (hU x) (hV x) (e x)
  refine (Scheme.Modules.isFiniteLocallyFree (Spec Γ(X, V x))).prop_of_iso T.symm ?_
  -- The affine chart uses the same algebra structure as the smooth Kähler module.
  unfold CommRingCat.KaehlerDifferential
  exact TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde (R := Γ(X, V x))
    (ModuleCat.of Γ(X, V x) Ω[Γ(X, V x)⁄Γ(S, U x)])

/-- The sheaf of relative differentials of a smooth morphism is locally free. -/
instance _root_.AlgebraicGeometry.Scheme.Hom.isLocallyFree_relativeDifferentials
    {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] : f.relativeDifferentials.IsLocallyFree :=
  f.isFiniteLocallyFree_relativeDifferentials.1

/-- The sheaf of relative differentials `Ω_{X/S}` of a smooth morphism `f : X ⟶ S`, as a finite
locally free sheaf. -/
def _root_.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsBundle
    {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] : FiniteLocallyFreeSheaf X :=
  ⟨f.relativeDifferentials, f.isFiniteLocallyFree_relativeDifferentials⟩

/-- The underlying sheaf of `f.relativeDifferentialsBundle` is `Ω_{X/S}`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsBundle_obj
    {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] :
    f.relativeDifferentialsBundle.obj = f.relativeDifferentials :=
  (rfl)

variable (R : Type u) [CommRing R]

/-- The differential sheaf of the spectrum of a smooth algebra is finite locally free. -/
theorem isFiniteLocallyFree_relativeDifferentials_spec (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] :
    Scheme.Modules.isFiniteLocallyFree (Spec (.of A)) ((Spec (.of A)).relativeDifferentials R) := by
  have h := isFiniteLocallyFree_tilde (R := .of A) (ModuleCat.of A Ω[A⁄R])
  exact (Scheme.Modules.isFiniteLocallyFree (Spec (.of A))).prop_of_iso
    (relativeDifferentialsSpecIso R (.of A)).symm h

variable (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- Relative differentials of a scheme smooth over `Spec R` are finite locally free. -/
theorem isFiniteLocallyFree_relativeDifferentials [Smooth (X ↘ Spec (.of R))] :
    Scheme.Modules.isFiniteLocallyFree X (X.relativeDifferentials R) :=
  (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso (X.relativeDifferentialsOverSpecIso R)
    ((X ↘ Spec (.of R)).isFiniteLocallyFree_relativeDifferentials)

/-- The sheaf of relative differentials of a smooth scheme is locally free. -/
instance isLocallyFree_relativeDifferentials [Smooth (X ↘ Spec (.of R))] :
    (X.relativeDifferentials R).IsLocallyFree :=
  (isFiniteLocallyFree_relativeDifferentials R X).1

/-- The sheaf of relative differentials of a scheme smooth over `Spec R`, as a finite locally
free sheaf. -/
def FiniteLocallyFreeSheaf.relativeDifferentials [Smooth (X ↘ Spec (.of R))] :
    FiniteLocallyFreeSheaf X :=
  ⟨X.relativeDifferentials R, isFiniteLocallyFree_relativeDifferentials R X⟩

/-- The underlying sheaf of `FiniteLocallyFreeSheaf.relativeDifferentials R X` is `Ω_{X/R}`. -/
@[simp]
lemma FiniteLocallyFreeSheaf.relativeDifferentials_obj [Smooth (X ↘ Spec (.of R))] :
    (FiniteLocallyFreeSheaf.relativeDifferentials R X).obj = X.relativeDifferentials R :=
  (rfl)

end

end TauCeti.AlgebraicGeometry
