/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Embedding
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Ample invertible sheaves on projective schemes

An embedding into projective space gives an ample invertible sheaf by pulling back
the first twisting sheaf. Conversely, a proper scheme over a commutative ring with an
ample line-bundle class is projective over that ring, and a proper morphism to a projective
scheme with a relatively ample line-bundle class has projective source. In particular a finite
scheme over a commutative ring is projective, as every line bundle on an affine scheme is ample;
the base `Spec R` itself is an example (`AlgebraicGeometry.Scheme.isProjectiveOver_Spec`).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IsProjectiveOver

universe u

/-- A scheme projective over a commutative ring has an ample invertible sheaf. -/
theorem exists_isAmple (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ L : InvertibleSheaf X, (LineBundleClass.mk L).IsAmple := by
  obtain ⟨V, _, _, _, f, hf, _⟩ := exists_isClosedImmersion (R := R) (X := X)
  let L : InvertibleSheaf _ :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) 1, inferInstance⟩
  refine ⟨(InvertibleSheaf.pullback f).obj L, ?_⟩
  rw [← LineBundleClass.pullback_mk]
  exact (TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R V Nat.one_pos).pullback f

/-- A proper scheme over a commutative ring that carries an ample line bundle is projective
over that ring. -/
theorem of_isAmple (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] {a : LineBundleClass X} (ha : a.IsAmple) :
    X.IsProjectiveOver R := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨D, -, ht⟩ := L.exists_common_power_nonvanishing_cover ha
  choose t hxt hta using ht
  exact (L.objTensorPow D).isProjectiveOver_of_isAffineOpen t hta
    (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxt x⟩)

/-- **A finite scheme is projective**: a scheme finite over `Spec R` is projective over `R`. -/
theorem of_isFinite (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsFinite (X ↘ Spec (.of R))] : X.IsProjectiveOver R :=
  have : IsAffine X := isAffine_of_isAffineHom (X ↘ Spec (.of R))
  of_isAmple R (LineBundleClass.isAmple_of_isAffine 1)

/-- `Spec R` is projective over `R`. -/
instance _root_.AlgebraicGeometry.Scheme.isProjectiveOver_Spec (R : Type u) [CommRing R] :
    (Spec (.of R)).IsProjectiveOver R :=
  have : IsFinite (Spec (.of R) ↘ Spec (.of R)) := by
    rw [specOverSpec_over, Spec.map_algebraMap_self]
    infer_instance
  of_isFinite R

/-- A proper morphism to a projective scheme over a commutative ring with a relatively ample
line-bundle class has projective source over that ring. -/
theorem of_isRelativelyAmple (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Y.IsProjectiveOver R]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] [IsProper f] {a : LineBundleClass X}
    (ha : a.IsRelativelyAmple f) : X.IsProjectiveOver R := by
  have : IsProper (X ↘ Spec (.of R)) := by
    rw [← HomIsOver.comp_over (f := f) (S := Spec (.of R))]
    infer_instance
  obtain ⟨L, hL⟩ := exists_isAmple R Y
  obtain ⟨_, hn⟩ := (ha.eventually_isAmple_mul_pullback_pow hL).exists
  exact of_isAmple R hn

end AlgebraicGeometry.Scheme.IsProjectiveOver
