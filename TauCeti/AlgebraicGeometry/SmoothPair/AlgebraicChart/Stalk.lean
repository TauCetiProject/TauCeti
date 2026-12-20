/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Basic
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Existence

/-!
# Algebraic normal crossings charts from stalk equations

A product of parameters whose differentials are linearly independent at the point gives an
algebraic chart on an affine neighbourhood of that point.
-/

public section

open CategoryTheory Opposite TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [Smooth (X ↘ Spec (.of k))]

theorem exists_algebraicChart_of_exists_stalkIdeal_eq_span_prod
    {D : X.IdealSheafData} (x : X)
    (hgen : ∃ (r : ℕ) (f : Fin r → maximalIdeal (X.presheaf.stalk x)),
              LinearIndependent (ResidueField (X.presheaf.stalk x))
                (fun i ↦ (1 : ResidueField (X.presheaf.stalk x)) ⊗ₜ[X.presheaf.stalk x]
                  KaehlerDifferential.D k (X.presheaf.stalk x) (f i : X.presheaf.stalk x)) ∧
              D.stalkIdeal x = Ideal.span {∏ i, (f i : X.presheaf.stalk x)}) :
    ∃ V : X.affineOpens, x ∈ V.val ∧ Nonempty (TauCeti.SmoothPair.AlgebraicChart k
      ((X.baseRingToStructurePresheaf k).app (op V.val)).hom (D.ideal V)) := by
  obtain ⟨U, hxU₀, hsm, htower, hloc, hstalk⟩ :=
    exists_smooth_affine_localization (k := k) x
  let L := X.presheaf.stalk x
  let : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U.val)).hom.toAlgebra
  let : Algebra Γ(X, U) L := X.presheaf.algebra_section_stalk ⟨x, hxU₀⟩
  let q := (U.property.primeIdealOf ⟨x, hxU₀⟩).asIdeal
  obtain ⟨r, f, hli, hDx⟩ := hgen
  have hI : (D.ideal U).map (algebraMap Γ(X, U) L) = Ideal.span {∏ i, (f i : L)} := by
    -- The algebra map from sections to the stalk is the germ map by definition.
    rw [← hDx, D.stalkIdeal_eq_map U x hxU₀]; rfl
  obtain ⟨h, hh, hchart⟩ :=
    TauCeti.SmoothPair.exists_algebraicChart_of_linearIndependent_tmul_D (K := k) q _ f hli hI
  refine ⟨X.affineBasicOpen (U := U) h,
    (U.property.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hxU₀⟩ h).mpr hh, ?_⟩
  have := U.property.isLocalization_basicOpen h
  obtain ⟨c, -⟩ := hchart Γ(X, X.basicOpen h)
  have hσ : (algebraMap Γ(X, U.val) Γ(X, X.basicOpen h)).comp (algebraMap k Γ(X, U.val)) =
      ((X.baseRingToStructurePresheaf k).app (op (X.basicOpen h))).hom := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp,
      ← NatTrans.naturality]; simp
  rw [show (D.ideal U).map (algebraMap Γ(X, U.val) Γ(X, X.basicOpen h)) =
      D.ideal (X.affineBasicOpen (U := U) h) from D.map_ideal_basicOpen U h, hσ] at c; exact ⟨c⟩

end AlgebraicGeometry.Scheme.IdealSheafData
