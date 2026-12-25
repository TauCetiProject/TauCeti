/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Sphere
import TauCeti.Algebra.Module.ZLattice.LiftBaseChange
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.FubiniStudySphere
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.PrescribedPeriods

/-!
# Spherical classes with bounded integrals

Let `M` be a compact boundaryless smooth manifold. A set of elements `a ∈ π₂(M, x)`, at arbitrary
base points `x`, over which the integrals `∫_a φ` of every closed smooth two-form `φ` stay bounded
has only finitely many Hurewicz classes in `H₂(M; ℤ)`
(`TauCeti.finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le`). This is how bounds for
integrals of forms over a family of spheres, such as those coming from an energy bound for solutions
of an elliptic equation, become finiteness of the set of classes, whether or not the periods of any
one form are discrete.

The integral `∫_a φ` is `k` times the period of `φ` on the Hurewicz class of `a`, for a universal
integer `k` (`TauCeti.sphereIntegralHom_eq_zsmul_smoothHomologyPeriodHom`), which is nonzero
(`GenLoop.ne_zero_of_forall_squareClass_eq_zsmul_hurewicz`), since the Fubini–Study form has
integral `1` over the standard sphere in the Riemann sphere. So the periods of all closed two-forms
on these Hurewicz classes are bounded. By de Rham's theorem the periods span the real homomorphisms
on the finitely generated group `H₂(M; ℤ)` (`TauCeti.span_range_closedFormHomologyPeriod`), and only
finitely many elements of the group have bounded pairings with a spanning set
(`TauCeti.finite_setOf_forall_abs_apply_le`).

## Main results

* `GenLoop.ne_zero_of_forall_squareClass_eq_zsmul_hurewicz`: the universal factor between the
  square class and the Hurewicz class is nonzero.
* `TauCeti.finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le`: only finitely many
  Hurewicz classes of spheres have bounded integrals of all closed two-forms.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5, on the finiteness of the classes represented by curves of bounded energy.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 18 (the de Rham theorem).
-/

public section

open AlgebraicTopology CategoryTheory TauCeti
open scoped Manifold ContDiff Topology Topology.Homotopy

open scoped TauCeti.ComplexManifold in
/-- **The square class is a nonzero multiple of the Hurewicz class.** An integer `k` such that the
square class of every generalized loop is `k` times its Hurewicz class is nonzero: the integral of
the Fubini–Study form over the standard sphere of the Riemann sphere, which is `1`, is `k` times a
period. -/
theorem GenLoop.ne_zero_of_forall_squareClass_eq_zsmul_hurewicz {k : ℤ}
    (hk : ∀ (X : Type) [TopologicalSpace X] (x : X) (p : Ω^ (Fin 2) X x),
      squareClass p = k • (hurewicz (ModuleCat.of ℤ ℤ) p).hom 1) : k ≠ 0 := by
  rintro rfl
  have h := sphereIntegralHom_eq_zsmul_smoothHomologyPeriodHom OnePoint.isSmoothForm_fubiniStudyForm
    OnePoint.mextDeriv_fubiniStudyForm (hk (OnePoint ℂ)) _
      (Additive.ofMul ⟦riemannSphereSquare⟧)
  rw [zero_smul, sphereIntegralHom_apply] at h
  exact one_ne_zero (OnePoint.sphereIntegral_fubiniStudyForm_riemannSphereSquare.symm.trans h)

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- **Finitely many spherical classes have bounded integrals of closed two-forms.** Let `M` be a
compact boundaryless smooth manifold and `C φ` a bound for every closed smooth two-form `φ` on `M`.
Then only finitely many classes in `H₂(M; ℤ)` are Hurewicz classes of an element `a ∈ π₂(M, x)`, at
some base point `x`, with `|∫_a φ| ≤ C φ` for every `φ`. -/
theorem finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le (C : closedForms I M 2 → ℝ) :
    {A | ∃ (x : M) (a : Additive (π_ 2 M x)), HomotopyGroup.hurewiczIntHom M x 1 a = A ∧
      ∀ φ : closedForms I M 2,
        |sphereIntegral (φ.val : RoughForm I M ℝ 2) x a.toMul| ≤ C φ}.Finite := by
  obtain ⟨k, hk⟩ := GenLoop.exists_forall_squareClass_eq_zsmul_hurewicz
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by
    exact_mod_cast Int.one_le_abs (GenLoop.ne_zero_of_forall_squareClass_eq_zsmul_hurewicz hk)
  have : AddGroup.FG (((singularChains ℤ).obj (TopCat.of M)).homology 2) :=
    addGroup_fg_singularHomology_of_isManifold I 2
  refine (finite_setOf_forall_abs_apply_le (fun φ : closedForms I M 2 ↦ closedFormHomologyPeriod φ)
    span_range_closedFormHomologyPeriod C).subset ?_
  rintro _ ⟨x, a, rfl, ha⟩ φ
  have h := sphereIntegralHom_eq_zsmul_smoothHomologyPeriodHom
    (φ.val.isSmoothForm.of_le (by simp)) ((mem_closedForms I _).mp φ.property) (hk M) x a
  rw [sphereIntegralHom_apply, zsmul_eq_mul] at h
  refine le_trans ?_ (ha φ)
  rw [h, abs_mul]
  exact (congrArg abs (closedFormHomologyPeriod_apply φ _)).trans_le
    (le_mul_of_one_le_left (abs_nonneg _) hk₁)

end TauCeti
