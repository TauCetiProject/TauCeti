/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Symplectic.Floer.Cap.Area
import TauCeti.Geometry.Manifold.SmoothSingular.Sphere.Finite
import TauCeti.Geometry.Symplectic.Floer.Cap.Smoothing

/-!
# Finitely many cap classes have bounded areas

Let `M` be a compact boundaryless smooth manifold and `γ` a loop in `M` with a smooth based cap. The
cap classes of `γ` (`TauCeti.Floer.SphericalCapClass a c γ`) are its raw caps modulo the spheres on
which two homomorphisms `a` and `c` on `H₂(M; ℤ)` vanish; for a symplectic manifold these are the
symplectic area and the first Chern number. This file shows that the raw caps `D` of `γ` whose areas
`∫_D φ`, for all closed smooth two-forms `φ` on `M`, are bounded by given constants `C φ`
represent only finitely many cap classes
(`TauCeti.Floer.SphericalCapClass.finite_setOf_mk_of_forall_abs_area_le`).

Two raw caps of `γ` differ by an element of `π₂(M, x)`, over which the integral of `φ` is the
difference of their areas (`TauCeti.Floer.RawCap.area_sub_area`). So relative to a fixed raw cap the
statement is the finiteness of the set of Hurewicz classes of spheres with bounded integrals of all
closed two-forms (`TauCeti.finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le`).

The areas for one form, such as the symplectic form, do not suffice when the periods of that form
are dense in `ℝ`. In Floer theory the bounds for all closed forms come from an energy bound: the
glued caps of the solutions of the Floer equation of bounded energy have bounded areas for every
closed two-form, so they represent finitely many cap classes, as the finiteness condition on the
coefficients of the Floer operations over a Novikov ring requires.

Relative to a fixed cap class, finiteness of a family of cap classes gives finiteness of the classes
of the period group that it represents below an area level
(`TauCeti.Floer.SphericalCapClass.finite_setOf_vsub_area_lt`), the form in which the coefficients of
the Floer operations use it.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524, on the finiteness condition for Floer coefficients.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Proposition 4.1.5 (finiteness of the classes of bounded energy).
-/

public section

open Set CategoryTheory AlgebraicTopology HomotopyGroup
open scoped _root_.Manifold

namespace TauCeti.Floer.SphericalCapClass

/-- **Finitely many classes below an area level.** Let `f i` be cap classes of `γ`, and `κ` a cap
class of `γ`. If every set of indices `i` for which the class `f i -ᵥ κ` has area less than `L`
gives only finitely many cap classes `f i`, then only finitely many classes of area less than `L`
in the period group are of the form `f i -ᵥ κ`. -/
theorem finite_setOf_vsub_area_lt {M : Type} {ι : Type*} [TopologicalSpace M]
    {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ}
    {y : M} {γ : Path y y} {f : ι → SphericalCapClass a c γ} {κ : SphericalCapClass a c γ} {L : ℝ}
    (hf : ∀ N : Set ι, (∀ i ∈ N, PeriodGroup.area _ _ (f i -ᵥ κ) < L) →
      (range fun i : N ↦ f i).Finite) :
    {A : SphericalPeriodGroup a c | (∃ i, f i -ᵥ κ = A) ∧ PeriodGroup.area _ _ A < L}.Finite := by
  refine ((hf {i | PeriodGroup.area _ _ (f i -ᵥ κ) < L} fun _ hi ↦ hi).image (· -ᵥ κ)).subset ?_
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, rfl⟩

-- De Rham's theorem is available for model spaces in `Type`.
variable {E HM : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {y : M} {γ : Path y y}

/-- **Finitely many cap classes have bounded areas.** Let `γ` be a loop with a smooth based cap in a
compact boundaryless smooth manifold `M`, and `C φ` a bound for every closed smooth two-form `φ` on
`M`. Then only finitely many cap classes of `γ` are represented by a raw cap `D` with
`|∫_D φ| ≤ C φ` for every `φ`. The homomorphisms `a` and `c` on `H₂(M; ℤ)` that define the cap
classes are arbitrary. -/
theorem finite_setOf_mk_of_forall_abs_area_le (h : ∃ v, IsSmoothBasedCap I γ v)
    (C : closedForms I M 2 → ℝ) :
    {κ : SphericalCapClass a c γ | ∃ D : RawCap γ, mk a c D = κ ∧
      ∀ φ : closedForms I M 2, |RawCap.area (φ.val : RoughForm I M ℝ 2) h D| ≤ C φ}.Finite := by
  obtain ⟨D₀⟩ : Nonempty (RawCap γ) := RawCap.nonempty_iff.2 (exists_isSmoothBasedCap_iff.1 h).1
  have : Nonempty (RawCap γ) := ⟨D₀⟩
  set T := {κ : SphericalCapClass a c γ | ∃ D : RawCap γ, mk a c D = κ ∧
    ∀ φ : closedForms I M 2, |RawCap.area (φ.val : RoughForm I M ℝ 2) h D| ≤ C φ}
  choose! D hD hDC using fun κ (hκ : κ ∈ T) ↦ hκ
  -- The spheres `D κ -ᵥ D₀` have finitely many Hurewicz classes, which determine the classes `κ`.
  refine Finite.of_injOn (f := fun κ ↦ hurewiczIntHom M y 1 (D κ -ᵥ D₀)) (fun κ hκ ↦ ?_)
    (fun κ hκ κ' hκ' hκκ' ↦ ?_)
    (finite_setOf_hurewiczIntHom_of_forall_abs_sphereIntegral_le (I := I) (M := M)
      fun φ ↦ C φ + |RawCap.area φ.val h D₀|)
  · refine ⟨y, D κ -ᵥ D₀, rfl, fun φ ↦ ?_⟩
    have hsm : IsSmoothForm I 1 (φ.val : RoughForm I M ℝ 2) := φ.val.isSmoothForm.of_le (by simp)
    have hcl : mextDeriv (φ.val : RoughForm I M ℝ 2) = 0 := (mem_closedForms I _).mp φ.property
    rw [← sphereIntegralHom_apply hsm hcl, ← RawCap.area_sub_area hsm hcl h]
    exact (abs_sub _ _).trans (by gcongr; exact hDC κ hκ φ)
  · have h₀ : hurewiczIntHom M y 1 (D κ -ᵥ D κ') = 0 := by
      rw [← vsub_sub_vsub_cancel_right _ _ D₀, map_sub, sub_eq_zero]
      exact hκκ'
    rw [← hD κ hκ, ← hD κ' hκ', mk_eq_mk_iff, h₀, map_zero, map_zero]
    exact ⟨rfl, rfl⟩

end TauCeti.Floer.SphericalCapClass
