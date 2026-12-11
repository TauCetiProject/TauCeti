/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.MittagLeffler
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sphere.Twist
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor

/-!
# Čech cohomology of basic sheaves on a curve and of divisor sheaves on `ℙ¹`

This file computes the Čech cohomology of three basic sheaves of complex vector spaces on a
complex curve, the structure sheaf, a point skyscraper and the zero sheaf, and of the divisor
sheaves `𝒪(-P)` and `𝒪(-2P)` on the Riemann sphere `ℙ¹`, with the six-term sequence of the point
twist `𝒪(-P) → 𝒪`. The computations show that the curve must be nonempty for `H⁰(𝒪) = ℂ`, and
that the skyscraper `ℂ_x` cannot be replaced by the zero sheaf, as it would be if its support were
empty. On `ℙ¹` they give the dimensions in the point-twist sequence and `χ(𝒪(-2P)) = -2 + 1`.

* **The structure sheaf.** On a nonempty compact connected complex curve the degree-zero Čech
  cohomology of the holomorphic structure sheaf `𝒪` is one-dimensional, since global holomorphic
  functions are constant. On the empty curve every Čech cohomology group of every presheaf
  vanishes (`TauCeti.Topology.isZero_cechCohomology_obj_of_isEmpty`), so `H⁰(𝒪) = 0 ≠ ℂ`:
  nonemptiness is essential.
* **The point skyscraper.** For the skyscraper sheaf `ℂ_x` with stalk `ℂ` at a point `x`, which
  is the cokernel sheaf in the point-twist sequence `0 → 𝒪(D) → 𝒪(D + x) → ℂ_x → 0`, the
  degree-zero Čech cohomology is one-dimensional and every positive-degree group vanishes
  (`TauCeti.Topology.isZero_cechCohomology_skyscraperPresheaf`). In particular `H⁰(ℂ_x)` is not
  zero.
* **The zero sheaf.** A presheaf all of whose sections are zero has vanishing Čech cohomology in
  every degree (`TauCeti.Topology.isZero_cechCohomology_obj_of_isZero`). This is what treating
  the support of `ℂ_x` as empty would produce, and it disagrees with `H⁰(ℂ_x) = ℂ`.
* **The Mittag-Leffler obstruction on `ℙ¹`.** The principal parts of `1/z` relative to the zero
  divisor are a nonzero Mittag-Leffler distribution, and their obstruction
  `TauCeti.RiemannSurface.mittagLefflerConnecting` vanishes because `1/z` is a global meromorphic
  function realizing them.
* **`ℙ¹`.** The structure sheaf has `(h⁰, h¹) = (1, 0)`, and the zero sheaf has `(0, 0)`. In
  the six-term sequence of the point twist `𝒪(-P) → 𝒪`,
  `0 → H⁰(𝒪(-P)) → H⁰(𝒪) → H⁰(ℂ_P) → H¹(𝒪(-P)) → H¹(𝒪) → H¹(ℂ_P) → 0`, the dimensions are
  `0, 1, 1, 0, 0, 0`, and the map `H⁰(𝒪) → ℂ` sends the constant section `c` to `c`: in the
  trivialization of `𝒪` by constants, evaluation at `P` is the identity. The divisor sheaf
  `𝒪(-2P)` has `(h⁰, h¹) = (0, 1)` and `χ = -1 = -2 + 1`, and `𝒪(-P)` has `(0, 0)`.

No compactness, connectedness or separation is used for the skyscraper and zero-sheaf
statements.

## Main results

* `TauCeti.RiemannSurface.finrank_cechCohomology_zero_holomorphicStructureSheafModules`:
  `dim H⁰(X, 𝒪) = 1` on a nonempty compact connected complex curve.
* `TauCeti.RiemannSurface.finrank_cechCohomology_holomorphicStructureSheafModules_of_isEmpty`:
  on the empty curve `dim Hⁿ(X, 𝒪) = 0` for every `n`, in particular `dim H⁰(X, 𝒪) = 0`. The
  vanishing itself is `TauCeti.Topology.isZero_cechCohomology_obj_of_isEmpty`.
* `TauCeti.RiemannSurface.finrank_cechCohomology_zero_skyscraperSheaf`: `dim H⁰(X, ℂ_x) = 1`.
* `TauCeti.RiemannSurface.finrank_cechCohomology_succ_skyscraperSheaf`: `dim Hⁿ⁺¹(X, ℂ_x) = 0`.
  The vanishing itself is `TauCeti.Topology.isZero_cechCohomology_skyscraperPresheaf`.
* `TauCeti.RiemannSurface.finrank_cechCohomology_of_isZero_sections`: a presheaf with zero
  sections has `dim Hⁿ = 0` for every `n`. The vanishing itself is
  `TauCeti.Topology.isZero_cechCohomology_obj_of_isZero`.
* `TauCeti.RiemannSurface.MeromorphicFunction.principalParts_coordinate_inv_ne_zero`: on `ℙ¹`,
  the principal parts of `1/z` relative to the zero divisor are nonzero.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §§12, 16.
-/

public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.Topology TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type} [TopologicalSpace X]

/-! ### The structure sheaf -/

section StructureSheaf

variable [ChartedSpace ℂ X]

/-- On a nonempty compact connected complex curve the degree-zero Čech cohomology of the
holomorphic structure sheaf is one-dimensional: it is identified with the global holomorphic
functions, which are the constants. -/
theorem finrank_cechCohomology_zero_holomorphicStructureSheafModules [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [PreconnectedSpace X] [Nonempty X] :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 0).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) = 1 := by
  rw [← (cechCohomologyZeroIso (holomorphicStructureSheafModules 𝓘(ℂ) X)).toLinearEquiv.finrank_eq]
  exact holomorphicStructureSheafModules.finrank_globalSections 𝓘(ℂ) X

/-- **Nonemptiness is essential for `H⁰(𝒪) = ℂ`.** On an empty complex curve every Čech
cohomology group of the holomorphic structure sheaf has dimension zero. In degree zero this gives
dimension zero, not one, although the curve is compact and preconnected. Nonemptiness is the extra
condition that makes a preconnected space connected. Compare
`finrank_cechCohomology_zero_holomorphicStructureSheafModules`. The groups themselves vanish by
`TauCeti.Topology.isZero_cechCohomology_obj_of_isEmpty`, which applies to every presheaf on the
empty space; this statement records the dimension. -/
theorem finrank_cechCohomology_holomorphicStructureSheafModules_of_isEmpty [IsEmpty X] (n : ℕ) :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj) = 0 :=
  have : IsEmpty (TopCat.of X) := inferInstanceAs (IsEmpty X)
  ModuleCat.finrank_eq_zero_of_isZero (isZero_cechCohomology_obj_of_isEmpty _ _ n _)

end StructureSheaf

/-! ### The point skyscraper -/

variable (x : X)

open Classical in
/-- **The point skyscraper has `H⁰ = ℂ`.** The degree-zero Čech cohomology of the skyscraper
sheaf with stalk `ℂ` at `x`, the cokernel of the point twist `𝒪(D) → 𝒪(D + x)`, is
one-dimensional. -/
theorem finrank_cechCohomology_zero_skyscraperSheaf :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 0).obj
      (skyscraperSheaf (X := TopCat.of X) x (ModuleCat.of ℂ (ULift ℂ))).obj) = 1 := by
  rw [← (pointTwistCoefficientCechIso x).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℂ

open Classical in
/-- The degree-zero Čech cohomology of the point skyscraper is not zero. -/
theorem not_isZero_cechCohomology_zero_skyscraperSheaf :
    ¬ IsZero ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 0).obj
      (skyscraperSheaf (X := TopCat.of X) x (ModuleCat.of ℂ (ULift ℂ))).obj) := fun h ↦ by
  simpa [ModuleCat.finrank_eq_zero_of_isZero h] using finrank_cechCohomology_zero_skyscraperSheaf x

open Classical in
/-- Every positive-degree Čech cohomology group of the skyscraper sheaf with stalk `ℂ` at `x`
has dimension zero. The acyclicity of the skyscraper, that is the vanishing of these groups, is
`TauCeti.Topology.isZero_cechCohomology_skyscraperPresheaf`, for any coefficient object; this
statement records the dimension. -/
theorem finrank_cechCohomology_succ_skyscraperSheaf (n : ℕ) :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) (n + 1)).obj
      (skyscraperSheaf (X := TopCat.of X) x (ModuleCat.of ℂ (ULift ℂ))).obj) = 0 :=
  ModuleCat.finrank_eq_zero_of_isZero
    (isZero_cechCohomology_skyscraperPresheaf (X := TopCat.of X) x (ModuleCat.of ℂ (ULift ℂ)) n)

/-! ### The zero sheaf -/

/-- If every section of `P` is zero, every Čech cohomology group of `P` has dimension zero. This
is the answer that treating the support of the point skyscraper as empty would give, which
`not_isZero_cechCohomology_zero_skyscraperSheaf` rules out in degree zero. The vanishing of these
groups is `TauCeti.Topology.isZero_cechCohomology_obj_of_isZero`; this statement records the
dimension. -/
theorem finrank_cechCohomology_of_isZero_sections
    (P : (Opens (TopCat.of X))ᵒᵖ ⥤ ModuleCat.{0} ℂ) (hP : ∀ U, IsZero (P.obj U)) (n : ℕ) :
    Module.finrank ℂ ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) n).obj P) = 0 :=
  ModuleCat.finrank_eq_zero_of_isZero (isZero_cechCohomology_obj_of_isZero _ _ n _ hP)

section Sphere

open MeromorphicFunction

/-- On `ℙ¹`, the principal parts of `1/z` relative to the zero divisor are nonzero, since `1/z`
has a pole at the origin. -/
theorem MeromorphicFunction.principalParts_coordinate_inv_ne_zero :
    principalParts (0 : WeilDivisor (OnePoint ℂ)) coordinate⁻¹ ≠ 0 := fun h ↦ by
  have h0 := principalParts_apply_eq_zero_iff.1 (DFinsupp.ext_iff.1 h ((0 : ℂ) : OnePoint ℂ))
  rw [AddValuation.map_inv, order_coordinate_zero] at h0
  exact absurd h0 (by decide)

/-- On `ℙ¹`, the nonzero Mittag-Leffler distribution of principal parts of `1/z` has zero
Mittag-Leffler obstruction. -/
example :
    principalParts (0 : WeilDivisor (OnePoint ℂ)) coordinate⁻¹ ≠ 0 ∧
      mittagLefflerConnecting 0 (principalParts (0 : WeilDivisor (OnePoint ℂ)) coordinate⁻¹) =
        0 :=
  ⟨principalParts_coordinate_inv_ne_zero, mittagLefflerConnecting_principalParts _⟩

/-- **`𝒪` on `ℙ¹` has `(h⁰, h¹) = (1, 0)`, and the zero sheaf has `(0, 0)`.** The global
holomorphic functions on `ℙ¹` are the constants, and `H¹(ℙ¹, 𝒪) = 0`
(`isZero_cechCohomology_one_holomorphicStructureSheafModules_sphere`). A presheaf whose sections
are all zero has both groups zero. -/
example :
    Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 0).obj
        (holomorphicStructureSheafModules 𝓘(ℂ) (OnePoint ℂ)).obj) = 1 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 1).obj
        (holomorphicStructureSheafModules 𝓘(ℂ) (OnePoint ℂ)).obj) = 0 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 0).obj
        ((Functor.const _).obj (ModuleCat.of ℂ PUnit))) = 0 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 1).obj
        ((Functor.const _).obj (ModuleCat.of ℂ PUnit))) = 0 :=
  ⟨finrank_cechCohomology_zero_holomorphicStructureSheafModules,
    ModuleCat.finrank_eq_zero_of_isZero
      isZero_cechCohomology_one_holomorphicStructureSheafModules_sphere,
    finrank_cechCohomology_of_isZero_sections _
      (fun _ ↦ ModuleCat.isZero_of_subsingleton (ModuleCat.of ℂ PUnit)) 0,
    finrank_cechCohomology_of_isZero_sections _
      (fun _ ↦ ModuleCat.isZero_of_subsingleton (ModuleCat.of ℂ PUnit)) 1⟩

open Classical in
/-- **The sequence of `𝒪(-P) → 𝒪` on `ℙ¹` has dimensions `0, 1, 1, 0, 0, 0`.** These are the
dimensions of `H⁰(𝒪(-P))`, `H⁰(𝒪)`, `H⁰(ℂ_P)`, `H¹(𝒪(-P))`, `H¹(𝒪)` and `H¹(ℂ_P)` in the
six-term sequence of the point twist `𝒪(-P) → 𝒪(-P + P) = 𝒪`, whose maps are the inclusion,
`pointTwistGlobalCoefficient`, `pointTwistConnecting` and `pointTwistCohomologyMap`. -/
example (p : OnePoint ℂ) :
    Module.finrank ℂ ((divisorSheaf (-WeilDivisor.ofPoint p)).obj.obj (op ⊤)) = 0 ∧
      Module.finrank ℂ
        ((divisorSheaf (-WeilDivisor.ofPoint p + WeilDivisor.ofPoint p)).obj.obj (op ⊤)) = 1 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 0).obj
        (skyscraperSheaf (X := TopCat.of (OnePoint ℂ)) p (ModuleCat.of ℂ (ULift ℂ))).obj) = 1 ∧
      Module.finrank ℂ (divisorCechCohomology (-WeilDivisor.ofPoint p) 1) = 0 ∧
      Module.finrank ℂ
        (divisorCechCohomology (-WeilDivisor.ofPoint p + WeilDivisor.ofPoint p) 1) = 0 ∧
      Module.finrank ℂ ((cechCohomology (TopCat.of (OnePoint ℂ)) (ModuleCat.{0} ℂ) 1).obj
        (skyscraperSheaf (X := TopCat.of (OnePoint ℂ)) p (ModuleCat.of ℂ (ULift ℂ))).obj) = 0 := by
  refine ⟨?_, ?_, finrank_cechCohomology_zero_skyscraperSheaf p, by simp, by simp,
    finrank_cechCohomology_succ_skyscraperSheaf p 0⟩ <;>
  · rw [finrank_divisorSheaf_globalSections_sphere]
    simp

/-- **On `ℙ¹`, evaluation at `P` is the identity in the constant trivialization.** The map
`H⁰(𝒪(-P + P)) → ℂ` of the point-twist sequence sends the constant section `c` to `c`. -/
example (p : OnePoint ℂ) (c : ℂ) :
    pointTwistGlobalCoefficient (-WeilDivisor.ofPoint p) p
      ((divisorSheafSectionsEquiv _ ⊤).symm ⟨(fun _ : OnePoint ℂ ↦ c) ∘ Subtype.val,
        comp_val_mem_divisorSections fun _ _ ↦
          (isDivisorSectionAt_iff_of_eq_zero (by simp)).2 contMDiffAt_const⟩) = c := by
  have h₁ : (WeilDivisor.ofPoint p) p = 1 := WeilDivisor.coeff_ofPoint_self p
  rw [pointTwistGlobalCoefficient_eq_apply (by simp [h₁]), LinearEquiv.apply_symm_apply]
  rfl

/-- **`𝒪(-2)` on `ℙ¹` has `(h⁰, h¹) = (0, 1)` and `χ = -1 = -2 + 1`, and `𝒪(-1)` has `(0, 0)`.**
Here `𝒪(-2) = 𝒪(-2P)` and `𝒪(-1) = 𝒪(-P)` for a point `P`. -/
example (p : OnePoint ℂ) :
    Module.finrank ℂ ((divisorSheaf ((-2 : ℤ) • WeilDivisor.ofPoint p)).obj.obj (op ⊤)) = 0 ∧
      Module.finrank ℂ (divisorCechCohomology ((-2 : ℤ) • WeilDivisor.ofPoint p) 1) = 1 ∧
      (Module.finrank ℂ ((divisorSheaf ((-2 : ℤ) • WeilDivisor.ofPoint p)).obj.obj (op ⊤)) : ℤ) -
          Module.finrank ℂ (divisorCechCohomology ((-2 : ℤ) • WeilDivisor.ofPoint p) 1) = -1 ∧
      WeilDivisor.degree ((-2 : ℤ) • WeilDivisor.ofPoint p) + 1 = -1 ∧
      Module.finrank ℂ ((divisorSheaf (-WeilDivisor.ofPoint p)).obj.obj (op ⊤)) = 0 ∧
      Module.finrank ℂ (divisorCechCohomology (-WeilDivisor.ofPoint p) 1) = 0 := by
  rw [finrank_divisorSheaf_globalSections_sphere, finrank_divisorSheaf_globalSections_sphere]
  simp

end Sphere

end TauCeti.RiemannSurface
