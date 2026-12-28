/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CubicalModule.Normalized
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.Category.ModuleCat.OfHom

/-!
# The refined normalized complex of a cubical module

For a cubical module `A`, the **refined** normalized `n`-cubes are the normalized cubes all of whose
faces at `0` vanish, except possibly the one in the first coordinate:
`Rₙ = ⋂ᵢ ker ∂ᵢ^∞ ∩ ⋂_{i ≥ 1} ker ∂ᵢ⁰`, with coordinates numbered from `0`. They form a subcomplex
of the normalized cubical complex, on which the boundary is the single face `∂₀⁰`.

A refined cube is therefore a cycle exactly when *all* its faces vanish, one by one. This is what
makes the refined complex useful for the cubical cycle complexes computing Bloch's higher Chow
groups: a refined cycle on `Y × □ⁿ` has zero intersection with every face, and not only zero
boundary. Comparing its homology with that of the normalized complex uses an additional structure
on `A`; see `TauCeti.AlgebraicTopology.CubicalModule.Connection.Retraction`.

## Main definitions

* `TauCeti.CubicalModule.refined`: the refined normalized `n`-cubes.
* `TauCeti.CubicalModule.refinedComplex`: the refined normalized complex.
* `TauCeti.CubicalModule.refinedComplexι`: its inclusion into the normalized complex.
* `TauCeti.CubicalModule.refinedComplexFunctor`, `TauCeti.CubicalModule.refinedComplexFunctorι`:
  the refined complex and its inclusion, natural in the cubical module.

## Main results

* `TauCeti.CubicalModule.boundary_apply_of_mem_refined`: on refined cubes `∂ = ∂₀⁰`.
* `TauCeti.CubicalModule.boundary_eq_zero_iff_of_mem_refined`: a refined cube is a cycle if and only
  if all its faces vanish.

## References

* J. I. Burgos Gil and E. Feliu, *Higher arithmetic Chow groups*, Comment. Math. Helv. 87 (2012),
  521–587; arXiv:0907.5169, Definition 1.18.
* M. Levine, *Bloch's higher Chow groups revisited*, Astérisque 226 (1994), 235–320.
-/

public section

noncomputable section

open CategoryTheory

universe v u

namespace TauCeti.CubicalModule

variable {R : Type u} [Ring R] (A : CubicalModule.{v} R)

/-! ### Refined cubes -/

/-- The **refined** normalized `n`-cubes: the normalized cubes whose faces at `0` in all coordinates
but the first vanish. Every `0`-cube is refined. -/
def refined : (n : ℕ) → Submodule R (A.X n)
  | 0 => ⊤
  | n + 1 => A.normalized (n + 1) ⊓ ⨅ i : Fin n, LinearMap.ker (A.face i.succ false)

@[simp]
theorem refined_zero : A.refined 0 = ⊤ :=
  (rfl)

theorem refined_succ (n : ℕ) :
    A.refined (n + 1) =
      A.normalized (n + 1) ⊓ ⨅ i : Fin n, LinearMap.ker (A.face i.succ false) :=
  (rfl)

@[simp]
theorem mem_refined_succ_iff {n : ℕ} {x : A.X (n + 1)} :
    x ∈ A.refined (n + 1) ↔
      x ∈ A.normalized (n + 1) ∧ ∀ i : Fin n, A.face i.succ false x = 0 := by
  simp [refined_succ]

/-- Refined cubes are normalized. -/
theorem refined_le_normalized (n : ℕ) : A.refined n ≤ A.normalized n := by
  cases n with
  | zero => simp
  | succ n => exact inf_le_left

/-- Every normalized `1`-cube is refined. -/
@[simp]
theorem refined_one : A.refined 1 = A.normalized 1 := by
  ext x
  simp [mem_refined_succ_iff]

/-- On refined cubes, the cubical boundary is the face at `0` in the first coordinate. -/
theorem boundary_apply_of_mem_refined {n : ℕ} {x : A.X (n + 1)} (hx : x ∈ A.refined (n + 1)) :
    A.boundary n x = A.face 0 false x := by
  rw [mem_refined_succ_iff] at hx
  simp [A.boundary_apply_of_mem_normalized hx.1, Fin.sum_univ_succ, hx.2]

/-- The boundary of a refined cube is refined. -/
theorem boundary_mem_refined {n : ℕ} {x : A.X (n + 1)} (hx : x ∈ A.refined (n + 1)) :
    A.boundary n x ∈ A.refined n := by
  cases n with
  | zero => simp
  | succ n =>
    refine A.mem_refined_succ_iff.2
      ⟨A.boundary_mem_normalized (A.refined_le_normalized _ hx), fun i ↦ ?_⟩
    rw [A.boundary_apply_of_mem_refined hx, face_face, Fin.succAbove_zero,
      (A.mem_refined_succ_iff.1 hx).2, map_zero]

/-- A refined cube is a **cycle if and only if all its faces vanish**. -/
theorem boundary_eq_zero_iff_of_mem_refined {n : ℕ} {x : A.X (n + 1)}
    (hx : x ∈ A.refined (n + 1)) : A.boundary n x = 0 ↔ ∀ i ε, A.face i ε x = 0 := by
  rw [A.boundary_apply_of_mem_refined hx]
  rw [mem_refined_succ_iff, mem_normalized_succ_iff] at hx
  refine ⟨fun h i ε ↦ ?_, fun h ↦ h 0 false⟩
  cases ε with
  | true => exact hx.1 i
  | false => exact Fin.cases h hx.2 i

/-! ### The refined complex -/

/-- The cubical boundary restricted to the refined cubes. -/
def refinedBoundary (n : ℕ) : A.refined (n + 1) →ₗ[R] A.refined n :=
  (A.boundary n).restrict fun _ hx ↦ A.boundary_mem_refined hx

@[simp]
theorem coe_refinedBoundary_apply (n : ℕ) (x : A.refined (n + 1)) :
    (A.refinedBoundary n x : A.X n) = A.boundary n x :=
  (rfl)

/-- The **refined normalized complex**: the refined cubes with the cubical boundary, which on them
is the face at `0` in the first coordinate. -/
@[expose] def refinedComplex : ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (A.refined n))
    (fun n ↦ ModuleCat.ofHom (A.refinedBoundary n)) fun n ↦ by
      ext x
      simp

@[simp]
theorem refinedComplex_X (n : ℕ) : A.refinedComplex.X n = ModuleCat.of R (A.refined n) :=
  (rfl)

theorem refinedComplex_d (n : ℕ) :
    A.refinedComplex.d (n + 1) n = ModuleCat.ofHom (A.refinedBoundary n) := by
  simp only [refinedComplex, ChainComplex.of_d]

@[simp]
theorem refinedComplex_d_apply (n : ℕ) (x : A.refined (n + 1)) :
    A.refinedComplex.d (n + 1) n x = A.refinedBoundary n x := by
  rw [refinedComplex_d]
  -- The two sides differ only in the module instances on the carrier of `ModuleCat.of`.
  rfl

/-- The inclusion of the refined complex into the normalized complex. -/
def refinedComplexι : A.refinedComplex ⟶ A.normalizedComplex :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (Submodule.inclusion (A.refined_le_normalized n)))
    fun n ↦ by
      rw [refinedComplex_d, normalizedComplex_d]
      exact ModuleCat.ofHom_comp_ofHom_eq_of_comp_eq (LinearMap.ext fun x ↦ Subtype.ext <| by simp)

@[simp]
theorem refinedComplexι_f_apply (n : ℕ) (x : A.refined n) :
    A.refinedComplexι.f n x = Submodule.inclusion (A.refined_le_normalized n) x :=
  (rfl)

/-! ### Naturality -/

variable {A} {B : CubicalModule.{v} R}

/-- A morphism of cubical modules preserves refined cubes. -/
theorem Hom.f_mem_refined (φ : A ⟶ B) {n : ℕ} {x : A.X n} (hx : x ∈ A.refined n) :
    φ.f n x ∈ B.refined n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mem_refined_succ_iff] at hx ⊢
    exact ⟨φ.f_mem_normalized hx.1, fun i ↦ by rw [φ.face_f, hx.2, map_zero]⟩

/-- The **refined normalized complex functor**, sending a cubical module to its refined normalized
complex. -/
@[expose] def refinedComplexFunctor : CubicalModule.{v} R ⥤ ChainComplex (ModuleCat.{v} R) ℕ where
  obj A := A.refinedComplex
  map φ := ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom ((φ.f n).restrict fun _ hx ↦ φ.f_mem_refined hx)) fun n ↦ by
      rw [refinedComplex_d, refinedComplex_d]
      exact ModuleCat.ofHom_comp_ofHom_eq_of_comp_eq
        (LinearMap.ext fun x : _ ↦ Subtype.ext (φ.boundary_f x.val))

@[simp]
theorem refinedComplexFunctor_obj : refinedComplexFunctor.obj A = A.refinedComplex :=
  (rfl)

@[simp]
theorem refinedComplexFunctor_map_f_apply (φ : A ⟶ B) (n : ℕ) (x : A.refined n) :
    (refinedComplexFunctor.map φ).f n x = ⟨φ.f n x, φ.f_mem_refined x.property⟩ :=
  (rfl)

/-- The inclusion of the refined complex into the normalized complex, natural in the cubical
module. -/
def refinedComplexFunctorι : refinedComplexFunctor ⟶ normalizedComplexFunctor (R := R) where
  app A := A.refinedComplexι

@[simp]
theorem refinedComplexFunctorι_app : refinedComplexFunctorι.app A = A.refinedComplexι :=
  (rfl)

/-- The inclusion of the refined complex commutes with the maps induced by a morphism of cubical
modules. -/
@[reassoc]
theorem refinedComplexι_naturality (φ : A ⟶ B) :
    refinedComplexFunctor.map φ ≫ B.refinedComplexι =
      A.refinedComplexι ≫ normalizedComplexFunctor.map φ :=
  refinedComplexFunctorι.naturality φ

end TauCeti.CubicalModule
