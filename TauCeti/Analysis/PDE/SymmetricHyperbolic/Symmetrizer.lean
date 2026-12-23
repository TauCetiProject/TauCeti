/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Quasilinear
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Matrix.ContDiff

/-!
# Symmetrizers of first-order quasilinear systems

Many first-order systems come in the normal form `∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU = f(U)` with spatial
coefficients `Mⁱ(U)` that are not symmetric; the compressible Euler equations written with
material derivatives are the basic example. A *symmetrizer* on an open set `G` of states is a
smooth family `S(U)` of positive definite matrices such that every product `S(U) Mⁱ(U)` is
symmetric. Multiplying the normal form on the left by `S(U)` gives the quasilinear symmetric
hyperbolic system with time coefficient `S`, spatial coefficients `S Mⁱ` and source `S f`.

Since a positive definite matrix is invertible, the multiplication does not change the classical
solutions: a `C¹` field with values in `G` solves the symmetrized system exactly when it solves
the normal form. This is proved for every system whose spatial coefficients and source factor
through its time coefficient, and specialised to the system built from a symmetrizer. At an
admissible state the symbol of such a system is the time coefficient times
`ζ₀ + Σᵢ ζᵢ Mⁱ(U)`.

## Main declarations

* `TauCeti.QuasilinearSystem.isClassicalSolution_iff_of_factor`: if `Aⁱ = A⁰ Mⁱ` and
  `F = A⁰ f` on the admissible states, the classical solutions are the `C¹` admissible fields
  solving `∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU = f(U)`.
* `TauCeti.QuasilinearSystem.ofSymmetrizer`: the system `(G, S, S M¹, …, S Mⁿ, S f)`.
* `TauCeti.QuasilinearSystem.ofSymmetrizer_isClassicalSolution_iff`: its classical solutions
  are the `C¹` fields with values in `G` solving the normal form.
* `TauCeti.QuasilinearSystem.ofSymmetrizer_symbol`: its symbol is `S (ζ₀ + Σᵢ ζᵢ Mⁱ)`.

## References

* K. O. Friedrichs, *Symmetric hyperbolic linear differential equations*, Comm. Pure Appl. Math.
  7 (1954), 345–392.
* A. Majda, *Compressible Fluid Flow and Systems of Conservation Laws in Several Space
  Variables*, Springer (1984), Chapter 2, §2.1.
-/

public section

open Set Matrix
open scoped ContDiff Matrix.Norms.Elementwise

namespace TauCeti

namespace QuasilinearSystem

variable {n N : ℕ}

section Factor

variable (Q : QuasilinearSystem n N)
  {M : Fin n → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}

/-- At an admissible state of a system whose spatial coefficients and source factor through its
time coefficient as `Aⁱ = A⁰ Mⁱ` and `F = A⁰ f`, the system and its normal form impose the same
condition on a time derivative `a` and spatial derivatives `bᵢ`. -/
theorem timeCoefficient_mulVec_add_sum_eq_source_iff
    (hM : ∀ i, ∀ u ∈ Q.domain, Q.spaceCoefficient i u = Q.timeCoefficient u * M i u)
    (hf : ∀ u ∈ Q.domain, (Q.source u).ofLp = Q.timeCoefficient u *ᵥ (f u).ofLp)
    {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ Q.domain) (a : Fin N → ℝ)
    (b : Fin n → Fin N → ℝ) :
    Q.timeCoefficient u *ᵥ a + ∑ i, Q.spaceCoefficient i u *ᵥ b i = (Q.source u).ofLp ↔
      a + ∑ i, M i u *ᵥ b i = (f u).ofLp := by
  refine Iff.trans ?_ (Q.posDef_timeCoefficient u hu).mulVec_injective.eq_iff
  rw [hf u hu, mulVec_add, mulVec_sum]
  simp only [hM _ u hu, mulVec_mulVec]

/-- If the spatial coefficients and source of a system factor through its time coefficient as
`Aⁱ = A⁰ Mⁱ` and `F = A⁰ f` on the admissible states, then its classical solutions on `D` are
exactly the `C¹` fields with admissible values solving the normal form
`∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU = f(U)`, derivatives taken within `D`. -/
theorem isClassicalSolution_iff_of_factor
    (hM : ∀ i, ∀ u ∈ Q.domain, Q.spaceCoefficient i u = Q.timeCoefficient u * M i u)
    (hf : ∀ u ∈ Q.domain, (Q.source u).ofLp = Q.timeCoefficient u *ᵥ (f u).ofLp)
    {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} :
    Q.IsClassicalSolution D U ↔
      UniqueDiffOn ℝ D ∧ ContDiffOn ℝ 1 U D ∧ MapsTo U D Q.domain ∧
        ∀ z ∈ D, (fderivWithin ℝ U D z (1, 0)).ofLp +
          ∑ i, M i (U z) *ᵥ (fderivWithin ℝ U D z (0, EuclideanSpace.single i 1)).ofLp =
            (f (U z)).ofLp := by
  constructor
  · rintro ⟨hD, hU, hmaps, heq⟩
    refine ⟨hD, hU, hmaps, fun z hz ↦
      (Q.timeCoefficient_mulVec_add_sum_eq_source_iff hM hf (hmaps hz) _ _).mp ?_⟩
    rw [← ofLp_principalPart, heq z hz]
  · rintro ⟨hD, hU, hmaps, heq⟩
    refine ⟨hD, hU, hmaps, fun z hz ↦ WithLp.ofLp_injective 2 ?_⟩
    rw [ofLp_principalPart]
    exact (Q.timeCoefficient_mulVec_add_sum_eq_source_iff hM hf (hmaps hz) _ _).mpr (heq z hz)

/-- If the spatial coefficients factor through the time coefficient as `Aⁱ = A⁰ Mⁱ` on the
admissible states, then the symbol is `A⁰ (ζ₀ + Σᵢ ζᵢ Mⁱ)`; off the admissible states both sides
vanish. -/
theorem symbol_eq_timeCoefficient_mul
    (hM : ∀ i, ∀ u ∈ Q.domain, Q.spaceCoefficient i u = Q.timeCoefficient u * M i u)
    (u : EuclideanSpace ℝ (Fin N)) (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    Q.symbol u ζ = Q.timeCoefficient u *
      (ζ (1, 0) • 1 + ∑ i, ζ (0, EuclideanSpace.single i 1) • M i u) := by
  by_cases hu : u ∈ Q.domain
  · simp [symbol_apply, hM _ u hu, Matrix.mul_add, Matrix.mul_sum]
  · simp [symbol_apply, Q.timeCoefficient_of_notMem u hu, Q.spaceCoefficient_of_notMem _ u hu]

end Factor

section Symmetrizer

variable (G : Set (EuclideanSpace ℝ (Fin N))) (hG : IsOpen G)
  (S : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (M : Fin n → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
  (hS : ContDiffOn ℝ ∞ S G) (hM : ∀ i, ContDiffOn ℝ ∞ (M i) G) (hf : ContDiffOn ℝ ∞ f G)
  (hSpos : ∀ u ∈ G, (S u).PosDef) (hSM : ∀ i, ∀ u ∈ G, (S u * M i u).IsHermitian)

/-- The quasilinear symmetric hyperbolic system obtained from the normal-form system
`∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU = f(U)` on the open set `G` of states by multiplying it on the left by a
symmetrizer `S`: a smooth family of positive definite matrices on `G` making each `S Mⁱ`
symmetric. Its time coefficient is `S`, its spatial coefficients are the `S Mⁱ` and its source is
`S f` on `G`; all of them vanish off `G`. -/
noncomputable def ofSymmetrizer : QuasilinearSystem n N where
  domain := G
  isOpen_domain := hG
  timeCoefficient := G.indicator S
  spaceCoefficient i := G.indicator fun u ↦ S u * M i u
  source := G.indicator fun u ↦ WithLp.toLp 2 (S u *ᵥ (f u).ofLp)
  contDiffOn_timeCoefficient := hS.congr fun _ hu ↦ indicator_of_mem hu S
  contDiffOn_spaceCoefficient i := (hS.matrix_mul (hM i)).congr fun _ hu ↦ indicator_of_mem hu _
  contDiffOn_source :=
    ((PiLp.contDiff_toLp (p := 2)).comp_contDiffOn
      (hS.matrix_mulVec ((PiLp.contDiff_ofLp (p := 2)).comp_contDiffOn hf))).congr
      fun _ hu ↦ indicator_of_mem hu _
  posDef_timeCoefficient u hu := by
    rw [indicator_of_mem hu]
    exact hSpos u hu
  isHermitian_spaceCoefficient i u hu := by
    rw [indicator_of_mem hu]
    exact hSM i u hu
  timeCoefficient_of_notMem _ hu := indicator_of_notMem hu S
  spaceCoefficient_of_notMem _ _ hu := indicator_of_notMem hu _
  source_of_notMem _ hu := indicator_of_notMem hu _

/-- The admissible states of the symmetrized system are those of `G`. -/
@[simp]
theorem ofSymmetrizer_domain : (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).domain = G := (rfl)

/-- The time coefficient of the symmetrized system is the symmetrizer on `G` and zero off it. -/
@[simp]
theorem ofSymmetrizer_timeCoefficient :
    (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).timeCoefficient = G.indicator S := (rfl)

/-- The spatial coefficients of the symmetrized system are the products `S Mⁱ` on `G` and zero
off it. -/
@[simp]
theorem ofSymmetrizer_spaceCoefficient (i : Fin n) :
    (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).spaceCoefficient i =
      G.indicator fun u ↦ S u * M i u := (rfl)

/-- The source of the symmetrized system is `S f` on `G` and zero off it. -/
@[simp]
theorem ofSymmetrizer_source :
    (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).source =
      G.indicator fun u ↦ WithLp.toLp 2 (S u *ᵥ (f u).ofLp) := (rfl)

/-- The spatial coefficients of the system built from a symmetrizer factor through its time
coefficient. -/
private theorem spaceCoefficient_ofSymmetrizer_eq_mul (i : Fin n) (u : EuclideanSpace ℝ (Fin N))
    (hu : u ∈ (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).domain) :
    (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).spaceCoefficient i u =
      (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).timeCoefficient u * M i u := by
  rw [ofSymmetrizer_domain] at hu
  simp [hu]

/-- The source of the system built from a symmetrizer factors through its time coefficient. -/
private theorem source_ofSymmetrizer_eq_mulVec (u : EuclideanSpace ℝ (Fin N))
    (hu : u ∈ (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).domain) :
    ((ofSymmetrizer G hG S M f hS hM hf hSpos hSM).source u).ofLp =
      (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).timeCoefficient u *ᵥ (f u).ofLp := by
  rw [ofSymmetrizer_domain] at hu
  simp [hu]

/-- Symmetrization does not change the classical solutions: those of the system built from a
symmetrizer on `G` are exactly the `C¹` fields with values in `G` solving the normal form
`∂ₜU + Σᵢ Mⁱ(U) ∂ᵢU = f(U)`, derivatives taken within `D`. -/
theorem ofSymmetrizer_isClassicalSolution_iff {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} :
    (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).IsClassicalSolution D U ↔
      UniqueDiffOn ℝ D ∧ ContDiffOn ℝ 1 U D ∧ MapsTo U D G ∧
        ∀ z ∈ D, (fderivWithin ℝ U D z (1, 0)).ofLp +
          ∑ i, M i (U z) *ᵥ (fderivWithin ℝ U D z (0, EuclideanSpace.single i 1)).ofLp =
            (f (U z)).ofLp :=
  isClassicalSolution_iff_of_factor _
    (spaceCoefficient_ofSymmetrizer_eq_mul G hG S M f hS hM hf hSpos hSM)
    (source_ofSymmetrizer_eq_mulVec G hG S M f hS hM hf hSpos hSM)

/-- At a state of `G`, the symbol of the system built from a symmetrizer is
`S (ζ₀ + Σᵢ ζᵢ Mⁱ)`. -/
theorem ofSymmetrizer_symbol {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ G)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (ofSymmetrizer G hG S M f hS hM hf hSpos hSM).symbol u ζ =
      S u * (ζ (1, 0) • 1 + ∑ i, ζ (0, EuclideanSpace.single i 1) • M i u) := by
  rw [symbol_eq_timeCoefficient_mul _
    (spaceCoefficient_ofSymmetrizer_eq_mul G hG S M f hS hM hf hSpos hSM),
    ofSymmetrizer_timeCoefficient, indicator_of_mem hu]

end Symmetrizer

end QuasilinearSystem

end TauCeti
