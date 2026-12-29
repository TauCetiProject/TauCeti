/-
Copyright (c) 2026 Jin-Cheng Guu, Leonardo Rastelli and Fedor K. Popov.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu, Leonardo Rastelli, Fedor K. Popov
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Jacobi
public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.DirectSum.Internal

/-!
# Conformal spectral comparison of weak modules

The exponent −2 coefficient of the same conformal vector is the native `L(0)`
endomorphism. Its actual eigenspaces and maximal generalized eigenspaces therefore
agree in both presentations. The weak-module equivalence restricts to the same
finite-piece and global real-part lower-bound conditions, for ordinary and
generalized spectral decompositions. The global bound implies native ordinary
per-coset truncation; the converse is not asserted.

The source conventions and finite-support argument are from Fedor Popov and
Leonardo Rastelli, *Vertex Operator Algebras in Lean*, v1.1, Definitions 12.5 and
12.8 and Theorem 12.9(i), printed pages 574 and 577–579. The original book credits
Claude (Anthropic). The maintained source at commit
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1` is Apache-2.0:
`VOA/Maintained/Modules/Modules/WeakModule.lean` and `LogVModule.lean`.
The comparison reuses Tau Ceti's native weak-module, eigenspace separation and
all-mode morphism APIs. We deeply thank the original authors for their work.
Tau Ceti integration aided by Muse Spark, Codex, and Claude.
-/

public section
noncomputable section

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator BigOperators

section ConformalOperator

variable {K V M : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]

/-- With the same conformal vector, exponent −2 is exactly the native `L(0)` operator. -/
@[simp]
theorem toNativeWeakModule_L_zero (A : VertexOperatorAlgebraAxioms K V)
    (Y : StateCoefficients K V M) (hR : IsRegular Y)
    (hV : HasExponentVacuum A.toFormalVertexAxioms Y)
    (hJ : HasExponentJacobi A.toFormalVertexAxioms Y) :
    (toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).L 0 =
      Y A.conformalVector (-2) := by
  simp [FormalVertexAxioms.WeakModule.L_def, toNativeWeakModule_field]

/-- The dictionary identifies the actual weight spaces at every scalar. -/
theorem weightSpace_toNativeWeakModule (A : VertexOperatorAlgebraAxioms K V)
    (Y : StateCoefficients K V M) (hR : IsRegular Y)
    (hV : HasExponentVacuum A.toFormalVertexAxioms Y)
    (hJ : HasExponentJacobi A.toFormalVertexAxioms Y) (α : K) :
    (toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).weightSpace α =
      (Y A.conformalVector (-2)).eigenspace α := by
  rw [FormalVertexAxioms.WeakModule.weightSpace_def, toNativeWeakModule_L_zero]

/-- Every generalized exponent, including the maximal exponent `⊤`, is preserved. -/
theorem genEigenspace_toNativeWeakModule (A : VertexOperatorAlgebraAxioms K V)
    (Y : StateCoefficients K V M) (hR : IsRegular Y)
    (hV : HasExponentVacuum A.toFormalVertexAxioms Y)
    (hJ : HasExponentJacobi A.toFormalVertexAxioms Y) (α : K) (k : ℕ∞) :
    ((toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).L 0).genEigenspace α k =
      (Y A.conformalVector (-2)).genEigenspace α k := by
  rw [toNativeWeakModule_L_zero]

/-- The inverse dictionary recovers `L(0)` as exponent −2, on the original carrier. -/
theorem conformalCoefficient_toVertexExponentCoefficients
    {A : VertexOperatorAlgebraAxioms K V} (B : A.WeakModule M) :
    B.field.toVertexExponentCoefficients A.conformalVector (-2) = B.L 0 := by
  simp [LinearMap.toVertexExponentCoefficients_apply, VertexOperator.coeff_eq_ncoeff,
    FormalVertexAxioms.WeakModule.L_def]

/-- A spanning source family lying in the matching spectral pieces is the full native family.
At `k = ⊤` this identifies the source logarithmic grading with maximal generalized weights.
Neither finite dimensions nor a lower bound is needed for this identification. -/
theorem source_piece_eq_native_genEigenspace (A : VertexOperatorAlgebraAxioms K V)
    (Y : StateCoefficients K V M) (hR : IsRegular Y)
    (hV : HasExponentVacuum A.toFormalVertexAxioms Y)
    (hJ : HasExponentJacobi A.toFormalVertexAxioms Y)
    (W : K → Submodule K M) (k : ℕ∞)
    (hW : ∀ α, W α ≤ (Y A.conformalVector (-2)).genEigenspace α k)
    (htop : ⨆ α, W α = ⊤) (α : K) :
    W α = ((toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).L 0).genEigenspace α k := by
  rw [toNativeWeakModule_L_zero]
  exact ((Y A.conformalVector (-2)).genEigenspace_eq_of_iSup_eq_top
    hW htop Function.injective_id α).symm

end ConformalOperator

section ComplexSpectrum

variable {V M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]

/-- The source's internal finite-piece spectral condition, retaining its global bound.
`k = 1` gives ordinary pieces and `k = ⊤` gives full maximal generalized pieces. -/
structure HasFiniteBoundedSpectrum (T : Module.End ℂ M) (k : ℕ∞) : Prop where
  /-- Every vector has a unique finite-support decomposition in actual spectral pieces. -/
  isInternal : DirectSum.IsInternal (fun α ↦ T.genEigenspace α k)
  /-- Each actual piece is finite-dimensional. -/
  finiteDimensional (α : ℂ) : FiniteDimensional ℂ (T.genEigenspace α k)
  /-- The same global real-part bound used by the source. -/
  boundedBelow : BddBelow (Complex.re '' {α : ℂ | T.genEigenspace α k ≠ ⊥})

/-- The actual spectral class is precisely the source class with a chosen internal family.
The finite dimensions and the single global real-part bound are transported along equality
of the chosen pieces with the full spectral pieces. At `k = 1` this is the ordinary source
class, and at `k = ⊤` it is the logarithmic source class. -/
theorem finiteBoundedSpectrum_iff_exists_source_family (T : Module.End ℂ M) (k : ℕ∞) :
    HasFiniteBoundedSpectrum T k ↔
      ∃ W : ℂ → Submodule ℂ M, DirectSum.IsInternal W ∧
        (∀ α, W α ≤ T.genEigenspace α k) ∧
        (∀ α, FiniteDimensional ℂ (W α)) ∧ BddBelow (Complex.re '' {α : ℂ | W α ≠ ⊥}) := by
  constructor
  · intro h
    exact ⟨_, h.isInternal, fun _ ↦ le_rfl, h.finiteDimensional, h.boundedBelow⟩
  · rintro ⟨W, hI, hW, hfin, hbound⟩
    have hEq : W = fun α ↦ T.genEigenspace α k := by
      funext α
      exact (T.genEigenspace_eq_of_iSup_eq_top hW hI.submodule_iSup_eq_top
        Function.injective_id α).symm
    rw [hEq] at hI hfin hbound
    exact ⟨hI, hfin, hbound⟩

/-- A global bound on a spectral family implies its per-coset truncation condition. -/
theorem exists_add_eq_bot_of_bddBelow (W : ℂ → Submodule ℂ M)
    (h : BddBelow (Complex.re '' {α : ℂ | W α ≠ ⊥})) (α : ℂ) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n < n₀ → W (α + n) = ⊥ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨n₀, hn₀⟩ := exists_int_lt (b - α.re)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  by_contra hne
  have hbound := hb ⟨α + n, hne, rfl⟩
  have hn' : (n : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn
  have hre : (α + (n : ℂ)).re = α.re + (n : ℝ) := by simp
  rw [hre] at hbound
  linarith

/-- Source ordinary spectral conditions give the native ordinary condition with the same pieces. -/
theorem HasFiniteBoundedSpectrum.isOrdinary {A : VertexOperatorAlgebraAxioms ℂ V}
    {B : A.WeakModule M} (h : HasFiniteBoundedSpectrum (B.L 0) 1) : B.IsOrdinary := by
  have hweight : B.weightSpace = fun α ↦ (B.L 0).genEigenspace α 1 :=
    funext B.weightSpace_def
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hweight] using h.isInternal.submodule_iSup_eq_top
  · intro α
    rw [FormalVertexAxioms.WeakModule.weightSpace_def]
    exact h.finiteDimensional α
  · exact exists_add_eq_bot_of_bddBelow B.weightSpace
      (by simpa only [hweight] using h.boundedBelow)

/-- Native ordinariness agrees with the source class precisely when the global bound is retained. -/
theorem finiteBoundedSpectrum_one_iff {A : VertexOperatorAlgebraAxioms ℂ V}
    (B : A.WeakModule M) :
    HasFiniteBoundedSpectrum (B.L 0) 1 ↔
      B.IsOrdinary ∧ BddBelow (Complex.re '' {α : ℂ | B.weightSpace α ≠ ⊥}) := by
  classical
  have hweight : B.weightSpace = fun α ↦ (B.L 0).genEigenspace α 1 :=
    funext B.weightSpace_def
  constructor
  · intro h
    refine ⟨h.isOrdinary, ?_⟩
    simpa only [hweight] using h.boundedBelow
  · rintro ⟨hB, hbound⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hweight] using hB.isInternal
    · intro α
      have hfin := hB.finiteDimensional_weightSpace α
      rw [FormalVertexAxioms.WeakModule.weightSpace_def] at hfin
      exact hfin
    · simpa only [hweight] using hbound

/-- The full weak dictionary restricts in both directions to finite bounded spectral classes.
At `k = 1` the native class is ordinary with the source global bound; at `k = ⊤` it is
the generalized class of actual maximal generalized eigenspaces. -/
def exponentCoefficientsEquivSpectralWeakModule (A : VertexOperatorAlgebraAxioms ℂ V)
    (k : ℕ∞) :
    {Y : {Y : StateCoefficients ℂ V M // IsRegular Y ∧
        HasExponentVacuum A.toFormalVertexAxioms Y ∧
        HasExponentJacobi A.toFormalVertexAxioms Y} //
      HasFiniteBoundedSpectrum (Y.val A.conformalVector (-2)) k} ≃
    {B : A.WeakModule M // HasFiniteBoundedSpectrum (B.L 0) k} :=
  (exponentCoefficientsEquivWeakModule A.toFormalVertexAxioms).subtypeEquiv fun Y ↦ by
    have hEq : exponentCoefficientsEquivWeakModule A.toFormalVertexAxioms Y =
        toNativeWeakModule A.toFormalVertexAxioms Y.val Y.property.1
          Y.property.2.1 Y.property.2.2 := by
      apply FormalVertexAxioms.WeakModule.ext
      rw [exponentCoefficientsEquivWeakModule_apply_field, toNativeWeakModule_field]
    rw [hEq, toNativeWeakModule_L_zero]

end ComplexSpectrum

section SpectralProjections

variable {K V M N : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {A : VertexOperatorAlgebraAxioms K V}

/-- All-mode maps commute with the existing projections of actual spectral decompositions.
The component is taken in the finite-support direct sum, with no grading-map axiom. -/
theorem homogeneousComponent_naturality {B : A.WeakModule M} {C : A.WeakModule N}
    (f : FormalVertexAxioms.WeakModule.Hom B C) (k : ℕ∞)
    [DecidableEq K]
    [DirectSum.Decomposition (fun α ↦ (B.L 0).genEigenspace α k)]
    [DirectSum.Decomposition (fun α ↦ (C.L 0).genEigenspace α k)] (α : K) :
    f.toLinearMap ∘ₗ TauCeti.homogeneousComponent (fun β ↦ (B.L 0).genEigenspace β k) α =
      TauCeti.homogeneousComponent (fun β ↦ (C.L 0).genEigenspace β k) α ∘ₗ
        f.toLinearMap := by
  ext x
  simp only [LinearMap.comp_apply, TauCeti.homogeneousComponent_apply]
  exact DirectSum.map_decompose_shift (fun β ↦ (B.L 0).genEigenspace β k)
    (fun β ↦ (C.L 0).genEigenspace β k) f.toLinearMap.toAddMonoidHom
    id Function.injective_id (fun β _ hx ↦ f.mapsTo_genEigenspace_L_zero β k hx) α x

end SpectralProjections

end TauCeti.VertexCoefficientComparison
