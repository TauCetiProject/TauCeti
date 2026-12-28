/-
Copyright (c) 2026 Jin-Cheng Guu, Leonardo Rastelli and Fedor K. Popov.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu, Leonardo Rastelli, Fedor K. Popov
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Jacobi
public import TauCeti.Algebra.Vertex.Module.Quotient
public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic
public import Mathlib.Basic.Complex.Basic

/-!
# Generated and quotient exponent weak modules

The least coefficient-stable subspace containing a seed is the native all-mode
stable closure of its linear span. Quotients use the same linear quotient and
the full weak-module dictionary, including vacuum, regularity and Jacobi.
The canonical projection and its unique factorization retain their linear maps.

The source is Popov and Rastelli, *Vertex Operator Algebras in Lean*, v1.1,
Definitions 12.1 and 12.14, printed pages 569–570 and 583, and the submodule
discussion on pages 580–581. Supplied homogeneous generators and lowest-support
conditions are transported without asserting existence of generators or a
nonzero bottom. The cyclic discussions on pages 608–609 and 615 have additional
assumptions, including C₂-cofiniteness, which are not assumed here.
The maintained WeakModule, OrdinaryExact, ZeroModeMult and
ABDWeakAdmissibleEigenCyclic sources at commit
72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1 motivated the comparison.
The original book credits Claude (Anthropic).
Tau Ceti integration aided by Muse Spark and Codex.
-/

public section
noncomputable section

namespace TauCeti.VertexCoefficientComparison

open scoped VertexOperator

section Stability

variable {R V M : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid M] [Module R M]

/-- Stability under every exponent coefficient, on the original carrier. -/
def IsCoefficientStable (Y : StateCoefficients R V M) (P : Submodule R M) : Prop :=
  ∀ a j x, x ∈ P → Y a j x ∈ P

/-- The least coefficient-stable subspace containing an initial linear subspace. -/
def coefficientStableClosure (Y : StateCoefficients R V M) (P : Submodule R M) :
    Submodule R M :=
  sInf {Q | P ≤ Q ∧ IsCoefficientStable Y Q}

end Stability

section Weak

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M]

variable (A : FormalVertexAxioms R V) (Y : StateCoefficients R V M)
  (hR : IsRegular Y) (hV : HasExponentVacuum A Y) (hJ : HasExponentJacobi A Y)

/-- Exponent stability is exactly native all-integer mode stability. -/
theorem isCoefficientStable_iff (P : Submodule R M) :
    IsCoefficientStable Y P ↔ (toNativeWeakModule A Y hR hV hJ).IsStable P := by
  constructor
  · intro h
    rw [FormalVertexAxioms.WeakModule.isStable_iff]
    intro a n x hx
    simpa only [toNativeWeakModule_field, ncoeff_toNativeFields] using h a (-n - 1) x hx
  · intro h a j x hx
    have hj : -(-j - 1) - 1 = j := by omega
    simpa only [toNativeWeakModule_field, ncoeff_toNativeFields, hj] using
      ((toNativeWeakModule A Y hR hV hJ).isStable_iff P).mp h a (-j - 1) x hx

/-- The two least stable carriers agree for every initial subspace. -/
theorem coefficientStableClosure_eq_native (P : Submodule R M) :
    coefficientStableClosure Y P = (toNativeWeakModule A Y hR hV hJ).stableClosure P := by
  ext x
  rw [coefficientStableClosure, Submodule.mem_sInf,
    FormalVertexAxioms.WeakModule.mem_stableClosure_iff]
  constructor
  · intro hx Q hp hQ
    exact hx Q ⟨hp, (isCoefficientStable_iff A Y hR hV hJ Q).mpr hQ⟩
  · intro hx Q hQ
    exact hx Q hQ.1 ((isCoefficientStable_iff A Y hR hV hJ Q).mp hQ.2)

/-- Full exponent weak data on the actual linear quotient by a stable carrier. -/
def quotientExponentCoefficients (P : Submodule R M) (hP : IsCoefficientStable Y P) :
    {Z : StateCoefficients R V (M ⧸ P) //
      IsRegular Z ∧ HasExponentVacuum A Z ∧ HasExponentJacobi A Z} :=
  (exponentCoefficientsEquivWeakModule A).symm
    ((toNativeWeakModule A Y hR hV hJ).quotient P
      ((isCoefficientStable_iff A Y hR hV hJ P).mp hP))

/-- The complete structure round trip recovers the native quotient, not just its fields. -/
theorem quotientExponentCoefficients_toNative (P : Submodule R M)
    (hP : IsCoefficientStable Y P) :
    exponentCoefficientsEquivWeakModule A (quotientExponentCoefficients A Y hR hV hJ P hP) =
      (toNativeWeakModule A Y hR hV hJ).quotient P
        ((isCoefficientStable_iff A Y hR hV hJ P).mp hP) :=
  (exponentCoefficientsEquivWeakModule A).apply_symm_apply _

/-- Every exponent coefficient commutes with the canonical projection on every representative. -/
theorem quotientExponentCoefficients_mkQ (P : Submodule R M)
    (hP : IsCoefficientStable Y P) (a : V) (j : ℤ) (x : M) :
    (quotientExponentCoefficients A Y hR hV hJ P hP).val a j (P.mkQ x) =
      P.mkQ (Y a j x) := by
  have hj : -(-j - 1) - 1 = j := by omega
  simp only [quotientExponentCoefficients, exponentCoefficientsEquivWeakModule_symm_apply_val,
    LinearMap.toVertexExponentCoefficients_apply, VertexOperator.coeff_eq_ncoeff,
    FormalVertexAxioms.WeakModule.quotient_field_apply, Submodule.mkQ_apply,
    VertexOperator.ncoeff_quotient_mk_apply, toNativeWeakModule_field, ncoeff_toNativeFields, hj]

section UniversalProperty

variable {N : Type*} [AddCommGroup N] [Module R N]
  (Z : {Z : StateCoefficients R V N //
    IsRegular Z ∧ HasExponentVacuum A Z ∧ HasExponentJacobi A Z})

/-- Every coefficient-intertwining map has the same unique quotient factorization and kernel
premise as its native counterpart. The factor is the canonical linear quotient lift. -/
theorem coefficient_quotient_existsUnique (P : Submodule R M) (hP : IsCoefficientStable Y P)
    (f : M →ₗ[R] N) (hf : ∀ a j x, f (Y a j x) = Z.val a j (f x)) :
    P ≤ LinearMap.ker f ↔
      ∃! g : (M ⧸ P) →ₗ[R] N,
        (∀ a j q, g ((quotientExponentCoefficients A Y hR hV hJ P hP).val a j q) =
          Z.val a j (g q)) ∧ g ∘ₗ P.mkQ = f := by
  constructor
  · intro hker
    let B := toNativeWeakModule A Y hR hV hJ
    let C := exponentCoefficientsEquivWeakModule A Z
    let F := exponentHomEquivNative A B C ⟨f, by
      simpa only [B, C, toNativeWeakModule_field,
        exponentCoefficientsEquivWeakModule_apply_field,
        LinearMap.toVertexExponentCoefficients_toNativeFields] using hf⟩
    have hF : F.toLinearMap = f := exponentHomEquivNative_apply_toLinearMap A B C _
    have hkerF : P ≤ LinearMap.ker F.toLinearMap := by rwa [hF]
    let g := (F.quotientLift P ((isCoefficientStable_iff A Y hR hV hJ P).mp hP) hkerF).toLinearMap
    have hg : g ∘ₗ P.mkQ = f := by
      ext x
      simp only [g, FormalVertexAxioms.WeakModule.Hom.toLinearMap_quotientLift,
        hF, LinearMap.comp_apply,
        Submodule.mkQ_apply, Submodule.liftQ_apply]
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · intro a j q
      obtain ⟨x, rfl⟩ := P.mkQ_surjective q
      rw [quotientExponentCoefficients_mkQ]
      simpa only [g, FormalVertexAxioms.WeakModule.Hom.toLinearMap_quotientLift,
        hF, Submodule.mkQ_apply,
        Submodule.liftQ_apply] using hf a j x
    · exact hg
    · intro g' hg'
      apply P.linearMap_qext
      exact hg'.2.trans hg.symm
  · rintro ⟨g, hg, -⟩ x hx
    have hzero : P.mkQ x = 0 := by
      exact (Submodule.Quotient.mk_eq_zero P).mpr hx
    have h := DFunLike.congr_fun hg.2 x
    simpa only [LinearMap.comp_apply, hzero, map_zero, LinearMap.mem_ker] using h.symm

end UniversalProperty

end Weak

section SuppliedGenerators

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  (A : VertexOperatorAlgebraAxioms ℂ V) (Y : StateCoefficients ℂ V M)
  (hR : IsRegular Y) (hV : HasExponentVacuum A.toFormalVertexAxioms Y)
  (hJ : HasExponentJacobi A.toFormalVertexAxioms Y)

/-- Given generators keep their generation, homogeneous weights, specified lowest support and
separate nonzero-bottom condition. This applies in particular to any supplied finite seed;
finiteness is not needed for the transport itself. -/
theorem suppliedLowestGenerators_iff (S : Set M) (μ : M → ℂ)
    (W : ℂ → Submodule ℂ M) (h : ℂ) (requireBottom : Prop) :
    (coefficientStableClosure Y (Submodule.span ℂ S) = ⊤ ∧
      (∀ x ∈ S, x ∈ W (μ x) ∧ Y A.conformalVector (-2) x = μ x • x) ∧
      (∀ α, W α ≠ ⊥ → ∃ n : ℕ, α = h + n) ∧ (requireBottom → W h ≠ ⊥)) ↔
    ((toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).stableClosure
        (Submodule.span ℂ S) = ⊤ ∧
      (∀ x ∈ S, x ∈ W (μ x) ∧
        (toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).L 0 x = μ x • x) ∧
      (∀ α, W α ≠ ⊥ → ∃ n : ℕ, α = h + n) ∧ (requireBottom → W h ≠ ⊥)) := by
  rw [coefficientStableClosure_eq_native A.toFormalVertexAxioms Y hR hV hJ]
  simp only [FormalVertexAxioms.WeakModule.L_def, toNativeWeakModule_field,
    ncoeff_toNativeFields]
  norm_num

end SuppliedGenerators

end TauCeti.VertexCoefficientComparison
