/-
Copyright (c) 2026 Jin-Cheng Guu, Leonardo Rastelli and Fedor K. Popov.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu, Leonardo Rastelli, Fedor K. Popov
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Jacobi
public import TauCeti.Algebra.Vertex.Module.Ordinary.Basic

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

variable {Y : StateCoefficients R V M}

/-- Coefficient stability says that every coefficient endomorphism maps the subspace into
itself. -/
theorem isCoefficientStable_iff_le_comap (P : Submodule R M) :
    IsCoefficientStable Y P ↔ ∀ a j, P ≤ P.comap (Y a j) :=
  Iff.rfl

/-- A vector lies in the generated coefficient-stable subspace exactly when it lies in every
coefficient-stable subspace containing the initial subspace. -/
theorem mem_coefficientStableClosure_iff (P : Submodule R M) (x : M) :
    x ∈ coefficientStableClosure Y P ↔
      ∀ Q : Submodule R M, P ≤ Q → IsCoefficientStable Y Q → x ∈ Q := by
  rw [coefficientStableClosure, Submodule.mem_sInf]
  exact ⟨fun hx Q hP hQ ↦ hx Q ⟨hP, hQ⟩, fun hx Q hQ ↦ hx Q hQ.1 hQ.2⟩

/-- The generated coefficient-stable subspace contains its initial subspace. -/
theorem le_coefficientStableClosure (P : Submodule R M) :
    P ≤ coefficientStableClosure Y P :=
  le_sInf fun _ hQ ↦ hQ.1

/-- Every exponent coefficient preserves the generated coefficient-stable subspace. -/
theorem isCoefficientStable_coefficientStableClosure (P : Submodule R M) :
    IsCoefficientStable Y (coefficientStableClosure Y P) := by
  intro a j x hx
  rw [mem_coefficientStableClosure_iff] at hx ⊢
  exact fun Q hP hQ ↦ hQ a j x (hx Q hP hQ)

/-- Minimality: the generated coefficient-stable subspace lies in a coefficient-stable `Q`
exactly when the initial subspace does. -/
theorem coefficientStableClosure_le_iff (P Q : Submodule R M) (hQ : IsCoefficientStable Y Q) :
    coefficientStableClosure Y P ≤ Q ↔ P ≤ Q :=
  ⟨(le_coefficientStableClosure P).trans, fun hP ↦ sInf_le ⟨hP, hQ⟩⟩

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
@[simp]
theorem quotientExponentCoefficients_toNative (P : Submodule R M)
    (hP : IsCoefficientStable Y P) :
    exponentCoefficientsEquivWeakModule A (quotientExponentCoefficients A Y hR hV hJ P hP) =
      (toNativeWeakModule A Y hR hV hJ).quotient P
        ((isCoefficientStable_iff A Y hR hV hJ P).mp hP) :=
  (exponentCoefficientsEquivWeakModule A).apply_symm_apply _

/-- Every exponent coefficient commutes with the canonical projection on every representative. -/
@[simp]
theorem quotientExponentCoefficients_mk (P : Submodule R M)
    (hP : IsCoefficientStable Y P) (a : V) (j : ℤ) (x : M) :
    (quotientExponentCoefficients A Y hR hV hJ P hP).val a j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Y a j x) := by
  have hj : -(-j - 1) - 1 = j := by omega
  simp only [quotientExponentCoefficients, exponentCoefficientsEquivWeakModule_symm_apply_val,
    LinearMap.toVertexExponentCoefficients_apply, VertexOperator.coeff_eq_ncoeff,
    FormalVertexAxioms.WeakModule.quotient_field_apply,
    VertexOperator.ncoeff_quotient_mk_apply, toNativeWeakModule_field, ncoeff_toNativeFields, hj]

/-- The representative equation through the bundled projection `P.mkQ`. -/
theorem quotientExponentCoefficients_mkQ (P : Submodule R M)
    (hP : IsCoefficientStable Y P) (a : V) (j : ℤ) (x : M) :
    (quotientExponentCoefficients A Y hR hV hJ P hP).val a j (P.mkQ x) =
      P.mkQ (Y a j x) := by
  simp only [Submodule.mkQ_apply, quotientExponentCoefficients_mk]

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
    let G := F.quotientLift P ((isCoefficientStable_iff A Y hR hV hJ P).mp hP) hkerF
    let g := G.toLinearMap
    have hg : g ∘ₗ P.mkQ = f := by
      simp only [g, G, FormalVertexAxioms.WeakModule.Hom.toLinearMap_quotientLift,
        Submodule.liftQ_mkQ, hF]
    refine ⟨g, ⟨?_, hg⟩, fun g' hg' ↦ P.linearMap_qext (hg'.2.trans hg.symm)⟩
    have hG := ((exponentHomEquivNative A _ C).symm G).property
    simp only [exponentHomEquivNative_symm_apply_val] at hG
    intro a j q
    simpa only [g, quotientExponentCoefficients, exponentCoefficientsEquivWeakModule_symm_apply_val,
      C, exponentCoefficientsEquivWeakModule_apply_field,
      LinearMap.toVertexExponentCoefficients_toNativeFields] using hG a j q
  · rintro ⟨g, hg, -⟩
    simpa only [Submodule.ker_mkQ, hg.2] using LinearMap.ker_le_ker_comp P.mkQ g

end UniversalProperty

end Weak

section SuppliedGenerators

variable {K V M : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M]
  (A : VertexOperatorAlgebraAxioms K V) (Y : StateCoefficients K V M)
  (hR : IsRegular Y) (hV : HasExponentVacuum A.toFormalVertexAxioms Y)
  (hJ : HasExponentJacobi A.toFormalVertexAxioms Y)

/-- Given generators keep their generation, homogeneous weights, specified lowest support and
separate nonzero-bottom condition. This applies in particular to any supplied finite seed;
finiteness is not needed for the transport itself. -/
theorem suppliedHomogeneousGenerators_iff (S : Set M) (μ : M → K)
    (W : K → Submodule K M) (h : K) (requireBottom : Prop) :
    (coefficientStableClosure Y (Submodule.span K S) = ⊤ ∧
      (∀ x ∈ S, x ∈ W (μ x) ∧ Y A.conformalVector (-2) x = μ x • x) ∧
      (∀ α, W α ≠ ⊥ → ∃ n : ℕ, α = h + n) ∧ (requireBottom → W h ≠ ⊥)) ↔
    ((toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).stableClosure
        (Submodule.span K S) = ⊤ ∧
      (∀ x ∈ S, x ∈ W (μ x) ∧
        (toNativeWeakModule A.toFormalVertexAxioms Y hR hV hJ).L 0 x = μ x • x) ∧
      (∀ α, W α ≠ ⊥ → ∃ n : ℕ, α = h + n) ∧ (requireBottom → W h ≠ ⊥)) := by
  rw [coefficientStableClosure_eq_native A.toFormalVertexAxioms Y hR hV hJ]
  simp only [FormalVertexAxioms.WeakModule.L_def, toNativeWeakModule_field,
    ncoeff_toNativeFields]
  norm_num

end SuppliedGenerators

end TauCeti.VertexCoefficientComparison
