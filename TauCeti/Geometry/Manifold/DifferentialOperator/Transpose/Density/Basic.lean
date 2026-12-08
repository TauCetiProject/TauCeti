/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Geometry.Manifold.Density.Regularity
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Existence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner

/-!
# The density transpose of a differential operator

Let `V` and `W` be smooth real vector bundles of finite rank over a manifold `M`, and let
`|Λ|` be the density line of `M` (`TauCeti.DensityBundle`). The *dual-density bundle* of `V` is
`V* ⊗ |Λ| = Hom(V, |Λ|)`: a section `σ` of it pairs with a section `s` of `V` to the density
`x ↦ σ x (s x)`, whose integral `∫ σ(s)` (`TauCeti.integralDensity`) needs no measure, metric or
orientation. A linear operator `Q : Γ(Hom(W, |Λ|)) → Γ(Hom(V, |Λ|))` is a **density transpose** of
`P : Γ(V) → Γ(W)` (`LinearMap.IsDensityTranspose`) when

`∫ σ(P s) = ∫ (Q σ)(s)`

for all smooth sections `s` of `V` and `σ` of `Hom(W, |Λ|)`, one of which has compact support.
This is the operator through which `P` acts on distributional sections of `V`, which are
functionals on the compactly supported sections of `Hom(V, |Λ|)`
(`TauCeti.BundleDistribution`). Unlike the formal adjoint (`LinearMap.IsFormalAdjoint`) it uses no
fibre metric and no measure.

This file proves that, on a σ-compact Hausdorff manifold without boundary, every differential
operator `P : Γ(V) → Γ(W)` of order at most `m`, in Grothendieck's sense
(`TauCeti.differentialOperators`), has a density transpose, which is again a differential operator
of order at most `m` (`LinearMap.exists_isDensityTranspose_of_mem_differentialOperators`). It is
unique (`LinearMap.IsDensityTranspose.unique`), and `LinearMap.densityTranspose P` picks it.
Density transposition reverses composition (`LinearMap.densityTranspose_comp`).

Multiplication by a smooth function is its own density transpose, so the density transpose of a
commutator `[P, a]` is `-[Q, a]`, and that of an iterated commutator `[⋯[P, a], …, a]` is
`[⋯[Q, -a], …, -a]` (`LinearMap.IsDensityTranspose.smulCommutator_pow`). For operators of order
zero, which are `C^∞(M)`-linear, density transposition is pointwise transposition:
`σ x (P s x) = (Q σ) x (s x)` at every point
(`LinearMap.IsDensityTranspose.apply_apply_eq_of_mem_differentialOperators_zero`). Together these
compute the principal symbol of a density transpose
(`TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.PrincipalSymbol`).

## Construction

Choose a smooth Riemannian metric on `M`, with Riemannian density `ρ` and volume measure `dV`
(`TauCeti.riemannianDensity`, `TauCeti.riemannianVolume`), and smooth fibre metrics `g` on `V` and
`h` on `W`. The fibre isomorphism `v ↦ (w ↦ g(v, w) ρ)` of `V` onto `Hom(V, |Λ|)`
(`TauCeti.dualDensityEquiv`) is smooth, and it turns the pairing of densities into the inner
product: `∫ (v ↦ g(t, v) ρ)(s) = ∫ g(t, s) dV`
(`TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection`). Under these
isomorphisms a formal adjoint of `P` for `g`, `h` and `dV`, a differential operator of order at
most `m` (`LinearMap.formalAdjoint_riemannianVolume_mem_differentialOperators`), becomes a density
transpose of `P`. The same identification reduces uniqueness to the fundamental lemma for sections
(`ContMDiffSection.eq_zero_of_forall_integral_inner_eq_zero`). Conversely, after a cutoff by a
bump function, it turns a density transpose into a formal adjoint, so the pointwise description of
formal adjoints of operators of order zero
(`LinearMap.IsFormalAdjoint.inner_apply_eq_of_mem_differentialOperators_zero`) gives that of
density transposes.

## Main definitions

* `LinearMap.IsDensityTranspose P Q`: `Q` is a density transpose of `P`.
* `LinearMap.densityTranspose P`: the density transpose of `P`, if there is one, and `0` otherwise.

## Main results

* `LinearMap.exists_isDensityTranspose_of_mem_differentialOperators`: a differential operator of
  order at most `m` has a density transpose of order at most `m`.
* `LinearMap.IsDensityTranspose.unique`: density transposes are unique.
* `LinearMap.IsDensityTranspose.comp`, `LinearMap.densityTranspose_comp`: density transposition
  reverses composition.
* `ContMDiffSection.integrableDensity_apply_apply`: the pairing `σ(t)` of a smooth section with a
  smooth dual-density section is integrable when one of them has compact support.
* `LinearMap.IsDensityTranspose.add`, `.sub`, `.neg`, `.smul`, `.zero`: the algebra of density
  transposes; sums and differences need operators that do not enlarge supports.
  `LinearMap.densityTranspose_neg`, `LinearMap.densityTranspose_smul` and
  `LinearMap.densityTranspose_zero` are the corresponding equations for `densityTranspose`.
* `LinearMap.isDensityTranspose_lsmul`, `LinearMap.densityTranspose_lsmul`: multiplication by a
  smooth function is its own density transpose.
* `LinearMap.IsDensityTranspose.smulCommutator`, `LinearMap.IsDensityTranspose.smulCommutator_pow`:
  the density transpose of `[P, a]` is `-[Q, a]`, and that of the `j`-fold commutator
  `[⋯[P, a], …, a]` is `[⋯[Q, -a], …, -a]`.
* `LinearMap.IsDensityTranspose.apply_apply_eq_of_mem_differentialOperators_zero`: a density
  transpose of an operator of order zero is a pointwise transpose.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distribution densities, and the transpose of a differential operator on a
  manifold).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Chapter 16
  (densities).
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle F'' U] [VectorBundle ℝ F'' U]

/-! ### Density transposes -/

/-- A linear operator `Q : Γ(Hom(W, |Λ|)) → Γ(Hom(V, |Λ|))` is a *density transpose* of
`P : Γ(V) → Γ(W)` if `∫ σ(P s) = ∫ (Q σ)(s)` for all smooth sections `s` of `V` and `σ` of the
dual-density bundle `Hom(W, |Λ|)` one of which has compact support. The integrals are integrals of
densities (`TauCeti.integralDensity`), with no choice of measure or metric. -/
def IsDensityTranspose (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯)
    (Q : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) : Prop :=
  ∀ s σ, IsCompact s.tsupport ∨ IsCompact σ.tsupport →
    integralDensity (fun x ↦ σ x (P s x)) = integralDensity (fun x ↦ Q σ x (s x))

open Classical in
/-- The density transpose of a linear operator `P : Γ(V) → Γ(W)`: an operator
`Q : Γ(Hom(W, |Λ|)) → Γ(Hom(V, |Λ|))` with `∫ σ(P s) = ∫ (Q σ)(s)` whenever `s` or `σ` has compact
support (`LinearMap.IsDensityTranspose`), if there is one, and `0` otherwise. On a σ-compact
Hausdorff manifold it is unique (`LinearMap.IsDensityTranspose.unique`), and without boundary every
differential operator has one
(`LinearMap.isDensityTranspose_densityTranspose_of_mem_differentialOperators`). -/
def densityTranspose (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯) :
    Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ :=
  if h : ∃ Q, P.IsDensityTranspose Q then h.choose else 0

variable {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}
  {Q Q₁ Q₂ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
    Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯}

/-- Unfolding `LinearMap.IsDensityTranspose`: `Q` is a density transpose of `P` if and only if
`∫ σ(P s) = ∫ (Q σ)(s)` whenever `s` or `σ` has compact support. -/
theorem isDensityTranspose_iff : P.IsDensityTranspose Q ↔
    ∀ s σ, IsCompact s.tsupport ∨ IsCompact σ.tsupport →
      integralDensity (fun x ↦ σ x (P s x)) = integralDensity (fun x ↦ Q σ x (s x)) :=
  Iff.rfl

/-- Integration by parts against a density transpose: if `Q` is a density transpose of `P`, then
`∫ σ(P s) = ∫ (Q σ)(s)` whenever `s` or `σ` has compact support. -/
theorem IsDensityTranspose.integralDensity_eq (h : P.IsDensityTranspose Q)
    (s : Cₛ^∞⟮I; F, V⟯) (σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯)
    (hsσ : IsCompact s.tsupport ∨ IsCompact σ.tsupport) :
    integralDensity (fun x ↦ σ x (P s x)) = integralDensity (fun x ↦ Q σ x (s x)) :=
  h s σ hsσ

/-- An operator without a density transpose has density transpose `0` by convention. -/
theorem densityTranspose_eq_zero_of_not_exists (h : ¬∃ Q, P.IsDensityTranspose Q) :
    P.densityTranspose = 0 := by
  simp only [densityTranspose, h, ↓reduceDIte]

/-- If `P` has a density transpose, then `LinearMap.densityTranspose P` is one. -/
theorem IsDensityTranspose.isDensityTranspose_densityTranspose (h : P.IsDensityTranspose Q) :
    P.IsDensityTranspose P.densityTranspose := by
  have h' : ∃ Q, P.IsDensityTranspose Q := ⟨Q, h⟩
  simp only [densityTranspose, h', ↓reduceDIte]
  exact h'.choose_spec

/-- **Density transposition reverses composition.** If `Q` is a density transpose of `P` and `S`
one of `R`, and neither `P` nor `S` enlarges supports, then `Q ∘ S` is a density transpose of
`R ∘ P`. -/
theorem IsDensityTranspose.comp {R : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F'', U⟯}
    {S : Cₛ^∞⟮I; F'' →L[ℝ] ℝ, fun x ↦ U x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯}
    (hR : R.IsDensityTranspose S) (hP : P.IsDensityTranspose Q)
    (hPs : ∀ s, (P s).tsupport ⊆ s.tsupport) (hSs : ∀ σ, (S σ).tsupport ⊆ σ.tsupport) :
    (R ∘ₗ P).IsDensityTranspose (Q ∘ₗ S) := fun s σ hsσ ↦
  (hR (P s) σ (hsσ.imp (·.of_isClosed_subset (P s).isClosed_tsupport (hPs s)) _root_.id)).trans
    (hP s (S σ) (hsσ.imp _root_.id (·.of_isClosed_subset (S σ).isClosed_tsupport (hSs σ))))

/-! ### Algebra of density transposes -/

section Algebra

omit [FiberBundle F V] [VectorBundle ℝ F V] in
/-- The pairing `x ↦ σ x (t x)` of a smooth section `t` of `W` with a smooth section `σ` of its
dual-density bundle `Hom(W, |Λ|)` is an integrable density when `t` or `σ` has compact support. -/
theorem _root_.ContMDiffSection.integrableDensity_apply_apply (t : Cₛ^∞⟮I; F', W⟯)
    (σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯)
    (h : IsCompact t.tsupport ∨ IsCompact σ.tsupport) :
    IntegrableDensity (fun x ↦ σ x (t x)) := by
  refine RoughDensity.integrableDensity_of_contMDiff_section
    (σ.contMDiff.clm_bundle_apply t.contMDiff) ?_
  rcases h with h | h
  · exact h.of_isClosed_subset (isClosed_tsupport _)
      (t.tsupport_clm_apply_subset (G := Density E (Module.finrank ℝ E)) _)
  · exact h.of_isClosed_subset (isClosed_tsupport _) (σ.closure_clm_section_apply_ne_zero_subset t)

/-- If `P` does not enlarge supports, then the density `σ(P s)` is integrable whenever `s` or `σ`
has compact support. -/
theorem integrableDensity_apply_apply_left (hP : ∀ s, (P s).tsupport ⊆ s.tsupport)
    {s : Cₛ^∞⟮I; F, V⟯} {σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯}
    (hsσ : IsCompact s.tsupport ∨ IsCompact σ.tsupport) :
    IntegrableDensity (fun x ↦ σ x (P s x)) :=
  (P s).integrableDensity_apply_apply σ
    (hsσ.imp_left (·.of_isClosed_subset (P s).isClosed_tsupport (hP s)))

/-- If `Q` does not enlarge supports, then the density `(Q σ)(s)` is integrable whenever `s` or
`σ` has compact support. -/
theorem integrableDensity_apply_apply_right (hQ : ∀ σ, (Q σ).tsupport ⊆ σ.tsupport)
    {s : Cₛ^∞⟮I; F, V⟯} {σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯}
    (hsσ : IsCompact s.tsupport ∨ IsCompact σ.tsupport) :
    IntegrableDensity (fun x ↦ Q σ x (s x)) :=
  s.integrableDensity_apply_apply (Q σ)
    (hsσ.imp_right (·.of_isClosed_subset (Q σ).isClosed_tsupport (hQ σ)))

/-- The zero operator is a density transpose of the zero operator. -/
protected theorem IsDensityTranspose.zero :
    (0 : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).IsDensityTranspose 0 := fun s σ _ ↦ by
  simp

/-- Density transposition commutes with negation. -/
theorem IsDensityTranspose.neg (h : P.IsDensityTranspose Q) : (-P).IsDensityTranspose (-Q) :=
  fun s σ hsσ ↦ by
    have hl : (fun x ↦ σ x ((-P) s x)) = -fun x ↦ σ x (P s x) := by
      ext1 x; simp
    have hr : (fun x ↦ (-Q) σ x (s x)) = -fun x ↦ Q σ x (s x) := by
      ext1 x; simp
    rw [hl, hr, integralDensity_neg, integralDensity_neg, h s σ hsσ]

/-- Density transposition commutes with scalar multiplication. -/
theorem IsDensityTranspose.smul (h : P.IsDensityTranspose Q) (c : ℝ) :
    (c • P).IsDensityTranspose (c • Q) := fun s σ hsσ ↦ by
  have hl : (fun x ↦ σ x ((c • P) s x)) = c • fun x ↦ σ x (P s x) := by
    ext1 x; simp
  have hr : (fun x ↦ (c • Q) σ x (s x)) = c • fun x ↦ Q σ x (s x) := by
    ext1 x; simp
  rw [hl, hr, integralDensity_smul, integralDensity_smul, h s σ hsσ]

/-- Density transposition is additive on operators that do not enlarge supports. -/
theorem IsDensityTranspose.add {P₁ P₂ : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}
    {Q₁ Q₂ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯}
    (h₁ : P₁.IsDensityTranspose Q₁) (h₂ : P₂.IsDensityTranspose Q₂)
    (hP₁ : ∀ s, (P₁ s).tsupport ⊆ s.tsupport) (hP₂ : ∀ s, (P₂ s).tsupport ⊆ s.tsupport)
    (hQ₁ : ∀ σ, (Q₁ σ).tsupport ⊆ σ.tsupport) (hQ₂ : ∀ σ, (Q₂ σ).tsupport ⊆ σ.tsupport) :
    (P₁ + P₂).IsDensityTranspose (Q₁ + Q₂) := fun s σ hsσ ↦ by
  have hl : (fun x ↦ σ x ((P₁ + P₂) s x)) =
      (fun x ↦ σ x (P₁ s x)) + fun x ↦ σ x (P₂ s x) := by
    ext1 x; simp
  have hr : (fun x ↦ (Q₁ + Q₂) σ x (s x)) =
      (fun x ↦ Q₁ σ x (s x)) + fun x ↦ Q₂ σ x (s x) := by
    ext1 x; simp
  rw [hl, hr, integralDensity_add (integrableDensity_apply_apply_left hP₁ hsσ)
      (integrableDensity_apply_apply_left hP₂ hsσ),
    integralDensity_add (integrableDensity_apply_apply_right hQ₁ hsσ)
      (integrableDensity_apply_apply_right hQ₂ hsσ), h₁ s σ hsσ, h₂ s σ hsσ]

/-- Density transposition commutes with subtraction of operators that do not enlarge supports. -/
theorem IsDensityTranspose.sub {P₁ P₂ : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯}
    {Q₁ Q₂ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯}
    (h₁ : P₁.IsDensityTranspose Q₁) (h₂ : P₂.IsDensityTranspose Q₂)
    (hP₁ : ∀ s, (P₁ s).tsupport ⊆ s.tsupport) (hP₂ : ∀ s, (P₂ s).tsupport ⊆ s.tsupport)
    (hQ₁ : ∀ σ, (Q₁ σ).tsupport ⊆ σ.tsupport) (hQ₂ : ∀ σ, (Q₂ σ).tsupport ⊆ σ.tsupport) :
    (P₁ - P₂).IsDensityTranspose (Q₁ - Q₂) := fun s σ hsσ ↦ by
  have hl : (fun x ↦ σ x ((P₁ - P₂) s x)) =
      (fun x ↦ σ x (P₁ s x)) - fun x ↦ σ x (P₂ s x) := by
    ext1 x; simp
  have hr : (fun x ↦ (Q₁ - Q₂) σ x (s x)) =
      (fun x ↦ Q₁ σ x (s x)) - fun x ↦ Q₂ σ x (s x) := by
    ext1 x; simp
  rw [hl, hr, integralDensity_sub (integrableDensity_apply_apply_left hP₁ hsσ)
      (integrableDensity_apply_apply_left hP₂ hsσ),
    integralDensity_sub (integrableDensity_apply_apply_right hQ₁ hsσ)
      (integrableDensity_apply_apply_right hQ₂ hsσ), h₁ s σ hsσ, h₂ s σ hsσ]

/-- **Multiplication by a smooth function is its own density transpose:**
`σ(a s) = (a σ)(s)` pointwise. -/
theorem isDensityTranspose_lsmul (a : C^∞⟮I, M; ℝ⟯) :
    (Algebra.lsmul ℝ ℝ Cₛ^∞⟮I; F, V⟯ a).IsDensityTranspose
      (Algebra.lsmul ℝ ℝ Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ a) :=
  fun s σ _ ↦ congrArg integralDensity <| funext fun x ↦ by simp

/-- **The density transpose of a commutator.** If `Q` is a density transpose of `P` and neither
enlarges supports, then `-[Q, a]` is a density transpose of the commutator `[P, a]` with
multiplication by `a`. -/
theorem IsDensityTranspose.smulCommutator (h : P.IsDensityTranspose Q)
    (hPs : ∀ s, (P s).tsupport ⊆ s.tsupport) (hQs : ∀ σ, (Q σ).tsupport ⊆ σ.tsupport)
    (a : C^∞⟮I, M; ℝ⟯) :
    (TauCeti.smulCommutator ℝ a P).IsDensityTranspose (-TauCeti.smulCommutator ℝ a Q) := by
  -- Multiplication by `a` does not enlarge supports.
  have haV : ∀ s : Cₛ^∞⟮I; F, V⟯, (Algebra.lsmul ℝ ℝ _ a s).tsupport ⊆ s.tsupport :=
    ContMDiffSection.tsupport_smul_function_subset_right a
  have haW : ∀ σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯,
      (Algebra.lsmul ℝ ℝ _ a σ).tsupport ⊆ σ.tsupport :=
    ContMDiffSection.tsupport_smul_function_subset_right a
  have h' := (h.comp (isDensityTranspose_lsmul a) haV hQs).sub
    ((isDensityTranspose_lsmul a).comp h hPs haW)
    (fun s ↦ (hPs _).trans (haV s)) (fun s ↦ (ContMDiffSection.tsupport_smul_function_subset_right
      a _).trans (hPs s))
    (fun σ ↦ (ContMDiffSection.tsupport_smul_function_subset_right a _).trans (hQs σ))
    (fun σ ↦ (hQs _).trans (haW σ))
  convert h' using 1 <;> ext <;> simp [sub_eq_neg_add]

/-- **The density transpose of an iterated commutator.** If `Q` is a density transpose of `P` and
neither enlarges supports, then the `j`-fold commutator `[⋯[Q, -a], …, -a]` is a density transpose
of the `j`-fold commutator `[⋯[P, a], …, a]`. -/
theorem IsDensityTranspose.smulCommutator_pow (h : P.IsDensityTranspose Q)
    (hPs : ∀ s, (P s).tsupport ⊆ s.tsupport) (hQs : ∀ σ, (Q σ).tsupport ⊆ σ.tsupport)
    (a : C^∞⟮I, M; ℝ⟯) (j : ℕ) :
    ((TauCeti.smulCommutator ℝ a ^ j) P).IsDensityTranspose
      ((TauCeti.smulCommutator ℝ (-a) ^ j) Q) := by
  induction j generalizing P Q with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]
    -- The density transpose `-[Q, a]` of `[P, a]` is the commutator `[Q, -a]`.
    have hneg : -TauCeti.smulCommutator ℝ a Q = TauCeti.smulCommutator ℝ (-a) Q := by
      ext σ : 1
      simp only [LinearMap.neg_apply, smulCommutator_apply_apply, neg_smul, map_neg]
      abel
    exact ih (hneg ▸ h.smulCommutator hPs hQs a)
      (tsupport_smulCommutator_section_apply_subset hPs a)
      (tsupport_smulCommutator_section_apply_subset hQs (-a))

end Algebra

/-! ### Transfer to a Riemannian volume -/

section Riemannian

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instIsContinuousRiemannianBundleTangentSpaceTransposeDensity :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

variable [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Under the identification of `V` with its dual-density bundle by a fibre metric and the
Riemannian density, the uniqueness of density transposes is the fundamental lemma for sections. -/
private theorem IsDensityTranspose.unique_of_contMDiffRiemannianMetric
    (gV : ContMDiffRiemannianMetric I ∞ F V) (h₁ : P.IsDensityTranspose Q₁)
    (h₂ : P.IsDensityTranspose Q₂) : Q₁ = Q₂ := by
  ext σ : 1
  set ΦV := dualDensitySectionEquiv gV riemannianDensitySection_ne_zero
  set eV := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gV.toContinuousRiemannianMetric
  suffices eV (ΦV.symm (Q₁ σ)) - eV (ΦV.symm (Q₂ σ)) = 0 by simpa [sub_eq_zero] using this
  refine ContMDiffSection.eq_zero_of_forall_integral_inner_eq_zero
    (μ := riemannianVolume I M) fun s hs ↦ ?_
  obtain ⟨s, rfl⟩ := eV.surjective s
  have hs' : IsCompact s.tsupport := by
    simpa [eV, WithFiberMetric.tsupport_contMDiffSectionEquiv] using hs
  -- Both pairings are `∫ σ(P s)`, by the defining identity of a density transpose.
  have key (Q : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) (h : P.IsDensityTranspose Q) :
      ∫ x, ⟪eV s x, eV (ΦV.symm (Q σ)) x⟫ ∂riemannianVolume I M =
        integralDensity (fun x ↦ σ x (P s x)) := by
    rw [h s σ (.inl hs'), ← ΦV.apply_symm_apply (Q σ),
      integralDensity_dualDensitySectionEquiv_riemannianDensitySection gV (.inr hs'),
      LinearEquiv.symm_apply_apply]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, inner_sub_right]
  rw [integral_sub (ContMDiffSection.integrable_inner (.inl hs))
    (ContMDiffSection.integrable_inner (.inl hs)), key Q₁ h₁, key Q₂ h₂, sub_self]

variable [FiniteDimensional ℝ F'] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)]

omit [ContMDiffVectorBundle ∞ F V I] [T2Space M] in
/-- Under the identifications of `V` and `W` with their dual-density bundles by fibre metrics and
the Riemannian density, a formal adjoint `A` of `P` for the Riemannian volume, read on the copies of
`V` and `W` carrying the metrics, is a density transpose of `P`. -/
private theorem isDensityTranspose_of_isFormalAdjoint (gV : ContMDiffRiemannianMetric I ∞ F V)
    (gW : ContMDiffRiemannianMetric I ∞ F' W) (hP : ∀ s, (P s).tsupport ⊆ s.tsupport)
    {A : Cₛ^∞⟮I; F', WithFiberMetric gW.toContinuousRiemannianMetric⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F, WithFiberMetric gV.toContinuousRiemannianMetric⟯}
    (hAs : ∀ t, (A t).tsupport ⊆ t.tsupport)
    (hA : ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint A
      (riemannianVolume I M)) :
    P.IsDensityTranspose ((dualDensitySectionEquiv gV riemannianDensitySection_ne_zero).toLinearMap
      ∘ₗ (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap ∘ₗ A ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ
      (dualDensitySectionEquiv gW riemannianDensitySection_ne_zero).symm.toLinearMap) := by
  set ΦW := dualDensitySectionEquiv gW riemannianDensitySection_ne_zero
  set eV := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gV.toContinuousRiemannianMetric
  set eW := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gW.toContinuousRiemannianMetric
  intro s σ hsσ
  obtain ⟨t, rfl⟩ := ΦW.surjective σ
  have ht : IsCompact s.tsupport ∨ IsCompact t.tsupport := by
    simpa only [ΦW, tsupport_dualDensitySectionEquiv] using hsσ
  have hAt : IsCompact (eV.symm (A (eW t))).tsupport ∨ IsCompact s.tsupport := by
    refine ht.symm.imp (fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) ?_)
      _root_.id
    simpa [eV, eW, WithFiberMetric.tsupport_contMDiffSectionEquiv_symm,
      WithFiberMetric.tsupport_contMDiffSectionEquiv] using hAs (eW t)
  have hPs : IsCompact t.tsupport ∨ IsCompact (P s).tsupport :=
    ht.symm.imp _root_.id fun h ↦ h.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) (hP s)
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [integralDensity_dualDensitySectionEquiv_riemannianDensitySection gW hPs,
    integralDensity_dualDensitySectionEquiv_riemannianDensitySection gV hAt,
    LinearEquiv.apply_symm_apply]
  calc ∫ x, ⟪eW t x, eW (P s) x⟫ ∂riemannianVolume I M
      = ∫ x, ⟪(eW.toLinearMap ∘ₗ P ∘ₗ eV.symm.toLinearMap) (eV s) x, eW t x⟫
          ∂riemannianVolume I M := by
        simp [real_inner_comm]
    _ = ∫ x, ⟪eV s x, A (eW t) x⟫ ∂riemannianVolume I M :=
        hA.integral_inner_eq
          (by simpa [eV, eW, WithFiberMetric.tsupport_contMDiffSectionEquiv] using ht)
    _ = ∫ x, ⟪A (eW t) x, eV s x⟫ ∂riemannianVolume I M := by
        simp [real_inner_comm]

omit [ContMDiffVectorBundle ∞ F V I] [T2Space M] in
/-- Conversely, under the identifications of `V` and `W` with their dual-density bundles by fibre
metrics and the Riemannian density, a density transpose `Q` of `P`, read on the copies of `V` and
`W` carrying the metrics, is a formal adjoint of `P` for the Riemannian volume, provided `P` does
not enlarge supports and `Q` preserves compact supports. -/
private theorem isFormalAdjoint_of_isDensityTranspose (gV : ContMDiffRiemannianMetric I ∞ F V)
    (gW : ContMDiffRiemannianMetric I ∞ F' W) (hP : ∀ s, (P s).tsupport ⊆ s.tsupport)
    (hQ : ∀ σ, IsCompact σ.tsupport → IsCompact (Q σ).tsupport) (h : P.IsDensityTranspose Q) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gW.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric).toLinearMap ∘ₗ
        (dualDensitySectionEquiv gV riemannianDensitySection_ne_zero).symm.toLinearMap ∘ₗ Q ∘ₗ
        (dualDensitySectionEquiv gW riemannianDensitySection_ne_zero).toLinearMap ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          gW.toContinuousRiemannianMetric).symm.toLinearMap)
      (riemannianVolume I M) := by
  set ΦV := dualDensitySectionEquiv gV riemannianDensitySection_ne_zero
  set ΦW := dualDensitySectionEquiv gW riemannianDensitySection_ne_zero
  set eV := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gV.toContinuousRiemannianMetric
  set eW := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) gW.toContinuousRiemannianMetric
  rw [isFormalAdjoint_iff]
  intro s' t' hst
  obtain ⟨s, rfl⟩ := eV.surjective s'
  obtain ⟨t, rfl⟩ := eW.surjective t'
  have hst' : IsCompact s.tsupport ∨ IsCompact t.tsupport := by
    simpa [eV, eW, WithFiberMetric.tsupport_contMDiffSectionEquiv] using hst
  set u := ΦV.symm (Q (ΦW t))
  have hu (ht : IsCompact t.tsupport) : IsCompact u.tsupport := by
    simpa [u, ΦV, tsupport_dualDensitySectionEquiv_symm] using
      hQ (ΦW t) (by simpa [ΦW, tsupport_dualDensitySectionEquiv] using ht)
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  -- Both sides are `∫ σ(P s) = ∫ (Q σ)(s)` for `σ = g_W(t, ·) ρ`, written as integrals of inner
  -- products against the Riemannian volume.
  calc ∫ x, ⟪eW (P s) x, eW t x⟫ ∂riemannianVolume I M
      = integralDensity (fun x ↦ ΦW t x (P s x)) := by
        rw [integralDensity_dualDensitySectionEquiv_riemannianDensitySection gW
          (hst'.symm.imp_right (·.of_isClosed_subset (P s).isClosed_tsupport (hP s)))]
        exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
    _ = integralDensity (fun x ↦ ΦV u x (s x)) := by
        rw [h s (ΦW t) (by simpa [ΦW, tsupport_dualDensitySectionEquiv] using hst'),
          LinearEquiv.apply_symm_apply]
    _ = ∫ x, ⟪eV s x, eV u x⟫ ∂riemannianVolume I M := by
        rw [integralDensity_dualDensitySectionEquiv_riemannianDensitySection gV
          (hst'.symm.imp_left hu)]
        exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Through fibre metrics and the Riemannian density, a density transpose of an operator of order
zero that preserves compact supports is a pointwise transpose: it is a formal adjoint, read on the
copies of `V` and `W` carrying the metrics, and formal adjoints of operators of order zero are
pointwise adjoints. -/
private theorem IsDensityTranspose.apply_apply_eq_of_contMDiffRiemannianMetric
    (gV : ContMDiffRiemannianMetric I ∞ F V) (gW : ContMDiffRiemannianMetric I ∞ F' W)
    (h : P.IsDensityTranspose Q)
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ 0)
    (hQ : ∀ σ, IsCompact σ.tsupport → IsCompact (Q σ).tsupport) (s : Cₛ^∞⟮I; F, V⟯)
    (σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯) (x : M) :
    σ x (P s x) = Q σ x (s x) := by
  -- `P` read on the copies of `V` and `W` carrying the metrics still has order zero.
  have hP' := comp_mem_differentialOperators
    (WithFiberMetric.contMDiffSectionEquiv_mem_differentialOperators (IB := I) (n := ∞)
      gW.toContinuousRiemannianMetric)
    (comp_mem_differentialOperators hP
      (WithFiberMetric.contMDiffSectionEquiv_symm_mem_differentialOperators (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric))
  rw [add_zero, zero_add] at hP'
  have key := (isFormalAdjoint_of_isDensityTranspose gV gW
    (tsupport_differentialOperators_section_apply_subset hP) hQ
    h).inner_apply_eq_of_mem_differentialOperators_zero hP'
    (WithFiberMetric.contMDiffSectionEquiv gV.toContinuousRiemannianMetric s)
    (WithFiberMetric.contMDiffSectionEquiv gW.toContinuousRiemannianMetric
      ((dualDensitySectionEquiv gW riemannianDensitySection_ne_zero).symm σ)) x
  simp only [comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply] at key
  -- Both sides are the inner products of `key`, times the Riemannian density at `x`.
  rw [← inner_dualDensitySectionEquiv_symm_apply_smul gW riemannianDensitySection_ne_zero σ x,
    ← inner_dualDensitySectionEquiv_symm_apply_smul gV riemannianDensitySection_ne_zero (Q σ) x,
    gW.symm x, gV.symm x]
  congr 1
  simpa using key

variable [I.Boundaryless] [ContMDiffVectorBundle ∞ F' W I]

/-- A formal adjoint for the Riemannian volume, read through fibre metrics and the Riemannian
density, gives a density transpose of the same order. -/
private theorem exists_isDensityTranspose_of_contMDiffRiemannianMetric
    (gV : ContMDiffRiemannianMetric I ∞ F V) (gW : ContMDiffRiemannianMetric I ∞ F' W) {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    ∃ Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯
        Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ m,
      P.IsDensityTranspose Q := by
  -- `P` read on the copies of `V` and `W` carrying the metrics, and its formal adjoint.
  have hP' := comp_mem_differentialOperators
    (WithFiberMetric.contMDiffSectionEquiv_mem_differentialOperators (IB := I) (n := ∞)
      gW.toContinuousRiemannianMetric)
    (comp_mem_differentialOperators hP
      (WithFiberMetric.contMDiffSectionEquiv_symm_mem_differentialOperators (IB := I) (n := ∞)
        gV.toContinuousRiemannianMetric))
  rw [add_zero, zero_add] at hP'
  have hA := formalAdjoint_riemannianVolume_mem_differentialOperators hP'
  refine ⟨_, ?_, isDensityTranspose_of_isFormalAdjoint gV gW
    (tsupport_differentialOperators_section_apply_subset hP)
    (tsupport_differentialOperators_section_apply_subset hA)
    (isFormalAdjoint_formalAdjoint_riemannianVolume_of_mem_differentialOperators hP')⟩
  simpa using comp_mem_differentialOperators
    (dualDensitySectionEquiv_mem_differentialOperators gV riemannianDensitySection_ne_zero)
    (comp_mem_differentialOperators
      (WithFiberMetric.contMDiffSectionEquiv_symm_mem_differentialOperators _)
      (comp_mem_differentialOperators hA
        (comp_mem_differentialOperators
          (WithFiberMetric.contMDiffSectionEquiv_mem_differentialOperators _)
          (dualDensitySectionEquiv_symm_mem_differentialOperators gW
            riemannianDensitySection_ne_zero))))

end Riemannian

/-! ### Existence and uniqueness -/

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]

/-- **Uniqueness of density transposes.** On a σ-compact Hausdorff manifold, a linear operator
between smooth sections of vector bundles of finite rank has at most one density transpose. -/
theorem IsDensityTranspose.unique (h₁ : P.IsDensityTranspose Q₁) (h₂ : P.IsDensityTranspose Q₂) :
    Q₁ = Q₂ := by
  have := VectorBundle.isTopologicalAddGroup ℝ F V
  have := VectorBundle.continuousSMul ℝ F V
  obtain ⟨gV⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F) (E := V)
  refine of_forall_riemannianBundle (I := I) (M := M) fun {_ _} ↦ ?_
  borelize M
  exact IsDensityTranspose.unique_of_contMDiffRiemannianMetric gV h₁ h₂

/-- A density transpose of `P` is `LinearMap.densityTranspose P`. -/
theorem IsDensityTranspose.densityTranspose_eq (h : P.IsDensityTranspose Q) :
    P.densityTranspose = Q :=
  h.isDensityTranspose_densityTranspose.unique h

/-- If `P` has a density transpose, then `LinearMap.densityTranspose P` is characterized as the
density transpose of `P`. -/
theorem IsDensityTranspose.densityTranspose_eq_iff (h : P.IsDensityTranspose Q) :
    P.densityTranspose = Q₁ ↔ P.IsDensityTranspose Q₁ := by
  rw [h.densityTranspose_eq]
  exact ⟨fun h' ↦ h' ▸ h, h.unique⟩

/-- The density transpose of the zero operator is zero. -/
@[simp]
theorem densityTranspose_zero :
    (0 : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).densityTranspose = 0 :=
  IsDensityTranspose.zero.densityTranspose_eq

/-- Density transposition commutes with negation. -/
@[simp]
theorem densityTranspose_neg : (-P).densityTranspose = -P.densityTranspose := by
  by_cases h : ∃ Q, P.IsDensityTranspose Q
  · obtain ⟨Q, h⟩ := h
    rw [h.densityTranspose_eq, h.neg.densityTranspose_eq]
  · have h' : ¬∃ Q, (-P).IsDensityTranspose Q := fun ⟨Q, hQ⟩ ↦ h ⟨-Q, by simpa using hQ.neg⟩
    rw [densityTranspose_eq_zero_of_not_exists h, densityTranspose_eq_zero_of_not_exists h',
      neg_zero]

/-- Density transposition commutes with scalar multiplication. -/
@[simp]
theorem densityTranspose_smul (c : ℝ) : (c • P).densityTranspose = c • P.densityTranspose := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases h : ∃ Q, P.IsDensityTranspose Q
  · obtain ⟨Q, h⟩ := h
    rw [h.densityTranspose_eq, (h.smul c).densityTranspose_eq]
  · have h' : ¬∃ Q, (c • P).IsDensityTranspose Q := fun ⟨Q, hQ⟩ ↦
      h ⟨c⁻¹ • Q, by simpa [smul_smul, hc] using hQ.smul c⁻¹⟩
    rw [densityTranspose_eq_zero_of_not_exists h, densityTranspose_eq_zero_of_not_exists h',
      smul_zero]

/-- Multiplication by a smooth function is its own density transpose. -/
@[simp]
theorem densityTranspose_lsmul (a : C^∞⟮I, M; ℝ⟯) :
    (Algebra.lsmul ℝ ℝ Cₛ^∞⟮I; F, V⟯ a).densityTranspose =
      Algebra.lsmul ℝ ℝ Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ a :=
  (isDensityTranspose_lsmul a).densityTranspose_eq

/-- **Density transposes of operators of order zero are pointwise transposes.** If `P` is a
differential operator of order zero, that is a `C^∞(M)`-linear map, and `Q` is a density transpose
of `P`, then `σ x (P s x) = (Q σ) x (s x)` for all smooth sections `s` of `V` and `σ` of
`Hom(W, |Λ|)` and every point `x`. -/
theorem IsDensityTranspose.apply_apply_eq_of_mem_differentialOperators_zero
    [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I] (h : P.IsDensityTranspose Q)
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ 0)
    (s : Cₛ^∞⟮I; F, V⟯) (σ : Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯)
    (x : M) : σ x (P s x) = Q σ x (s x) := by
  -- Cut off by a smooth bump function `χ` equal to `1` at `x`: `P ∘ χ` has order zero and the
  -- density transpose `χ ∘ Q`, which sends every section to one with compact support.
  let χb : SmoothBumpFunction I x := Classical.arbitrary _
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨χb, χb.contMDiff⟩
  have hχs (s : Cₛ^∞⟮I; F, V⟯) : IsCompact (χ • s).tsupport :=
    ContMDiffSection.mem_compactlySupported.1 <|
      ContMDiffSection.smul_function_mem_compactlySupported_of_hasCompactSupport χ
        χb.hasCompactSupport s
  have hχσ (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) :
      IsCompact (χ • σ).tsupport :=
    ContMDiffSection.mem_compactlySupported.1 <|
      ContMDiffSection.smul_function_mem_compactlySupported_of_hasCompactSupport χ
        χb.hasCompactSupport σ
  have h' : (P ∘ₗ Algebra.lsmul ℝ ℝ Cₛ^∞⟮I; F, V⟯ χ).IsDensityTranspose
      (Algebra.lsmul ℝ ℝ Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ χ ∘ₗ Q) :=
    fun s σ _ ↦ (h (χ • s) σ (.inl (hχs s))).trans <|
      congrArg integralDensity <| funext fun y ↦ by simp
  have hP' : P ∘ₗ Algebra.lsmul ℝ ℝ Cₛ^∞⟮I; F, V⟯ χ ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ 0 := by
    simpa using comp_mem_differentialOperators hP (Algebra.lsmul_mem_differentialOperators_zero χ)
  have := VectorBundle.isTopologicalAddGroup ℝ F V
  have := VectorBundle.continuousSMul ℝ F V
  have := VectorBundle.isTopologicalAddGroup ℝ F' W
  have := VectorBundle.continuousSMul ℝ F' W
  obtain ⟨gV⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F) (E := V)
  obtain ⟨gW⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F') (E := W)
  have key : σ x (P (χ • s) x) = χ x • Q σ x (s x) := by
    refine of_forall_riemannianBundle (I := I) (M := M) fun {_ _} ↦ ?_
    borelize M
    simpa using IsDensityTranspose.apply_apply_eq_of_contMDiffRiemannianMetric gV gW h' hP'
      (fun σ _ ↦ by simpa using hχσ (Q σ)) s σ x
  rw [mem_differentialOperators_zero_iff.1 hP χ s, ContMDiffSection.smul_apply] at key
  simpa [χ, χb.eq_one] using key

variable [I.Boundaryless] [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I]

/-- **Density transposes of differential operators.** On a σ-compact Hausdorff manifold without
boundary, every differential operator of order at most `m` between smooth vector bundles of finite
rank has a density transpose, again a differential operator of order at most `m`. -/
theorem exists_isDensityTranspose_of_mem_differentialOperators {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    ∃ Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯
        Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ m,
      P.IsDensityTranspose Q := by
  have := VectorBundle.isTopologicalAddGroup ℝ F V
  have := VectorBundle.continuousSMul ℝ F V
  have := VectorBundle.isTopologicalAddGroup ℝ F' W
  have := VectorBundle.continuousSMul ℝ F' W
  obtain ⟨gV⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F) (E := V)
  obtain ⟨gW⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F') (E := W)
  refine of_forall_riemannianBundle (I := I) (M := M) fun {_ _} ↦ ?_
  borelize M
  exact exists_isDensityTranspose_of_contMDiffRiemannianMetric gV gW hP

/-- `LinearMap.densityTranspose P` is a density transpose of a differential operator `P`. -/
theorem isDensityTranspose_densityTranspose_of_mem_differentialOperators {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    P.IsDensityTranspose P.densityTranspose :=
  (exists_isDensityTranspose_of_mem_differentialOperators hP).choose_spec.2
    |>.isDensityTranspose_densityTranspose

/-- The density transpose of a differential operator of order at most `m` has order at most
`m`. -/
theorem densityTranspose_mem_differentialOperators {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    P.densityTranspose ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; F' →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] DensityBundle I M x⟯
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ m := by
  obtain ⟨Q, hQ, h⟩ := exists_isDensityTranspose_of_mem_differentialOperators hP
  rwa [h.densityTranspose_eq]

/-- **Density transposition reverses composition.** For differential operators `P : Γ(V) → Γ(W)`
and `R : Γ(W) → Γ(U)`, the density transpose of `R ∘ P` is `Pᵗ ∘ Rᵗ`. -/
theorem densityTranspose_comp [FiniteDimensional ℝ F''] [ContMDiffVectorBundle ∞ F'' U I]
    {R : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F'', U⟯} {m k : ℕ}
    (hR : R ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F'', U⟯ k)
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    (R ∘ₗ P).densityTranspose = P.densityTranspose ∘ₗ R.densityTranspose :=
  ((isDensityTranspose_densityTranspose_of_mem_differentialOperators hR).comp
    (isDensityTranspose_densityTranspose_of_mem_differentialOperators hP)
    (tsupport_differentialOperators_section_apply_subset hP)
    (tsupport_differentialOperators_section_apply_subset
      (densityTranspose_mem_differentialOperators hR))).densityTranspose_eq

end LinearMap
