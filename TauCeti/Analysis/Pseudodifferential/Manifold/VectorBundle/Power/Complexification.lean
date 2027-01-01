/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rpow
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Conjugation
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.FormallySelfAdjoint
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification

/-!
# The real powers of a real elliptic operator are real

Let `V` be a smooth real vector bundle with a smooth Riemannian metric `g` over a compact manifold
`M` of positive dimension, and `μ` a finite measure on `M` with a smooth positive density. Let
`P : Γ(V) → Γ(V)` be a real operator whose complexification `P_ℂ` on `ℂ ⊗ V`
(`ContMDiffSection.complexifyLinearMap`) is an elliptic classical pseudodifferential operator of
order `m > 0`, and suppose that `P` is formally self-adjoint for `g` and `μ`, nonnegative and
injective. The functional calculus that defines the powers of `P_ℂ` takes place in the complex space
`L²(ℂ ⊗ V, μ)`. This file shows that it does not leave the real operators: there is a homomorphism
`z ↦ P^z` from the additive group of real numbers to the invertible **real** operators on `Γ(V)`
whose complexifications are the real powers of `P_ℂ`
(`TauCeti.IsSectionClassicalElliptic.exists_monoidHom_rpow_complexifyLinearMap`).

**Reality by conjugation.** Real operators are the fixed points of the conjugation
`Qᶜ s = conj (Q (conj s))` of operators on `Γ(ℂ ⊗ V)`
(`ContMDiffSection.intrinsicConj_eq_self_iff`).
The power `P_ℂ^z` is the only formally self-adjoint operator that acts as `λ ^ z` on the
eigensections of `P_ℂ` with eigenvalue `λ`
(`TauCeti.IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul`). Its conjugate has
both properties as well: conjugation is antiunitary for the Hermitian metric of `g`, and since `P`
is real and the eigenvalues are real, it preserves the eigensections. Hence `(P_ℂ^z)ᶜ = P_ℂ^z`.
Since a real operator is determined by its complexification, the group law and `P^1 = P` descend to
`Γ(V)`.

**What determines the powers.** The real powers are formally self-adjoint for `g` and `μ`, and
`P^z u = λ ^ z u` whenever `P u = λ u`. As in the complex case these properties determine them
(`TauCeti.IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul_complexifyLinearMap`),
so they do not depend on the complexification used to construct them.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_monoidHom_rpow_complexifyLinearMap`: the group of real
  powers of a real elliptic operator, consisting of real operators.
* `TauCeti.IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul_complexifyLinearMap`:
  real operators are determined by the action of their formal adjoints on the real eigensections.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11.
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press (1989), Chapter III,
  §16 (real elliptic operators and their complexifications).
-/

public section

noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped ComplexConjugate ContDiff Manifold TensorProduct InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V} {m : ℝ}
  {P : Module.End ℝ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- A real operator is determined by its complexification. -/
private theorem complexifyLinearMap_injective : Function.Injective
    (complexifyLinearMap : Module.End ℝ Cₛ^∞⟮I₀; F, V⟯ →
      Module.End ℂ Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) := fun S T h ↦
  LinearMap.ext fun u ↦ by
    simpa using congrArg (realPartLinearMap I₀ F ∞ V)
      (LinearMap.congr_fun h (oneTmulLinearMap I₀ F ∞ V u))

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [T2Space M] [CompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- The complexification of an injective real operator is injective. -/
private theorem injective_complexifyLinearMap (hP : Function.Injective P) :
    Function.Injective (complexifyLinearMap P) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  obtain ⟨hre, him⟩ := mem_ker_complexifyLinearMap_iff.1 (LinearMap.mem_ker.2 hu)
  rw [← oneTmulLinearMap_realPartLinearMap_add_ITmulLinearMap_imaginaryPartLinearMap u,
    (map_eq_zero_iff P hP).1 hre, (map_eq_zero_iff P hP).1 him, map_zero, map_zero, add_zero]

/-! ### Pairings of sections of the complexification -/

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ F] [T2Space M]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] in
/-- Real operators are formally adjoint for `g` and `μ` exactly when their complexifications are
formally adjoint for the Hermitian metric of `g`. -/
private theorem forall_integral_inner_complexifyLinearMap_eq_iff
    {P Q : Module.End ℝ Cₛ^∞⟮I₀; F, V⟯} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    (∀ u v : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯,
      ∫ x, ⟪complexifyLinearMap P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, complexifyLinearMap Q v x⟫_ℂ ∂μ) ↔
      ∀ u v, ∫ x, g.inner x (P u x) (v x) ∂μ = ∫ x, g.inner x (u x) (Q v x) ∂μ := by
  rw [← LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq,
    LinearMap.isFormalAdjoint_iff]
  set e := WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞) g.toContinuousRiemannianMetric
  refine ⟨fun h u v ↦ ?_, fun h s t _ ↦ ?_⟩
  · simpa [e] using h (e u) (e v) (.inl (ContMDiffSection.isClosed_tsupport _).isCompact)
  · obtain ⟨u, rfl⟩ := e.surjective s
    obtain ⟨v, rfl⟩ := e.surjective t
    simpa [e] using h u v

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ F] [T2Space M]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] in
/-- The complexification of a nonnegative real operator is nonnegative. -/
private theorem re_integral_inner_complexifyLinearMap_nonneg
    (hPnn : ∀ u, 0 ≤ ∫ x, g.inner x (P u x) (u x) ∂μ)
    (u : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    0 ≤ RCLike.re (∫ x, ⟪complexifyLinearMap P u x, u x⟫_ℂ ∂μ) := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  -- The pairings of real sections are integrable.
  have hint (a b : Cₛ^∞⟮I₀; F, V⟯) : Integrable (fun x ↦ g.inner x (a x) (b x)) μ := by
    have h := (integrable_inner_complexification (μ := μ) g
      (s := oneTmulLinearMap I₀ F ∞ V a) (t := oneTmulLinearMap I₀ F ∞ V b)
      (.inl (ContMDiffSection.isClosed_tsupport _).isCompact)).re
    simpa [g.complexificationInnerProductSpace_inner] using h
  rw [← integral_re (integrable_inner_complexification g
    (.inl (ContMDiffSection.isClosed_tsupport _).isCompact))]
  have h (x : M) : RCLike.re ⟪complexifyLinearMap P u x, u x⟫_ℂ =
      g.inner x (P (realPartLinearMap I₀ F ∞ V u) x) (realPartLinearMap I₀ F ∞ V u x) +
        g.inner x (P (imaginaryPartLinearMap I₀ F ∞ V u) x)
          (imaginaryPartLinearMap I₀ F ∞ V u x) := by
    rw [g.complexificationInnerProductSpace_inner, ← realPartLinearMap_apply,
      ← imaginaryPartLinearMap_apply, realPartLinearMap_complexifyLinearMap,
      imaginaryPartLinearMap_complexifyLinearMap]
    simp
  simp only [h]
  rw [integral_add (hint _ _) (hint _ _)]
  exact add_nonneg (hPnn _) (hPnn _)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℝ F] [T2Space M] [CompactSpace M]
  [BorelSpace M] [IsFiniteMeasure μ] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] in
/-- If `Q` is formally self-adjoint for the Hermitian metric of `g`, then so is its conjugate. -/
private theorem integral_inner_intrinsicConj_eq
    {Q : Module.End ℂ Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    (∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) →
      ∀ u v, ∫ x, ⟪intrinsicConj Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, intrinsicConj Q v x⟫_ℂ ∂μ := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  intro h u v
  have hc (x : M) (a b : ℂ ⊗[ℝ] V x) : ⟪tmulConj (V x) a, b⟫_ℂ = conj ⟪a, tmulConj (V x) b⟫_ℂ := by
    rw [g.complexificationInnerProductSpace_inner_eq_sesqComplexification,
      g.complexificationInnerProductSpace_inner_eq_sesqComplexification,
      ← LinearMap.BilinForm.sesqComplexification_tmulConj_tmulConj, tmulConj_tmulConj]
  have h₁ : ∫ x, ⟪intrinsicConj Q u x, v x⟫_ℂ ∂μ =
      conj (∫ x, ⟪Q (conjEquiv I₀ F ∞ V u) x, conjEquiv I₀ F ∞ V v x⟫_ℂ ∂μ) := by
    simp only [intrinsicConj_apply, conjEquiv_apply, hc, integral_conj]
  have h₂ : ∫ x, ⟪u x, intrinsicConj Q v x⟫_ℂ ∂μ =
      conj (∫ x, ⟪conjEquiv I₀ F ∞ V u x, Q (conjEquiv I₀ F ∞ V v) x⟫_ℂ ∂μ) := by
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [intrinsicConj_apply, conjEquiv_apply, hc, Complex.conj_conj])
  rw [h₁, h₂, h]

/-! ### The real powers of a real operator -/

namespace IsSectionClassicalElliptic

/-- **Real operators with formal adjoints are determined by the real eigensections of `P`.** Let `V`
be a real bundle with a smooth Riemannian metric `g` over a compact manifold, and `P : Γ(V) → Γ(V)`
a real operator, formally self-adjoint for `g` and `μ`, whose complexification is an elliptic
classical pseudodifferential operator of order `m > 0`. If `S` and `T` are linear operators on
`Γ(V)` with formal adjoints `S'` and `T'`, and `S'` and `T'` agree on the eigensections of `P`, then
`S = T`. -/
theorem eq_of_forall_apply_eq_of_apply_eq_smul_complexifyLinearMap
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P)) (hm : 0 < m)
    (hPP : ∀ u v, ∫ x, g.inner x (P u x) (v x) ∂μ = ∫ x, g.inner x (u x) (P v x) ∂μ)
    {S S' T T' : Module.End ℝ Cₛ^∞⟮I₀; F, V⟯}
    (hS : ∀ u v, ∫ x, g.inner x (S u x) (v x) ∂μ = ∫ x, g.inner x (u x) (S' v x) ∂μ)
    (hT : ∀ u v, ∫ x, g.inner x (T u x) (v x) ∂μ = ∫ x, g.inner x (u x) (T' v x) ∂μ)
    (h : ∀ (u : Cₛ^∞⟮I₀; F, V⟯) (lam : ℝ), P u = lam • u → S' u = T' u) : S = T := by
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  -- The real structure of `ℂ ⊗ V` underlying the Hermitian fibres.
  let : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
  let := fun x ↦ (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
  have : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
    instVectorBundleRealComplexification F V
  have : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
    instContMDiffVectorBundleComplexification
  refine complexifyLinearMap_injective (eq_of_forall_apply_eq_of_apply_eq_smul hμ
    g.isContMDiffRiemannianBundle_rclikeToReal_complexification hP hPe hm
    (forall_integral_inner_complexifyLinearMap_eq_iff.2 hPP)
    (forall_integral_inner_complexifyLinearMap_eq_iff.2 hS)
    (forall_integral_inner_complexifyLinearMap_eq_iff.2 hT) fun u lam hu ↦ ?_)
  -- The real and imaginary parts of an eigensection are eigensections of `P`.
  have hre : P (realPartLinearMap I₀ F ∞ V u) = lam • realPartLinearMap I₀ F ∞ V u := by
    rw [← realPartLinearMap_complexifyLinearMap, hu, Complex.coe_smul, map_smul]
  have him : P (imaginaryPartLinearMap I₀ F ∞ V u) = lam • imaginaryPartLinearMap I₀ F ∞ V u := by
    rw [← imaginaryPartLinearMap_complexifyLinearMap, hu, Complex.coe_smul, map_smul]
  rw [complexifyLinearMap_apply, complexifyLinearMap_apply, h _ _ hre, h _ _ him]

/-- **The real powers of a real elliptic operator are real.** Let `V` be a smooth real vector bundle
of finite rank with a smooth Riemannian metric `g` over a compact manifold of positive dimension,
let `μ` be a finite measure with a smooth positive density, and let `P : Γ(V) → Γ(V)` be a real
operator whose complexification `P_ℂ` is an elliptic classical pseudodifferential operator of order
`m > 0`. Suppose that `P` is formally self-adjoint for `g` and `μ`, nonnegative and injective. Then
there is a homomorphism `z ↦ P^z` from the additive group of real numbers to the invertible real
operators on `Γ(V)` such that

* `P^1 = P`;
* for every real `z`, the complexification of `P^z` is an elliptic classical pseudodifferential
  operator of order `m z`, with principal symbol `σ(x, ξ) ^ z`, where `σ` is the principal symbol of
  `P_ℂ` and the power is taken for the Hermitian metric of `g` on `ℂ ⊗ V`;
* every `P^z` is formally self-adjoint for `g` and `μ`;
* if `P u = λ u`, then `P^z u = λ ^ z u`.

By `TauCeti.IsSectionClassicalElliptic.eq_of_forall_apply_eq_of_apply_eq_smul_complexifyLinearMap`
the last two properties determine the homomorphism. -/
theorem exists_monoidHom_rpow_complexifyLinearMap [NeZero n]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P)) (hm : 0 < m)
    (hPP : ∀ u v, ∫ x, g.inner x (P u x) (v x) ∂μ = ∫ x, g.inner x (u x) (P v x) ∂μ)
    (hPnn : ∀ u, 0 ≤ ∫ x, g.inner x (P u x) (u x) ∂μ) (hker : Function.Injective P) :
    let σ := sectionClassicalPrincipalSymbol m (complexifyLinearMap P)
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    ∃ Λ : Multiplicative ℝ →* (Module.End ℝ Cₛ^∞⟮I₀; F, V⟯)ˣ,
      (Λ (.ofAdd 1)).val = P ∧
      (∀ z : ℝ, complexifyLinearMap (Λ (.ofAdd z)).val ∈
          sectionClassicalPseudodifferentialOperators (m * z) ∧
        IsSectionClassicalElliptic (m * z) (complexifyLinearMap (Λ (.ofAdd z)).val) ∧
        ∀ (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ),
          sectionClassicalPrincipalSymbol (m * z) (complexifyLinearMap (Λ (.ofAdd z)).val) x ξ =
            sectionSymbolRpow (Complexification F) σ z x ξ) ∧
      (∀ (z : ℝ) (u v : Cₛ^∞⟮I₀; F, V⟯), ∫ x, g.inner x ((Λ (.ofAdd z)).val u x) (v x) ∂μ =
        ∫ x, g.inner x (u x) ((Λ (.ofAdd z)).val v x) ∂μ) ∧
      ∀ (z lam : ℝ) (u : Cₛ^∞⟮I₀; F, V⟯), P u = lam • u →
        (Λ (.ofAdd z)).val u = lam ^ z • u := by
  intro σ
  let := fun x ↦ g.complexificationNormedAddCommGroup x
  let := fun x ↦ g.complexificationInnerProductSpace x
  -- The real structure of `ℂ ⊗ V` underlying the Hermitian fibres.
  let : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
  let := fun x ↦ (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
  have : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
    instVectorBundleRealComplexification F V
  have : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
    instContMDiffVectorBundleComplexification
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  have hPP' := forall_integral_inner_complexifyLinearMap_eq_iff.2 hPP
  obtain ⟨Λ, h1, hΛ, hsymm, heig⟩ := hPe.exists_monoidHom_rpow_of_forall_integral_inner_eq hμ hE hP
    hm hPP' (re_integral_inner_complexifyLinearMap_nonneg hPnn) (injective_complexifyLinearMap hker)
  -- The conjugate of `Λ z` is also formally self-adjoint, and acts in the same way on the
  -- eigensections of `P_ℂ`, since conjugation preserves them. So `Λ z` is real.
  have hreal (z : Multiplicative ℝ) : ∃ R : Module.End ℝ Cₛ^∞⟮I₀; F, V⟯,
      complexifyLinearMap R = (Λ z).val := by
    refine intrinsicConj_eq_self_iff.1 (hPe.eq_of_forall_apply_eq_of_apply_eq_smul hμ hE hP hm hPP'
      (integral_inner_intrinsicConj_eq (hsymm z.toAdd)) (hsymm z.toAdd) fun u lam hu ↦ ?_)
    have hu' : complexifyLinearMap P (conjEquiv I₀ F ∞ V u) = (lam : ℂ) • conjEquiv I₀ F ∞ V u := by
      rw [complexifyLinearMap_conjEquiv, hu, map_smulₛₗ, Complex.conj_ofReal]
    have h : (Λ z).val (conjEquiv I₀ F ∞ V u) = ((lam ^ z.toAdd : ℝ) : ℂ) • conjEquiv I₀ F ∞ V u :=
      heig z.toAdd lam _ hu'
    rw [intrinsicConj_apply, h, map_smulₛₗ, Complex.conj_ofReal, conjEquiv_conjEquiv]
    exact (heig z.toAdd lam u hu).symm
  choose R hR using hreal
  let R' : Multiplicative ℝ →* Module.End ℝ Cₛ^∞⟮I₀; F, V⟯ :=
    { toFun := R
      map_one' := complexifyLinearMap_injective <| by
        rw [hR, map_one, Units.val_one, Module.End.one_eq_id, Module.End.one_eq_id,
          complexifyLinearMap_id]
      map_mul' z w := complexifyLinearMap_injective <| by
        rw [hR, map_mul, Units.val_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          complexifyLinearMap_comp, hR, hR] }
  have hR' (z : ℝ) : complexifyLinearMap (R'.toHomUnits (.ofAdd z)).val = (Λ (.ofAdd z)).val :=
    hR _
  refine ⟨R'.toHomUnits, complexifyLinearMap_injective ((hR' 1).trans h1), fun z ↦ ?_, fun z ↦
    forall_integral_inner_complexifyLinearMap_eq_iff.1 ?_, fun z lam u hu ↦ ?_⟩
  · rw [hR']
    exact hΛ z
  · rw [hR']
    exact hsymm z
  · have h := heig z lam (oneTmulLinearMap I₀ F ∞ V u)
      (by rw [complexifyLinearMap_oneTmulLinearMap, hu, map_smul, Complex.coe_smul])
    rw [← hR', complexifyLinearMap_oneTmulLinearMap, Complex.coe_smul, ← map_smul] at h
    simpa using congrArg (realPartLinearMap I₀ F ∞ V) h

end IsSectionClassicalElliptic

end TauCeti
