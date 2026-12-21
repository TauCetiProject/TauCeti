/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.PDE.SeibergWitten.CliffordRestriction
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Dirac.Lichnerowicz

/-!
# The twisting curvature of a rank-four Hermitian Clifford module is a multiple of `i`

Let `V` be a bundle of Clifford modules over a Riemannian manifold, with Clifford multiplication
`c` and a connection `∇` compatible with `c` and the Levi-Civita connection. The Lichnerowicz
formula
(`CovariantDerivative.diracOperator_diracOperator_eq_roughLaplacian_add_scalarCurvature_add`)
writes `D² = ∇*∇ + Scal / 4 + (1 / 2) ∑ᵢ ∑ⱼ c(eᵢ) c(eⱼ) K(eᵢ, eⱼ)`, with `K = R - R^S` the twisting
curvature (`CovariantDerivative.twistingCurvature`). On the spinor bundle of a `Spinᶜ` structure
on a four-manifold, `K(u, v)` is half the curvature of the determinant line acting through `i`
(Lawson–Michelsohn, Appendix D). This file proves the algebraic half of that identification: on a
Clifford module of the kind the spinors of a four-manifold are, `K(u, v)` acts by a scalar, and
the scalar is read off from the curvature `R(u, v)` of `∇` by a trace.

**Schur's lemma.** Let `W` be a Hermitian Clifford module of an oriented Euclidean four-space `U`,
`Q v = -‖v‖²`, whose positive half-spinors `W⁺` have complex dimension two, such as the spinors of a
`Spinᶜ` structure. The Clifford map `C(iα) = i c₂(α)` and its adjoint `τ` satisfy
`C(i τ(T)) = 2 (T + T*)₀` for every endomorphism `T` of `W⁺`
(`TauCeti.SeibergWitten.cliffordRestriction_cliffordRestrictionAdjoint_eq_traceFreePart`), so the
`C(iα)` and the identity span all complex endomorphisms of `W⁺`. Hence an endomorphism of `W⁺`
commuting with every `C(iα)` is a scalar
(`TauCeti.SeibergWitten.exists_eq_smul_one_of_commute_cliffordRestriction`). An endomorphism of
`W` commuting with Clifford multiplication by every vector commutes with `Γ` and the two-forms, so
it is a scalar `a` on `W⁺`; Clifford multiplication by a unit vector carries `W⁺` onto the negative
half-spinors, so it is `a` there too
(`TauCeti.SeibergWitten.exists_eq_smul_one_of_commute_ι`). A real-linear endomorphism commuting
with `i` is complex linear, which gives the same conclusion for it
(`TauCeti.SeibergWitten.exists_eq_smul_of_map_I_smul_of_map_ι`).

**The twisting curvature.** At a point `x`, read `V x` in a Clifford frame `(τ, κ)` carrying `c`
to the Clifford multiplication of such a `W` and a field `J` of endomorphisms to multiplication by
`i`, and suppose the curvature `R(u, v)` acts on Clifford multiplication as a derivation, as it does
for a Clifford compatible connection
(`CovariantDerivative.curvatureTensor_leibniz_of_isCliffordCompatibleAt`), and commutes with `J`,
as it does for a complex-linear connection. Then `K(u, v)` commutes with Clifford multiplication
(`CovariantDerivative.twistingCurvature_apply_clifford`) and with `J`, so Schur's lemma gives
`K(u, v) = a + b J` with `a, b` real
(`TauCeti.SeibergWitten.exists_twistingCurvature_apply_eq_smul_add_smul`). If `∇` is moreover a
metric connection, `R(u, v)` and the spin curvature `R^S(u, v)` are skew-adjoint, so `a = 0`. The
spin curvature `R^S(u, v) = (1 / 4) ∑ₖ ∑ₗ ⟪R(u, v) eₖ, eₗ⟫ c(eₖ) c(eₗ)` contributes nothing to the
real trace of `J ∘ R(u, v)`: its diagonal coefficients vanish, and for `k ≠ l` conjugation by
`c(eₖ)` negates `J c(eₖ) c(eₗ)`. Since `J² = -1`, this identifies the coefficient:

`K(u, v) = -(tr (J ∘ R(u, v)) / n) J`, `n = dim_ℝ V x`

(`TauCeti.SeibergWitten.twistingCurvature_apply_eq_neg_trace_div_smul`). This is the form
`K(u, v) σ = F(u, v) J σ` of the twisting curvature that Witten's bound
(`TauCeti.SeibergWitten.sub_le_inner_sum_sum_twistingCurvature_of_add_hodgeStar_eq`) takes, with
`F(u, v) = -tr (J ∘ R(u, v)) / n`. For the `Spinᶜ` connection on `W = W⁺ ⊕ W⁻`, `R(u, v)` is
complex linear, `n = 8` and `tr (J ∘ R(u, v)) = -2 Im tr_ℂ R(u, v)`. Identifying `Im tr_ℂ R(u, v)`
with twice the real curvature form of the determinant connection, so that `K(u, v)` is half that
curvature acting through `i`, is not done here.

## Main results

* `TauCeti.SeibergWitten.exists_eq_smul_one_of_commute_cliffordRestriction`: an endomorphism of
  `W⁺` commuting with every `C(iα)` is a scalar.
* `TauCeti.SeibergWitten.exists_eq_smul_one_of_commute_ι`: a complex endomorphism of `W`
  commuting with every `c(v)` is a scalar.
* `TauCeti.SeibergWitten.exists_eq_smul_of_map_I_smul_of_map_ι`: the same for a real-linear
  endomorphism commuting with `i`.
* `TauCeti.SeibergWitten.exists_twistingCurvature_apply_eq_smul_add_smul`: the twisting
  curvature is `a + b J`.
* `TauCeti.SeibergWitten.twistingCurvature_apply_eq_neg_trace_div_smul`: for a metric
  connection, `K(u, v) = -(tr (J ∘ R(u, v)) / n) J`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Theorem II.8.17 and Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.1 and §5.1.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra _root_.Module
open scoped RealInnerProductSpace InnerProductSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Fact (finrank ℝ U = 4)]
  {Q : QuadraticForm ℝ U} (o : Orientation ℝ U (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ U)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)

/-- The dimension `Fact` makes the oriented four-space finite-dimensional. -/
local instance : FiniteDimensional ℝ U := .of_fact_finrank_eq_succ 3

/-! ### Schur's lemma -/

include hQ hkl hρ h₂ in
/-- **Schur's lemma on the positive half-spinors.** On a positive half-spinor space of complex
dimension two, an endomorphism commuting with the Clifford map `C(iα)` of every two-form is a
scalar. -/
theorem exists_eq_smul_one_of_commute_cliffordRestriction
    {S : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ}
    (hS : ∀ x, Commute S (cliffordRestriction o ρ x)) : ∃ a : ℂ, S = a • 1 := by
  set L := ContinuousLinearMap.toLinearMapRingHom (R₁ := ℂ) (M₁ := positiveHalfSpinors o ρ)
  -- `S` commutes with `T + T*` for every `T`, since `C(i τ(T)) = 2 (T + T*)₀`.
  have hA (T : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) :
      Commute (L S) (L (T + ContinuousLinearMap.adjoint T)) := by
    have h := (hS (cliffordRestrictionAdjoint o ρ hkl T)).map L
    rw [cliffordRestriction_cliffordRestrictionAdjoint_eq_traceFreePart o hQ hρ hkl h₂,
      traceFreePart_apply] at h
    have key (V : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ) (c : ℂ)
        (hV : Commute (L S) (L ((2 : ℝ) • (V - c • ContinuousLinearMap.id ℂ _)))) :
        Commute (L S) (L V) := by
      have : L V =
          (2 : ℝ)⁻¹ • L ((2 : ℝ) • (V - c • ContinuousLinearMap.id ℂ _)) + c • 1 := by
        ext ψ
        simp [L, smul_smul]
      rw [this]
      exact (hV.smul_right _).add_right ((Commute.one_right _).smul_right c)
    exact key _ _ h
  -- Every `T` is `(T + T*) / 2 + (i / 2) ((-i) T + ((-i) T)*)`.
  have hall (T : Module.End ℂ (positiveHalfSpinors o ρ)) : Commute (L S) T := by
    set T' := LinearMap.toContinuousLinearMap T
    have hT : T = (2 : ℂ)⁻¹ • L (T' + ContinuousLinearMap.adjoint T') +
        (Complex.I / 2) •
          L ((-Complex.I) • T' + ContinuousLinearMap.adjoint ((-Complex.I) • T')) := by
      ext ψ
      simp only [L, T', map_add, LinearMap.add_apply, LinearMap.smul_apply,
        ContinuousLinearMap.toLinearMapRingHom_apply, ContinuousLinearMap.adjoint.map_smulₛₗ,
        Complex.conj_neg_I]
      congr 1
      simp only [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap']
      simp only [smul_add, smul_apply, LinearMap.coe_toContinuousLinearMap', neg_smul, smul_neg]
      match_scalars <;> ring_nf <;> simp [Complex.I_sq]; ring
    rw [hT]
    exact ((hA T').smul_right _).add_right ((hA _).smul_right _)
  -- An endomorphism commuting with every endomorphism is a scalar.
  have hcen : L S ∈ Set.center (Module.End ℂ (positiveHalfSpinors o ρ)) :=
    Semigroup.mem_center_iff.2 fun g ↦ (hall g).eq.symm
  obtain ⟨a, _, ha⟩ := Module.End.mem_center_iff.1 hcen
  exact ⟨a, ContinuousLinearMap.ext fun ψ ↦ by simpa [L] using LinearMap.congr_fun ha ψ⟩

omit [FiniteDimensional ℂ W] in
include hQ in
/-- An endomorphism commuting with Clifford multiplication by every vector and acting by a scalar
`a` on the positive half-spinors acts by `a` everywhere: a unit vector `e` exchanges the two
halves, and `w = (w + Γ w) / 2 - c(e) c(e) (w - Γ w) / 2`. -/
private theorem apply_eq_smul_of_forall_mem_positiveHalfSpinors {T : Module.End ℂ W}
    (hT : ∀ v, Commute T (ρ (ι Q v))) {a : ℂ}
    (hpos : ∀ ψ ∈ positiveHalfSpinors o ρ, T ψ = a • ψ) (w : W) : T w = a • w := by
  obtain ⟨e, he⟩ : ∃ e : U, ‖e‖ = 1 := by
    have : Nontrivial U := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ U = 4)
    obtain ⟨v, hv⟩ := exists_ne (0 : U)
    exact ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.2 hv]⟩
  have hee : ρ (ι Q e) * ρ (ι Q e) = -1 := by
    rw [← map_mul, ι_sq_scalar, hQ, he]; simp
  have hΓ : ρ (chirality Q o) * ρ (chirality Q o) = 1 := by
    rw [← map_mul, chirality_mul_self o hQ, map_one]
  set Γ := ρ (chirality Q o)
  have hwp : (2 : ℂ)⁻¹ • (w + Γ w) ∈ positiveHalfSpinors o ρ := by
    rw [mem_positiveHalfSpinors]
    change Γ _ = _
    rw [map_smul, map_add, ← mul_apply_eq_comp Γ Γ, hΓ, one_apply_eq_self, add_comm]
  have hφ : ρ (ι Q e) ((2 : ℂ)⁻¹ • (w - Γ w)) ∈ positiveHalfSpinors o ρ := by
    rw [mem_positiveHalfSpinors, ← mul_apply_eq_comp, ← map_mul, chirality_mul_ι, map_neg,
      map_mul, LinearMap.neg_apply, mul_apply_eq_comp]
    change -ρ (ι Q e) (Γ _) = _
    rw [map_smul, map_sub, ← mul_apply_eq_comp Γ Γ, hΓ, one_apply_eq_self]
    simp only [map_smul, map_sub, smul_sub, neg_sub]
  have hw : w = (2 : ℂ)⁻¹ • (w + Γ w) - ρ (ι Q e) (ρ (ι Q e) ((2 : ℂ)⁻¹ • (w - Γ w))) := by
    rw [← mul_apply_eq_comp, hee]
    simp only [LinearMap.neg_apply, one_apply_eq_self, sub_neg_eq_add]
    module
  conv_lhs => rw [hw]
  rw [map_sub, hpos _ hwp, ← mul_apply_eq_comp T, (hT e).eq, mul_apply_eq_comp, hpos _ hφ,
    map_smul, ← smul_sub, ← hw]

include hQ hkl hρ h₂ in
/-- **Schur's lemma for a Hermitian Clifford module of an oriented four-space.** If the positive
half-spinors have complex dimension two, a complex-linear endomorphism of `W` commuting with
Clifford multiplication by every vector is a scalar. -/
theorem exists_eq_smul_one_of_commute_ι {T : Module.End ℂ W}
    (hT : ∀ v, Commute T (ρ (ι Q v))) : ∃ a : ℂ, T = a • 1 := by
  -- `T` preserves `W⁺` and commutes there with the two-forms, so it is a scalar on `W⁺`.
  have hρT (x : CliffordAlgebra Q) : Commute T (ρ x) := by
    induction x using CliffordAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | ι v => exact hT v
    | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
  have hmaps : ∀ ψ ∈ positiveHalfSpinors o ρ, T ψ ∈ positiveHalfSpinors o ρ := fun ψ hψ ↦ by
    rw [mem_positiveHalfSpinors] at hψ ⊢
    rw [← mul_apply_eq_comp, ← (hρT _).eq, mul_apply_eq_comp, hψ]
  set S : positiveHalfSpinors o ρ →L[ℂ] positiveHalfSpinors o ρ :=
    LinearMap.toContinuousLinearMap (T.restrict hmaps)
  have hS (x : ⋀[ℝ]^2 U) : Commute S (cliffordRestriction o ρ x) := by
    refine ContinuousLinearMap.ext fun ψ ↦ Subtype.ext ?_
    simp only [S, mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap',
      coe_cliffordRestriction_apply]
    simp only [LinearMap.restrict_apply, coe_cliffordRestriction_apply, map_smul]
    rw [← mul_apply_eq_comp T, (hρT _).eq, mul_apply_eq_comp]
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_commute_cliffordRestriction o hQ hkl hρ h₂ hS
  refine ⟨a, LinearMap.ext fun w ↦ ?_⟩
  rw [LinearMap.smul_apply, one_apply_eq_self]
  refine apply_eq_smul_of_forall_mem_positiveHalfSpinors o hQ hT (fun ψ hψ ↦ ?_) w
  simpa [S] using congrArg Subtype.val (ContinuousLinearMap.ext_iff.1 ha ⟨ψ, hψ⟩)

include hQ hkl hρ h₂ in
/-- **Schur's lemma for real-linear maps.** If the positive half-spinors have complex dimension
two, a real-linear endomorphism of `W` commuting with multiplication by `i` and with Clifford
multiplication by every vector is multiplication by a complex number. -/
theorem exists_eq_smul_of_map_I_smul_of_map_ι {T : W →ₗ[ℝ] W}
    (hI : ∀ w, T (Complex.I • w) = Complex.I • T w)
    (hT : ∀ v w, T (ρ (ι Q v) w) = ρ (ι Q v) (T w)) : ∃ a : ℂ, ∀ w, T w = a • w := by
  -- Commuting with `i`, `T` is complex linear.
  let Tc : Module.End ℂ W :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := fun z w ↦ by
        have hsplit (y : W) : z • y = z.re • y + z.im • (Complex.I • y) := by
          conv_lhs => rw [← Complex.re_add_im z]
          rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [RingHom.id_apply, hsplit, map_add, map_smul, map_smul, hI, ← hsplit] }
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_commute_ι o hQ hkl hρ h₂ (T := Tc)
    fun v ↦ LinearMap.ext fun w ↦ hT v w
  exact ⟨a, fun w ↦ by simpa [Tc] using LinearMap.congr_fun ha w⟩

/-! ### The twisting curvature on a bundle of Clifford modules -/

section Manifold

open Bundle CovariantDerivative
open scoped ContDiff _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {c : Π x : M, TangentSpace I x →L[ℝ] V x →L[ℝ] V x} {J : Π x : M, V x →L[ℝ] V x}
  {x : M} {τ : TangentSpace I x ≃ₗᵢ[ℝ] U} {κ : V x ≃ₗᵢ[ℝ] W}

section Frame

variable (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s))
  (hκJ : ∀ s, κ (J x s) = Complex.I • κ s)

/-! The frame `(τ, κ)` carries the algebra of the model Clifford module to `V x`. -/

omit [Fact (finrank ℝ U = 4)] [FiniteDimensional ℂ W] [FiniteDimensional ℝ E] [T2Space M]
  [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
include hQ hκc in
/-- The Clifford relation `c(w)² = -⟪w, w⟫`, read through the frame. -/
private theorem clifford_apply_clifford (w : TangentSpace I x) (s : V x) :
    c x w (c x w s) = -⟪w, w⟫ • s := by
  refine κ.injective ?_
  rw [hκc, hκc, ← mul_apply_eq_comp, ← map_mul, ι_sq_scalar, AlgHom.commutes,
    Module.algebraMap_end_apply, hQ, LinearIsometryEquiv.norm_map, map_smul,
    real_inner_self_eq_norm_sq]

omit [Fact (finrank ℝ U = 4)] [FiniteDimensional ℂ W] [FiniteDimensional ℝ E] [T2Space M]
  [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
include hQ hκc in
/-- Clifford multiplications by orthogonal vectors anticommute. -/
private theorem clifford_apply_clifford_of_inner_eq_zero {w w' : TangentSpace I x}
    (h : ⟪w, w'⟫ = 0) (s : V x) : c x w (c x w' s) = -c x w' (c x w s) := by
  refine κ.injective ?_
  rw [map_neg, hκc, hκc, hκc, hκc, ← mul_apply_eq_comp, ← map_mul,
    ι_mul_ι_comm_of_isOrtho ((QuadraticMap.isOrtho_iff_inner_eq_zero hQ).2
      (by rw [LinearIsometryEquiv.inner_map_map, h])),
    map_neg, LinearMap.neg_apply, map_mul, mul_apply_eq_comp]

omit [Fact (finrank ℝ U = 4)] [FiniteDimensional ℂ W] [FiniteDimensional ℝ E] [T2Space M]
  [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
include hκc hκJ in
/-- Clifford multiplication commutes with `J`. -/
private theorem clifford_apply_J (w : TangentSpace I x) (s : V x) :
    c x w (J x s) = J x (c x w s) :=
  κ.injective (by rw [hκc, hκJ, map_smul, hκJ, hκc])

omit [FiniteDimensional ℂ W] [TopologicalSpace M] [T2Space M] in
include hκJ in
/-- `J² = -1`. -/
private theorem J_apply_J (s : V x) : J x (J x s) = -s :=
  κ.injective (by rw [hκJ, hκJ, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg])

omit [Fact (finrank ℝ U = 4)] [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
include hρ hκc in
/-- Clifford multiplication is skew-adjoint. -/
private theorem inner_clifford_left (w : TangentSpace I x) (s s' : V x) :
    ⟪c x w s, s'⟫ = -⟪s, c x w s'⟫ := by
  let := InnerProductSpace.complexToReal (G := W)
  rw [← κ.inner_map_map, ← κ.inner_map_map, hκc, hκc, real_inner_eq_re_inner ℂ,
    real_inner_eq_re_inner ℂ, ← LinearMap.adjoint_inner_right, hρ, LinearMap.neg_apply,
    inner_neg_right, map_neg]

omit [Fact (finrank ℝ U = 4)] [FiniteDimensional ℂ W] in
include hκc hκJ in
/-- The spin curvature commutes with `J`. -/
private theorem spinCurvature_apply_J (u v : TangentSpace I x) (s : V x) :
    spinCurvature c x u v (J x s) = J x (spinCurvature c x u v s) := by
  simp [spinCurvature_eq_sum (stdOrthonormalBasis ℝ (TangentSpace I x)),
    clifford_apply_J hκc hκJ, map_sum]

omit [Fact (finrank ℝ U = 4)] in
include hρ hκc in
/-- The spin curvature is skew: `⟪R^S(u, v) s, s⟫ = 0`. It pairs the antisymmetric curvature
coefficients with the symmetric `⟪c(eₖ) c(eₗ) s, s⟫ = -⟪c(eₗ) s, c(eₖ) s⟫`. -/
private theorem inner_spinCurvature_apply_self (u v : TangentSpace I x) (s : V x) :
    ⟪spinCurvature c x u v s, s⟫ = 0 := by
  set e := stdOrthonormalBasis ℝ (TangentSpace I x)
  set r : _ → _ → ℝ := fun k l ↦
    (leviCivitaConnection I M).curvatureFourTensor x ![u, v, e l, e k]
  have hr (k l) : r l k = -r k l := by
    simp only [r, curvatureFourTensor_apply]
    rw [(isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg, real_inner_comm]
  set m : _ → _ → ℝ := fun k l ↦ ⟪c x (e k) (c x (e l) s), s⟫
  have hm (k l) : m l k = m k l := by
    simp only [m]
    rw [inner_clifford_left hρ hκc (e l), inner_clifford_left hρ hκc (e k) (c x (e l) s) s,
      real_inner_comm]
  have hsum : ∑ k, ∑ l, r k l * m k l = -∑ k, ∑ l, r k l * m k l :=
    calc ∑ k, ∑ l, r k l * m k l = ∑ l, ∑ k, r k l * m k l := Finset.sum_comm
      _ = ∑ l, ∑ k, -(r l k * m l k) := Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun k _ ↦ by rw [hr l k, hm l k]; ring
      _ = -∑ k, ∑ l, r k l * m k l := by simp only [Finset.sum_neg_distrib]
  rw [spinCurvature_apply_eq_sum_sum e, real_inner_smul_left, sum_inner]
  simp_rw [sum_inner, real_inner_smul_left]
  change 4⁻¹ * ∑ k, ∑ l, r k l * m k l = 0
  rw [show ∑ k, ∑ l, r k l * m k l = 0 by linarith, mul_zero]

omit [Fact (finrank ℝ U = 4)] [FiniteDimensional ℂ W] in
include hQ hκc hκJ in
/-- `J ∘ R^S(u, v)` has real trace zero: the curvature coefficients of `R^S(u, v)` vanish on the
diagonal, and for `k ≠ l` conjugation by `c(eₖ)` negates `J c(eₖ) c(eₗ)`. -/
private theorem trace_J_comp_spinCurvature [FiniteDimensional ℝ (V x)]
    (u v : TangentSpace I x) :
    LinearMap.trace ℝ (V x)
      ((J x : V x →ₗ[ℝ] V x) ∘ₗ (spinCurvature c x u v : V x →ₗ[ℝ] V x)) = 0 := by
  set e := stdOrthonormalBasis ℝ (TangentSpace I x)
  set Jl : V x →ₗ[ℝ] V x := (J x : V x →ₗ[ℝ] V x)
  set C : TangentSpace I x → V x →ₗ[ℝ] V x :=
    fun w ↦ ((c x w : V x →L[ℝ] V x) : V x →ₗ[ℝ] V x)
  have hcc (k) (s : V x) : c x (e k) (c x (e k) s) = -s := by
    rw [clifford_apply_clifford hQ hκc, real_inner_self_eq_norm_sq, e.orthonormal.1 k]
    simp
  have htr {k l} (hkl' : k ≠ l) : LinearMap.trace ℝ (V x) (Jl ∘ₗ C (e k) ∘ₗ C (e l)) = 0 := by
    set f := Jl ∘ₗ C (e k) ∘ₗ C (e l)
    have h₁ : f ∘ₗ C (e k) ∘ₗ C (e k) = -f := LinearMap.ext fun s ↦ by simp [f, C, Jl, hcc]
    have h₂ : C (e k) ∘ₗ (f ∘ₗ C (e k)) = f := LinearMap.ext fun s ↦ by
      simp only [f, C, Jl, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
      rw [clifford_apply_clifford_of_inner_eq_zero hQ hκc (e.inner_eq_zero hkl'.symm)]
      simp only [map_neg, hcc, neg_neg, clifford_apply_J hκc hκJ]
    have h := LinearMap.trace_comp_comm' (R := ℝ) (C (e k)) (f ∘ₗ C (e k))
    rw [h₂, LinearMap.comp_assoc, h₁, map_neg] at h
    linarith
  set r : _ → _ → ℝ := fun k l ↦
    (leviCivitaConnection I M).curvatureFourTensor x ![u, v, e l, e k]
  have hr (k) : r k k = 0 := by
    have := (isMetricCompatible_leviCivitaConnection I).inner_curvatureTensor_eq_neg x u v (e k)
      (e k)
    simp only [r, curvatureFourTensor_apply]
    linarith [real_inner_comm (e k) ((leviCivitaConnection I M).curvatureTensor x u v (e k))]
  have hJS : Jl ∘ₗ (spinCurvature c x u v : V x →ₗ[ℝ] V x) =
      (4 : ℝ)⁻¹ • ∑ k, ∑ l, r k l • (Jl ∘ₗ C (e k) ∘ₗ C (e l)) :=
    LinearMap.ext fun s ↦ by simp [spinCurvature_apply_eq_sum_sum e, Jl, C, r, map_sum]
  rw [hJS, map_smul, map_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
  rw [map_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [map_smul]
  rcases eq_or_ne k l with rfl | hkl'
  · rw [hr, zero_smul]
  · rw [htr hkl', smul_zero]

end Frame

include hQ hkl hρ h₂ in
/-- **The twisting curvature is a complex scalar.** Read a point `x` in a Clifford frame `(τ, κ)`
carrying `c` to the Clifford multiplication of a Hermitian Clifford module `W` of an oriented
four-space whose positive half-spinors have complex dimension two, and `J` to multiplication by
`i`. If the curvature `R(u, v)` of `∇` acts on Clifford multiplication as a derivation and
commutes with `J`, then the twisting curvature is `K(u, v) = a + b J` for real numbers `a`
and `b`. -/
theorem exists_twistingCurvature_apply_eq_smul_add_smul
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s))
    (hκJ : ∀ s, κ (J x s) = Complex.I • κ s) {u v : TangentSpace I x}
    (hleib : ∀ (w : TangentSpace I x) (e : V x), cov.curvatureTensor x u v (c x w e) =
      c x ((leviCivitaConnection I M).curvatureTensor x u v w) e +
        c x w (cov.curvatureTensor x u v e))
    (hRJ : ∀ s, cov.curvatureTensor x u v (J x s) = J x (cov.curvatureTensor x u v s)) :
    ∃ a b : ℝ, ∀ s, cov.twistingCurvature c x u v s = a • s + b • J x s := by
  have hKJ (s : V x) :
      cov.twistingCurvature c x u v (J x s) = J x (cov.twistingCurvature c x u v s) := by
    rw [twistingCurvature_apply, twistingCurvature_apply, hRJ, spinCurvature_apply_J hκc hκJ,
      map_sub]
  have hKc := twistingCurvature_apply_clifford (clifford_apply_clifford hQ hκc) hleib
  -- Read in the frame, the twisting curvature commutes with `i` and with Clifford multiplication.
  set T : W →ₗ[ℝ] W := (κ.toLinearEquiv : V x →ₗ[ℝ] W) ∘ₗ cov.twistingCurvature c x u v ∘ₗ
    (κ.symm.toLinearEquiv : W →ₗ[ℝ] V x) with hTdef
  have hκJ' (w : W) : κ.symm (Complex.I • w) = J x (κ.symm w) :=
    κ.injective (by rw [hκJ, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply])
  have hκc' (y : U) (w : W) : κ.symm (ρ (ι Q y) w) = c x (τ.symm y) (κ.symm w) :=
    κ.injective (by rw [hκc, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply])
  obtain ⟨z, hz⟩ := exists_eq_smul_of_map_I_smul_of_map_ι o hQ hkl hρ h₂ (T := T)
    (fun w ↦ by simp [hTdef, hκJ', hKJ, hκJ])
    (fun y w ↦ by
      simp only [hTdef, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv, hκc', hKc, hκc,
        LinearIsometryEquiv.apply_symm_apply])
  refine ⟨z.re, z.im, fun s ↦ κ.injective ?_⟩
  have := hz (κ s)
  simp only [hTdef, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply] at this
  rw [this, map_add, map_smul, map_smul, hκJ]
  conv_lhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

include hQ hkl hρ h₂ in
/-- For a metric connection the real part of the twisting curvature vanishes: `R(u, v)` and the
spin curvature `R^S(u, v)` are skew-adjoint, so `⟪K(u, v) s, s⟫ = 0`. -/
private theorem exists_twistingCurvature_apply_eq_smul [IsContMDiffRiemannianBundle I 2 F V]
    (hcov : cov.IsMetricCompatible)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s))
    (hκJ : ∀ s, κ (J x s) = Complex.I • κ s) {u v : TangentSpace I x}
    (hleib : ∀ (w : TangentSpace I x) (e : V x), cov.curvatureTensor x u v (c x w e) =
      c x ((leviCivitaConnection I M).curvatureTensor x u v w) e +
        c x w (cov.curvatureTensor x u v e))
    (hRJ : ∀ s, cov.curvatureTensor x u v (J x s) = J x (cov.curvatureTensor x u v s)) :
    ∃ b : ℝ, ∀ s, cov.twistingCurvature c x u v s = b • J x s := by
  obtain ⟨a, b, hab⟩ :=
    exists_twistingCurvature_apply_eq_smul_add_smul o hQ hkl hρ h₂ hκc hκJ hleib hRJ
  have hJs (s : V x) : ⟪J x s, s⟫ = 0 := by
    let := InnerProductSpace.complexToReal (G := W)
    rw [← κ.inner_map_map, hκJ, real_inner_comm]
    exact real_inner_I_smul_self ℂ (κ s)
  have hK (s : V x) : ⟪cov.twistingCurvature c x u v s, s⟫ = 0 := by
    have hR := hcov.inner_curvatureTensor_eq_neg x u v s s
    rw [real_inner_comm (cov.curvatureTensor x u v s) s] at hR
    rw [twistingCurvature_apply, inner_sub_left, inner_spinCurvature_apply_self hρ hκc]
    linarith
  refine ⟨b, fun s ↦ ?_⟩
  -- The real part `a` vanishes: `0 = ⟪K s, s⟫ = a ‖s‖²`.
  have h := hK s
  rw [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left, hJs, mul_zero, add_zero,
    real_inner_self_eq_norm_sq] at h
  rcases mul_eq_zero.1 h with ha | hs
  · rw [hab, ha, zero_smul, zero_add]
  · rw [hab, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at *
    simp [hs]

include hQ hkl hρ h₂ in
/-- **The twisting curvature of a metric connection is `-(tr (J R) / n) J`.** In the setting of
`TauCeti.SeibergWitten.exists_twistingCurvature_apply_eq_smul_add_smul`, if moreover `∇` is
compatible with the metric of `V`, then the twisting curvature is the multiple
`K(u, v) = -(tr (J ∘ R(u, v)) / n) J` of `J`, where `n` is the real dimension of the fibre `V x`
and `tr` the real trace: the spin curvature `R^S(u, v)` contributes nothing to
`tr (J ∘ R(u, v))`. So `K(u, v)` is determined by the curvature of `∇` alone. -/
theorem twistingCurvature_apply_eq_neg_trace_div_smul [IsContMDiffRiemannianBundle I 2 F V]
    (hcov : cov.IsMetricCompatible)
    (hκc : ∀ v s, κ (c x v s) = ρ (ι Q (τ v)) (κ s))
    (hκJ : ∀ s, κ (J x s) = Complex.I • κ s) {u v : TangentSpace I x}
    (hleib : ∀ (w : TangentSpace I x) (e : V x), cov.curvatureTensor x u v (c x w e) =
      c x ((leviCivitaConnection I M).curvatureTensor x u v w) e +
        c x w (cov.curvatureTensor x u v e))
    (hRJ : ∀ s, cov.curvatureTensor x u v (J x s) = J x (cov.curvatureTensor x u v s))
    (s : V x) :
    cov.twistingCurvature c x u v s =
      (-LinearMap.trace ℝ (V x) ((J x : V x →ₗ[ℝ] V x) ∘ₗ cov.curvatureTensor x u v) /
        finrank ℝ (V x)) • J x s := by
  obtain ⟨b, hb⟩ :=
    exists_twistingCurvature_apply_eq_smul o hQ hkl hρ h₂ hcov hκc hκJ hleib hRJ
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have : FiniteDimensional ℝ (V x) := κ.toLinearEquiv.symm.finiteDimensional
  set Jl : V x →ₗ[ℝ] V x := (J x : V x →ₗ[ℝ] V x)
  -- `tr (J K) = tr (J R)`, since `tr (J R^S) = 0`, and `J K = b J² = -b`.
  have hK : Jl ∘ₗ cov.twistingCurvature c x u v = -(b • LinearMap.id) :=
    LinearMap.ext fun s ↦ by simp [Jl, hb, J_apply_J hκJ]
  have hJK : LinearMap.trace ℝ (V x) (Jl ∘ₗ cov.twistingCurvature c x u v) =
      LinearMap.trace ℝ (V x) (Jl ∘ₗ (cov.curvatureTensor x u v : V x →ₗ[ℝ] V x)) := by
    have : Jl ∘ₗ cov.twistingCurvature c x u v =
        Jl ∘ₗ (cov.curvatureTensor x u v : V x →ₗ[ℝ] V x) -
          Jl ∘ₗ (spinCurvature c x u v : V x →ₗ[ℝ] V x) :=
      LinearMap.ext fun s ↦ by simp [Jl, twistingCurvature_apply]
    rw [this, map_sub, trace_J_comp_spinCurvature hQ hκc hκJ, sub_zero]
  rw [hK, map_neg, map_smul, LinearMap.trace_id, smul_eq_mul] at hJK
  rw [hb]
  rcases eq_or_ne (finrank ℝ (V x)) 0 with hn | hn
  · have : Subsingleton (V x) := Module.finrank_zero_iff.1 hn
    simp [Subsingleton.elim s 0]
  · congr 1
    rw [← hJK]
    field_simp

end Manifold

end TauCeti.SeibergWitten
