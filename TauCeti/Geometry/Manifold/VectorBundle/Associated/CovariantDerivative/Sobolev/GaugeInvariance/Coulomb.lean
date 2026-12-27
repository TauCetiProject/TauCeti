/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Sobolev.CoulombSlice
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Bracket

/-!
# The Coulomb condition under Sobolev gauge transformations

Let `P` be a principal `G`-bundle over a compact Riemannian manifold `M` of dimension `n`, `Θ` a
smooth connection form on `P` and `n < 2 s`. The connections of class `H^s` on `P` are the `Θ + a`
for `a` in the `H^s` one-forms with values in `ad P`. For an `Ad`-invariant inner product on the
Lie algebra, `Θ + a` is in Coulomb gauge relative to `Θ + c` if `d_{Θ + c}* (a - c) = 0`.

This file proves that this relation is symmetric in `a` and `c`, and that it is invariant under the
action of `ξ ∈ H^(s + 1)(ad P)` on both connections by the gauge transformation
`CovariantDerivative.sobolevGaugeExp`. Both connections may be of class `H^s` only. So a connection
which is in Coulomb gauge relative to a rough connection can be exchanged with it, and a gauge
transformation can be moved from one of the two connections to the other.

## Main results

* `TauCeti.AssociatedBundle.sobolevFormalAdjointAddCLM_sub_eq_zero_comm`: relative Coulomb gauge is
  symmetric.
* `TauCeti.AssociatedBundle.sobolevFormalAdjointAddCLM_sobolevGaugeExp_sub_eq_zero_iff`: relative
  Coulomb gauge is gauge invariant.

## Implementation notes

The condition `d_c* β = 0` says that `β` is orthogonal to the range of `d_c` on `H^(s + 1)`.
Symmetry follows since `d_a ξ - d_c ξ = [a - c, ξ]` is orthogonal to `a - c`. For the invariance,
the functional `w ↦ ⟨a - c, d_c w⟩` along the flow of `ξ` solves a linear differential equation in
the dual of `H^(s + 1)(ad P)`, by the Leibniz rule `d_c [ξ, w] = [d_c ξ, w] + [ξ, d_c w]`, so it
vanishes at all times if it does so once. This avoids Sobolev sections of the bundle of groups.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3.1 and §4.2.1 (relative Coulomb gauge, its symmetry and invariance).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module TauCeti
open scoped Manifold ContDiff Topology
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

-- Instance search does not find the operator norm on bilinear maps inside the space of trilinear
-- maps below.
attribute [local instance] CovariantDerivative.instNormedAddCommGroupBilinearCLM
  CovariantDerivative.instNormedSpaceBilinearCLM

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {EG : Type*} [NormedAddCommGroup EG] {HG : Type*} [TopologicalSpace HG]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : M → Type*} [TopologicalSpace (TotalSpace G P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle G P] [∀ x, MulAction Gᵐᵒᵖ (P x)] [PrincipalBundle G P]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### The Coulomb condition along a flow

The gauge invariance of the Coulomb condition is a statement about bounded operators on Banach
spaces: `X` stands for the infinitesimal gauge transformations of class `H^(s + 1)`, `Y` for the
one-forms of class `H^s`, `p` for the `L²` pairing, `K` for the bracket of a one-form with a section
and `D + K c` for the connection `∇_c`. -/

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {p : Y →L[ℝ] Y →L[ℝ] ℝ} {D : X →L[ℝ] Y} {K : Y →L[ℝ] X →L[ℝ] Y}

/-- If `b - a` is orthogonal to the range of `∇_a`, then it is orthogonal to that of `∇_b`. -/
private theorem comp_add_eq_zero_of_skew (hp : ∀ α β, p α β = p β α)
    (hK : ∀ α β y, p (K α y) β = -p α (K β y)) {a b : Y} (h : p (b - a) ∘L (D + K a) = 0) :
    p (a - b) ∘L (D + K b) = 0 := by
  ext w
  have h₁ : p (b - a) ((D + K a) w) = 0 := congr($h w)
  have h₂ : p (b - a) (K (b - a) w) = 0 := by
    have := hK (b - a) (b - a) w
    rw [hp] at this
    linarith
  have h₃ : (D + K b) w = (D + K a) w + K (b - a) w := by simp
  rw [ContinuousLinearMap.comp_apply, h₃, ← neg_sub b a, map_neg, neg_apply, map_add, h₁, h₂]
  simp

/-- Let `a` and `c` be integral curves of `y ↦ ∇_y ξ`. If `a - c` is orthogonal to the range of
`∇_c` at one time, then so it is at all times. -/
private theorem comp_add_eq_zero_of_hasDerivAt (hK : ∀ α β y, p (K α y) β = -p α (K β y))
    {ξ : X} {S : X →L[ℝ] X}
    (hS : ∀ c w, (D + K c) (S w) = K ((D + K c) ξ) w - K ((D + K c) w) ξ) {a c : ℝ → Y}
    (ha : ∀ t, HasDerivAt a ((D + K (a t)) ξ) t) (hc : ∀ t, HasDerivAt c ((D + K (c t)) ξ) t)
    {t₀ : ℝ} (h₀ : p (a t₀ - c t₀) ∘L (D + K (c t₀)) = 0) (t : ℝ) :
    p (a t - c t) ∘L (D + K (c t)) = 0 := by
  -- The functional `L = ⟨a - c, ∇_c ·⟩` solves the linear equation `L' = L ∘ S`.
  refine congrFun ((continuous_const (y := (ContinuousLinearMap.compL ℝ X X ℝ).flip
    S)).eq_of_hasDerivAt_clm_apply (v := fun t ↦ p (a t - c t) ∘L (D + K (c t))) (w := fun _ ↦ 0)
    (fun t ↦ ?_) (fun t ↦ by simpa using hasDerivAt_const t (0 : X →L[ℝ] ℝ)) h₀) t
  have h₁ : HasDerivAt (fun t ↦ p (a t - c t)) (p ((D + K (a t)) ξ - (D + K (c t)) ξ)) t :=
    p.hasFDerivAt.comp_hasDerivAt t ((ha t).sub (hc t))
  have h₂ : HasDerivAt (fun t ↦ D + K (c t)) (K ((D + K (c t)) ξ)) t :=
    (K.hasFDerivAt.comp_hasDerivAt t (hc t)).const_add D
  refine (h₁.clm_comp h₂).congr_deriv (ContinuousLinearMap.ext fun w ↦ ?_)
  have h₃ : (D + K (a t)) ξ - (D + K (c t)) ξ = K (a t - c t) ξ := by simp
  -- Unfold the applications of the composites of bounded operators.
  change p ((D + K (a t)) ξ - (D + K (c t)) ξ) ((D + K (c t)) w) +
    p (a t - c t) (K ((D + K (c t)) ξ) w) = p (a t - c t) ((D + K (c t)) (S w))
  rw [h₃, hK, hS, ContinuousLinearMap.map_sub (p (a t - c t))]
  exact neg_add_eq_sub _ _

/-- The Leibniz rule for `∇_c` extends from dense sets of `c`, `ξ` and `w`. -/
private theorem leibniz_of_denseRange {L : X →L[ℝ] X →L[ℝ] X} {σ τ : Type*} {iX : σ → X}
    {iY : τ → Y} (hiX : DenseRange iX) (hiY : DenseRange iY)
    (h : ∀ γ φ ψ, (D + K (iY γ)) (L (iX φ) (iX ψ)) =
      K ((D + K (iY γ)) (iX φ)) (iX ψ) - K ((D + K (iY γ)) (iX ψ)) (iX φ)) (c : Y) (ξ w : X) :
    (D + K c) (L ξ w) = K ((D + K c) ξ) w - K ((D + K c) w) ξ := by
  refine hiY.induction_on (p := fun c ↦ (D + K c) (L ξ w) = K ((D + K c) ξ) w -
    K ((D + K c) w) ξ) c (isClosed_eq (by fun_prop) (by fun_prop)) fun γ ↦ ?_
  refine hiX.induction_on (p := fun ξ ↦ (D + K (iY γ)) (L ξ w) = K ((D + K (iY γ)) ξ) w -
    K ((D + K (iY γ)) w) ξ) ξ (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  exact hiX.induction_on (p := fun w ↦ (D + K (iY γ)) (L (iX φ) w) = K ((D + K (iY γ)) (iX φ)) w -
    K ((D + K (iY γ)) w) (iX φ)) w (isClosed_eq (by fun_prop) (by fun_prop)) (h γ φ)

/-- Skew-adjointness of the bracket extends from dense sets. -/
private theorem skew_of_denseRange {σ τ : Type*} {iX : σ → X} {iY : τ → Y} (hiX : DenseRange iX)
    (hiY : DenseRange iY)
    (h : ∀ α β y, p (K (iY α) (iX y)) (iY β) = -p (iY α) (K (iY β) (iX y))) (α β : Y) (y : X) :
    p (K α y) β = -p α (K β y) := by
  refine hiY.induction_on (p := fun α ↦ p (K α y) β = -p α (K β y)) α
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  refine hiY.induction_on (p := fun β ↦ p (K (iY φ) y) β = -p (iY φ) (K β y)) β
    (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ ?_
  exact hiX.induction_on (p := fun y ↦ p (K (iY φ) y) (iY ψ) = -p (iY φ) (K (iY ψ) y)) y
    (isClosed_eq (by fun_prop) (by fun_prop)) (h φ ψ)

end Abstract

section Operators

variable [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG}
  [LieGroup IG ∞ G] [T2Space M] [CompactSpace M]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}

/-! ### The operators on Sobolev spaces -/

/-- The bracket of `ad P`-valued one-forms of class `H^s` with `H^(s + 1)` sections of `ad P`. -/
private def bracketL (hs : finrank ℝ (CoordinateSpace n) < 2 * s) :
    B.sobolevSpace s →L[ℝ] A.sobolevSpace (s + 1) →L[ℝ] B.sobolevSpace s :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip (A.inclusion (lt_add_one s).le) ∘L
    B.sobolevBilinOfFinrankLtTwoMulL A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs

private theorem bracketL_apply (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (α : B.sobolevSpace s)
    (y : A.sobolevSpace (s + 1)) :
    bracketL A B hs α y =
      B.sobolevBilinOfFinrankLtTwoMulL A B (oneFormAction I₀ IG P (AdjointModule IG G)) hs α
        (A.inclusion (lt_add_one s).le y) :=
  rfl

private theorem bracketL_ofContMDiffSection (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (a : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x⟯)
    (φ : Cₛ^∞⟮I₀; AdjointModule IG G, AdjointBundle IG G P⟯) :
    bracketL A B hs (B.ofContMDiffSection s a) (A.ofContMDiffSection (s + 1) φ) =
      B.ofContMDiffSection s
        (((oneFormAction I₀ IG P (AdjointModule IG G)).clmApply a).clmApply φ) := by
  rw [bracketL_apply, SquareChartPartition.inclusion_ofContMDiffSection,
    SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection]

variable [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)

/-- The connection `∇` on `H^(s + 1)` sections of `ad P`. -/
private def connectionL (s : ℝ) : A.sobolevSpace (s + 1) →L[ℝ] B.sobolevSpace s :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  (covariantDerivative (F := AdjointModule IG G) Θ).sobolevCovariantDerivativeCLM A B
    (le_refl (s + 1))

private theorem connectionL_ofContMDiffSection
    (φ : Cₛ^∞⟮I₀; AdjointModule IG G, AdjointBundle IG G P⟯) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    connectionL A B hΘ s (A.ofContMDiffSection (s + 1) φ) = B.ofContMDiffSection s
      ((covariantDerivative (F := AdjointModule IG G) Θ).smoothCovariantDerivative φ) :=
  haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  CovariantDerivative.sobolevCovariantDerivativeCLM_ofContMDiffSection ..

private theorem sobolevCovariantDerivativeAddCLM_eq (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (c : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevCovariantDerivativeAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
        c = connectionL A B hΘ s + bracketL A B hs c := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  ext1 u
  rw [CovariantDerivative.sobolevCovariantDerivativeAddCLM_apply,
    SquareChartPartition.inclusion_self, add_apply, bracketL_apply, connectionL]

omit [T2Space M] [CompactSpace M]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)] in
/-- The Leibniz rule for the connection `∇ + γ` and the bracket of smooth sections of `ad P`. -/
private theorem smoothCovariantDerivative_lie
    (γ : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x⟯)
    (φ ψ : Cₛ^∞⟮I₀; AdjointModule IG G, AdjointBundle IG G P⟯) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).smoothCovariantDerivative
          (((AdjointBundle.lieSection IG G P I₀).clmApply φ).clmApply ψ) +
        ((oneFormAction I₀ IG P (AdjointModule IG G)).clmApply γ).clmApply
          (((AdjointBundle.lieSection IG G P I₀).clmApply φ).clmApply ψ) =
      ((oneFormAction I₀ IG P (AdjointModule IG G)).clmApply
          ((covariantDerivative (F := AdjointModule IG G) Θ).smoothCovariantDerivative φ +
            ((oneFormAction I₀ IG P (AdjointModule IG G)).clmApply γ).clmApply φ)).clmApply ψ -
        ((oneFormAction I₀ IG P (AdjointModule IG G)).clmApply
          ((covariantDerivative (F := AdjointModule IG G) Θ).smoothCovariantDerivative ψ +
            ((oneFormAction I₀ IG P (AdjointModule IG G)).clmApply γ).clmApply ψ)).clmApply φ := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  refine ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have hlie : ⇑(((AdjointBundle.lieSection IG G P I₀).clmApply φ).clmApply ψ) =
      fun y ↦ ⁅φ y, ψ y⁆ := funext fun y ↦ by
    rw [ContMDiffSection.clmApply_apply, ContMDiffSection.clmApply_apply,
      AdjointBundle.lieSection_apply_apply]
  simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
    CovariantDerivative.smoothCovariantDerivative_apply, ContMDiffSection.clmApply_apply,
    add_apply, sub_apply, oneFormAction_apply, infinitesimalAction_adjointModule_apply, hlie,
    AdjointBundle.lieSection_apply_apply,
    covariantDerivative_lie Θ φ.mdifferentiableAt ψ.mdifferentiableAt, add_lie]
  rw [← lie_skew (φ x) (covariantDerivative (F := AdjointModule IG G) Θ ψ x v),
    leibniz_lie (γ x v), ← lie_skew (φ x) ⁅γ x v, ψ x⁆]
  abel

private theorem leibniz_ofContMDiffSection (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hs' : finrank ℝ (CoordinateSpace n) < 2 * (s + 1))
    (γ : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x⟯)
    (φ ψ : Cₛ^∞⟮I₀; AdjointModule IG G, AdjointBundle IG G P⟯) :
    (connectionL A B hΘ s + bracketL A B hs (B.ofContMDiffSection s γ))
        (A.sobolevBilinOfFinrankLtTwoMulL A A (AdjointBundle.lieSection IG G P I₀) hs'
          (A.ofContMDiffSection (s + 1) φ) (A.ofContMDiffSection (s + 1) ψ)) =
      bracketL A B hs ((connectionL A B hΘ s + bracketL A B hs (B.ofContMDiffSection s γ))
          (A.ofContMDiffSection (s + 1) φ)) (A.ofContMDiffSection (s + 1) ψ) -
        bracketL A B hs ((connectionL A B hΘ s + bracketL A B hs (B.ofContMDiffSection s γ))
          (A.ofContMDiffSection (s + 1) ψ)) (A.ofContMDiffSection (s + 1) φ) := by
  simp only [add_apply, SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
    connectionL_ofContMDiffSection, bracketL_ofContMDiffSection, ← map_add, ← map_sub]
  exact congrArg _ (smoothCovariantDerivative_lie hΘ γ φ ψ)

/-- **The Leibniz rule for a connection of class `H^s`** and the bracket of `H^(s + 1)` sections of
`ad P`: `∇_c ⁅ξ, w⁆ = [∇_c ξ, w] - [∇_c w, ξ]`. -/
private theorem connectionL_add_bracketL_lie (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hs' : finrank ℝ (CoordinateSpace n) < 2 * (s + 1)) (c : B.sobolevSpace s)
    (ξ w : A.sobolevSpace (s + 1)) :
    (connectionL A B hΘ s + bracketL A B hs c)
        (A.sobolevBilinOfFinrankLtTwoMulL A A (AdjointBundle.lieSection IG G P I₀) hs' ξ w) =
      bracketL A B hs ((connectionL A B hΘ s + bracketL A B hs c) ξ) w -
        bracketL A B hs ((connectionL A B hΘ s + bracketL A B hs c) w) ξ :=
  leibniz_of_denseRange (A.denseRange_ofContMDiffSection (s + 1))
    (B.denseRange_ofContMDiffSection s)
    (leibniz_ofContMDiffSection A B hΘ hs hs') c ξ w

/-- The flow equation for `t ↦ exp(t ξ) · b`. -/
private theorem hasDerivAt_sobolevGaugeExp (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (ξ : A.sobolevSpace (s + 1)) (b : B.sobolevSpace s) (t : ℝ) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    HasDerivAt (fun t : ℝ ↦ (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs (t • ξ) b)
      ((connectionL A B hΘ s + bracketL A B hs
        ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs (t • ξ) b)) ξ) t := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  rw [← sobolevCovariantDerivativeAddCLM_eq]
  exact CovariantDerivative.hasDerivAt_sobolevGaugeExp_smul _ A B _ hs ξ b t

end Operators

section Metric

variable [InnerProductSpace ℝ EG] [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG}
  [LieGroup IG ∞ G] [T2Space M] [CompactSpace M] [IsIsometricSMul G (AdjointModule IG G)]
  [ContMDiffVectorBundle ∞ (AdjointModule IG G) (AdjointBundle IG G P) 𝓘(ℝ, CoordinateSpace n)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (AdjointModule IG G →L[ℝ] ℝ)
    (fun x ↦ AdjointBundle IG G P x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n →L[ℝ] AdjointModule IG G) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] AdjointBundle IG G P x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)) {s : ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

/-- The `L²` pairing of `ad P`-valued one-forms of class `H^s`. -/
private def pairingL [MeasurableSpace M] [BorelSpace M] (h : 0 ≤ s + s) :
    B.sobolevSpace s →L[ℝ] B.sobolevSpace s →L[ℝ] ℝ :=
  B.sobolevMetricPairing B
    (hilbertSchmidtRiemannianMetric I₀ M ∞ (AdjointModule IG G) (AdjointBundle IG G P)) h

private theorem skew_ofContMDiffSection [MeasurableSpace M] [BorelSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (h : 0 ≤ s + s)
    (α β : Cₛ^∞⟮I₀; CoordinateSpace n →L[ℝ] AdjointModule IG G,
      fun x : M ↦ TangentSpace I₀ x →L[ℝ] AdjointBundle IG G P x⟯)
    (y : Cₛ^∞⟮I₀; AdjointModule IG G, AdjointBundle IG G P⟯) :
    pairingL B h (bracketL A B hs (B.ofContMDiffSection s α) (A.ofContMDiffSection (s + 1) y))
        (B.ofContMDiffSection s β) =
      -pairingL B h (B.ofContMDiffSection s α)
        (bracketL A B hs (B.ofContMDiffSection s β) (A.ofContMDiffSection (s + 1) y)) := by
  simp only [bracketL_ofContMDiffSection, pairingL,
    SquareChartPartition.sobolevMetricPairing_ofContMDiffSection, ← integral_neg,
    ContMDiffSection.clmApply_apply, hilbertSchmidtRiemannianMetric_inner_oneFormAction_left]

/-- The bracket with a section of `ad P` is skew-adjoint for the `L²` pairing. -/
private theorem pairingL_bracketL [MeasurableSpace M] [BorelSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (h : 0 ≤ s + s) (α β : B.sobolevSpace s)
    (y : A.sobolevSpace (s + 1)) :
    pairingL B h (bracketL A B hs α y) β = -pairingL B h α (bracketL A B hs β y) :=
  skew_of_denseRange (A.denseRange_ofContMDiffSection (s + 1))
    (B.denseRange_ofContMDiffSection s)
    (skew_ofContMDiffSection A B hs h) α β y

variable [ContMDiffFiberBundle ∞ G P 𝓘(ℝ, CoordinateSpace n) IG]
  {Θ : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod IG) (ManifoldTotalSpace G P) EG 1}
  (hΘ : IsConnectionForm Θ)

/-- **The Coulomb condition in weak form**: `∇_c* β = 0` if and only if `β` is orthogonal to the
range of `∇_c`. -/
private theorem sobolevFormalAdjointAddCLM_eq_zero_iff [MeasurableSpace M] [BorelSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (h : 0 ≤ s + s) (c β : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le c β = 0 ↔
      pairingL B h β ∘L (connectionL A B hΘ s + bracketL A B hs c) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  have h₁ : 0 ≤ s - 1 + (s + 1) := by linarith
  have key (u : A.sobolevSpace (s + 1)) :=
    (isMetricCompatible_covariantDerivative (F := AdjointModule IG G)
      hΘ).sobolevMetricPairing_sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) hs c (le_refl (s + 1)) (lt_add_one s).le le_rfl
        (sub_add_cancel s 1).le le_rfl (sub_one_lt s).le h₁ h β u
  rw [sobolevCovariantDerivativeAddCLM_eq A B hΘ hs] at key
  refine ⟨fun h₀ ↦ ContinuousLinearMap.ext fun u ↦ ?_, fun h₀ ↦ ?_⟩
  · refine (key u).symm.trans ?_
    rw [h₀, map_zero, zero_apply]
  · exact A.eq_zero_of_forall_sobolevMetricPairing_eq_zero A _ h₁ fun ψ ↦
      (key _).trans congr($h₀ (A.ofContMDiffSection (s + 1) ψ))

private theorem nonneg_add_self (hs : finrank ℝ (CoordinateSpace n) < 2 * s) : 0 ≤ s + s := by
  have : (0 : ℝ) ≤ finrank ℝ (CoordinateSpace n) := Nat.cast_nonneg _
  linarith

/-- **Being in relative Coulomb gauge is symmetric.** For connections `Θ + a` and `Θ + b` of class
`H^s`, `dim M < 2 s`, on a principal bundle over a compact Riemannian manifold, and an
`Ad`-invariant inner product on the Lie algebra, `d_{Θ + a}* (b - a) = 0` if and only if
`d_{Θ + b}* (a - b) = 0`. -/
theorem sobolevFormalAdjointAddCLM_sub_eq_zero_comm (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (a b : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le a (b - a) = 0 ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le b (a - b) = 0 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h := nonneg_add_self hs
  have hp (α β : B.sobolevSpace s) : pairingL B h α β = pairingL B h β α :=
    B.sobolevMetricPairing_comm B _ h α β
  rw [sobolevFormalAdjointAddCLM_eq_zero_iff A B hΘ hs h,
    sobolevFormalAdjointAddCLM_eq_zero_iff A B hΘ hs h]
  exact ⟨comp_add_eq_zero_of_skew hp (pairingL_bracketL A B hs h),
    comp_add_eq_zero_of_skew hp (pairingL_bracketL A B hs h)⟩

/-- The gauge invariance of the weak form of the Coulomb condition. -/
private theorem pairingL_sobolevGaugeExp_sub [MeasurableSpace M] [BorelSpace M]
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (h : 0 ≤ s + s) (ξ : A.sobolevSpace (s + 1))
    {a c : B.sobolevSpace s}
    (h₀ : pairingL B h (a - c) ∘L (connectionL A B hΘ s + bracketL A B hs c) = 0) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    pairingL B h ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a -
        (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ c) ∘L
      (connectionL A B hΘ s + bracketL A B hs
        ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ c)) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  set e := (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
    (oneFormAction I₀ IG P (AdjointModule IG G)) hs with he
  have he₀ (b : B.sobolevSpace s) : e ((0 : ℝ) • ξ) b = b := by
    rw [zero_smul, he, CovariantDerivative.sobolevGaugeExp_zero]
  have hs' : finrank ℝ (CoordinateSpace n) < 2 * (s + 1) := by linarith
  have key := comp_add_eq_zero_of_hasDerivAt (a := fun t : ℝ ↦ e (t • ξ) a)
    (c := fun t : ℝ ↦ e (t • ξ) c) (t₀ := 0) (pairingL_bracketL A B hs h)
    (fun c w ↦ connectionL_add_bracketL_lie A B hΘ hs hs' c ξ w)
    (hasDerivAt_sobolevGaugeExp A B hΘ hs ξ a) (hasDerivAt_sobolevGaugeExp A B hΘ hs ξ c)
    (by rw [he₀, he₀, h₀]) 1
  rwa [one_smul] at key

/-- **The Coulomb condition is gauge invariant.** For connections `Θ + a` and `Θ + c` of class
`H^s`, `dim M < 2 s`, on a principal bundle over a compact Riemannian manifold, an `Ad`-invariant
inner product on the Lie algebra and `ξ ∈ H^(s + 1)(ad P)`, the connection `Θ + exp(ξ) · a` is in
Coulomb gauge relative to `Θ + exp(ξ) · c` if and only if `Θ + a` is so relative to `Θ + c`. -/
theorem sobolevFormalAdjointAddCLM_sobolevGaugeExp_sub_eq_zero_iff
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (ξ : A.sobolevSpace (s + 1))
    (a c : B.sobolevSpace s) :
    haveI := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
    (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le
        ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
          (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ c)
        ((covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
            (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ a -
          (covariantDerivative (F := AdjointModule IG G) Θ).sobolevGaugeExp A B
            (oneFormAction I₀ IG P (AdjointModule IG G)) hs ξ c) = 0 ↔
      (covariantDerivative (F := AdjointModule IG G) Θ).sobolevFormalAdjointAddCLM A B B
        (oneFormAction I₀ IG P (AdjointModule IG G)) (sub_add_cancel s 1).le hs le_rfl
        (sub_one_lt s).le c (a - c) = 0 := by
  have := contMDiffCovariantDerivative_covariantDerivative (F := AdjointModule IG G) hΘ ⊤
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h := nonneg_add_self hs
  rw [sobolevFormalAdjointAddCLM_eq_zero_iff A B hΘ hs h,
    sobolevFormalAdjointAddCLM_eq_zero_iff A B hΘ hs h]
  refine ⟨fun h₀ ↦ ?_, pairingL_sobolevGaugeExp_sub A B hΘ hs h ξ⟩
  have key := pairingL_sobolevGaugeExp_sub A B hΘ hs h (-ξ) h₀
  rwa [CovariantDerivative.sobolevGaugeExp_neg_sobolevGaugeExp,
    CovariantDerivative.sobolevGaugeExp_neg_sobolevGaugeExp] at key

end Metric

end TauCeti.AssociatedBundle
