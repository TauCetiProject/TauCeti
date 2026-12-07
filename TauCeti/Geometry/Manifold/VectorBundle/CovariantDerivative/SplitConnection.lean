/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Affine
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The connection split along a field of projections

Let `∇` be a connection on a vector bundle `V` and `P` a field of idempotent endomorphisms of `V`,
so that `V = im P ⊕ ker P` fibrewise. In general `∇` does not preserve the two summands: for a
section `σ` of `im P`, the component `(1 - P) ∇σ = (∇P) σ` of its derivative is the second
fundamental form of `im P`. The **split connection**

`∇ˢ = P ∇ P + (1 - P) ∇ (1 - P) = ∇ + (2 P - 1) (∇P)`

(`CovariantDerivative.splitConnection`) is the direct sum of the connections induced on `im P`
and on `ker P`: on a section `σ` of `im P` it is `∇ˢσ = P ∇σ`
(`CovariantDerivative.splitConnection_apply_of_apply_eq_self`), and on a section of `ker P` it is
`∇ˢσ = (1 - P) ∇σ` (`CovariantDerivative.splitConnection_apply_of_apply_eq_zero`). It is metric
when `∇` is and `P` is self-adjoint (`CovariantDerivative.IsMetricCompatible.splitConnection`),
and smooth when `∇` and `P` are
(`CovariantDerivative.contMDiffCovariantDerivative_splitConnection`).

The algebra behind these statements is the derivative of `P² = P`,

`(∇_v P) P + P (∇_v P) = ∇_v P`

(`CovariantDerivative.hom_apply_apply_add_apply_hom_apply`), which gives `P (∇_v P) P = 0` and
`(1 - P) (∇_v P) (1 - P) = 0`: the derivative of `P` exchanges the two summands.

On sections of either summand the second covariant derivative and the rough Laplacian of `∇ˢ`
differ from those of `∇` by first-order terms in the derivative of `P`:

`∇ˢ*∇ˢ σ = P (∇*∇σ - ∑ᵢ (∇_{eᵢ} P)(∇_{eᵢ} σ))`  if `P σ = σ`,
`∇ˢ*∇ˢ σ = (1 - P) (∇*∇σ + ∑ᵢ (∇_{eᵢ} P)(∇_{eᵢ} σ))`  if `P σ = 0`,

in any orthonormal basis `eᵢ`
(`CovariantDerivative.roughLaplacian_splitConnection_of_apply_eq_self`,
`CovariantDerivative.roughLaplacian_splitConnection_of_apply_eq_zero`).

In Taubes's analysis of the Seiberg–Witten equations on a symplectic four-manifold, `P` is the
projection of the positive spinors onto the canonical line, which is not parallel unless the
metric is Kähler. Projecting the Weitzenböck formula of a solution with the split connection
gives the coupled system of Ginzburg–Landau type for its two components
(`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Projected.System`).

## Main definitions

* `CovariantDerivative.splitConnection`: the connection `∇ + (2 P - 1) (∇P)`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Chapter VII
  (induced connections on subbundles and the second fundamental form).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [FiberBundle F V]

section Normed

variable [∀ x, NormedSpace ℝ (V x)] [VectorBundle ℝ F V]

section Algebraic

variable [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
  (cov : _root_.CovariantDerivative I F V) {P : Π x : M, V x →L[ℝ] V x} {x : M}

/-- **The derivative of an idempotent field.** If `P² = P` everywhere and `P` is differentiable
at `x`, then `(∇_v P) P + P (∇_v P) = ∇_v P` at `x`. -/
theorem hom_apply_apply_add_apply_hom_apply
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (v : TangentSpace I x) (w : V x) :
    cov.hom cov P x v (P x w) + P x (cov.hom cov P x v w) = cov.hom cov P x v w := by
  have hs := mdifferentiableAt_extend I F w
  have hPs := hP.clm_bundle_apply hs
  -- Differentiate `P (P s) = P s` for a section `s` through `w`.
  have h := hom_apply cov cov hP hPs v
  rw [show (fun y ↦ P y (P y (extend F w y))) = fun y ↦ P y (extend F w y) from
    funext fun y ↦ hPP y _, covariantDerivative_clm_apply cov cov hP hs v] at h
  simp only [extend_apply_self, map_add, hPP] at h
  rw [h]
  abel

/-- **The derivative of an idempotent field exchanges its image and kernel**:
`P (∇_v P) P = 0`. -/
theorem apply_hom_apply_apply_eq_zero
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (v : TangentSpace I x) (w : V x) :
    P x (cov.hom cov P x v (P x w)) = 0 := by
  have h := cov.hom_apply_apply_add_apply_hom_apply hP hPP v (P x w)
  rw [hPP] at h
  simpa using h

/-- **The derivative of an idempotent field exchanges its image and kernel**: on the kernel of
`P`, `∇_v P` takes values in the image of `P`. -/
theorem apply_hom_apply_eq_self_of_apply_eq_zero
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (v : TangentSpace I x) {w : V x}
    (hw : P x w = 0) :
    P x (cov.hom cov P x v w) = cov.hom cov P x v w := by
  simpa [hw] using cov.hom_apply_apply_add_apply_hom_apply hP hPP v w

/-- The **split connection** `∇ˢ = ∇ + (2 P - 1) (∇P)` of a connection `∇` along a field `P` of
endomorphisms. For an idempotent `P` it is the direct sum `P ∇ P + (1 - P) ∇ (1 - P)` of the
connections induced on the image and the kernel of `P`
(`CovariantDerivative.splitConnection_apply_of_apply_eq_self`,
`CovariantDerivative.splitConnection_apply_of_apply_eq_zero`). -/
def splitConnection (P : Π x : M, V x →L[ℝ] V x) : _root_.CovariantDerivative I F V :=
  cov.addOneForm fun x ↦
    letI := (VectorBundle.continuousLinearEquivAt ℝ F V x).isNormableSpace
    letI := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
    ((ContinuousLinearMap.postcomp (V x) ((2 : ℝ) • P x - ContinuousLinearMap.id ℝ (V x))).comp
      (cov.hom cov P x)).flip

@[simp]
theorem splitConnection_apply (σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    cov.splitConnection P σ x v =
      cov σ x v + (2 : ℝ) • P x (cov.hom cov P x v (σ x)) - cov.hom cov P x v (σ x) := by
  simp [splitConnection, add_sub_assoc]

/-- **On sections of the image of `P`**, the split connection is `∇ˢσ = P ∇σ`. -/
theorem splitConnection_apply_of_apply_eq_self {σ : Π x : M, V x}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : MDiffAt (T% σ) x)
    (hPσ : ∀ y, P y (σ y) = σ y) (v : TangentSpace I x) :
    cov.splitConnection P σ x v = P x (cov σ x v) := by
  have h := hom_apply cov cov hP hσ v
  rw [show (fun y ↦ P y (σ y)) = σ from funext hPσ] at h
  have h0 : P x (cov.hom cov P x v (σ x)) = 0 := by
    rw [← hPσ x, cov.apply_hom_apply_apply_eq_zero hP hPP]
  rw [splitConnection_apply, h0, h, smul_zero, add_zero, sub_sub_cancel]

/-- **On sections of the kernel of `P`**, the split connection is `∇ˢσ = ∇σ - P ∇σ`. -/
theorem splitConnection_apply_of_apply_eq_zero {σ : Π x : M, V x}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : MDiffAt (T% σ) x)
    (hPσ : ∀ y, P y (σ y) = 0) (v : TangentSpace I x) :
    cov.splitConnection P σ x v = cov σ x v - P x (cov σ x v) := by
  have h := hom_apply cov cov hP hσ v
  rw [show (fun y ↦ P y (σ y)) = 0 from funext hPσ, cov.zero] at h
  rw [splitConnection_apply, h]
  simp only [Pi.zero_apply, zero_apply, zero_sub, map_neg, hPP, smul_neg]
  module

/-- **The second fundamental form of the image of `P`**: on a section `σ` with `P σ = σ`,
`∇σ = ∇ˢσ + (∇P) σ`, the second term lying in the kernel of `P`. -/
theorem splitConnection_apply_add_hom_apply_of_apply_eq_self {σ : Π x : M, V x}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : MDiffAt (T% σ) x)
    (hPσ : ∀ y, P y (σ y) = σ y) (v : TangentSpace I x) :
    cov.splitConnection P σ x v + cov.hom cov P x v (σ x) = cov σ x v := by
  rw [cov.splitConnection_apply_of_apply_eq_self hP hPP hσ hPσ, hom_apply cov cov hP hσ,
    show (fun y ↦ P y (σ y)) = σ from funext hPσ, add_sub_cancel]

/-- **The second fundamental form of the kernel of `P`**: on a section `σ` with `P σ = 0`,
`∇σ = ∇ˢσ - (∇P) σ`, the second term lying in the image of `P`. -/
theorem splitConnection_apply_sub_hom_apply_of_apply_eq_zero {σ : Π x : M, V x}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : MDiffAt (T% σ) x)
    (hPσ : ∀ y, P y (σ y) = 0) (v : TangentSpace I x) :
    cov.splitConnection P σ x v - cov.hom cov P x v (σ x) = cov σ x v := by
  rw [cov.splitConnection_apply_of_apply_eq_zero hP hPP hσ hPσ, hom_apply cov cov hP hσ,
    show (fun y ↦ P y (σ y)) = 0 from funext hPσ, cov.zero]
  simp

/-- **The split connection preserves the image of `P`.** -/
theorem apply_splitConnection_apply_of_apply_eq_self {σ : Π x : M, V x}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : MDiffAt (T% σ) x)
    (hPσ : ∀ y, P y (σ y) = σ y) (v : TangentSpace I x) :
    P x (cov.splitConnection P σ x v) = cov.splitConnection P σ x v := by
  rw [cov.splitConnection_apply_of_apply_eq_self hP hPP hσ hPσ, hPP]

/-- **The split connection preserves the kernel of `P`.** -/
theorem apply_splitConnection_apply_of_apply_eq_zero {σ : Π x : M, V x}
    (hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)) x)
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : MDiffAt (T% σ) x)
    (hPσ : ∀ y, P y (σ y) = 0) (v : TangentSpace I x) :
    P x (cov.splitConnection P σ x v) = 0 := by
  rw [cov.splitConnection_apply_of_apply_eq_zero hP hPP hσ hPσ, map_sub, hPP, sub_self]

end Algebraic

section Smooth

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {P : Π x : M, V x →L[ℝ] V x}

/-- **The split connection of smooth data is smooth.** -/
theorem contMDiffCovariantDerivative_splitConnection [T2Space M]
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y))) :
    ContMDiffCovariantDerivative (cov.splitConnection P) ∞ := by
  refine ContMDiffCovariantDerivative.addOneForm ‹_› ?_
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro s hs
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro X hX
  have hDs := ((cov.contMDiff_hom cov hP).clm_bundle_apply hX).clm_bundle_apply hs
  refine ((hP.clm_bundle_apply hDs).const_smul_section (a := (2 : ℝ))).sub_section hDs |>.congr ?_
  intro y
  simp

end Smooth

section SecondOrder

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  {P : Π x : M, V x →L[ℝ] V x} [ContMDiffCovariantDerivative (cov.splitConnection P) ∞]
  {σ : Π x : M, V x}

/-- **The second covariant derivative of the split connection on the image of `P`**:
`∇ˢ²σ(u, v) = P (∇²σ(u, v) + (∇_u P)(∇_v σ))` for a smooth section `σ` with `P σ = σ`. -/
theorem secondCovariantDerivative_splitConnection_of_apply_eq_self
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : CMDiff ∞ (T% σ))
    (hPσ : ∀ y, P y (σ y) = σ y) (x : M) (u v : TangentSpace I x) :
    (cov.splitConnection P).secondCovariantDerivative covT σ x u v =
      P x (cov.secondCovariantDerivative covT σ x u v + cov.hom cov P x u (cov σ x v)) := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hPd (y : M) := hP.mdifferentiableAt (x := y) hn
  -- `∇ˢ_Y σ = P (∇_Y σ)` everywhere, a section of the image of `P`.
  have hτ : CMDiff ∞ (T% (fun y ↦ cov σ y (Y y))) := cov.contMDiff_apply hY hσ
  have hY' : (fun y ↦ cov.splitConnection P σ y (Y y)) = fun y ↦ P y (cov σ y (Y y)) :=
    funext fun y ↦ cov.splitConnection_apply_of_apply_eq_self (hPd y) hPP
      (hσ.mdifferentiableAt hn) hPσ _
  have hPτ := (hP.clm_bundle_apply hτ).mdifferentiableAt (x := x) hn
  rw [secondCovariantDerivative_apply _ covT hσ x hY,
    secondCovariantDerivative_apply _ covT hσ x hY,
    hY', cov.splitConnection_apply_of_apply_eq_self (hPd x) hPP hPτ (fun y ↦ hPP y _),
    cov.splitConnection_apply_of_apply_eq_self (hPd x) hPP (hσ.mdifferentiableAt hn) hPσ,
    covariantDerivative_clm_apply cov cov (hPd x) (hτ.mdifferentiableAt hn)]
  simp only [map_add, map_sub, hPP]
  abel

/-- **The second covariant derivative of the split connection on the kernel of `P`**:
`∇ˢ²σ(u, v) = (1 - P) (∇²σ(u, v) - (∇_u P)(∇_v σ))` for a smooth section `σ` with `P σ = 0`. -/
theorem secondCovariantDerivative_splitConnection_of_apply_eq_zero
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : CMDiff ∞ (T% σ))
    (hPσ : ∀ y, P y (σ y) = 0) (x : M) (u v : TangentSpace I x) :
    (cov.splitConnection P).secondCovariantDerivative covT σ x u v =
      (cov.secondCovariantDerivative covT σ x u v - cov.hom cov P x u (cov σ x v)) -
        P x (cov.secondCovariantDerivative covT σ x u v - cov.hom cov P x u (cov σ x v)) := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hPd (y : M) := hP.mdifferentiableAt (x := y) hn
  -- `∇ˢ_Y σ = ∇_Y σ - P (∇_Y σ)` everywhere, a section of the kernel of `P`.
  have hτ : CMDiff ∞ (T% (fun y ↦ cov σ y (Y y))) := cov.contMDiff_apply hY hσ
  have hPτ : CMDiff ∞ (T% (fun y ↦ P y (cov σ y (Y y)))) := hP.clm_bundle_apply hτ
  have hY' : (fun y ↦ cov.splitConnection P σ y (Y y)) =
      (fun y ↦ cov σ y (Y y)) - fun y ↦ P y (cov σ y (Y y)) :=
    funext fun y ↦ cov.splitConnection_apply_of_apply_eq_zero (hPd y) hPP
      (hσ.mdifferentiableAt hn) hPσ _
  have hτd : MDiffAt (T% (fun y ↦ cov σ y (Y y))) x := hτ.mdifferentiableAt hn
  have hPτd : MDiffAt (T% (fun y ↦ P y (cov σ y (Y y)))) x := hPτ.mdifferentiableAt hn
  rw [secondCovariantDerivative_apply _ covT hσ x hY,
    secondCovariantDerivative_apply _ covT hσ x hY,
    hY', cov.splitConnection_apply_of_apply_eq_zero (hPd x) hPP
      ((hτ.sub_section hPτ).mdifferentiableAt hn)
      (fun y ↦ by simp [hPP]),
    cov.splitConnection_apply_of_apply_eq_zero (hPd x) hPP (hσ.mdifferentiableAt hn) hPσ,
    cov.isCovariantDerivativeOnUniv.sub hτd hPτd, sub_apply,
    covariantDerivative_clm_apply cov cov (hPd x) hτd]
  simp only [map_add, map_sub, hPP]
  abel

/-- **The rough Laplacian of the split connection on the image of `P`**:
`∇ˢ*∇ˢ σ = P (∇*∇σ - ∑ᵢ (∇_{eᵢ} P)(∇_{eᵢ} σ))` in any orthonormal basis `eᵢ`, for a smooth
section `σ` with `P σ = σ`. -/
theorem roughLaplacian_splitConnection_of_apply_eq_self
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : CMDiff ∞ (T% σ))
    (hPσ : ∀ y, P y (σ y) = σ y) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (cov.splitConnection P).roughLaplacian covT σ x =
      P x (cov.roughLaplacian covT σ x - ∑ i, cov.hom cov P x (b i) (cov σ x (b i))) := by
  rw [roughLaplacian_eq_sum _ covT σ x b, roughLaplacian_eq_sum cov covT σ x b]
  simp only [cov.secondCovariantDerivative_splitConnection_of_apply_eq_self covT hP hPP hσ hPσ,
    map_add, map_sub, map_neg, map_sum, Finset.sum_add_distrib]
  abel

/-- **The rough Laplacian of the split connection on the kernel of `P`**:
`∇ˢ*∇ˢ σ = (1 - P) (∇*∇σ + ∑ᵢ (∇_{eᵢ} P)(∇_{eᵢ} σ))` in any orthonormal basis `eᵢ`, for a smooth
section `σ` with `P σ = 0`. -/
theorem roughLaplacian_splitConnection_of_apply_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hσ : CMDiff ∞ (T% σ))
    (hPσ : ∀ y, P y (σ y) = 0) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (cov.splitConnection P).roughLaplacian covT σ x =
      (cov.roughLaplacian covT σ x + ∑ i, cov.hom cov P x (b i) (cov σ x (b i))) -
        P x (cov.roughLaplacian covT σ x + ∑ i, cov.hom cov P x (b i) (cov σ x (b i))) := by
  rw [roughLaplacian_eq_sum _ covT σ x b, roughLaplacian_eq_sum cov covT σ x b]
  simp only [cov.secondCovariantDerivative_splitConnection_of_apply_eq_zero covT hP hPP hσ hPσ,
    map_add, map_sub, map_neg, map_sum, Finset.sum_sub_distrib]
  abel

end SecondOrder

end Normed

section Metric

variable [∀ x, InnerProductSpace ℝ (V x)] [VectorBundle ℝ F V]

/-- **The split connection of a metric connection along a field of self-adjoint idempotents is
metric.** -/
theorem IsMetricCompatible.splitConnection [IsManifold I 1 M] [ContMDiffVectorBundle 1 F V I]
    [IsContMDiffRiemannianBundle I 1 F V] {cov : _root_.CovariantDerivative I F V}
    (hcov : cov.IsMetricCompatible) {P : Π x : M, V x →L[ℝ] V x}
    (hP : MDiff
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
    (hPP : ∀ y (w : V y), P y (P y w) = P y w) (hPadj : ∀ y (a b : V y), ⟪P y a, b⟫ = ⟪a, P y b⟫) :
    (cov.splitConnection P).IsMetricCompatible := by
  refine (hcov.addOneForm_iff _).2 fun x v a b ↦ ?_
  -- `∇_v P` is self-adjoint, and the derivative of `P² = P` makes the perturbation skew.
  have hD (a b : V x) := hcov.inner_hom_eq (hP x) (Filter.Eventually.of_forall hPadj) v a b
  have hid := cov.hom_apply_apply_add_apply_hom_apply (hP x) hPP v b
  have key : ⟪a, cov.hom cov P x v (P x b)⟫ + ⟪a, P x (cov.hom cov P x v b)⟫ =
      ⟪a, cov.hom cov P x v b⟫ := by rw [← inner_add_right, hid]
  have h1 : ⟪P x (cov.hom cov P x v a), b⟫ = ⟪a, cov.hom cov P x v (P x b)⟫ := by
    rw [hPadj, hD]
  simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1, hD a b]
  linarith

end Metric

end CovariantDerivative
