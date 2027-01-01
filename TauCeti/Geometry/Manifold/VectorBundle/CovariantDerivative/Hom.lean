/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# The induced connection on a Hom bundle

Connections on `V` and `W` induce a connection on the native bundle `Hom(V, W)`.
Its evaluation rule is `((∇ A)(X)) s = ∇_X (A s) - A (∇_X s)`.
This rule uniquely determines the induced connection on differentiable sections,
and makes the identity endomorphism parallel. On normed bundles it gives the Leibniz
bound `‖∇_v (A s)‖ ≤ ‖∇_v A‖ ‖s‖ + ‖A‖ ‖∇_v s‖`
(`CovariantDerivative.norm_covariantDerivative_clm_apply_le`).
Changing the connections on `V` and `W` changes
it by their difference tensors (`CovariantDerivative.hom_apply_sub_hom_apply`). Iterating this
construction supplies the connections on covariant tensors needed to differentiate curvature,
with bilinear evaluation rule `CovariantDerivative.hom_hom_apply`. A field of bilinear maps is
parallel at a point exactly when the connections satisfy the Leibniz rule for it there
(`CovariantDerivative.hom_hom_eq_zero_iff`).

The source bundle has finite rank; the target bundle need not. The construction
uses Mathlib's tensoriality criterion, rather than a choice of bundle frame.
At a point where `A` is not differentiable the operator is defined to be zero,
since the axioms of a native covariant derivative concern differentiable inputs.

The convention follows J. M. Lee, *Introduction to Riemannian Manifolds*,
second edition, Chapter 4 (induced connections on tensor bundles).
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle G W] [VectorBundle 𝕜 G W]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)

private def homAux (A : Π x : M, V x →L[𝕜] W x) (s : Π x : M, V x) (x : M) :
    TangentSpace I x →L[𝕜] W x :=
  covW (fun y ↦ A y (s y)) x - (A x).comp (covV s x)

omit [CompleteSpace 𝕜] [IsManifold I 1 M] [FiniteDimensional 𝕜 F]
  [ContMDiffVectorBundle 1 F V I] in
private theorem tensorialAt_homAux {A : Π x : M, V x →L[𝕜] W x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x) :
    TensorialAt I F (fun s ↦ homAux covV covW A s x) x where
  add {s t} hs ht := by
    have hsum : (fun y ↦ A y ((s + t) y)) =
        (fun y ↦ A y (s y)) + fun y ↦ A y (t y) := by ext y; simp
    simp only [homAux, hsum, covW.isCovariantDerivativeOnUniv.add
      (hA.clm_bundle_apply hs) (hA.clm_bundle_apply ht),
      covV.isCovariantDerivativeOnUniv.add hs ht]
    ext v
    simp
    abel
  smul {f s} hf hs := by
    have hsmul : (fun y ↦ A y ((f • s) y)) = f • fun y ↦ A y (s y) := by
      ext y; simp
    simp only [homAux, hsmul, covW.isCovariantDerivativeOnUniv.leibniz
      (hA.clm_bundle_apply hs) hf, covV.isCovariantDerivativeOnUniv.leibniz hs hf]
    ext v
    simp
    module

open scoped Classical in
private def homValue (A : Π x : M, V x →L[𝕜] W x) (x : M) :
    TangentSpace I x →L[𝕜] V x →L[𝕜] W x :=
  letI := (VectorBundle.continuousLinearEquivAt 𝕜 F V x).isNormableSpace
  letI := (VectorBundle.continuousLinearEquivAt 𝕜 G W x).isNormableSpace
  letI := (VectorBundle.continuousLinearEquivAt 𝕜 E (TangentSpace I) x).isNormableSpace
  if hA : MDiffAt
    (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x then
    (TensorialAt.mkHom (fun s ↦ homAux covV covW A s x) x
      (tensorialAt_homAux covV covW hA)).flip
  else 0

private theorem homValue_apply {A : Π x : M, V x →L[𝕜] W x} {s : Π x : M, V x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x)
    (hs : MDiffAt (T% s) x) (v : TangentSpace I x) :
    homValue covV covW A x v (s x) =
      covW (fun y ↦ A y (s y)) x v - A x (covV s x v) := by
  simp only [homValue, dite_eq_left hA, ContinuousLinearMap.flip_apply,
    TensorialAt.mkHom_apply _ hs, homAux, sub_apply,
    ContinuousLinearMap.comp_apply]

/-- The connection on the native Hom bundle induced by connections on its source and target.
It is characterized on differentiable inputs by `CovariantDerivative.hom_apply`. -/
def hom : CovariantDerivative I (F →L[𝕜] G) (fun x ↦ V x →L[𝕜] W x) where
  toFun := homValue covV covW
  isCovariantDerivativeOnUniv := {
    add := by
      intro A B x hA hB _
      ext v u
      let s := extend F u
      have hs : MDiffAt (T% s) x := mdifferentiableAt_extend ..
      have hsum : (fun y ↦ (A + B) y (s y)) =
          (fun y ↦ A y (s y)) + fun y ↦ B y (s y) := by ext y; simp
      have heq : s x = u := extend_apply_self ..
      rw [← heq]
      simp only [add_apply, homValue_apply covV covW
        (mdifferentiableAt_add_section hA hB) hs, homValue_apply covV covW hA hs,
        homValue_apply covV covW hB hs, hsum,
        covW.isCovariantDerivativeOnUniv.add (hA.clm_bundle_apply hs) (hB.clm_bundle_apply hs)]
      simp
      abel
    leibniz := by
      intro A f x hA hf _
      ext v u
      let s := extend F u
      have hs : MDiffAt (T% s) x := mdifferentiableAt_extend ..
      have hsmul : (fun y ↦ (f • A) y (s y)) = f • fun y ↦ A y (s y) := by ext y; simp
      have heq : s x = u := extend_apply_self ..
      rw [← heq]
      simp only [homValue_apply covV covW (hf.smul_section hA) hs,
        add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, homValue_apply covV covW hA hs, hsmul,
        covW.isCovariantDerivativeOnUniv.leibniz (hA.clm_bundle_apply hs) hf]
      simp
      module }

/-- Evaluation of the induced Hom connection on a differentiable homomorphism and section. -/
theorem hom_apply {A : Π x : M, V x →L[𝕜] W x} {s : Π x : M, V x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x)
    (hs : MDiffAt (T% s) x) (v : TangentSpace I x) :
    covV.hom covW A x v (s x) =
      covW (fun y ↦ A y (s y)) x v - A x (covV s x v) :=
  homValue_apply covV covW hA hs v

/-- **Leibniz rule for a homomorphism applied to a section.** For a differentiable homomorphism
`A` and a differentiable section `s`, `∇_v (A s) = (∇_v A) s + A (∇_v s)`. -/
theorem covariantDerivative_clm_apply {A : Π x : M, V x →L[𝕜] W x} {s : Π x : M, V x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x)
    (hs : MDiffAt (T% s) x) (v : TangentSpace I x) :
    covW (fun y ↦ A y (s y)) x v = covV.hom covW A x v (s x) + A x (covV s x v) := by
  rw [hom_apply covV covW hA hs v, sub_add_cancel]

/-- **A parallel homomorphism commutes with covariant differentiation.** If the homomorphism `A`
is parallel at `x`, then `∇_v (A s) = A (∇_v s)` for every section `s` differentiable at `x`. -/
theorem covariantDerivative_clm_apply_of_hom_eq_zero {A : Π x : M, V x →L[𝕜] W x}
    {s : Π x : M, V x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x)
    (hs : MDiffAt (T% s) x) (hpar : covV.hom covW A x = 0) (v : TangentSpace I x) :
    covW (fun y ↦ A y (s y)) x v = A x (covV s x v) := by
  rw [covariantDerivative_clm_apply covV covW hA hs v, hpar]
  simp

/-- Evaluate the induced Hom connection on a fibre vector using its local extension. -/
theorem hom_apply_eq_extend {A : Π x : M, V x →L[𝕜] W x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x)
    (v : TangentSpace I x) (u : V x) :
    covV.hom covW A x v u =
      covW (fun y ↦ A y (extend F u y)) x v - A x (covV (extend F u) x v) := by
  simpa using hom_apply covV covW hA (mdifferentiableAt_extend I F u) v

/-- At a nondifferentiable Hom section the induced connection uses the zero extension. -/
@[simp] theorem hom_eq_zero_of_not_mdifferentiableAt {A : Π x : M, V x →L[𝕜] W x} {x : M}
    (hA : ¬ MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x) :
    covV.hom covW A x = 0 := by
  simp [hom, homValue, hA]

/-- The evaluation rule uniquely determines the covariant derivative of a differentiable
Hom section at a point. -/
theorem hom_eq_of_apply {A : Π x : M, V x →L[𝕜] W x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x)
    (D : TangentSpace I x →L[𝕜] V x →L[𝕜] W x)
    (hD : ∀ s : Π x : M, V x, MDiffAt (T% s) x → ∀ v : TangentSpace I x,
      D v (s x) = covW (fun y ↦ A y (s y)) x v - A x (covV s x v)) :
    D = covV.hom covW A x := by
  ext v u
  simpa using (hD (extend F u) (mdifferentiableAt_extend ..) v).trans
    (hom_apply covV covW hA (mdifferentiableAt_extend I F u) v).symm

/-- The induced Hom connection commutes with negation: `∇(-A) = -∇A`. -/
@[simp] theorem hom_neg (A : Π x : M, V x →L[𝕜] W x) (x : M) :
    covV.hom covW (-A) x = -covV.hom covW A x := by
  by_cases hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x
  · exact (covV.hom covW).isCovariantDerivativeOnUniv.neg hA
  · have hA' : ¬ MDiffAt
        (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y ((-A) y)) x :=
      fun h ↦ hA (by simpa using mdifferentiableAt_neg_section h)
    simp [hom_eq_zero_of_not_mdifferentiableAt covV covW hA,
      hom_eq_zero_of_not_mdifferentiableAt covV covW hA']

/-- The identity endomorphism is parallel for the induced endomorphism connection. -/
@[simp] theorem hom_id (x : M) :
    covV.hom covV (fun y ↦ ContinuousLinearMap.id 𝕜 (V y)) x = 0 := by
  ext v u
  by_cases hA : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F)
    (E := fun z ↦ V z →L[𝕜] V z) y (ContinuousLinearMap.id 𝕜 (V y))) x
  · simpa using hom_apply covV covV hA (mdifferentiableAt_extend I F u) v
  · simp [hom_eq_zero_of_not_mdifferentiableAt covV covV hA]

/-- The covariant derivative of the complementary endomorphism field `1 - P` is `-∇P`. -/
@[simp] theorem hom_one_sub (P : Π x : M, V x →L[𝕜] V x) (x : M) :
    covV.hom covV (1 - P) x = -covV.hom covV P x := by
  have h1 : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) y
      ((1 : Π x : M, V x →L[𝕜] V x) y)) x :=
    (TauCeti.contMDiff_id_endomorphism (n := 1)).mdifferentiableAt one_ne_zero
  by_cases hP : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) y (P y)) x
  · rw [(covV.hom covV).isCovariantDerivativeOnUniv.sub h1 hP]
    simp [Pi.one_def, ContinuousLinearMap.one_def]
  · have hQ : ¬ MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] F) (E := fun z ↦ V z →L[𝕜] V z) y
        ((1 - P) y)) x := fun hQ ↦ hP (by simpa using mdifferentiableAt_sub_section h1 hQ)
    simp [hom_eq_zero_of_not_mdifferentiableAt covV covV hP,
      hom_eq_zero_of_not_mdifferentiableAt covV covV hQ]

/-- The second covariant derivative of the complementary endomorphism field `1 - P` is
`-∇∇P`, for any connection `covT` on the tangent bundle. -/
@[simp] theorem hom_hom_one_sub [FiniteDimensional 𝕜 E]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
    (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
    (P : Π x : M, V x →L[𝕜] V x) (x : M) :
    covT.hom (covV.hom covV) (covV.hom covV (1 - P)) x =
      -covT.hom (covV.hom covV) (covV.hom covV P) x := by
  rw [show covV.hom covV (1 - P) = -covV.hom covV P from funext (hom_one_sub covV P), hom_neg]

section Difference

variable [FiniteDimensional 𝕜 G] [ContMDiffVectorBundle 1 G W I]

/-- **Changing the connections changes the induced Hom connection by the difference tensors.**
For a differentiable Hom section `A`, replacing `covV` and `covW` by `covV'` and `covW'` changes
`(∇_v A) u` by `Δ_W(A u, v) - A Δ_V(u, v)`, where `Δ_V` and `Δ_W` are the difference tensors
`CovariantDerivative.difference` of the two pairs of connections. -/
theorem hom_apply_sub_hom_apply (covV' : CovariantDerivative I F V)
    (covW' : CovariantDerivative I G W) {A : Π x : M, V x →L[𝕜] W x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x)
    (v : TangentSpace I x) (u : V x) :
    covV.hom covW A x v u - covV'.hom covW' A x v u =
      covW.difference covW' x (A x u) v - A x (covV.difference covV' x u v) := by
  have hs := mdifferentiableAt_extend I F u
  have hW := covW.difference_apply covW' (hA.clm_bundle_apply hs)
  have hV := covV.difference_apply covV' hs
  simp only [extend_apply_self] at hW hV
  rw [hom_apply_eq_extend covV covW hA, hom_apply_eq_extend covV' covW' hA, hW, hV, sub_apply,
    sub_apply, map_sub]
  abel

end Difference

section Iterated

variable [FiniteDimensional 𝕜 G] [ContMDiffVectorBundle 1 G W I]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace 𝕜 G']
  {U : M → Type*} [TopologicalSpace (TotalSpace G' U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module 𝕜 (U x)]
  [∀ x, TopologicalSpace (U x)] [∀ x, IsTopologicalAddGroup (U x)]
  [∀ x, ContinuousSMul 𝕜 (U x)] [FiberBundle G' U] [VectorBundle 𝕜 G' U]
  (covU : CovariantDerivative I G' U)

/-- Evaluation of the connection induced on the iterated Hom bundle `Hom(V, Hom(W, U))`, the
bundle of bilinear maps `V × W → U`, on a differentiable section and two differentiable inputs:
`(∇_v A)(s, r) = ∇_v (A(s, r)) - A(∇_v s, r) - A(s, ∇_v r)`. -/
theorem hom_hom_apply {A : Π x : M, V x →L[𝕜] W x →L[𝕜] U x} {s : Π x : M, V x}
    {r : Π x : M, W x} {x : M}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] G →L[𝕜] G')
      (E := fun z ↦ V z →L[𝕜] W z →L[𝕜] U z) y (A y)) x)
    (hs : MDiffAt (T% s) x) (hr : MDiffAt (T% r) x) (v : TangentSpace I x) :
    covV.hom (covW.hom covU) A x v (s x) (r x) =
      covU (fun y ↦ A y (s y) (r y)) x v - A x (covV s x v) (r x) - A x (s x) (covW r x v) := by
  rw [hom_apply _ _ hA hs, sub_apply, hom_apply _ _ (hA.clm_bundle_apply hs) hr, sub_right_comm]

/-- **Parallel bilinear maps are those with a Leibniz rule.** A field `A` of bilinear maps
`V × W → U` differentiable at `x` is parallel at `x`, for the connection induced on the iterated Hom
bundle `Hom(V, Hom(W, U))`, exactly when `∇_v (A(s, r)) = A(∇_v s, r) + A(s, ∇_v r)` at `x` for all
sections `s` and `r` differentiable at `x`. -/
theorem hom_hom_eq_zero_iff {A : Π x : M, V x →L[𝕜] W x →L[𝕜] U x} {x : M}
    (hA : MDiffAt (fun y ↦ TotalSpace.mk' (F →L[𝕜] G →L[𝕜] G')
      (E := fun z ↦ V z →L[𝕜] W z →L[𝕜] U z) y (A y)) x) :
    covV.hom (covW.hom covU) A x = 0 ↔
      ∀ ⦃s : Π x : M, V x⦄ ⦃r : Π x : M, W x⦄, MDiffAt (T% s) x → MDiffAt (T% r) x →
        ∀ v : TangentSpace I x, covU (fun y ↦ A y (s y) (r y)) x v =
          A x (covV s x v) (r x) + A x (s x) (covW r x v) := by
  constructor
  · intro h s r hs hr v
    have hsr := hom_hom_apply covV covW covU hA hs hr v
    rw [h] at hsr
    simp only [zero_apply] at hsr
    rw [eq_comm, sub_sub, sub_eq_zero] at hsr
    exact hsr
  · intro h
    ext v a b
    have hs := mdifferentiableAt_extend I F a
    have hr := mdifferentiableAt_extend I G b
    have hab := hom_hom_apply covV covW covU hA hs hr v
    rw [h hs hr, add_sub_cancel_left, sub_self] at hab
    simpa using hab

end Iterated

end General

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)
  [ContMDiffCovariantDerivative covV ∞] [ContMDiffCovariantDerivative covW ∞]

/-- The covariant derivative of a smooth homomorphism is a smooth section of
`Hom(TM, Hom(V, W))`. Smoothness of the original connections suffices. -/
theorem contMDiff_hom {A : Π x : M, V x →L[ℝ] W x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun y ↦ V y →L[ℝ] W y) x (A x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F →L[ℝ] G)
        (E := fun y ↦ TangentSpace I y →L[ℝ] V y →L[ℝ] W y) x
        (covV.hom covW A x)) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro s hs
  have hAs := hA.clm_bundle_apply hs
  have hWs := covW.contMDiff_apply hX (by simpa using hAs)
  have hVs := covV.contMDiff_apply hX (by simpa using hs)
  have hdiff := hWs.sub_section (hA.clm_bundle_apply hVs)
  apply hdiff.congr
  intro x
  exact congrArg (TotalSpace.mk' G x) (hom_apply covV covW
    (hA.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) (X x))

/-- Smooth connections induce a smooth connection on the native Hom bundle. -/
instance : ContMDiffCovariantDerivative (covV.hom covW) ∞ where
  contMDiff.contMDiff {A} hA := by
    rw [contMDiffOn_univ] at hA ⊢
    exact contMDiff_hom covV covW (by simpa using hA)

end Smooth

section Normed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace 𝕜 (V x)] [FiberBundle F V]
  [VectorBundle 𝕜 F V] [ContMDiffVectorBundle 1 F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace 𝕜 (W x)] [FiberBundle G W]
  [VectorBundle 𝕜 G W]
  (covV : CovariantDerivative I F V) (covW : CovariantDerivative I G W)

/-- **Leibniz bound for a homomorphism applied to a section.** For a differentiable homomorphism
`A` and a differentiable section `s` of normed bundles,
`‖∇_v (A s)‖ ≤ ‖∇_v A‖ ‖s‖ + ‖A‖ ‖∇_v s‖`. -/
theorem norm_covariantDerivative_clm_apply_le {A : Π x : M, V x →L[𝕜] W x}
    {s : Π x : M, V x} {x : M}
    (hA : MDiffAt
      (fun y ↦ TotalSpace.mk' (F →L[𝕜] G) (E := fun z ↦ V z →L[𝕜] W z) y (A y)) x)
    (hs : MDiffAt (T% s) x) (v : TangentSpace I x) :
    ‖covW (fun y ↦ A y (s y)) x v‖ ≤ ‖covV.hom covW A x v‖ * ‖s x‖ + ‖A x‖ * ‖covV s x v‖ := by
  rw [covariantDerivative_clm_apply covV covW hA hs v]
  exact (norm_add_le _ _).trans (add_le_add ((covV.hom covW A x v).le_opNorm _)
    ((A x).le_opNorm _))

end Normed

end CovariantDerivative
