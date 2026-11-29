/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.Cohomology.Map
public import TauCeti.Geometry.Manifold.LieAlgebroid.ChevalleyEilenberg
public import TauCeti.Geometry.Manifold.LieAlgebroid.LieAlgebraBundle.Basic
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap

/-!
# Chevalley–Eilenberg cohomology of a trivial Lie algebra bundle

Over any base manifold `M`, evaluating a degree-`k` cochain of the trivial Lie algebra bundle
algebroid `TauCeti.LieAlgebroid.trivialLieAlgebra I M 𝔤` at a point `x : M` defines an `ℝ`-linear
map `TauCeti.LieAlgebroid.trivialLieAlgebraEvalCochain` to ordinary Lie-algebra cochains
`𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ`. Conversely, extending an alternating form on `𝔤` as a
constant section gives a right inverse `TauCeti.LieAlgebroid.trivialLieAlgebraConstCochain`
(`TauCeti.LieAlgebroid.trivialLieAlgebraEvalCochain_constCochain`). When `M` is
finite-dimensional, Hausdorff, and smooth, both evaluation
(`TauCeti.LieAlgebroid.trivialLieAlgebraEvalCochain_extDeriv`) and the constant-cochain inclusion
(`TauCeti.LieAlgebroid.trivialLieAlgebraConstCochain_extDeriv`) commute with the Chevalley–Eilenberg
differentials.

Over a one-point base manifold `[Unique M]`, sections of `trivialLieAlgebra I M 𝔤` identify
Lie-algebra-linearly with `𝔤` via `TauCeti.LieAlgebroid.trivialLieAlgebraEvalEquiv`, smooth real
functions `C^∞⟮I, M; ℝ⟯` identify with the trivial `𝔤`-module `TrivialLieModule ℝ 𝔤 ℝ`
(`trivialLieAlgebraFunctionEquiv`), and every `ℝ`-multilinear alternating map on sections is
automatically `C^∞(M)`-multilinear.

Consequently, under `[Unique M]`:
* `TauCeti.LieAlgebroid.trivialLieAlgebraCochainEquiv`: degree-`k` cochains of
  `trivialLieAlgebra I M 𝔤` identify `ℝ`-linearly with the Chevalley–Eilenberg cochains
  `𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ`;
* `TauCeti.LieAlgebroid.trivialLieAlgebraCochainComplexIso`: the algebroid cochain complex
  `(trivialLieAlgebra I M 𝔤).cochainComplex` is canonically isomorphic to the universe lift along
  `ModuleCat.uliftFunctor` of
  `TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)` for arbitrary universes
  of the base manifold and Lie algebra;
* `TauCeti.LieAlgebroid.trivialLieAlgebraCohomologyIso`: induced isomorphism on degree-`k`
  cohomology.

## References

* K. C. H. Mackenzie, *General theory of Lie groupoids and Lie algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), §3.3 and §7.1.
* C. Chevalley and S. Eilenberg, *Cohomology theory of Lie groups and Lie algebras*, Trans. Amer.
  Math. Soc. 63 (1948), 85–124.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Manifold
open scoped ContDiff

namespace TauCeti.LieAlgebroid

section GeneralManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  [TopologicalSpace 𝔤] [IsTopologicalAddGroup 𝔤] [ContinuousSMul ℝ 𝔤] [T2Space 𝔤]
  [FiniteDimensional ℝ 𝔤]

/-- Evaluating a `k`-cochain of `trivialLieAlgebra I M 𝔤` at a point `x : M` produces an ordinary
Lie algebra Chevalley–Eilenberg `k`-cochain of `𝔤` with trivial coefficients `ℝ`. -/
def trivialLieAlgebraEvalCochain (x : M) (k : ℕ) :
    Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
        fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ⟯ →ₗ[ℝ]
      (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) where
  toFun φ := (TrivialLieModule.equiv ℝ 𝔤 ℝ).alternatingMapCongrRight.symm (φ x).toAlternatingMap
  map_add' φ₁ φ₂ := by
    ext v
    simp
  map_smul' c φ := by
    ext v
    simp

/-- Evaluating `trivialLieAlgebraEvalCochain I M 𝔤 x k φ` recovers `φ x`. -/
@[simp]
theorem trivialLieAlgebraEvalCochain_apply (x : M) (k : ℕ)
    (φ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
      fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ⟯) (v : Fin k → 𝔤) :
    TrivialLieModule.equiv ℝ 𝔤 ℝ (trivialLieAlgebraEvalCochain I M 𝔤 x k φ v) = φ x v := by
  simp [trivialLieAlgebraEvalCochain, LinearEquiv.alternatingMapCongrRight_symm_apply_apply]

/-- Extending an alternating `k`-form on `𝔤` as a constant section yields a smooth `k`-cochain
of `trivialLieAlgebra I M 𝔤`. -/
def trivialLieAlgebraConstCochain (k : ℕ) :
    (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) →ₗ[ℝ]
      Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
        fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ⟯ where
  toFun η :=
    let c : 𝔤 [⋀^Fin k]→L[ℝ] ℝ := AlternatingMap.toContinuousAlternatingMap
      ((TrivialLieModule.equiv ℝ 𝔤 ℝ).alternatingMapCongrRight η)
    let s : ∀ y : M, Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ := fun _ ↦ c
    { toFun := s
      contMDiff_toFun := fun x₀ ↦ by
        rw [contMDiffAt_section_iff]
        have hconst : ∀ y : M,
            (trivializationAt ((TrivialModel ℝ 𝔤) [⋀^Fin k]→L[ℝ] ℝ)
              (fun z ↦ Bundle.Trivial M 𝔤 z [⋀^Fin k]→L[ℝ] ℝ) x₀ ⟨y, s y⟩).2 =
              c.compContinuousLinearMap
                (TrivialModel.equiv ℝ 𝔤).symm.toContinuousLinearMap := by
          intro y
          ext v
          rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd,
            ContinuousAlternatingMap.compContinuousLinearMap_apply,
            ContinuousAlternatingMap.compContinuousLinearMap_apply]
          refine congrArg c (funext fun i ↦ ?_)
          simp only [Function.comp_apply, TrivialModel.trivializationAt_eq,
            (TrivialModel.trivialization ℝ M 𝔤).symmL_apply (by simp),
            TrivialModel.trivialization_symm_apply, ContinuousLinearEquiv.coe_coe]
        simp_rw [hconst]
        exact contMDiffAt_const }
  map_add' η₁ η₂ := ContMDiffSection.ext fun _ ↦ by
    rw [ContMDiffSection.coe_add, Pi.add_apply]
    exact (congrArg AlternatingMap.toContinuousAlternatingMap (map_add _ η₁ η₂)).trans
      (map_add AlternatingMap.toContinuousAlternatingMap _ _)
  map_smul' c η := ContMDiffSection.ext fun _ ↦ by
    rw [ContMDiffSection.coe_smul, Pi.smul_apply]
    exact (congrArg AlternatingMap.toContinuousAlternatingMap (map_smul _ c η)).trans
      (map_smul AlternatingMap.toContinuousAlternatingMap c _)

/-- Evaluating `trivialLieAlgebraConstCochain I M 𝔤 k η` at any point recovers `η`. -/
@[simp]
theorem trivialLieAlgebraConstCochain_apply (k : ℕ)
    (η : 𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) (x : M) (v : Fin k → 𝔤) :
    trivialLieAlgebraConstCochain I M 𝔤 k η x v = TrivialLieModule.equiv ℝ 𝔤 ℝ (η v) :=
  (congrFun (AlternatingMap.coe_toContinuousAlternatingMap _) v).trans
    (LinearEquiv.alternatingMapCongrRight_apply_apply _ _ _)

/-- `trivialLieAlgebraConstCochain` is a right inverse to `trivialLieAlgebraEvalCochain` at every
point `x : M`. -/
@[simp]
theorem trivialLieAlgebraEvalCochain_constCochain (x : M) (k : ℕ)
    (η : 𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) :
    trivialLieAlgebraEvalCochain I M 𝔤 x k (trivialLieAlgebraConstCochain I M 𝔤 k η) = η := by
  ext v
  apply (TrivialLieModule.equiv ℝ 𝔤 ℝ).injective
  simp

/-- Evaluating at `x : M` intertwines the Chevalley–Eilenberg differential of
`trivialLieAlgebra I M 𝔤` with the ordinary Lie algebra Chevalley–Eilenberg differential
`TauCeti.LieModule.Cohomology.d` on `𝔤`. -/
theorem trivialLieAlgebraEvalCochain_extDeriv [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M] (x : M) (k : ℕ)
    (φ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
      fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ⟯) :
    trivialLieAlgebraEvalCochain I M 𝔤 x (k + 1) ((trivialLieAlgebra I M 𝔤).extDeriv k φ) =
      TauCeti.LieModule.Cohomology.d ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k
        (trivialLieAlgebraEvalCochain I M 𝔤 x k φ) := by
  let e : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ :=
    (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm.toLinearMap.comp
      (ContMDiffMap.evalAlgHom x : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap
  have he (ξ : 𝔤) (f : C^∞⟮I, M; ℝ⟯) :
      e ⁅trivialLieAlgebraConst I M 𝔤 ξ, f⁆ = ⁅ξ, e f⁆ := by
    have h0 : ⁅trivialLieAlgebraConst I M 𝔤 ξ, f⁆ = 0 := by
      rw [Sections.lie_def, sectionsEquiv_trivialLieAlgebraConst, trivialLieAlgebra_anchorDeriv]
    rw [h0, map_zero, trivial_lie_zero]
  have hcochain (n : ℕ)
      (ψ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin n]→L[ℝ] ℝ,
        fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin n]→L[ℝ] ℝ⟯) :
      TauCeti.LieModule.Cohomology.cochainMap e (trivialLieAlgebraConst I M 𝔤) n
          (((trivialLieAlgebra I M 𝔤).cochainEquiv n ψ).restrictScalars ℝ) =
        trivialLieAlgebraEvalCochain I M 𝔤 x n ψ := by
    ext v
    apply (TrivialLieModule.equiv ℝ 𝔤 ℝ).injective
    simp [e]
  have hd := TauCeti.LieModule.Cohomology.cochainMap_d e (trivialLieAlgebraConst I M 𝔤) he k
    (((trivialLieAlgebra I M 𝔤).cochainEquiv k φ).restrictScalars ℝ)
  rw [← (trivialLieAlgebra I M 𝔤).restrictScalars_cochainEquiv_extDeriv k φ,
    hcochain (k + 1), hcochain k] at hd
  exact hd

/-- Extending a Lie algebra cochain as a constant section commutes with the Chevalley–Eilenberg
differential. -/
theorem trivialLieAlgebraConstCochain_extDeriv [FiniteDimensional ℝ E] [T2Space M]
    [IsManifold I ∞ M] (k : ℕ) (η : 𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) :
    (trivialLieAlgebra I M 𝔤).extDeriv k (trivialLieAlgebraConstCochain I M 𝔤 k η) =
      trivialLieAlgebraConstCochain I M 𝔤 (k + 1)
        (TauCeti.LieModule.Cohomology.d ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k η) := by
  ext x v
  have h := congrArg (fun ψ ↦ TrivialLieModule.equiv ℝ 𝔤 ℝ (ψ v))
    ((trivialLieAlgebraEvalCochain_extDeriv I M 𝔤 x k
        (trivialLieAlgebraConstCochain I M 𝔤 k η)).trans
      (congrArg (TauCeti.LieModule.Cohomology.d ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k)
        (trivialLieAlgebraEvalCochain_constCochain I M 𝔤 x k η)))
  simpa using h

end GeneralManifold

section Point

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [Unique M] [IsManifold I ∞ M] (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  [TopologicalSpace 𝔤] [IsTopologicalAddGroup 𝔤] [ContinuousSMul ℝ 𝔤] [T2Space 𝔤]
  [FiniteDimensional ℝ 𝔤]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [TopologicalSpace 𝔤]
  [IsTopologicalAddGroup 𝔤] [ContinuousSMul ℝ 𝔤] [T2Space 𝔤] [FiniteDimensional ℝ 𝔤] in
/-- Over a one-point manifold, evaluation at `default` identifies `C^∞⟮I, M; ℝ⟯` linearly with
the trivial `𝔤`-module `TrivialLieModule ℝ 𝔤 ℝ`. -/
def trivialLieAlgebraFunctionEquiv : C^∞⟮I, M; ℝ⟯ ≃ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ where
  toFun f := (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm (f default)
  invFun m := algebraMap ℝ C^∞⟮I, M; ℝ⟯ (TrivialLieModule.equiv ℝ 𝔤 ℝ m)
  map_add' _ _ := by simp
  map_smul' c f := (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm.map_smul c (f default)
  left_inv f := by
    ext x
    rw [Unique.eq_default x]
    simp [ContMDiffMap.algebraMap_apply]
  right_inv _ := by simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [TopologicalSpace 𝔤]
  [IsTopologicalAddGroup 𝔤] [ContinuousSMul ℝ 𝔤] [T2Space 𝔤] [FiniteDimensional ℝ 𝔤] in
/-- Evaluating `trivialLieAlgebraFunctionEquiv` on a smooth function evaluates it at `default`. -/
@[simp]
theorem trivialLieAlgebraFunctionEquiv_apply (f : C^∞⟮I, M; ℝ⟯) :
    trivialLieAlgebraFunctionEquiv I M 𝔤 f = (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm (f default) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [TopologicalSpace 𝔤]
  [IsTopologicalAddGroup 𝔤] [ContinuousSMul ℝ 𝔤] [T2Space 𝔤] [FiniteDimensional ℝ 𝔤] in
/-- The inverse of `trivialLieAlgebraFunctionEquiv` produces the constant smooth function. -/
@[simp]
theorem trivialLieAlgebraFunctionEquiv_symm_apply (m : TrivialLieModule ℝ 𝔤 ℝ) :
    (trivialLieAlgebraFunctionEquiv I M 𝔤).symm m =
      algebraMap ℝ C^∞⟮I, M; ℝ⟯ (TrivialLieModule.equiv ℝ 𝔤 ℝ m) := (rfl)

/-- `trivialLieAlgebraFunctionEquiv` intertwines the anchor-derivation action of constant sections
with the trivial `𝔤`-module action. -/
theorem trivialLieAlgebraFunctionEquiv_lie (ξ : 𝔤) (f : C^∞⟮I, M; ℝ⟯) :
    trivialLieAlgebraFunctionEquiv I M 𝔤
        ⁅(trivialLieAlgebraEvalEquiv I M 𝔤).symm ξ, f⁆ =
      ⁅ξ, trivialLieAlgebraFunctionEquiv I M 𝔤 f⁆ := by
  have h0 : ⁅(trivialLieAlgebraEvalEquiv I M 𝔤).symm ξ, f⁆ = 0 := by
    ext x
    simp [Sections.lie_def]
  rw [h0, map_zero, trivial_lie_zero]

omit [FiniteDimensional ℝ E] in
/-- Over a one-point manifold, every `ℝ`-multilinear alternating map on sections of
`trivialLieAlgebra I M 𝔤` is automatically `C^∞(M)`-multilinear. -/
private theorem trivialLieAlgebra_map_update_smul {k : ℕ}
    (α : (trivialLieAlgebra I M 𝔤).Sections [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (v : Fin k → (trivialLieAlgebra I M 𝔤).Sections) (i : Fin k)
    (f : C^∞⟮I, M; ℝ⟯) (y : (trivialLieAlgebra I M 𝔤).Sections) :
    α (update v i (f • y)) = f • α (update v i y) := by
  have hf : f = algebraMap ℝ C^∞⟮I, M; ℝ⟯ (f default) := by
    ext x
    rw [Unique.eq_default x]
    simp [ContMDiffMap.algebraMap_apply]
  have hfy : f • y = (f default) • y := by
    conv_lhs => rw [hf]
    rw [algebraMap_smul]
  rw [hfy, α.map_update_smul]
  conv_rhs => rw [hf]
  rw [algebraMap_smul]

/-- Over a one-point manifold, scalar restriction from `C^∞⟮I, M; ℝ⟯` to `ℝ` is a linear
equivalence on alternating cochains of `trivialLieAlgebra I M 𝔤`. -/
private def trivialLieAlgebraRestrictEquiv (k : ℕ) :
    ((trivialLieAlgebra I M 𝔤).Sections [⋀^Fin k]→ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) ≃ₗ[ℝ]
      ((trivialLieAlgebra I M 𝔤).Sections [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯) where
  toLinearMap := AlternatingMap.restrictScalarsₗ ℝ ℝ
  invFun α := α.ofRestrictScalars C^∞⟮I, M; ℝ⟯ (trivialLieAlgebra_map_update_smul I M 𝔤 α)
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

/-- Over a one-point manifold, degree-`k` cochains of `trivialLieAlgebra I M 𝔤` identify
`ℝ`-linearly with Chevalley–Eilenberg `k`-cochains of `𝔤` with trivial coefficients `ℝ`. -/
def trivialLieAlgebraCochainEquiv (k : ℕ) :
    Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
        fun x ↦ Bundle.Trivial M 𝔤 x [⋀^Fin k]→L[ℝ] ℝ⟯ ≃ₗ[ℝ]
      (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) :=
  (((trivialLieAlgebra I M 𝔤).cochainEquiv k).restrictScalars ℝ).trans <|
    (trivialLieAlgebraRestrictEquiv I M 𝔤 k).trans <|
      TauCeti.LieModule.Cohomology.cochainEquiv
        (trivialLieAlgebraFunctionEquiv I M 𝔤) (trivialLieAlgebraEvalEquiv I M 𝔤).symm k

/-- Evaluating `trivialLieAlgebraCochainEquiv I M 𝔤 k φ` on `ξ : Fin k → 𝔤` evaluates `φ` at
`default` on `ξ`. -/
@[simp]
theorem trivialLieAlgebraCochainEquiv_apply (k : ℕ)
    (φ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
      fun x ↦ Bundle.Trivial M 𝔤 x [⋀^Fin k]→L[ℝ] ℝ⟯)
    (ξ : Fin k → 𝔤) :
    trivialLieAlgebraCochainEquiv I M 𝔤 k φ ξ =
      (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm (φ default fun i ↦ ξ i) := by
  simp [trivialLieAlgebraCochainEquiv, trivialLieAlgebraRestrictEquiv]

/-- The inverse of `trivialLieAlgebraCochainEquiv I M 𝔤 k` constructs the constant alternating
section determined by a Lie-algebra cochain. -/
@[simp]
theorem trivialLieAlgebraCochainEquiv_symm_apply (k : ℕ)
    (α : 𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) (x : M) (v : Fin k → 𝔤) :
    ((trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α) x v =
      TrivialLieModule.equiv ℝ 𝔤 ℝ (α v) := by
  have h2 := congrArg (fun ψ ↦ (TrivialLieModule.equiv ℝ 𝔤 ℝ) (ψ v))
    ((trivialLieAlgebraCochainEquiv I M 𝔤 k).apply_symm_apply α)
  rw [trivialLieAlgebraCochainEquiv_apply, LinearEquiv.apply_symm_apply,
    ← Unique.eq_default x] at h2
  exact h2

/-- Under `trivialLieAlgebraCochainEquiv`, the algebroid exterior derivative on
`trivialLieAlgebra I M 𝔤` corresponds to the Lie-algebra Chevalley–Eilenberg differential `d`. -/
theorem trivialLieAlgebraCochainEquiv_extDeriv (k : ℕ)
    (φ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
      fun x ↦ Bundle.Trivial M 𝔤 x [⋀^Fin k]→L[ℝ] ℝ⟯) :
    trivialLieAlgebraCochainEquiv I M 𝔤 (k + 1) ((trivialLieAlgebra I M 𝔤).extDeriv k φ) =
      TauCeti.LieModule.Cohomology.d ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k
        (trivialLieAlgebraCochainEquiv I M 𝔤 k φ) := by
  have heq (n : ℕ)
      (ψ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin n]→L[ℝ] ℝ,
        fun x ↦ Bundle.Trivial M 𝔤 x [⋀^Fin n]→L[ℝ] ℝ⟯) :
      trivialLieAlgebraCochainEquiv I M 𝔤 n ψ =
        trivialLieAlgebraEvalCochain I M 𝔤 default n ψ := by
    ext ξ
    apply (TrivialLieModule.equiv ℝ 𝔤 ℝ).injective
    simp
  rw [heq (k + 1), heq k]
  exact trivialLieAlgebraEvalCochain_extDeriv I M 𝔤 default k φ

end Point

section Complex

universe uM uG

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type uM) [TopologicalSpace M]
  [ChartedSpace H M] [Unique M] [IsManifold I ∞ M] (𝔤 : Type uG) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  [TopologicalSpace 𝔤] [IsTopologicalAddGroup 𝔤] [ContinuousSMul ℝ 𝔤] [T2Space 𝔤]
  [FiniteDimensional ℝ 𝔤]

private def uliftCochainComplexXIso (𝔤 : Type uG) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (k : ℕ) :
    (((ModuleCat.uliftFunctor.{uM, uG} ℝ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))).X k ≅
        ModuleCat.of ℝ (ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)) :=
  Iso.refl _

private theorem uliftCochainComplexXIso_inv_apply (𝔤 : Type uG) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (k : ℕ) (x : ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)) :
    (uliftCochainComplexXIso.{uM, uG} 𝔤 k).inv x = x := rfl

/-- Over a one-point manifold, the Chevalley–Eilenberg cochain complex of `trivialLieAlgebra I M 𝔤`
is canonically isomorphic to the universe lift of the Lie-algebra Chevalley–Eilenberg cochain
complex of `𝔤` with trivial coefficients `ℝ`. -/
def trivialLieAlgebraCochainComplexIso :
    (trivialLieAlgebra I M 𝔤).cochainComplex ≅
      ((ModuleCat.uliftFunctor.{uM, uG} ℝ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (trivialLieAlgebra I M 𝔤).cochainComplexXIso k ≪≫
      ((trivialLieAlgebraCochainEquiv I M 𝔤 k).trans ULift.moduleEquiv.symm).toModuleIso ≪≫
      (uliftCochainComplexXIso.{uM, uG} 𝔤 k).symm) <| by
    rintro k _ rfl
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [(trivialLieAlgebra I M 𝔤).cochainComplex_d_succ_assoc k]
    simp only [Functor.mapHomologicalComplex_obj_d,
      TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
    refine ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearEquiv.toModuleIso_hom, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      ULift.moduleEquiv_symm_apply]
    have h := trivialLieAlgebraCochainEquiv_extDeriv I M 𝔤 k
      (((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).hom φ)
    exact congrArg ULift.up h.symm

/-- On degree-`k` components, `(trivialLieAlgebraCochainComplexIso I M 𝔤).hom.f k` lifts
`trivialLieAlgebraCochainEquiv I M 𝔤 k` applied to `cochainComplexXIso.hom`. -/
theorem trivialLieAlgebraCochainComplexIso_hom_f_apply (k : ℕ)
    (x : (trivialLieAlgebra I M 𝔤).cochainComplex.X k) :
    (trivialLieAlgebraCochainComplexIso I M 𝔤).hom.f k x =
      ULift.up (trivialLieAlgebraCochainEquiv I M 𝔤 k
        (((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).hom x)) := by
  simp only [trivialLieAlgebraCochainComplexIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.trans_hom, Iso.symm_hom]
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, LinearEquiv.toModuleIso_hom,
    ModuleCat.ofHom_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    ULift.moduleEquiv_symm_apply, uliftCochainComplexXIso_inv_apply]

/-- On degree-`k` components, `(trivialLieAlgebraCochainComplexIso I M 𝔤).inv.f k` inserts
`(trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α.down` via `cochainComplexXIso.inv`. -/
theorem trivialLieAlgebraCochainComplexIso_inv_f_apply (k : ℕ)
    (α : ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)) :
    (trivialLieAlgebraCochainComplexIso I M 𝔤).inv.f k α =
      ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).inv
        ((trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α.down) := by
  have h1 :
      (trivialLieAlgebraCochainComplexIso I M 𝔤).inv.f k α =
        ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).inv
          (((trivialLieAlgebraCochainEquiv I M 𝔤 k).trans
            ULift.moduleEquiv.symm).toModuleIso.inv α) := by
    simp only [trivialLieAlgebraCochainComplexIso, HomologicalComplex.Hom.isoOfComponents_inv_f,
      Iso.trans_inv, Iso.symm_inv, Category.assoc]
    -- `uliftCochainComplexXIso` is `Iso.refl _`, identifying `(...).X k` with `ULift`.
    rfl
  rw [h1, LinearEquiv.toModuleIso_inv, ModuleCat.ofHom_apply]
  simp

/-- Evaluating `(trivialLieAlgebraCochainComplexIso I M 𝔤).hom.f k` on a section inserted via
`cochainComplexXIso` gives `ULift.up` of `trivialLieAlgebraCochainEquiv I M 𝔤 k`. -/
theorem trivialLieAlgebraCochainComplexIso_hom_f_inv_apply (k : ℕ)
    (φ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
      fun x ↦ Bundle.Trivial M 𝔤 x [⋀^Fin k]→L[ℝ] ℝ⟯) :
    (trivialLieAlgebraCochainComplexIso I M 𝔤).hom.f k
        (((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).inv φ) =
      ULift.up (trivialLieAlgebraCochainEquiv I M 𝔤 k φ) := by
  rw [trivialLieAlgebraCochainComplexIso_hom_f_apply, Iso.inv_hom_id_apply]

/-- Reading `(trivialLieAlgebraCochainComplexIso I M 𝔤).inv.f k α` through `cochainComplexXIso.hom`
gives `(trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α.down`. -/
theorem cochainComplexXIso_hom_trivialLieAlgebraCochainComplexIso_inv_f (k : ℕ)
    (α : ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)) :
    ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).hom
        ((trivialLieAlgebraCochainComplexIso I M 𝔤).inv.f k α) =
      (trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α.down := by
  rw [trivialLieAlgebraCochainComplexIso_inv_f_apply, Iso.inv_hom_id_apply]

/-- Over a one-point manifold, the `k`-th Lie algebroid cohomology of `trivialLieAlgebra I M 𝔤`
is canonically isomorphic to the universe lift of the `k`-th Lie algebra cohomology of `𝔤` with
trivial coefficients `ℝ`. -/
def trivialLieAlgebraCohomologyIso (k : ℕ) :
    (trivialLieAlgebra I M 𝔤).cohomology k ≅
      (ModuleCat.uliftFunctor.{uM, uG} ℝ).obj
        (TauCeti.LieModule.Cohomology.cohomology ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k) :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (trivialLieAlgebraCochainComplexIso I M 𝔤) ≪≫
    ((TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)).sc k).mapHomologyIso
      (ModuleCat.uliftFunctor.{uM, uG} ℝ)

end Complex

end TauCeti.LieAlgebroid
