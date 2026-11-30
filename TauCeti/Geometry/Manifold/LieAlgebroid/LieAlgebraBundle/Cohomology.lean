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
import TauCeti.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Chevalley–Eilenberg cohomology of a trivial Lie algebra bundle

Let `𝔤` be a finite-dimensional Hausdorff real topological Lie algebra. Over any charted space
`M`, evaluating a degree-`k` smooth alternating-bundle section in
`Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ, fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ⟯`
at a point `x : M` defines an `ℝ`-linear map `TauCeti.LieAlgebroid.trivialLieAlgebraEvalCochain`
to ordinary Lie-algebra cochains `𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ`. Conversely,
extending an alternating form on `𝔤` as a constant section gives a constant-cochain extension
`TauCeti.LieAlgebroid.trivialLieAlgebraConstCochain`, which is a right inverse to evaluation at
each `x : M` (`TauCeti.LieAlgebroid.trivialLieAlgebraEvalCochain_constCochain`, and in particular
split injective once a point `x : M` is chosen).

When `M` is finite-dimensional, Hausdorff, and smooth, those sections are the degree-`k` cochains
of the trivial Lie algebra bundle algebroid `TauCeti.LieAlgebroid.trivialLieAlgebra I M 𝔤`, both
evaluation (`TauCeti.LieAlgebroid.trivialLieAlgebraEvalCochain_extDeriv`) and the constant-cochain
extension (`TauCeti.LieAlgebroid.trivialLieAlgebraConstCochain_extDeriv`) commute with the
Chevalley–Eilenberg differentials, and they assemble into cochain-complex morphisms
`TauCeti.LieAlgebroid.trivialLieAlgebraEvalCochainComplexHom` and
`TauCeti.LieAlgebroid.trivialLieAlgebraConstCochainComplexHom` satisfying
`TauCeti.LieAlgebroid.trivialLieAlgebraConstCochainComplexHom_comp_eval`.

Over a one-point base manifold `[Unique M]`, sections of `trivialLieAlgebra I M 𝔤` identify
Lie-algebra-linearly with `𝔤` via `TauCeti.LieAlgebroid.trivialLieAlgebraEvalEquiv`, smooth real
functions `C^∞⟮I, M; ℝ⟯` identify with the trivial `𝔤`-module `TrivialLieModule ℝ 𝔤 ℝ`
(`trivialLieAlgebraFunctionEquiv`), and `trivialLieAlgebraEvalCochain` at `default` and
`trivialLieAlgebraConstCochain` are mutually inverse.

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

/-- Evaluating a smooth section of `fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ` at a point
`x : M` produces an ordinary Lie algebra Chevalley–Eilenberg `k`-cochain of `𝔤` with trivial
coefficients `ℝ`; when `M` is finite-dimensional, Hausdorff, and smooth, these sections are the
`k`-cochains of `trivialLieAlgebra I M 𝔤`. -/
def trivialLieAlgebraEvalCochain (x : M) (k : ℕ) :
    Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
        fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ⟯ →ₗ[ℝ]
      (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) :=
  ((TrivialLieModule.equiv ℝ 𝔤 ℝ).alternatingMapCongrRight.symm.toLinearMap.comp
    (ContinuousAlternatingMap.toAlternatingMapLinear (R := ℝ))).comp
    (ContMDiffSection.evalLinearMap I (TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ) x)

/-- Evaluating `trivialLieAlgebraEvalCochain I M 𝔤 x k φ` recovers `φ x`. -/
@[simp]
theorem trivialLieAlgebraEvalCochain_apply (x : M) (k : ℕ)
    (φ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
      fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ⟯) (v : Fin k → 𝔤) :
    trivialLieAlgebraEvalCochain I M 𝔤 x k φ v = (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm (φ x v) :=
  (TrivialLieModule.equiv ℝ 𝔤 ℝ).injective <| by
    simp [trivialLieAlgebraEvalCochain, LinearEquiv.alternatingMapCongrRight_symm_apply_apply]

/-- Extending an alternating `k`-form on `𝔤` as a constant section yields a smooth section of
`fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ` over the charted space `M`; when `M` is
finite-dimensional, Hausdorff, and smooth, this is a `k`-cochain of `trivialLieAlgebra I M 𝔤`. -/
def trivialLieAlgebraConstCochain (k : ℕ) :
    (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) →ₗ[ℝ]
      Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
        fun y ↦ Bundle.Trivial M 𝔤 y [⋀^Fin k]→L[ℝ] ℝ⟯ :=
  let toCont : (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) →ₗ[ℝ] (𝔤 [⋀^Fin k]→L[ℝ] ℝ) :=
    AlternatingMap.toContinuousAlternatingMap.toLinearMap.comp
      (TrivialLieModule.equiv ℝ 𝔤 ℝ).alternatingMapCongrRight.toLinearMap
  { toFun η :=
      { toFun := fun _ ↦ toCont η
        contMDiff_toFun :=
          TauCeti.contMDiff_const_continuousAlternatingMap_trivialModel (toCont η) }
    map_add' η₁ η₂ := ContMDiffSection.ext fun _ ↦ map_add toCont η₁ η₂
    map_smul' c η := ContMDiffSection.ext fun _ ↦ map_smul toCont c η }

/-- Evaluating `trivialLieAlgebraConstCochain I M 𝔤 k η` at any point recovers `η`. -/
@[simp]
theorem trivialLieAlgebraConstCochain_apply (k : ℕ)
    (η : 𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) (x : M) (v : Fin k → 𝔤) :
    trivialLieAlgebraConstCochain I M 𝔤 k η x v = TrivialLieModule.equiv ℝ 𝔤 ℝ (η v) :=
  (congrFun (AlternatingMap.coe_toContinuousAlternatingMap
    ((TrivialLieModule.equiv ℝ 𝔤 ℝ).alternatingMapCongrRight η)) v).trans
    (LinearEquiv.alternatingMapCongrRight_apply_apply _ _ _)

/-- `trivialLieAlgebraConstCochain` is a right inverse to `trivialLieAlgebraEvalCochain` at every
point `x : M`. -/
@[simp]
theorem trivialLieAlgebraEvalCochain_constCochain (x : M) (k : ℕ)
    (η : 𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) :
    trivialLieAlgebraEvalCochain I M 𝔤 x k (trivialLieAlgebraConstCochain I M 𝔤 k η) = η := by
  ext v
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
  apply (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm.injective
  have h := congrArg (fun ψ ↦ ψ v)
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

/-- Over a one-point manifold, degree-`k` cochains of `trivialLieAlgebra I M 𝔤` identify
`ℝ`-linearly with Chevalley–Eilenberg `k`-cochains of `𝔤` with trivial coefficients `ℝ`. -/
def trivialLieAlgebraCochainEquiv (k : ℕ) :
    Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
        fun x ↦ Bundle.Trivial M 𝔤 x [⋀^Fin k]→L[ℝ] ℝ⟯ ≃ₗ[ℝ]
      (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) where
  __ := trivialLieAlgebraEvalCochain I M 𝔤 default k
  invFun := trivialLieAlgebraConstCochain I M 𝔤 k
  left_inv φ := ContMDiffSection.ext fun x ↦ by
    ext v
    rw [Unique.eq_default x, trivialLieAlgebraConstCochain_apply, LinearMap.toFun_eq_coe,
      trivialLieAlgebraEvalCochain_apply, LinearEquiv.apply_symm_apply]
  right_inv := trivialLieAlgebraEvalCochain_constCochain I M 𝔤 default k

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The forward linear map of `trivialLieAlgebraCochainEquiv I M 𝔤 k` is
`trivialLieAlgebraEvalCochain I M 𝔤 default k`. -/
@[simp]
theorem trivialLieAlgebraCochainEquiv_toLinearMap (k : ℕ) :
    (trivialLieAlgebraCochainEquiv I M 𝔤 k).toLinearMap =
      trivialLieAlgebraEvalCochain I M 𝔤 default k :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The inverse linear map of `trivialLieAlgebraCochainEquiv I M 𝔤 k` is
`trivialLieAlgebraConstCochain I M 𝔤 k`. -/
@[simp]
theorem trivialLieAlgebraCochainEquiv_symm_toLinearMap (k : ℕ) :
    (trivialLieAlgebraCochainEquiv I M 𝔤 k).symm.toLinearMap =
      trivialLieAlgebraConstCochain I M 𝔤 k :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Evaluating `trivialLieAlgebraCochainEquiv I M 𝔤 k φ` on `ξ : Fin k → 𝔤` evaluates `φ` at
`default` on `ξ`. -/
@[simp]
theorem trivialLieAlgebraCochainEquiv_apply (k : ℕ)
    (φ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
      fun x ↦ Bundle.Trivial M 𝔤 x [⋀^Fin k]→L[ℝ] ℝ⟯)
    (ξ : Fin k → 𝔤) :
    trivialLieAlgebraCochainEquiv I M 𝔤 k φ ξ =
      (TrivialLieModule.equiv ℝ 𝔤 ℝ).symm (φ default fun i ↦ ξ i) :=
  trivialLieAlgebraEvalCochain_apply I M 𝔤 default k φ ξ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The inverse of `trivialLieAlgebraCochainEquiv I M 𝔤 k` constructs the constant alternating
section determined by a Lie-algebra cochain. -/
@[simp]
theorem trivialLieAlgebraCochainEquiv_symm_apply (k : ℕ)
    (α : 𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) (x : M) (v : Fin k → 𝔤) :
    ((trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α) x v =
      TrivialLieModule.equiv ℝ 𝔤 ℝ (α v) :=
  trivialLieAlgebraConstCochain_apply I M 𝔤 k α x v

/-- Under `trivialLieAlgebraCochainEquiv`, the algebroid exterior derivative on
`trivialLieAlgebra I M 𝔤` corresponds to the Lie-algebra Chevalley–Eilenberg differential `d`. -/
theorem trivialLieAlgebraCochainEquiv_extDeriv (k : ℕ)
    (φ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
      fun x ↦ Bundle.Trivial M 𝔤 x [⋀^Fin k]→L[ℝ] ℝ⟯) :
    trivialLieAlgebraCochainEquiv I M 𝔤 (k + 1) ((trivialLieAlgebra I M 𝔤).extDeriv k φ) =
      TauCeti.LieModule.Cohomology.d ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k
        (trivialLieAlgebraCochainEquiv I M 𝔤 k φ) :=
  trivialLieAlgebraEvalCochain_extDeriv I M 𝔤 default k φ

end Point

section Complex

universe uM uG

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type uM) [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] (𝔤 : Type uG) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  [TopologicalSpace 𝔤] [IsTopologicalAddGroup 𝔤] [ContinuousSMul ℝ 𝔤] [T2Space 𝔤]
  [FiniteDimensional ℝ 𝔤]

private def uliftCochainComplexXIso (𝔤 : Type uG) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (k : ℕ) :
    (((ModuleCat.uliftFunctor.{uM, uG} ℝ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))).X k ≅
        ModuleCat.of ℝ (ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)) :=
  Iso.refl _

@[reassoc]
private theorem uliftCochainComplex_d_succ (𝔤 : Type uG) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (k : ℕ) :
    (((ModuleCat.uliftFunctor.{uM, uG} ℝ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ))).d k (k + 1) ≫
      (uliftCochainComplexXIso.{uM, uG} 𝔤 (k + 1)).hom =
      (uliftCochainComplexXIso.{uM, uG} 𝔤 k).hom ≫
        ModuleCat.ofHom
          ((ULift.moduleEquiv.symm :
              (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                ULift.{uM, uG} (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap ∘ₗ
            TauCeti.LieModule.Cohomology.d ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k ∘ₗ
            (ULift.moduleEquiv :
              ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap) := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun α ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.mapHomologicalComplex_obj_d,
    TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
  rfl

/-- Evaluating at `x : M` as a morphism of Chevalley–Eilenberg cochain complexes from
`(trivialLieAlgebra I M 𝔤).cochainComplex` to the universe lift of the Lie-algebra
Chevalley–Eilenberg cochain complex of `𝔤` with trivial coefficients `ℝ`. -/
def trivialLieAlgebraEvalCochainComplexHom (x : M) :
    (trivialLieAlgebra I M 𝔤).cochainComplex ⟶
      ((ModuleCat.uliftFunctor.{uM, uG} ℝ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) :=
  CochainComplex.ofHom
    (fun k ↦ ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).hom ≫
      ModuleCat.ofHom
        ((ULift.moduleEquiv.symm :
            (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
              ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap.comp
          (trivialLieAlgebraEvalCochain I M 𝔤 x k)) ≫
      (uliftCochainComplexXIso.{uM, uG} 𝔤 k).inv) <| fun k ↦ by
    have hcomm :
        ModuleCat.ofHom
            ((ULift.moduleEquiv.symm :
                (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                  ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap.comp
              (trivialLieAlgebraEvalCochain I M 𝔤 x k)) ≫
            ModuleCat.ofHom
              ((ULift.moduleEquiv.symm :
                  (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                    ULift.{uM, uG} (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap ∘ₗ
                TauCeti.LieModule.Cohomology.d ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k ∘ₗ
                (ULift.moduleEquiv :
                  ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                    (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap) =
          ModuleCat.ofHom ((trivialLieAlgebra I M 𝔤).extDeriv k) ≫
            ModuleCat.ofHom
              ((ULift.moduleEquiv.symm :
                  (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                    ULift.{uM, uG} (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap.comp
                (trivialLieAlgebraEvalCochain I M 𝔤 x (k + 1))) := by
      refine ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ ?_
      exact congrArg ULift.up (trivialLieAlgebraEvalCochain_extDeriv I M 𝔤 x k φ).symm
    rw [(Iso.eq_comp_inv _).mpr (uliftCochainComplex_d_succ.{uM, uG} 𝔤 k)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hcomm,
      (trivialLieAlgebra I M 𝔤).cochainComplex_d_succ_assoc]

/-- On degree-`k` components, `(trivialLieAlgebraEvalCochainComplexHom I M 𝔤 x).f k` lifts
`trivialLieAlgebraEvalCochain I M 𝔤 x k` applied to `cochainComplexXIso.hom`. -/
@[simp]
theorem trivialLieAlgebraEvalCochainComplexHom_f_apply (x : M) (k : ℕ)
    (φ : (trivialLieAlgebra I M 𝔤).cochainComplex.X k) :
    dsimp% only [Functor.mapHomologicalComplex_obj_X]
      ((trivialLieAlgebraEvalCochainComplexHom I M 𝔤 x).f k φ =
        ULift.up (trivialLieAlgebraEvalCochain I M 𝔤 x k
          (((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).hom φ))) :=
  (rfl)

/-- Extending Lie algebra cochains as constant sections, as a morphism of Chevalley–Eilenberg
cochain complexes from the universe lift of the Lie-algebra Chevalley–Eilenberg cochain complex of
`𝔤` with trivial coefficients `ℝ` to `(trivialLieAlgebra I M 𝔤).cochainComplex`. -/
def trivialLieAlgebraConstCochainComplexHom :
    ((ModuleCat.uliftFunctor.{uM, uG} ℝ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) ⟶
      (trivialLieAlgebra I M 𝔤).cochainComplex :=
  CochainComplex.ofHom
    (fun k ↦ (uliftCochainComplexXIso.{uM, uG} 𝔤 k).hom ≫
      ModuleCat.ofHom
        ((trivialLieAlgebraConstCochain I M 𝔤 k).comp
          (ULift.moduleEquiv :
            ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
              (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap) ≫
      ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).inv) <| fun k ↦ by
    have hcomm :
        ModuleCat.ofHom
            ((trivialLieAlgebraConstCochain I M 𝔤 k).comp
              (ULift.moduleEquiv :
                ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                  (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap) ≫
            ModuleCat.ofHom ((trivialLieAlgebra I M 𝔤).extDeriv k) =
          ModuleCat.ofHom
              ((ULift.moduleEquiv.symm :
                  (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                    ULift.{uM, uG} (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap ∘ₗ
                TauCeti.LieModule.Cohomology.d ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k ∘ₗ
                (ULift.moduleEquiv :
                  ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                    (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap) ≫
            ModuleCat.ofHom
              ((trivialLieAlgebraConstCochain I M 𝔤 (k + 1)).comp
                (ULift.moduleEquiv :
                  ULift.{uM, uG} (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                    (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap) := by
      refine ModuleCat.hom_ext <| LinearMap.ext fun α ↦ ?_
      exact trivialLieAlgebraConstCochain_extDeriv I M 𝔤 k α.down
    rw [(Iso.eq_comp_inv _).mpr ((trivialLieAlgebra I M 𝔤).cochainComplex_d_succ k)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hcomm,
      uliftCochainComplex_d_succ_assoc]

/-- On degree-`k` components, `(trivialLieAlgebraConstCochainComplexHom I M 𝔤).f k` inserts
`trivialLieAlgebraConstCochain I M 𝔤 k α.down` via `cochainComplexXIso.inv`. -/
@[simp]
theorem trivialLieAlgebraConstCochainComplexHom_f_apply (k : ℕ)
    (α : ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)) :
    dsimp% only [Functor.mapHomologicalComplex_obj_X]
      ((trivialLieAlgebraConstCochainComplexHom I M 𝔤).f k α =
        ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).inv
          (trivialLieAlgebraConstCochain I M 𝔤 k α.down)) :=
  (rfl)

/-- Evaluation at `x : M` is a left inverse to constant-cochain extension at the cochain-complex
level. -/
@[simp]
theorem trivialLieAlgebraConstCochainComplexHom_comp_eval (x : M) :
    trivialLieAlgebraConstCochainComplexHom I M 𝔤 ≫
        trivialLieAlgebraEvalCochainComplexHom I M 𝔤 x =
      𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
  have hmid :
      ModuleCat.ofHom
          ((trivialLieAlgebraConstCochain I M 𝔤 k).comp
            (ULift.moduleEquiv :
              ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap) ≫
        ModuleCat.ofHom
          ((ULift.moduleEquiv.symm :
              (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ) ≃ₗ[ℝ]
                ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)).toLinearMap.comp
            (trivialLieAlgebraEvalCochain I M 𝔤 x k)) = 𝟙 _ := by
    ext α
    simp [trivialLieAlgebraEvalCochain_constCochain]
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
    trivialLieAlgebraConstCochainComplexHom, trivialLieAlgebraEvalCochainComplexHom,
    Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hmid, Iso.hom_inv_id]

/-- Over a one-point manifold, the Chevalley–Eilenberg cochain complex of `trivialLieAlgebra I M 𝔤`
is canonically isomorphic to the universe lift of the Lie-algebra Chevalley–Eilenberg cochain
complex of `𝔤` with trivial coefficients `ℝ`. -/
def trivialLieAlgebraCochainComplexIso [Unique M] :
    (trivialLieAlgebra I M 𝔤).cochainComplex ≅
      ((ModuleCat.uliftFunctor.{uM, uG} ℝ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)) where
  hom := trivialLieAlgebraEvalCochainComplexHom I M 𝔤 default
  inv := trivialLieAlgebraConstCochainComplexHom I M 𝔤
  hom_inv_id := HomologicalComplex.hom_ext _ _ fun k ↦
    ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ by
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        Functor.mapHomologicalComplex_obj_X,
        trivialLieAlgebraEvalCochainComplexHom_f_apply,
        trivialLieAlgebraConstCochainComplexHom_f_apply, HomologicalComplex.id_f,
        ModuleCat.hom_id, LinearMap.id_apply]
      exact (congrArg ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).inv
        ((trivialLieAlgebraCochainEquiv I M 𝔤 k).left_inv
          (((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).hom φ))).trans
        (Iso.hom_inv_id_apply ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k) φ)
  inv_hom_id := trivialLieAlgebraConstCochainComplexHom_comp_eval I M 𝔤 default

/-- The forward morphism of `trivialLieAlgebraCochainComplexIso I M 𝔤` is evaluation at
`default`. -/
@[simp]
theorem trivialLieAlgebraCochainComplexIso_hom [Unique M] :
    (trivialLieAlgebraCochainComplexIso I M 𝔤).hom =
      trivialLieAlgebraEvalCochainComplexHom I M 𝔤 default :=
  (rfl)

/-- The inverse morphism of `trivialLieAlgebraCochainComplexIso I M 𝔤` is constant-cochain
extension. -/
@[simp]
theorem trivialLieAlgebraCochainComplexIso_inv [Unique M] :
    (trivialLieAlgebraCochainComplexIso I M 𝔤).inv =
      trivialLieAlgebraConstCochainComplexHom I M 𝔤 :=
  (rfl)

/-- On degree-`k` components, `(trivialLieAlgebraCochainComplexIso I M 𝔤).hom.f k` lifts
`trivialLieAlgebraCochainEquiv I M 𝔤 k` applied to `cochainComplexXIso.hom`. -/
theorem trivialLieAlgebraCochainComplexIso_hom_f_apply [Unique M] (k : ℕ)
    (x : (trivialLieAlgebra I M 𝔤).cochainComplex.X k) :
    (trivialLieAlgebraCochainComplexIso I M 𝔤).hom.f k x =
      ULift.up (trivialLieAlgebraCochainEquiv I M 𝔤 k
        (((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).hom x)) :=
  trivialLieAlgebraEvalCochainComplexHom_f_apply I M 𝔤 default k x

/-- On degree-`k` components, `(trivialLieAlgebraCochainComplexIso I M 𝔤).inv.f k` inserts
`(trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α.down` via `cochainComplexXIso.inv`. -/
theorem trivialLieAlgebraCochainComplexIso_inv_f_apply [Unique M] (k : ℕ)
    (α : ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)) :
    (trivialLieAlgebraCochainComplexIso I M 𝔤).inv.f k α =
      ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).inv
        ((trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α.down) :=
  trivialLieAlgebraConstCochainComplexHom_f_apply I M 𝔤 k α

/-- Evaluating `(trivialLieAlgebraCochainComplexIso I M 𝔤).hom.f k` on a section inserted via
`cochainComplexXIso` gives `ULift.up` of `trivialLieAlgebraCochainEquiv I M 𝔤 k`. -/
theorem trivialLieAlgebraCochainComplexIso_hom_f_inv_apply [Unique M] (k : ℕ)
    (φ : Cₛ^∞⟮I; TrivialModel ℝ 𝔤 [⋀^Fin k]→L[ℝ] ℝ,
      fun x ↦ Bundle.Trivial M 𝔤 x [⋀^Fin k]→L[ℝ] ℝ⟯) :
    (trivialLieAlgebraCochainComplexIso I M 𝔤).hom.f k
        (((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).inv φ) =
      ULift.up (trivialLieAlgebraCochainEquiv I M 𝔤 k φ) := by
  rw [trivialLieAlgebraCochainComplexIso_hom_f_apply, Iso.inv_hom_id_apply]

/-- Reading `(trivialLieAlgebraCochainComplexIso I M 𝔤).inv.f k α` through `cochainComplexXIso.hom`
gives `(trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α.down`. -/
theorem cochainComplexXIso_hom_trivialLieAlgebraCochainComplexIso_inv_f [Unique M] (k : ℕ)
    (α : ULift.{uM, uG} (𝔤 [⋀^Fin k]→ₗ[ℝ] TrivialLieModule ℝ 𝔤 ℝ)) :
    ((trivialLieAlgebra I M 𝔤).cochainComplexXIso k).hom
        ((trivialLieAlgebraCochainComplexIso I M 𝔤).inv.f k α) =
      (trivialLieAlgebraCochainEquiv I M 𝔤 k).symm α.down := by
  rw [trivialLieAlgebraCochainComplexIso_inv_f_apply, Iso.inv_hom_id_apply]

/-- Over a one-point manifold, the `k`-th Lie algebroid cohomology of `trivialLieAlgebra I M 𝔤`
is canonically isomorphic to the universe lift of the `k`-th Lie algebra cohomology of `𝔤` with
trivial coefficients `ℝ`. -/
def trivialLieAlgebraCohomologyIso [Unique M] (k : ℕ) :
    (trivialLieAlgebra I M 𝔤).cohomology k ≅
      (ModuleCat.uliftFunctor.{uM, uG} ℝ).obj
        (TauCeti.LieModule.Cohomology.cohomology ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ) k) :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso (trivialLieAlgebraCochainComplexIso I M 𝔤) ≪≫
    ((TauCeti.LieModule.Cohomology.cochainComplex ℝ 𝔤 (TrivialLieModule ℝ 𝔤 ℝ)).sc k).mapHomologyIso
      (ModuleCat.uliftFunctor.{uM, uG} ℝ)

end Complex

end TauCeti.LieAlgebroid
