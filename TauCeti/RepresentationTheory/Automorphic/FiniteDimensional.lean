/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.IsExpOf
public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.Analysis.Matrix.Exponential.Kolmogorov
import TauCeti.Analysis.ODE.FiniteCodimension
import TauCeti.Geometry.Lie.Exponential.Generation

/-!
# Finite-dimensional spaces of adelic functions

Let `G` be the archimedean group and `D` the group of finite adelic points. A finite-dimensional
space `S` of smooth functions of finite level on `G × D` that is stable under right differentiation
is stable under right translation by the identity component of `G`: along a one-parameter subgroup
the functions of a basis of `S` satisfy a linear system of differential equations with constant
coefficients. If `K` meets every connected component of `G`, as a maximal compact subgroup does,
and `S` is also stable under `K`, then `S` is stable under all of `G`.

For commutative `G` and `D` this gives a finiteness theorem. Let `Γ` be a subgroup of `G × D` whose
projection to `D` has finite index modulo every open subgroup, as for the principal ideles of a
number field, by the finiteness of the class group. Then every function in `S` that is left
invariant under `Γ` is finite under translation by `D`.

The linear system is solved by one general statement: for an endomorphism `u` of a vector space `M`
and linear maps `Φ` from `M` to the smooth functions that intertwine `u` with differentiation along
`X` and vanish on a fixed subspace of finite codimension, translation of `Φ m` by `exp X` is `Φ z`,
with `z` independent of `Φ`.

## Main results

* `TauCeti.adelicSmoothFunctions.exists_forall_rightTranslate_mulInvariantExp_eq`: the general
  statement on translation by `exp X`.
* `TauCeti.adelicSmoothFunctions.rightTranslate_mulInvariantExp_eq_sum`: a finite family of
  functions on which `X` acts through a matrix `Q` is translated by `exp X` through `exp Q`.
* `TauCeti.adelicSmoothFunctions.isExpOf_rightTranslate_mulInvariantExp`: right translation by
  `exp X` acts as the exponential of right differentiation along `X`.
* `TauCeti.adelicSmoothFunctions.rightTranslate_mem_of_derivedAction_mem`: a finite-dimensional
  space of functions stable under `𝔤` and `K` is stable under `G`.
* `TauCeti.adelicSmoothFunctions.isGFinite_finiteRightTranslate_of_mem_leftInvariant`: for
  commutative groups, a left `Γ`-invariant function in such a space is finite under `D`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  [LieGroup I ∞ G] {S : Submodule ℂ (adelicSmoothFunctions I G D)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] instLieGroupOne ContMDiffMul.boundarylessManifold

/-- **Integration of right differentiation along `X`.** Let `u` be an endomorphism of a vector space
`M`, let `N` be a subspace of finite codimension, and let `m : M`. Then there is `z : M` such that
`R(exp X) (Φ m) = Φ z` for every linear map `Φ` from `M` to the smooth functions that vanishes on
`N` and intertwines `u` with right differentiation along `X`. The same `z` serves for all `Φ`. -/
theorem exists_forall_rightTranslate_mulInvariantExp_eq [CompleteSpace E] (X : GroupLieAlgebra I G)
    {M : Type*} [AddCommGroup M] [Module ℂ M] {N : Submodule ℂ M} (hN : N.CoFG)
    (u : Module.End ℂ M) (m : M) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    ∃ z : M, ∀ Φ : M →ₗ[ℂ] adelicSmoothFunctions I G D, (∀ a ∈ N, Φ a = 0) →
      (∀ a, derivedAction I G D (1 ⊗ₜ[ℝ] X) (Φ a) = Φ (u a)) →
        rightTranslate I G D (mulInvariantExp (I := I) (G := G) X, 1) (Φ m) = Φ z := by
  intro _
  obtain ⟨z, hz⟩ := hN.exists_forall_apply_eq_of_hasDerivWithinAt u zero_le_one m
  refine ⟨z, fun Φ hΦ hu ↦ Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)⟩
  -- The value of `Φ a` at `x exp(s X)`, as a linear functional of `a`.
  let φ (s : ℝ) : M →ₗ[ℂ] ℂ :=
    LinearMap.proj (x * mulInvariantExp (I := I) (G := G) (s • X), t) ∘ₗ
      (adelicSmoothFunctions I G D).val.toLinearMap ∘ₗ Φ
  have hφ (s : ℝ) (a : M) : φ s a = (Φ a).val
      (x * mulInvariantExp (I := I) (G := G) (s • X), t) := by simp [φ]
  have h := hz φ (fun s _ a ha ↦ by simp [hφ, hΦ a ha]) fun s _ a ↦ by
    simpa only [hφ, hu] using
      (hasDerivAt_apply_mul_mulInvariantExp_smul X (Φ a) x t s).hasDerivWithinAt
  simpa [hφ, mulInvariantExp_zero] using h

/-- **Integration of a linear system of functions.** If right differentiation along `X` acts on a
finite family of functions through a matrix `Q`, then right translation by `exp X` acts on it
through the matrix `exp Q`. -/
theorem rightTranslate_mulInvariantExp_eq_sum [CompleteSpace E] {X : GroupLieAlgebra I G}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → adelicSmoothFunctions I G D}
    {Q : Matrix ι ι ℂ} (hQ : ∀ i, derivedAction I G D (1 ⊗ₜ[ℝ] X) (b i) = ∑ k, Q i k • b k)
    (i : ι) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    rightTranslate I G D (mulInvariantExp (I := I) (G := G) X, 1) (b i) =
      ∑ k, NormedSpace.exp Q i k • b k := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
  -- The values along `x exp(s X)` solve the linear system with matrix `Q`. The uniqueness theorem
  -- is stated for square matrices, so every column of `P` is the vector of these values, and any
  -- column of the solution gives them back.
  have h := Matrix.eq_exp_smul_mul_of_hasDerivWithinAt (Q := Q)
    (P := fun s ↦ .of fun i _ ↦
      (b i).val (x * mulInvariantExp (I := I) (G := G) (s • X), t))
    (fun s _ i _ ↦ ((hasDerivAt_apply_mul_mulInvariantExp_smul X (b i) x t s).congr_deriv
      (by simp [hQ, Matrix.mul_apply])).hasDerivWithinAt) zero_le_one
  simpa [Matrix.mul_apply, mulInvariantExp_zero] using congrFun (congrFun h i) i

/-- Right translation by `exp X` acts as the exponential of right differentiation along `X`. -/
theorem isExpOf_rightTranslate_mulInvariantExp [CompleteSpace E] (X : GroupLieAlgebra I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    Module.End.IsExpOf (rightTranslate I G D (mulInvariantExp (I := I) (G := G) X, 1))
      (derivedAction I G D (1 ⊗ₜ[ℝ] X)) :=
  Module.End.isExpOf_iff.2 fun _ _ _ hb i ↦ rightTranslate_mulInvariantExp_eq_sum hb i

variable [FiniteDimensional ℂ S]

/-- **Integration of a finite-dimensional space of functions.** If `S` is finite-dimensional and
stable under right differentiation along `X`, then it is stable under right translation by
`exp X`. -/
theorem rightTranslate_mulInvariantExp_mem [CompleteSpace E] {X : GroupLieAlgebra I G}
    (hS : ∀ f ∈ S, derivedAction I G D (1 ⊗ₜ[ℝ] X) f ∈ S) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ S) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    rightTranslate I G D (mulInvariantExp (I := I) (G := G) X, 1) f ∈ S :=
  (isExpOf_rightTranslate_mulInvariantExp X).apply_mem hS hf

/-- **A finite-dimensional space of functions stable under `𝔤` and `K` is stable under `G`**, if
`K` meets every connected component of `G`. -/
theorem rightTranslate_mem_of_derivedAction_mem [IsTopologicalGroup G] [FiniteDimensional ℝ E]
    {K : Type*} [Group K] {j : K →* G}
    (hj : Subgroup.connectedComponentOfOne G ⊔ j.range = ⊤)
    (h𝔤 : ∀ X : GroupLieAlgebra I G, ∀ f ∈ S, derivedAction I G D (1 ⊗ₜ[ℝ] X) f ∈ S)
    (hK : ∀ a, ∀ f ∈ S, rightTranslate I G D (j a, 1) f ∈ S) (x : G) :
    ∀ f ∈ S, rightTranslate I G D (x, 1) f ∈ S := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : T2Space G := I.t2Space_of_lieGroup ∞
  have hexp (X : LeftInvariantDerivation I G) :
      ∀ f ∈ S, rightTranslate I G D (lieExp X, 1) f ∈ S := fun f hf ↦ by
    rw [lieExp_eq_mulInvariantExp]
    exact rightTranslate_mulInvariantExp_mem (h𝔤 _) hf
  have hx : x ∈ Subgroup.closure (Set.range (lieExp (I := I) (G := G)) ∪ j.range) := by
    rw [Subgroup.closure_union, closure_range_lieExp_eq_connectedComponentOfOne,
      Subgroup.closure_eq, hj]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨X, rfl⟩ | ⟨a, rfl⟩ := hx
    exacts [hexp X, hK a]
  | inv_mem x hx =>
    obtain ⟨X, rfl⟩ | ⟨a, rfl⟩ := hx
    · simpa only [lieExp_neg] using hexp (-X)
    · simpa only [map_inv] using hK a⁻¹
  | one => simp [← Prod.one_eq_mk]
  | mul x y _ _ hx hy =>
    intro f hf
    have h : ((x * y, 1) : G × D) = (x, 1) * (y, 1) := by simp
    rw [h, map_mul, mul_apply_eq_comp]
    exact hx _ (hy f hf)

/-- **Finiteness under the finite adelic points**, for commutative groups. Let `Γ` be a subgroup of
`G × D` whose projection to `D` has finite index modulo every open subgroup of `D`. Then a left
`Γ`-invariant function in a finite-dimensional space of functions stable under `G` is finite under
right translation by `D`. -/
theorem isGFinite_finiteRightTranslate_of_mem_leftInvariant [IsMulCommutative G]
    [IsMulCommutative D] {Γ : Subgroup (G × D)}
    (hΓ : ∀ J : OpenSubgroup D, (Γ.map (MonoidHom.snd G D) ⊔ J).FiniteIndex)
    (hS : ∀ x, ∀ f ∈ S, rightTranslate I G D (x, 1) f ∈ S) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ S) (hfΓ : f ∈ leftInvariant I Γ) : (finiteRightTranslate I G D).IsGFinite f := by
  obtain ⟨J, hJ⟩ := mem_iff.1 f.property
  have := hΓ J
  -- Translation by an element of `Γ_f J` is translation by an element of `G`.
  have hmem {t : D} (ht : t ∈ Γ.map (MonoidHom.snd G D) ⊔ J) :
      finiteRightTranslate I G D t f ∈ S := by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 ht
    convert hS γ.1⁻¹ f hf using 1
    have hu' : finiteRightTranslate I G D u f = f :=
      Representation.mem_stabilizer.1 (mem_level_iff_le_stabilizer.1 hJ hu)
    refine Subtype.ext (funext fun p ↦ ?_)
    calc (finiteRightTranslate I G D (γ.2 * u) f).val p
        = f.val (γ * (p.1 * γ.1⁻¹, p.2 * u)) := by
          rw [finiteRightTranslate_apply]
          exact congrArg f.val (Prod.ext (by simp [mul_comm' γ.1])
            (by simp only [Prod.snd_mul, ← mul_assoc, mul_comm' p.2]))
      _ = (finiteRightTranslate I G D u f).val (p.1 * γ.1⁻¹, p.2) :=
          (mem_leftInvariant_iff.1 hfΓ γ hγ _).trans (finiteRightTranslate_apply u f (_, _)).symm
      _ = (rightTranslate I G D (γ.1⁻¹, 1) f).val p := by simp [hu']
  exact Representation.isGFinite_comp_subtype_iff.1 (.of_forall_apply_mem fun t ↦ hmem t.property)

end TauCeti.adelicSmoothFunctions
