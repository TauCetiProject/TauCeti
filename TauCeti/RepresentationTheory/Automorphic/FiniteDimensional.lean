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
import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Basic
import TauCeti.RepresentationTheory.MatrixCoefficients

/-!
# Finite-dimensional spaces of adelic functions

Let `G` be the archimedean group and `D` the group of finite adelic points. A finite-dimensional
space `S` of smooth functions of finite level on `G × D` that is stable under right differentiation
is stable under right translation by the identity component of `G`: along a one-parameter subgroup
the functions of a basis of `S` satisfy a linear system of differential equations with constant
coefficients. If `K` meets every connected component of `G`, as a maximal compact subgroup does,
and `S` is also stable under `K`, then `S` is stable under all of `G`.

For commutative `D` this gives a finiteness theorem. Let `Γ` be a subgroup of `G × D` whose
projection to `D` has finite index modulo every open subgroup, as for the principal ideles of a
number field, by the finiteness of the class group. Then every function in `S` that is left
invariant under `Γ` is finite under translation by `G × D`. Conversely, a function that is finite
under translation by `G` is finite under the centre of the enveloping algebra.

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
* `TauCeti.adelicSmoothFunctions.isGFinite_rightTranslate_of_mem_leftInvariant`: for commutative
  `D`, a left `Γ`-invariant function in such a space is finite under `G × D`.
* `TauCeti.adelicSmoothFunctions.isGFinite_rightTranslate_iff`: finiteness under `G × D` is that of
  the underlying function on `G × D` under right translation.
* `TauCeti.adelicSmoothFunctions.isCenterFinite_of_isGFinite_rightTranslate_comp_inl`: a function
  that is finite under `G` is finite under the centre of the enveloping algebra.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct
open Manifold

namespace TauCeti.adelicSmoothFunctions

section Monoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Monoid G] [ContMDiffMul I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

/-- The right translates of a smooth function of finite level span a finite-dimensional space
exactly when they do so in the space of all functions on `G × D`. -/
theorem isGFinite_rightTranslate_iff {f : adelicSmoothFunctions I G D} :
    (rightTranslate I G D).IsGFinite f ↔
      (Representation.rightRegular ℂ (G × D) ℂ).IsGFinite f.val := by
  rw [rightTranslate_eq_subrepresentation]
  exact Representation.isGFinite_subrepresentation_iff _ toSubmodule_le_comap_rightRegular f

end Monoid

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

/-- **Finiteness under `G × D`**, for commutative `D`. Let `Γ` be a subgroup of `G × D` whose
projection to `D` has finite index modulo every open subgroup of `D`. Then a left `Γ`-invariant
function in a finite-dimensional space of functions stable under `G` is finite under right
translation by `G × D`. -/
theorem isGFinite_rightTranslate_of_mem_leftInvariant [IsMulCommutative D] {Γ : Subgroup (G × D)}
    (hΓ : ∀ J : OpenSubgroup D, (Γ.map (MonoidHom.snd G D) ⊔ J).FiniteIndex)
    (hS : ∀ x, ∀ f ∈ S, rightTranslate I G D (x, 1) f ∈ S) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ S) (hfΓ : f ∈ leftInvariant I Γ) : (rightTranslate I G D).IsGFinite f := by
  obtain ⟨J, hJ⟩ := mem_iff.1 f.property
  have := hΓ J
  set N := Γ.map (MonoidHom.snd G D) ⊔ J.toSubgroup
  -- For a translate `h` of `f`, the functions `x ↦ h (x, t)` are matrix coefficients of `S`.
  obtain ⟨M, _, hM⟩ := Representation.exists_finiteDimensional_matrixCoefficient_mem
    (ρ := (rightTranslate I G D).comp (MonoidHom.inl G D)) hS
  let Φ (t : D) : adelicSmoothFunctions I G D →ₗ[ℂ] G → ℂ :=
    LinearMap.funLeft ℂ ℂ (fun x : G ↦ (x, t)) ∘ₗ (adelicSmoothFunctions I G D).val.toLinearMap
  have hΦ (t : D) (h : adelicSmoothFunctions I G D) (x : G) : Φ t h x = h.val (x, t) := by
    simp [Φ, LinearMap.funLeft_apply]
  let T := leftInvariantLevel I Γ J.toSubgroup ⊓ ⨅ t, M.comap (Φ t)
  have hT (t : D) : ∀ h ∈ T, Φ t h ∈ M := fun h hh ↦ (Submodule.mem_iInf _).1 hh.2 t
  -- A left `Γ`-invariant function `h` of level `J` is determined by the functions `x ↦ h (x, r)`
  -- for representatives `r` of `D / N`.
  have : FiniteDimensional ℂ T := by
    have : Finite (D ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    have : FiniteDimensional ℂ (D ⧸ N → M) := Module.Finite.pi
    refine .of_injective (LinearMap.pi fun q : D ⧸ N ↦ (Φ q.out).restrict (hT q.out))
      ((injective_iff_map_eq_zero _).2 fun ⟨h, hh⟩ h0 ↦ Subtype.ext ?_)
    refine eq_of_forall_slice_eq (t := fun q : D ⧸ N ↦ q.out) (fun t ↦ ?_) hh.1 (zero_mem _)
      fun q ↦ ContMDiffMap.ext fun x ↦ ?_
    · obtain ⟨_, ⟨γ, hγ, rfl⟩, u, hu, he⟩ := Subgroup.mem_sup_of_normal_left.1
        (QuotientGroup.eq.1 (QuotientGroup.out_eq' (t : D ⧸ N)))
      refine ⟨t, γ, hγ, u, hu, ?_⟩
      rw [mul_comm' γ.2, mul_assoc]
      exact (congrArg _ he).trans (mul_inv_cancel_left _ t)
    · have h0 := congrFun (congrArg Subtype.val (congrFun h0 q)) x
      rw [LinearMap.pi_apply, LinearMap.coe_restrict_apply, hΦ] at h0
      simpa using h0
  refine .of_forall_apply_mem (W := T) fun y ↦ ⟨?_, (Submodule.mem_iInf _).2 fun t ↦ ?_⟩
  · have h := rightTranslate_mem_leftInvariantLevel (mem_leftInvariantLevel_iff.2 ⟨hfΓ, hJ⟩) y
    rwa [Subgroup.Normal.conj_smul_eq_self] at h
  · have h := hM _ (hS y.1 f hf) (LinearMap.proj (1, t * y.2) ∘ₗ
      (adelicSmoothFunctions I G D).val.toLinearMap)
    refine Submodule.mem_comap.2 ((congrArg (· ∈ M) (funext fun x ↦ ?_)).mpr h)
    simp [hΦ, Representation.matrixCoefficient_apply]

/-- A function of finite level whose right translates by `G` span a finite-dimensional space is
finite under the centre of the enveloping algebra. -/
theorem isCenterFinite_of_isGFinite_rightTranslate_comp_inl [CompleteSpace E]
    {f : adelicSmoothFunctions I G D}
    (hf : Representation.IsGFinite ((rightTranslate I G D).comp (MonoidHom.inl G D)) f) :
    UniversalEnvelopingAlgebra.IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨W, _, hfW⟩ := (Representation.isGFinite_iff_exists_subrepresentation _ f).1 hf
  have h (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
      ∀ g ∈ W.toSubmodule, derivedAction I G D X g ∈ W.toSubmodule := fun g hg ↦ by
    induction X using TensorProduct.inductionOn with
    | tmul z X =>
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply]
      exact W.toSubmodule.smul_mem z (derivedAction_mem_of_forall_rightTranslate_mem
        (fun s w hw ↦ W.apply_mem_toSubmodule _ hw) hg)
    | add X Y hX hY =>
      rw [map_add, LinearMap.add_apply]
      exact W.toSubmodule.add_mem hX hY
  let W' : LieSubmodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (adelicSmoothFunctions I G D) :=
    { W.toSubmodule with lie_mem := fun {X g} hg ↦ lie_eq_derivedAction X g ▸ h X g hg }
  -- `W'` has the same elements as `W`, so its coercion to a type is the same type.
  have : FiniteDimensional ℂ W' := inferInstanceAs (FiniteDimensional ℂ W.toSubmodule)
  simpa only [LieSubmodule.incl_apply] using
    (UniversalEnvelopingAlgebra.IsCenterFinite.of_isNoetherian (m := (⟨f, hfW⟩ : W'))).map W'.incl

end TauCeti.adelicSmoothFunctions
