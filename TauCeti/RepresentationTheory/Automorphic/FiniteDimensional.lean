/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.RepresentationTheory.GFinite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Analysis.Matrix.Exponential.Kolmogorov
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.ToMatrix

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

## Main results

* `TauCeti.adelicSmoothFunctions.rightTranslate_mem_of_derivedAction_mem`: a finite-dimensional
  space of functions stable under `𝔤` and `K` is stable under `G`.
* `TauCeti.adelicSmoothFunctions.isGFinite_rightTranslate_of_mem_leftInvariant`,
  `TauCeti.adelicSmoothFunctions.isGFinite_finiteRightTranslate_of_mem_leftInvariant`: for
  commutative `D`, a left `Γ`-invariant function in such a space is finite under `G × D`, in
  particular under `D`.
* `TauCeti.adelicSmoothFunctions.isCenterFinite_of_isGFinite_rightTranslate`: a function that is
  finite under `G` is finite under the centre of the enveloping algebra.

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
  [LieGroup I ∞ G] {S : Submodule ℂ (adelicSmoothFunctions I G D)} [FiniteDimensional ℂ S]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] instLieGroupOne ContMDiffMul.boundarylessManifold

/-- **Integration of a finite-dimensional space of functions.** If `S` is finite-dimensional and
stable under right differentiation along `X`, then it is stable under right translation by
`exp X`. -/
theorem rightTranslate_mulInvariantExp_mem [CompleteSpace E] {X : GroupLieAlgebra I G}
    (hS : ∀ f ∈ S, derivedAction I G D (1 ⊗ₜ[ℝ] X) f ∈ S) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ S) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    rightTranslate I G D (mulInvariantExp (I := I) (G := G) X, 1) f ∈ S := by
  classical
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  have : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  let b := Module.finBasis ℂ S
  let T := (derivedAction I G D (1 ⊗ₜ[ℝ] X)).restrict hS
  -- The matrix of right differentiation in the basis `b`, with the basis elements as rows.
  let Q := (b.toMatrix fun i ↦ T (b i)).transpose
  have hQ (i) : derivedAction I G D (1 ⊗ₜ[ℝ] X) (b i) = ∑ k, Q i k • (b k).val := by
    simpa [Q, T] using (b.sum_toMatrix_smul_map S.subtype (fun i ↦ T (b i)) i).symm
  have hexp (i) : rightTranslate I G D (mulInvariantExp (I := I) (G := G) X, 1) (b i).val =
      ∑ k, NormedSpace.exp Q i k • (b k).val := by
    refine Subtype.ext (funext fun ⟨x, t⟩ ↦ ?_)
    -- The values along `x exp(s X)` solve the linear system with matrix `Q`. The uniqueness theorem
    -- is stated for square matrices, so every column of `P` is the vector of these values, and any
    -- column of the solution gives them back.
    have h := Matrix.eq_exp_smul_mul_of_hasDerivWithinAt (Q := Q)
      (P := fun s ↦ .of fun i _ ↦
        (b i).val.val (x * mulInvariantExp (I := I) (G := G) (s • X), t))
      (fun s _ i _ ↦ ((hasDerivAt_apply_mul_mulInvariantExp_smul X (b i).val x t s).congr_deriv
        (by simp [hQ, Matrix.mul_apply])).hasDerivWithinAt) zero_le_one
    simpa [Matrix.mul_apply, mulInvariantExp_zero] using congrFun (congrFun h i) i
  suffices S ≤ S.comap (rightTranslate I G D (mulInvariantExp (I := I) (G := G) X, 1)) from this hf
  conv_lhs => rw [← b.span_range_coe]
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)
  rw [SetLike.mem_coe, Submodule.mem_comap, hexp]
  exact Submodule.sum_mem _ fun k _ ↦ S.smul_mem _ (b k).property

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

omit [FiniteDimensional ℂ S] in
/-- The matrix coefficients of a family of operators preserving a finite-dimensional space lie in a
finite-dimensional space of functions. -/
private theorem exists_finiteDimensional_matrixCoefficient_mem {V X : Type*} [AddCommGroup V]
    [Module ℂ V] {S : Submodule ℂ V} [FiniteDimensional ℂ S] {ρ : X → Module.End ℂ V}
    (hρ : ∀ x, ∀ v ∈ S, ρ x v ∈ S) :
    ∃ M : Submodule ℂ (X → ℂ), FiniteDimensional ℂ M ∧
      ∀ v ∈ S, ∀ l : V →ₗ[ℂ] ℂ, (fun x ↦ l (ρ x v)) ∈ M :=
  ⟨LinearMap.range (LinearMap.pi fun x ↦ LinearMap.applyₗ ((ρ x).restrict (hρ x)) :
      (Module.End ℂ S →ₗ[ℂ] ℂ) →ₗ[ℂ] X → ℂ), inferInstance, fun v hv l ↦
    ⟨l ∘ₗ S.subtype ∘ₗ LinearMap.applyₗ ⟨v, hv⟩, funext fun x ↦ by simp⟩⟩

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
  obtain ⟨M, _, hM⟩ := exists_finiteDimensional_matrixCoefficient_mem hS
  let Φ (t : D) : adelicSmoothFunctions I G D →ₗ[ℂ] G → ℂ :=
    LinearMap.funLeft ℂ ℂ (fun x : G ↦ (x, t)) ∘ₗ (adelicSmoothFunctions I G D).val.toLinearMap
  let T := leftInvariantLevel I Γ J.toSubgroup ⊓ ⨅ t, M.comap (Φ t)
  have hT (t : D) : ∀ h ∈ T, Φ t h ∈ M := fun h hh ↦ (Submodule.mem_iInf _).1 hh.2 t
  -- A left `Γ`-invariant function `h` of level `J` is determined by the functions `x ↦ h (x, r)`
  -- for representatives `r` of `D / N`.
  have : FiniteDimensional ℂ T := by
    have : Finite (D ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    have : FiniteDimensional ℂ (D ⧸ N → M) := Module.Finite.pi
    refine .of_injective (LinearMap.pi fun q : D ⧸ N ↦ (Φ q.out).restrict (hT q.out))
      ((injective_iff_map_eq_zero _).2 fun ⟨h, hh⟩ h0 ↦
        Subtype.ext <| Subtype.ext <| funext fun ⟨x, t⟩ ↦ ?_)
    obtain ⟨hhΓ, hhJ⟩ := mem_leftInvariantLevel_iff.1 hh.1
    have h0 (y : G) : h.val (y, (t : D ⧸ N).out) = 0 :=
      congrFun (congrArg Subtype.val (congrFun h0 (t : D ⧸ N))) y
    obtain ⟨_, ⟨γ, hγ, rfl⟩, u, hu, he⟩ := Subgroup.mem_sup_of_normal_left.1
      (QuotientGroup.eq.1 (QuotientGroup.out_eq' (t : D ⧸ N)))
    have ht : (x, t) = γ * (γ.1⁻¹ * x, (t : D ⧸ N).out * u) := Prod.ext (by simp) <| by
      rw [Prod.snd_mul, ← mul_assoc, mul_comm' γ.2, mul_assoc]
      exact (mul_inv_cancel_left _ t).symm.trans (congrArg _ he.symm)
    calc h.val (x, t) = h.val (γ.1⁻¹ * x, (t : D ⧸ N).out * u) := by
          rw [ht, mem_leftInvariant_iff.1 hhΓ γ hγ]
      _ = 0 := (mem_rightTranslationStabilizer.1 ((mem_level_iff.1 hhJ).2 _ hu) _).trans (h0 _)
  refine .of_forall_apply_mem (W := T) fun y ↦ ⟨?_, (Submodule.mem_iInf _).2 fun t ↦ ?_⟩
  · have h := rightTranslate_mem_leftInvariantLevel (mem_leftInvariantLevel_iff.2 ⟨hfΓ, hJ⟩) y
    rwa [Subgroup.Normal.conj_smul_eq_self] at h
  · have h := hM _ (hS y.1 f hf) (LinearMap.proj (1, t * y.2) ∘ₗ
      (adelicSmoothFunctions I G D).val.toLinearMap)
    refine Submodule.mem_comap.2 ((congrArg (· ∈ M) (funext fun x ↦ ?_)).mpr h)
    simp [Φ, LinearMap.funLeft_apply]

/-- **Finiteness under the finite adelic points**, for commutative `D`. Let `Γ` be a subgroup of
`G × D` whose projection to `D` has finite index modulo every open subgroup of `D`. Then a left
`Γ`-invariant function in a finite-dimensional space of functions stable under `G` is finite under
right translation by `D`. -/
theorem isGFinite_finiteRightTranslate_of_mem_leftInvariant [IsMulCommutative D]
    {Γ : Subgroup (G × D)}
    (hΓ : ∀ J : OpenSubgroup D, (Γ.map (MonoidHom.snd G D) ⊔ J).FiniteIndex)
    (hS : ∀ x, ∀ f ∈ S, rightTranslate I G D (x, 1) f ∈ S) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ S) (hfΓ : f ∈ leftInvariant I Γ) : (finiteRightTranslate I G D).IsGFinite f := by
  convert (isGFinite_rightTranslate_of_mem_leftInvariant hΓ hS hf hfΓ).comp (MonoidHom.inr G D)
  exact MonoidHom.ext fun t ↦ (rightTranslate_one_mk t).symm

/-- A function of finite level whose right translates by `G` span a finite-dimensional space is
finite under the centre of the enveloping algebra. -/
theorem isCenterFinite_of_isGFinite_rightTranslate [CompleteSpace E]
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
  have : FiniteDimensional ℂ W' := ‹FiniteDimensional ℂ W.toSubmodule›
  exact (UniversalEnvelopingAlgebra.IsCenterFinite.of_isNoetherian (m := (⟨f, hfW⟩ : W'))).map
    W'.incl

end TauCeti.adelicSmoothFunctions
