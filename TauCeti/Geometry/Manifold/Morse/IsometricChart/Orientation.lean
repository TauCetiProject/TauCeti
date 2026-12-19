/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Analysis.Calculus.FDeriv.DiagonalQuadratic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction

/-!
# Orientation-preserving isometric Morse charts

An isometric Morse chart is a local Riemannian isometry and open embedding `φ : U → M` from an open
subset `U` of a Euclidean space `V`, in which a function `g` on `M` is the quadratic model
`f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - x₀⟩² / 2` for an orthonormal basis `(eᵢ)` of `V`, centred at `x₀ ∈ U`. For
oriented `M` and `V`, there is one inside `φ` which preserves orientation at every point, with the
same centre and quadratic model
(`TauCeti.IsLocalRiemannianIsometry.exists_isOrientationPreservingAt`).

Orientation preservation and reversal are open conditions, so `φ` does one of them on a ball about
`x₀`. In the second case it is precomposed with the reflection of `V` about `x₀` in the hyperplane
orthogonal to one of the basis vectors, which has determinant `-1` and leaves the diagonal
quadratic model unchanged.

## Main results

* `TauCeti.IsLocalRiemannianIsometry.exists_isOrientationPreservingAt`: an orientation-preserving
  isometric Morse chart with the same centre and quadratic model inside a given one.
-/

public section

noncomputable section

open Bundle Module Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (finrank ℝ V = n)] {ι : Type*} [Fintype ι]

/-- The reflection `A` of `V` about `x₀` in the hyperplane orthogonal to a vector `eᵢ₀` of an
orthonormal basis `(eᵢ)` fixes `x₀`, leaves the quadratic model `∑ᵢ aᵢ ⟨eᵢ, y - x₀⟩² / 2`
unchanged, since it only changes the sign of `⟨eᵢ₀, y - x₀⟩`, and has determinant `-1`. -/
private theorem exists_affineIsometryEquiv_det_fderiv_neg (b : OrthonormalBasis ι ℝ V) (i₀ : ι)
    (a : ι → ℝ) (x₀ : V) :
    ∃ A : V ≃ᵃⁱ[ℝ] V, A x₀ = x₀ ∧
      (∀ y, diagonalQuadratic a (b.toBasis.equivFunL (A y - x₀)) =
        diagonalQuadratic a (b.toBasis.equivFunL (y - x₀))) ∧
      ∀ y, (fderiv ℝ A y).det < 0 := by
  set ρ := (ℝ ∙ b i₀)ᗮ.reflection
  let A : V ≃ᵃⁱ[ℝ] V :=
    ρ.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ V (x₀ - ρ x₀))
  have hA (y : V) : A y = (x₀ - ρ x₀) + ρ y := by
    simp only [A, AffineIsometryEquiv.coe_trans, AffineIsometryEquiv.coe_constVAdd,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, Function.comp_apply, vadd_eq_add]
  have hAsub (y : V) : A y - x₀ = ρ (y - x₀) := by
    rw [hA, map_sub]
    abel
  -- The reflection changes the sign of the coordinate `i₀` only.
  have hρ (w : V) (i : ι) :
      (b.toBasis.equivFunL (ρ w) i) ^ 2 = (b.toBasis.equivFunL w i) ^ 2 := by
    simp only [Basis.equivFunL_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    by_cases hi : i = i₀
    · subst hi
      rw [inner_reflection_orthogonal_singleton, neg_sq]
    · rw [← ρ.inner_map_map, Submodule.reflection_reflection,
        reflection_orthogonal_singleton_eq_self_iff.2 (b.orthonormal.2 (Ne.symm hi))]
  refine ⟨A, by simp [hA], fun y ↦ by simp only [diagonalQuadratic_apply, hAsub, hρ], fun y ↦ ?_⟩
  -- The derivative of `A` is the reflection, of determinant `-1`.
  have hAd : HasFDerivAt A (ρ.toContinuousLinearEquiv : V →L[ℝ] V) y := by
    have : (A : V → V) = fun z ↦ (x₀ - ρ x₀) + ρ z := funext hA
    rw [this]
    exact ρ.toContinuousLinearEquiv.hasFDerivAt.const_add _
  have hρL : ((ρ.toContinuousLinearEquiv : V →L[ℝ] V) : V →ₗ[ℝ] V) = ρ.toLinearEquiv := by
    ext w
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
  -- `ContinuousLinearMap.det` is the abbreviation for the determinant of the underlying linear
  -- map; unfolding it lets us compute through `LinearEquiv.det` of the reflection.
  rw [hAd.fderiv, ContinuousLinearMap.det, hρL, ← LinearEquiv.coe_det,
    linearEquiv_det_reflection_orthogonal_singleton (b.orthonormal.ne_zero i₀)]
  norm_num

namespace IsLocalRiemannianIsometry

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ V] in
/-- Precomposing a chart `φ : U → M` with an affine isometry `A` of `V` fixing `x₀` and preserving
the quadratic model about `x₀`, restricted to a ball `B` about `x₀` inside `U`, gives a chart
`φ ∘ R : B → M` with the same properties and the same quadratic model. -/
private theorem exists_comp_affineIsometryEquiv {g : M → ℝ} {U : Opens V} {φ : U → M}
    (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ) (hφ' : Topology.IsOpenEmbedding φ)
    (b : OrthonormalBasis ι ℝ V) {a : ι → ℝ} {x₀ : V} {f₀ : ℝ} (hx₀ : x₀ ∈ U)
    (hf : ∀ y : U, g (φ y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - x₀)))
    (A : V ≃ᵃⁱ[ℝ] V) (hA : A x₀ = x₀)
    (hAQ : ∀ y, diagonalQuadratic a (b.toBasis.equivFunL (A y - x₀)) =
      diagonalQuadratic a (b.toBasis.equivFunL (y - x₀)))
    {r : ℝ} (hr : 0 < r) (hrU : Metric.ball x₀ r ⊆ U) :
    ∃ R : (⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ : Opens V) → U,
      Subtype.val ∘ R = A ∘ Subtype.val ∧ (∀ y, (R y : V) ∈ Metric.ball x₀ r) ∧
      IsLocalRiemannianIsometry 𝓘(ℝ, V) I (φ ∘ R) ∧ Topology.IsOpenEmbedding (φ ∘ R) ∧
      (∀ y, g ((φ ∘ R) y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - x₀))) ∧
      range (φ ∘ R) ⊆ range φ ∧ (φ ∘ R) ⟨x₀, Metric.mem_ball_self hr⟩ = φ ⟨x₀, hx₀⟩ := by
  set B : Opens V := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hAB (y : B) : A y ∈ Metric.ball x₀ r := by
    have hy : dist (y : V) x₀ < r := y.property
    calc dist (A y) x₀ = dist (A y) (A x₀) := by rw [hA]
      _ = dist (y : V) x₀ := A.dist_map _ _
      _ < r := hy
  let R : B → U := fun y ↦ ⟨A y, hrU (hAB y)⟩
  have hcomp : Subtype.val ∘ R = A ∘ Subtype.val := rfl
  have hAloc : IsLocalRiemannianIsometry 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val ∘ R) := by
    simpa only [hcomp, AffineIsometryEquiv.coe_toRiemannianIsometry] using
      A.toRiemannianIsometry.isLocalRiemannianIsometry.comp
        (IsLocalRiemannianIsometry.subtype_val B)
  have hR : IsLocalRiemannianIsometry 𝓘(ℝ, V) 𝓘(ℝ, V) R :=
    hAloc.of_comp_left (IsLocalRiemannianIsometry.subtype_val U)
      ((ContMDiff.subtypeVal_comp_iff U R).1 hAloc.contMDiff)
  have hRe : Topology.IsOpenEmbedding R :=
    Topology.IsOpenEmbedding.of_comp R U.isOpen.isOpenEmbedding_subtypeVal
      (hcomp ▸ A.toHomeomorph.isOpenEmbedding.comp B.isOpen.isOpenEmbedding_subtypeVal)
  refine ⟨R, hcomp, hAB, hφ.comp hR, hφ'.comp hRe, fun y ↦ ?_, range_comp_subset_range R φ, ?_⟩
  · rw [Function.comp_apply, hf]
    exact congrArg (f₀ + ·) (hAQ y)
  · exact congrArg φ (Subtype.ext hA)

variable [NeZero n]

/-- **An orientation-preserving isometric Morse chart inside a given one.** Let `φ : U → M` be a
local Riemannian isometry and open embedding from an open subset `U` of a Euclidean space `V` of
positive dimension `n`, in which `g ∘ φ` is the quadratic model
`f₀ + ∑ᵢ aᵢ ⟨eᵢ, y - x₀⟩² / 2` for an orthonormal basis `(eᵢ)` of `V`, with `x₀ ∈ U`. Then, for
any orientations of `M` and `V`, there is such a chart `φ' : U' → M` with the same quadratic model,
centred at the same point `x₀ ∈ U'` with `φ' x₀ = φ x₀` and image inside that of `φ`, which
preserves orientation at every point. It is the restriction of `φ` to a ball about `x₀`, after the
reflection of `V` about `x₀` in the hyperplane orthogonal to a basis vector `eᵢ₀` if `φ` reverses
orientation at `x₀`; the quadratic model is invariant under this reflection. -/
theorem exists_isOrientationPreservingAt {g : M → ℝ} {U : Opens V} {φ : U → M}
    (hφ : IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ) (hφ' : Topology.IsOpenEmbedding φ)
    (o : Manifold.Orientation I M (Fin n)) (oV : Orientation ℝ V (Fin n))
    (b : OrthonormalBasis ι ℝ V) {a : ι → ℝ} {x₀ : V} {f₀ : ℝ} (hx₀ : x₀ ∈ U)
    (hf : ∀ y : U, g (φ y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - x₀))) :
    ∃ (U' : Opens V) (φ' : U' → M) (hx₀' : x₀ ∈ U'), IsLocalRiemannianIsometry 𝓘(ℝ, V) I φ' ∧
      Topology.IsOpenEmbedding φ' ∧
      (∀ y, ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
        ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)).restrict U')
          |>.IsOrientationPreservingAt o φ' y) ∧
      (∀ y : U', g (φ' y) = f₀ + diagonalQuadratic a (b.toBasis.equivFunL ((y : V) - x₀))) ∧
      range φ' ⊆ range φ ∧ φ' ⟨x₀, hx₀'⟩ = φ ⟨x₀, hx₀⟩ := by
  classical
  set oV' := Manifold.Orientation.model (I := 𝓘(ℝ, V)) oV
    ((Fintype.card_fin n).trans (Fact.out : finrank ℝ V = n).symm)
  -- A neighbourhood of `x₀` in `U` contains a ball about `x₀`.
  have hball {P : U → Prop} (hP : ∀ᶠ y in 𝓝 (⟨x₀, hx₀⟩ : U), P y) :
      ∃ r > 0, ∃ hrU : Metric.ball x₀ r ⊆ U, ∀ y (hy : y ∈ Metric.ball x₀ r), P ⟨y, hrU hy⟩ := by
    rw [nhds_subtype, Filter.eventually_comap] at hP
    obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff_ball.1 (hP.and (U.isOpen.mem_nhds hx₀))
    exact ⟨r, hr, fun y hy ↦ (hrP y hy).2, fun y hy ↦ (hrP y hy).1 _ rfl⟩
  have hφc (y : U) : ContMDiffAt 𝓘(ℝ, V) I 1 φ y := (hφ.contMDiff y).of_le (by simp)
  obtain ⟨e, he⟩ := hφ.isInvertible_mfderiv ⟨x₀, hx₀⟩
  rcases Manifold.Orientation.isOrientationPreservingAt_or_isOrientationReversingAt
    (oV'.restrict U) o φ _ e he with h | h
  · -- If `φ` preserves orientation at `x₀`, restrict it to a ball on which it preserves
    -- orientation.
    obtain ⟨r, hr, hrU, hrP⟩ :=
      hball (Manifold.Orientation.eventually_isOrientationPreservingAt (hφc _) h)
    obtain ⟨R, hcomp, hRB, hRφ, hRφ', hRf, hRr, hRx⟩ := exists_comp_affineIsometryEquiv hφ hφ' b
      hx₀ hf (AffineIsometryEquiv.refl ℝ V) rfl (fun _ ↦ rfl) hr hrU
    refine ⟨_, φ ∘ R, Metric.mem_ball_self hr, hRφ, hRφ', fun y ↦ ?_, hRf, hRr, hRx⟩
    have hR := (Manifold.Orientation.isOrientationPreservingAt_restrict_iff_of_comp_eq hcomp oV'
      oV' y).2 (by simp)
    exact (hrP _ (hRB y)).comp hR
  · -- If `φ` reverses orientation at `x₀`, precompose it with a reflection `A` of `V` about `x₀`,
    -- on a ball on which `φ` reverses orientation.
    obtain ⟨r, hr, hrU, hrP⟩ :=
      hball (Manifold.Orientation.eventually_isOrientationReversingAt (hφc _) h)
    have hι : Nonempty ι := by
      rw [← Fintype.card_pos_iff, ← finrank_eq_card_basis b.toBasis, (Fact.out : finrank ℝ V = n)]
      exact Nat.pos_of_ne_zero (NeZero.ne n)
    obtain ⟨A, hA, hAQ, hdet⟩ := exists_affineIsometryEquiv_det_fderiv_neg b hι.some a x₀
    obtain ⟨R, hcomp, hRB, hRφ, hRφ', hRf, hRr, hRx⟩ := exists_comp_affineIsometryEquiv hφ hφ' b
      hx₀ hf A hA hAQ hr hrU
    refine ⟨_, φ ∘ R, Metric.mem_ball_self hr, hRφ, hRφ', fun y ↦ ?_, hRf, hRr, hRx⟩
    have hR := (Manifold.Orientation.isOrientationReversingAt_restrict_iff_of_comp_eq hcomp oV'
      oV' y).2 (Manifold.Orientation.isOrientationReversingAt_of_det_fderiv_neg oV' (hdet y))
    exact (hrP _ (hRB y)).comp hR

end IsLocalRiemannianIsometry

end TauCeti
