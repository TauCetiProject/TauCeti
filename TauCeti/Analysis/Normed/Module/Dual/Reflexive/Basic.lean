/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.LocallyConvex.Transpose
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Reflexivity and the continuous dual

A normed space is reflexive when its canonical map into the continuous bidual is
surjective. This file proves that finite-dimensional spaces are reflexive, that reflexivity
passes to the continuous dual, that the converse holds for Banach spaces, and that bounded
linear equivalences preserve reflexivity. Reflexivity is expressed directly as surjectivity of
`NormedSpace.inclusionInDoubleDual`.

The forward implication needs no completeness. Reflexivity itself implies completeness
over real or complex scalars. Completeness is essential in the reverse implication:
a proper dense subspace of a Hilbert space can have a reflexive continuous dual.

The converse uses `ContinuousLinearMap.surjective_of_norm_le_norm_comp`, the
surjectivity criterion for an operator whose adjoint is bounded below. The bidual
isometry is Mathlib's `NormedSpace.inclusionInDoubleDualLi`. Through it, every bounded bilinear
form on `E* × E` over a reflexive space `E` is `(f, x) ↦ f (T x)` for an operator `T` of no larger
norm (`TauCeti.exists_apply_eq_and_norm_le_of_surjective_inclusionInDoubleDual`). Hahn–Banach
and the same isometry give the lifting used for saddle-point problems: if the transpose of a
bounded bilinear form `B : E →L[𝕜] F⋆` on a reflexive space `E` satisfies the inf-sup condition
`β ‖q‖ ≤ ‖B.flip q‖`, then `B` is onto `F⋆` with `β ‖u‖ ≤ ‖B u‖` for a suitable preimage `u`
(`TauCeti.exists_apply_eq_and_mul_norm_le_of_mul_norm_le_norm_flip`). Its converse, that a form
on a Banach space that is onto `F⋆` satisfies an inf-sup condition, needs no reflexivity and is
`ContinuousLinearMap.exists_pos_mul_norm_le_norm_flip_of_surjective` in
`TauCeti.Analysis.Normed.Module.Dual.Adjoint`. Dually, when that
transpose has closed range, its range is exactly the annihilator of `ker B`
(`TauCeti.range_flip_eq_orthogonalBilin_ker`). With the roles of the spaces exchanged, when `E` is
complete, `B` has closed range and `F` is reflexive, the closed-range theorem shows that every
functional on `E` vanishing on `ker B` is `B (·) q` for some `q ∈ F`
(`ContinuousLinearMap.exists_flip_eq_of_isClosed_range`); in particular, this holds when `B` is
surjective (`ContinuousLinearMap.exists_flip_eq_of_surjective`).

Finally, `LinearIsometry.surjective_of_surjective_inclusionInDoubleDual` is the standard
surjectivity criterion for representing the dual of a reflexive space: a linear isometry from a
Banach space into the continuous dual of a reflexive space is onto when its functionals separate
points.

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, §2.6.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and Mixed
  PDEs*, Springer, 2021, Lemmas C.40 and C.42 (the lifting under an inf-sup condition).
-/

public section

open Function NormedSpace

namespace TauCeti

section Dual

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The continuous dual of a reflexive seminormed space is reflexive.
No completeness assumption on the original space is needed. -/
theorem surjective_inclusionInDoubleDual_strongDual
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) :
    Surjective (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)) := by
  intro Φ
  refine ⟨Φ.comp (inclusionInDoubleDual 𝕜 E), ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hE y
  rfl

end Dual

section FiniteDimensional

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A finite-dimensional normed space is reflexive: every functional on the continuous dual is a
functional on the algebraic dual, which is evaluation at a point (`Module.bijective_dual_eval`). -/
theorem surjective_inclusionInDoubleDual_of_finiteDimensional :
    Surjective (inclusionInDoubleDual 𝕜 E) := by
  intro χ
  let e : Module.Dual 𝕜 E ≃ₗ[𝕜] StrongDual 𝕜 E := LinearMap.toContinuousLinearMap
  obtain ⟨x, hx⟩ := (Module.bijective_dual_eval 𝕜 E).2 (χ.toLinearMap ∘ₗ e.toLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have := LinearMap.congr_fun hx (e.symm f)
  rwa [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply] at this

variable (𝕜 E) in
/-- Evaluation identifies a finite-dimensional normed space with its continuous double dual, as a
topological linear isomorphism (`TauCeti.inclusionInDoubleDualEquiv_apply`). -/
noncomputable def inclusionInDoubleDualEquiv : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  let c : Module.Dual 𝕜 E ≃ₗ[𝕜] StrongDual 𝕜 E := LinearMap.toContinuousLinearMap
  LinearEquiv.toContinuousLinearEquiv (𝕜 := 𝕜) (E := E) (F := StrongDual 𝕜 (StrongDual 𝕜 E))
    ((Module.evalEquiv 𝕜 E).trans
      ((c.arrowCongr (LinearEquiv.refl 𝕜 𝕜)).trans LinearMap.toContinuousLinearMap))

/-- The finite-dimensional double-dual equivalence is `NormedSpace.inclusionInDoubleDual`. -/
@[simp]
theorem inclusionInDoubleDualEquiv_apply (x : E) :
    inclusionInDoubleDualEquiv 𝕜 E x = inclusionInDoubleDual 𝕜 E x := by
  ext f
  simp [inclusionInDoubleDualEquiv, dual_def]

/-- The finite-dimensional double-dual equivalence extends `NormedSpace.inclusionInDoubleDual`. -/
@[simp]
theorem toContinuousLinearMap_inclusionInDoubleDualEquiv :
    (inclusionInDoubleDualEquiv 𝕜 E).toContinuousLinearMap = inclusionInDoubleDual 𝕜 E :=
  ContinuousLinearMap.ext inclusionInDoubleDualEquiv_apply

/-- The inverse of the finite-dimensional double-dual equivalence sends a functional `Φ` on the
dual to the point at which every functional `f` takes the value `Φ f`. -/
@[simp]
theorem apply_inclusionInDoubleDualEquiv_symm (Φ : StrongDual 𝕜 (StrongDual 𝕜 E))
    (f : StrongDual 𝕜 E) : f ((inclusionInDoubleDualEquiv 𝕜 E).symm Φ) = Φ f := by
  conv_rhs => rw [← (inclusionInDoubleDualEquiv 𝕜 E).apply_symm_apply Φ]
  rw [inclusionInDoubleDualEquiv_apply, dual_def]

end FiniteDimensional

section Complete

variable {𝕜 E : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A reflexive seminormed space over real or complex scalars is complete. -/
theorem completeSpace_of_surjective_inclusionInDoubleDual
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) : CompleteSpace E :=
  ((inclusionInDoubleDualLi 𝕜 (E := E)).isometry.isUniformInducing.completeSpace_congr hE).2
    inferInstance

end Complete

section Bilinear

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- On a reflexive space `E`, every bounded bilinear form `B` on `E* × E` has the form
`(f, x) ↦ f (T x)` for an operator `T` on `E` with `‖T‖ ≤ ‖B‖`: `T x` is the vector whose
evaluation map is `B (·) x`. -/
theorem exists_apply_eq_and_norm_le_of_surjective_inclusionInDoubleDual
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) (B : StrongDual 𝕜 E →L[𝕜] E →L[𝕜] 𝕜) :
    ∃ T : E →L[𝕜] E, (∀ f x, f (T x) = B f x) ∧ ‖T‖ ≤ ‖B‖ := by
  obtain ⟨e, he⟩ : ∃ e : E ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E),
      ∀ y, e y = inclusionInDoubleDual 𝕜 E y :=
    ⟨.ofSurjective (inclusionInDoubleDualLi 𝕜) hE, fun y ↦ by simp [inclusionInDoubleDualLi]⟩
  obtain ⟨T, hT⟩ : ∃ T : E →L[𝕜] E, ∀ x, e (T x) = B.flip x :=
    ⟨e.symm.toLinearIsometry.toContinuousLinearMap ∘L B.flip, fun x ↦ e.apply_symm_apply _⟩
  have hTx (f : StrongDual 𝕜 E) (x : E) : f (T x) = B f x := by
    simpa [he, dual_def] using congr($(hT x) f)
  refine ⟨T, hTx, T.opNorm_le_bound (norm_nonneg B) fun x ↦ ?_⟩
  rw [← e.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [he, dual_def, hTx]
  exact (B.le_opNorm₂ f x).trans_eq (mul_right_comm _ _ _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Lifting under an inf-sup condition.** Let `B : E →L[𝕜] F⋆` be a bounded bilinear form on a
reflexive space `E` whose transpose `q ↦ B (·) q` is bounded below, `β ‖q‖ ≤ ‖B.flip q‖` with
`0 < β`. Then every `g ∈ F⋆` is `B u` for some `u` with `β ‖u‖ ≤ ‖g‖`. Only `E` need be
reflexive, and no completeness is assumed. -/
theorem exists_apply_eq_and_mul_norm_le_of_mul_norm_le_norm_flip
    (hE : Surjective (inclusionInDoubleDual 𝕜 E)) (B : E →L[𝕜] StrongDual 𝕜 F) {β : ℝ}
    (hβ : 0 < β) (hB : ∀ q, β * ‖q‖ ≤ ‖B.flip q‖) (g : StrongDual 𝕜 F) :
    ∃ u, B u = g ∧ β * ‖u‖ ≤ ‖g‖ := by
  have hinj : Injective B.flip := (injective_iff_map_eq_zero _).2 fun q hq ↦ by
    have := hB q
    rw [hq, norm_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hβ)
  let e := LinearEquiv.ofInjective (B.flip : F →ₗ[𝕜] StrongDual 𝕜 E) hinj
  -- The functional `B.flip q ↦ g q` on the range of `B.flip`, of norm at most `‖g‖ / β`.
  let φ₀ := g.toLinearMap ∘ₗ e.symm.toLinearMap
  have hbound (x : LinearMap.range (B.flip : F →ₗ[𝕜] StrongDual 𝕜 E)) :
      ‖φ₀ x‖ ≤ ‖g‖ / β * ‖x‖ := by
    have hx : β * ‖e.symm x‖ ≤ ‖x‖ := by
      have h := hB (e.symm x)
      rwa [← ContinuousLinearMap.coe_coe, LinearEquiv.ofInjective_symm_apply] at h
    calc ‖φ₀ x‖ ≤ ‖g‖ * ‖e.symm x‖ := g.le_opNorm _
      _ ≤ ‖g‖ * (‖x‖ / β) := by gcongr; rwa [le_div_iff₀' hβ]
      _ = ‖g‖ / β * ‖x‖ := by ring
  let φ := φ₀.mkContinuous (‖g‖ / β) fun x ↦ hbound x
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_extension_norm_eq _ φ
  obtain ⟨u, rfl⟩ := hE Φ
  refine ⟨u, ContinuousLinearMap.ext fun q ↦ ?_, ?_⟩
  · simpa [φ, φ₀, e] using hΦ (e q)
  · rw [← le_div_iff₀' hβ, ← (inclusionInDoubleDualLi 𝕜 (E := E)).norm_map u]
    exact hΦn.trans_le (LinearMap.mkContinuous_norm_le _ (by positivity) _)

/-- **Range of the transpose of a bilinear form.** Let `B : E →L[𝕜] F⋆` be a bounded bilinear
form on a reflexive space `E` whose transpose `q ↦ B (·) q` has closed range. Then that range is
the annihilator of `ker B`: a functional on `E` is `B (·) q` for some `q` exactly when it vanishes
on `ker B`. Closed range holds, for instance, when `F` is complete and the transpose is bounded
below. -/
theorem range_flip_eq_orthogonalBilin_ker (hE : Surjective (inclusionInDoubleDual 𝕜 E))
    (B : E →L[𝕜] StrongDual 𝕜 F) (hB : IsClosed (B.flip.range : Set (StrongDual 𝕜 E))) :
    B.flip.range = B.ker.orthogonalBilin (topDualPairing 𝕜 E).flip := by
  refine le_antisymm ?_ fun φ hφ ↦ ?_
  · rintro _ ⟨q, rfl⟩ v hv
    have hv : B v = 0 := LinearMap.mem_ker.1 hv
    simp [hv]
  -- Otherwise Hahn–Banach separates `φ` from the closed range by an element `v` of the bidual,
  -- which reflexivity places in `E`; then `v ∈ ker B`, so `φ v = 0`, a contradiction.
  by_contra hφ'
  obtain ⟨Φ, hΦ, hΦφ⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one hB hφ'
  obtain ⟨v, rfl⟩ := hE Φ
  have hv : v ∈ B.ker := LinearMap.mem_ker.2 <| ContinuousLinearMap.ext fun q ↦ by
    simpa using hΦ _ ⟨q, rfl⟩
  have h := hφ v hv
  simp only [LinearMap.flip_apply, topDualPairing_apply] at h
  simp [h] at hΦφ

end Bilinear

section Banach

variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- A Banach space is reflexive if its continuous dual is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_strongDual
    (hE : Surjective (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E))) :
    Surjective (inclusionInDoubleDual 𝕜 E) := by
  refine ContinuousLinearMap.surjective_of_norm_le_norm_comp
    (𝕜 := 𝕜) (F := StrongDual 𝕜 (StrongDual 𝕜 E))
    (inclusionInDoubleDual 𝕜 E) (K := 1) ?_
  intro Φ
  obtain ⟨f, rfl⟩ := hE Φ
  have hcomp : (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E) f).comp
      (inclusionInDoubleDual 𝕜 E) = f := by
    ext x
    rfl
  rw [hcomp]
  simp only [NNReal.coe_one, one_mul]
  exact le_of_eq ((inclusionInDoubleDualLi 𝕜 (E := StrongDual 𝕜 E)).norm_map f)

/-- A Banach space is reflexive exactly when its continuous dual is reflexive. -/
@[simp]
theorem surjective_inclusionInDoubleDual_strongDual_iff :
    Surjective (inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)) ↔
      Surjective (inclusionInDoubleDual 𝕜 E) :=
  ⟨surjective_inclusionInDoubleDual_of_strongDual,
    surjective_inclusionInDoubleDual_strongDual⟩

end Banach

end TauCeti

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Reflexivity is invariant under bounded linear equivalence, without completeness
assumptions on either space. -/
theorem surjective_inclusionInDoubleDual_iff (e : E ≃L[𝕜] F) :
    Surjective (inclusionInDoubleDual 𝕜 E) ↔
      Surjective (inclusionInDoubleDual 𝕜 F) := by
  let d := e.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)
  let dd := d.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)
  have h : dd ∘ inclusionInDoubleDual 𝕜 E = inclusionInDoubleDual 𝕜 F ∘ e := by
    ext x f
    simp [dd, d]
  rw [← Surjective.of_comp_iff' dd.bijective (inclusionInDoubleDual 𝕜 E), h,
    Surjective.of_comp_iff _ e.surjective]

end ContinuousLinearEquiv

namespace LinearIsometry

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A linear isometry `T` from a Banach space into the continuous dual of a reflexive space `Y` is
onto when the functionals `T x` separate the points of `Y`: a functional on `Y⋆` annihilating the
closed range of `T` is evaluation at some `y ∈ Y`, which must vanish. -/
theorem surjective_of_surjective_inclusionInDoubleDual (T : X →ₗᵢ[𝕜] StrongDual 𝕜 Y)
    (hY : Surjective (inclusionInDoubleDual 𝕜 Y)) (h : ∀ y, (∀ x, T x y = 0) → y = 0) :
    Surjective T := by
  let S := T.toLinearMap.range
  have hS : IsClosed (S : Set (StrongDual 𝕜 Y)) := T.isometry.isClosedEmbedding.isClosed_range
  intro Λ
  suffices Λ ∈ S.topologicalClosure by
    rw [hS.submodule_topologicalClosure_eq] at this
    exact this
  apply (S.mem_topologicalClosure_iff_forall_dual_eq_zero Λ).2
  intro Ψ hΨ
  obtain ⟨y, rfl⟩ := hY Ψ
  have hy : y = 0 := h y fun x ↦ by
    rw [← dual_def]
    exact hΨ (T x) (LinearMap.mem_range_self T.toLinearMap x)
  simp [hy]

end LinearIsometry

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Closed-range theorem for a bilinear form.** Let `B : E →L[𝕜] F⋆` have closed range, with
`E` a Banach space and `F` reflexive. Then every functional on `E` that vanishes on the kernel
of `B` is `B (·) q` for some `q ∈ F`. -/
theorem exists_flip_eq_of_isClosed_range [CompleteSpace E]
    (hF : Surjective (inclusionInDoubleDual 𝕜 F)) {B : E →L[𝕜] StrongDual 𝕜 F}
    (hB : IsClosed (B.range : Set (StrongDual 𝕜 F))) {ℓ : StrongDual 𝕜 E}
    (hℓ : ∀ v ∈ B.ker, ℓ v = 0) :
    ∃ q, B.flip q = ℓ := by
  have hmem : ℓ ∈ (ContinuousLinearMap.precomp 𝕜 B :
      StrongDual 𝕜 (StrongDual 𝕜 F) →L[𝕜] StrongDual 𝕜 E).range := by
    rw [B.range_precomp_eq_orthogonalBilin_ker hB, Submodule.mem_orthogonalBilin]
    exact fun v hv ↦ by simpa using hℓ v hv
  obtain ⟨ψ, rfl⟩ := hmem
  obtain ⟨q, rfl⟩ := hF ψ
  exact ⟨q, ContinuousLinearMap.ext fun v ↦ by simp⟩

/-- If `B : E →L[𝕜] F⋆` is surjective, `E` is a Banach space and `F` is reflexive, every
functional on `E` vanishing on `ker B` is `B (·) q` for some `q ∈ F`. -/
theorem exists_flip_eq_of_surjective [CompleteSpace E]
    (hF : Surjective (inclusionInDoubleDual 𝕜 F)) {B : E →L[𝕜] StrongDual 𝕜 F}
    (hB : Surjective B) {ℓ : StrongDual 𝕜 E} (hℓ : ∀ v ∈ B.ker, ℓ v = 0) :
    ∃ q, B.flip q = ℓ :=
  exists_flip_eq_of_isClosed_range hF
    (by rw [LinearMap.range_eq_top.2 hB, Submodule.top_coe]; exact isClosed_univ) hℓ

end ContinuousLinearMap
