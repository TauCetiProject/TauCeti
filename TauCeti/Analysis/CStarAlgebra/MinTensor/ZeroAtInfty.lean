/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.Equiv
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import Mathlib.Analysis.RCLike.ContinuousMap
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.OnePoint
import TauCeti.Topology.PartitionOfUnity.Approximation

/-!
# `C₀(X) ⊗min B ≅ C₀(X, B)`

Let `X` be a locally compact Hausdorff space and `B` a C*-algebra, not necessarily unital. The
star homomorphism `TauCeti.zeroAtInftySMulTensorHom X B : C₀(X, ℂ) ⊗[ℂ] B → C₀(X, B)`,
`f ⊗ b ↦ (x ↦ f x • b)`, is isometric for the minimal norm and has dense range, so it extends to a
star isomorphism `C₀(X, ℂ) ⊗min B ≃⋆ₐ[ℂ] C₀(X, B)`:

* `TauCeti.minTensorNorm_eq_norm_zeroAtInftySMulTensorHom`: the minimal norm on `C₀(X) ⊙ B` is the
  supremum norm of `C₀(X, B)`. Both sides are computed after the injective star homomorphisms
  `C₀(X, ℂ) → C(OnePoint X, ℂ)` and `B → Unitization ℂ B`, where the compact unital case
  `TauCeti.minTensorNorm_eq_norm_continuousMapSMulTensorHom` applies;
* `TauCeti.denseRange_zeroAtInftySMulTensorHom`: every `g : C₀(X, B)` is a uniform limit of finite
  sums `Σᵢ ρᵢ • bᵢ` with compactly supported `ρᵢ`, after cutting `g` off outside a compact set;
* `TauCeti.MinTensorProduct.zeroAtInftyEquiv`: the star isomorphism, natural in `B`
  (`TauCeti.MinTensorProduct.zeroAtInftyEquiv_comp_map_right`).

This is the locally compact, nonunital form of `TauCeti.MinTensorProduct.continuousMapEquiv`
(CStarAlgebras §5.1, the comparisons `C₀(X) ⊗min B` used by the cone and suspension tensor
comparisons of §5.5).

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.9.4.4.
-/

public section

noncomputable section

open TensorProduct Filter Topology OnePoint
open scoped ZeroAtInfty CompactlySupported CStarAlgebra

universe u v w

namespace TauCeti

section Construction

variable {X : Type u} [TopologicalSpace X] {B : Type v} [NonUnitalCStarAlgebra B]

/-- The function `x ↦ f x • b` in `C₀(X, B)`, for `f : C₀(X, ℂ)` and `b : B`. -/
def zeroAtInftySMulConst (f : C₀(X, ℂ)) (b : B) : C₀(X, B) where
  toFun x := f x • b
  continuous_toFun := f.continuous.smul continuous_const
  zero_at_infty' := by
    simpa using (f.zero_at_infty'.smul_const b : Tendsto (fun x ↦ f x • b) _ (𝓝 ((0 : ℂ) • b)))

@[simp]
theorem zeroAtInftySMulConst_apply (f : C₀(X, ℂ)) (b : B) (x : X) :
    zeroAtInftySMulConst f b x = f x • b :=
  (rfl)

variable (X B) in
/-- The bilinear map `(f, b) ↦ (x ↦ f x • b)`. -/
def zeroAtInftySMulBilin : C₀(X, ℂ) →ₗ[ℂ] B →ₗ[ℂ] C₀(X, B) :=
  LinearMap.mk₂ ℂ zeroAtInftySMulConst
    (fun _ _ _ ↦ by ext; simp [add_smul]) (fun _ _ _ ↦ by ext; simp [mul_smul])
    (fun _ _ _ ↦ by ext; simp [smul_add])
    (fun c f b ↦ by
      ext x
      exact smul_comm (f x) c b)

@[simp]
theorem zeroAtInftySMulBilin_apply (f : C₀(X, ℂ)) (b : B) :
    zeroAtInftySMulBilin X B f b = zeroAtInftySMulConst f b :=
  (rfl)

variable (X B) in
/-- The star homomorphism `C₀(X, ℂ) ⊗[ℂ] B → C₀(X, B)`, `f ⊗ b ↦ (x ↦ f x • b)`. -/
def zeroAtInftySMulTensorHom : C₀(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] C₀(X, B) where
  toFun := TensorProduct.lift (zeroAtInftySMulBilin X B)
  map_smul' := map_smul _
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' y z := by
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
    | tmul f b =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
      | tmul g c =>
        ext x
        simp [Algebra.TensorProduct.tmul_mul_tmul, smul_mul_smul_comm]
  map_star' y := by
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => simp only [star_add, map_add, h₁, h₂]
    | tmul f b =>
      ext x
      simp [TensorProduct.star_tmul, star_smul]

@[simp]
theorem zeroAtInftySMulTensorHom_tmul_apply (f : C₀(X, ℂ)) (b : B) (x : X) :
    zeroAtInftySMulTensorHom X B (f ⊗ₜ b) x = f x • b := by
  simp [zeroAtInftySMulTensorHom]

end Construction

section Norm

variable {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {B : Type v} [NonUnitalCStarAlgebra B]

/-- Extension by zero at `∞` followed by `B → Unitization ℂ B`. -/
private def toOnePointUnitization (g : C₀(X, B)) : C(OnePoint X, Unitization ℂ B) :=
  (⟨((↑) : B → Unitization ℂ B), Unitization.continuous_inr⟩ :
    C(B, Unitization ℂ B)).comp g.toOnePoint

omit [LocallyCompactSpace X] in
private theorem norm_toOnePointUnitization (g : C₀(X, B)) :
    ‖toOnePointUnitization g‖ = ‖g‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toOnePoint]
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ ?_)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ ?_)
  · simpa [toOnePointUnitization, Unitization.norm_inr] using g.toOnePoint.norm_coe_le_norm x
  · simpa [toOnePointUnitization, Unitization.norm_inr] using
      (toOnePointUnitization g).norm_coe_le_norm x

omit [LocallyCompactSpace X] in
private theorem continuousMapSMulTensorHom_map (y : C₀(X, ℂ) ⊗[ℂ] B) :
    continuousMapSMulTensorHom (OnePoint X) (Unitization ℂ B)
        (Algebra.TensorProduct.mapNonUnitalStarAlgHom
          (ZeroAtInftyContinuousMap.toOnePointNonUnitalStarAlgHom X ℂ ℂ)
          (Unitization.inrNonUnitalStarAlgHom ℂ B) y) =
      toOnePointUnitization (zeroAtInftySMulTensorHom X B y) := by
  induction y using TensorProduct.inductionOn with
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add]
    refine ContinuousMap.ext fun x ↦ ?_
    simp [toOnePointUnitization]
  | tmul f b =>
    refine ContinuousMap.ext fun x ↦ ?_
    induction x using OnePoint.rec <;>
      simp [toOnePointUnitization, Algebra.TensorProduct.mapNonUnitalStarAlgHom_tmul,
        continuousMapSMulTensorHom_tmul_apply]

variable (X B) in
/-- **The minimal norm on `C₀(X) ⊙ B` is the supremum norm** of `C₀(X, B)`. -/
theorem minTensorNorm_eq_norm_zeroAtInftySMulTensorHom (y : C₀(X, ℂ) ⊗[ℂ] B) :
    minTensorNorm C₀(X, ℂ) B y = ‖zeroAtInftySMulTensorHom X B y‖ := by
  rw [← minTensorNorm_mapNonUnitalStarAlgHom
      (φ := ZeroAtInftyContinuousMap.toOnePointNonUnitalStarAlgHom X ℂ ℂ)
      (ψ := Unitization.inrNonUnitalStarAlgHom ℂ B)
      ZeroAtInftyContinuousMap.toOnePoint_injective Unitization.inr_injective y,
    minTensorNorm_eq_norm_continuousMapSMulTensorHom, continuousMapSMulTensorHom_map,
    norm_toOnePointUnitization]

variable (X B) in
/-- `f ⊗ b ↦ (x ↦ f x • b)` is injective on `C₀(X, ℂ) ⊗[ℂ] B`. -/
theorem zeroAtInftySMulTensorHom_injective :
    Function.Injective (zeroAtInftySMulTensorHom X B) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  rw [← minTensorNorm_eq_zero_iff, minTensorNorm_eq_norm_zeroAtInftySMulTensorHom, hy, norm_zero]

end Norm

section Density

variable {X : Type u} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {B : Type v} [NonUnitalCStarAlgebra B]

/-- A compactly supported real function as an element of `C₀(X, ℂ)`. -/
private def realToZeroAtInfty (ρ : C(X, ℝ)) (hρ : HasCompactSupport ρ) : C₀(X, ℂ) where
  toContinuousMap := ContinuousMap.realToRCLike ℂ ρ
  zero_at_infty' := (hρ.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).is_zero_at_infty

/-- Every `g : C₀(X, B)` is within `ε` of a compactly supported function. -/
private theorem exists_compactlySupported_dist_le (g : C₀(X, B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : C_c(X, B), ∀ x, ‖h x - g x‖ ≤ ε := by
  obtain ⟨K, hK, hKg⟩ := mem_cocompact.1 <|
    g.zero_at_infty'.eventually (Metric.ball_mem_nhds (0 : B) hε)
  obtain ⟨φ, hφK, -, hφc, hφ01⟩ := exists_continuous_one_zero_of_isCompact hK
    isClosed_empty (Set.disjoint_empty K)
  refine ⟨⟨⟨fun x ↦ φ x • g x, φ.continuous.smul g.continuous⟩, hφc.smul_right⟩, fun x ↦ ?_⟩
  change ‖φ x • g x - g x‖ ≤ ε
  by_cases hx : x ∈ K
  · simp [hφK hx, hε.le]
  · have hgx : ‖g x‖ < ε := by simpa using hKg hx
    rw [show φ x • g x - g x = (φ x - 1) • g x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hφ01 x).2)]
    nlinarith [norm_nonneg (g x), (hφ01 x).1, (hφ01 x).2]

variable (X B) in
/-- **`C₀(X) ⊙ B` is dense in `C₀(X, B)`** for locally compact Hausdorff `X`. -/
theorem denseRange_zeroAtInftySMulTensorHom :
    DenseRange (zeroAtInftySMulTensorHom X B) := by
  refine Metric.denseRange_iff.2 fun g ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨h, hh⟩ := exists_compactlySupported_dist_le g hε3
  obtain ⟨s, ρ, hρc, hρ⟩ := CompactlySupportedContinuousMap.exists_partitionOfUnity_dist_lt h
    (S := Set.univ) dense_univ (K := Set.univ) (by simp) hε3
  refine ⟨∑ i : s, realToZeroAtInfty (ρ i) (hρc i) ⊗ₜ (i.val.val : B), ?_⟩
  have happ (x : X) : zeroAtInftySMulTensorHom X B
      (∑ i : s, realToZeroAtInfty (ρ i) (hρc i) ⊗ₜ (i.val.val : B)) x =
        ∑ i : s, ρ i x • (i.val.val : B) := by
    refine (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom_apply ℂ B x _).symm.trans ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom_apply, zeroAtInftySMulTensorHom_tmul_apply]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 fun x ↦ ?_)
    (by linarith : 2 * (ε / 3) < ε)
  change dist (g x) (zeroAtInftySMulTensorHom X B _ x) ≤ _
  rw [dist_comm, dist_eq_norm, happ]
  have h₁ := ρ.norm_sub_sum_smul_le h (fun i ↦ i.val.val) hε3.le
    (fun i x hx ↦ by simpa [dist_eq_norm] using (hρ i x hx).2.le) x
  calc ‖∑ i : s, ρ i x • (i.val.val : B) - g x‖
      ≤ ‖∑ i : s, ρ i x • (i.val.val : B) - h x‖ + ‖h x - g x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 3 + ε / 3 := by
        gcongr
        · rwa [norm_sub_rev]
        · exact hh x
    _ = 2 * (ε / 3) := by ring

end Density

namespace MinTensorProduct

open CStarTensorProduct

section Equiv

variable (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] (B : Type v)
  [NonUnitalCStarAlgebra B]

/-- **`C₀(X) ⊗min B ≅ C₀(X, B)`** for locally compact Hausdorff `X` and a C*-algebra `B`: the
extension of `f ⊗ b ↦ (x ↦ f x • b)`. -/
def zeroAtInftyEquiv : MinTensorProduct C₀(X, ℂ) B ≃⋆ₐ[ℂ] C₀(X, B) :=
  let f := zeroAtInftySMulTensorHom X B
  have hn : ∀ y, ‖f y‖ = minCStarTensorNorm C₀(X, ℂ) B y := fun y ↦ by
    rw [minCStarTensorNorm_apply, minTensorNorm_eq_norm_zeroAtInftySMulTensorHom]
  .ofBijective (extend f fun y ↦ (hn y).le)
    ⟨extend_injective f hn,
      extend_surjective f _ (denseRange_zeroAtInftySMulTensorHom X B)⟩

variable {X B}

/-- On the algebraic tensor product, `TauCeti.MinTensorProduct.zeroAtInftyEquiv` is
`TauCeti.zeroAtInftySMulTensorHom`. -/
@[simp]
theorem zeroAtInftyEquiv_of (y : C₀(X, ℂ) ⊗[ℂ] B) :
    zeroAtInftyEquiv X B (of (minCStarTensorNorm C₀(X, ℂ) B) y) =
      zeroAtInftySMulTensorHom X B y :=
  extend_of (zeroAtInftySMulTensorHom X B) _ y

theorem zeroAtInftyEquiv_of_tmul_apply (f : C₀(X, ℂ)) (b : B) (x : X) :
    zeroAtInftyEquiv X B (of (minCStarTensorNorm C₀(X, ℂ) B) (f ⊗ₜ b)) x = f x • b := by
  rw [zeroAtInftyEquiv_of, zeroAtInftySMulTensorHom_tmul_apply]

/-- **Naturality in `B`**: a star homomorphism on the right factor acts on `C₀(X, B)` by
composition. -/
theorem zeroAtInftyEquiv_comp_map_right {B' : Type w} [NonUnitalCStarAlgebra B']
    (ψ : B →⋆ₙₐ[ℂ] B') :
    (zeroAtInftyEquiv X B').toNonUnitalStarAlgHom.comp (map (.id ℂ C₀(X, ℂ)) ψ) =
      (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X ψ (map_continuous ψ)).comp
        (zeroAtInftyEquiv X B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun f b ↦ by ext; simp [map_smul]

/-- Pointwise form of `TauCeti.MinTensorProduct.zeroAtInftyEquiv_comp_map_right`. -/
theorem zeroAtInftyEquiv_map_right {B' : Type w} [NonUnitalCStarAlgebra B'] (ψ : B →⋆ₙₐ[ℂ] B')
    (u : MinTensorProduct C₀(X, ℂ) B) (x : X) :
    zeroAtInftyEquiv X B' (map (.id ℂ C₀(X, ℂ)) ψ u) x = ψ (zeroAtInftyEquiv X B u x) :=
  by simpa using DFunLike.congr_fun (DFunLike.congr_fun (zeroAtInftyEquiv_comp_map_right ψ) u) x

end Equiv

end MinTensorProduct

end TauCeti
