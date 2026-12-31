/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Assoc
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Comm
public import TauCeti.Analysis.CStarAlgebra.MinTensor.ContinuousMap.Equiv
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Scalar
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Curry
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import TauCeti.Topology.ContinuousMap.CompactlySupported
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.CompactlySupported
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
  sums `Σᵢ ρᵢ • bᵢ` with compactly supported `ρᵢ`, after cutting `g` off outside a compact set
  (`ZeroAtInftyContinuousMap.exists_compactlySupported_norm_sub_le`);
* `TauCeti.MinTensorProduct.zeroAtInftyEquiv`: the star isomorphism, natural in `B`
  (`TauCeti.MinTensorProduct.zeroAtInftyEquiv_comp_map_right`) and in `X`, for precomposition with
  cocompact maps (`zeroAtInftyEquiv_comp_map_compNonUnitalStarAlgHom`) and for extension by zero
  along open embeddings (`zeroAtInftyEquiv_comp_map_extendZeroNonUnitalStarAlgHom`);
* `TauCeti.MinTensorProduct.zeroAtInftyProdCoeffEquiv`: for a topological space `Y`, composing
  with uncurrying `ZeroAtInftyContinuousMap.uncurryStarAlgEquiv` gives
  `C₀(X) ⊗min C₀(Y, B) ≅ C₀(X × Y, B)`, `f ⊗ g ↦ ((x, y) ↦ f x • g y)`, with coefficients in `B`.
  For `B = ℂ`, `zeroAtInftyProdCoeffEquiv X Y ℂ` is `C₀(X) ⊗min C₀(Y) ≅ C₀(X × Y)`,
  `f ⊗ g ↦ ((x, y) ↦ f x * g y)` (`simpa using zeroAtInftyProdCoeffEquiv_of_tmul_apply f g p`), the
  locally compact form of `TauCeti.MinTensorProduct.continuousMapProdEquiv`;
* `TauCeti.MinTensorProduct.zeroAtInftyLeftEquiv` and
  `TauCeti.MinTensorProduct.zeroAtInftyRightEquiv`: more generally, `C₀(X, -)` can be moved out of
  either factor, `C₀(X, A) ⊗min B ≅ C₀(X, A ⊗min B)` and `A ⊗min C₀(X, B) ≅ C₀(X, A ⊗min B)`. Both
  are natural in `A` and `B` (`zeroAtInftyLeftEquiv_comp_map`, `zeroAtInftyRightEquiv_comp_map`)
  and compatible with the associators (`zeroAtInftyLeftEquiv_assoc`,
  `zeroAtInftyLeftEquiv_zeroAtInftyRightEquiv_assoc`, `zeroAtInftyRightEquiv_assoc`).

This is the locally compact, nonunital form of `TauCeti.MinTensorProduct.continuousMapEquiv`.
The construction of `TauCeti.zeroAtInftySMulTensorHom` only needs `B` to be a topological star
algebra over `ℂ`, and its density only needs a normed one.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.9.4.4.
-/

public section

noncomputable section

open TensorProduct OnePoint
open scoped ZeroAtInfty CStarAlgebra

universe u v w

namespace TauCeti

section Construction

variable {X : Type u} [TopologicalSpace X] {B : Type v} [NonUnitalSemiring B] [Module ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B] [TopologicalSpace B]
  [IsTopologicalSemiring B] [ContinuousStar B] [ContinuousSMul ℂ B]

variable (X B) in
/-- The bilinear map `(f, b) ↦ (x ↦ f x • b)`. -/
def zeroAtInftySMulBilin : C₀(X, ℂ) →ₗ[ℂ] B →ₗ[ℂ] C₀(X, B) :=
  LinearMap.mk₂ ℂ ZeroAtInftyContinuousMap.smulConst
    (fun _ _ _ ↦ by ext; simp [add_smul]) (fun _ _ _ ↦ by ext; simp [mul_smul])
    (fun _ _ _ ↦ by ext; simp [smul_add])
    (fun c f b ↦ by ext x; simpa using smul_comm (f x) c b)

omit [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
  [ContinuousStar B] in
@[simp]
theorem zeroAtInftySMulBilin_apply (f : C₀(X, ℂ)) (b : B) :
    zeroAtInftySMulBilin X B f b = f.smulConst b :=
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
  {B : Type v} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B] [ContinuousStar B]

variable (X B) in
/-- **`C₀(X) ⊙ B` is dense in `C₀(X, B)`** for locally compact Hausdorff `X`. -/
theorem denseRange_zeroAtInftySMulTensorHom :
    DenseRange (zeroAtInftySMulTensorHom X B) := by
  refine Metric.denseRange_iff.2 fun g ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨h, hh⟩ := g.exists_compactlySupported_norm_sub_le hε3
  obtain ⟨s, ρ, hρc, hρ⟩ := CompactlySupportedContinuousMap.exists_partitionOfUnity_dist_lt h
    (S := Set.univ) dense_univ (K := Set.univ) (by simp) hε3
  let r (i : s) : C₀(X, ℂ) :=
    .ofClass (CompactlySupportedContinuousMap.realToRCLike ℂ ⟨ρ i, hρc i⟩)
  refine ⟨∑ i : s, r i ⊗ₜ (i.val.val : B), ?_⟩
  have happ (x : X) : zeroAtInftySMulTensorHom X B (∑ i : s, r i ⊗ₜ (i.val.val : B)) x =
      ∑ i : s, ρ i x • (i.val.val : B) := by
    simp [r]
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by positivity)).2 fun x ↦ ?_)
    (by linarith : 2 * (ε / 3) < ε)
  rw [ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.toBCF_apply, dist_comm,
    dist_eq_norm, happ]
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

/-- **Naturality in `X` for cocompact maps**: precomposition with a cocompact map `g : X → Y` on
the left factor acts on `C₀(-, B)` by precomposition with `g`. -/
theorem zeroAtInftyEquiv_comp_map_compNonUnitalStarAlgHom {Y : Type w} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space Y] (g : CocompactMap X Y) :
    (zeroAtInftyEquiv X B).toNonUnitalStarAlgHom.comp
        (map (ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom ℂ ℂ g) (.id ℂ B)) =
      (ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom ℂ B g).comp
        (zeroAtInftyEquiv Y B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun f b ↦ by ext; simp

/-- **Naturality in `X` for open embeddings**: extension by zero along an open embedding
`e : U → X` on the left factor acts on `C₀(-, B)` by extension by zero along `e`. -/
theorem zeroAtInftyEquiv_comp_map_extendZeroNonUnitalStarAlgHom {U : Type w} [TopologicalSpace U]
    [LocallyCompactSpace U] [T2Space U] {e : U → X} (he : Topology.IsOpenEmbedding e) :
    (zeroAtInftyEquiv X B).toNonUnitalStarAlgHom.comp
        (map (ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ ℂ he) (.id ℂ B)) =
      (ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom ℂ B he).comp
        (zeroAtInftyEquiv U B).toNonUnitalStarAlgHom := by
  refine starAlgHom_ext fun f b ↦ ?_
  ext x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨u, rfl⟩ := hx
    simp
  · simp [hx]

end Equiv

section Prod

variable (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] (Y : Type v)
  [TopologicalSpace Y] (B : Type w) [NonUnitalCStarAlgebra B]

/-- **`C₀(X) ⊗min C₀(Y, B) ≅ C₀(X × Y, B)`** with coefficients in `B`,
`f ⊗ g ↦ ((x, y) ↦ f x • g y)`. For `B = ℂ` it is `C₀(X) ⊗min C₀(Y) ≅ C₀(X × Y)`. -/
def zeroAtInftyProdCoeffEquiv : MinTensorProduct C₀(X, ℂ) C₀(Y, B) ≃⋆ₐ[ℂ] C₀(X × Y, B) :=
  (zeroAtInftyEquiv X C₀(Y, B)).trans (ZeroAtInftyContinuousMap.uncurryStarAlgEquiv ℂ X Y B)

variable {X Y B}

/-- Evaluating the product-coordinate equivalence is iterated evaluation after the
tensor-to-function equivalence. -/
theorem zeroAtInftyProdCoeffEquiv_apply (u : MinTensorProduct C₀(X, ℂ) C₀(Y, B)) (p : X × Y) :
    zeroAtInftyProdCoeffEquiv X Y B u p = zeroAtInftyEquiv X C₀(Y, B) u p.1 p.2 := by
  simp [zeroAtInftyProdCoeffEquiv]

/-- On the algebraic tensor product, `TauCeti.MinTensorProduct.zeroAtInftyProdCoeffEquiv` is
`TauCeti.zeroAtInftySMulTensorHom` followed by uncurrying. -/
@[simp]
theorem zeroAtInftyProdCoeffEquiv_of (y : C₀(X, ℂ) ⊗[ℂ] C₀(Y, B)) :
    zeroAtInftyProdCoeffEquiv X Y B (of (minCStarTensorNorm C₀(X, ℂ) C₀(Y, B)) y) =
      ZeroAtInftyContinuousMap.uncurry (zeroAtInftySMulTensorHom X C₀(Y, B) y) := by
  ext p
  simp [zeroAtInftyProdCoeffEquiv]

theorem zeroAtInftyProdCoeffEquiv_of_tmul_apply (f : C₀(X, ℂ)) (g : C₀(Y, B)) (p : X × Y) :
    zeroAtInftyProdCoeffEquiv X Y B (of (minCStarTensorNorm C₀(X, ℂ) C₀(Y, B)) (f ⊗ₜ g)) p =
      f p.1 • g p.2 := by
  simp

open ZeroAtInftyContinuousMap in
/-- Evaluation at a point in the first tensor factor restricts product coordinates
to the slice with that first coordinate. -/
theorem compNonUnitalStarAlgHom_prodMkRight_comp_zeroAtInftyProdCoeffEquiv (a : X) :
    (compNonUnitalStarAlgHom ℂ B (CocompactMap.prodMkRight a)).comp
        (zeroAtInftyProdCoeffEquiv X Y B).toNonUnitalStarAlgHom =
      (lidStarAlgEquiv C₀(Y, B)).toNonUnitalStarAlgHom.comp
        (map (evalNonUnitalStarAlgHom ℂ ℂ a) (.id ℂ C₀(Y, B))) := by
  apply CStarTensorProduct.starAlgHom_ext (N := minCStarTensorNorm C₀(X, ℂ) C₀(Y, B))
  intro f g
  ext y
  simp [lidStarAlgEquiv_apply]

open ZeroAtInftyContinuousMap in
/-- Evaluation at a point in the second scalar tensor factor restricts product coordinates
to the slice with that second coordinate. -/
theorem compNonUnitalStarAlgHom_prodMkLeft_comp_zeroAtInftyProdCoeffEquiv (b : Y) :
    (compNonUnitalStarAlgHom ℂ ℂ (CocompactMap.prodMkLeft b)).comp
        (zeroAtInftyProdCoeffEquiv X Y ℂ).toNonUnitalStarAlgHom =
      (ridStarAlgEquiv C₀(X, ℂ)).toNonUnitalStarAlgHom.comp
        (map (.id ℂ C₀(X, ℂ)) (evalNonUnitalStarAlgHom ℂ ℂ b)) := by
  apply CStarTensorProduct.starAlgHom_ext (N := minCStarTensorNorm C₀(X, ℂ) C₀(Y, ℂ))
  intro f g
  ext x
  simp [ridStarAlgEquiv_apply, mul_comm]

end Prod

section ProdAssoc

variable (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [T2Space X] [T2Space Y]

open ZeroAtInftyContinuousMap in
/-- The minimal tensor associator of two scalar function algebras and a coefficient-valued
function algebra is reindexing by `(X × Y) × Z ≃ₜ X × (Y × Z)` in product coordinates. -/
theorem zeroAtInftyProdCoeffEquiv_assoc (B : Type*) [NonUnitalCStarAlgebra B] :
    (congrLeftStarAlgEquiv ℂ B (Homeomorph.prodAssoc X Y Z)).toNonUnitalStarAlgHom.comp
      ((zeroAtInftyProdCoeffEquiv (X × Y) Z B).toNonUnitalStarAlgHom.comp
        (map (zeroAtInftyProdCoeffEquiv X Y ℂ).toNonUnitalStarAlgHom (.id ℂ C₀(Z, B)))) =
    (zeroAtInftyProdCoeffEquiv X (Y × Z) B).toNonUnitalStarAlgHom.comp
      ((map (.id ℂ C₀(X, ℂ)) (zeroAtInftyProdCoeffEquiv Y Z B).toNonUnitalStarAlgHom).comp
        (assoc C₀(X, ℂ) C₀(Y, ℂ) C₀(Z, B)).toNonUnitalStarAlgHom) := by
  apply CStarTensorProduct.starAlgHom_ext_threefold minCStarTensorNorm_tmul_le
  intro f g h
  ext ⟨x, y, z⟩
  simp [Homeomorph.prodAssoc, mul_smul]

end ProdAssoc

section Factor

variable (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- **Moving `C₀(X, -)` out of the left factor**, `C₀(X, A) ⊗min B ≅ C₀(X, A ⊗min B)`,
`f ⊗ b ↦ (x ↦ f x ⊗ b)`. -/
def zeroAtInftyLeftEquiv : MinTensorProduct C₀(X, A) B ≃⋆ₐ[ℂ] C₀(X, MinTensorProduct A B) :=
  (congr (zeroAtInftyEquiv X A).symm (.refl ℂ B)).trans
    ((assoc C₀(X, ℂ) A B).trans (zeroAtInftyEquiv X _))

/-- `TauCeti.MinTensorProduct.zeroAtInftyLeftEquiv` is the associator of `C₀(X) ⊗min A ⊗min B`, when
`C₀(X, A)` and `C₀(X, A ⊗min B)` are written as minimal tensor products with `C₀(X)`. -/
theorem zeroAtInftyLeftEquiv_comp_map_zeroAtInftyEquiv :
    (zeroAtInftyLeftEquiv X A B).toNonUnitalStarAlgHom.comp
        (map (zeroAtInftyEquiv X A).toNonUnitalStarAlgHom (.id ℂ B)) =
      (zeroAtInftyEquiv X (MinTensorProduct A B)).toNonUnitalStarAlgHom.comp
        (assoc C₀(X, ℂ) A B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun u b ↦ by simp [zeroAtInftyLeftEquiv]

variable {X A B}

@[simp]
theorem zeroAtInftyLeftEquiv_of_tmul_apply (f : C₀(X, A)) (b : B) (x : X) :
    zeroAtInftyLeftEquiv X A B (of (minCStarTensorNorm C₀(X, A) B) (f ⊗ₜ b)) x =
      of (minCStarTensorNorm A B) (f x ⊗ₜ b) := by
  obtain ⟨u, rfl⟩ := (zeroAtInftyEquiv X A).surjective f
  have h : (ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ _ x).comp
      ((zeroAtInftyEquiv X (MinTensorProduct A B)).toNonUnitalStarAlgHom.comp
        (assoc C₀(X, ℂ) A B).toNonUnitalStarAlgHom) =
      map ((ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom ℂ A x).comp
        (zeroAtInftyEquiv X A).toNonUnitalStarAlgHom) (.id ℂ B) :=
    starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun f a b ↦ by
      simp [← TensorProduct.smul_tmul']
  simpa [zeroAtInftyLeftEquiv] using DFunLike.congr_fun h (of _ (u ⊗ₜ b))

/-- Naturality of `TauCeti.MinTensorProduct.zeroAtInftyLeftEquiv` in `A` and `B`. -/
theorem zeroAtInftyLeftEquiv_comp_map {A' B' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') :
    (zeroAtInftyLeftEquiv X A' B').toNonUnitalStarAlgHom.comp
        (map (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X φ (map_continuous φ)) ψ) =
      (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X (map φ ψ)
        (map_continuous (map φ ψ))).comp (zeroAtInftyLeftEquiv X A B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun f b ↦ by ext x; simp

variable (X A B) in
/-- **Moving `C₀(X, -)` out of the right factor**, `A ⊗min C₀(X, B) ≅ C₀(X, A ⊗min B)`,
`a ⊗ f ↦ (x ↦ a ⊗ f x)`. -/
def zeroAtInftyRightEquiv : MinTensorProduct A C₀(X, B) ≃⋆ₐ[ℂ] C₀(X, MinTensorProduct A B) :=
  (comm minCStarTensorNorm_comm).trans ((zeroAtInftyLeftEquiv X B A).trans
    (.ofNonUnitalStarAlgHom
      (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X
        (commHom (minCStarTensorNorm_comm (A := B) (B := A))) (map_continuous _))
      (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X
        (commHom (minCStarTensorNorm_comm (A := A) (B := B))) (map_continuous _))
      (by rw [← ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_comp]; simp)
      (by rw [← ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom_comp]; simp)))

@[simp]
theorem zeroAtInftyRightEquiv_of_tmul_apply (a : A) (f : C₀(X, B)) (x : X) :
    zeroAtInftyRightEquiv X A B (of (minCStarTensorNorm A C₀(X, B)) (a ⊗ₜ f)) x =
      of (minCStarTensorNorm A B) (a ⊗ₜ f x) := by
  simp [zeroAtInftyRightEquiv]

/-- Naturality of `TauCeti.MinTensorProduct.zeroAtInftyRightEquiv` in `A` and `B`. -/
theorem zeroAtInftyRightEquiv_comp_map {A' B' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A') (ψ : B →⋆ₙₐ[ℂ] B') :
    (zeroAtInftyRightEquiv X A' B').toNonUnitalStarAlgHom.comp
        (map φ (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X ψ (map_continuous ψ))) =
      (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X (map φ ψ)
        (map_continuous (map φ ψ))).comp (zeroAtInftyRightEquiv X A B).toNonUnitalStarAlgHom :=
  starAlgHom_ext fun a f ↦ by ext x; simp

variable (X A B) (C : Type*) [NonUnitalCStarAlgebra C]

/-- Moving `C₀(X, -)` out of the first factor of `C₀(X, A) ⊗min B ⊗min C` is compatible with the
associators. -/
theorem zeroAtInftyLeftEquiv_assoc :
    (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X
        (assoc A B C).toNonUnitalStarAlgHom (map_continuous _)).comp
        ((zeroAtInftyLeftEquiv X _ C).toNonUnitalStarAlgHom.comp
          (map (zeroAtInftyLeftEquiv X A B).toNonUnitalStarAlgHom (.id ℂ C))) =
      (zeroAtInftyLeftEquiv X A _).toNonUnitalStarAlgHom.comp
        (assoc C₀(X, A) B C).toNonUnitalStarAlgHom :=
  starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun f b c ↦ by ext x; simp

/-- Moving `C₀(X, -)` out of the middle factor of `A ⊗min C₀(X, B) ⊗min C` is compatible with the
associators. -/
theorem zeroAtInftyLeftEquiv_zeroAtInftyRightEquiv_assoc :
    (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X
        (assoc A B C).toNonUnitalStarAlgHom (map_continuous _)).comp
        ((zeroAtInftyLeftEquiv X _ C).toNonUnitalStarAlgHom.comp
          (map (zeroAtInftyRightEquiv X A B).toNonUnitalStarAlgHom (.id ℂ C))) =
      ((zeroAtInftyRightEquiv X A _).toNonUnitalStarAlgHom.comp
        (map (.id ℂ A) (zeroAtInftyLeftEquiv X B C).toNonUnitalStarAlgHom)).comp
        (assoc A C₀(X, B) C).toNonUnitalStarAlgHom :=
  starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun a f c ↦ by ext x; simp

/-- Moving `C₀(X, -)` out of the last factor of `A ⊗min B ⊗min C₀(X, C)` is compatible with the
associators. -/
theorem zeroAtInftyRightEquiv_assoc :
    (ZeroAtInftyContinuousMap.compLeftNonUnitalStarAlgHom X
        (assoc A B C).toNonUnitalStarAlgHom (map_continuous _)).comp
        (zeroAtInftyRightEquiv X _ C).toNonUnitalStarAlgHom =
      ((zeroAtInftyRightEquiv X A _).toNonUnitalStarAlgHom.comp
        (map (.id ℂ A) (zeroAtInftyRightEquiv X B C).toNonUnitalStarAlgHom)).comp
        (assoc A B C₀(X, C)).toNonUnitalStarAlgHom :=
  starAlgHom_ext_threefold minCStarTensorNorm_tmul_le fun a b f ↦ by ext x; simp

end Factor

end MinTensorProduct

end TauCeti

namespace ZeroAtInftyContinuousMap

variable (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

open TauCeti.CStarTensorProduct TauCeti.MinTensorProduct in
/-- The diagonal restriction acts as multiplication on elementary tensors. -/
theorem diagonalRestriction_zeroAtInftyProdCoeffEquiv_of_tmul (f g : C₀(X, ℂ)) :
    diagonalRestriction ℂ ℂ X
      (zeroAtInftyProdCoeffEquiv X X ℂ
        (of (TauCeti.minCStarTensorNorm C₀(X, ℂ) C₀(X, ℂ)) (f ⊗ₜ[ℂ] g))) =
      f * g := by
  ext x
  simp

end ZeroAtInftyContinuousMap
