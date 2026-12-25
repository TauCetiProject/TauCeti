/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Points acting by scalars on slope spaces

Let `G` be an affine group over a commutative ring `E`, let `L` be a field over `E` with an
`E`-algebra endomorphism `σ`, let `b ∈ G(L)`, and suppose that `L ⊗[E] H`, for the regular
representation `H` of `G`, is the sum of the slope spaces of `b ∘ (σ ⊗ id)` for some family of
slopes. Let `B` be a commutative `E`-algebra with an endomorphism `τ` and a homomorphism
`φ : L → B` which intertwines `σ` and `τ`. The `σ`-centralizer of `b` with values in `B` is the
group of the points `g ∈ G(B)` with `b τ(g) = g b`.

This file is about the points `p ∈ G(B)` which act on the image of each slope space of `L ⊗[E] H` by
a scalar. Such a point is in the `σ`-centralizer of `b` if `τ` fixes the scalars, since
`b ∘ (σ ⊗ id)` preserves the slope spaces. It commutes with the whole `σ`-centralizer of `b` if `B`
is free over `L` on a basis fixed by `τ`: contraction with a coordinate of this basis turns the
action of an element of the `σ`-centralizer into a linear endomorphism of `L ⊗[E] H` that commutes
with `b ∘ (σ ⊗ id)`, and hence preserves the slope spaces.

The Newton morphism of `b`, and the cocharacters which are multiples of it, give such points.

## Main results

* `TauCeti.Comodule.mul_mapValue_eq_mul_of_endOfPoint_slopeSpace`: a point acting by scalars fixed
  by `τ` is in the `σ`-centralizer of `b`.
* `TauCeti.Comodule.commute_of_endOfPoint_slopeSpace`: a point acting by scalars commutes with the
  `σ`-centralizer of `b`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
-/

public section

open Module WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

section Ext

variable {E L H B κ : Type*} [CommSemiring E] [CommSemiring L] [Algebra E L] [Semiring H]
  [Bialgebra E H] [CommSemiring B] [Algebra E B]

/-- Let the submodules `W i` span `L ⊗[E] H`. A point of `G` with values in `B` is determined by its
action on the images in `B ⊗[E] H` of the elements of the `W i`. -/
theorem eq_of_endOfPoint_rTensor_eq (φ : L →ₐ[E] B) {W : κ → Submodule L (L ⊗[E] H)}
    (hW : ⨆ i, W i = ⊤) {g g' : WithConv (H →ₐ[E] B)}
    (h : ∀ i, ∀ x ∈ W i, endOfPoint H g.ofConv (φ.toLinearMap.rTensor H x) =
      endOfPoint H g'.ofConv (φ.toLinearMap.rTensor H x)) : g = g' := by
  have key (x : L ⊗[E] H) : endOfPoint H g.ofConv (φ.toLinearMap.rTensor H x) =
      endOfPoint H g'.ofConv (φ.toLinearMap.rTensor H x) := by
    induction (hW ▸ Submodule.mem_top : x ∈ ⨆ i, W i) using Submodule.iSup_induction' with
    | zero => simp only [map_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mem i x hx => exact h i x hx
  refine ofConv_injective <| endOfPoint_regular_injective <|
    (TensorProduct.AlgebraTensorModule.ext fun a x ↦ ?_)
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul]
  simpa using congrArg (a • ·) (key (1 ⊗ₜ x))

end Ext

section Basis

variable {E L B V ι : Type*} [CommSemiring E] [CommSemiring L] [Algebra E L] [CommSemiring B]
  [Algebra E B] [Algebra L B] [AddCommMonoid V] [Module E V]

/-- The coordinates for a basis of `B` over `L` fixed by a semilinear map `τ` intertwine `τ` and
`σ`. -/
private theorem coord_apply_of_forall_apply_eq {σ : L →ₐ[E] L} {τ : B →ₐ[E] B} (e : Basis ι L B)
    (he : ∀ j, τ (e j) = e j) (hτ : ∀ a, τ (algebraMap L B a) = algebraMap L B (σ a)) (j : ι)
    (x : B) : e.coord j (τ x) = σ (e.coord j x) := by
  classical
  have h : τ x = ∑ i ∈ (e.repr x).support, σ (e.repr x i) • e i := by
    conv_lhs => rw [← e.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    simp [Algebra.smul_def, hτ, he]
  rw [h]
  simp +contextual [Finsupp.single_apply]

/-- An element of `B ⊗[E] V` whose coordinates in `L ⊗[E] V` for a basis of `B` over `L` are in a
submodule `W` is a combination of images of elements of `W`. -/
private theorem mem_span_rTensor_of_forall_coord_mem [IsScalarTower E L B] (e : Basis ι L B)
    {W : Submodule L (L ⊗[E] V)} {y : B ⊗[E] V}
    (hy : ∀ j, TensorProduct.AlgebraTensorModule.rTensor E V (e.coord j) y ∈ W) :
    y ∈ Submodule.span B ((IsScalarTower.toAlgHom E L B).toLinearMap.rTensor V '' W) := by
  classical
  let κ := TensorProduct.AlgebraTensorModule.cancelBaseChange E L B B V
  have hκ (a : B) (z : L ⊗[E] V) :
      κ (a ⊗ₜ z) = a • (IsScalarTower.toAlgHom E L B).toLinearMap.rTensor V z :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor a z
  have hcoord (j k : ι) (z : L ⊗[E] V) :
      TensorProduct.AlgebraTensorModule.rTensor E V (e.coord j) (κ (e k ⊗ₜ z)) =
        e.repr (e k) j • z := by
    rw [hκ]
    induction z with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul l v => simp [TensorProduct.smul_tmul', mul_comm, ← Algebra.smul_def]
  -- Write `y` as `∑ j, e j ⊗ n j`. Then `n j` is the `j`-th coordinate of `y`.
  obtain ⟨n, hn⟩ := TensorProduct.eq_repr_basis_left e (κ.symm y)
  rw [LinearEquiv.eq_symm_apply, map_finsuppSum] at hn
  have hnj (j : ι) : n j = TensorProduct.AlgebraTensorModule.rTensor E V (e.coord j) y := by
    simp [← hn, map_finsuppSum, hcoord, Finsupp.single_apply, ite_smul]
  rw [← hn]
  refine sum_mem fun j _ ↦ ?_
  simp only [hκ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n j, hnj j ▸ hy j, rfl⟩)

end Basis

section SlopeSpace

variable {E L H B κ : Type*} [CommSemiring E] [Field L] [Algebra E L] [Semiring H]
  [Bialgebra E H] [CommSemiring B] [Algebra E B] {σ : L →ₐ[E] L} {τ : B →ₐ[E] B}
  {b : WithConv (H →ₐ[E] L)} {π : L} {s : κ → ℚ} {c : κ → B} {p : WithConv (H →ₐ[E] B)}

/-- **A point acting on the slope spaces by scalars fixed by `τ` is in the `σ`-centralizer.** Let
`φ : L → B` intertwine `σ` and `τ`, let `σ` fix `π`, and let the slope spaces of `b ∘ (σ ⊗ id)` on
`L ⊗[E] H` for the slopes `s i` span. If `p ∈ G(B)` acts on the image of the slope space of slope
`s i` by a scalar `c i` fixed by `τ`, then `b τ(p) = p b`. -/
theorem mul_mapValue_eq_mul_of_endOfPoint_slopeSpace (φ : L →ₐ[E] B) (hφ : τ.comp φ = φ.comp σ)
    (hσπ : σ π = π) (hs : ⨆ i, (semilinearEndOfPoint H σ b).slopeSpace π (s i) = ⊤)
    (hp : ∀ i, ∀ x ∈ (semilinearEndOfPoint H σ b).slopeSpace π (s i),
      endOfPoint H p.ofConv (φ.toLinearMap.rTensor H x) = c i • φ.toLinearMap.rTensor H x)
    (hc : ∀ i, τ (c i) = c i) :
    AlgHom.mapValue φ b * AlgHom.mapValue τ p = p * AlgHom.mapValue φ b := by
  refine eq_of_endOfPoint_rTensor_eq (φ.comp σ) hs fun i x hx ↦ ?_
  -- The action of a point `g` on `(φ ∘ σ ⊗ id) x` is its semilinear action on `(φ ⊗ id) x`.
  have key (g : WithConv (H →ₐ[E] B)) :
      endOfPoint H g.ofConv ((φ.comp σ).toLinearMap.rTensor H x) =
        semilinearEndOfPoint H τ g (φ.toLinearMap.rTensor H x) := by
    rw [semilinearEndOfPoint_apply, ← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap, hφ]
  rw [key, key, semilinearEndOfPoint_convMul_mapValue, semilinearEndOfPoint_convMul, hp i x hx,
    LinearMap.map_smulₛₗ, ← rTensor_semilinearEndOfPoint φ hφ, AlgHom.coe_toRingHom, hc]
  exact (hp i _ (LinearMap.apply_mem_slopeSpace hσπ hx)).symm

/-- **A point acting on the slope spaces by scalars commutes with the `σ`-centralizer.** Let `B` be
an `L`-algebra which is free over `L` on a basis fixed by `τ`, and let the slope spaces of
`b ∘ (σ ⊗ id)` on `L ⊗[E] H` for the slopes `s i` span. If `p ∈ G(B)` acts on the image of each of
them by a scalar, then it commutes with every `g ∈ G(B)` such that `b τ(g) = g b`. -/
theorem commute_of_endOfPoint_slopeSpace [Algebra L B] [IsScalarTower E L B] {ι : Type*}
    (e : Basis ι L B) (he : ∀ j, τ (e j) = e j)
    (hτ : ∀ a, τ (algebraMap L B a) = algebraMap L B (σ a))
    (hs : ⨆ i, (semilinearEndOfPoint H σ b).slopeSpace π (s i) = ⊤)
    (hp : ∀ i, ∀ x ∈ (semilinearEndOfPoint H σ b).slopeSpace π (s i),
      endOfPoint H p.ofConv ((IsScalarTower.toAlgHom E L B).toLinearMap.rTensor H x) =
        c i • (IsScalarTower.toAlgHom E L B).toLinearMap.rTensor H x)
    {g : WithConv (H →ₐ[E] B)}
    (hg : AlgHom.mapValue (IsScalarTower.toAlgHom E L B) b * AlgHom.mapValue τ g =
      g * AlgHom.mapValue (IsScalarTower.toAlgHom E L B) b) :
    Commute p g := by
  let φ := IsScalarTower.toAlgHom E L B
  have hgΦ (y : B ⊗[E] H) : endOfPoint H g.ofConv
      (semilinearEndOfPoint H τ (AlgHom.mapValue φ b) y) =
        semilinearEndOfPoint H τ (AlgHom.mapValue φ b) (endOfPoint H g.ofConv y) := by
    rw [← semilinearEndOfPoint_convMul, ← hg, semilinearEndOfPoint_convMul_mapValue]
  -- The contraction of the action of `g` with the `j`-th coordinate, as a linear endomorphism of
  -- `L ⊗[E] H`. It commutes with `b ∘ (σ ⊗ id)`.
  let T (j : ι) : L ⊗[E] H →ₗ[L] L ⊗[E] H :=
    TensorProduct.AlgebraTensorModule.rTensor E H (e.coord j) ∘ₗ
      (endOfPoint H g.ofConv).restrictScalars L ∘ₗ
        TensorProduct.AlgebraTensorModule.rTensor E H (Algebra.linearMap L B)
  -- As `E`-linear maps, `Algebra.linearMap L B` and `φ` are both the structure map of `B`.
  have hT (j : ι) (x : L ⊗[E] H) : T j x = TensorProduct.AlgebraTensorModule.rTensor E H (e.coord j)
      (endOfPoint H g.ofConv (φ.toLinearMap.rTensor H x)) := rfl
  have hTΦ (j : ι) (x : L ⊗[E] H) :
      T j (semilinearEndOfPoint H σ b x) = semilinearEndOfPoint H σ b (T j x) := by
    rw [hT, hT, rTensor_semilinearEndOfPoint φ (AlgHom.ext hτ), hgΦ,
      algebraTensorModule_rTensor_semilinearEndOfPoint _ (coord_apply_of_forall_apply_eq e he hτ j)]
  refine eq_of_endOfPoint_rTensor_eq φ hs fun i x hx ↦ ?_
  -- So `g` maps the image of a slope space to combinations of elements of this image, on which `p`
  -- acts by the same scalar.
  have hspan := mem_span_rTensor_of_forall_coord_mem e
    (y := endOfPoint H g.ofConv (φ.toLinearMap.rTensor H x))
    fun j ↦ hT j x ▸ LinearMap.map_mem_slopeSpace (T j) (hTΦ j) hx
  have hscalar : Submodule.span B (φ.toLinearMap.rTensor H ''
      (semilinearEndOfPoint H σ b).slopeSpace π (s i)) ≤
        LinearMap.eqLocus (endOfPoint H p.ofConv) (c i • LinearMap.id) :=
    Submodule.span_le.2 fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hp i x hx
  rw [endOfPoint_convMul, endOfPoint_convMul, LinearMap.comp_apply, LinearMap.comp_apply,
    hp i x hx, map_smul]
  exact hscalar hspan

end SlopeSpace

end TauCeti.Comodule
