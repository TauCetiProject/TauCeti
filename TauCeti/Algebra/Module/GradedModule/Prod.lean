/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.Graded.Prod
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.GradedMulAction

import TauCeti.Algebra.DirectSum.Internal

/-!
# Products of internally graded modules

The product of two internally graded modules has the componentwise grading. This supplies
the grading on finite biproducts and mapping cones of curved differential graded modules.
Its pieces are the containment product grading `TauCeti.Graded.prod` of the two families of pieces
(`TauCeti.InternalGrading.prod_piece_eq`), so the degrees of the projections, the inclusions and
products of maps (`LinearMap.isHomogeneous_inl`, `LinearMap.IsHomogeneous.prodMap`) are those of
`TauCeti.LinearAlgebra.Graded.Prod`.

For decompositions `𝒜` and `ℬ`, the coordinatewise pieces `(𝒜 i).prod (ℬ i)` form a decomposition
(`DirectSum.instDecompositionProd`), whose components are the pairs of components
(`DirectSum.coe_decompose_prod`).
-/

public section

open scoped DirectSum

namespace TauCeti.InternalGrading

universe u v w

variable {R : Type u} [Semiring R] {M : Type v} {N : Type w}
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
  {ι : Type*} [DecidableEq ι] (G : InternalGrading R M ι) (H : InternalGrading R N ι)

private def prodInl (p : ι) : G.piece p →ₗ[R] (G.piece p).prod (H.piece p) :=
  LinearMap.codRestrict _ ((LinearMap.inl R M N).comp (G.piece p).subtype)
    (fun x ↦ ⟨x.property, (H.piece p).zero_mem⟩)

private def prodInr (p : ι) : H.piece p →ₗ[R] (G.piece p).prod (H.piece p) :=
  LinearMap.codRestrict _ ((LinearMap.inr R M N).comp (H.piece p).subtype)
    (fun x ↦ ⟨(G.piece p).zero_mem, x.property⟩)

private noncomputable def prodDecompose :
    M × N →ₗ[R] ⨁ p, (G.piece p).prod (H.piece p) :=
  (DirectSum.lmap (prodInl G H)).comp
      ((DirectSum.decomposeLinearEquiv G.piece).toLinearMap.comp (LinearMap.fst R M N)) +
    (DirectSum.lmap (prodInr G H)).comp
      ((DirectSum.decomposeLinearEquiv H.piece).toLinearMap.comp (LinearMap.snd R M N))

private theorem prodDecompose_of_mem (p : ι) (x : M) (y : N)
    (hx : x ∈ G.piece p) (hy : y ∈ H.piece p) :
    prodDecompose G H (x, y) =
      DirectSum.lof R ι (fun q ↦ (G.piece q).prod (H.piece q)) p ⟨(x, y), hx, hy⟩ := by
  simp only [prodDecompose, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap]
  rw [DirectSum.decomposeLinearEquiv_apply_coe G.piece p ⟨x, hx⟩,
    DirectSum.decomposeLinearEquiv_apply_coe H.piece p ⟨y, hy⟩,
    DirectSum.lmap_lof, DirectSum.lmap_lof, ← map_add]
  congr 1
  apply Subtype.ext
  -- Reduce the private restricted inclusions and their subtype coercions to pair inclusions.
  change (x, 0) + (0, y) = (x, y)
  simp

private theorem coeLinearMap_comp_prodDecompose :
    (DirectSum.coeLinearMap fun p ↦ (G.piece p).prod (H.piece p)).comp
      (prodDecompose G H) = LinearMap.id := by
  apply LinearMap.prod_ext
  · apply G.linearMap_ext
    intro p x hx
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.id_apply]
    rw [prodDecompose_of_mem G H p x 0 hx (H.piece p).zero_mem,
      DirectSum.coeLinearMap_lof]
  · apply H.linearMap_ext
    intro p y hy
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.id_apply]
    rw [prodDecompose_of_mem G H p 0 y (G.piece p).zero_mem hy,
      DirectSum.coeLinearMap_lof]

private theorem prodDecompose_comp_coeLinearMap :
    (prodDecompose G H).comp
      (DirectSum.coeLinearMap fun p ↦ (G.piece p).prod (H.piece p)) = LinearMap.id := by
  apply DirectSum.linearMap_ext R
  intro p
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  exact prodDecompose_of_mem G H p x.val.1 x.val.2 x.property.1 x.property.2

/-- The componentwise internal grading on a product of modules. -/
noncomputable def prod : InternalGrading R (M × N) ι := by
  letI := DirectSum.Decomposition.ofLinearMap (fun p ↦ (G.piece p).prod (H.piece p))
    (prodDecompose G H)
    (coeLinearMap_comp_prodDecompose G H) (prodDecompose_comp_coeLinearMap G H)
  exact InternalGrading.ofDecomposition fun p ↦ (G.piece p).prod (H.piece p)

/-- The degree-`p` piece of the product is the product of the degree-`p` pieces. -/
@[simp]
theorem prod_piece (p : ι) : (G.prod H).piece p = (G.piece p).prod (H.piece p) := by
  simp only [prod, ofDecomposition_piece]

/-- The pieces of the product are the product grading of the pieces of the factors. -/
theorem prod_piece_eq : (G.prod H).piece = Graded.prod G.piece H.piece :=
  funext fun p ↦ (prod_piece G H p).trans (Graded.prod_apply G.piece H.piece p).symm

/-- A scalar action graded on both factors is graded on their product. -/
instance instGradedSMulProd {A S κ : Type*} [SetLike S A] [SMul A M] [SMul A N] [VAdd κ ι]
    (𝒜 : κ → S) [hG : SetLike.GradedSMul 𝒜 G.piece] [hH : SetLike.GradedSMul 𝒜 H.piece] :
    SetLike.GradedSMul 𝒜 (G.prod H).piece where
  smul_mem {p q} {a z} ha hz := by
    rw [prod_piece, Submodule.mem_prod] at hz ⊢
    exact ⟨SetLike.GradedSMul.smul_mem ha hz.1, SetLike.GradedSMul.smul_mem ha hz.2⟩

end TauCeti.InternalGrading

variable {R ι A B : Type*} [Semiring R] [DecidableEq ι]
  [AddCommMonoid A] [AddCommMonoid B] [Module R A] [Module R B]
  (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)
  [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]

/-- Coordinatewise product pieces form an internal decomposition. -/
noncomputable instance DirectSum.instDecompositionProd :
    DirectSum.Decomposition (fun i ↦ (𝒜 i).prod (ℬ i)) := by
  let G := TauCeti.InternalGrading.ofDecomposition 𝒜
  let H := TauCeti.InternalGrading.ofDecomposition ℬ
  have hpieces : (G.prod H).piece = fun i ↦ (𝒜 i).prod (ℬ i) := by
    funext i
    simp only [G, H, TauCeti.InternalGrading.prod_piece,
      TauCeti.InternalGrading.ofDecomposition_piece]
  rw [← hpieces]
  exact (G.prod H).isInternal.chooseDecomposition

/-- The homogeneous component of a pair is the pair of its homogeneous components. -/
@[simp]
theorem DirectSum.coe_decompose_prod (x : A × B) (i : ι) :
    (DirectSum.decompose (fun i ↦ (𝒜 i).prod (ℬ i)) x i : A × B) =
      ((DirectSum.decompose 𝒜 x.1 i : A), (DirectSum.decompose ℬ x.2 i : B)) := by
  apply Prod.ext
  · exact DirectSum.map_decompose_shift (fun i ↦ (𝒜 i).prod (ℬ i)) 𝒜
      (LinearMap.fst R A B).toAddMonoidHom id Function.injective_id
      (fun _ _ hx ↦ (Submodule.mem_prod.mp hx).1) i x
  · exact DirectSum.map_decompose_shift (fun i ↦ (𝒜 i).prod (ℬ i)) ℬ
      (LinearMap.snd R A B).toAddMonoidHom id Function.injective_id
      (fun _ _ hx ↦ (Submodule.mem_prod.mp hx).2) i x
