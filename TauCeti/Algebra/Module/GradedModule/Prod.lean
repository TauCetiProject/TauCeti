/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Algebra.Module.GradedModule.Internal
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.GradedMulAction

/-!
# Products of internally graded modules

The product of two internally graded modules has the componentwise grading. This supplies
the grading on finite biproducts and mapping cones of curved differential graded modules.
The two inclusions into the product have degree zero, and a product of maps of degree `q` has
degree `q` (`LinearMap.IsHomogeneous.prodMap`).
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

/-- A scalar action graded on both factors is graded on their product. -/
instance instGradedSMulProd {A S κ : Type*} [SetLike S A] [SMul A M] [SMul A N] [VAdd κ ι]
    (𝒜 : κ → S) [hG : SetLike.GradedSMul 𝒜 G.piece] [hH : SetLike.GradedSMul 𝒜 H.piece] :
    SetLike.GradedSMul 𝒜 (G.prod H).piece where
  smul_mem {p q} {a z} ha hz := by
    rw [prod_piece, Submodule.mem_prod] at hz ⊢
    exact ⟨SetLike.GradedSMul.smul_mem ha hz.1, SetLike.GradedSMul.smul_mem ha hz.2⟩

/-- The first inclusion into the product has degree zero. -/
theorem isHomogeneous_inl [AddMonoid ι] :
    LinearMap.IsHomogeneous (LinearMap.inl R M N) G.piece (G.prod H).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by simpa using hx

/-- The second inclusion into the product has degree zero. -/
theorem isHomogeneous_inr [AddMonoid ι] :
    LinearMap.IsHomogeneous (LinearMap.inr R M N) H.piece (G.prod H).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by simpa using hx

variable {G H} in
/-- The product of two maps of degree `q` has degree `q` for the product gradings. The maps may be
linear over a ring `S` other than the ring `R` of the gradings. -/
theorem _root_.LinearMap.IsHomogeneous.prodMap [Add ι] {S M' N' : Type*} [Semiring S]
    [AddCommMonoid M'] [AddCommMonoid N'] [Module R M'] [Module R N'] [Module S M] [Module S N]
    [Module S M'] [Module S N'] {G' : InternalGrading R M' ι} {H' : InternalGrading R N' ι}
    {f : M →ₗ[S] M'} {g : N →ₗ[S] N'} {q : ι} (hf : LinearMap.IsHomogeneous f G.piece G'.piece q)
    (hg : LinearMap.IsHomogeneous g H.piece H'.piece q) :
    LinearMap.IsHomogeneous (f.prodMap g) (G.prod H).piece (G'.prod H').piece q :=
  LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
    rw [prod_piece, Submodule.mem_prod] at hx ⊢
    exact ⟨hf.map_mem hx.1, hg.map_mem hx.2⟩

end TauCeti.InternalGrading
