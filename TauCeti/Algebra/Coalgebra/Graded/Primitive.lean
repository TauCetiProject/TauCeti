/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Primitive
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.DirectSum.Supported

/-!
# Primitive elements in kernels of graded coalgebra maps

Let a grading have an additive natural-number height, with only the zero degree of height zero.
If the degree-zero piece is spanned by a counit-one element `g`, a kernel vector whose
coproduct has positive height is `(g, g)`-skew primitive whenever the map is injective in
smaller heights.
For the underlying coalgebras of connected braided bialgebras, `g` is the unit.

The argument uses the reduced coproduct, as in
`TauCeti.Algebra.Bialgebra.SymmetricAlgebra.Lift` for the word filtration.
-/

public section

open scoped TensorProduct
open Coalgebra TauCeti

namespace CoalgHom

section Graded

variable {K A B ι : Type*} [Field K] [AddCommGroup A] [Module K A] [Coalgebra K A]
  [AddCommGroup B] [Module K B] [Coalgebra K B] [AddMonoid ι] [DecidableEq ι]

private theorem map_comul_mem_range_mapIncl
    (G : InternalGrading K A ι) (height : ι →+ ℕ) (hheight : ∀ i, height i = 0 → i = 0)
    {g x : A} (hg : counit (R := K) g = 1) (hzero : G.piece 0 = K ∙ g) {d : ι}
    (hd : 0 < height d) (hΔ : comul (R := K) x ∈ (G.tensorProduct G).piece d) :
    TensorProduct.map (LinearMap.id - (counit (R := K)).smulRight g)
        (LinearMap.id - counit.smulRight g) (comul x) ∈
      LinearMap.range (TensorProduct.mapIncl (⨆ i : {i // height i < height d}, G.piece i)
        (⨆ i : {i // height i < height d}, G.piece i)) := by
  set L : Submodule K A := ⨆ i : {i // height i < height d}, G.piece i
  set p : A →ₗ[K] A := LinearMap.id - counit.smulRight g
  have hgL : g ∈ L := by
    apply Submodule.mem_iSup_of_mem ⟨0, by simpa using hd⟩
    rw [hzero]
    exact Submodule.mem_span_singleton_self g
  have hp0 {a : A} (ha : a ∈ G.piece 0) : p a = 0 := by
    rw [hzero, Submodule.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    simp [p, hg]
  have hpL {i : ι} {a : A} (hi : height i < height d) (ha : a ∈ G.piece i) : p a ∈ L :=
    L.sub_mem (Submodule.mem_iSup_of_mem ⟨i, hi⟩ ha) (L.smul_mem _ hgL)
  refine G.tensorProduct_piece_le_of_add_eq G
    (C := (LinearMap.range (TensorProduct.mapIncl L L)).comap (TensorProduct.map p p))
    (fun i j hij a ha b hb => ?_) hΔ
  rw [Submodule.mem_comap, TensorProduct.map_tmul, TensorProduct.range_mapIncl]
  by_cases hi : height i = 0
  · rw [hp0 (a := a) (hheight i hi ▸ ha), TensorProduct.zero_tmul]
    exact zero_mem _
  by_cases hj : height j = 0
  · rw [hp0 (a := b) (hheight j hj ▸ hb), TensorProduct.tmul_zero]
    exact zero_mem _
  have hsum : height i + height j = height d := by rw [← map_add, hij]
  exact Submodule.apply_mem_map₂ (TensorProduct.mk K A A)
    (hpL (by omega) ha) (hpL (by omega) hb)

/-- A kernel vector of a graded coalgebra map whose coproduct is homogeneous of positive
height is `(g, g)`-skew primitive if the map has zero kernel in smaller heights and the
degree-zero piece is spanned by the counit-one element `g`. -/
theorem isSkewPrimitiveElem_of_eq_zero_of_lt_height
    (f : A →ₗc[K] B) (G : InternalGrading K A ι) (H : InternalGrading K B ι)
    (hf : LinearMap.IsHomogeneous f.toLinearMap G.piece H.piece 0)
    (height : ι →+ ℕ) (hheight : ∀ i, height i = 0 → i = 0)
    {g x : A} (hg : counit (R := K) g = 1) (hzero : G.piece 0 = K ∙ g)
    {d : ι} (hd : 0 < height d) (hΔ : comul (R := K) x ∈ (G.tensorProduct G).piece d)
    (hx : f x = 0) (hmin : ∀ i, height i < height d → ∀ y ∈ G.piece i, f y = 0 → y = 0) :
    IsSkewPrimitiveElem K g g x := by
  classical
  let L : Submodule K A := ⨆ i : {i // height i < height d}, G.piece i
  have hinj : Function.Injective (f.toLinearMap ∘ₗ L.subtype) := by
    refine f.toLinearMap.injective_comp_subtype_iSup_of_injOn
      (ℳ := G.piece) (𝒩 := H.piece) (S := {i | height i < height d})
      (fun i a ha => by simpa only [add_zero] using hf.map_mem ha) ?_
    intro i hi
    exact LinearMap.disjoint_ker_iff_injOn.mp (LinearMap.disjoint_ker.mpr (hmin i hi))
  have hεx : counit (R := K) x = 0 := by
    rw [← CoalgHomClass.counit_comp_apply f, hx, map_zero]
  have hred : comul x - g ⊗ₜ[K] x - x ⊗ₜ[K] g ∈
      LinearMap.range (TensorProduct.mapIncl L L) := by
    simpa only [L, map_comul_sub_counit, hεx, zero_smul, add_zero] using
      map_comul_mem_range_mapIncl G height hheight hg hzero hd hΔ
  obtain ⟨z, hz⟩ := hred
  have hz0 : z = 0 := by
    apply TensorProduct.map_injective_of_flat_flat _ _ hinj hinj
    rw [map_zero, TensorProduct.map_comp, LinearMap.comp_apply, hz]
    simp [CoalgHomClass.map_comp_comul_apply, hx]
  have hvanish : comul x - g ⊗ₜ[K] x - x ⊗ₜ[K] g = 0 := by
    simpa only [hz0, map_zero] using hz.symm
  refine ⟨hεx, sub_eq_zero.mp ?_⟩
  abel_nf at hvanish ⊢
  exact hvanish

end Graded

end CoalgHom
