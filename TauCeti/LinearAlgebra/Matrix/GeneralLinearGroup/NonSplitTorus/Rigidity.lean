/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.RelativeIndex
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.GroupTheory.Index.Two
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Trace and rigidity for the nonsplit Cartan in GL₂

For any quadratic field extension `E/F`, including inseparable extensions, elements
of the normalizer of `GL2NonSplitTorus F E` outside the torus have trace zero.
If `C` is self-centralizing and `H ∩ C` has index two in `H`, every conjugate of
`GL2NonSplitTorus F E` contained in `H` equals `C` (Serre 1972, §2.2, Proposition 14).
-/

public section

open Matrix TauCeti

namespace TauCeti.GL2NonSplitTorus

variable {F : Type*} [Field F] {g : GL (Fin 2) F}
variable {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

/-- Elements normalizing the nonsplit Cartan but outside it have trace zero. -/
theorem trace_eq_zero_of_mem_normalizer
    (hg : g ∈ Subgroup.normalizer (GL2NonSplitTorus F E : Set (GL (Fin 2) F)))
    (hn : g ∉ GL2NonSplitTorus F E) : trace (g : Matrix (Fin 2) (Fin 2) F) = 0 := by
  -- Quadratic automorphisms square to the identity, so the square lies in the torus.
  apply Subgroup.trace_eq_zero_of_sq_mem_of_notMem centralizer_eq_self _ hn
  obtain ⟨c, τ, he⟩ := mem_normalizer_iff.mp hg
  have hs : GeneralLinearGroup.toLin' (nonSplitTorusBasis F E) (g ^ 2) ∈ lmulUnitsRange F E := by
    rw [sq, map_mul, he, mulGalois_mul, mulGalois_mem_lmulUnitsRange_iff]
    exact Algebra.IsQuadraticExtension.algEquiv_mul_self F E τ
  rwa [← map_toLin', Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] at hs

end TauCeti.GL2NonSplitTorus

namespace Subgroup

private theorem exists_unit_notMem_and_map_mem_of_relIndex_eq_two
    {E G : Type*} [Field E] [Group G] {K : Subfield E} {x : E} (hx : x ∉ K)
    {C H : Subgroup G} (f : Eˣ →* G) (hf : ∀ u, f u ∈ H) (hi : C.relIndex H = 2) :
    ∃ u : Eˣ, (u : E) ∉ K ∧ f u ∈ C := by
  -- The three nonscalars x, x⁻¹ + 1 and their product x + 1 cannot all lie outside C.
  have hadd {y : E} (hy : y ∉ K) : y + 1 ∉ K :=
    mt (add_mem_cancel_right (y := y) K.one_mem).mp hy
  have hinv : x⁻¹ ∉ K := inv_mem_iff.not.mpr hx
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ K.zero_mem)
  let a := Units.mk0 x hx0
  let d := Units.mk0 (x⁻¹ + 1) (fun h ↦ hadd hinv (h ▸ K.zero_mem))
  by_cases ha : f a ∈ C
  · exact ⟨a, hx, ha⟩
  by_cases hd : f d ∈ C
  · exact ⟨d, hadd hinv, hd⟩
  have had : (a : E) * d = x + 1 := by
    simp only [a, d, Units.val_mk0]
    rw [mul_add, mul_inv_cancel₀ hx0, mul_one, add_comm]
  refine ⟨a * d, ?_, ?_⟩
  · rw [Units.val_mul, had]
    exact hadd hx
  · rw [map_mul, mul_mem_iff_of_relIndex_eq_two hi (hf a) (hf d)]
    exact iff_of_false ha hd

variable {F : Type*} [Field F] {C H : Subgroup (GL (Fin 2) F)}
  {b : GL (Fin 2) F}

/-- **Nonsplit Cartan rigidity** (Serre, Proposition 14). Suppose `C` is self-centralizing
and `H ∩ C` has index two in `H`. If `H` contains a conjugate of the multiplication
group of a quadratic field extension, that conjugate equals `C`. -/
theorem map_conj_gl2NonSplitTorus_eq_of_relIndex_eq_two
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hC : centralizer (C : Set (GL (Fin 2) F)) = C) (hi : C.relIndex H = 2)
    (hle : (GL2NonSplitTorus F E).map (MulAut.conj b : GL (Fin 2) F →* _) ≤ H) :
    (GL2NonSplitTorus F E).map (MulAut.conj b : GL (Fin 2) F →* _) = C := by
  let f := (MulAut.conj b).toMonoidHom.comp (GL2NonSplitTorusHom F E)
  have hf (u : Eˣ) : f u ∈ H :=
    hle (mem_map_of_mem _ (GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩))
  obtain ⟨x, hx⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
  rw [← RingHom.mem_fieldRange'] at hx
  obtain ⟨u, hu, hm⟩ := exists_unit_notMem_and_map_mem_of_relIndex_eq_two hx f hf hi
  rw [RingHom.mem_fieldRange'] at hu
  apply eq_of_centralizer_eq_self_of_le_of_isMulCommutative hC
  rw [← GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom (x := u) hu,
    MulEquiv.map_centralizer, Set.image_singleton]
  exact hC.ge.trans (centralizer_le (Set.singleton_subset_iff.mpr hm))

end Subgroup
