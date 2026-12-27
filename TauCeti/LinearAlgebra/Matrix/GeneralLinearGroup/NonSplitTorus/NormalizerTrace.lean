/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CentralizerTrace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.GroupTheory.Index.Two
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Trace and rigidity for the nonsplit Cartan in GL₂

Every normalizer element squares into the torus since quadratic automorphisms square
to the identity. For rigidity (Serre 1972, §2.2, Proposition 14), we find a nonscalar
in the intersection by an index-two argument that works even for inseparable extensions.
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
  apply Subgroup.trace_eq_zero_of_sq_mem_of_notMem centralizer_eq_self _ hn
  obtain ⟨c, τ, he⟩ := mem_normalizer_iff.mp hg
  have hs : GeneralLinearGroup.toLin' (nonSplitTorusBasis F E) (g ^ 2) ∈ lmulUnitsRange F E := by
    rw [sq, map_mul, he, mulGalois_mul, mulGalois_mem_lmulUnitsRange_iff]
    exact Algebra.IsQuadraticExtension.algEquiv_mul_self F E τ
  rwa [← map_toLin', Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] at hs

end TauCeti.GL2NonSplitTorus

namespace Subgroup

variable {F : Type*} [Field F] {C H : Subgroup (GL (Fin 2) F)}
  {b : GL (Fin 2) F}

/-- **Nonsplit Cartan rigidity** (Serre, Proposition 14). A conjugate of the multiplication
group of a quadratic field extension contained in an index-two extension of
a self-centralizing subgroup equals that subgroup. -/
theorem map_conj_gl2NonSplitTorus_eq_of_relIndex_eq_two
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
    (hC : centralizer (C : Set (GL (Fin 2) F)) = C) (hi : C.relIndex H = 2)
    (hle : (GL2NonSplitTorus F E).map (MulAut.conj b : GL (Fin 2) F →* _) ≤ H) :
    (GL2NonSplitTorus F E).map (MulAut.conj b : GL (Fin 2) F →* _) = C := by
  let f := (MulAut.conj b).toMonoidHom.comp (GL2NonSplitTorusHom F E)
  have hf (u : Eˣ) : f u ∈ H :=
    hle (mem_map_of_mem _ (GL2NonSplitTorus.mem_iff.mpr ⟨u, rfl⟩))
  obtain ⟨u, hu, hm⟩ : ∃ u : Eˣ, (u : E) ∉ Set.range (algebraMap F E) ∧ f u ∈ C := by
    obtain ⟨x, hx⟩ := Algebra.IsQuadraticExtension.exists_notMem_range_algebraMap F E
    let K := (algebraMap F E).fieldRange
    change x ∉ K at hx
    -- The three nonscalars x, x⁻¹ + 1 and their product x + 1 cannot all lie outside C.
    have hadd {y : E} (hy : y ∉ K) : y + 1 ∉ K :=
      mt (add_mem_cancel_right (y := y) K.one_mem).mp hy
    have hinv : x⁻¹ ∉ K := fun h ↦ hx (by simpa using K.inv_mem h)
    let a := Units.mk0 x (fun h ↦ hx (h ▸ K.zero_mem))
    let d := Units.mk0 (x⁻¹ + 1) (fun h ↦ hadd hinv (h ▸ K.zero_mem))
    by_cases ha : f a ∈ C
    · exact ⟨a, hx, ha⟩
    by_cases hd : f d ∈ C
    · exact ⟨d, hadd hinv, hd⟩
    refine ⟨a * d, ?_, ?_⟩
    · rw [Units.val_mul, show (a : E) * (d : E) = x + 1 by
        change x * (x⁻¹ + 1) = x + 1
        rw [mul_add, mul_inv_cancel₀ (show x ≠ 0 from a.ne_zero), mul_one, add_comm]]
      exact hadd hx
    · rw [map_mul, mul_mem_iff_of_relIndex_eq_two hi (hf a) (hf d)]
      exact iff_of_false ha hd
  apply eq_of_centralizer_eq_self_of_le_of_isMulCommutative hC
  rw [← GL2NonSplitTorus.centralizer_gl2NonSplitTorusHom (x := u) hu,
    MulEquiv.map_centralizer, Set.image_singleton]
  exact hC.ge.trans (centralizer_le (Set.singleton_subset_iff.mpr hm))

end Subgroup
