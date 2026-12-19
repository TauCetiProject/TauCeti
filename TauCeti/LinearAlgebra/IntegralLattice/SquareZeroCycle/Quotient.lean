/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isotropic.Quotient
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation

/-!
# The ambient isotropic quotient of a square-zero cycle

For a cycle with span `M` and null class `δ`, project the cycle into the radical quotient
`E` of `δ^⊥`. The image of `M^⊥` is the orthogonal complement of the projected cycle in `E`.
Both restrictions are nondegenerate. For a nondegenerate ambient lattice, the saturation
index of the projection equals the original saturation index of the cycle.

## References

* E. Looijenga, *Rational surfaces with an anti-canonical cycle*, Ann. of Math. (2) 114 (1981),
  267–322.
* R. Friedman, *On the geometry of anticanonical pairs*, arXiv:1502.02560 (2015).
* M. Gross, P. Hacking, and S. Keel, *Moduli of surfaces with an anti-canonical cycle*,
  Compos. Math. 151 (2015), 265–291.
-/

public section

open Module Submodule TensorProduct

namespace TauCeti.IntegralLattice

universe u

namespace SquareZeroCycle

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

local notation "P" => L.integralForm.orthogonal (ℤ ∙ C.nullClass)
local notation "E" => L.isotropicQuotient C.nullClass

theorem spanSubmodule_le_orthogonal_nullClass : C.spanSubmodule ≤ P :=
  C.nullOrthogonal_def ▸ C.spanSubmodule_le_nullOrthogonal

theorem comp_mem_orthogonal_nullClass (i : ZMod n) : C.comp i ∈ P :=
  C.spanSubmodule_le_orthogonal_nullClass (C.comp_mem_spanSubmodule i)

/-- The component vector in the domain of the isotropic quotient projection. -/
noncomputable def compInP (i : ZMod n) : P :=
  ⟨C.comp i, C.comp_mem_orthogonal_nullClass i⟩

@[simp] theorem coe_compInP (i : ZMod n) : (C.compInP i : L) = C.comp i := (rfl)

/-- The null class in the domain of the isotropic quotient projection. -/
noncomputable def nullClassInP : P :=
  ⟨C.nullClass, L.integralForm.self_mem_orthogonal_span_singleton C.integralForm_nullClass_self⟩

@[simp] theorem coe_nullClassInP : (C.nullClassInP : L) = C.nullClass := (rfl)

/-! ## The images `Mbar` of `M` and `R` of `K = M^⊥` in `E` -/

/-- The image `Dbar_i` of the `i`-th cycle component in `E`. -/
noncomputable def isotropicQuotientComp (i : ZMod n) : E :=
  L.isotropicQuotientMap C.nullClass (C.compInP i)

theorem isotropicQuotientComp_def (i : ZMod n) :
    C.isotropicQuotientComp i = L.isotropicQuotientMap C.nullClass (C.compInP i) := by
  rw [isotropicQuotientComp]

@[simp] theorem sum_isotropicQuotientComp : ∑ i : ZMod n, C.isotropicQuotientComp i = 0 := by
  have hsum : (∑ i : ZMod n, C.compInP i) =
      C.nullClassInP := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, coe_compInP, coe_nullClassInP] using C.nullClass_def.symm
  simp only [C.isotropicQuotientComp_def, ← map_sum, hsum]
  exact L.isotropicQuotientMap_self C.integralForm_nullClass_self

@[simp] theorem integralForm_isotropicQuotientComp (i j : ZMod n) :
    (E).integralForm
      (C.isotropicQuotientComp i) (C.isotropicQuotientComp j) =
      L.integralForm (C.comp i) (C.comp j) :=
  L.integralForm_restrictRadicalQuotientMap P _ _

/-- The sublattice `Mbar = ∑ ℤ Dbar_i` inside `E`. -/
noncomputable def isotropicQuotientCycle : Submodule ℤ E :=
  Submodule.span ℤ (Set.range C.isotropicQuotientComp)

/-- The projected cycle sublattice is the span of the projected component vectors. -/
theorem isotropicQuotientCycle_eq_span :
    C.isotropicQuotientCycle = Submodule.span ℤ (Set.range C.isotropicQuotientComp) := (rfl)

@[simp] theorem isotropicQuotientComp_mem_isotropicQuotientCycle (i : ZMod n) :
    C.isotropicQuotientComp i ∈ C.isotropicQuotientCycle :=
  Submodule.subset_span ⟨i, rfl⟩

/-- `Mbar` is the image of `M` under `isotropicQuotientMap`. -/
theorem isotropicQuotientCycle_eq_map :
    C.isotropicQuotientCycle =
      (C.spanSubmodule.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass) := by
  have hspan : C.spanSubmodule.comap (P).subtype =
      Submodule.span ℤ (Set.range fun i ↦
        C.compInP i) := by
    apply Submodule.map_injective_of_injective (P).injective_subtype
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr
      C.spanSubmodule_le_orthogonal_nullClass,
      Submodule.map_span, ← Set.range_comp]
    exact C.spanSubmodule_def
  rw [hspan, Submodule.map_span, ← Set.range_comp]
  exact C.isotropicQuotientCycle_eq_span

/-- An isotropic vector in the cycle span maps to zero in the ambient quotient. -/
private theorem isotropicQuotientMap_eq_zero_of_self_pairing {x : P}
    (hx : x.val ∈ C.spanSubmodule) (h : L.integralForm x x = 0) :
    L.isotropicQuotientMap C.nullClass x = 0 := by
  let y : C.spanSubmodule := ⟨x, hx⟩
  have hy : C.toCycleQuotient y = 0 := by
    by_contra hn
    have hlt := C.cycleQuotientLattice.isNegDef_iff.mp C.isNegDef_cycleQuotientLattice
      _ (Submodule.coe_eq_zero.not.mpr hn)
    have hpair : C.cycleQuotientLattice.integralForm (C.toCycleQuotient y)
        (C.toCycleQuotient y) = 0 :=
      (L.integralForm_restrictRadicalQuotientMap _ y y).trans h
    rw [← C.cycleQuotientLattice.integralForm_cast, hpair, Int.cast_zero] at hlt
    exact (lt_irrefl _ hlt)
  have hmem : y ∈ LinearMap.ker C.toCycleQuotient := hy
  rw [C.ker_toCycleQuotient, Submodule.mem_comap, Submodule.mem_span_singleton] at hmem
  obtain ⟨k, hk⟩ := hmem
  have heq : x = k • C.nullClassInP :=
    Subtype.ext hk.symm
  rw [heq, map_smul, nullClassInP, L.isotropicQuotientMap_self C.integralForm_nullClass_self,
    smul_zero]

/-- The sublattice generated by the projected components is nondegenerate. -/
instance instIsNondegenerateRestrictIsotropicQuotientCycle :
    ((E).restrict C.isotropicQuotientCycle).IsNondegenerate := by
  let N := C.isotropicQuotientCycle
  refine ⟨(nondegenerate_integralForm_iff _).mp
    (((E).restrict N).isSymm_integralForm.isRefl.nondegenerate_iff_separatingLeft.mpr ?_)⟩
  intro z hz
  obtain ⟨w, rfl⟩ := ((E).restrictCarrierEquiv N).surjective z
  have hw := hz ((E).restrictCarrierEquiv N w)
  rw [integralForm_restrictCarrierEquiv] at hw
  refine ((E).restrictCarrierEquiv N).map_eq_zero_iff.mpr (Subtype.ext ?_)
  have hm : w.val ∈ C.isotropicQuotientCycle := w.property
  rw [C.isotropicQuotientCycle_eq_map] at hm
  obtain ⟨x, hx, he⟩ := hm
  rw [← he, L.integralForm_restrictRadicalQuotientMap P] at hw
  exact he.symm.trans (C.isotropicQuotientMap_eq_zero_of_self_pairing hx hw)

/-- The image `R` of `K = M^⊥` in `E`. When `L` is nondegenerate, `R` identifies with `K / ℤδ`. -/
noncomputable def isotropicQuotientOrthogonal : Submodule ℤ E :=
  (C.cycleOrthogonal.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass)

/-- `R` is the image of `K` under the projection from `δ^⊥` to `E`. -/
theorem isotropicQuotientOrthogonal_eq_map :
    C.isotropicQuotientOrthogonal =
      (C.cycleOrthogonal.comap (P).subtype).map (L.isotropicQuotientMap C.nullClass) := (rfl)

/-- The image `R` of `K = M^⊥` in `E` equals the orthogonal complement `Mbar^⊥` of `Mbar` in `E`.
When `L` is nondegenerate, this identifies `K / ℤδ` with `Mbar^⊥`. -/
theorem isotropicQuotientOrthogonal_eq_orthogonal :
    C.isotropicQuotientOrthogonal =
      (E).integralForm.orthogonal C.isotropicQuotientCycle := by
  ext w
  rw [C.isotropicQuotientOrthogonal_eq_map, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, hxk, rfl⟩ m hm
    rw [isotropicQuotientCycle_eq_map] at hm
    obtain ⟨⟨y, hy⟩, hym, rfl⟩ := hm
    rw [(E).isSymm_integralForm.eq,
      L.integralForm_restrictRadicalQuotientMap P]
    have hxk' : x ∈ C.cycleOrthogonal := Submodule.mem_comap.mp hxk
    rw [C.cycleOrthogonal_def] at hxk'
    exact (L.isSymm_integralForm.eq x y).trans (hxk' y (Submodule.mem_comap.mp hym))
  · intro hw
    obtain ⟨⟨x, hx⟩, rfl⟩ := L.restrictRadicalQuotientMap_surjective P w
    refine ⟨⟨x, hx⟩, (C.mem_cycleOrthogonal_iff x).mpr fun i ↦ ?_, rfl⟩
    exact (L.integralForm_restrictRadicalQuotientMap P (C.compInP i) ⟨x, hx⟩).symm.trans
      (hw (C.isotropicQuotientComp i) (C.isotropicQuotientComp_mem_isotropicQuotientCycle i))

@[simp] theorem mem_isotropicQuotientOrthogonal_iff (w : E) :
    w ∈ C.isotropicQuotientOrthogonal ↔
      ∀ i : ZMod n, (E).integralForm (C.isotropicQuotientComp i) w = 0 := by
  rw [C.isotropicQuotientOrthogonal_eq_orthogonal, isotropicQuotientCycle]
  exact LinearMap.BilinForm.mem_orthogonal_span_range_iff

/-- `Mbar` and `R = Mbar^⊥` are disjoint in `E`. -/
theorem disjoint_isotropicQuotientCycle_isotropicQuotientOrthogonal :
    Disjoint C.isotropicQuotientCycle C.isotropicQuotientOrthogonal := by
  rw [C.isotropicQuotientOrthogonal_eq_orthogonal]
  exact (E).disjoint_orthogonal_of_restrict_isNondegenerate
    C.isotropicQuotientCycle

/-- `R = Mbar^⊥` is nondegenerate. -/
instance instIsNondegenerateRestrictIsotropicQuotientOrthogonal :
    ((E).restrict C.isotropicQuotientOrthogonal).IsNondegenerate := by
  rw [C.isotropicQuotientOrthogonal_eq_orthogonal]
  exact ((E).isNondegenerate_restrict_orthogonal_iff
    C.isotropicQuotientCycle).mpr
    C.instIsNondegenerateRestrictIsotropicQuotientCycle

/-- Projecting the cycle to the ambient quotient preserves the saturation index. -/
theorem natCard_torsion_isotropicQuotientCycle [L.IsNondegenerate] :
    Nat.card (Submodule.torsion ℤ (E ⧸ C.isotropicQuotientCycle)) =
      C.saturationIndex := by
  rw [C.isotropicQuotientCycle_eq_map, C.saturationIndex_def]
  exact L.natCard_torsion_quotient_isotropicQuotient C.isPrimitive_nullClass C.spanSubmodule
    C.nullClass_mem_spanSubmodule C.spanSubmodule_le_orthogonal_nullClass

end SquareZeroCycle

end TauCeti.IntegralLattice
