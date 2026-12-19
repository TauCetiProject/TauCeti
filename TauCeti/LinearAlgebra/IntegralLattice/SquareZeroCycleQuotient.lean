/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle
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

/-- The radical quotient `E` of `L.restrict C.nullOrthogonal`. When `L` is nondegenerate
(`ker_quotientMap`), `E` identifies with `δ^⊥ / ℤδ`. -/
noncomputable abbrev quotientLattice :
    IntegralLattice ((ℚ ⊗[ℤ] C.nullOrthogonal) ⧸ (L.restrict C.nullOrthogonal).radical) :=
  L.isotropicQuotient C.nullClass

/-- The canonical projection `δ^⊥ →ₗ[ℤ] E`, whose kernel is `ℤδ` when `L` is nondegenerate. -/
noncomputable def quotientMap : C.nullOrthogonal →ₗ[ℤ] C.quotientLattice :=
  L.isotropicQuotientMap C.nullClass

/-- The cycle projection is the isotropic quotient map of the null vector. -/
theorem quotientMap_eq : C.quotientMap = L.isotropicQuotientMap C.nullClass := (rfl)

theorem quotientMap_surjective : Function.Surjective C.quotientMap :=
  L.isotropicQuotientMap_surjective C.nullClass

@[simp] theorem integralForm_quotientMap (x y : C.nullOrthogonal) :
    C.quotientLattice.integralForm (C.quotientMap x) (C.quotientMap y) = L.integralForm x y :=
  L.integralForm_isotropicQuotientMap C.nullClass x y

@[simp] theorem integralNorm_quotientMap (x : C.nullOrthogonal) :
    C.quotientLattice.integralNorm (C.quotientMap x) = L.integralNorm x :=
  L.integralNorm_isotropicQuotientMap C.nullClass x

@[simp] theorem quotientMap_nullClass :
    C.quotientMap ⟨C.nullClass, C.spanSubmodule_le_nullOrthogonal C.nullClass_mem_spanSubmodule⟩ =
      0 :=
  L.isotropicQuotientMap_self C.integralForm_nullClass_self

instance instIsNondegenerateQuotientLattice : C.quotientLattice.IsNondegenerate :=
  L.instIsNondegenerateIsotropicQuotient C.nullClass

/-- If every vector in `δ^⊥` has even norm in `L`, then `E` is even. -/
theorem isEven_quotientLattice (heven : ∀ x ∈ C.nullOrthogonal, Even (L.integralNorm x)) :
    C.quotientLattice.IsEven :=
  L.isEven_isotropicQuotient C.nullClass heven

/-- When `L` is nondegenerate, the kernel of `quotientMap : δ^⊥ → E` is `ℤ δ`. -/
theorem ker_quotientMap [L.IsNondegenerate] :
    LinearMap.ker C.quotientMap = (ℤ ∙ C.nullClass).comap C.nullOrthogonal.subtype := by
  rw [C.quotientMap_eq]
  exact L.ker_isotropicQuotientMap C.isPrimitive_nullClass

/-- In a nondegenerate lattice, a vector of `δ^⊥` maps to zero in `E` if and only if it is an
integer multiple of `δ`. -/
theorem quotientMap_eq_zero_iff [L.IsNondegenerate] (x : C.nullOrthogonal) :
    C.quotientMap x = 0 ↔ (x : L) ∈ ℤ ∙ C.nullClass :=
  L.isotropicQuotientMap_eq_zero_iff C.isPrimitive_nullClass x

/-- When `L` is unimodular, the quotient lattice `E = δ^⊥ / ℤδ` is unimodular. -/
theorem isUnimodular_quotientLattice (hL : L.IsUnimodular) : C.quotientLattice.IsUnimodular :=
  L.isUnimodular_isotropicQuotient hL C.integralForm_nullClass_self

/-- When `L` is nondegenerate, `rank E + 2 = rank L`. -/
theorem finrank_quotientLattice_add_two [L.IsNondegenerate] :
    Module.finrank ℤ C.quotientLattice + 2 = Module.finrank ℤ L :=
  L.finrank_isotropicQuotient_add_two C.isPrimitive_nullClass.ne_zero
    C.integralForm_nullClass_self

/-! ## The cycle sublattice `Mbar ≅ -A_{n-1}` and the image `R` of `K = M^⊥` in `E` -/

/-- The image `Dbar_i` of the `i`-th cycle component in `E`. -/
noncomputable def quotientComp (i : ZMod n) : C.quotientLattice :=
  C.quotientMap ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩

theorem quotientComp_def (i : ZMod n) :
    C.quotientComp i = C.quotientMap ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ := by
  rw [quotientComp]

@[simp] theorem sum_quotientComp : ∑ i : ZMod n, C.quotientComp i = 0 := by
  have hsum : (∑ i : ZMod n, (⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ : C.nullOrthogonal)) =
      ⟨C.nullClass, C.spanSubmodule_le_nullOrthogonal C.nullClass_mem_spanSubmodule⟩ := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Subtype.coe_mk] using C.nullClass_def.symm
  simp only [C.quotientComp_def, ← map_sum, hsum, C.quotientMap_nullClass]

@[simp] theorem integralForm_quotientComp (i j : ZMod n) :
    C.quotientLattice.integralForm (C.quotientComp i) (C.quotientComp j) =
      L.integralForm (C.comp i) (C.comp j) := C.integralForm_quotientMap _ _

/-- The sublattice `Mbar = ∑ ℤ Dbar_i` inside `E`. -/
noncomputable def quotientCycle : Submodule ℤ C.quotientLattice :=
  Submodule.span ℤ (Set.range C.quotientComp)

/-- The projected cycle sublattice is the span of the projected component vectors. -/
theorem quotientCycle_eq_span :
    C.quotientCycle = Submodule.span ℤ (Set.range C.quotientComp) := (rfl)

@[simp] theorem quotientComp_mem_quotientCycle (i : ZMod n) :
    C.quotientComp i ∈ C.quotientCycle :=
  Submodule.subset_span ⟨i, rfl⟩

/-- `Mbar` is the image of `M` under `quotientMap`. -/
theorem quotientCycle_eq_map :
    C.quotientCycle = (C.spanSubmodule.comap C.nullOrthogonal.subtype).map C.quotientMap := by
  have hspan : C.spanSubmodule.comap C.nullOrthogonal.subtype =
      Submodule.span ℤ (Set.range fun i ↦
        (⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ : C.nullOrthogonal)) := by
    apply Submodule.map_injective_of_injective C.nullOrthogonal.injective_subtype
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr C.spanSubmodule_le_nullOrthogonal,
      Submodule.map_span, ← Set.range_comp]
    exact C.spanSubmodule_def
  rw [hspan, Submodule.map_span, ← Set.range_comp]
  exact C.quotientCycle_eq_span

/-- An isotropic vector in the cycle span maps to zero in the ambient quotient. -/
private theorem quotientMap_eq_zero_of_self_pairing {x : C.nullOrthogonal}
    (hx : x.val ∈ C.spanSubmodule) (h : L.integralForm x x = 0) : C.quotientMap x = 0 := by
  let y : C.spanSubmodule := ⟨x, hx⟩
  have hy : C.toCycleQuotient y = 0 := by
    by_contra hn
    have hlt := C.cycleQuotientLattice.isNegDef_iff.mp C.isNegDef_cycleQuotientLattice
      _ (show (C.toCycleQuotient y : _) ≠ (0 : (ℚ ⊗[ℤ] C.spanSubmodule) ⧸
        (L.restrict C.spanSubmodule).radical) from fun he ↦ hn (Subtype.ext he))
    rw [← C.cycleQuotientLattice.integralForm_cast,
      show C.cycleQuotientLattice.integralForm (C.toCycleQuotient y) (C.toCycleQuotient y) = 0 from
        (L.integralForm_restrictRadicalQuotientMap _ y y).trans h, Int.cast_zero] at hlt
    exact (lt_irrefl _ hlt)
  have hmem : y ∈ LinearMap.ker C.toCycleQuotient := hy
  rw [C.ker_toCycleQuotient, Submodule.mem_comap, Submodule.mem_span_singleton] at hmem
  obtain ⟨k, hk⟩ := hmem
  have heq : x = k • (⟨C.nullClass, C.spanSubmodule_le_nullOrthogonal
      C.nullClass_mem_spanSubmodule⟩ : C.nullOrthogonal) := Subtype.ext hk.symm
  rw [heq, map_smul, C.quotientMap_nullClass, smul_zero]

/-- The sublattice generated by the projected components is nondegenerate. -/
instance instIsNondegenerateRestrictQuotientCycle :
    (C.quotientLattice.restrict C.quotientCycle).IsNondegenerate := by
  let E := C.quotientLattice
  let N := C.quotientCycle
  refine ⟨(nondegenerate_integralForm_iff _).mp
    ((E.restrict N).isSymm_integralForm.isRefl.nondegenerate_iff_separatingLeft.mpr ?_)⟩
  intro z hz
  obtain ⟨w, rfl⟩ := (E.restrictCarrierEquiv N).surjective z
  have hw := hz (E.restrictCarrierEquiv N w)
  rw [integralForm_restrictCarrierEquiv] at hw
  refine (E.restrictCarrierEquiv N).map_eq_zero_iff.mpr (Subtype.ext ?_)
  have hm : w.val ∈ C.quotientCycle := w.property
  rw [C.quotientCycle_eq_map] at hm
  obtain ⟨x, hx, he⟩ := hm
  rw [← he, C.integralForm_quotientMap] at hw
  exact he.symm.trans (C.quotientMap_eq_zero_of_self_pairing hx hw)

/-- The image `R` of `K = M^⊥` in `E`. When `L` is nondegenerate, `R` identifies with `K / ℤδ`. -/
noncomputable def quotientOrthogonal : Submodule ℤ C.quotientLattice :=
  (C.cycleOrthogonal.comap C.nullOrthogonal.subtype).map C.quotientMap

/-- `R` is the image of `K` under the projection from `δ^⊥` to `E`. -/
theorem quotientOrthogonal_eq_map :
    C.quotientOrthogonal =
      (C.cycleOrthogonal.comap C.nullOrthogonal.subtype).map C.quotientMap := (rfl)

/-- The image `R` of `K = M^⊥` in `E` equals the orthogonal complement `Mbar^⊥` of `Mbar` in `E`.
When `L` is nondegenerate, this identifies `K / ℤδ` with `Mbar^⊥`. -/
theorem quotientOrthogonal_eq_orthogonal :
    C.quotientOrthogonal = C.quotientLattice.integralForm.orthogonal C.quotientCycle := by
  ext w; rw [C.quotientOrthogonal_eq_map, LinearMap.BilinForm.mem_orthogonal_iff]; constructor
  · rintro ⟨⟨x, hx⟩, hxk, rfl⟩ m hm
    rw [quotientCycle_eq_map] at hm; obtain ⟨⟨y, hy⟩, hym, rfl⟩ := hm
    rw [C.quotientLattice.isSymm_integralForm.eq, C.integralForm_quotientMap]
    have hxk' : x ∈ C.cycleOrthogonal := hxk
    rw [C.cycleOrthogonal_def] at hxk'
    exact (L.isSymm_integralForm.eq x y).trans (hxk' y hym)
  · intro hw; obtain ⟨⟨x, hx⟩, rfl⟩ := C.quotientMap_surjective w
    refine ⟨⟨x, hx⟩, (C.mem_cycleOrthogonal_iff x).mpr fun i ↦ ?_, rfl⟩
    rw [← C.integralForm_quotientMap ⟨C.comp i, C.comp_mem_nullOrthogonal i⟩ ⟨x, hx⟩]
    exact hw (C.quotientComp i) (C.quotientComp_mem_quotientCycle i)

@[simp] theorem mem_quotientOrthogonal_iff (w : C.quotientLattice) :
    w ∈ C.quotientOrthogonal ↔
      ∀ i : ZMod n, C.quotientLattice.integralForm (C.quotientComp i) w = 0 := by
  simp [C.quotientOrthogonal_eq_orthogonal, quotientCycle, LinearMap.BilinForm.orthogonal,
    Submodule.mem_orthogonalBilin_span]

/-- `Mbar` and `R` are disjoint in `E` because `Mbar` is negative definite. -/
theorem disjoint_quotientCycle_quotientOrthogonal :
    Disjoint C.quotientCycle C.quotientOrthogonal := by
  rw [C.quotientOrthogonal_eq_orthogonal]
  exact C.quotientLattice.disjoint_orthogonal_of_restrict_isNondegenerate C.quotientCycle

/-- `R = Mbar^⊥` is nondegenerate. -/
instance instIsNondegenerateRestrictQuotientOrthogonal :
    (C.quotientLattice.restrict C.quotientOrthogonal).IsNondegenerate := by
  rw [C.quotientOrthogonal_eq_orthogonal]
  exact (C.quotientLattice.isNondegenerate_restrict_orthogonal_iff C.quotientCycle).mpr
    C.instIsNondegenerateRestrictQuotientCycle

/-- Projecting the cycle to the ambient quotient preserves the saturation index. -/
theorem natCard_torsion_quotientCycle [L.IsNondegenerate] :
    Nat.card (Submodule.torsion ℤ (C.quotientLattice ⧸ C.quotientCycle)) = C.saturationIndex := by
  rw [C.quotientCycle_eq_map, C.quotientMap_eq, C.saturationIndex_def]
  exact L.natCard_torsion_quotient_isotropicQuotient C.isPrimitive_nullClass C.spanSubmodule
    C.nullClass_mem_spanSubmodule C.spanSubmodule_le_nullOrthogonal

end SquareZeroCycle

/-! ## Concrete witnesses -/

/-- A single vector `e₁` in `U` forms a `(-2)`-cycle of length `1` (`D_0² = 0`). -/
noncomputable def hyperbolicPlaneCycle : SquareZeroCycle hyperbolicPlane 1 where
  comp _ := hyperbolicPlaneBasis 0
  integralForm_comp i j := by
    fin_cases i; fin_cases j; rw [← gramMatrix_apply, gramMatrix_hyperbolicPlaneBasis]; decide
  isPrimitive_sum := by simpa using (hyperbolicPlaneBasis.isPrimitive 0)

/-- The sole component of the cycle in `U` is the first hyperbolic basis vector. -/
@[simp] theorem hyperbolicPlaneCycle_comp (i : ZMod 1) :
    hyperbolicPlaneCycle.comp i = hyperbolicPlaneBasis 0 := (rfl)

private theorem doubleHyperbolicPlanePair (a b : Fin 2) :
    hyperbolicPlane.integralForm (hyperbolicPlaneBasis a) (hyperbolicPlaneBasis b) =
      !![0, 1; 1, 0] a b := by
  rw [← gramMatrix_apply, gramMatrix_hyperbolicPlaneBasis]

/-- In `U ⊕ U`, `(0, e₂ - f₂)` and `(e₁, f₂ - e₂)` form a `(-2)`-cycle of length `2`. -/
noncomputable def doubleHyperbolicPlaneCycle :
    SquareZeroCycle (hyperbolicPlane.orthogonalSum hyperbolicPlane) 2 :=
  let e := hyperbolicPlaneBasis 0; let f := hyperbolicPlaneBasis 1
  let v0 := orthogonalSumInr hyperbolicPlane hyperbolicPlane (e - f)
  let v1 := orthogonalSumInl hyperbolicPlane hyperbolicPlane e +
    orthogonalSumInr hyperbolicPlane hyperbolicPlane (f - e)
  { comp := fun i ↦ if i = 0 then v0 else v1
    integralForm_comp i j := by
      have h01 : (0 : ZMod 2) + 1 = 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h0m : (0 : ZMod 2) - 1 = 1 := by decide
      have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hZ2 i with rfl | rfl <;> rcases hZ2 j with rfl | rfl <;>
        simp [v0, v1, e, f, h01, h11, h0m, integralForm_orthogonalSum, doubleHyperbolicPlanePair]
    isPrimitive_sum := by
      have hsum : (∑ i : ZMod 2, if i = 0 then v0 else v1) =
          orthogonalSumInl hyperbolicPlane hyperbolicPlane e := by
        have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        have hne : (0 : ZMod 2) ≠ 1 := by decide
        rw [huniv, Finset.sum_pair hne]
        simp only [ite_true, ite_eq_right hne.symm, v0, v1]
        rw [add_left_comm, ← map_add, sub_add_sub_cancel, sub_self, map_zero, add_zero]
      rw [hsum]
      exact isPrimitive_def.mpr
        ⟨(hyperbolicPlaneBasis.coord 0).comp (orthogonalSumFst hyperbolicPlane hyperbolicPlane), by
          simp [e, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]⟩ }

/-- The first component of the cycle in `U ⊕ U` is `(0, e₂ - f₂)`. -/
@[simp] theorem doubleHyperbolicPlaneCycle_comp_zero :
    doubleHyperbolicPlaneCycle.comp 0 =
      orthogonalSumInr hyperbolicPlane hyperbolicPlane
        (hyperbolicPlaneBasis 0 - hyperbolicPlaneBasis 1) := by
  simp [doubleHyperbolicPlaneCycle]

/-- The second component of the cycle in `U ⊕ U` is `(e₁, f₂ - e₂)`. -/
@[simp] theorem doubleHyperbolicPlaneCycle_comp_one :
    doubleHyperbolicPlaneCycle.comp 1 =
      orthogonalSumInl hyperbolicPlane hyperbolicPlane (hyperbolicPlaneBasis 0) +
        orthogonalSumInr hyperbolicPlane hyperbolicPlane
          (hyperbolicPlaneBasis 1 - hyperbolicPlaneBasis 0) := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [doubleHyperbolicPlaneCycle, h]

end TauCeti.IntegralLattice
