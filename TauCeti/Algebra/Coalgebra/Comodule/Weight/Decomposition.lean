/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Space
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite

/-!
# Weight decomposition of comodules over a group-like-spanned coalgebra

Let `C` be a torsion-free coalgebra over a domain `k` whose group-like elements span `C`. Over a
field and for `C` a commutative Hopf algebra, this says that `C` is the coordinate algebra of a
diagonalizable group. This file proves that every `C`-comodule is the internal direct sum of its
group-like weight spaces: every representation of a diagonalizable group is diagonalizable.
Conversely, over a field, the group-like elements span `C` as soon as every finite-dimensional
subcomodule of the regular comodule is spanned by its group-like weight spaces.

The proof expands the coaction in the basis `Subcoalgebra.groupLikeBasis` of `C` formed by the
group-like elements. Writing `ρ m = ∑_g m_g ⊗ g`, the counit law gives `m = ∑_g m_g`, and
coassociativity, read off by the coordinate functionals of the basis, shows that each `m_g` has
weight `g`.

## Main declarations

* `TauCeti.Comodule.coactComponent_groupLikeBasis_coord_of_mem_weightSpace`: the coordinate of the
  coaction along a group-like basis vector projects each weight space onto the corresponding one.
* `TauCeti.Comodule.iSup_groupLikeWeightSpace_eq_top`: a comodule over a group-like-spanned
  coalgebra is spanned by its group-like weight spaces.
* `TauCeti.Comodule.iSupIndep_groupLikeWeightSpace_of_groupLikeSetSpan_eq_top`: over a
  group-like-spanned coalgebra the group-like weight spaces of a comodule are independent.
* `TauCeti.Comodule.isInternal_groupLikeWeightSpace`: a comodule over a group-like-spanned
  coalgebra is the internal direct sum of its group-like weight spaces.
* `TauCeti.Subcomodule.iSup_groupLikeWeightSpace_le_comap_span_groupLike`: over a field, the
  group-like weight spaces of a subcomodule of the regular comodule lie in the span of the
  group-like elements it contains.
* `TauCeti.Subcoalgebra.groupLikeSetSpan_eq_top_of_forall_finite_subcomodule`: conversely, a
  coalgebra over a field is spanned by its group-like elements once every finite-dimensional
  subcomodule of the regular comodule is spanned by its group-like weight spaces.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.12.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Theorem 2.2.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w

variable {k : Type u} {C : Type v} {M : Type w}
variable [CommRing k] [IsDomain k] [AddCommGroup C] [Module k C] [Module.IsTorsionFree k C]
variable [Coalgebra k C]
variable [AddCommGroup M] [Module k M] [Comodule k C M]

/-- Comultiplying and then pairing with a functional and a group-like coordinate is the same as
scaling that coordinate by the value of the functional at the group-like element. -/
private theorem coord_comp_tensorComponent_comp_comul
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤)
    (φ : Module.Dual k C) (g : GroupLike k C) :
    φ ∘ₗ _root_.LinearMap.tensorComponent ((Subcoalgebra.groupLikeBasis hC).coord g) ∘ₗ
        Coalgebra.comul =
      φ g.val • (Subcoalgebra.groupLikeBasis hC).coord g := by
  classical
  refine (Subcoalgebra.groupLikeBasis hC).ext fun h ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Subcoalgebra.groupLikeBasis_apply,
    h.isGroupLikeElem_val.comul_eq_tmul_self,
    _root_.LinearMap.tensorComponent_tmul, map_smul, LinearMap.smul_apply,
    ← Subcoalgebra.groupLikeBasis_apply hC h,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  split_ifs with hhg
  · simp [hhg, Subcoalgebra.groupLikeBasis_apply, smul_eq_mul]
  · simp

/-- The coordinate of a coaction along a group-like basis vector has that group-like weight. -/
theorem coactComponent_groupLikeBasis_coord_mem_weightSpace
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤)
    (g : GroupLike k C) (m : M) :
    coactComponent (R := k) (C := C) (M := M) ((Subcoalgebra.groupLikeBasis hC).coord g) m ∈
      _root_.GroupLike.weightSpace (M := M) g := by
  let _ : Module.Projective k C := Module.Projective.of_basis (Subcoalgebra.groupLikeBasis hC)
  rw [mem_groupLikeWeightSpace_iff_forall_coactComponent_eq_smul]
  intro φ
  rw [coactComponent_coactComponent, coord_comp_tensorComponent_comp_comul,
    coactComponent_apply, map_smul, LinearMap.smul_apply, ← coactComponent_apply]

open scoped Classical in
/-- The coordinate of a coaction along the group-like basis vector `g` projects a vector of the
weight space of `h` to itself if `h = g` and to zero otherwise. -/
theorem coactComponent_groupLikeBasis_coord_of_mem_weightSpace
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤)
    (g h : GroupLike k C) {m : M} (hm : m ∈ _root_.GroupLike.weightSpace (M := M) h) :
    coactComponent (R := k) (C := C) (M := M) ((Subcoalgebra.groupLikeBasis hC).coord g) m =
      if h = g then m else 0 := by
  rw [coactComponent_apply, _root_.GroupLike.mem_weightSpace.mp hm,
    _root_.LinearMap.tensorComponent_tmul, Module.Basis.coord_apply,
    ← Subcoalgebra.groupLikeBasis_apply hC h, Module.Basis.repr_self, Finsupp.single_apply]
  rcases eq_or_ne h g with rfl | hne
  · simp
  · simp [hne, hne.symm]

/-- **A comodule over a coalgebra spanned by its group-like elements is spanned by its group-like
weight spaces.** -/
theorem iSup_groupLikeWeightSpace_eq_top
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤) :
    ⨆ g : GroupLike k C, _root_.GroupLike.weightSpace (M := M) g = ⊤ := by
  classical
  let b := Subcoalgebra.groupLikeBasis hC
  let e := TensorProduct.equivFinsuppOfBasisRight (M := M) b
  refine eq_top_iff.mpr fun m _ ↦ ?_
  have he (t : M ⊗[k] C) (g : GroupLike k C) :
      e t g = _root_.LinearMap.tensorComponent (R := k) (M := M) (b.coord g) t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, add_apply, hx, hy, map_add]
    | tmul x c =>
      rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
        _root_.LinearMap.tensorComponent_tmul, Module.Basis.coord_apply]
  have hsum : coact (R := k) (C := C) m = (e (coact m)).sum fun g x ↦ x ⊗ₜ[k] g.val := by
    conv_lhs => rw [← e.symm_apply_apply (coact m)]
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply]
    simp only [b, Subcoalgebra.groupLikeBasis_apply]
  have hm : m = (e (coact m)).sum fun _ x ↦ x := by
    apply (TensorProduct.rid k M).symm.injective
    have hε := lTensor_counit_coact (R := k) (C := C) m
    rw [hsum, map_finsuppSum] at hε
    simp only [LinearMap.lTensor_tmul, GroupLike.isGroupLikeElem_val,
      IsGroupLikeElem.counit_eq_one] at hε
    rw [TensorProduct.rid_symm_apply, ← hε, TensorProduct.rid_symm_apply, Finsupp.sum,
      Finsupp.sum, TensorProduct.sum_tmul]
  rw [hm]
  refine Submodule.finsuppSum_mem _ _ _ _ fun g _ ↦ ?_
  refine Submodule.mem_iSup_of_mem g ?_
  rw [he, ← coactComponent_apply]
  exact coactComponent_groupLikeBasis_coord_mem_weightSpace hC g m

/-- **Over a coalgebra spanned by its group-like elements, the group-like weight spaces of a
comodule are supremum-independent**, without assuming the comodule `M` is torsion-free. -/
theorem iSupIndep_groupLikeWeightSpace_of_groupLikeSetSpan_eq_top
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤) :
    iSupIndep (_root_.GroupLike.weightSpace (M := M) : GroupLike k C → Submodule k M) := by
  classical
  intro g
  rw [disjoint_iff, eq_bot_iff]
  intro m ⟨hg, hrest⟩
  have hker : (⨆ (h : GroupLike k C) (_ : h ≠ g), _root_.GroupLike.weightSpace (M := M) h) ≤
      LinearMap.ker (coactComponent (R := k) (C := C) (M := M)
        ((Subcoalgebra.groupLikeBasis hC).coord g)) :=
    iSup₂_le fun h hh n hn ↦ by
      simp [coactComponent_groupLikeBasis_coord_of_mem_weightSpace hC g h hn, hh]
  have h1 := coactComponent_groupLikeBasis_coord_of_mem_weightSpace hC g g hg
  rw [LinearMap.mem_ker.mp (hker hrest)] at h1
  simpa using h1.symm

section Internal

attribute [local instance] Classical.decEq

/-- **A comodule over a coalgebra spanned by its group-like elements is the internal direct sum
of its group-like weight spaces.** Over a field this says that every representation of a
diagonalizable group is diagonalizable. -/
theorem isInternal_groupLikeWeightSpace
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤) :
    DirectSum.IsInternal
      (_root_.GroupLike.weightSpace (M := M) : GroupLike k C → Submodule k M) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_groupLikeWeightSpace_of_groupLikeSetSpan_eq_top hC,
      iSup_groupLikeWeightSpace_eq_top hC⟩

end Internal

end TauCeti.Comodule

namespace TauCeti.Subcomodule

universe u v

variable {k : Type u} {C : Type v} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The group-like weight spaces of a subcomodule `N` of the regular comodule of a coalgebra over
a field lie in the span of the group-like elements contained in `N`. A weight vector of the
regular comodule is a scalar multiple of its weight, which lies in `N` unless the vector is
zero. -/
theorem iSup_groupLikeWeightSpace_le_comap_span_groupLike (N : Subcomodule k C C) :
    (⨆ g : GroupLike k C, _root_.GroupLike.weightSpace (M := N) g) ≤
      (Submodule.span k ((↑) '' {g : GroupLike k C | (g : C) ∈ N})).comap
        N.subtype.toLinearMap := by
  refine iSup_le fun g n hn ↦ ?_
  have hw := N.subtype.map_mem_groupLikeWeightSpace hn
  rw [_root_.GroupLike.mem_weightSpace, Comodule.instSelf_coact] at hw
  obtain ⟨r, hr⟩ : ∃ r : k, N.subtype n = r • (g : C) :=
    ⟨_, Coalgebra.eq_counit_smul_of_comul_eq_tmul hw⟩
  rw [Submodule.mem_comap, Comodule.Hom.coe_toLinearMap, hr]
  obtain rfl | hr0 := eq_or_ne r 0
  · rw [zero_smul]
    exact zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, ?_, rfl⟩)
    have h := N.toSubmodule.smul_mem r⁻¹ n.property
    rwa [← Subcomodule.subtype_apply, hr, inv_smul_smul₀ hr0] at h

end TauCeti.Subcomodule

namespace TauCeti.Subcoalgebra

universe u v

variable {k : Type u} {C : Type v} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- **A coalgebra over a field is spanned by its group-like elements once every
finite-dimensional subcomodule of the regular comodule is spanned by its group-like weight
spaces.** A weight vector of the regular comodule is a scalar multiple of its weight, and every
element lies in a finite-dimensional subcomodule. This is the converse of
`TauCeti.Comodule.iSup_groupLikeWeightSpace_eq_top`. -/
theorem groupLikeSetSpan_eq_top_of_forall_finite_subcomodule
    (h : ∀ N : Subcomodule k C C, Module.Finite k N.toSubmodule →
      ⨆ g : GroupLike k C, _root_.GroupLike.weightSpace (M := N) g = ⊤) :
    groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤ := by
  rw [groupLikeSetSpan_eq_top_iff_span_eq_top]
  refine eq_top_iff.mpr fun c _ ↦ ?_
  obtain ⟨N, hNfin, hN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := C) c
  -- The weight vectors of `N` lie in the span of the group-like elements of `N`.
  have hmem := Subcomodule.iSup_groupLikeWeightSpace_le_comap_span_groupLike N
    (h N hNfin ▸ (Submodule.mem_top : (⟨c, hN⟩ : N) ∈ ⊤))
  rw [Submodule.mem_comap, Subcomodule.subtype_toLinearMap, SMulMemClass.subtype_apply] at hmem
  exact Submodule.span_mono (Set.image_subset_range _ _) hmem

end TauCeti.Subcoalgebra
