/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.PeterWeyl
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Simple
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Decomposition
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Weight

/-!
# The algebraic Peter–Weyl theorem for a diagonalizable group

Let `C` be a coalgebra over a field `k` spanned by its group-like elements. For a commutative
Hopf algebra this says that `C` is the coordinate ring of a diagonalizable group, for instance
the monoid algebra `k[X]` of a split torus with character group `X`, whose group-like elements
are the characters `x ∈ X`.

Each group-like element `c` spans a line `k c` in `C`, which is the weight space of `c` in the
regular comodule (`GroupLike.weightSpace_self_eq_span_singleton`) and a minimal nonzero
subcomodule of it (`GroupLike.isAtom_weightSubcomodule_self`), so a simple comodule of weight
`c`. Every simple `C`-comodule is isomorphic to exactly one of these lines
(`TauCeti.Comodule.existsUnique_hom_weightSubcomodule_bijective`): the simple representations of
a diagonalizable group are its characters, each occurring once. The coefficient space of a
simple comodule of weight `c` is the line `k c`, so the simple coefficient spaces of `C` are the
lines spanned by its group-like elements
(`TauCeti.Coalgebra.simpleCoefficientSubmodules_eq_range_span_singleton`). Their sum is `C`,
which is therefore linearly reductive
(`TauCeti.Coalgebra.isLinearlyReductive_of_groupLikeSetSpan_eq_top`), and the algebraic
Peter–Weyl theorem takes the form

```text
⨁_c (k c)* ⊗ (k c) ≃ C,    φ ⊗ v ↦ φ(v) c,
```

the sum being over the group-like elements `c` of `C`
(`TauCeti.Coalgebra.groupLikePeterWeylEquiv`). The field need not be algebraically closed. A
monoid algebra `k[G]` is spanned by its group-like elements
(`TauCeti.MonoidAlgebra.groupLikeSetSpan_eq_top`); for `G = ℤ` this is the multiplicative group,
whose simple representations are the characters `t ^ n`, with coefficient spaces the lines
`k t ^ n`, which together span `k[t, t⁻¹]`.

For a Hopf algebra the two-sided regular coaction of a group-like element `c` is
`c ⊗ (S c ⊗ c)` (`TauCeti.Comodule.biregularCoact_of_isGroupLikeElem`): the pair `(a, b)` of
points of the group acts on the character `c` by `c(a)⁻¹ c(b)`, the first factor through the
inverse character.

## Main declarations

* `GroupLike.weightSpace_self_eq_span_singleton`: the weight space of a group-like element `c`
  in the regular comodule is the line `k c`.
* `GroupLike.isAtom_weightSubcomodule_self`: over a field that line is a minimal nonzero
  subcomodule of the regular comodule, so it is a simple comodule.
* `TauCeti.Comodule.existsUnique_hom_weightSubcomodule_bijective`: every simple comodule over a
  coalgebra spanned by its group-like elements is isomorphic to the line of exactly one
  group-like element.
* `TauCeti.Coalgebra.simpleCoefficientSubmodules_eq_range_span_singleton`: the simple coefficient
  spaces of such a coalgebra are the lines spanned by its group-like elements.
* `TauCeti.Coalgebra.isLinearlyReductive_of_groupLikeSetSpan_eq_top`: a coalgebra over a field
  spanned by its group-like elements is linearly reductive.
* `TauCeti.Coalgebra.groupLikePeterWeylEquiv`: the algebraic Peter–Weyl isomorphism of such a
  coalgebra, and `TauCeti.Coalgebra.groupLikePeterWeylEquiv_lof_tmul`, its value on a pure
  tensor.

## References

* J. S. Milne, *Algebraic Groups* (2017), Section 12.c.
-/

public noncomputable section

open scoped TensorProduct DirectSum

universe u v w

namespace GroupLike

/-- **The weight space of a group-like element `c` in the regular comodule is the line spanned by
`c`.** For a coordinate Hopf algebra, the functions on which the group acts by right translation
through the character `c` are the multiples of `c`. -/
theorem weightSpace_self_eq_span_singleton {R : Type u} {C : Type v} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (c : GroupLike R C) :
    weightSpace (M := C) c = R ∙ c.val := by
  ext x
  rw [mem_weightSpace, TauCeti.Comodule.instSelf_coact, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨Coalgebra.counit x, (TauCeti.Coalgebra.eq_counit_smul_of_comul_eq_tmul h).symm⟩,
    ?_⟩
  rintro ⟨r, rfl⟩
  rw [map_smul, c.isGroupLikeElem_val.comul_eq_tmul_self, TensorProduct.smul_tmul']

variable {k : Type u} {C : Type v} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Over a field, the weight subcomodule of a group-like element `c` in the regular comodule,
which is the line spanned by `c`, is one-dimensional. -/
@[simp]
theorem finrank_weightSubcomodule_self (c : GroupLike k C) :
    Module.finrank k (weightSubcomodule (M := C) c) = 1 := by
  rw [(TauCeti.Subcomodule.toSubmoduleEquiv _).finrank_eq, weightSubcomodule_toSubmodule,
    weightSpace_self_eq_span_singleton, finrank_span_singleton c.isGroupLikeElem_val.ne_zero]

/-- **Over a field, the line spanned by a group-like element is a minimal nonzero subcomodule of
the regular comodule.** -/
theorem isAtom_weightSubcomodule_self (c : GroupLike k C) :
    IsAtom (weightSubcomodule (M := C) c) := by
  have hatom : IsAtom (weightSubcomodule (M := C) c).toSubmodule := by
    rw [weightSubcomodule_toSubmodule, weightSpace_self_eq_span_singleton]
    exact Submodule.isAtom_iff_finrank_eq_one.mpr
      (finrank_span_singleton c.isGroupLikeElem_val.ne_zero)
  refine ⟨fun h ↦ hatom.1 (by rw [h, TauCeti.Subcomodule.bot_toSubmodule]), fun N hN ↦ ?_⟩
  refine TauCeti.Subcomodule.toSubmodule_eq_bot.mp (hatom.2 _ (lt_of_le_of_ne
    (TauCeti.Subcomodule.toSubmodule_le_toSubmodule.mpr hN.le) fun h ↦ hN.ne ?_))
  exact le_antisymm hN.le (TauCeti.Subcomodule.toSubmodule_le_toSubmodule.mp h.ge)

/-- Over a field, the line spanned by a group-like element is a simple comodule. -/
instance isSimpleOrder_weightSubcomodule_self (c : GroupLike k C) :
    IsSimpleOrder (TauCeti.Subcomodule k C (weightSubcomodule (M := C) c)) :=
  TauCeti.Subcomodule.isSimpleOrder_of_isAtom (isAtom_weightSubcomodule_self c)

end GroupLike

namespace TauCeti

variable {k : Type u} {C : Type v} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

namespace Comodule

variable {M : Type w} [AddCommGroup M] [Module k M] [Comodule k C M]

/-- **The simple comodules of a coalgebra spanned by its group-like elements are the lines
spanned by the group-like elements, each once.** Every simple comodule is isomorphic to the line
`k c` in the regular comodule for exactly one group-like element `c`. For a commutative Hopf
algebra this says that the simple representations of a diagonalizable group are its
characters. -/
theorem existsUnique_hom_weightSubcomodule_bijective
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤)
    [IsSimpleOrder (Subcomodule k C M)] :
    ∃! c : GroupLike k C,
      ∃ f : Hom k C M (GroupLike.weightSubcomodule (M := C) c), Function.Bijective f := by
  have hM : Module.finrank k M = 1 := finrank_eq_one_of_groupLikeSetSpan_eq_top hC
  obtain ⟨c, hc, -⟩ := existsUnique_groupLikeWeightSpace_eq_top_of_finrank_eq_one (C := C) hM
  have key (d : GroupLike k C) :
      (∃ f : Hom k C M (GroupLike.weightSubcomodule (M := C) d), Function.Bijective f) ↔ c = d :=
    exists_bijective_hom_iff_of_finrank_eq_one hM (GroupLike.finrank_weightSubcomodule_self d) hc
      (GroupLike.weightSpace_weightSubcomodule d)
  exact ⟨c, (key c).mpr rfl, fun d hd ↦ ((key d).mp hd).symm⟩

end Comodule

namespace Coalgebra

/-- **The simple coefficient spaces of a coalgebra spanned by its group-like elements are the
lines spanned by the group-like elements.** For a commutative Hopf algebra this says that the
coefficient space of a simple representation of a diagonalizable group, a character, is the line
that the character spans. -/
theorem simpleCoefficientSubmodules_eq_range_span_singleton
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤) :
    Comodule.simpleCoefficientSubmodules k C = Set.range fun c : GroupLike k C ↦ k ∙ c.val := by
  ext P
  rw [Comodule.mem_simpleCoefficientSubmodules, Set.mem_range]
  constructor
  · rintro ⟨M, hM, rfl⟩
    have := Comodule.nontrivial_of_isSimpleOrder k C M
    obtain ⟨c, hc, -⟩ :=
      Comodule.existsUnique_groupLikeWeightSpace_eq_top_of_groupLikeSetSpan_eq_top (M := M) hC
    exact ⟨c, (GroupLike.matrixCoefficientSubmodule_eq_span_singleton hc).symm⟩
  · rintro ⟨c, rfl⟩
    have : Nontrivial (GroupLike.weightSubcomodule (M := C) c) :=
      Module.nontrivial_of_finrank_eq_succ (GroupLike.finrank_weightSubcomodule_self c)
    rw [← GroupLike.matrixCoefficientSubmodule_eq_span_singleton
      (GroupLike.weightSpace_weightSubcomodule (M := C) c)]
    exact Comodule.mem_simpleCoefficientSubmodules.mp
      (Comodule.matrixCoefficientSubmodule_mem_simpleCoefficientSubmodules
        (M := GroupLike.weightSubcomodule (M := C) c))

/-- **A coalgebra over a field spanned by its group-like elements is linearly reductive.** For a
commutative Hopf algebra this says that diagonalizable groups are linearly reductive. -/
theorem isLinearlyReductive_of_groupLikeSetSpan_eq_top
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤) :
    IsLinearlyReductive.{u, v, w} k C := by
  refine IsLinearlyReductive.of_sSup_simpleCoefficientSubmodules_eq_top ?_
  rw [simpleCoefficientSubmodules_eq_range_span_singleton hC, sSup_range,
    ← Submodule.span_range_eq_iSup, Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp hC]

variable [DecidableEq (GroupLike k C)]

/-- **The algebraic Peter–Weyl theorem for a coalgebra spanned by its group-like elements.** Over
any field, such a coalgebra `C` is the direct sum over its group-like elements `c` of the spaces
`(k c)* ⊗ (k c)`, where `k c` is the line spanned by `c`, a simple subcomodule of the regular
comodule. The isomorphism sends `φ ⊗ v` in the summand of `c` to the matrix coefficient
`(φ ⊗ id) ρ(v)`, which is `φ(v) c`. For a commutative Hopf algebra this is the decomposition of
the functions on a diagonalizable group into the lines spanned by its characters. -/
def groupLikePeterWeylEquiv
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤) :
    (⨁ c : GroupLike k C, Module.Dual k (GroupLike.weightSubcomodule (M := C) c) ⊗[k]
      GroupLike.weightSubcomodule (M := C) c) ≃ₗ[k] C :=
  IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId
    (fun c : GroupLike k C ↦ GroupLike.weightSubcomodule (M := C) c)
    (isLinearlyReductive_of_groupLikeSetSpan_eq_top hC)
    (fun c d hcd f ↦ f.eq_zero_of_groupLikeWeightSpace_eq_top
      (GroupLike.weightSpace_weightSubcomodule c) (GroupLike.weightSpace_weightSubcomodule d) hcd)
    (fun c f ↦ f.exists_eq_smul_id_of_finrank_eq_one (GroupLike.finrank_weightSubcomodule_self c))
    fun S hS ↦
      have := Subcomodule.isSimpleOrder_of_isAtom hS
      have := Comodule.nontrivial_of_isSimpleOrder k C S
      (Comodule.existsUnique_hom_weightSubcomodule_bijective (M := S) hC).exists.imp
        fun _ ⟨f, hf⟩ ↦ ⟨f, Comodule.Hom.ne_zero_of_injective hf.injective⟩

/-- The Peter–Weyl isomorphism of a coalgebra spanned by its group-like elements is the assembled
coefficient map of the lines spanned by the group-like elements. -/
@[simp]
theorem coe_groupLikePeterWeylEquiv
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤) :
    ⇑(groupLikePeterWeylEquiv hC) = Comodule.directSumMatrixCoefficientTensor (R := k) (C := C)
      (fun c : GroupLike k C ↦ GroupLike.weightSubcomodule (M := C) c) :=
  IsLinearlyReductive.coe_peterWeylEquivOfForallExistsEqSmulId _ _ _ _ _

/-- The Peter–Weyl isomorphism of a coalgebra spanned by its group-like elements sends `φ ⊗ v` in
the summand of the group-like element `c` to `φ(v) c`. -/
theorem groupLikePeterWeylEquiv_lof_tmul
    (hC : Subcoalgebra.groupLikeSetSpan (R := k) (C := C) Set.univ = ⊤) (c : GroupLike k C)
    (φ : Module.Dual k (GroupLike.weightSubcomodule (M := C) c))
    (v : GroupLike.weightSubcomodule (M := C) c) :
    groupLikePeterWeylEquiv hC (DirectSum.lof k (GroupLike k C)
      (fun c ↦ Module.Dual k (GroupLike.weightSubcomodule (M := C) c) ⊗[k]
        GroupLike.weightSubcomodule (M := C) c) c (φ ⊗ₜ v)) = φ v • c.val := by
  rw [coe_groupLikePeterWeylEquiv, Comodule.directSumMatrixCoefficientTensor_lof,
    Comodule.matrixCoefficientTensor_tmul, GroupLike.matrixCoefficient_of_mem_weightSpace
      (GroupLike.weightSpace_weightSubcomodule (M := C) c ▸ Submodule.mem_top)]

end Coalgebra

end TauCeti
