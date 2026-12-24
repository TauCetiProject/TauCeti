/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.Vector
public import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Weight spaces of a comodule

Let `M` be a comodule over a coalgebra `C` over a commutative semiring. For a group-like element
`c` of `C`, its weight space is the submodule of vectors whose coaction is `m ↦ m ⊗ c`. This
file packages that submodule and its elementary functorial API. Over a domain, when `C` is
projective and `M` is torsion-free, it proves that the weight spaces belonging to distinct
group-like elements are independent. Consequently a Noetherian comodule has only finitely many
nonzero weight spaces.

The independence proof reads a coaction through all linear functionals on `C`. The `c`-weight
space is the joint eigenspace of the component endomorphisms
`Comodule.coactComponent φ`, with eigenvalue function `φ ↦ φ c`. Linear functionals separate
points when `C` is projective, so distinct group-like elements give distinct joint eigenvalue
functions.

Unlike the weight decomposition for a monoid algebra, these weight spaces need not span an
arbitrary comodule. Their finite nonzero support can be used to define permutation actions on
weights in Lie--Kolchin arguments.

## Main declarations

* `GroupLike.weightSpace`: the weight space belonging to a group-like element.
* `GroupLike.weightSpace_self_eq_span_singleton`: the weight space of a group-like element `c`
  in the regular comodule is the line spanned by `c`.
* `GroupLike.weightSubcomodule`: the weight space as a subcomodule.
* `GroupLike.weightSpace_weightSubcomodule`: the weight subcomodule of `c` has weight `c`.
* `TauCeti.Subcomodule.existsUnique_le_groupLikeWeightSpace_of_finrank_eq_one`: a line
  subcomodule lies in the weight space of a unique group-like element.
* `TauCeti.Comodule.iSupIndep_groupLikeWeightSpace`: distinct group-like weight spaces are
  independent.
* `TauCeti.Comodule.finite_setOf_groupLikeWeightSpace_ne_bot`: a Noetherian comodule has only
  finitely many nonzero group-like weight spaces.
* `TauCeti.Comodule.NonzeroGroupLikeWeight`: the group-like elements with nonzero weight space.
* `TauCeti.Comodule.natCard_nonzeroGroupLikeWeights_le_finrank`: the number of nonzero weight
  spaces is at most the dimension of the comodule.
* `TauCeti.Comodule.hasNonzeroWeightVector_iff_exists_groupLikeWeightSpace_ne_bot`: nonzero weight
  vectors are exactly nontrivial group-like weight spaces.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* T. A. Springer, *Linear Algebraic Groups*, Theorem 6.3.1.
-/

public section

open scoped TensorProduct

universe u v w x

noncomputable section

section Semiring

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]
variable [AddCommMonoid N] [Module R N] [TauCeti.Comodule R C N]

namespace GroupLike

/-- The weight space of a group-like element `c` consists of the vectors with coaction
`m ↦ m ⊗ c`. -/
def weightSpace (c : GroupLike R C) : Submodule R M :=
  LinearMap.eqLocus (TauCeti.Comodule.coact (R := R) (C := C) (M := M))
    ((TensorProduct.mk R M C).flip c.val)

/-- Membership in a group-like weight space is the corresponding coaction equation. -/
@[simp]
theorem mem_weightSpace {c : GroupLike R C} {m : M} :
    m ∈ weightSpace (M := M) c ↔
      TauCeti.Comodule.coact (R := R) (C := C) m = m ⊗ₜ[R] c.val :=
  LinearMap.mem_eqLocus

/-- **The weight space of a group-like element `c` in the regular comodule is the line spanned by
`c`.** For a coordinate Hopf algebra, the functions on which the group acts by right translation
through the character `c` are the multiples of `c`. -/
theorem weightSpace_self_eq_span_singleton (c : GroupLike R C) :
    weightSpace (M := C) c = R ∙ c.val := by
  ext x
  rw [mem_weightSpace, TauCeti.Comodule.instSelf_coact, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨Coalgebra.counit x, (TauCeti.Coalgebra.eq_counit_smul_of_comul_eq_tmul h).symm⟩,
    ?_⟩
  rintro ⟨r, rfl⟩
  rw [map_smul, c.isGroupLikeElem_val.comul_eq_tmul_self, TensorProduct.smul_tmul']

/-- A group-like weight space, regarded as a subcomodule. -/
def weightSubcomodule (c : GroupLike R C) : TauCeti.Subcomodule R C M :=
  TauCeti.Subcomodule.ofSubmodule (weightSpace (M := M) c) fun m hm => by
    refine ⟨⟨m, hm⟩ ⊗ₜ[R] c.val, ?_⟩
    rw [TensorProduct.map_tmul]
    simpa using (mem_weightSpace.mp hm).symm

/-- The underlying submodule of the group-like weight subcomodule is its weight space. -/
@[simp]
theorem weightSubcomodule_toSubmodule (c : GroupLike R C) :
    (weightSubcomodule (M := M) c).toSubmodule = weightSpace (M := M) c :=
  TauCeti.Subcomodule.ofSubmodule_carrier _ _

/-- Membership in the group-like weight subcomodule is the corresponding coaction equation. -/
@[simp]
theorem mem_weightSubcomodule {c : GroupLike R C} {m : M} :
    m ∈ weightSubcomodule (M := M) c ↔
      TauCeti.Comodule.coact (R := R) (C := C) m = m ⊗ₜ[R] c.val :=
  mem_weightSpace

/-- The weight subcomodule of a group-like element `c` has weight `c`: with its inherited
coaction, all its vectors are weight vectors of weight `c`. -/
@[simp]
theorem weightSpace_weightSubcomodule [Module.Flat R C] (c : GroupLike R C) :
    weightSpace (M := weightSubcomodule (M := M) c) c = ⊤ := by
  refine eq_top_iff.mpr fun n _ ↦ mem_weightSpace.mpr ?_
  refine Module.Flat.rTensor_preserves_injective_linearMap
    (SMulMemClass.subtype (weightSubcomodule (M := M) c)) Subtype.val_injective ?_
  rw [TauCeti.Subcomodule.subtype_rTensor_coact, LinearMap.rTensor_tmul,
    SMulMemClass.subtype_apply, mem_weightSubcomodule.mp n.property]

end GroupLike

namespace TauCeti.Comodule

/-- The group-like elements whose weight space in a comodule is nonzero. -/
abbrev NonzeroGroupLikeWeight (R : Type u) (C : Type v) (M : Type w)
    [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [AddCommMonoid M] [Module R M] [Comodule R C M] :=
  {c : GroupLike R C // _root_.GroupLike.weightSpace (M := M) c ≠ ⊥}

/-- A comodule morphism preserves every group-like weight space. -/
theorem Hom.map_mem_groupLikeWeightSpace (f : Hom R C M N) {c : GroupLike R C} {m : M}
    (hm : m ∈ _root_.GroupLike.weightSpace (M := M) c) :
    f m ∈ _root_.GroupLike.weightSpace (M := N) c := by
  rw [_root_.GroupLike.mem_weightSpace] at hm ⊢
  rw [← f.map_coact_apply, hm, TensorProduct.map_tmul]
  rfl

/-- A comodule morphism maps each group-like weight space into the same weight space. -/
theorem Hom.map_groupLikeWeightSpace_le (f : Hom R C M N) (c : GroupLike R C) :
    (_root_.GroupLike.weightSpace (M := M) c).map f.toLinearMap ≤
      _root_.GroupLike.weightSpace (M := N) c := by
  rintro _ ⟨m, hm, rfl⟩
  exact f.map_mem_groupLikeWeightSpace hm

/-- An injective comodule morphism carries a nonzero weight vector to a nonzero weight vector of
the same weight. -/
theorem hasNonzeroWeightVector_of_injective (f : Hom R C M N) (hf : Function.Injective f)
    (hM : HasNonzeroWeightVector R C M) : HasNonzeroWeightVector R C N := by
  obtain ⟨v, c, hv, hc, hvc⟩ := hasNonzeroWeightVector_iff.mp hM
  exact hasNonzeroWeightVector_iff.mpr ⟨f v, c, fun h ↦ hv (hf (h.trans (map_zero f).symm)), hc,
    _root_.GroupLike.mem_weightSpace.mp (f.map_mem_groupLikeWeightSpace (c := ⟨c, hc⟩)
      (_root_.GroupLike.mem_weightSpace.mpr hvc))⟩

/-- A comodule has a nonzero weight vector exactly when one of its group-like weight spaces is
nonzero. -/
theorem hasNonzeroWeightVector_iff_exists_groupLikeWeightSpace_ne_bot :
    HasNonzeroWeightVector R C M ↔
      ∃ c : GroupLike R C, _root_.GroupLike.weightSpace (M := M) c ≠ ⊥ := by
  rw [hasNonzeroWeightVector_iff]
  constructor
  · rintro ⟨m, c, hm, hc, hcoact⟩
    refine ⟨⟨c, hc⟩, ?_⟩
    exact (_root_.GroupLike.weightSpace (M := M) ⟨c, hc⟩).ne_bot_iff.mpr
      ⟨m, _root_.GroupLike.mem_weightSpace.mpr hcoact, hm⟩
  · rintro ⟨c, hc⟩
    obtain ⟨m, hm, hm0⟩ :=
      (_root_.GroupLike.weightSpace (M := M) c).ne_bot_iff.mp hc
    exact ⟨m, c.val, hm0, c.isGroupLikeElem_val, _root_.GroupLike.mem_weightSpace.mp hm⟩

end TauCeti.Comodule

end Semiring

namespace GroupLike

section Bialgebra

variable {R : Type u} {C : Type v} {M : Type w}
variable [CommSemiring R] [Semiring C] [Bialgebra R C]
variable [AddCommMonoid M] [Module R M] [TauCeti.Comodule R C M]

/-- Over a bialgebra, the weight subcomodule of the group-like element `1` is the fixed
subcomodule. -/
theorem weightSubcomodule_one :
    weightSubcomodule (M := M) (1 : GroupLike R C) = TauCeti.Comodule.fixedSubcomodule R C M :=
  TauCeti.Subcomodule.ext fun m ↦ by
    rw [mem_weightSubcomodule, TauCeti.Comodule.mem_fixedSubcomodule, val_one]

end Bialgebra

end GroupLike

namespace TauCeti

namespace Comodule

section Projective

variable {k : Type u} {C : Type v} {M : Type w}
variable [CommSemiring k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
variable [Module.Projective k C]
variable [AddCommMonoid M] [Module k M] [Comodule k C M]

/-- A vector has weight `c` exactly when every component of its coaction has eigenvalue obtained
by evaluating the component functional at `c`. -/
theorem mem_groupLikeWeightSpace_iff_forall_coactComponent_eq_smul
    {c : GroupLike k C} {m : M} :
    m ∈ _root_.GroupLike.weightSpace (M := M) c ↔
      ∀ φ : Module.Dual k C,
        coactComponent (R := k) (C := C) (M := M) φ m = φ c.val • m := by
  constructor
  · intro hm φ
    rw [coactComponent_apply, _root_.GroupLike.mem_weightSpace.mp hm,
      _root_.LinearMap.tensorComponent_tmul]
  · intro hm
    rw [_root_.GroupLike.mem_weightSpace]
    apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
    intro φ
    rw [← coactComponent_apply, hm φ, _root_.LinearMap.tensorComponent_tmul]

end Projective

end Comodule

end TauCeti

namespace TauCeti.Subcomodule

variable {k C M : Type*} [Field k] [AddCommMonoid C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M] [Comodule k C M]

/-- A one-dimensional subcomodule lies in the weight space of a unique group-like element.
For a coordinate Hopf algebra, this is the character by which the group acts on the line. -/
theorem existsUnique_le_groupLikeWeightSpace_of_finrank_eq_one
    (L : Subcomodule k C M) (hL : Module.finrank k L.toSubmodule = 1) :
    ∃! χ : GroupLike k C, L.toSubmodule ≤ χ.weightSpace (M := M) := by
  have hL0 : L.toSubmodule ≠ ⊥ := (Submodule.isAtom_iff_finrank_eq_one.mpr hL).ne_bot
  obtain ⟨v, hv, hv0⟩ := L.toSubmodule.ne_bot_iff.mp hL0
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hL hv hv0
  obtain ⟨c, hc, hcoact⟩ :=
    Comodule.exists_isGroupLikeElem_coact_eq_tmul_of_toSubmodule_eq_span L hv0 hspan
  refine ⟨⟨c, hc⟩, ?_, ?_⟩
  · intro x hx
    rw [GroupLike.mem_weightSpace]
    exact Comodule.coact_eq_tmul_of_mem_span hcoact (hspan ▸ hx)
  · intro χ hχ
    apply GroupLike.val_injective
    exact Comodule.eq_of_coact_eq_tmul hv0 (GroupLike.mem_weightSpace.mp (hχ hv)) hcoact

end TauCeti.Subcomodule

namespace GroupLike

section RingProjective

variable {k : Type u} {C : Type v} {M : Type w}
variable [CommRing k] [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [Module.Projective k C]
variable [AddCommGroup M] [Module k M] [TauCeti.Comodule k C M]

/-- A group-like weight space is the joint eigenspace of all components of the coaction. -/
theorem weightSpace_eq_iInf_eigenspace (c : GroupLike k C) :
    weightSpace (M := M) c =
      ⨅ φ : Module.Dual k C,
        Module.End.eigenspace (TauCeti.Comodule.coactComponent (R := k) (C := C) (M := M) φ)
          (φ c.val) := by
  ext m
  rw [TauCeti.Comodule.mem_groupLikeWeightSpace_iff_forall_coactComponent_eq_smul]
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

end RingProjective


end GroupLike

namespace TauCeti

namespace Comodule

section Domain

variable {k : Type u} {C : Type v} {M : Type w}
variable [CommRing k] [IsDomain k] [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [Module.Projective k C] [AddCommGroup M] [Module k M] [Module.IsTorsionFree k M]
variable [Comodule k C M]

/-- The group-like weight spaces of a torsion-free comodule over a domain are
supremum-independent. -/
theorem iSupIndep_groupLikeWeightSpace :
    iSupIndep (_root_.GroupLike.weightSpace (M := M) : GroupLike k C → Submodule k M) := by
  have h := iSupIndep_iInf_eigenspace
    (fun φ : Module.Dual k C ↦
      (coactComponent (R := k) (C := C) (M := M) φ : Module.End k M))
  have hEval :
      Function.Injective (fun c : GroupLike k C ↦ fun φ : Module.Dual k C ↦ φ c.val) := by
    intro c d hcd
    apply GroupLike.val_injective
    apply Module.eval_apply_injective k
    ext φ
    exact congrFun hcd φ
  have hc := h.comp hEval
  have hfamily :
      ((fun χ : Module.Dual k C → k ↦
        ⨅ φ : Module.Dual k C,
          Module.End.eigenspace (coactComponent (R := k) (C := C) (M := M) φ) (χ φ)) ∘
          fun c : GroupLike k C ↦ fun φ : Module.Dual k C ↦ φ c.val) =
        (_root_.GroupLike.weightSpace (M := M) : GroupLike k C → Submodule k M) := by
    funext c
    exact (_root_.GroupLike.weightSpace_eq_iInf_eigenspace c).symm
  rw [hfamily] at hc
  exact hc

/-- A family of group-like weight spaces with finitely generated supremum has finite support. -/
theorem finite_setOf_groupLikeWeightSpace_ne_bot_of_fg
    (hfg : (⨆ c : GroupLike k C, _root_.GroupLike.weightSpace (M := M) c).FG) :
    {c : GroupLike k C | _root_.GroupLike.weightSpace (M := M) c ≠ ⊥}.Finite :=
  iSupIndep_groupLikeWeightSpace.finite_ne_bot_of_fg hfg

/-- A Noetherian comodule has only finitely many nonzero group-like weight spaces. -/
theorem finite_setOf_groupLikeWeightSpace_ne_bot [IsNoetherian k M] :
    {c : GroupLike k C | _root_.GroupLike.weightSpace (M := M) c ≠ ⊥}.Finite :=
  finite_setOf_groupLikeWeightSpace_ne_bot_of_fg (IsNoetherian.noetherian _)

/-- The nonzero group-like weights of a Noetherian comodule form a finite type. -/
noncomputable instance instFiniteNonzeroGroupLikeWeight [IsNoetherian k M] :
    Finite (NonzeroGroupLikeWeight k C M) :=
  finite_setOf_groupLikeWeightSpace_ne_bot.to_subtype

end Domain

section Field

variable {k : Type u} {C : Type v} {M : Type w}
variable [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [AddCommGroup M] [Module k M] [Comodule k C M]

/-- The number of nonzero group-like weight spaces of a finite-dimensional comodule is at most
the dimension of the comodule. -/
theorem natCard_nonzeroGroupLikeWeights_le_finrank [FiniteDimensional k M] :
    Nat.card (NonzeroGroupLikeWeight k C M) ≤ Module.finrank k M := by
  let _ : Fintype (NonzeroGroupLikeWeight k C M) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact iSupIndep.subtype_ne_bot_le_finrank (R := k) (M := M)
    iSupIndep_groupLikeWeightSpace

end Field

end Comodule

end TauCeti

end
