/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.FormalCharacter
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Formal characters from a weight basis

A basis of simultaneous eigenvectors makes a module over a Lie algebra triangularizable, over every
commutative ring (`Module.Basis.isTriangularizable_of_weight_basis`). For a nilpotent Lie algebra
over a reduced commutative ring, such a basis makes honest and generalized weight spaces agree. Over
a domain, the weights of the module are exactly the weights of the basis vectors
(`Module.Basis.genWeightSpace_ne_bot_iff_of_weight_basis`). Over a field, a finite such
basis expresses the formal character as the sum of the corresponding group-algebra basis
elements, counting repeated weights with their multiplicities. If these weights are pairwise
distinct, each occurring weight space is a line and each weight has coefficient one. In every
case the support of the character, the weight diagram, is the set of basis weights.

These results connect explicit diagonal actions, such as the exterior model of spinors, to
`TauCeti.formalCharacter` without requiring algebraic closedness or characteristic zero.
-/

public section

open LieModule Module

namespace Module.Basis

universe u v w t

section CommRing

variable {R : Type u} [CommRing R] {L : Type v} [LieRing L] [LieAlgebra R L]
  {M : Type w} [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] {ι : Type t}
  (b : Module.Basis ι R M) {μ : ι → Module.Dual R L}
  (hb : ∀ i x, ⁅x, b i⁆ = μ i x • b i)

include hb

/-- The hypothesis on a basis of weight vectors, for the endomorphisms by which `L` acts. -/
private theorem toEnd_apply_basis (i : ι) (x : L) : toEnd R L M x (b i) = μ i x • b i := by
  rw [toEnd_apply_apply, hb]

/-- A module with a basis of weight vectors is triangularizable: every basis vector is an
eigenvector of each element of `L`. -/
theorem isTriangularizable_of_weight_basis : IsTriangularizable R L M where
  maxGenEigenspace_eq_top x :=
    eq_top_mono (iSup_mono fun _ => Module.End.eigenspace_le_maxGenEigenspace)
      (b.iSup_eigenspace_eq_top (f := toEnd R L M x) (a := fun i => μ i x) fun i =>
        b.toEnd_apply_basis hb i x)

/-- The weight of a basis vector is a weight of the module: its generalized weight space contains
that basis vector. -/
theorem genWeightSpace_ne_bot_of_weight_basis [Nontrivial R] [LieRing.IsNilpotent L] (i : ι) :
    genWeightSpace M (μ i : L → R) ≠ ⊥ := by
  rw [ne_eq, LieSubmodule.eq_bot_iff, not_forall]
  exact ⟨b i, fun h => b.ne_zero i (h (weightSpace_le_genWeightSpace M _
    ((mem_weightSpace _ _).mpr (hb i))))⟩

/-- With distinct basis weights, the weight space at a basis weight is its basis-vector line. -/
theorem weightSpace_eq_span_singleton_of_weight_basis [NoZeroDivisors R]
    (hμ : Function.Injective μ) (i : ι) :
    (weightSpace M (μ i : L → R)).toSubmodule = R ∙ b i := by
  rw [toSubmodule_weightSpace, b.iInf_eigenspace_eq_span_image (f := toEnd R L M)
    (a := fun i => (μ i : L → R)) (b.toEnd_apply_basis hb)]
  simp [DFunLike.coe_injective.eq_iff, hμ.eq_iff]

end CommRing

section Reduced

variable {R : Type u} [CommRing R] [IsReduced R] {L : Type v} [LieRing L] [LieAlgebra R L]
  [LieRing.IsNilpotent L] {M : Type w} [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] {ι : Type t}
  (b : Module.Basis ι R M) {μ : ι → Module.Dual R L}
  (hb : ∀ i x, ⁅x, b i⁆ = μ i x • b i)

include hb

/-- For a nilpotent Lie algebra over a reduced commutative ring, a basis of weight vectors
makes generalized weight spaces equal to honest weight spaces. -/
theorem genWeightSpace_eq_weightSpace_of_weight_basis (χ : L → R) :
    genWeightSpace M χ = weightSpace M χ := by
  refine le_antisymm (fun m hm => ?_) (weightSpace_le_genWeightSpace M χ)
  rw [mem_genWeightSpace] at hm
  rw [mem_weightSpace]
  intro x
  let f := toEnd R L M x - χ x • 1
  have hf (i : ι) : f (b i) = (μ i x - χ x) • b i := by
    simp [f, hb, sub_smul]
  have hpow (n : ℕ) (m : M) (i : ι) :
      b.repr ((f ^ n) m) i = (μ i x - χ x) ^ n * b.repr m i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, b.repr_apply_eq_mul_of_apply_eq_smul b hf, ih,
        pow_succ', mul_assoc]
  obtain ⟨n, hn⟩ := hm x
  have hcoord (i : ι) : (μ i x - χ x) * b.repr m i = 0 := by
    have hz : (μ i x - χ x) ^ n * b.repr m i = 0 := by
      rw [← hpow, hn, map_zero, zero_apply]
    apply eq_zero_of_pow_eq_zero (n := n + 1)
    calc
      ((μ i x - χ x) * b.repr m i) ^ (n + 1) =
          ((μ i x - χ x) ^ n * b.repr m i) *
            ((μ i x - χ x) * b.repr m i ^ n) := by
              rw [mul_pow, pow_succ, pow_succ]
              ring
      _ = 0 := by rw [hz, zero_mul]
  have hfm : f m = 0 := by
    apply b.repr.injective
    ext i
    simpa only [pow_one, map_zero, zero_apply] using
      (hpow 1 m i).trans (by simpa only [pow_one] using hcoord i)
  simpa [f, sub_eq_zero] using hfm

end Reduced

section NoZeroDivisors

variable {R : Type u} [CommRing R] [NoZeroDivisors R] {L : Type v} [LieRing L] [LieAlgebra R L]
  [LieRing.IsNilpotent L] {M : Type w} [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] {ι : Type t}
  (b : Module.Basis ι R M) {μ : ι → Module.Dual R L}
  (hb : ∀ i x, ⁅x, b i⁆ = μ i x • b i)

include hb

/-- **The weights of a module with a basis of weight vectors are the basis weights.** The
generalized weight space at `χ` is nonzero exactly when `χ` is the weight of some basis vector. -/
theorem genWeightSpace_ne_bot_iff_of_weight_basis [Nontrivial R] (χ : L → R) :
    genWeightSpace M χ ≠ ⊥ ↔ ∃ i, (μ i : L → R) = χ := by
  rw [b.genWeightSpace_eq_weightSpace_of_weight_basis hb, ne_eq,
    ← LieSubmodule.toSubmodule_eq_bot, toSubmodule_weightSpace,
    b.iInf_eigenspace_eq_span_image (f := toEnd R L M) (a := fun i => (μ i : L → R))
      (b.toEnd_apply_basis hb)]
  simp [Submodule.span_eq_bot, b.ne_zero]

/-- A basis of weight vectors gives linear generalized weights vanishing on brackets. -/
theorem linearWeights_of_weight_basis : LinearWeights R L M := by
  cases subsingleton_or_nontrivial R
  · exact ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ => Subsingleton.elim _ _⟩
  have := b.isTorsionFree
  refine ⟨fun χ hχ => ?_, fun χ hχ => ?_, fun χ hχ x y => ?_⟩ <;>
    obtain ⟨i, rfl⟩ := (b.genWeightSpace_ne_bot_iff_of_weight_basis hb χ).mp hχ
  · exact map_add (μ i)
  · exact map_smul (μ i)
  · refine (smul_eq_zero.mp ?_).resolve_right (b.ne_zero i)
    rw [← hb, lie_lie, hb, hb, lie_smul, lie_smul, hb, hb, smul_comm, sub_self]

end NoZeroDivisors

section Field

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [LieRing.IsNilpotent L] {M : Type w} [AddCommGroup M] [Module K M]
  [LieRingModule L M] [LieModule K L M] {ι : Type t}
  (b : Module.Basis ι K M) {μ : ι → Module.Dual K L}
  (hb : ∀ i x, ⁅x, b i⁆ = μ i x • b i)

include hb

variable [Fintype ι]

/-- The formal character of a module with a finite basis of weight vectors is the sum of
those weights, counting repeated weights with their multiplicities. -/
theorem formalCharacter_eq_sum_single_of_weight_basis :
    letI := b.finiteDimensional_of_finite
    letI := b.linearWeights_of_weight_basis hb
    TauCeti.formalCharacter K L M = ∑ i, AddMonoidAlgebra.single (μ i) (1 : ℤ) := by
  let _ := b.finiteDimensional_of_finite
  let _ := b.linearWeights_of_weight_basis hb
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun χ => ?_)
  rw [TauCeti.formalCharacter_coeff,
    b.genWeightSpace_eq_weightSpace_of_weight_basis hb, ← LieSubmodule.finrank_toSubmodule]
  have hspace : (weightSpace M (χ : L → K)).toSubmodule =
      Submodule.span K (b '' {i | μ i = χ}) := by
    refine le_antisymm (fun m hm => ?_) (Submodule.span_le.mpr ?_)
    · apply b.mem_span_image.mpr
      intro i hi
      by_contra hne
      have hne' : (μ i : L → K) ≠ χ := fun h => hne (DFunLike.coe_injective h)
      exact Finsupp.mem_support_iff.mp hi
        (b.repr_eq_zero_of_weight_ne (f := toEnd K L M)
          (a := fun i => (μ i : L → K)) hb ((mem_weightSpace _ _).mp hm) hne')
    · rintro _ ⟨i, hi, rfl⟩
      exact (mem_weightSpace _ _).mpr (by
        simpa only [Set.mem_ofPred_eq.mp hi] using hb i)
  rw [hspace, Set.image_eq_range]
  have hlin : LinearIndependent K (fun i : ({i | μ i = χ} : Set ι) => b i) :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [finrank_span_eq_card hlin]
  simp [Fintype.card_subtype, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, eq_comm]

omit [Fintype ι] in
/-- The weight diagram of a module with a finite basis of weight vectors: the support of its
formal character is the set of weights of the basis vectors. -/
theorem coe_support_formalCharacter_of_weight_basis [Finite ι] :
    letI := b.finiteDimensional_of_finite
    letI := b.linearWeights_of_weight_basis hb
    ((TauCeti.formalCharacter K L M).coeff.support : Set (Module.Dual K L)) = Set.range μ := by
  let _ := b.finiteDimensional_of_finite
  let _ := b.linearWeights_of_weight_basis hb
  let _ := Fintype.ofFinite ι
  classical
  ext χ
  rw [b.formalCharacter_eq_sum_single_of_weight_basis hb]
  simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.filter_eq_empty_iff, eq_comm (a := χ)]

end Field

end Module.Basis
