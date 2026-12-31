/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Analysis.CStarAlgebra.Module.CountablyGenerated
public import TauCeti.Analysis.CStarAlgebra.Module.Graded

/-!
# Kasparov cycles

Let `(A, α)` be a graded `⋆`-algebra and `(B, β)` a graded C⋆-algebra. A *Kasparov cycle* on a
Hilbert C⋆-module `E` over `B` consists of a grading `S` of `E` over `(B, β)`, a graded
`⋆`-homomorphism `φ : A → L_B(E)` and an odd adjointable operator `F` on `E` such that, for every
homogeneous `a : A`, the operators

* `F φ(a) - (-1)^(deg a) φ(a) F`,
* `(F² - 1) φ(a)`,
* `(F - F*) φ(a)`

are module-compact; `E` is required to be countably generated. The sign of the first condition is
the grading automorphism `α`: on homogeneous elements `(-1)^(deg a) φ(a) = φ(α a)`, and the
condition is linear in `a`, so it reads `F φ(a) - φ(α a) F ∈ K_B(E)` for all `a`
(`TauCeti.KasparovCycle.mul_rep_sub_rep_mul_mem_iff_homogeneous`). A cycle is *degenerate* when
the three operators vanish.

Following `TauCeti.Analysis.CStarAlgebra.Module.Adjointable`, the coefficient action is written on
the left. The cycles for `KK(A, B)` live on right Hilbert `B`-modules, which are the modules over
`Bᵐᵒᵖ` graded by `StarGrading.op`. Separability of `A` and σ-unitality of `B`, which the groups
`KK(A, B)` assume, play no part in the constructions of this file.

## Main declarations

* `TauCeti.KasparovCycle α β E`: Kasparov cycles on `E`.
* `TauCeti.KasparovCycle.rep_mul_op_sub_star_mem`, `rep_mul_op_mul_self_sub_one_mem`: the last
  two conditions with the representation on the left.
* `TauCeti.KasparovCycle.IsDegenerate`: degenerate cycles.
* `TauCeti.KasparovCycle.ofCompact`: the cycle with the zero operator of a representation by
  module-compact operators; by `rep_mem_compactOperator_of_op_eq_zero` these are all the cycles
  with the zero operator.
* `TauCeti.KasparovCycle.zero`: the cycle on a zero module.
* `TauCeti.KasparovCycle.opposite`: the cycle `(Eᵒᵖ, φ ∘ α, -F)` with the opposite grading.
* `TauCeti.KasparovCycle.perturb`: perturbation of `F` by an odd operator that is module-compact
  after multiplication by the representation, and `TauCeti.KasparovCycle.selfAdjointPart`: the
  cycle with the self-adjoint operator `ℜ F = (F + F*) / 2`.
* `TauCeti.KasparovCycle.comap`: restriction along a graded `⋆`-homomorphism into `A`.
* `TauCeti.KasparovCycle.map` and `TauCeti.KasparovCycle.IsUnitarilyEquivalent`: transport along
  a module unitary, and unitary equivalence of cycles on possibly different modules, with the
  criterion `TauCeti.KasparovCycle.isUnitarilyEquivalent_of_eqOn` on a determining set of vectors.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Definition 17.1.1.
-/

public section

open CStarModule
open scoped ComplexStarModule

namespace TauCeti

variable {A A' B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalRing A'] [StarRing A'] [Module ℂ A']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {α : StarGrading A} {α' : StarGrading A'} {β : StarGrading B} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul B F] [CStarModule B F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul B G] [CStarModule B G]

variable (α β E) in
/-- A Kasparov cycle for the graded algebras `(A, α)` and `(B, β)` on the Hilbert C⋆-module `E`
over `B`: a grading of the countably generated module `E`, a graded representation `φ` of `A` by
adjointable operators, and an odd adjointable operator `F` such that the graded commutator
`F φ(a) - φ(α a) F` and the operators `(F² - 1) φ(a)` and `(F - F*) φ(a)` are module-compact for
all `a : A`. -/
@[ext]
structure KasparovCycle where
  /-- The grading of the module. -/
  grading : CStarModuleGrading β E
  /-- The representation of `A` on the module. -/
  rep : A →⋆ₙₐ[ℂ] AdjointableMap B E E
  /-- The operator of the cycle. -/
  op : AdjointableMap B E E
  /-- The module is countably generated. -/
  isCountablyGenerated : IsCountablyGenerated B E
  /-- The representation is graded. -/
  isGradedHom_rep : α.IsGradedHom grading.operatorGrading rep
  /-- The operator is odd. -/
  op_mem_odd : op ∈ grading.operatorGrading.odd
  /-- The operator commutes with the representation, in the graded sense, modulo module-compact
  operators. -/
  op_mul_rep_sub_mem (a : A) : op * rep a - rep (α a) * op ∈ AdjointableMap.compactOperator B E E
  /-- The square of the operator is `1` modulo module-compact operators, on the range of the
  representation. -/
  op_mul_self_sub_one_mul_rep_mem (a : A) :
    (op * op - 1) * rep a ∈ AdjointableMap.compactOperator B E E
  /-- The operator is self-adjoint modulo module-compact operators, on the range of the
  representation. -/
  op_sub_star_mul_rep_mem (a : A) :
    (op - star op) * rep a ∈ AdjointableMap.compactOperator B E E

namespace KasparovCycle

open AdjointableMap

/-- **The graded commutator on homogeneous elements.** For an additive `φ`, the condition
`F φ(a) - φ(α a) F ∈ K_B(E)` for all `a` amounts to `F φ(a) - φ(a) F ∈ K_B(E)` for even `a` and
`F φ(a) + φ(a) F ∈ K_B(E)` for odd `a`. -/
theorem mul_rep_sub_rep_mul_mem_iff_homogeneous {𝓕 : Type*} [FunLike 𝓕 A (AdjointableMap B E E)]
    [AddMonoidHomClass 𝓕 A (AdjointableMap B E E)] {φ : 𝓕} {T : AdjointableMap B E E} :
    (∀ a, T * φ a - φ (α a) * T ∈ compactOperator B E E) ↔
      (∀ a ∈ α.even, T * φ a - φ a * T ∈ compactOperator B E E) ∧
        ∀ a ∈ α.odd, T * φ a + φ a * T ∈ compactOperator B E E := by
  refine ⟨fun h ↦ ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, fun ⟨h₀, h₁⟩ a ↦ ?_⟩
  · simpa only [StarGrading.mem_even.1 ha] using h a
  · simpa only [StarGrading.mem_odd.1 ha, map_neg, neg_mul, sub_neg_eq_add] using h a
  · have h := add_mem (h₀ _ (α.evenPart_mem_even a)) (h₁ _ (α.oddPart_mem_odd a))
    convert h using 1
    conv_lhs => rw [← α.evenPart_add_oddPart a]
    simp only [map_add, StarGrading.map_evenPart, StarGrading.map_oddPart, map_neg]
    noncomm_ring

variable (P : KasparovCycle α β E)

/-- The grading operator of a cycle intertwines the representation through `α`:
`S (φ(a) x) = φ(α a) (S x)`. -/
theorem grading_rep_apply (a : A) (x : E) :
    P.grading (P.rep a x) = P.rep (α a) (P.grading x) := by
  rw [P.isGradedHom_rep.map_apply, CStarModuleGrading.operatorGrading_apply,
    CStarModuleGrading.apply_apply]

/-- The grading operator of a cycle anticommutes with its operator. -/
theorem grading_op_apply (x : E) : P.grading (P.op x) = -P.op (P.grading x) := by
  rw [CStarModuleGrading.mem_odd_operatorGrading_iff.1 P.op_mem_odd, neg_neg]

/-- The graded commutator of a cycle, with the grading automorphism on the other factor. -/
theorem op_mul_rep_sub_mem' (a : A) :
    P.op * P.rep (α a) - P.rep a * P.op ∈ compactOperator B E E := by
  simpa using P.op_mul_rep_sub_mem (α a)

/-- The condition on `F - F*` with the representation on the left: `φ(a) (F - F*)` is
module-compact. -/
theorem rep_mul_op_sub_star_mem (a : A) :
    P.rep a * (P.op - star P.op) ∈ compactOperator B E E := by
  have h := neg_mem (star_mem_compactOperator_iff.2 (P.op_sub_star_mul_rep_mem (star a)))
  convert h using 1
  rw [star_mul, star_sub, star_star, ← map_star, star_star]
  noncomm_ring

/-- The condition on `F² - 1` with the representation on the left: `φ(a) (F² - 1)` is
module-compact. -/
theorem rep_mul_op_mul_self_sub_one_mem (a : A) :
    P.rep a * (P.op * P.op - 1) ∈ compactOperator B E E := by
  have h := sub_mem (sub_mem (P.op_mul_self_sub_one_mul_rep_mem a)
    (comp_mem_compactOperator_left P.op (P.op_mul_rep_sub_mem a)))
      (comp_mem_compactOperator_right (P.op_mul_rep_sub_mem' a) P.op)
  convert h using 1
  simp only [← mul_def]
  noncomm_ring

/-! ### Degenerate cycles -/

/-- A Kasparov cycle is degenerate when the three operators required to be module-compact
vanish. -/
@[mk_iff]
structure IsDegenerate : Prop where
  /-- The operator of a degenerate cycle commutes with the representation, in the graded sense. -/
  op_mul_rep (a : A) : P.op * P.rep a = P.rep (α a) * P.op
  /-- The square of the operator of a degenerate cycle is `1` on the range of the
  representation. -/
  op_mul_self_mul_rep (a : A) : P.op * P.op * P.rep a = P.rep a
  /-- The operator of a degenerate cycle is self-adjoint on the range of the representation. -/
  star_op_mul_rep (a : A) : star P.op * P.rep a = P.op * P.rep a

/-- A cycle is degenerate if and only if the three operators required to be module-compact
vanish. -/
theorem isDegenerate_iff_eq_zero : P.IsDegenerate ↔
    (∀ a, P.op * P.rep a - P.rep (α a) * P.op = 0) ∧
      (∀ a, (P.op * P.op - 1) * P.rep a = 0) ∧ ∀ a, (P.op - star P.op) * P.rep a = 0 := by
  simp only [isDegenerate_iff, sub_mul, one_mul, sub_eq_zero, eq_comm (a := star P.op * _)]

variable (S : CStarModuleGrading β E) (φ : A →⋆ₙₐ[ℂ] AdjointableMap B E E)
  (T : AdjointableMap B E E)

/-- The degenerate cycle of a graded representation `φ` and an odd operator `T` that commutes with
`φ` in the graded sense and is a self-adjoint unitary on the range of `φ`. -/
def ofDegenerate (hE : IsCountablyGenerated B E) (hφ : α.IsGradedHom S.operatorGrading φ)
    (hT : T ∈ S.operatorGrading.odd) (hc : ∀ a, T * φ a = φ (α a) * T)
    (hsq : ∀ a, T * T * φ a = φ a) (hsa : ∀ a, star T * φ a = T * φ a) :
    KasparovCycle α β E where
  grading := S
  rep := φ
  op := T
  isCountablyGenerated := hE
  isGradedHom_rep := hφ
  op_mem_odd := hT
  op_mul_rep_sub_mem a := by rw [hc, sub_self]; exact zero_mem _
  op_mul_self_sub_one_mul_rep_mem a := by rw [sub_mul, hsq, one_mul, sub_self]; exact zero_mem _
  op_sub_star_mul_rep_mem a := by rw [sub_mul, hsa, sub_self]; exact zero_mem _

section OfDegenerate

variable {S φ T} (hE : IsCountablyGenerated B E) (hφ : α.IsGradedHom S.operatorGrading φ)
    (hT : T ∈ S.operatorGrading.odd) (hc : ∀ a, T * φ a = φ (α a) * T)
    (hsq : ∀ a, T * T * φ a = φ a) (hsa : ∀ a, star T * φ a = T * φ a)

@[simp]
theorem grading_ofDegenerate : (ofDegenerate S φ T hE hφ hT hc hsq hsa).grading = S := (rfl)

@[simp]
theorem rep_ofDegenerate : (ofDegenerate S φ T hE hφ hT hc hsq hsa).rep = φ := (rfl)

@[simp]
theorem op_ofDegenerate : (ofDegenerate S φ T hE hφ hT hc hsq hsa).op = T := (rfl)

theorem isDegenerate_ofDegenerate : (ofDegenerate S φ T hE hφ hT hc hsq hsa).IsDegenerate :=
  ⟨hc, hsq, hsa⟩

variable {P} in
/-- A degenerate cycle is the cycle `ofDegenerate` of its grading, representation and operator. -/
theorem IsDegenerate.eq_ofDegenerate (hP : P.IsDegenerate) :
    P = ofDegenerate P.grading P.rep P.op P.isCountablyGenerated P.isGradedHom_rep P.op_mem_odd
      hP.op_mul_rep hP.op_mul_self_mul_rep hP.star_op_mul_rep :=
  (rfl)

end OfDegenerate

/-- The cycle with the zero operator of a graded representation by module-compact operators. -/
def ofCompact (hE : IsCountablyGenerated B E) (hφ : α.IsGradedHom S.operatorGrading φ)
    (hK : ∀ a, φ a ∈ compactOperator B E E) : KasparovCycle α β E where
  grading := S
  rep := φ
  op := 0
  isCountablyGenerated := hE
  isGradedHom_rep := hφ
  op_mem_odd := zero_mem _
  op_mul_rep_sub_mem a := by simp
  op_mul_self_sub_one_mul_rep_mem a := by simpa using hK a
  op_sub_star_mul_rep_mem a := by simp

section OfCompact

variable {S φ} (hE : IsCountablyGenerated B E) (hφ : α.IsGradedHom S.operatorGrading φ)
    (hK : ∀ a, φ a ∈ compactOperator B E E)

@[simp]
theorem grading_ofCompact : (ofCompact S φ hE hφ hK).grading = S := (rfl)

@[simp]
theorem rep_ofCompact : (ofCompact S φ hE hφ hK).rep = φ := (rfl)

@[simp]
theorem op_ofCompact : (ofCompact S φ hE hφ hK).op = 0 := (rfl)

/-- The cycle with the zero operator is degenerate only for the zero representation. -/
@[simp]
theorem isDegenerate_ofCompact_iff : (ofCompact S φ hE hφ hK).IsDegenerate ↔ φ = 0 := by
  refine ⟨fun h ↦ NonUnitalStarAlgHom.ext fun a ↦ ?_, fun h ↦ ?_⟩
  · simpa using (h.op_mul_self_mul_rep a).symm
  · subst h
    exact ⟨fun a ↦ by simp, fun a ↦ by simp, fun a ↦ by simp⟩

end OfCompact

/-- The zero operator is the operator of a cycle only if the algebra acts by module-compact
operators, because `(0² - 1) φ(a) = -φ(a)`. -/
theorem rep_mem_compactOperator_of_op_eq_zero (h : P.op = 0) (a : A) :
    P.rep a ∈ compactOperator B E E := by
  simpa [h] using P.op_mul_self_sub_one_mul_rep_mem a

/-- The cycle on a zero module. -/
def zero [Subsingleton E] : KasparovCycle α β E :=
  ofDegenerate
    { toLinearMap := LinearMap.id
      apply_apply' _ := rfl
      map_smul_coeff' _ _ := Subsingleton.elim _ _
      inner_map_map' x y := by simp [Subsingleton.elim x 0] }
    0 0
    isCountablyGenerated_of_separableSpace
    (StarGrading.isGradedHom_iff.2 fun _ ↦ Subsingleton.elim _ _) (zero_mem _)
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ Subsingleton.elim _ _)

/-- Every cycle on a zero module is degenerate. -/
theorem isDegenerate_of_subsingleton [Subsingleton E] : P.IsDegenerate :=
  ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩

/-- A zero module carries only one cycle. -/
instance instSubsingleton [Subsingleton E] : Subsingleton (KasparovCycle α β E) :=
  ⟨fun _ _ ↦ KasparovCycle.ext (CStarModuleGrading.ext fun _ ↦ Subsingleton.elim _ _)
    (NonUnitalStarAlgHom.ext fun _ ↦ Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-! ### The opposite cycle -/

/-- The opposite `(Eᵒᵖ, φ ∘ α, -F)` of a cycle `(E, φ, F)`: the grading of the module is reversed,
the representation is composed with the grading automorphism of `A`, and the operator is negated.
Its class is the inverse of the class of `(E, φ, F)` in `KK(A, B)`. -/
def opposite : KasparovCycle α β E where
  grading := -P.grading
  rep := P.rep.comp α.toStarAlgEquiv.toNonUnitalStarAlgHom
  op := -P.op
  isCountablyGenerated := P.isCountablyGenerated
  isGradedHom_rep := by
    rw [CStarModuleGrading.operatorGrading_neg]
    exact StarGrading.isGradedHom_iff.2 fun a ↦ P.isGradedHom_rep.map_apply (α a)
  op_mem_odd := by
    rw [CStarModuleGrading.operatorGrading_neg]
    exact neg_mem P.op_mem_odd
  op_mul_rep_sub_mem a := by
    convert neg_mem (P.op_mul_rep_sub_mem (α a)) using 1
    simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      StarGrading.coe_toStarAlgEquiv]
    noncomm_ring
  op_mul_self_sub_one_mul_rep_mem a := by
    simpa using P.op_mul_self_sub_one_mul_rep_mem (α a)
  op_sub_star_mul_rep_mem a := by
    convert neg_mem (P.op_sub_star_mul_rep_mem (α a)) using 1
    simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      StarGrading.coe_toStarAlgEquiv, star_neg]
    noncomm_ring

@[simp] theorem grading_opposite : P.opposite.grading = -P.grading := (rfl)

@[simp] theorem rep_opposite_apply (a : A) : P.opposite.rep a = P.rep (α a) := (rfl)

@[simp] theorem op_opposite : P.opposite.op = -P.op := (rfl)

@[simp]
theorem opposite_opposite : P.opposite.opposite = P :=
  KasparovCycle.ext (neg_neg _) (NonUnitalStarAlgHom.ext fun a ↦ by simp) (neg_neg _)

/-- The opposite of a degenerate cycle is degenerate. -/
theorem IsDegenerate.opposite {P : KasparovCycle α β E} (hP : P.IsDegenerate) :
    P.opposite.IsDegenerate :=
  ⟨fun a ↦ by simp [hP.op_mul_rep], fun a ↦ by simp [hP.op_mul_self_mul_rep],
    fun a ↦ by simp [hP.star_op_mul_rep]⟩

@[simp]
theorem isDegenerate_opposite_iff : P.opposite.IsDegenerate ↔ P.IsDegenerate :=
  ⟨fun h ↦ by simpa using h.opposite, IsDegenerate.opposite⟩

/-! ### Perturbation of the operator -/

/-- Perturbing the operator `F` of a cycle by an odd operator `K` such that `K φ(a)` and `φ(a) K`
are module-compact for all `a` gives a cycle. Every odd module-compact operator `K` qualifies. -/
def perturb (K : AdjointableMap B E E) (hK : K ∈ P.grading.operatorGrading.odd)
    (hKr : ∀ a, K * P.rep a ∈ compactOperator B E E)
    (hKl : ∀ a, P.rep a * K ∈ compactOperator B E E) : KasparovCycle α β E where
  grading := P.grading
  rep := P.rep
  op := P.op + K
  isCountablyGenerated := P.isCountablyGenerated
  isGradedHom_rep := P.isGradedHom_rep
  op_mem_odd := add_mem P.op_mem_odd hK
  op_mul_rep_sub_mem a := by
    convert add_mem (P.op_mul_rep_sub_mem a) (sub_mem (hKr a) (hKl (α a))) using 1
    noncomm_ring
  op_mul_self_sub_one_mul_rep_mem a := by
    -- `K F φ(a) = K (F φ(a) - φ(α a) F) + K φ(α a) F`, and the other terms end in `K φ(a)`.
    convert add_mem (P.op_mul_self_sub_one_mul_rep_mem a)
      (add_mem (comp_mem_compactOperator_left (P.op + K) (hKr a))
        (add_mem (comp_mem_compactOperator_left K (P.op_mul_rep_sub_mem a))
          (comp_mem_compactOperator_right (hKr (α a)) P.op))) using 1
    simp only [← mul_def]
    noncomm_ring
  op_sub_star_mul_rep_mem a := by
    have h : star K * P.rep a ∈ compactOperator B E E := by
      simpa [map_star] using star_mem_compactOperator_iff.2 (hKl (star a))
    convert add_mem (P.op_sub_star_mul_rep_mem a) (sub_mem (hKr a) h) using 1
    rw [star_add]
    noncomm_ring

section Perturb

variable (K : AdjointableMap B E E) (hK : K ∈ P.grading.operatorGrading.odd)
    (hKr : ∀ a, K * P.rep a ∈ compactOperator B E E)
    (hKl : ∀ a, P.rep a * K ∈ compactOperator B E E)

@[simp]
theorem grading_perturb : (P.perturb K hK hKr hKl).grading = P.grading := (rfl)

@[simp]
theorem rep_perturb : (P.perturb K hK hKr hKl).rep = P.rep := (rfl)

@[simp]
theorem op_perturb : (P.perturb K hK hKr hKl).op = P.op + K := (rfl)

end Perturb

/-- The perturbation `ℜ F - F` as a complex multiple of `F - F*`. -/
private theorem realPart_op_sub_op :
    (ℜ P.op : AdjointableMap B E E) - P.op = (-2⁻¹ : ℂ) • (P.op - star P.op) := by
  rw [realPart_apply_coe, ← Complex.coe_smul]
  push_cast
  module

private theorem realPart_op_sub_op_mem_odd :
    (ℜ P.op : AdjointableMap B E E) - P.op ∈ P.grading.operatorGrading.odd := by
  rw [realPart_op_sub_op]
  exact Submodule.smul_mem _ _ (sub_mem P.op_mem_odd (StarGrading.star_mem_odd P.op_mem_odd))

private theorem realPart_op_sub_op_mul_rep_mem (a : A) :
    ((ℜ P.op : AdjointableMap B E E) - P.op) * P.rep a ∈ compactOperator B E E := by
  rw [realPart_op_sub_op, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (P.op_sub_star_mul_rep_mem a)

private theorem rep_mul_realPart_op_sub_op_mem (a : A) :
    P.rep a * ((ℜ P.op : AdjointableMap B E E) - P.op) ∈ compactOperator B E E := by
  rw [realPart_op_sub_op, mul_smul_comm]
  exact Submodule.smul_mem _ _ (P.rep_mul_op_sub_star_mem a)

/-- The cycle with the operator `ℜ F = (F + F*) / 2`, a perturbation of `F` by
`ℜ F - F = (F* - F) / 2`. -/
noncomputable def selfAdjointPart : KasparovCycle α β E :=
  P.perturb ((ℜ P.op : AdjointableMap B E E) - P.op) P.realPart_op_sub_op_mem_odd
    P.realPart_op_sub_op_mul_rep_mem P.rep_mul_realPart_op_sub_op_mem

/-- `selfAdjointPart` is the perturbation of the cycle by `ℜ F - F`. -/
theorem selfAdjointPart_def : P.selfAdjointPart =
    P.perturb ((ℜ P.op : AdjointableMap B E E) - P.op) (by exact P.realPart_op_sub_op_mem_odd)
      (by exact P.realPart_op_sub_op_mul_rep_mem)
      (by exact P.rep_mul_realPart_op_sub_op_mem) := (rfl)

@[simp]
theorem grading_selfAdjointPart : P.selfAdjointPart.grading = P.grading := (rfl)

@[simp]
theorem rep_selfAdjointPart : P.selfAdjointPart.rep = P.rep := (rfl)

@[simp]
theorem op_selfAdjointPart : P.selfAdjointPart.op = (ℜ P.op : AdjointableMap B E E) := by
  rw [selfAdjointPart_def, op_perturb, add_sub_cancel]

/-- The operator of `selfAdjointPart` is self-adjoint. -/
theorem isSelfAdjoint_op_selfAdjointPart : IsSelfAdjoint P.selfAdjointPart.op :=
  P.op_selfAdjointPart ▸ (ℜ P.op).property

/-! ### Restriction along a graded homomorphism -/

/-- The restriction `(E, φ ∘ f, F)` of a cycle along a graded `⋆`-homomorphism `f : A' → A`. -/
def comap (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) : KasparovCycle α' β E where
  grading := P.grading
  rep := P.rep.comp f
  op := P.op
  isCountablyGenerated := P.isCountablyGenerated
  isGradedHom_rep := P.isGradedHom_rep.comp hf
  op_mem_odd := P.op_mem_odd
  op_mul_rep_sub_mem a := by simpa [hf.map_apply] using P.op_mul_rep_sub_mem (f a)
  op_mul_self_sub_one_mul_rep_mem a := P.op_mul_self_sub_one_mul_rep_mem (f a)
  op_sub_star_mul_rep_mem a := P.op_sub_star_mul_rep_mem (f a)

section Comap

variable (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f)

@[simp] theorem grading_comap : (P.comap f hf).grading = P.grading := (rfl)

@[simp] theorem rep_comap : (P.comap f hf).rep = P.rep.comp f := (rfl)

@[simp] theorem op_comap : (P.comap f hf).op = P.op := (rfl)

@[simp] theorem comap_id : P.comap (.id ℂ A) (.id α) = P := (rfl)

/-- Restriction along a composite is the iterated restriction. -/
@[simp]
theorem comap_comap {A'' : Type*} [NonUnitalRing A''] [StarRing A''] [Module ℂ A'']
    {α'' : StarGrading A''} (g : A'' →⋆ₙₐ[ℂ] A') (hg : α''.IsGradedHom α' g) :
    (P.comap f hf).comap g hg = P.comap (f.comp g) (hf.comp hg) :=
  (rfl)

@[simp]
theorem opposite_comap : (P.comap f hf).opposite = P.opposite.comap f hf :=
  KasparovCycle.ext rfl (NonUnitalStarAlgHom.ext fun a ↦ by simp [hf.map_apply]) rfl

variable {P} in
/-- The restriction of a degenerate cycle is degenerate. -/
theorem IsDegenerate.comap (hP : P.IsDegenerate) : (P.comap f hf).IsDegenerate :=
  ⟨fun a ↦ by simpa [hf.map_apply] using hP.op_mul_rep (f a),
    fun a ↦ hP.op_mul_self_mul_rep (f a), fun a ↦ hP.star_op_mul_rep (f a)⟩

end Comap

/-! ### Unitary equivalence -/

/-- Transport of a cycle along a module unitary `U : E → F`: the grading, the representation and
the operator are conjugated by `U`. -/
noncomputable def map (U : CStarModuleUnitary B E F) : KasparovCycle α β F where
  grading := P.grading.map U
  rep := U.conjStarAlgEquiv.toNonUnitalStarAlgHom.comp P.rep
  op := U.conjStarAlgEquiv P.op
  isCountablyGenerated := P.isCountablyGenerated.of_unitary U
  isGradedHom_rep := StarGrading.isGradedHom_iff.2 fun a ↦ by
    simp [P.isGradedHom_rep.map_apply]
  op_mem_odd := (CStarModuleGrading.conjStarAlgEquiv_mem_odd_operatorGrading_map_iff _ _).2
    P.op_mem_odd
  op_mul_rep_sub_mem a := by
    simpa using U.conjStarAlgEquiv_mem_compactOperator (P.op_mul_rep_sub_mem a)
  op_mul_self_sub_one_mul_rep_mem a := by
    simpa using U.conjStarAlgEquiv_mem_compactOperator (P.op_mul_self_sub_one_mul_rep_mem a)
  op_sub_star_mul_rep_mem a := by
    simpa [map_star] using U.conjStarAlgEquiv_mem_compactOperator (P.op_sub_star_mul_rep_mem a)

@[simp]
theorem grading_map (U : CStarModuleUnitary B E F) : (P.map U).grading = P.grading.map U := (rfl)

@[simp]
theorem rep_map_apply (U : CStarModuleUnitary B E F) (a : A) :
    (P.map U).rep a = U.conjStarAlgEquiv (P.rep a) := (rfl)

@[simp]
theorem op_map (U : CStarModuleUnitary B E F) : (P.map U).op = U.conjStarAlgEquiv P.op := (rfl)

@[simp]
theorem map_refl : P.map (.refl B E) = P :=
  KasparovCycle.ext P.grading.map_refl (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (by simp)

@[simp]
theorem map_map (U : CStarModuleUnitary B E F) (V : CStarModuleUnitary B F G) :
    (P.map U).map V = P.map (U.trans V) :=
  KasparovCycle.ext (P.grading.map_map U V)
    (NonUnitalStarAlgHom.ext fun _ ↦ by simp [CStarModuleUnitary.conjStarAlgEquiv_trans])
    (by simp [CStarModuleUnitary.conjStarAlgEquiv_trans])

/-- Transport along a module unitary preserves degeneracy. -/
theorem IsDegenerate.map {P : KasparovCycle α β E} (hP : P.IsDegenerate)
    (U : CStarModuleUnitary B E F) : (P.map U).IsDegenerate :=
  ⟨fun a ↦ by simp only [op_map, rep_map_apply, ← map_mul, hP.op_mul_rep],
    fun a ↦ by simp only [op_map, rep_map_apply, ← map_mul, hP.op_mul_self_mul_rep],
    fun a ↦ by simp only [op_map, rep_map_apply, ← map_mul, ← map_star, hP.star_op_mul_rep]⟩

@[simp]
theorem isDegenerate_map_iff (U : CStarModuleUnitary B E F) :
    (P.map U).IsDegenerate ↔ P.IsDegenerate := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map U⟩
  simpa [CStarModuleUnitary.self_trans_symm] using h.map U.symm

/-- Transporting the opposite cycle gives the opposite of the transported cycle. -/
@[simp]
theorem map_opposite (U : CStarModuleUnitary B E F) : P.opposite.map U = (P.map U).opposite :=
  KasparovCycle.ext (CStarModuleGrading.map_neg U P.grading)
    (NonUnitalStarAlgHom.ext fun _ ↦ by simp) (map_neg _ _)

/-- Transporting a perturbed cycle gives the transported cycle perturbed by the conjugate of the
perturbation. -/
theorem map_perturb (U : CStarModuleUnitary B E F) (K : AdjointableMap B E E)
    (hK : K ∈ P.grading.operatorGrading.odd) (hKr : ∀ a, K * P.rep a ∈ compactOperator B E E)
    (hKl : ∀ a, P.rep a * K ∈ compactOperator B E E) :
    (P.perturb K hK hKr hKl).map U =
      (P.map U).perturb (U.conjStarAlgEquiv K)
        (by simpa only [grading_map,
          CStarModuleGrading.conjStarAlgEquiv_mem_odd_operatorGrading_map_iff] using hK)
        (fun a ↦ by simpa using U.conjStarAlgEquiv_mem_compactOperator (hKr a))
        (fun a ↦ by simpa using U.conjStarAlgEquiv_mem_compactOperator (hKl a)) :=
  KasparovCycle.ext rfl rfl (map_add _ _ _)

/-- Transport along a module unitary commutes with replacing the operator `F` by `ℜ F`. -/
@[simp]
theorem map_selfAdjointPart (U : CStarModuleUnitary B E F) :
    P.selfAdjointPart.map U = (P.map U).selfAdjointPart :=
  KasparovCycle.ext rfl rfl (by simp [map_realPart])

@[simp]
theorem map_comap (U : CStarModuleUnitary B E F) (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) :
    (P.comap f hf).map U = (P.map U).comap f hf :=
  KasparovCycle.ext rfl (NonUnitalStarAlgHom.ext fun _ ↦ by simp) rfl

/-- A cycle on `E` and one on `F` are unitarily equivalent when a module unitary `E → F` carries
the grading, the representation and the operator of the first to those of the second. -/
def IsUnitarilyEquivalent (P : KasparovCycle α β E) (Q : KasparovCycle α β F) : Prop :=
  ∃ U : CStarModuleUnitary B E F, P.map U = Q

variable {P} in
theorem isUnitarilyEquivalent_iff {Q : KasparovCycle α β F} :
    P.IsUnitarilyEquivalent Q ↔ ∃ U : CStarModuleUnitary B E F, P.map U = Q :=
  Iff.rfl

variable {P} in
/-- Unitary equivalence in terms of intertwining relations: a module unitary `U` with
`U S = S' U`, `U φ(a) = φ'(a) U` and `U F = F' U`. -/
theorem isUnitarilyEquivalent_iff_intertwining {Q : KasparovCycle α β F} :
    P.IsUnitarilyEquivalent Q ↔ ∃ U : CStarModuleUnitary B E F,
      (∀ x, U (P.grading x) = Q.grading (U x)) ∧ (∀ a x, U (P.rep a x) = Q.rep a (U x)) ∧
        ∀ x, U (P.op x) = Q.op (U x) := by
  refine isUnitarilyEquivalent_iff.trans (exists_congr fun U ↦ ⟨?_, fun ⟨hS, hφ, hF⟩ ↦ ?_⟩)
  · rintro rfl
    simp
  · refine KasparovCycle.ext (CStarModuleGrading.ext fun y ↦ ?_)
      (NonUnitalStarAlgHom.ext fun a ↦ AdjointableMap.ext fun y ↦ ?_)
      (AdjointableMap.ext fun y ↦ ?_) <;> simp [hS, hφ, hF]

variable {P} in
/-- A module unitary `U` is a unitary equivalence of cycles as soon as it intertwines the gradings,
the representations and the operators on a set `s` of vectors on which continuous linear maps are
determined. -/
theorem isUnitarilyEquivalent_of_eqOn {Q : KasparovCycle α β F} (U : CStarModuleUnitary B E F)
    {s : Set E} (hs : ∀ f g : E →L[ℂ] F, Set.EqOn f g s → f = g)
    (hS : ∀ x ∈ s, U (P.grading x) = Q.grading (U x))
    (hφ : ∀ a, ∀ x ∈ s, U (P.rep a x) = Q.rep a (U x))
    (hF : ∀ x ∈ s, U (P.op x) = Q.op (U x)) : P.IsUnitarilyEquivalent Q := by
  -- both sides of each relation are continuous linear maps `E → F`
  let V : E →L[ℂ] F := U.toAdjointableMap.toContinuousLinearMap
  let S : E →L[ℂ] E := P.grading.toLinearIsometryEquiv.toContinuousLinearEquiv
  let S' : F →L[ℂ] F := Q.grading.toLinearIsometryEquiv.toContinuousLinearEquiv
  refine isUnitarilyEquivalent_iff_intertwining.2 ⟨U, fun x ↦ ?_, fun a x ↦ ?_, fun x ↦ ?_⟩
  · simpa [V, S, S'] using DFunLike.congr_fun
      (hs (V.comp S) (S'.comp V) fun x hx ↦ by simpa [V, S, S'] using hS x hx) x
  · simpa [V] using DFunLike.congr_fun (hs (V.comp (P.rep a).toContinuousLinearMap)
      ((Q.rep a).toContinuousLinearMap.comp V) fun x hx ↦ by simpa [V] using hφ a x hx) x
  · simpa [V] using DFunLike.congr_fun (hs (V.comp P.op.toContinuousLinearMap)
      (Q.op.toContinuousLinearMap.comp V) fun x hx ↦ by simpa [V] using hF x hx) x

/-- A cycle is unitarily equivalent to its transport along any module unitary. -/
theorem isUnitarilyEquivalent_map (U : CStarModuleUnitary B E F) :
    P.IsUnitarilyEquivalent (P.map U) :=
  ⟨U, rfl⟩

@[refl]
theorem IsUnitarilyEquivalent.refl : P.IsUnitarilyEquivalent P :=
  ⟨.refl B E, P.map_refl⟩

variable {P}

@[symm]
theorem IsUnitarilyEquivalent.symm {Q : KasparovCycle α β F} (h : P.IsUnitarilyEquivalent Q) :
    Q.IsUnitarilyEquivalent P := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U.symm, by rw [map_map, CStarModuleUnitary.self_trans_symm, map_refl]⟩

@[trans]
theorem IsUnitarilyEquivalent.trans {Q : KasparovCycle α β F} {R : KasparovCycle α β G}
    (hPQ : P.IsUnitarilyEquivalent Q) (hQR : Q.IsUnitarilyEquivalent R) :
    P.IsUnitarilyEquivalent R := by
  obtain ⟨U, rfl⟩ := hPQ
  obtain ⟨V, rfl⟩ := hQR
  exact ⟨U.trans V, (P.map_map U V).symm⟩

/-- Unitary equivalence of cycles on a fixed module is an equivalence relation. -/
theorem isUnitarilyEquivalent_equivalence :
    Equivalence (IsUnitarilyEquivalent (α := α) (β := β) (E := E) (F := E)) :=
  ⟨IsUnitarilyEquivalent.refl, IsUnitarilyEquivalent.symm, IsUnitarilyEquivalent.trans⟩

/-- Unitarily equivalent cycles are degenerate simultaneously. -/
theorem IsUnitarilyEquivalent.isDegenerate_iff {Q : KasparovCycle α β F}
    (h : P.IsUnitarilyEquivalent Q) : P.IsDegenerate ↔ Q.IsDegenerate := by
  obtain ⟨U, rfl⟩ := h
  exact (P.isDegenerate_map_iff U).symm

/-- Unitarily equivalent cycles have unitarily equivalent opposites. -/
theorem IsUnitarilyEquivalent.opposite {Q : KasparovCycle α β F}
    (h : P.IsUnitarilyEquivalent Q) : P.opposite.IsUnitarilyEquivalent Q.opposite := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U, P.map_opposite U⟩

/-- Unitarily equivalent cycles remain unitarily equivalent when their operators `F` are replaced
by `ℜ F`. -/
theorem IsUnitarilyEquivalent.selfAdjointPart {Q : KasparovCycle α β F}
    (h : P.IsUnitarilyEquivalent Q) :
    P.selfAdjointPart.IsUnitarilyEquivalent Q.selfAdjointPart := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U, P.map_selfAdjointPart U⟩

/-- Restriction along a graded homomorphism preserves unitary equivalence. -/
theorem IsUnitarilyEquivalent.comap {Q : KasparovCycle α β F} (h : P.IsUnitarilyEquivalent Q)
    (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) :
    (P.comap f hf).IsUnitarilyEquivalent (Q.comap f hf) := by
  obtain ⟨U, rfl⟩ := h
  exact ⟨U, P.map_comap U f hf⟩

end KasparovCycle

end TauCeti
