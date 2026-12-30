/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Algebra.Jordan.FunctionalCalculus
public import TauCeti.Algebra.Jordan.SquareCone
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Order.Invertible
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Ring.Hom
import TauCeti.Algebra.Regular.SMul

/-!
# Effects and Koecher's theorem

The unit interval for the cone of squares determines the Jordan product. Its sharp
elements (those with no nonzero common lower effect with their complement) and
its extreme points are both precisely the idempotents. Orthogonality of idempotents
is also visible in the order. Consequently a unital linear order isomorphism
preserves complete systems, hence squares and products.

We work over real closed fields. For the real case see Westerbaan, Westerbaan and
van de Wetering, *Pure maps between Euclidean Jordan algebras*, Proposition 36.
-/

public section

namespace TauCeti.Jordan

/-- The effects are the squares whose complements are also squares. -/
def effects (J : Type*) [Mul J] [One J] [Sub J] : Set J :=
  {x | x ∈ squareCone J ∧ 1 - x ∈ squareCone J}

theorem mem_effects {J : Type*} [Mul J] [One J] [Sub J] {x : J} :
    x ∈ effects J ↔ x ∈ squareCone J ∧ 1 - x ∈ squareCone J := Iff.rfl

@[simp]
theorem one_sub_mem_effects {J : Type*} [AddCommGroup J] [One J] [Mul J] {x : J} :
    1 - x ∈ effects J ↔ x ∈ effects J := by
  simp only [mem_effects, sub_sub_cancel, and_comm]

theorem _root_.IsIdempotentElem.mem_effects {J : Type*} [NonAssocRing J] {p : J}
    (hp : IsIdempotentElem p) : p ∈ effects J :=
  ⟨hp.mem_squareCone, hp.one_sub.mem_squareCone⟩

@[simp]
theorem zero_mem_effects {J : Type*} [NonAssocRing J] : (0 : J) ∈ effects J :=
  IsIdempotentElem.zero.mem_effects

@[simp]
theorem one_mem_effects {J : Type*} [NonAssocRing J] : (1 : J) ∈ effects J :=
  IsIdempotentElem.one.mem_effects

attribute [local instance] IsScalarTower.of_commMagma

variable {K J : Type*} [Field K] [IsRealClosed K] [NonAssocCommRing J] [Module K J]
  [SMulCommClass K J J] [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J]

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Test the unit interval coefficient by coefficient in any complete system. -/
theorem IsCompleteSystem.sum_smul_mem_effects_iff {ι : Type*} [Fintype ι] {p : ι → J}
    (hp : IsCompleteSystem p) (a : ι → K) :
    ∑ i, a i • p i ∈ effects J ↔ ∀ i, a i ∈ Set.Icc (0 : K) 1 := by
  have hc : 1 - ∑ i, a i • p i = ∑ i, (1 - a i) • p i := by
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib, hp.sum_eq_one]
  rw [mem_effects, hc, hp.sum_smul_mem_squareCone_iff, hp.sum_smul_mem_squareCone_iff]
  simp only [Set.mem_Icc, sub_nonneg, forall_and]

variable (K) in
/-- An effect is exactly an element with spectrum in the unit interval. -/
theorem mem_effects_iff_forall_mem_spectralEigenvalues {x : J} :
    x ∈ effects J ↔ ∀ μ ∈ spectralEigenvalues K x, μ ∈ Set.Icc (0 : K) 1 := by
  obtain ⟨_, _, a, hp, -, hx⟩ := spectralResolution K x
  rw [hx, hp.sum_smul_mem_effects_iff]
  constructor
  · intro h μ hμ
    obtain ⟨i, rfl⟩ := (mem_spectralEigenvalues_iff_of_isCompleteSystem hp rfl).mp hμ
    exact h i
  · exact fun h i ↦ h _ ((mem_spectralEigenvalues_iff_of_isCompleteSystem hp rfl).mpr ⟨i, rfl⟩)

variable (K J) in
/-- The effect set is the closed unit interval in the square-cone order. -/
theorem effects_eq_Icc :
    letI := squareConePartialOrder K J
    effects J = Set.Icc (0 : J) 1 := by
  let := squareConePartialOrder K J
  ext
  rw [mem_effects, Set.mem_Icc, squareConePartialOrder_nonneg_iff,
    squareConePartialOrder_le_iff, squareConeLe_iff]

variable (K J) in
/-- The effect interval is convex. -/
theorem convex_effects : Convex K (effects J) := by
  let := squareConePartialOrder K J
  have := isOrderedAddMonoid_squareConePartialOrder K J
  have := isOrderedModule_squareConePartialOrder K J
  rw [effects_eq_Icc K J]
  exact convex_Icc _ _

end Ordered

variable (K)
include K

/-- The defect of idempotence of an effect is a square. -/
theorem sub_mul_self_mem_squareCone_of_mem_effects {x : J} (hx : x ∈ effects J) :
    x - x * x ∈ squareCone J := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  obtain ⟨_, _, a, hp, -, rfl⟩ := spectralResolution K x
  have ha := (hp.sum_smul_mem_effects_iff a).mp hx
  rw [hp.sum_smul_mul_sum_smul, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  exact (hp.sum_smul_mem_squareCone_iff _).mpr fun i ↦
    sub_nonneg.mpr (mul_le_of_le_one_right (ha i).1 (ha i).2)

/-- If an idempotent is the midpoint of two squares, their displacement lies
in its Peirce one-space. -/
private theorem mul_eq_right_of_add_sub_mem_squareCone [LinearOrder K] [IsStrictOrderedRing K]
    {p y : J} (hp : IsIdempotentElem p) (h₁ : p + y ∈ squareCone J)
    (h₂ : p - y ∈ squareCone J) : p * y = y := by
  have hm : p + y + (p - y) ∈ peirceSpace K p 1 := by
    rw [mem_peirceSpace, one_smul, mul_add, mul_add, mul_sub, hp.eq]
    abel
  have h := (mem_peirceSpace_one_of_add_mem (traceForm_assoc K) (posDef_traceForm K)
    hp h₁ h₂ hm).1
  simpa only [mem_peirceSpace, one_smul, mul_add, hp.eq, add_right_inj] using h

/-- An idempotent is an extreme effect. -/
theorem _root_.IsIdempotentElem.mem_extremePoints_effects [LinearOrder K] [IsStrictOrderedRing K]
    {p : J} (hp : IsIdempotentElem p) : p ∈ (effects J).extremePoints K := by
  rw [(convex_effects K J).mem_extremePoints_iff_forall_add_sub]
  refine ⟨hp.mem_effects, fun y h₁ h₂ ↦ ?_⟩
  have h := mul_eq_right_of_add_sub_mem_squareCone K hp
    (mem_effects.mp h₁).1 (mem_effects.mp h₂).1
  have hc := mul_eq_right_of_add_sub_mem_squareCone K hp.one_sub (y := y)
    (by rw [← add_sub_right_comm, ← sub_sub_eq_add_sub]; exact (mem_effects.mp h₂).2)
    (by rw [sub_sub]; exact (mem_effects.mp h₁).2)
  simpa [sub_mul, h] using hc.symm

/-- Any square below an extreme effect and its complement vanishes. -/
theorem eq_zero_of_squareConeLe_of_mem_extremePoints_effects [LinearOrder K]
    [IsStrictOrderedRing K] {x y : J} (hx : x ∈ (effects J).extremePoints K)
    (hy : y ∈ squareCone J) (h : squareConeLe y x) (h' : squareConeLe y (1 - x)) :
    y = 0 := by
  obtain ⟨hx, he⟩ := (convex_effects K J).mem_extremePoints_iff_forall_add_sub.mp hx
  obtain ⟨hx, hc⟩ := mem_effects.mp hx
  apply he y
  · exact mem_effects.mpr ⟨add_mem_squareCone K hx hy, by
      rw [← sub_sub]
      exact squareConeLe_iff.mp h'⟩
  · exact mem_effects.mpr ⟨squareConeLe_iff.mp h, by
      rw [sub_sub_eq_add_sub, add_sub_right_comm]
      exact add_mem_squareCone K hc hy⟩

/-- An effect is idempotent exactly when the only square below it and its complement
is zero. Such a square is automatically an effect. -/
theorem isIdempotentElem_iff_forall_squareConeLe_eq_zero {x : J} (hx : x ∈ effects J) :
    IsIdempotentElem x ↔
      ∀ y ∈ squareCone J, squareConeLe y x → squareConeLe y (1 - x) → y = 0 := by
  constructor
  · obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
    exact fun hp _ ↦ eq_zero_of_squareConeLe_of_mem_extremePoints_effects K
      (hp.mem_extremePoints_effects K)
  · intro h
    apply Eq.symm
    apply sub_eq_zero.mp
    apply h _ (sub_mul_self_mem_squareCone_of_mem_effects K hx)
    · rw [squareConeLe_iff, sub_sub_cancel, mem_squareCone]
      exact ⟨x, rfl⟩
    · rw [squareConeLe_iff, mem_squareCone]
      exact ⟨1 - x, by simp only [mul_sub, sub_mul, one_mul, mul_one]⟩

/-- The extreme effects are precisely the idempotents. -/
theorem mem_extremePoints_effects_iff [LinearOrder K] [IsStrictOrderedRing K] {x : J} :
    x ∈ (effects J).extremePoints K ↔ IsIdempotentElem x := by
  refine ⟨fun hx ↦ ?_, fun hp ↦ hp.mem_extremePoints_effects K⟩
  exact (isIdempotentElem_iff_forall_squareConeLe_eq_zero K
    (extremePoints_subset hx)).mpr fun _ ↦
      eq_zero_of_squareConeLe_of_mem_extremePoints_effects K hx

omit K in
/-- A unital additive equivalence carrying squares onto squares carries effects onto effects. -/
theorem _root_.AddEquivClass.image_effects {A B F : Type*}
    [AddGroup A] [One A] [Mul A] [AddGroup B] [One B] [Mul B]
    [EquivLike F A B] [AddEquivClass F A B] (f : F) (h₁ : f 1 = 1)
    (hc : f '' squareCone A = squareCone B) : f '' effects A = effects B := by
  ext y
  obtain ⟨x, rfl⟩ := EquivLike.surjective f y
  simp only [(EquivLike.injective f).mem_set_image, mem_effects, ← hc, ← h₁, ← map_sub]

variable {B : Type*} [NonAssocCommRing B] [Module K B] [SMulCommClass K B B]
  [IsCommJordan B] [IsFormallyReal B]

variable {K}

/-- Unital linear order isomorphisms preserve complete systems. -/
theorem IsCompleteSystem.map_of_image_squareCone {ι : Type*} [Fintype ι] {p : ι → J}
    (hp : IsCompleteSystem p) (f : J ≃ₗ[K] B) (h₁ : f 1 = 1)
    (hc : f '' squareCone J = squareCone B) : IsCompleteSystem (f ∘ p) := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  have : Module.Finite K B := f.finiteDimensional
  have he := AddEquivClass.image_effects f h₁ hc
  have hi (i : ι) : IsIdempotentElem (f (p i)) := by
    rw [← mem_extremePoints_effects_iff K, ← he, ← image_extremePoints]
    exact Set.mem_image_of_mem f ((hp.isIdempotentElem i).mem_extremePoints_effects K)
  refine ⟨fun i ↦ (map_ne_zero_iff f f.injective).mpr (hp.nonzero i), ?_, ?_⟩
  · intro i j hij
    have h := ((hp.isIdempotentElem i).add_squareConeLe_one_iff K
      (hp.isIdempotentElem j)).mpr (hp.orthogonal hij)
    apply ((hi i).add_squareConeLe_one_iff K (hi j)).mp
    rw [squareConeLe_iff, ← h₁, ← map_add, ← map_sub, ← hc]
    exact Set.mem_image_of_mem f (squareConeLe_iff.mp h)
  · simp only [Function.comp_apply, ← map_sum, hp.sum_eq_one, h₁]

/-- **Koecher's theorem**. A unital linear isomorphism taking the cone of squares
onto the cone of squares preserves the Jordan product. -/
theorem _root_.LinearEquiv.koecher (f : J ≃ₗ[K] B) (h₁ : f 1 = 1)
    (hc : f '' squareCone J = squareCone B) (x y : J) : f (x * y) = f x * f y := by
  apply AddHomClass.map_mul_of_map_mul_self f (isSMulRegular_two K B) _ x y
  intro z
  obtain ⟨_, _, a, hp, -, rfl⟩ := spectralResolution K z
  have hq := hp.map_of_image_squareCone f h₁ hc
  rw [hp.sum_smul_mul_sum_smul]
  simp only [map_sum, map_smul]
  exact (hq.sum_smul_mul_sum_smul a a).symm

/-- A linear equivalence preserves products exactly when it preserves the unit
and carries the cone of squares onto the cone of squares. -/
theorem _root_.LinearEquiv.map_mul_iff_map_one_and_image_squareCone (f : J ≃ₗ[K] B) :
    (∀ x y, f (x * y) = f x * f y) ↔ f 1 = 1 ∧ f '' squareCone J = squareCone B := by
  refine ⟨fun h ↦ ?_, fun h ↦ f.koecher h.1 h.2⟩
  let e : J ≃* B := { f.toEquiv with map_mul' := h }
  refine ⟨e.map_one, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [f.injective.mem_set_image, mem_squareCone, mem_squareCone]
  exact (IsSquare.map_iff e).symm

end TauCeti.Jordan
