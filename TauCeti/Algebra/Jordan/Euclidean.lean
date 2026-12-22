/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Jordan.Spectral
public import TauCeti.Algebra.Jordan.TraceForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.CharP.Invertible
import TauCeti.Algebra.Algebra.Unitization
import TauCeti.Algebra.Jordan.Unitization
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.Algebra.Ring.IsFormallyReal
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The Euclidean condition for Jordan algebras

Over a real closed field, a finite-dimensional Jordan algebra is formally real exactly
when its trace form is positive definite (`isFormallyReal_iff_posDef_traceForm`).
For a unital algebra under the same hypotheses, this is also equivalent to the
existence of a positive definite symmetric associative form
(`formallyReal_iff_exists_associativeForm`).

A finite-dimensional formally real Jordan algebra over a real closed field has a
unique multiplicative identity (`existsUnique_forall_mul_eq_self`). Even if the algebra
is infinite-dimensional, each finite-dimensional submodule closed under multiplication
has its own unique identity (`Submodule.existsUnique_forall_mul_eq_self_of_mul_mem`).

In a formally real Jordan ring, an element with `x ∘ (x ∘ x) = x ∘ x` is idempotent
(`isIdempotentElem_of_mul_mul_self_eq_mul_self`): by the Jordan identity `(x² - x)²` vanishes.

The trace of an element is the unnormalized trace of left multiplication. Adjoining a
unit preserves this trace and lets us apply `spectralResolution` even in the nonunital
case. In a complete system, `IsCompleteSystem.traceForm_sum_smul_sum_smul` pairs
two linear combinations using the multiplication traces as weights. The Peirce
dimensions give these weights in the spectral resolution.
For the corresponding theory over the reals, see
Faraut and Korányi, *Analysis on Symmetric Cones*, §III.1 and Proposition VIII.4.2.
-/

public section

namespace TauCeti.Jordan

/-- The trace form pairs two combinations of a complete system by weighting the products
of corresponding coefficients by the multiplication traces of the idempotents. -/
theorem IsCompleteSystem.traceForm_sum_smul_sum_smul {ι R A : Type*} [Fintype ι] [CommRing R]
    [NonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {p : ι → A} (hp : IsCompleteSystem p) (a b : ι → R) :
    traceForm R (∑ i, a i • p i) (∑ i, b i • p i) = ∑ i, a i * b i * mulTrace R (p i) := by
  rw [traceForm_apply, hp.sum_smul_mul_sum_smul a b]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- **In a formally real Jordan ring, `x³ = x²` forces `x² = x`.** By the Jordan identity,
`x² ∘ x² = x ∘ (x ∘ x²) = x²`, so `(x² - x) ∘ (x² - x) = x² - 2 x³ + x² = 0`, and in a formally
real ring a square vanishes only at zero. -/
theorem isIdempotentElem_of_mul_mul_self_eq_mul_self {J : Type*} [NonUnitalNonAssocCommRing J]
    [IsCommJordan J] [IsFormallyReal J] {x : J} (h : x * (x * x) = x * x) :
    IsIdempotentElem x := by
  have h₂ : x * x * (x * x) = x * x := by rw [IsCommJordan.lmul_comm_rmul_rmul, h, h]
  refine sub_eq_zero.mp (IsFormallyReal.eq_zero_of_mul_self_eq_zero ?_)
  rw [sub_mul, mul_sub, mul_sub, h₂, mul_comm (x * x) x, h, sub_self]

attribute [local instance] IsScalarTower.of_commMagma

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

section Positivity

variable {J : Type*} [NonUnitalNonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J] [Module.Finite K J]

/-- The trace form of a finite-dimensional formally real Jordan algebra
over a real closed field is positive definite, even without a unit. -/
theorem posDef_traceForm [IsFormallyReal J] :
    (LinearMap.BilinMap.toQuadraticMap (traceForm K (A := J))).PosDef := by
  intro x hx
  have hx' : (x : Unitization K J) ≠ 0 :=
    fun h ↦ hx (Unitization.inr_injective (h.trans (Unitization.inr_zero K).symm))
  rw [LinearMap.BilinMap.toQuadraticMap_apply, ← traceForm_inr_inr K x x]
  obtain ⟨n, p, a, hp, -, he⟩ := spectralResolution K (x : Unitization K J)
  rw [he] at hx' ⊢
  have hpos (i) : 0 < mulTrace K (p i) :=
    one_pos.trans_le (one_le_mulTrace_of_isIdempotentElem K (hp.isIdempotentElem i) (hp.nonzero i))
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
  rw [hp.traceForm_sum_smul_sum_smul a a]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_self_nonneg _) (hpos j).le)
    ⟨i, hi, mul_pos (mul_self_pos.mpr (left_ne_zero_of_smul hne)) (hpos i)⟩

/-- On a finite-dimensional Jordan algebra over a real closed field, the trace
form is positive definite exactly when the algebra is formally real. -/
theorem isFormallyReal_iff_posDef_traceForm :
    IsFormallyReal J ↔ (LinearMap.BilinMap.toQuadraticMap (traceForm K (A := J))).PosDef := by
  refine ⟨fun _ ↦ posDef_traceForm K, fun h ↦ IsFormallyReal.of_map_mul_self_pos (mulTrace K) ?_⟩
  intro x hx
  simpa only [LinearMap.BilinMap.toQuadraticMap_apply, traceForm_apply] using h x hx

end Positivity

/-- **The Euclidean condition.** A finite-dimensional unital Jordan algebra over a real
closed field is formally real exactly when it admits a positive definite symmetric
bilinear form for which left multiplications are self-adjoint. -/
theorem formallyReal_iff_exists_associativeForm
    {A : Type*} [NonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    [IsCommJordan A] [Module.Finite K A] :
    IsFormallyReal A ↔
      ∃ B : A →ₗ[K] A →ₗ[K] K,
        (∀ x y, B x y = B y x) ∧ (∀ x ≠ 0, 0 < B x x) ∧
          ∀ x y z, B (x * y) z = B y (x * z) := by
  constructor
  · intro h
    refine ⟨traceForm K, traceForm_comm K, ?_, traceForm_assoc K⟩
    intro x hx
    simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using posDef_traceForm K x hx
  · rintro ⟨B, -, hpos, hassoc⟩
    refine IsFormallyReal.of_map_mul_self_pos (B 1) fun x hx ↦ ?_
    rw [← hassoc, mul_one]
    exact hpos x hx

/-- A finite-dimensional formally real Jordan algebra over a real closed field
has a unique multiplicative identity. -/
theorem existsUnique_forall_mul_eq_self (K : Type*) [Field K] [IsRealClosed K]
    {J : Type*} [NonUnitalNonAssocCommSemiring J] [Module K J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] [IsFormallyReal J] :
    ∃! e : J, ∀ x : J, e * x = x := by
  let : NonUnitalNonAssocCommRing J :=
    { ‹NonUnitalNonAssocCommSemiring J›,
      Module.addCommMonoidToAddCommGroup K (M := J) with }
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  have hτ := LinearMap.BilinForm.nondegenerate_of_anisotropic _
    (posDef_traceForm K (J := J)).anisotropic
  -- Represent the multiplication trace by e, then compare e * x and x against every y.
  let e := (LinearMap.BilinForm.toDual _ hτ).symm (mulTrace K)
  refine existsUnique_of_exists_of_unique ⟨e, ?_⟩ ?_
  · intro x
    apply (LinearMap.BilinForm.toDual _ hτ).injective
    ext y
    simpa only [LinearMap.BilinForm.toDual_def, traceForm_apply, mulTrace_assoc] using
      LinearMap.BilinForm.apply_toDual_symm_apply (hB := hτ) (mulTrace K) (x * y)
  · intro a b ha hb
    simpa only [ha, hb] using mul_comm b a

/-- In a formally real Jordan algebra over a real closed field, every finite-dimensional
submodule closed under multiplication has a unique multiplicative identity of its own. -/
theorem _root_.Submodule.existsUnique_forall_mul_eq_self_of_mul_mem
    {K J : Type*} [Field K] [IsRealClosed K]
    [NonUnitalNonAssocCommSemiring J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
    [IsFormallyReal J] (I : Submodule K J) [Module.Finite K I]
    (hmul : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I) :
    ∃! e : I, ∀ x : I, (e : J) * (x : J) = (x : J) := by
  let S := I.toNonUnitalSubalgebra fun a b ha hb ↦ hmul a ha b hb
  -- By definition of toNonUnitalSubalgebra, S and I have the same subtype and module.
  have : Module.Finite K S := inferInstanceAs (Module.Finite K I)
  have : IsFormallyReal S := IsFormallyReal.of_injective
    (NonUnitalSubsemiringClass.subtype S) (NonUnitalSubsemiringClass.subtype_injective S)
  have : IsCommJordan S := ⟨fun a b ↦ Subtype.ext (by
    simp only [NonUnitalSubalgebra.coe_mul, IsCommJordan.lmul_comm_rmul_rmul])⟩
  simpa only [Subtype.ext_iff, NonUnitalSubalgebra.coe_mul] using!
    existsUnique_forall_mul_eq_self K (J := S)

end TauCeti.Jordan
