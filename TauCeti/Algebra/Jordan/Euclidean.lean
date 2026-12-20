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
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Coroot

/-!
# The Euclidean condition for Jordan algebras

Over a real closed field, a finite-dimensional Jordan algebra is formally real exactly
when its trace form is positive definite (`isFormallyReal_iff_posDef_traceForm`).
For a unital algebra under the same hypotheses, this is also equivalent to the
existence of a positive definite symmetric associative form
(`formallyReal_iff_exists_associativeForm`).

In a finite-dimensional formally real Jordan algebra over a real closed field,
every submodule closed under multiplication has a unique identity of its own
(`Submodule.existsUnique_forall_mul_eq_self_of_mul_mem`). This applies to every ideal
and to the whole algebra, even without assuming an ambient unit.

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

/-- In a finite-dimensional formally real Jordan algebra over a real closed
field, every submodule closed under multiplication contains a unique element
acting as its multiplicative identity. -/
theorem _root_.Submodule.existsUnique_forall_mul_eq_self_of_mul_mem
    {K J : Type*} [Field K] [IsRealClosed K]
    [NonUnitalNonAssocCommSemiring J] [Module K J] [SMulCommClass K J J] [IsCommJordan J]
    [Module.Finite K J] [IsFormallyReal J] (I : Submodule K J)
    (hmul : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I) :
    ∃! e : I, ∀ x : I, (e : J) * (x : J) = (x : J) := by
  let : NonUnitalNonAssocCommRing J :=
    { ‹NonUnitalNonAssocCommSemiring J›,
      Module.addCommMonoidToAddCommGroup K (M := J) with }
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  have hτ := (posDef_traceForm K (J := J)).anisotropic
  have hIτ := LinearMap.BilinForm.anisotropic_toQuadraticMap_restrict _ hτ I
  -- Anisotropy on I gives a representation using the ambient trace form.
  obtain ⟨e, he⟩ := LinearMap.BilinForm.exists_forall_apply_eq (B := traceForm K) hIτ
    ((mulTrace K).domRestrict I)
  simp only [LinearMap.domRestrict_apply, Subtype.forall] at he
  refine existsUnique_of_exists_of_unique ⟨e, ?_⟩ ?_
  · intro x
    -- Pair e * x - x with itself, using the defining equation for e at x * (e * x - x).
    have hd := I.sub_mem (hmul _ e.property _ x.property) x.property
    apply sub_eq_zero.mp
    apply hτ
    rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.sub_left, sub_eq_zero]
    simpa only [traceForm_apply, mulTrace_assoc] using he _ (hmul _ x.property _ hd)
  · intro a b ha hb
    apply Subtype.ext
    simpa only [ha, hb] using mul_comm (b : J) (a : J)

end TauCeti.Jordan
