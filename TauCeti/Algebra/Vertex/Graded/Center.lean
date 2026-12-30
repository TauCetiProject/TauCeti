/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Center
public import TauCeti.Algebra.Vertex.Graded
public import TauCeti.RingTheory.DifferentialPolynomial.Basic
public import TauCeti.RingTheory.PowerSeries.EulerTransform
public import Mathlib.RingTheory.GradedAlgebra.Basic
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries

/-!
# The center of a graded vertex algebra is graded

Let `V = ⨁ₚ V_p` be a graded formal vertex algebra (`TauCeti.GradedFormalVertexAxioms`). A mode of
a homogeneous state shifts weights by a fixed amount, so it commutes with taking weight components
up to this shift (`TauCeti.GradedFormalVertexAxioms.coe_decompose_ncoeff_field_apply`). Hence the
center `𝔷` of `V`, the space of states killed by all nonnegative modes, contains the weight
components of its elements, and `𝔷 = ⨁ₚ 𝔷_p` for `𝔷_p = 𝔷 ∩ V_p`. If `V` is uniquely divisible, for
instance over a `ℚ`-algebra, then `𝔷` is a commutative algebra for the product `u₍₋₁₎ v`, with the
translation as a derivation. It is a graded algebra, and the derivation has degree one.

If `𝔷` is a free commutative differential algebra on homogeneous generators `zᵢ` of weights `dᵢ`,
then it is the polynomial algebra on the states `Tᵏ zᵢ` of weights `dᵢ + k`. If only finitely many
`dᵢ` are at most `n`, for every `n`, then the generating series of the ranks of the `𝔷_p` is
`∏ᵢ ∏ₖ (1 - q ^ (dᵢ + k))⁻¹`. This is how the character of the center of an affine vertex algebra
at the critical level is computed.

## Main definitions

* `TauCeti.GradedFormalVertexAxioms.centerGrading`: the weight spaces of the center, which make it a
  graded algebra.

## Main results

* `TauCeti.GradedFormalVertexAxioms.isHomogeneous_center`: the center contains the weight components
  of its elements.
* `TauCeti.GradedFormalVertexAxioms.centerDerivation_apply_mem_centerGrading`: the derivation of the
  center raises weights by one.
* `TauCeti.GradedFormalVertexAxioms.finrank_centerGrading_of_bijective_lift`,
  `TauCeti.GradedFormalVertexAxioms.hasProd_finrank_centerGrading_of_bijective_lift`: the ranks of
  the weight spaces of a differentially free center, and their generating series.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §1.3 for gradings and
  §3.3 for the center.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.3 and
  §4.3, for the character of the center of the affine vertex algebra at the critical level.
-/

public section

noncomputable section

open scoped VertexOperator DirectSum

namespace TauCeti.GradedFormalVertexAxioms

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable (A : GradedFormalVertexAxioms R V)

/-- The weight components of the states of a graded formal vertex algebra. -/
instance : DirectSum.Decomposition A.grading :=
  A.isInternal_grading.chooseDecomposition

/-- **Modes of homogeneous states and weight components.** For `a` of weight `p`, the component of
`a₍ₙ₎ v` of weight `p + q - n - 1` is `a₍ₙ₎ v_q`, where `v_q` is the component of `v` of
weight `q`. -/
theorem coe_decompose_ncoeff_field_apply {p q r : ℕ} {n : ℤ} {a : V} (ha : a ∈ A.grading p)
    (hr : (r : ℤ) = p + q - n - 1) (v : V) :
    (DirectSum.decompose A.grading (((A.field a)[[n]]) v) r : V) =
      ((A.field a)[[n]]) (DirectSum.decompose A.grading v q) := by
  induction v using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | @homogeneous q' v =>
    obtain rfl | hq := eq_or_ne q' q
    · rw [DirectSum.decompose_of_mem_same _ (A.ncoeff_field_apply_mem_grading ha v.property hr),
        DirectSum.decompose_of_mem_same _ v.property]
    rw [DirectSum.decompose_of_mem_ne _ v.property hq, map_zero]
    obtain hneg | hpos := le_or_gt (p + q' : ℤ) n
    · simp [A.ncoeff_field_apply_eq_zero ha v.property hneg]
    · exact DirectSum.decompose_of_mem_ne _ (A.ncoeff_field_apply_mem_grading
        (r := (p + q' - n - 1).toNat) ha v.property (by omega)) (by omega)

/-- **The center is homogeneous**: it contains the weight components of its elements. -/
theorem isHomogeneous_center : DirectSum.SetLike.IsHomogeneous A.grading A.center := by
  intro q v hv
  rw [FormalVertexAxioms.mem_center] at hv ⊢
  intro a n hn
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | @homogeneous p a =>
    obtain hneg | hpos := le_or_gt (p + q : ℤ) n
    · exact A.ncoeff_field_apply_eq_zero a.property (SetLike.coe_mem _) hneg
    · rw [← A.coe_decompose_ncoeff_field_apply (r := (p + q - n - 1).toNat) a.property (by omega),
        hv a n hn]
      simp

/-- The weight spaces of the center: the piece of weight `p` consists of the central states of
weight `p`. -/
def centerGrading (p : ℕ) : Submodule R A.center :=
  (A.grading p).comap A.center.subtype

/-- A central state has weight `p` in the center if and only if it has weight `p` in the vertex
algebra. -/
@[simp]
theorem mem_centerGrading_iff {p : ℕ} {z : A.center} :
    z ∈ A.centerGrading p ↔ (z : V) ∈ A.grading p :=
  Iff.rfl

/-- The weight space `𝔷_p` of the center has the rank of `𝔷 ∩ V_p`. -/
theorem finrank_centerGrading (p : ℕ) :
    Module.finrank R (A.centerGrading p) = Module.finrank R ↥(A.center ⊓ A.grading p) := by
  rw [← Submodule.map_comap_subtype]
  exact (Submodule.equivMapOfInjective _ A.center.subtype_injective _).finrank_eq

/-- The center is the internal direct sum of its weight spaces. -/
theorem isInternal_centerGrading : DirectSum.IsInternal A.centerGrading :=
  TauCeti.DirectSum.isInternal_comap A.grading A.centerGrading A.center.subtype
    Subtype.val_injective (fun _ _ ↦ Iff.rfl)
    fun p z ↦ ⟨⟨_, A.isHomogeneous_center p z.property⟩, rfl⟩

variable [HasUniqueDiv V]

/-- The weights of central states add under multiplication. -/
instance : SetLike.GradedMonoid A.centerGrading where
  one_mem := A.vacuum_mem_grading_zero
  mul_mem p q u v hu hv := by
    rw [mem_centerGrading_iff, FormalVertexAxioms.coe_center_mul]
    exact A.ncoeff_field_apply_mem_grading hu hv (by push_cast; ring)

/-- The center is a graded algebra. -/
instance : GradedAlgebra A.centerGrading :=
  A.isInternal_centerGrading.gradedAlgebra

/-- **The derivation of the center has degree one**: translation raises weights by one. -/
theorem centerDerivation_apply_mem_centerGrading {p : ℕ} {z : A.center}
    (hz : z ∈ A.centerGrading p) : A.centerDerivation z ∈ A.centerGrading (p + 1) := by
  rw [mem_centerGrading_iff, FormalVertexAxioms.coe_centerDerivation_apply]
  exact A.translation_apply_mem_grading hz

/-- The `k`-th power of the derivation of the center raises weights by `k`. -/
theorem iterate_centerDerivation_apply_mem_centerGrading {p : ℕ} {z : A.center}
    (hz : z ∈ A.centerGrading p) (k : ℕ) :
    A.centerDerivation^[k] z ∈ A.centerGrading (p + k) := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact A.centerDerivation_apply_mem_centerGrading ih

/-! ### The character of a differentially free center -/

section Character

variable {ι : Type*} {z : ι → A.center} {d : ι → ℕ}

/-- **The ranks of the weight spaces of a differentially free center.** If the center is the free
commutative differential algebra on central states `zᵢ` of weights `dᵢ`, then the rank of its weight
space `n` is the number of monomials of weight `n` in the states `Tᵏ zᵢ`, of weights `dᵢ + k`. When
there are infinitely many such monomials, both sides are `0`. -/
theorem finrank_centerGrading_of_bijective_lift [Nontrivial R]
    (hz : ∀ i, z i ∈ A.centerGrading (d i))
    (hbij : Function.Bijective (DifferentialPolynomial.lift A.centerDerivation z)) (n : ℕ) :
    Module.finrank R (A.centerGrading n) =
      Nat.card {e : ι × ℕ →₀ ℕ // Finsupp.weight (fun p : ι × ℕ ↦ d p.1 + p.2) e = n} := by
  refine GradedAlgebra.finrank_eq_natCard_weight A.centerGrading
    (f := fun p : ι × ℕ ↦ A.centerDerivation^[p.2] (z p.1))
    (fun p ↦ A.iterate_centerDerivation_apply_mem_centerGrading (hz p.1) p.2) ?_ n
  convert hbij
  exact MvPolynomial.algHom_ext fun p ↦ by simp

open scoped PowerSeries.WithPiTopology in
/-- **The character of a differentially free center.** If the center is the free commutative
differential algebra on central states `zᵢ` of weights `dᵢ`, only finitely many of which are at most
`n` for each `n`, then the generating series of the ranks of its weight spaces is the convergent
product `∏ᵢ ∏ₖ (1 - q ^ (dᵢ + k))⁻¹`, with coefficients cast into any commutative topological
ring `S`. -/
theorem hasProd_finrank_centerGrading_of_bijective_lift [Nontrivial R]
    (hz : ∀ i, z i ∈ A.centerGrading (d i))
    (hbij : Function.Bijective (DifferentialPolynomial.lift A.centerDerivation z))
    (hd : ∀ n, {i | d i ≤ n}.Finite) (S : Type*) [CommRing S] [TopologicalSpace S] :
    HasProd (fun p : ι × ℕ ↦
        PowerSeries.invOfUnit (1 - PowerSeries.X ^ (d p.1 + p.2) : PowerSeries S) 1)
      (PowerSeries.mk fun n ↦ (Module.finrank R (A.centerGrading n) : S)) := by
  simp_rw [A.finrank_centerGrading_of_bijective_lift hz hbij]
  have hinj : Function.Injective (MvPolynomial.aeval (R := R) z) := by
    have h : MvPolynomial.aeval z = (DifferentialPolynomial.lift A.centerDerivation z).comp
        (MvPolynomial.rename fun i ↦ (i, 0)) := MvPolynomial.algHom_ext fun i ↦ by simp
    rw [h, AlgHom.coe_comp]
    exact hbij.injective.comp (MvPolynomial.rename_injective _ fun _ _ hij ↦ congrArg Prod.fst hij)
  -- A generator of weight zero would be a scalar.
  have hd₀ (i : ι) : d i ≠ 0 :=
    GradedAlgebra.ne_zero_of_injective_aeval A.centerGrading (fun x hx ↦ by
      rw [mem_centerGrading_iff, A.grading_zero, Submodule.mem_span_singleton] at hx
      obtain ⟨r, hr⟩ := hx
      exact Algebra.mem_bot.2 ⟨r, Subtype.ext (by simpa using hr)⟩) hz hinj i
  refine PowerSeries.hasProd_invOfUnit_one_sub_X_pow_natCard_weight
    (fun p ↦ by have := hd₀ p.1; omega) fun n ↦
      ((hd n).prod (Set.finite_le_nat n)).subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_prod] at hp ⊢
  omega

end Character

end TauCeti.GradedFormalVertexAxioms
