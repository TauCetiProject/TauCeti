/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.BetaGamma.Basic
public import TauCeti.Algebra.Vertex.FieldDegree
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.MvPolynomial.RestrictSupport
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation

/-!
# Gradings of the beta-gamma vertex algebra

The polynomial beta-gamma Fock space `TauCeti.BetaGamma.formalVertexAxioms` is graded by
conformal degree and by the charges of its pairs. Both gradings, and every combination of them,
are weighted gradings of the polynomial carrier: for an additive group `M`, a unit degree
`s : M` and beta weights `b : ι → M`, the creation variable of `β_(a,-k-1)` gets the weight
`b a + k • s` and that of `γ_(a,-k)` the weight `(k + 1) • s - b a`
(`TauCeti.BetaGamma.weight`). The beta field of the pair `a` then has weight `b a` and the gamma
field the weight `s - b a`; the beta modes `β_(a,n)` shift weights by `b a - (n + 1) • s`, the
physical gamma modes `γ_(a,n)` by `(1 - n) • s - b a`, and translation by `s`.

The main result, `TauCeti.BetaGamma.isHomogeneous_ncoeff_formalVertexAxioms_field`, says that the
field of every state of weight `m` has modes `v₍ₙ₎` homogeneous of degree `m - (n + 1) • s`.
The usual specializations are:

* the conformal degree, `M = ℤ`, `s = 1`, `b = 1`: `β_(a,-k-1)` has degree `k + 1` and
  `γ_(a,-k)` degree `k`, and every field is graded in the sense of
  `VertexOperator.HasWeight` (`TauCeti.BetaGamma.hasWeight_formalVertexAxioms_field`);
* the charge, `M = ι →₀ ℤ`, `s = 0`, `b a = Finsupp.single a 1`: beta of the pair `a` has
  charge `+e_a` and gamma `-e_a`. A map `ι → Λ` to a weight lattice, for instance sending each
  positive root to itself, turns charges into root weights;
* the bigrading by degree and charge, `M = ℤ × (ι →₀ ℤ)`, `s = (1, 0)` and
  `b a = (1, Finsupp.single a 1)`.

The gamma zero modes have conformal degree zero (`TauCeti.BetaGamma.degree`), so the
degree-zero space is the polynomial algebra on the states `γ_(a,0) 1`
(`TauCeti.BetaGamma.weightedHomogeneousSubmodule_degree_zero_eq_range_rename`) and is not a
finitely generated module once there is a pair
(`TauCeti.BetaGamma.not_finite_weightedHomogeneousSubmodule_degree_zero`): no finite unrefined
graded dimension exists. With finitely many pairs the pieces of the bigrading by degree and
charge (`TauCeti.BetaGamma.degreeCharge`) are finite free modules, of rank the number of exponent
vectors of that bidegree (`TauCeti.BetaGamma.finrank_weightedHomogeneousSubmodule_degreeCharge`).
The two-variable character of the beta-gamma system is the generating function of these ranks.

The induction over monomials that grades every field follows the Heisenberg case
(`TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Graded`), which adapts the field-degree theorem
`HeisenbergNVertex.YN_gradedField_of_mem` of Fedor K. Popov's
[Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA), revision
faedf8eb9e3fe275d3ac09e645aac694e496e965.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press (2007),
  §5.4.1, for the beta-gamma Fock module, its grading and its translation operator.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.BetaGamma

open MvPolynomial

variable {ι R M : Type*} [CommRing R] [AddCommGroup M]

/-! ### The weights of the creation variables -/

/-- The weight of a creation variable of the beta-gamma Fock space for the unit degree `s` and
the beta weights `b`: the variable of `β_(a,-k-1)` has weight `b a + k • s` and the variable of
`γ_(a,-k)` has weight `(k + 1) • s - b a`. These are the weighted gradings for which the beta
field of the pair `a` has weight `b a`, the gamma field has weight `s - b a`, and the `n`-th mode
of the field of a state of weight `m` shifts weights by `m - (n + 1) • s`. -/
def weight (s : M) (b : ι → M) (i : ι × (ℕ ⊕ ℕ)) : M :=
  Sum.elim (fun k ↦ b i.1 + k • s) (fun k ↦ (k + 1) • s - b i.1) i.2

/-- The weight of a beta creation variable. -/
@[simp]
theorem weight_inl (s : M) (b : ι → M) (a : ι) (k : ℕ) :
    weight s b (a, Sum.inl k) = b a + k • s := by
  simp only [weight, Sum.elim_inl]

/-- The weight of a gamma creation variable. -/
@[simp]
theorem weight_inr (s : M) (b : ι → M) (a : ι) (k : ℕ) :
    weight s b (a, Sum.inr k) = (k + 1) • s - b a := by
  simp only [weight, Sum.elim_inr]

/-- Raising the creation level of a variable adds the unit degree to its weight. -/
theorem weight_map_succ (s : M) (b : ι → M) (i : ι × (ℕ ⊕ ℕ)) :
    weight s b (i.1, Sum.map Nat.succ Nat.succ i.2) = weight s b i + s := by
  obtain ⟨a, k | k⟩ := i <;> simp [succ_nsmul] <;> abel

/-- The conformal degree of a creation variable: `β_(a,-k-1)` has degree `k + 1` and `γ_(a,-k)`
has degree `k`. -/
abbrev degree : ι × (ℕ ⊕ ℕ) → ℤ :=
  weight 1 1

-- `degree` is reducible, so `weight_inl` and `weight_inr` also match it; the higher priority
-- makes `simp` use the specialized forms below.
/-- The conformal degree of a beta creation variable. -/
@[simp high]
theorem degree_inl (a : ι) (k : ℕ) : degree (a, Sum.inl k) = k + 1 := by
  simp only [weight_inl, Pi.one_apply, nsmul_eq_mul, mul_one]
  ring

/-- The conformal degree of a gamma creation variable. -/
@[simp high]
theorem degree_inr (a : ι) (k : ℕ) : degree (a, Sum.inr k) = k := by
  simp only [weight_inr, Pi.one_apply, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The conformal degrees of the creation variables are nonnegative. -/
theorem degree_nonneg (i : ι × (ℕ ⊕ ℕ)) : 0 ≤ degree i := by
  obtain ⟨a, k | k⟩ := i
  · rw [degree_inl]
    omega
  · rw [degree_inr]
    omega

/-- The only creation variables of conformal degree zero are those of the gamma zero modes. -/
theorem degree_eq_zero_iff (i : ι × (ℕ ⊕ ℕ)) : degree i = 0 ↔ i = (i.1, Sum.inr 0) := by
  obtain ⟨a, k | k⟩ := i
  · simp only [degree_inl, Prod.mk.injEq, reduceCtorEq, and_false, iff_false]
    omega
  · simp only [degree_inr, Prod.mk.injEq, Sum.inr.injEq, true_and]
    omega

/-! ### Homogeneity of the modes and of translation -/

/-- The negative beta mode `β_(a,-k-1)` multiplies by the creation variable of level `k`. -/
private theorem betaMode_neg_natCast_sub_one {R : Type*} [CommSemiring R] (a : ι) (k : ℕ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    betaMode a (-(k : ℤ) - 1) p = X (a, Sum.inl k) * p := by
  rw [betaMode_apply_of_neg a (by omega), neg_sub, sub_neg_eq_add, add_sub_cancel_left,
    Int.toNat_natCast]

/-- The nonpositive gamma mode `γ_(a,-k)` multiplies by the creation variable of level `k`. -/
private theorem gammaMode_neg_natCast (a : ι) (k : ℕ) (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    gammaMode a (-(k : ℤ)) p = X (a, Sum.inr k) * p := by
  rw [gammaMode_apply_of_nonpos a (by omega), neg_neg, Int.toNat_natCast]

/-- The beta mode `β_(a,n)` shifts weights by `b a - (n + 1) • s`. -/
theorem isHomogeneous_betaMode {R : Type*} [CommSemiring R] (s : M) (b : ι → M) (a : ι)
    (n : ℤ) :
    (betaMode (R := R) a n).IsHomogeneous (weightedHomogeneousSubmodule R (weight s b))
      (weightedHomogeneousSubmodule R (weight s b)) (b a - (n + 1) • s) := by
  refine LinearMap.isHomogeneous_def.mpr fun m p hp ↦ ?_
  rw [mem_weightedHomogeneousSubmodule] at hp ⊢
  rcases lt_or_ge n 0 with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [betaMode_neg_natCast_sub_one]
    convert (isWeightedHomogeneous_X R (weight s b) (a, Sum.inl k)).mul hp using 1
    simp only [weight_inl, sub_add_cancel, neg_smul, natCast_zsmul, sub_neg_eq_add]
    abel
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    rw [betaMode_apply_of_nonneg a hn, Int.toNat_natCast]
    refine hp.pderiv ?_
    simp only [weight_inr, ← natCast_zsmul, Nat.cast_add, Nat.cast_one]
    abel

/-- The physical gamma mode `γ_(a,n)` shifts weights by `(1 - n) • s - b a`. -/
theorem isHomogeneous_gammaMode (s : M) (b : ι → M) (a : ι) (n : ℤ) :
    (gammaMode (R := R) a n).IsHomogeneous (weightedHomogeneousSubmodule R (weight s b))
      (weightedHomogeneousSubmodule R (weight s b)) ((1 - n) • s - b a) := by
  refine LinearMap.isHomogeneous_def.mpr fun m p hp ↦ ?_
  rw [mem_weightedHomogeneousSubmodule] at hp ⊢
  rcases le_or_gt n 0 with hn | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [gammaMode_neg_natCast]
    convert (isWeightedHomogeneous_X R (weight s b) (a, Sum.inr k)).mul hp using 1
    simp only [weight_inr, sub_neg_eq_add, ← natCast_zsmul, Nat.cast_add, Nat.cast_one,
      add_comm (1 : ℤ)]
    abel
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [gammaMode_apply_of_pos a hn, add_sub_cancel_right, Int.toNat_natCast]
    refine (hp.pderiv ?_).neg
    rw [weight_inl, ← natCast_zsmul]
    module

/-- Translation raises weights by the unit degree `s`. -/
theorem isHomogeneous_translation {R : Type*} [CommSemiring R] (s : M) (b : ι → M) :
    (translation (R := R) (ι := ι)).toLinearMap.IsHomogeneous
      (weightedHomogeneousSubmodule R (weight s b))
      (weightedHomogeneousSubmodule R (weight s b)) s := by
  refine LinearMap.isHomogeneous_def.mpr fun m p hp ↦ ?_
  refine IsWeightedHomogeneous.derivation s translation (fun i ↦ ?_) hp
  rw [translation_X, ← weight_map_succ, ← mem_weightedHomogeneousSubmodule]
  exact nsmul_mem (isWeightedHomogeneous_X R (weight s b) _) _

/-- The modes of the beta field of the pair `a` are those of a field of weight `b a`. -/
theorem isHomogeneous_ncoeff_betaField (s : M) (b : ι → M) (a : ι) (n : ℤ) :
    ((betaField (R := R) a)[[n]]).IsHomogeneous (weightedHomogeneousSubmodule R (weight s b))
      (weightedHomogeneousSubmodule R (weight s b)) (b a - (n + 1) • s) := by
  rw [ncoeff_betaField]
  exact isHomogeneous_betaMode s b a n

/-- The modes of the gamma field of the pair `a` are those of a field of weight `s - b a`. -/
theorem isHomogeneous_ncoeff_gammaField (s : M) (b : ι → M) (a : ι) (n : ℤ) :
    ((gammaField (R := R) a)[[n]]).IsHomogeneous (weightedHomogeneousSubmodule R (weight s b))
      (weightedHomogeneousSubmodule R (weight s b)) (s - b a - (n + 1) • s) := by
  rw [ncoeff_gammaField]
  convert isHomogeneous_gammaMode s b a (n + 1) using 1
  module

/-! ### Homogeneity of all fields -/

section VertexAlgebra

variable [HasUniqueDiv (MvPolynomial (ι × (ℕ ⊕ ℕ)) R)]

/-- Multiplying by a beta creation variable is a negative beta mode, so its field is an
`n`-th product with the beta field. -/
private theorem formalVertexAxioms_field_X_inl_mul (a : ι) (k : ℕ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    (formalVertexAxioms (R := R)).field (X (a, Sum.inl k) * p) =
      VertexOperator.nthProduct (-(k : ℤ) - 1) (betaField a)
        ((formalVertexAxioms (R := R)).field p) := by
  rw [← formalVertexAxioms_field_betaMode_apply, betaMode_neg_natCast_sub_one]

/-- Multiplying by a gamma creation variable is a nonpositive gamma mode, so its field is an
`n`-th product with the gamma field. -/
private theorem formalVertexAxioms_field_X_inr_mul (a : ι) (k : ℕ)
    (p : MvPolynomial (ι × (ℕ ⊕ ℕ)) R) :
    (formalVertexAxioms (R := R)).field (X (a, Sum.inr k) * p) =
      VertexOperator.nthProduct (-(k : ℤ) - 1) (gammaField a)
        ((formalVertexAxioms (R := R)).field p) := by
  rw [← formalVertexAxioms_field_gammaMode_apply, sub_add_cancel, gammaMode_neg_natCast]

/-- The field of a monomial has modes of the degrees given by its weight. -/
private theorem isHomogeneous_ncoeff_formalVertexAxioms_field_monomial (s : M) (b : ι → M)
    (d : ι × (ℕ ⊕ ℕ) →₀ ℕ) (r : R) (n : ℤ) :
    (((formalVertexAxioms (R := R)).field (monomial d r))[[n]]).IsHomogeneous
      (weightedHomogeneousSubmodule R (weight s b)) (weightedHomogeneousSubmodule R (weight s b))
      (Finsupp.weight (weight s b) d - (n + 1) • s) := by
  induction d using Finsupp.induction_add_single_one generalizing n with
  | zero =>
    rw [monomial_zero', C_eq_smul_one, map_smul, ← formalVertexAxioms_vacuum,
      FormalVertexAxioms.field_vacuum, map_smul, map_zero]
    exact (VertexOperator.isHomogeneous_ncoeff_idField _ s n).smul r
  | add_single_one i d ih =>
    rw [monomial_add_single, pow_one, mul_comm, map_add, Finsupp.weight_single, one_smul]
    obtain ⟨a, k | k⟩ := i
    · rw [formalVertexAxioms_field_X_inl_mul]
      convert VertexOperator.isHomogeneous_ncoeff_nthProduct
        (isHomogeneous_ncoeff_betaField s b a) ih _ n using 1
      simp only [weight_inl, sub_add_cancel, neg_smul, natCast_zsmul, sub_neg_eq_add]
      abel
    · rw [formalVertexAxioms_field_X_inr_mul]
      convert VertexOperator.isHomogeneous_ncoeff_nthProduct
        (isHomogeneous_ncoeff_gammaField s b a) ih _ n using 1
      simp only [weight_inr, sub_add_cancel, neg_smul, natCast_zsmul, sub_neg_eq_add, add_smul,
        one_smul]
      abel

/-- **The fields of the beta-gamma vertex algebra are graded** by every weight
`TauCeti.BetaGamma.weight s b`: if the state `v` has weight `m`, then its mode `v₍ₙ₎` is
homogeneous of degree `m - (n + 1) • s`. -/
theorem isHomogeneous_ncoeff_formalVertexAxioms_field (s : M) (b : ι → M) {m : M}
    {v : MvPolynomial (ι × (ℕ ⊕ ℕ)) R} (hv : v ∈ weightedHomogeneousSubmodule R (weight s b) m)
    (n : ℤ) :
    (((formalVertexAxioms (R := R)).field v)[[n]]).IsHomogeneous
      (weightedHomogeneousSubmodule R (weight s b)) (weightedHomogeneousSubmodule R (weight s b))
      (m - (n + 1) • s) := by
  induction hv using IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero, Pi.zero_apply] using LinearMap.isHomogeneous_zero _ _ _
  | add p q _ _ hp hq => simpa only [map_add, Pi.add_apply] using hp.add hq
  | monomial d r hd =>
    rw [← hd]
    exact isHomogeneous_ncoeff_formalVertexAxioms_field_monomial s b d r n

/-- **The beta-gamma vertex algebra is graded by conformal degree**: in the grading where
`β_(a,-k-1)` has degree `k + 1` and `γ_(a,-k)` has degree `k`, a state of degree `d` has a field
of weight `d`. -/
theorem hasWeight_formalVertexAxioms_field {d : ℤ} {v : MvPolynomial (ι × (ℕ ⊕ ℕ)) R}
    (hv : v ∈ weightedHomogeneousSubmodule R degree d) :
    VertexOperator.HasWeight (weightedHomogeneousSubmodule R degree) d
      ((formalVertexAxioms (R := R)).field v) := by
  refine VertexOperator.hasWeight_iff_isHomogeneous.mpr fun n ↦ ?_
  simpa only [smul_eq_mul, mul_one, sub_sub] using
    isHomogeneous_ncoeff_formalVertexAxioms_field (1 : ℤ) 1 hv n

end VertexAlgebra

/-! ### The degree-zero space -/

/-- **The degree-zero space is the polynomial algebra of the gamma zero modes**: a state has
conformal degree zero exactly when it is a polynomial in the states `γ_(a,0) 1`. -/
theorem weightedHomogeneousSubmodule_degree_zero_eq_range_rename {R : Type*} [CommSemiring R] :
    weightedHomogeneousSubmodule R (degree (ι := ι)) 0 =
      LinearMap.range (rename (R := R) fun a : ι ↦ (a, (Sum.inr 0 : ℕ ⊕ ℕ))).toLinearMap := by
  ext p
  rw [mem_weightedHomogeneousSubmodule, LinearMap.mem_range]
  constructor
  · intro hp
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p (fun a : ι ↦ (a, Sum.inr 0))
      (fun a a' h ↦ congrArg Prod.fst h) fun i hi ↦ by
        obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
        have hle := Finsupp.le_weight_of_ne_zero degree_nonneg
          (Finsupp.mem_support_iff.mp hid)
        rw [hp (mem_support_iff.mp hd)] at hle
        exact ⟨i.1, ((degree_eq_zero_iff i).mp
          (le_antisymm hle (degree_nonneg i))).symm⟩
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl⟩
    refine IsWeightedHomogeneous.rename (w := 0) (fun d _ ↦ ?_) _ fun a ↦ ?_
    · simp [Finsupp.weight_apply]
    · simp

/-- With at least one pair, the degree-zero space is not a finitely generated module: the
powers of a gamma zero mode state are linearly independent. -/
theorem not_finite_weightedHomogeneousSubmodule_degree_zero {R : Type*} [CommSemiring R]
    [StrongRankCondition R] [Nonempty ι] :
    ¬ Module.Finite R (weightedHomogeneousSubmodule R (degree (ι := ι)) 0) := by
  intro hfin
  obtain ⟨a⟩ := ‹Nonempty ι›
  let f : ℕ → weightedHomogeneousSubmodule R (degree (ι := ι)) 0 := fun k ↦
    ⟨monomial (Finsupp.single (a, Sum.inr 0) k) 1,
      isWeightedHomogeneous_monomial _ _ _ (by rw [Finsupp.weight_single, degree_inr]; simp)⟩
  have hf : LinearIndependent R f := by
    apply LinearIndependent.of_comp (weightedHomogeneousSubmodule R _ 0).subtype
    have h := (basisMonomials (ι × (ℕ ⊕ ℕ)) R).linearIndependent.comp _
      (Finsupp.single_injective (a, Sum.inr 0))
    rw [coe_basisMonomials] at h
    simpa only [f, Function.comp_def, Submodule.coe_subtype] using h
  exact Infinite.not_finite (α := ℕ) hf.finite

/-! ### Finite pieces of the bigrading by degree and charge -/

/-- The bigrading by conformal degree and charge: `β_(a,-k-1)` has bidegree `(k + 1, e_a)` and
`γ_(a,-k)` has bidegree `(k, -e_a)`. -/
abbrev degreeCharge : ι × (ℕ ⊕ ℕ) → ℤ × (ι →₀ ℤ) :=
  weight (1, 0) fun a ↦ (1, Finsupp.single a 1)

-- As for `degree`, the higher priority makes `simp` prefer these to `weight_inl`/`weight_inr`.
/-- The bidegree of a beta creation variable. -/
@[simp high]
theorem degreeCharge_inl (a : ι) (k : ℕ) :
    degreeCharge (a, Sum.inl k) = ((k + 1 : ℤ), Finsupp.single a 1) := by
  simp only [weight_inl, Prod.smul_mk, nsmul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk,
    add_zero]
  ring_nf

/-- The bidegree of a gamma creation variable. -/
@[simp high]
theorem degreeCharge_inr (a : ι) (k : ℕ) :
    degreeCharge (a, Sum.inr k) = ((k : ℤ), -Finsupp.single a 1) := by
  simp only [weight_inr, Prod.smul_mk, nsmul_eq_mul, mul_one, smul_zero, Prod.mk_sub_mk,
    zero_sub]
  push_cast
  ring_nf

/-- Twice the degree minus the total charge of a bidegree. -/
private def twiceDegreeSubCharge : ℤ × (ι →₀ ℤ) →+ ℤ :=
  2 • AddMonoidHom.fst ℤ (ι →₀ ℤ) -
    (Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℤ).comp (AddMonoidHom.snd ℤ (ι →₀ ℤ))

/-- The positive natural weight `2 k + 1` of a creation variable at level `k`. -/
private def levelWeight (i : ι × (ℕ ⊕ ℕ)) : ℕ :=
  2 * Sum.elim id id i.2 + 1

/-- Twice the degree minus the total charge is the positive natural weight `2 k + 1` of the
creation variable at level `k`. -/
private theorem twiceDegreeSubCharge_comp_degreeCharge :
    (Nat.castAddMonoidHom ℤ) ∘ levelWeight = twiceDegreeSubCharge ∘ degreeCharge (ι := ι) := by
  funext i
  obtain ⟨a, k | k⟩ := i
  · simp [levelWeight, twiceDegreeSubCharge]
    ring
  · simp [levelWeight, twiceDegreeSubCharge, Finsupp.sum_neg_index]

/-- With finitely many pairs, only finitely many exponent vectors have a given bidegree. -/
theorem finite_setOf_weight_degreeCharge_eq [Finite ι] (m : ℤ × (ι →₀ ℤ)) :
    {d : ι × (ℕ ⊕ ℕ) →₀ ℕ | Finsupp.weight degreeCharge d = m}.Finite := by
  have hfin : {i | levelWeight (ι := ι) i ≤ (twiceDegreeSubCharge m).toNat}.Finite := by
    refine (Set.finite_univ.prod
      ((Set.finite_Iic (twiceDegreeSubCharge m).toNat).image Sum.inl |>.union
        ((Set.finite_Iic (twiceDegreeSubCharge m).toNat).image Sum.inr))).subset ?_
    rintro ⟨a, k | k⟩ hk <;> simp [levelWeight] at hk ⊢ <;> omega
  refine (Finsupp.finite_of_nat_weight_eq_of_finite_le levelWeight
    (fun _ ↦ by simp [levelWeight]) _ hfin).subset ?_
  intro d hd
  rw [Set.mem_ofPred_eq] at hd ⊢
  have h := Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) levelWeight d
  rw [twiceDegreeSubCharge_comp_degreeCharge, Finsupp.weight_comp, hd] at h
  simp only [Nat.coe_castAddMonoidHom] at h
  omega

/-- With finitely many pairs, each piece of the bigrading by degree and charge is finitely
generated. -/
instance {R : Type*} [CommSemiring R] [Finite ι] (m : ℤ × (ι →₀ ℤ)) :
    Module.Finite R (weightedHomogeneousSubmodule R (degreeCharge (ι := ι)) m) := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  have := (finite_setOf_weight_degreeCharge_eq m).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport R _)

/-- The rank of a piece of the bigrading by degree and charge is the number of exponent vectors of
that bidegree, which is finite when there are finitely many pairs
(`TauCeti.BetaGamma.finite_setOf_weight_degreeCharge_eq`): these ranks are the coefficients of the
beta-gamma character. -/
theorem finrank_weightedHomogeneousSubmodule_degreeCharge {R : Type*} [CommSemiring R]
    [StrongRankCondition R] (m : ℤ × (ι →₀ ℤ)) :
    Module.finrank R (weightedHomogeneousSubmodule R (degreeCharge (ι := ι)) m) =
      Nat.card {d : ι × (ℕ ⊕ ℕ) →₀ ℕ | Finsupp.weight degreeCharge d = m} := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported]
  exact finrank_restrictSupport R _

end TauCeti.BetaGamma
