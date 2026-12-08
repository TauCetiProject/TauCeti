/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.OreLocalization
public import TauCeti.Algebra.Cluster.BasedChart.Specialization
public import TauCeti.Algebra.Cluster.ExchangeData.DegreePrincipalExtension
public import TauCeti.Algebra.Cluster.Seed.Exchange
public import TauCeti.LinearAlgebra.Matrix.FinsuppBilinForm

import Mathlib.Algebra.Algebra.Prod
import TauCeti.Algebra.Cluster.BasedChart.Subalgebra

/-!
# Central principal extensions of seeds

Adding one central frozen coordinate per mutable direction produces a seed with independent
exchange columns. The enlarged form is the pullback of the original form by forgetting
the new directions. When both seeds mutate at the same mutable label, the enlarged
exchange data and form continue to restrict to those of the original seed.

Specialization sends the added coordinates to one. It acts on the based torus of the
extension by projecting the exponents and evaluating in the original chart.
-/

public section

open nonZeroDivisors

namespace TauCeti.Seed

variable {𝕂 R I J K B D : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
  [Fintype I] [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}

local notation "π" => Finsupp.lcomapDomain (R := ℤ) Sum.inl Sum.inl_injective

attribute [local simp] Finsupp.comapDomain_single Finsupp.comapDomain_single_of_notMem_range

variable [Fintype J] [DecidableEq J] [Semiring D] [Algebra R D] in
/-- The enlarged seed restricts to the given exchange data and its form pairs only
the original exponents. The two charts can lie in different ambient algebras. -/
structure IsCentralFrozenExtension
    (t : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D)
    (s : Seed c row u B) : Prop where
  /-- All exchange data restrict to the original rows. -/
  restrictRows_state : t.state.restrictRows Function.Embedding.inl = s.state
  /-- The form on the extended lattice is the pullback from the original lattice. -/
  form_eq : t.form = s.form.comp π π

variable [Fintype J] [DecidableEq J] [Semiring D] [Algebra R D]
  {s s' : Seed c row u B}
  {t t' : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D}

/-- The form matrix has zero blocks in all the added directions. -/
theorem IsCentralFrozenExtension.formMatrix_eq (h : t.IsCentralFrozenExtension s) :
    t.formMatrix = Matrix.fromBlocks s.formMatrix 0 0 0 := by
  rw [t.formMatrix_def, h.form_eq, LinearMap.BilinForm.toMatrix_comp_lcomapDomain_inl,
    s.formMatrix_def]

/-- Each added coordinate commutes with every normalized monomial of the extended chart. -/
theorem IsCentralFrozenExtension.commute_frozen_monomial (h : t.IsCentralFrozenExtension s)
    (j : J) (a : I ⊕ J →₀ ℤ) :
    Commute (t.chart.monomial (Finsupp.single (Sum.inr j) 1) : D) (t.chart.monomial a : D) := by
  have hleft : t.form (Finsupp.single (Sum.inr j) 1) a = 0 := by
    simp [h.form_eq, LinearMap.BilinForm.comp_apply, Finsupp.lcomapDomain_apply]
  have hright : t.form a (Finsupp.single (Sum.inr j) 1) = 0 := by
    simp [h.form_eq, LinearMap.BilinForm.comp_apply, Finsupp.lcomapDomain_apply]
  rw [Commute, SemiconjBy, t.chart.val_monomial_mul, t.chart.val_monomial_mul]
  simp [hleft, hright, add_comm]

/-- Restricting the extended exchange matrix to the original rows recovers the original
exchange matrix. -/
theorem IsCentralFrozenExtension.submatrix_matrix_inl (h : t.IsCentralFrozenExtension s) :
    t.state.exchange.matrix.submatrix Sum.inl id = s.state.exchange.matrix :=
  (by
    simpa [ExchangeData.restrictRows_exchange, ExchangeMatrix.submatrix_matrix] using
      congrArg (fun d : ExchangeData 𝕂 row ↦ d.exchange.matrix) h.restrictRows_state :
    t.state.exchange.matrix.submatrix (Function.Embedding.inl : I ↪ I ⊕ J) id =
      s.state.exchange.matrix)

/-- The original rows of the extended exchange matrix agree with the original matrix. -/
theorem IsCentralFrozenExtension.matrix_inl (h : t.IsCentralFrozenExtension s)
    (i : I) (k : K) :
    t.state.exchange.matrix (Sum.inl i) k = s.state.exchange.matrix i k :=
  congrFun (congrFun h.submatrix_matrix_inl i) k

/-- A central frozen extension has the same exchange polynomials as the original seed. -/
theorem IsCentralFrozenExtension.polynomial_eq (h : t.IsCentralFrozenExtension s) :
    t.state.polynomial = s.state.polynomial := by
  simpa using congrArg ExchangeData.polynomial h.restrictRows_state

/-- A central frozen extension has the same compatibility weights as the original seed. -/
theorem IsCentralFrozenExtension.weights_eq (h : t.IsCentralFrozenExtension s) :
    t.weights = s.weights := by
  funext k
  rw [t.weights_apply, s.weights_apply, h.formMatrix_eq, Fintype.sum_sum_type]
  simp [h.matrix_inl]

variable [DecidableEq K] in
/-- Simultaneous mutations preserve the restriction of the exchange data and the pullback
of the form. -/
theorem IsCentralFrozenExtension.mutation (h : t.IsCentralFrozenExtension s)
    {k : K} (ht : t.IsMutation k t') (hs : s.IsMutation k s') :
    t'.IsCentralFrozenExtension s' := by
  refine ⟨?_, ?_⟩
  · rw [ht.state_eq, ExchangeData.restrictRows_mutation, h.restrictRows_state, hs.state_eq]
  · apply (LinearMap.BilinForm.toMatrix Finsupp.basisSingleOne).injective
    rw [← formMatrix_def, LinearMap.BilinForm.toMatrix_comp_lcomapDomain_inl, ← formMatrix_def,
      ht.formMatrix_eq, h.formMatrix_eq, formMutation_fromBlocks_zero, h.submatrix_matrix_inl,
      hs.formMatrix_eq]

section Canonical

variable {R : Type*} [CommRing R] [IsDomain R]
  {c : CoefficientSystem 𝕂 R} {u : Rˣ} {B : Type*} [Semiring B] [Algebra R B]
  [Fintype K] [DecidableEq K]

/-- The central principal extension in the skew fraction ring of its based torus.
It uses the original polynomials and compatibility weights and extends the form
by zero in each new frozen direction. -/
noncomputable def centralPrincipalExtension (s : Seed c row u B) :
    let T := QuantumTorus R (I ⊕ K →₀ ℤ) u (s.form.comp π π)
    Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ K)) u (OreLocalization T⁰ T) where
  state := s.state.degreePrincipalExtension
  isNormalized := by simpa [ExchangeData.isNormalized_iff] using s.isNormalized
  form := s.form.comp π π
  isAlt a := by rw [LinearMap.BilinForm.comp_apply]; exact s.isAlt _
  weights := s.weights
  compatibility := by
    apply Matrix.isColumnCompatible_iff.mpr
    intro k i
    cases i with
    | inl i =>
      rw [LinearMap.BilinForm.toMatrix_comp_lcomapDomain_inl, Fintype.sum_sum_type]
      simpa using Matrix.isColumnCompatible_iff.mp s.compatibility k i
    | inr j =>
      rw [LinearMap.BilinForm.toMatrix_comp_lcomapDomain_inl]
      simp
  chart := BasedChart.oreLocalization u _

/-- The canonical extension has the prescribed enlarged exchange data. -/
@[simp]
theorem centralPrincipalExtension_state (s : Seed c row u B) :
    s.centralPrincipalExtension.state = s.state.degreePrincipalExtension :=
  (rfl)

/-- The canonical extension pulls back the original form along the original coordinates. -/
@[simp]
theorem centralPrincipalExtension_form (s : Seed c row u B) :
    s.centralPrincipalExtension.form = s.form.comp π π :=
  (rfl)

/-- The canonical extension keeps the compatibility weights of the original seed. -/
@[simp]
theorem centralPrincipalExtension_weights (s : Seed c row u B) :
    s.centralPrincipalExtension.weights = s.weights :=
  (rfl)

/-- Each normalized monomial of the canonical extension is the Ore numerator of the
corresponding quantum-torus monomial. -/
@[simp]
theorem val_centralPrincipalExtension_monomial (s : Seed c row u B) (a : I ⊕ K →₀ ℤ) :
    (s.centralPrincipalExtension.chart.monomial a :
      OreLocalization (QuantumTorus R (I ⊕ K →₀ ℤ) u (s.form.comp π π))⁰
        (QuantumTorus R (I ⊕ K →₀ ℤ) u (s.form.comp π π))) =
      OreLocalization.numeratorHom (QuantumTorus.monomial u (s.form.comp π π) a) :=
  BasedChart.val_oreLocalization_monomial a

/-- The canonical central principal extension is a central frozen extension. -/
theorem isCentralFrozenExtension_centralPrincipalExtension (s : Seed c row u B) :
    s.centralPrincipalExtension.IsCentralFrozenExtension s :=
  ⟨s.state.restrictRows_degreePrincipalExtension, rfl⟩

/-- The frozen diagonal rules out zero columns in the canonical extension. -/
theorem admissible_centralPrincipalExtension (s : Seed c row u B) :
    s.centralPrincipalExtension.Admissible := by
  rw [admissible_iff]
  intro k hk
  exact False.elim (s.state.degree_ne_zero_int k (by simpa using hk (Sum.inr k)))

end Canonical

section Specialization

/-- One simultaneous mutation step of an extended seed and an original seed in the same
mutable direction, with the new extended coordinate lying in `S`. -/
def SimultaneousMutationStep [DecidableEq K] (S : Set D)
    (p q : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D × Seed c row u B) :
    Prop :=
  ∃ k : K, p.1.IsMutation k q.1 ∧ p.2.IsMutation k q.2 ∧ p.1.exchangeElement k ∈ S

/-- A simultaneous mutation step mutates both seeds in a common direction whose new extended
coordinate lies in `S`. -/
theorem simultaneousMutationStep_iff [DecidableEq K] {S : Set D}
    {p q : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D × Seed c row u B} :
    SimultaneousMutationStep S p q ↔
      ∃ k : K, p.1.IsMutation k q.1 ∧ p.2.IsMutation k q.2 ∧ p.1.exchangeElement k ∈ S :=
  Iff.rfl

variable {A : Type*} [Semiring A] [Algebra R A]
  (f : A →ₐ[R] D) (g : A →ₐ[R] B)

private theorem IsCentralFrozenExtension.exchangeNumerator_mem_range
    (h : t.IsCentralFrozenExtension s) (k : K)
    (hcoord : ∀ i : I ⊕ J,
      ((t.chart.monomial (Finsupp.single i 1) : D),
        (s.chart.monomial (π (Finsupp.single i 1)) : B)) ∈ (f.prod g).range) :
    (t.exchangeElement k * (t.chart.monomial (Finsupp.single (Sum.inl (row k)) 1) : D),
      s.exchangeElement k * (s.chart.monomial (Finsupp.single (row k) 1) : B)) ∈
        (f.prod g).range := by
  let eval := t.chart.eval.prod (s.chart.specializeFrozen h.form_eq)
  have heval : Function.Injective eval := fun a b hab ↦
    t.chart.eval_injective (congrArg Prod.fst hab)
  let M := BasedChart.ofInjective eval heval
  have hm (a : I ⊕ J →₀ ℤ) : (M.monomial a : D × B) =
      ((t.chart.monomial a : D), (s.chart.monomial (π a) : B)) := by
    simp [M, eval]
  have hexp (l : ℕ) : π (t.state.exchangeExponent k l) = s.state.exchangeExponent k l := by
    rw [Finsupp.lcomapDomain_apply]
    exact (ExchangeData.comapDomain_exchangeExponent_restrictRows
      Function.Embedding.inl t.state k l).trans
        (congrArg (fun d : ExchangeData 𝕂 row ↦ d.exchangeExponent k l) h.restrictRows_state)
  let e := Finsupp.single (Sum.inl (row k) : I ⊕ J) (1 : ℤ)
  have hpair :
      (t.exchangeElement k * (t.chart.monomial e : D),
        s.exchangeElement k * (s.chart.monomial (Finsupp.single (row k) 1) : B)) =
        (∑ l ∈ Finset.range ((t.state.polynomial k).degree + 1),
          c.toScalar ((t.state.polynomial k).coeff l) •
            (M.monomial (t.state.exchangeExponent k l) : D × B)) * M.monomial e := by
    apply Prod.ext <;>
      simp [exchangeElement_def, hm, e, Prod.fst_sum, Prod.snd_sum, h.polynomial_eq, hexp,
        Finsupp.lcomapDomain_apply]
  rw [hpair, Finset.sum_mul]
  refine (f.prod g).range.sum_mem fun l _ ↦ ?_
  rw [smul_mul_assoc, M.val_monomial_mul]
  refine (f.prod g).range.smul_mem ((f.prod g).range.smul_mem
    (M.monomial_mem_of_coordinate_mem t.isAlt _ (fun i _ ↦ (hm _).symm ▸ hcoord i) ?_) _) _
  intro i hi
  exfalso
  have hnonneg : 0 ≤ (t.state.exchangeExponent k l + e) i := by
    obtain rfl | hi := eq_or_ne i (Sum.inl (row k))
    · have hself : t.state.exchangeExponent k l (Sum.inl (row k)) = -1 :=
        t.state.exchangeExponent_apply_row_self k l
      simp [e, hself]
    · simpa only [e, Finsupp.add_apply, Finsupp.single_eq_of_ne hi, add_zero] using
        t.state.exchangeExponent_nonneg_of_ne k l hi
  exact (not_lt_of_ge hnonneg) hi

/-- Finite Laurent specialization commutes with one polynomial exchange. If all the current
coordinates specialize and the common source algebra contains a representative of the next
extended coordinate, its specialization is the original exchange element. -/
theorem IsCentralFrozenExtension.specialize_exchangeElement
    (h : t.IsCentralFrozenExtension s) (hf : Function.Injective f) (k : K)
    (hcoord : ∀ i : I ⊕ J, ∃ a : A,
      f a = (t.chart.monomial (Finsupp.single i 1) : D) ∧
        g a = (s.chart.monomial (π (Finsupp.single i 1)) : B))
    {a : A} (ha : f a = t.exchangeElement k) :
    g a = s.exchangeElement k := by
  have hcoords (i : I ⊕ J) :
      ((t.chart.monomial (Finsupp.single i 1) : D),
        (s.chart.monomial (π (Finsupp.single i 1)) : B)) ∈ (f.prod g).range := by
    obtain ⟨b, hb, hb'⟩ := hcoord i
    exact (f.prod g).mem_range.mpr ⟨b, Prod.ext hb hb'⟩
  obtain ⟨p, hp⟩ := (f.prod g).mem_range.mp (h.exchangeNumerator_mem_range f g k hcoords)
  obtain ⟨b, hb, hb'⟩ := hcoord (Sum.inl (row k))
  have hmul : a * b = p := hf (by
    simpa only [map_mul, ha, hb, AlgHom.prod_apply] using (congrArg Prod.fst hp).symm)
  have key := congrArg Prod.snd ((congrArg (f.prod g) hmul).trans hp)
  simp only [map_mul, AlgHom.prod_apply, Prod.mk_mul_mk, hb',
    Finsupp.lcomapDomain_apply, Finsupp.comapDomain_single] at key
  exact (s.chart.monomial (Finsupp.single (row k) 1)).isUnit.mul_right_cancel key

variable [DecidableEq K] in
/-- Specialization of the coordinates propagates through simultaneous mutation when the new
extended coordinate has a representative in the common source algebra. -/
theorem IsCentralFrozenExtension.specialize_coordinates_of_mutation
    (h : t.IsCentralFrozenExtension s) (hf : Function.Injective f) {k : K}
    (ht : t.IsMutation k t') (hs : s.IsMutation k s')
    (hcoord : ∀ i : I ⊕ J, ∃ a : A,
      f a = (t.chart.monomial (Finsupp.single i 1) : D) ∧
        g a = (s.chart.monomial (π (Finsupp.single i 1)) : B))
    (hnext : t.exchangeElement k ∈ f.range) (i : I ⊕ J) :
    ∃ a : A, f a = (t'.chart.monomial (Finsupp.single i 1) : D) ∧
      g a = (s'.chart.monomial (π (Finsupp.single i 1)) : B) := by
  obtain rfl | hi := eq_or_ne i (Sum.inl (row k))
  · obtain ⟨a, ha⟩ := f.mem_range.mp hnext
    exact ⟨a, ht.coordinate_eq ▸ ha,
      by simpa only [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_single, hs.coordinate_eq] using
        h.specialize_exchangeElement f g hf k hcoord ha⟩
  · have ht' := ht.coordinate_eq_of_ne i hi
    have hs' : s'.chart.monomial (π (Finsupp.single i 1)) =
        s.chart.monomial (π (Finsupp.single i 1)) := by
      cases i with
      | inl i =>
        simpa [Finsupp.lcomapDomain_apply] using
          hs.coordinate_eq_of_ne i (fun he ↦ hi (congrArg Sum.inl he))
      | inr j => simp [Finsupp.lcomapDomain_apply]
    rw [ht', hs']
    exact hcoord i

variable [DecidableEq K] in
/-- Along a simultaneous mutation path, every finite representative of an endpoint
coordinate specializes to the corresponding original coordinate. At each step only the
new extended coordinate needs to lie in the range of the initial evaluation. -/
theorem IsCentralFrozenExtension.specialize_coordinates_of_path
    (h : t.IsCentralFrozenExtension s) (hf : Function.Injective f)
    (hcoord : ∀ i : I ⊕ J, ∃ a : A,
      f a = (t.chart.monomial (Finsupp.single i 1) : D) ∧
        g a = (s.chart.monomial (π (Finsupp.single i 1)) : B))
    (hw : Relation.ReflTransGen (SimultaneousMutationStep (f.range : Set D)) (t, s) (t', s'))
    (i : I ⊕ J) {a : A} (ha : f a = (t'.chart.monomial (Finsupp.single i 1) : D)) :
    g a = (s'.chart.monomial (π (Finsupp.single i 1)) : B) := by
  have targets (q : _ × _)
      (hq : Relation.ReflTransGen (SimultaneousMutationStep (f.range : Set D)) (t, s) q) :
      q.1.IsCentralFrozenExtension q.2 ∧
      ∀ j : I ⊕ J, ∃ b : A,
        f b = (q.1.chart.monomial (Finsupp.single j 1) : D) ∧
          g b = (q.2.chart.monomial (π (Finsupp.single j 1)) : B) := by
    induction hq with
    | refl => exact ⟨h, hcoord⟩
    | tail _ step ih =>
      obtain ⟨k, ht', hs', hnext⟩ := step
      exact ⟨ih.1.mutation ht' hs',
        ih.1.specialize_coordinates_of_mutation f g hf ht' hs' ih.2 hnext⟩
  obtain ⟨b, hb, hb'⟩ := (targets (t', s') hw).2 i
  exact hf (ha.trans hb.symm) ▸ hb'

end Specialization

end TauCeti.Seed
