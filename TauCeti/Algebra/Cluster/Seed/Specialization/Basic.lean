/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BasedChart.Specialization
public import TauCeti.Algebra.Cluster.Seed.CentralFrozenExtension
public import TauCeti.Algebra.Cluster.Seed.Mutation
public import TauCeti.Algebra.QuantumTorus.Specialization

import TauCeti.Algebra.Cluster.BasedChart.Subalgebra

/-!
# Specialization of seeds

Given a central frozen extension `t` of `s` and algebra maps `f : A →ₐ[R] D` and `g : A →ₐ[R] B`
from a common source algebra `A` with `f` injective, specialization transports paired
representatives of the coordinates along simultaneous mutations whenever each new extended
coordinate lies in `f.range`. In particular, finite Laurent representatives in the initial
extended quantum torus specialize to the corresponding coordinates of the original seed along
any such path via `TauCeti.BasedChart.specializeFrozen`.

Evaluating the Laurent parameter at one sends the finite Laurent representative of an
exchange element to the classical exchange element in any chart of the specialized
polynomial data at unit parameter. This applies to all coordinates of a one-step mutation.
-/

public section

namespace TauCeti.Seed

variable {𝕂 R I J K B D : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R]
  [Fintype I] [DecidableEq I] [Semiring B] [Algebra R B]
  {c : CoefficientSystem 𝕂 R} {row : K ↪ I} {u : Rˣ}
  [Fintype J] [DecidableEq J] [Semiring D] [Algebra R D]

local notation "π" => Finsupp.lcomapDomain (R := ℤ) Sum.inl Sum.inl_injective

attribute [local simp] Finsupp.comapDomain_single Finsupp.comapDomain_single_of_notMem_range

/-- One simultaneous mutation step of an extended seed and an original seed in the same
mutable direction, with the new extended coordinate lying in `S`. -/
def SimultaneousMutationStepWithin [DecidableEq K] (S : Set D)
    (p q : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D × Seed c row u B) :
    Prop :=
  ∃ k : K, p.1.IsMutation k q.1 ∧ p.2.IsMutation k q.2 ∧ p.1.exchangeElement k ∈ S

/-- A restricted simultaneous mutation step mutates both seeds in a common direction whose
new extended coordinate lies in `S`. -/
theorem simultaneousMutationStepWithin_iff [DecidableEq K] {S : Set D}
    {p q : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D × Seed c row u B} :
    SimultaneousMutationStepWithin S p q ↔
      ∃ k : K, p.1.IsMutation k q.1 ∧ p.2.IsMutation k q.2 ∧ p.1.exchangeElement k ∈ S :=
  Iff.rfl

/-- Forgetting the range membership condition turns a restricted simultaneous mutation step
into an unrestricted simultaneous mutation step. -/
theorem SimultaneousMutationStepWithin.simultaneousMutationStep [DecidableEq K] {S : Set D}
    {p q : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D × Seed c row u B}
    (h : SimultaneousMutationStepWithin S p q) :
    SimultaneousMutationStep p q := by
  obtain ⟨k, ht, hs, _⟩ := simultaneousMutationStepWithin_iff.mp h
  exact simultaneousMutationStep_iff.mpr ⟨k, ht, hs⟩

section Maps

variable {s s' : Seed c row u B}
  {t t' : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D}
  {A : Type*} [Semiring A] [Algebra R A] (f : A →ₐ[R] D) (g : A →ₐ[R] B)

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
  let e := Finsupp.single (Sum.inl (row k) : I ⊕ J) (1 : ℤ)
  have he : π e = Finsupp.single (row k) 1 := by
    simp [e, Finsupp.lcomapDomain_apply]
  have hpair :
      (t.exchangeElement k * (t.chart.monomial e : D),
        s.exchangeElement k * (s.chart.monomial (Finsupp.single (row k) 1) : B)) =
        (∑ l ∈ Finset.range ((t.state.polynomial k).degree + 1),
          c.toScalar ((t.state.polynomial k).coeff l) •
            (M.monomial (t.state.exchangeExponent k l) : D × B)) * M.monomial e := by
    apply Prod.ext
    · simp only [Prod.fst_mul, Prod.fst_sum, Prod.smul_fst, hm]
      rw [t.exchangeElement_def]
    · simp only [Prod.snd_mul, Prod.snd_sum, Prod.smul_snd, hm]
      rw [s.exchangeElement_def, h.polynomial_eq, he]
      simp only [h.lcomapDomain_exchangeExponent]
  rw [hpair, Finset.sum_mul]
  refine (f.prod g).range.sum_mem fun l _ ↦ ?_
  rw [smul_mul_assoc, M.val_monomial_mul]
  refine (f.prod g).range.smul_mem ((f.prod g).range.smul_mem
    (M.monomial_mem_of_coordinate_mem t.isAlt _ (fun i _ ↦ (hm _).symm ▸ hcoord i) ?_) _) _
  intro i hi
  exact (not_lt_of_ge (t.state.exchangeExponent_add_single_nonneg k l i) hi).elim

/-- Given algebra maps `f : A →ₐ[R] D` and `g : A →ₐ[R] B` from a common source algebra
with `f` injective and paired representatives in `A` for all current coordinates of `t` and
`s`, any `a : A` with `f a = t.exchangeElement k` satisfies `g a = s.exchangeElement k`. -/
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
/-- Given algebra maps `f : A →ₐ[R] D` and `g : A →ₐ[R] B` from a common source algebra
with `f` injective, paired representatives in `A` for the current coordinates propagate
across simultaneous mutation whenever the new extended coordinate `t.exchangeElement k`
lies in `f.range`. -/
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
/-- Given algebra maps `f : A →ₐ[R] D` and `g : A →ₐ[R] B` from a fixed source algebra `A`
with `f` injective and paired representatives in `A` for the starting coordinates of `t` and
`s`, along any simultaneous mutation path whose new extended coordinates at each step lie
in `f.range`, every `a : A` with `f a` equal to an endpoint coordinate of `t'` maps under
`g` to the corresponding endpoint coordinate of `s'`. -/
theorem IsCentralFrozenExtension.specialize_coordinates_of_path
    (h : t.IsCentralFrozenExtension s) (hf : Function.Injective f)
    (hcoord : ∀ i : I ⊕ J, ∃ a : A,
      f a = (t.chart.monomial (Finsupp.single i 1) : D) ∧
        g a = (s.chart.monomial (π (Finsupp.single i 1)) : B))
    (hw : Relation.ReflTransGen
      (SimultaneousMutationStepWithin (f.range : Set D)) (t, s) (t', s'))
    (i : I ⊕ J) {a : A} (ha : f a = (t'.chart.monomial (Finsupp.single i 1) : D)) :
    g a = (s'.chart.monomial (π (Finsupp.single i 1)) : B) := by
  have targets (q : _ × _)
      (hq : Relation.ReflTransGen
        (SimultaneousMutationStepWithin (f.range : Set D)) (t, s) q) :
      q.1.IsCentralFrozenExtension q.2 ∧
      ∀ j : I ⊕ J, ∃ b : A,
        f b = (q.1.chart.monomial (Finsupp.single j 1) : D) ∧
          g b = (q.2.chart.monomial (π (Finsupp.single j 1)) : B) := by
    induction hq with
    | refl => exact ⟨h, hcoord⟩
    | tail _ step ih =>
      obtain ⟨k, ht', hs', hnext⟩ := simultaneousMutationStepWithin_iff.mp step
      exact ⟨ih.1.mutation ht' hs',
        ih.1.specialize_coordinates_of_mutation f g hf ht' hs' ih.2 hnext⟩
  obtain ⟨b, hb, hb'⟩ := (targets (t', s') hw).2 i
  exact hf (ha.trans hb.symm) ▸ hb'

end Maps

section InitialTorus

variable {s s' : Seed c row u B}
  {t t' : Seed c (row.trans (Function.Embedding.inl : I ↪ I ⊕ J)) u D}
  [DecidableEq K]

/-- Along a simultaneous mutation path whose new extended coordinates at each step lie in
the range of `t.chart.eval`, specializing any element of the initial extended quantum torus
representing an endpoint coordinate of `t'` via `s.chart.specializeFrozen h.form_eq`
recovers the corresponding endpoint coordinate of `s'`. -/
theorem IsCentralFrozenExtension.specializeFrozen_coordinates_of_path
    (h : t.IsCentralFrozenExtension s)
    (hw : Relation.ReflTransGen
      (SimultaneousMutationStepWithin (t.chart.eval.range : Set D)) (t, s) (t', s'))
    (i : I ⊕ J) {a : QuantumTorus R (I ⊕ J →₀ ℤ) u t.form}
    (ha : t.chart.eval a = (t'.chart.monomial (Finsupp.single i 1) : D)) :
    s.chart.specializeFrozen h.form_eq a =
      (s'.chart.monomial (π (Finsupp.single i 1)) : B) :=
  h.specialize_coordinates_of_path t.chart.eval (s.chart.specializeFrozen h.form_eq)
    t.chart.eval_injective
    (fun j ↦ ⟨QuantumTorus.monomial u t.form (Finsupp.single j 1), by simp, by simp⟩)
    hw i ha

end InitialTorus

end TauCeti.Seed

open LaurentPolynomial

namespace TauCeti.Seed

variable {R I K D F : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
  {row : K ↪ I} [Semiring D] [Algebra R[T;T⁻¹] D] [Semiring F] [Algebra R F]
  {s : Seed (CoefficientSystem.trivial R[T;T⁻¹]) row (genericUnit R) D}
  {t : Seed (CoefficientSystem.trivial R) row 1 F}

/-- When the classical seed has the specialized polynomial data, specializing any
representative of the quantum exchange element in its source chart evaluates to the classical
exchange element. -/
theorem specializeOne_eval_exchangeElement (k : K)
    (hstate : t.state = s.state.map (laurentEval (1 : Rˣ)).toRingHom.toMonoidWithZeroHom)
    {p : QuantumTorus R[T;T⁻¹] (I →₀ ℤ) (genericUnit R) s.form}
    (hp : s.chart.eval p = s.exchangeElement k) :
    (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) t.chart).val
      (QuantumTorus.specializeOne s.form p) = t.exchangeElement k := by
  have hp' := s.chart.eval_injective (hp.trans (s.exchangeElement_eq_eval k))
  rw [hp', t.exchangeElement_def]
  simp [hstate, QuantumTorus.specializeOne_smul]

variable [DecidableEq K] {s' : Seed (CoefficientSystem.trivial R[T;T⁻¹]) row (genericUnit R) D}
  {t' : Seed (CoefficientSystem.trivial R) row 1 F} {k : K}

/-- In corresponding source charts, each coordinate of the next quantum seed specializes
to the corresponding classical coordinate. The quantum representative belongs to the source
torus, where it is uniquely determined by the faithful chart. -/
theorem IsMutation.specializeOne_eval_coordinate (hs : s.IsMutation k s')
    (ht : t.IsMutation k t')
    (hstate : t.state = s.state.map (laurentEval (1 : Rˣ)).toRingHom.toMonoidWithZeroHom)
    (i : I) {p : QuantumTorus R[T;T⁻¹] (I →₀ ℤ) (genericUnit R) s.form}
    (hp : s.chart.eval p = (s'.chart.monomial (Finsupp.single i 1) : D)) :
    (BasedChart.untwistedEquiv (fun _ _ ↦ one_zpow _) t.chart).val
      (QuantumTorus.specializeOne s.form p) = (t'.chart.monomial (Finsupp.single i 1) : F) := by
  obtain rfl | hi := eq_or_ne i (row k)
  · rw [hs.coordinate_eq] at hp
    rw [ht.coordinate_eq]
    exact specializeOne_eval_exchangeElement k hstate hp
  · rw [hs.coordinate_eq_of_ne i hi] at hp
    have hp' := s.chart.eval_injective (hp.trans (s.chart.eval_monomial _).symm)
    rw [hp', ht.coordinate_eq_of_ne i hi]
    simp

end TauCeti.Seed
