/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.LinearAlgebra.Charpoly.Quotient

import Mathlib.Algebra.Order.SuccPred
import Mathlib.Order.SuccPred.Int
import TauCeti.LinearAlgebra.Charpoly.Degree

/-!
# The characteristic polynomial of a filtered endomorphism

Let `F : ℤ → Submodule R V` be an increasing filtration of a module over a commutative ring and `φ`
an endomorphism of `V` preserving every step `F p`. Then `φ` induces an endomorphism
`TauCeti.GradedPiece.map φ hφ p` of each graded piece `gr_p = F p ⧸ F (p - 1)`. Suppose that the
steps and the graded pieces are free of finite rank, as they are for a finite-dimensional vector
space. If the filtration is finite, running from `F a = 0` to `F b = V`, the characteristic
polynomial of `φ` is the product of the characteristic polynomials of the induced endomorphisms of
the graded pieces. So over a field the eigenvalues of `φ` are those of the graded pieces together,
with multiplicity, whether or not `φ` preserves a splitting of the filtration.

## Main results

* `LinearMap.charpoly_restrict_eq_mul_charpoly_subquotient_map`,
  `LinearMap.charpoly_subquotient_map_dvd_charpoly`: the characteristic polynomials of the
  endomorphisms induced on stable submodules `q ≤ p` and on `p / q`.
* `LinearMap.charpoly_restrict_eq_mul_charpoly_gradedPiece_map`: passing from `F (p - 1)` to `F p`
  multiplies the characteristic polynomial by that of the graded piece `gr_p`.
* `LinearMap.charpoly_restrict_eq_mul_prod_charpoly_gradedPiece_map`: the same from `F a` to `F b`,
  for `a ≤ b`.
* `LinearMap.charpoly_gradedPiece_map_dvd_charpoly`,
  `LinearMap.prod_charpoly_gradedPiece_map_dvd_charpoly`: with no condition on where the filtration
  starts and ends, the graded pieces contribute a divisor of the characteristic polynomial of `φ`,
  if the quotients by the steps are free as well.
* `LinearMap.charpoly_eq_prod_charpoly_gradedPiece_map`: the characteristic polynomial of `φ`.
-/

public section

open TauCeti

namespace LinearMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {F : ℤ → Submodule R V}
  {φ : V →ₗ[R] V}

/-- For `φ`-stable submodules `q ≤ p`, the characteristic polynomial of `φ` on `p` is the product of
its characteristic polynomials on `q` and on the subquotient `p / q`. -/
theorem charpoly_restrict_eq_mul_charpoly_subquotient_map {p q : Submodule R V} (hqp : q ≤ p)
    (hp : p ≤ p.comap φ) (hq : q ≤ q.comap φ) [Module.Free R q] [Module.Finite R q]
    [Module.Free R p] [Module.Finite R p] [Module.Free R (p.Subquotient q)] :
    (φ.restrict hp).charpoly =
      (φ.restrict hq).charpoly * (Submodule.Subquotient.map φ hp hq).charpoly := by
  refine charpoly_eq_mul_of_exact (i := Submodule.inclusion hqp)
    (π := (q.comap p.subtype).mkQ) (Submodule.inclusion_injective _)
    (Submodule.mkQ_surjective _) ?_ (by ext; simp) (by ext; simp [restrict_apply])
  rw [exact_iff, Submodule.ker_mkQ, Submodule.range_inclusion]

/-- The characteristic polynomial of the endomorphism induced on a subquotient `p / q` by
`φ`-stable submodules divides that of `φ`. The submodules need not be nested. -/
theorem charpoly_subquotient_map_dvd_charpoly [Module.Free R V] [Module.Finite R V]
    {p q : Submodule R V} (hp : p ≤ p.comap φ) (hq : q ≤ q.comap φ) [Module.Free R p]
    [Module.Finite R p] [Module.Free R (V ⧸ p)] [Module.Free R (p.Subquotient q)] :
    (Submodule.Subquotient.map φ hp hq).charpoly ∣ φ.charpoly :=
  (charpoly_dvd_of_surjective_of_comp_eq_comp _ (φ.restrict hp)
    (q.comap p.subtype).mkQ (Submodule.mkQ_surjective _) (by ext; simp [restrict_apply])).trans
  ⟨_, charpoly_eq_charpoly_restrict_mul_charpoly_mapQ p φ hp⟩

/-- The characteristic polynomial of `φ` on the step `F p` of an increasing filtration is the
product of its characteristic polynomials on `F (p - 1)` and on the graded piece
`F p ⧸ F (p - 1)`. -/
theorem charpoly_restrict_eq_mul_charpoly_gradedPiece_map (hF : Monotone F)
    (hφ : ∀ p, F p ≤ (F p).comap φ) (p : ℤ) [Module.Free R (F (p - 1))]
    [Module.Finite R (F (p - 1))] [Module.Free R (F p)] [Module.Finite R (F p)]
    [Module.Free R (GradedPiece F p)] :
    (φ.restrict (hφ p)).charpoly =
      (φ.restrict (hφ (p - 1))).charpoly * (GradedPiece.map φ hφ p).charpoly := by
  rw [GradedPiece.map_def]
  exact charpoly_restrict_eq_mul_charpoly_subquotient_map (hF (by omega)) _ _

/-- The characteristic polynomial of the endomorphism induced on one graded piece divides that of
`φ`. This needs no monotonicity: `TauCeti.GradedPiece F p` is a subquotient of `V` for any `F`. -/
theorem charpoly_gradedPiece_map_dvd_charpoly [Module.Free R V] [Module.Finite R V]
    (hφ : ∀ p, F p ≤ (F p).comap φ) (p : ℤ) [Module.Free R (F p)] [Module.Finite R (F p)]
    [Module.Free R (V ⧸ F p)] [Module.Free R (GradedPiece F p)] :
    (GradedPiece.map φ hφ p).charpoly ∣ φ.charpoly := by
  rw [GradedPiece.map_def]
  exact charpoly_subquotient_map_dvd_charpoly _ _

section Finite

variable [∀ p, Module.Free R (F p)] [∀ p, Module.Finite R (F p)]
  [∀ p, Module.Free R (GradedPiece F p)]

/-- For steps `a ≤ b` of an increasing filtration, the characteristic polynomial of `φ` on `F b` is
the product of its characteristic polynomials on `F a` and on the graded pieces of degrees
`a < p ≤ b`. -/
theorem charpoly_restrict_eq_mul_prod_charpoly_gradedPiece_map (hF : Monotone F)
    (hφ : ∀ p, F p ≤ (F p).comap φ) {a b : ℤ} (hab : a ≤ b) :
    (φ.restrict (hφ b)).charpoly =
      (φ.restrict (hφ a)).charpoly * ∏ p ∈ Finset.Ioc a b, (GradedPiece.map φ hφ p).charpoly := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    -- `φ.restrict (hφ (b + 1 - 1))` and `φ.restrict (hφ b)` act on the types `F (b + 1 - 1)` and
    -- `F b`, equal only propositionally, so one cannot rewrite `b + 1 - 1` to `b` inside the
    -- characteristic polynomial. We restate `ih` for an index `c` with `c = b` and substitute.
    have ih' (c : ℤ) (hc : c = b) : (φ.restrict (hφ c)).charpoly = (φ.restrict (hφ a)).charpoly *
        ∏ p ∈ Finset.Ioc a b, (GradedPiece.map φ hφ p).charpoly := by rw [← ih]; subst hc; rfl
    rw [charpoly_restrict_eq_mul_charpoly_gradedPiece_map hF hφ, ih' _ (add_sub_cancel_right b 1),
      ← Finset.insert_Ioc_right_eq_Ioc_add_one hab, Finset.prod_insert (by simp), mul_assoc,
      mul_comm (Finset.prod _ _)]

/-- The characteristic polynomials of the endomorphisms induced on finitely many graded pieces of an
increasing filtration have product dividing the characteristic polynomial of `φ`. -/
theorem prod_charpoly_gradedPiece_map_dvd_charpoly [Module.Free R V] [Module.Finite R V]
    [∀ p, Module.Free R (V ⧸ F p)] (hF : Monotone F) (hφ : ∀ p, F p ≤ (F p).comap φ)
    (s : Finset ℤ) :
    ∏ p ∈ s, (GradedPiece.map φ hφ p).charpoly ∣ φ.charpoly := by
  obtain ⟨a, ha⟩ := s.bddBelow
  obtain ⟨b, hb⟩ := s.bddAbove
  have hs : s ⊆ Finset.Ioc (a - 1) (max a b) := fun p hp ↦ by
    have := ha hp
    have := hb hp
    simp only [Finset.mem_Ioc]
    omega
  refine (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans ?_
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (F (max a b)) φ (hφ _),
    charpoly_restrict_eq_mul_prod_charpoly_gradedPiece_map hF hφ (a := a - 1) (by omega)]
  exact (dvd_mul_left _ _).mul_right _

/-- **The characteristic polynomial of a filtered endomorphism.** If an increasing filtration runs
from `F a = 0` to `F b = V`, the characteristic polynomial of an endomorphism preserving it is the
product of the characteristic polynomials of the endomorphisms induced on the graded pieces. The
endomorphism need not preserve a splitting of the filtration. -/
theorem charpoly_eq_prod_charpoly_gradedPiece_map [Module.Free R V] [Module.Finite R V]
    (hF : Monotone F) (hφ : ∀ p, F p ≤ (F p).comap φ) {a b : ℤ} (ha : F a = ⊥) (hb : F b = ⊤) :
    φ.charpoly = ∏ p ∈ Finset.Ioc a b, (GradedPiece.map φ hφ p).charpoly := by
  have : Subsingleton (F a) := Submodule.subsingleton_iff_eq_bot.2 ha
  have : Subsingleton (V ⧸ F b) := Submodule.Quotient.subsingleton_iff.2 hb
  have : Module.Free R (V ⧸ F b) := .of_subsingleton R _
  rcases le_total a b with hab | hba
  · rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (F b) φ (hφ b),
      charpoly_restrict_eq_mul_prod_charpoly_gradedPiece_map hF hφ hab,
      charpoly_eq_one_of_subsingleton (φ.restrict (hφ a)),
      charpoly_eq_one_of_subsingleton ((F b).mapQ (F b) φ (hφ b)), one_mul, mul_one]
  · have : Subsingleton V := (Submodule.subsingleton_iff R).1 <|
      subsingleton_of_bot_eq_top (le_bot_iff.1 (hb.ge.trans ((hF hba).trans_eq ha))).symm
    rw [Finset.Ioc_eq_empty_of_le hba, Finset.prod_empty, charpoly_eq_one_of_subsingleton]

end Finite

end LinearMap
