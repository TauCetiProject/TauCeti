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
import TauCeti.Algebra.Module.Filtration.Finite
import TauCeti.Data.Fin.PartialProd
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul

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

For a filtration `0 = F 0 ≤ ⋯ ≤ F n = V` indexed by `Fin (n + 1)` it is enough that the subquotients
`F (j + 1) / F j` are free of finite rank; the steps are then free of finite rank as well. If `φ`
acts on every subquotient as a scalar, the characteristic polynomial is a product of powers of
linear factors.

## Main results

* `LinearMap.charpoly_restrict_eq_mul_charpoly_gradedPiece_map`: passing from `F (p - 1)` to `F p`
  multiplies the characteristic polynomial by that of the graded piece `gr_p`.
* `LinearMap.charpoly_restrict_eq_mul_prod_charpoly_gradedPiece_map`: the same from `F a` to `F b`,
  for `a ≤ b`.
* `LinearMap.charpoly_gradedPiece_map_dvd_charpoly`,
  `LinearMap.prod_charpoly_gradedPiece_map_dvd_charpoly`: with no condition on where the filtration
  starts and ends, the graded pieces contribute a divisor of the characteristic polynomial of `φ`,
  if the quotients by the steps are free as well.
* `LinearMap.charpoly_eq_prod_charpoly_gradedPiece_map`: the characteristic polynomial of `φ`.
* `LinearMap.charpoly_eq_prod_charpoly_subquotient_map`: the same for a filtration
  `0 = F 0 ≤ ⋯ ≤ F n = V` whose subquotients `F (j + 1) / F j` are free of finite rank.
* `LinearMap.charpoly_eq_prod_X_sub_C_pow_of_sub_smul_mem`: if the subquotients are free and `φ`
  acts on `F (j + 1) / F j` as the scalar `θ j`, the characteristic polynomial of `φ` is the product
  of the powers `(X - θ j) ^ rank (F (j + 1) / F j)`.
-/

public section

open TauCeti

namespace LinearMap

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {F : ℤ → Submodule R V}
  {φ : V →ₗ[R] V}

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

section Fin

/-- **The characteristic polynomial from the layers of a finite filtration.** Let `V` be free of
finite rank and let `φ` preserve every step of `0 = F 0 ≤ F 1 ≤ ⋯ ≤ F n = V`. If the subquotients
`F (j + 1) / F j` are free of finite rank, the characteristic polynomial of `φ` is the product of
the characteristic polynomials of the endomorphisms induced on them. -/
theorem charpoly_eq_prod_charpoly_subquotient_map [Module.Free R V] [Module.Finite R V] {n : ℕ}
    {F : Fin (n + 1) → Submodule R V}
    [∀ j : Fin n, Module.Free R ((F j.succ).Subquotient (F j.castSucc))]
    [∀ j : Fin n, Module.Finite R ((F j.succ).Subquotient (F j.castSucc))]
    (hF : ∀ j : Fin n, F j.castSucc ≤ F j.succ) (h0 : F 0 = ⊥) (hn : F (Fin.last n) = ⊤)
    (hφ : ∀ j, F j ≤ (F j).comap φ) :
    φ.charpoly =
      ∏ j : Fin n, (Submodule.Subquotient.map φ (hφ j.succ) (hφ j.castSucc)).charpoly := by
  have := Submodule.finite_of_projective_subquotient hF hn
  -- Going up from `F 0 = 0`, each step is free, and `φ` has the partial product as characteristic
  -- polynomial there.
  have key (m : Fin (n + 1)) : ∃ _ : Module.Free R (F m),
      (φ.restrict (hφ m)).charpoly = Fin.partialProd (fun j : Fin n ↦
        (Submodule.Subquotient.map φ (hφ j.succ) (hφ j.castSucc)).charpoly) m := by
    induction m using Fin.induction with
    | zero =>
      have : Subsingleton (F 0) := Submodule.subsingleton_iff_eq_bot.2 h0
      exact ⟨.of_subsingleton R _, by
        rw [charpoly_eq_one_of_subsingleton, Fin.partialProd_zero]⟩
    | succ j ih =>
      obtain ⟨_, hc⟩ := ih
      let W := (F j.castSucc).comap (F j.succ).subtype
      have : Module.Free R W := .of_equiv (Submodule.comapSubtypeEquivOfLe (hF j)).symm
      have : Module.Free R (F j.succ) := .of_basis <|
        (Module.Free.chooseBasis R W).sumQuot (Module.Free.chooseBasis R (F j.succ ⧸ W))
      exact ⟨‹_›, by rw [charpoly_restrict_eq_mul_charpoly_subquotient_map (hF j) _
        (hφ j.castSucc), hc, Fin.partialProd_succ]⟩
  obtain ⟨_, hc⟩ := key (Fin.last n)
  have : Subsingleton (V ⧸ F (Fin.last n)) := Submodule.Quotient.subsingleton_iff.2 hn
  have : Module.Free R (V ⧸ F (Fin.last n)) := .of_subsingleton R _
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ _ φ (hφ (Fin.last n)), hc,
    charpoly_eq_one_of_subsingleton, mul_one, Fin.partialProd_last]

open Polynomial in
/-- **An endomorphism acting by scalars on the layers of a filtration.** Let `V` be free of finite
rank, let `0 = F 0 ≤ F 1 ≤ ⋯ ≤ F n = V` with free subquotients `F (j + 1) / F j`, and let
`φ v - θ j • v ∈ F j` for all `j < n` and `v ∈ F (j + 1)`. Then `φ` has the characteristic
polynomial `∏ j < n, (X - θ j) ^ r j`, where `r j` is the rank of `F (j + 1) / F j`. The scalars
`θ j` need not be distinct. -/
theorem charpoly_eq_prod_X_sub_C_pow_of_sub_smul_mem [Module.Free R V] [Module.Finite R V] {n : ℕ}
    {F : Fin (n + 1) → Submodule R V} {θ : Fin n → R}
    [∀ j : Fin n, Module.Free R ((F j.succ).Subquotient (F j.castSucc))]
    (hF : ∀ j : Fin n, F j.castSucc ≤ F j.succ) (h0 : F 0 = ⊥) (hn : F (Fin.last n) = ⊤)
    (hφ : ∀ j : Fin n, ∀ v ∈ F j.succ, φ v - θ j • v ∈ F j.castSucc) :
    φ.charpoly = ∏ j : Fin n,
      (X - C (θ j)) ^ Module.finrank R ((F j.succ).Subquotient (F j.castSucc)) := by
  have := Submodule.finite_of_projective_subquotient hF hn
  have hs (m : Fin (n + 1)) : F m ≤ (F m).comap φ := by
    cases m using Fin.cases with
    | zero => simp [h0]
    | succ j =>
      intro v hv
      simpa using add_mem (hF j (hφ j v hv)) (Submodule.smul_mem _ (θ j) hv)
  have hmap (j : Fin n) : Submodule.Subquotient.map φ (hs j.succ) (hs j.castSucc) = θ j • 1 := by
    ext x
    simpa [← Submodule.Quotient.mk_smul, Submodule.Subquotient.mk_eq_mk_iff] using
      hφ j x x.property
  simp only [charpoly_eq_prod_charpoly_subquotient_map hF h0 hn hs, hmap, charpoly_smul_one]

end Fin

end LinearMap
