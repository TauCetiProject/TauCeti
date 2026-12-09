/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.CubicAlgebra.Basic
public import TauCeti.Algebra.Polynomial.Cubic.ProjectiveZeros
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.CubicAlgebra.IndexForm
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.RingTheory.CubicRing.Subalgebra

/-!
# Subrings of prime index in the cubic ring of a binary cubic form

Let `f` be an integral binary cubic form, `R(f)` its cubic ring `Cubic.CubicAlgebra f`, and `p` a
prime. A subring `S` of index `p` in `R(f)` contains `p R(f)`, so it is the preimage of a subring
of `R(f) / p R(f)` of index `p`, which is the cubic algebra of `f` reduced modulo `p`. Over the
field `𝔽_p` such a subring is a two-dimensional subalgebra, and these correspond to the projective
zeros of the index form of the normal basis `⟨1, -ω, -θ⟩`, which is `f` itself
(`Module.Basis.finrankTwoSubalgebraEquiv`, `Cubic.CubicAlgebra.indexForm_negBasis`). Hence the
subrings of index `p` of `R(f)` correspond to the zeros of `f` modulo `p` on `ℙ¹(𝔽_p)`, and the
number of subrings of index `p` is the number `ω_p(f)` of these zeros. When `f ≡ 0 (mod p)` every
point is a zero, and `R(f)` has `p + 1` subrings of index `p`.

The subring attached to a zero `(x : y)` is `ℤ + p R(f) + ℤ (x ω + y θ)` for any integers `x, y`
reducing to it (`Cubic.CubicAlgebra.coe_subringIndexEquiv_eq_mk_iff`).

## Main definitions

* `Cubic.CubicAlgebra.subringIndexEquiv`: the bijection between the subrings of index `p` of
  `R(f)` and the projective zeros of `f` modulo `p`.

## Main results

* `Cubic.CubicAlgebra.coe_subringIndexEquiv_eq_mk_iff`: the zero attached to `S` is the reduction
  of `(x : y)` exactly when `x ω + y θ ∈ S`.
* `Cubic.CubicAlgebra.card_subring_index_eq_card_projectiveZeros`: the number of subrings of index
  `p` of `R(f)` is the number of projective zeros of `f` modulo `p`.

## References

* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. **193** (2013), 439–499, §3, Proposition 15 and its proof.
-/

public section

open Module
open scoped LinearAlgebra.Projectivization

namespace Cubic.CubicAlgebra

variable {p : ℕ} [Fact p.Prime]

/-- In the cubic algebra of a form over `𝔽_p`, which has `p ^ 3` elements, a subalgebra has index
`p` exactly when it is two-dimensional. -/
private theorem index_eq_iff_finrank_eq_two {Q : Cubic (ZMod p)}
    (T : Subalgebra (ZMod p) Q.CubicAlgebra) :
    T.toSubring.toAddSubgroup.index = p ↔ finrank (ZMod p) T = 2 := by
  have h := T.toSubring.toAddSubgroup.card_mul_index
  have hT : Nat.card T.toSubring.toAddSubgroup = p ^ finrank (ZMod p) T :=
    (Module.natCard_eq_pow_finrank (K := ZMod p) (V := T)).trans (by rw [Nat.card_zmod])
  rw [hT, Module.natCard_eq_pow_finrank (K := ZMod p), finrank_eq_three, Nat.card_zmod] at h
  have hp := Fact.out (p := p.Prime)
  have hp1 := hp.one_lt
  constructor
  · intro hi
    rw [hi, ← pow_succ] at h
    have := Nat.pow_right_injective hp.two_le h
    omega
  · intro hf
    rw [hf, pow_succ p 2] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h

variable {P : Cubic ℤ}

/-- A subring of index `p` contains the kernel of reduction modulo `p`, which is `p R(f)`. -/
private theorem mem_of_mapRingHom_eq_zero {S : Subring P.CubicAlgebra}
    (hS : S.toAddSubgroup.index = p) {x : P.CubicAlgebra}
    (hx : mapRingHom (Int.castRingHom (ZMod p)) P x = 0) : x ∈ S := by
  have h₀ := congr_arg re hx
  have h₁ := congr_arg imOmega hx
  have h₂ := congr_arg imTheta hx
  simp only [re_mapRingHom, imOmega_mapRingHom, imTheta_mapRingHom, re_zero, imOmega_zero,
    imTheta_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h₀ h₁ h₂
  obtain ⟨a, ha⟩ := h₀
  obtain ⟨b, hb⟩ := h₁
  obtain ⟨c, hc⟩ := h₂
  have hx' : x = p • (⟨a, b, c⟩ : P.CubicAlgebra) := by
    ext <;> simp [ha, hb, hc]
  rw [hx', ← hS]
  exact AddSubgroup.nsmul_index_mem S.toAddSubgroup _

private theorem comap_map_mapRingHom {S : Subring P.CubicAlgebra}
    (hS : S.toAddSubgroup.index = p) :
    (S.map (mapRingHom (Int.castRingHom (ZMod p)) P)).comap
      (mapRingHom (Int.castRingHom (ZMod p)) P) = S :=
  Subring.comap_map_eq_self fun _ hx ↦ mem_of_mapRingHom_eq_zero hS hx

private theorem index_comap_mapRingHom
    (T : Subring (P.map (Int.castRingHom (ZMod p))).CubicAlgebra) :
    (T.comap (mapRingHom (Int.castRingHom (ZMod p)) P)).toAddSubgroup.index =
      T.toAddSubgroup.index :=
  AddSubgroup.index_comap_of_surjective (H := T.toAddSubgroup)
    (f := (mapRingHom (Int.castRingHom (ZMod p)) P).toAddMonoidHom)
    (mapRingHom_surjective _ ZMod.intCast_surjective)

/-- Reduction modulo `p` matches the subrings of index `p` of `R(f)` with the two-dimensional
subalgebras of the cubic algebra of `f` modulo `p`. -/
private noncomputable def subringIndexEquivSubalgebra (P : Cubic ℤ) (p : ℕ) [Fact p.Prime] :
    {S : Subring P.CubicAlgebra // S.toAddSubgroup.index = p} ≃
      {T : Subalgebra (ZMod p) (P.map (Int.castRingHom (ZMod p))).CubicAlgebra //
        finrank (ZMod p) T = 2} where
  -- The image of a subring is a subalgebra over `ZMod p`, since it contains every natural number.
  toFun S := ⟨{ S.val.map (mapRingHom (Int.castRingHom (ZMod p)) P) with
      algebraMap_mem' r := by
        rw [← ZMod.natCast_zmod_val r, map_natCast]
        exact natCast_mem (S.val.map (mapRingHom (Int.castRingHom (ZMod p)) P)) _ }, by
    rw [← index_eq_iff_finrank_eq_two]
    exact (index_comap_mapRingHom _).symm.trans
      ((congr_arg (fun S ↦ S.toAddSubgroup.index) (comap_map_mapRingHom S.property)).trans
        S.property)⟩
  invFun T := ⟨T.val.toSubring.comap (mapRingHom (Int.castRingHom (ZMod p)) P), by
    rw [index_comap_mapRingHom]
    exact (index_eq_iff_finrank_eq_two _).2 T.property⟩
  left_inv S := Subtype.ext (comap_map_mapRingHom S.property)
  right_inv T := Subtype.ext <| Subalgebra.toSubring_injective <|
    Subring.map_comap_eq_self_of_surjective (mapRingHom_surjective _ ZMod.intCast_surjective) _

private theorem mapRingHom_mem_subringIndexEquivSubalgebra_iff
    (S : {S : Subring P.CubicAlgebra // S.toAddSubgroup.index = p}) (z : P.CubicAlgebra) :
    mapRingHom (Int.castRingHom (ZMod p)) P z ∈ (subringIndexEquivSubalgebra P p S).val ↔
      z ∈ S.val := by
  conv_rhs => rw [← comap_map_mapRingHom S.property]
  exact Iff.rfl

/-- **Subrings of index `p` of a cubic ring.** For an integral binary cubic form `f` and a prime
`p`, the subrings of index `p` of the cubic ring `R(f)` correspond to the zeros of `f` modulo `p`
on the projective line `ℙ¹(𝔽_p)`. The subring attached to the zero `(x : y)` is
`ℤ + p R(f) + ℤ (x ω + y θ)` (`Cubic.CubicAlgebra.coe_subringIndexEquiv_eq_mk_iff`). -/
noncomputable def subringIndexEquiv (P : Cubic ℤ) (p : ℕ) [Fact p.Prime] :
    {S : Subring P.CubicAlgebra // S.toAddSubgroup.index = p} ≃
      (P.map (Int.castRingHom (ZMod p))).projectiveZeros :=
  (subringIndexEquivSubalgebra P p).trans <|
    ((negBasis _).finrankTwoSubalgebraEquiv negBasis_zero).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [indexForm_negBasis])

/-- The projective zero attached to a subring `S` of index `p` of `R(f)` is the reduction of
`(x : y)` exactly when `x ω + y θ ∈ S`. -/
theorem coe_subringIndexEquiv_eq_mk_iff
    (S : {S : Subring P.CubicAlgebra // S.toAddSubgroup.index = p}) (x y : ℤ)
    (hxy : ![(x : ZMod p), (y : ZMod p)] ≠ 0) :
    (subringIndexEquiv P p S : ℙ (ZMod p) (Fin 2 → ZMod p)) =
        Projectivization.mk (ZMod p) ![(x : ZMod p), (y : ZMod p)] hxy ↔
      x • ω P + y • θ P ∈ S.val := by
  rw [subringIndexEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe,
    Module.Basis.coe_finrankTwoSubalgebraEquiv_eq_mk_iff]
  have h : ![(x : ZMod p), (y : ZMod p)] 0 • negBasis _ 1 +
      ![(x : ZMod p), (y : ZMod p)] 1 • negBasis _ 2 =
        mapRingHom (Int.castRingHom (ZMod p)) P (-(x • ω P + y • θ P)) := by
    ext <;> simp
  rw [h, mapRingHom_mem_subringIndexEquivSubalgebra_iff, neg_mem_iff]

/-- **The number of subrings of index `p` of a cubic ring.** For an integral binary cubic form `f`
and a prime `p`, the number of subrings of index `p` of the cubic ring `R(f)` is the number
`ω_p(f)` of zeros of `f` modulo `p` on `ℙ¹(𝔽_p)`; when `f ≡ 0 (mod p)` this is `p + 1`. -/
theorem card_subring_index_eq_card_projectiveZeros (P : Cubic ℤ) (p : ℕ) [Fact p.Prime] :
    Nat.card {S : Subring P.CubicAlgebra // S.toAddSubgroup.index = p} =
      Nat.card (P.map (Int.castRingHom (ZMod p))).projectiveZeros :=
  Nat.card_congr (subringIndexEquiv P p)

section Examples

/-- The split form `x²y - xy²` vanishes exactly at `(1 : 0)`, `(0 : 1)` and `(1 : 1)`. -/
private theorem projectiveZeros_splitForm {K : Type*} [Field K] :
    (splitForm K).projectiveZeros =
      {.mk K ![1, 0] (by simp), .mk K ![0, 1] (by simp), .mk K ![1, 1] (by simp)} := by
  ext x
  induction x using Projectivization.ind with | h v _ => ?_
  obtain ⟨s, t, rfl⟩ : ∃ s t : K, v = ![s, t] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  simp only [mk_mem_projectiveZeros_iff, homogenize_toPoly, Set.mem_insert_iff,
    Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff']
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_pow,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_cons, smul_eq_mul, mul_one, mul_zero,
    Matrix.smul_empty, Matrix.vecCons_inj, and_true]
  constructor
  · intro h
    have h' : s * t * (s - t) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h' | h'
    · rcases mul_eq_zero.1 h' with rfl | rfl
      · exact .inr (.inl ⟨t, rfl, rfl⟩)
      · exact .inl ⟨s, rfl, rfl⟩
    · exact .inr (.inr ⟨s, rfl, sub_eq_zero.1 h'⟩)
  · rintro (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩) <;> ring

/-- `x²y - xy²` has three projective zeros over every field. -/
private theorem card_projectiveZeros_splitForm {K : Type*} [Field K] :
    Nat.card (splitForm K).projectiveZeros = 3 := by
  rw [projectiveZeros_splitForm, Nat.card_coe_set_eq, Set.ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;>
    simp [Projectivization.mk_eq_mk_iff', Matrix.smul_cons]

/-- The cubic ring of `x²y - xy²` is `ℤ³` (`Cubic.CubicAlgebra.splitAlgEquiv`), and the form has
the three projective zeros `(1 : 0)`, `(0 : 1)`, `(1 : 1)` modulo every prime `p`; so `ℤ³` has
exactly three subrings of index `p`. -/
example :
    Nat.card {S : Subring (splitForm ℤ).CubicAlgebra // S.toAddSubgroup.index = p} = 3 := by
  have h : (splitForm ℤ).map (Int.castRingHom (ZMod p)) = splitForm (ZMod p) := by
    ext <;> simp [map_a, map_b, map_c, map_d]
  rw [card_subring_index_eq_card_projectiveZeros, h, card_projectiveZeros_splitForm]

end Examples

end Cubic.CubicAlgebra
