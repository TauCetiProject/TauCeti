/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.CubicAlgebra.Basic
public import TauCeti.Algebra.Polynomial.Cubic.ProjectiveZeros.Basic
import Mathlib.FieldTheory.Finiteness
import TauCeti.Algebra.Algebra.Subalgebra.ZMod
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
point is a zero, and `R(f)` has `p + 1` subrings of index `p`
(`Cubic.CubicAlgebra.card_subring_index_of_map_eq_zero`).

The subring attached to a zero `(x : y)`, for any integers `x, y` reducing to it, is the preimage
of `𝔽_p + 𝔽_p (x ω + y θ)` under reduction modulo `p`
(`Cubic.CubicAlgebra.mem_subringIndexEquiv_symm_iff`). Since reduction maps `ℤ` onto `𝔽_p` with
kernel `p R(f)`, this preimage is `ℤ + ℤ (x ω + y θ) + p R(f)`.

## Main definitions

* `Cubic.CubicAlgebra.subringIndexEquiv`: the bijection between the subrings of index `p` of
  `R(f)` and the projective zeros of `f` modulo `p`.

## Main results

* `Cubic.CubicAlgebra.coe_subringIndexEquiv_eq_mk_iff`: the zero attached to `S` is the reduction
  of `(x : y)` exactly when `x ω + y θ ∈ S`.
* `Cubic.CubicAlgebra.mem_subringIndexEquiv_symm_iff`: the subring attached to the zero `(x : y)`
  is the preimage of `𝔽_p + 𝔽_p (x ω + y θ)` under reduction modulo `p`.
* `Cubic.CubicAlgebra.card_subring_index_eq_card_projectiveZeros`: the number of subrings of index
  `p` of `R(f)` is the number of projective zeros of `f` modulo `p`.
* `Cubic.CubicAlgebra.card_subring_index_of_map_eq_zero`: when `f ≡ 0 (mod p)`, `R(f)` has
  `p + 1` subrings of index `p`.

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
  -- The additive subgroup `T.toSubring.toAddSubgroup` has the same carrier as `T`, so the two
  -- cardinalities agree by definition and `Module.natCard_eq_pow_finrank` applies to it.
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
  toFun S := ⟨(S.val.map (mapRingHom (Int.castRingHom (ZMod p)) P)).toZModSubalgebra p, by
    rw [← index_eq_iff_finrank_eq_two, Subring.toSubring_toZModSubalgebra, ← index_comap_mapRingHom,
      comap_map_mapRingHom S.property, S.property]⟩
  invFun T := ⟨T.val.toSubring.comap (mapRingHom (Int.castRingHom (ZMod p)) P), by
    rw [index_comap_mapRingHom]
    exact (index_eq_iff_finrank_eq_two _).2 T.property⟩
  left_inv S := Subtype.ext <| by
    dsimp only
    rw [Subring.toSubring_toZModSubalgebra, comap_map_mapRingHom S.property]
  right_inv T := Subtype.ext <| Subalgebra.toSubring_injective <| by
    dsimp only
    rw [Subring.toSubring_toZModSubalgebra]
    exact Subring.map_comap_eq_self_of_surjective
      (mapRingHom_surjective _ ZMod.intCast_surjective) _

private theorem coe_subringIndexEquivSubalgebra
    (S : {S : Subring P.CubicAlgebra // S.toAddSubgroup.index = p}) :
    (subringIndexEquivSubalgebra P p S).val =
      (S.val.map (mapRingHom (Int.castRingHom (ZMod p)) P)).toZModSubalgebra p :=
  rfl

private theorem coe_subringIndexEquivSubalgebra_symm
    (T : {T : Subalgebra (ZMod p) (P.map (Int.castRingHom (ZMod p))).CubicAlgebra //
      finrank (ZMod p) T = 2}) :
    ((subringIndexEquivSubalgebra P p).symm T).val =
      T.val.toSubring.comap (mapRingHom (Int.castRingHom (ZMod p)) P) :=
  rfl

private theorem mapRingHom_mem_subringIndexEquivSubalgebra_iff
    (S : {S : Subring P.CubicAlgebra // S.toAddSubgroup.index = p}) (z : P.CubicAlgebra) :
    mapRingHom (Int.castRingHom (ZMod p)) P z ∈ (subringIndexEquivSubalgebra P p S).val ↔
      z ∈ S.val := by
  rw [coe_subringIndexEquivSubalgebra, Subring.mem_toZModSubalgebra,
    ← Subring.mem_comap, comap_map_mapRingHom S.property]

/-- The vector of the normal basis attached to the reduction of `(x, y)` is the reduction of
`-(x ω + y θ)`. -/
private theorem smul_negBasis_add_smul_negBasis (x y : ℤ) :
    ![(x : ZMod p), (y : ZMod p)] 0 • negBasis _ 1 +
        ![(x : ZMod p), (y : ZMod p)] 1 • negBasis _ 2 =
      -mapRingHom (Int.castRingHom (ZMod p)) P (x • ω P + y • θ P) := by
  ext <;> simp

/-- **Subrings of index `p` of a cubic ring.** For an integral binary cubic form `f` and a prime
`p`, the subrings of index `p` of the cubic ring `R(f)` correspond to the zeros of `f` modulo `p`
on the projective line `ℙ¹(𝔽_p)`. A subring `S` goes to the reduction of `(x : y)` exactly when
`x ω + y θ ∈ S` (`Cubic.CubicAlgebra.coe_subringIndexEquiv_eq_mk_iff`), and the subring attached
to the zero `(x : y)` is the preimage of `𝔽_p + 𝔽_p (x ω + y θ)` under reduction modulo `p`
(`Cubic.CubicAlgebra.mem_subringIndexEquiv_symm_iff`). -/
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
  rw [smul_negBasis_add_smul_negBasis, ← map_neg, mapRingHom_mem_subringIndexEquivSubalgebra_iff,
    neg_mem_iff]

/-- The subring of index `p` of `R(f)` attached to the zero `(x : y)` of `f` modulo `p`, for
integers `x, y` reducing to it, consists of the `z` whose reduction modulo `p` lies in
`𝔽_p + 𝔽_p (x ω + y θ)`. -/
theorem mem_subringIndexEquiv_symm_iff (t : (P.map (Int.castRingHom (ZMod p))).projectiveZeros)
    (x y : ℤ) (hxy : ![(x : ZMod p), (y : ZMod p)] ≠ 0)
    (ht : t.val = Projectivization.mk (ZMod p) ![(x : ZMod p), (y : ZMod p)] hxy)
    (z : P.CubicAlgebra) :
    z ∈ ((subringIndexEquiv P p).symm t).val ↔
      mapRingHom (Int.castRingHom (ZMod p)) P z ∈ Submodule.span (ZMod p)
        {1, mapRingHom (Int.castRingHom (ZMod p)) P (x • ω P + y • θ P)} := by
  rw [subringIndexEquiv, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    coe_subringIndexEquivSubalgebra_symm, Subring.mem_comap, Subalgebra.mem_toSubring,
    ← Subalgebra.mem_toSubmodule, Module.Basis.toSubmodule_finrankTwoSubalgebraEquiv_symm _ _ _
      hxy (by rw [Equiv.subtypeEquivRight_symm_apply_coe, ht]),
    smul_negBasis_add_smul_negBasis, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]

/-- **The number of subrings of index `p` of a cubic ring.** For an integral binary cubic form `f`
and a prime `p`, the number of subrings of index `p` of the cubic ring `R(f)` is the number
`ω_p(f)` of zeros of `f` modulo `p` on `ℙ¹(𝔽_p)`; when `f ≡ 0 (mod p)` this is `p + 1`. -/
theorem card_subring_index_eq_card_projectiveZeros (P : Cubic ℤ) (p : ℕ) [Fact p.Prime] :
    Nat.card {S : Subring P.CubicAlgebra // S.toAddSubgroup.index = p} =
      Nat.card (P.map (Int.castRingHom (ZMod p))).projectiveZeros :=
  Nat.card_congr (subringIndexEquiv P p)

/-- When `f ≡ 0 (mod p)`, every point of `ℙ¹(𝔽_p)` is a zero of `f` modulo `p`, so the cubic ring
`R(f)` has `p + 1` subrings of index `p`. -/
theorem card_subring_index_of_map_eq_zero (hP : P.map (Int.castRingHom (ZMod p)) = 0) :
    Nat.card {S : Subring P.CubicAlgebra // S.toAddSubgroup.index = p} = p + 1 := by
  rw [card_subring_index_eq_card_projectiveZeros, hP, card_projectiveZeros_zero, Nat.card_zmod]

section Examples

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
