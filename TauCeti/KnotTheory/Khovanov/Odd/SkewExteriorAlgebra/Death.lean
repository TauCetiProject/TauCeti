/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Khovanov.Odd.SkewExteriorAlgebra.Grading

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Birth and death maps of the skew exterior algebra

Let `V(S)` be the skew exterior algebra on a type `S` of circles, and add one circle, the circle
`none` of `Option S`. In unified Khovanov homology the *birth* of that circle is the algebra map
`SkewExteriorAlgebra.map R p some : V(S) → V(Option S)` of the inclusion. This file constructs the
*death* `V(Option S) → V(S)`, the left contraction at the new circle.

For `p ^ 2 = 1`, every element of `V(Option S)` is uniquely of the form
`map R p some y + gen R p none * map R p some z` with `y` and `z` in `V(S)`, and the death sends
it to `z`. The decomposition comes from an action of `V(Option S)` on `V(S) × V(S)`, which models
left multiplication on such pairs. The hypothesis `p ^ 2 = 1` is needed: the relations give
`p ^ 2 • (gen none * gen s) = gen none * gen s`, which the decomposition would turn into
`p ^ 2 • gen s = gen s` in `V(S)`.

## Main definitions

* `TauCeti.Khovanov.SkewExteriorAlgebra.optionEquivProd`: the decomposition
  `V(Option S) ≃ V(S) × V(S)`.
* `TauCeti.Khovanov.SkewExteriorAlgebra.death`: the death map, the second coordinate of the
  decomposition.

## Main results

* `TauCeti.Khovanov.SkewExteriorAlgebra.death_map_some` and
  `TauCeti.Khovanov.SkewExteriorAlgebra.death_gen_none_mul_map_some`: the death kills the image of
  the birth and sends `gen none * map R p some z` to `z`; so death after birth is zero, and death
  after birth and multiplication by the new generator is the identity.
* `TauCeti.Khovanov.SkewExteriorAlgebra.death_mul_map_some` and
  `TauCeti.Khovanov.SkewExteriorAlgebra.death_map_some_mul`: the death commutes with multiplication
  by elements of `V(S)`, from the right exactly and from the left up to `p` to the superdegree.
* `TauCeti.Khovanov.SkewExteriorAlgebra.death_map_optionMap`: the death is natural in the surviving
  circles.
* `TauCeti.Khovanov.SkewExteriorAlgebra.death_map_some_mul_gen_none`: the right contraction differs
  from the left one by `p` to the superdegree.
* `TauCeti.Khovanov.SkewExteriorAlgebra.death_mem_lengthGrading`,
  `TauCeti.Khovanov.SkewExteriorAlgebra.death_mem_superGrading` and
  `TauCeti.Khovanov.SkewExteriorAlgebra.death_mem_quantumGrading_piece`: the death lowers the length
  by one, changes the superdegree by one and raises the quantum degree by one.
* `TauCeti.Khovanov.SkewExteriorAlgebra.baseChangeEquiv_tmul_death`: the death commutes with
  extension of scalars.

## References

* J. Migdail, S. Wehrli, *Functoriality of odd and generalized Khovanov homology in `ℝ³ × I`*,
  §3.3.
* K. Putyra, *A 2-category of chronological cobordisms and odd Khovanov homology*, Banach Center
  Publ. 103 (2014).
-/

public section

open scoped TensorProduct

namespace TauCeti.Khovanov.SkewExteriorAlgebra

variable {R : Type*} [CommSemiring R] {p : R} {S : Type*}

/-! ### The action on pairs -/

variable (R p S) in
/-- Left multiplication by a generator of `V(Option S)` on the pairs `(y, z)`, which stand for
`map R p some y + gen R p none * map R p some z`: the new generator sends `(y, z)` to `(0, y)`, and
the generator of `s` sends it to `(gen s * y, p • gen s * z)`. -/
private noncomputable def pairOp : Option S →
    Module.End R (SkewExteriorAlgebra R p S × SkewExteriorAlgebra R p S)
  | none => LinearMap.inr R _ _ ∘ₗ LinearMap.fst R _ _
  | some s => (LinearMap.mulLeft R (gen R p s)).prodMap (p • LinearMap.mulLeft R (gen R p s))

private theorem pairOp_none (y z : SkewExteriorAlgebra R p S) :
    pairOp R p S none (y, z) = (0, y) := (rfl)

private theorem pairOp_some (s : S) (y z : SkewExteriorAlgebra R p S) :
    pairOp R p S (some s) (y, z) = (gen R p s * y, p • (gen R p s * z)) := (rfl)

private theorem pairOp_mul_self (i : Option S) : pairOp R p S i * pairOp R p S i = 0 := by
  refine LinearMap.ext fun ⟨y, z⟩ ↦ ?_
  cases i <;> simp [pairOp_none, pairOp_some, ← mul_assoc]

/-- For `p ^ 2 = 1` the operators satisfy the commutation relation of the generators. -/
private theorem pairOp_mul_pairOp (hp : p ^ 2 = 1) (i j : Option S) :
    pairOp R p S i * pairOp R p S j = p • (pairOp R p S j * pairOp R p S i) := by
  refine LinearMap.ext fun ⟨y, z⟩ ↦ ?_
  cases i with
  | none =>
    cases j with
    | none => simp [pairOp_mul_self]
    | some t => simp [pairOp_none, pairOp_some, smul_smul, ← sq, hp]
  | some s =>
    cases j with
    | none => simp [pairOp_none, pairOp_some]
    | some t =>
      simp only [mul_apply_eq_comp, pairOp_some, LinearMap.smul_apply, Prod.smul_mk,
        mul_smul_comm, ← mul_assoc, gen_mul_gen s t, smul_mul_assoc, smul_smul]

/-- The action of `V(Option S)` on the pairs. -/
private noncomputable def pairAction (hp : p ^ 2 = 1) :
    SkewExteriorAlgebra R p (Option S) →ₐ[R]
      Module.End R (SkewExteriorAlgebra R p S × SkewExteriorAlgebra R p S) :=
  lift (pairOp R p S) pairOp_mul_self fun i j _ ↦ pairOp_mul_pairOp hp i j

private theorem pairAction_gen (hp : p ^ 2 = 1) (i : Option S) :
    pairAction hp (gen R p i) = pairOp R p S i :=
  lift_gen _ _ _ i

/-- The image of the birth acts on pairs with vanishing second coordinate by left
multiplication. -/
private theorem pairAction_map_some (hp : p ^ 2 = 1) (y u : SkewExteriorAlgebra R p S) :
    pairAction hp (map R p some y) (u, 0) = (y * u, 0) := by
  induction y using induction generalizing u with
  | algebraMap r => simp [Algebra.smul_def]
  | gen s => simp [pairAction_gen, pairOp_some]
  | mul x y hx hy => rw [map_mul, map_mul, mul_apply_eq_comp, hy, hx, mul_assoc]
  | add x y hx hy => simp [hx, hy, add_mul]

/-! ### The decomposition -/

variable (p) in
/-- The element `map R p some y + gen R p none * map R p some z` of `V(Option S)`. -/
private noncomputable def ofPair :
    SkewExteriorAlgebra R p S × SkewExteriorAlgebra R p S →ₗ[R]
      SkewExteriorAlgebra R p (Option S) :=
  (map R p some).toLinearMap ∘ₗ LinearMap.fst R _ _ +
    LinearMap.mulLeft R (gen R p none) ∘ₗ (map R p some).toLinearMap ∘ₗ LinearMap.snd R _ _

private theorem ofPair_apply (y z : SkewExteriorAlgebra R p S) :
    ofPair p (y, z) = map R p some y + gen R p none * map R p some z := (rfl)

/-- Left multiplication by a generator preserves the elements of the form `ofPair p w`. -/
private theorem gen_mul_ofPair (i : Option S) (w : SkewExteriorAlgebra R p S ×
    SkewExteriorAlgebra R p S) : gen R p i * ofPair p w = ofPair p (pairOp R p S i w) := by
  obtain ⟨y, z⟩ := w
  cases i with
  | none => simp [ofPair_apply, pairOp_none, mul_add, ← mul_assoc]
  | some s =>
    simp only [ofPair_apply, pairOp_some, mul_add, map_mul, map_smul, map_gen, ← mul_assoc,
      gen_mul_gen (some s) none, smul_mul_assoc, mul_smul_comm]

/-- Every element of `V(Option S)` is of the form `ofPair p w`. -/
private theorem exists_ofPair (x : SkewExteriorAlgebra R p (Option S)) : ∃ w, ofPair p w = x := by
  -- The range of `ofPair p` contains `1` and is stable under left multiplication by the
  -- generators, hence by the whole algebra.
  rw [← LinearMap.mem_range, ← mul_one x, ← smul_eq_mul]
  refine Submodule.smul_mem_of_mem_adjoin _ ?_
    (adjoin_range_gen (R := R) (p := p) ▸ Algebra.mem_top) ⟨(1, 0), by simp [ofPair_apply]⟩
  rintro _ ⟨i, rfl⟩ _ ⟨w, rfl⟩
  exact ⟨pairOp R p S i w, (gen_mul_ofPair i w).symm⟩

/-- The action on pairs recovers the pair from `ofPair p w`. -/
private theorem pairAction_ofPair (hp : p ^ 2 = 1) (w : SkewExteriorAlgebra R p S ×
    SkewExteriorAlgebra R p S) : pairAction hp (ofPair p w) (1, 0) = w := by
  obtain ⟨y, z⟩ := w
  simp [ofPair_apply, pairAction_map_some, pairAction_gen, pairOp_none]

/-- **The decomposition at a new circle.** For `p ^ 2 = 1`, every element of `V(Option S)` is
uniquely `map R p some y + gen R p none * map R p some z` with `y` and `z` in `V(S)`. -/
noncomputable def optionEquivProd (hp : p ^ 2 = 1) :
    SkewExteriorAlgebra R p (Option S) ≃ₗ[R]
      SkewExteriorAlgebra R p S × SkewExteriorAlgebra R p S :=
  .symm <| .ofLinearMap (ofPair p) ((LinearMap.applyₗ (1, 0)).comp (pairAction hp).toLinearMap)
    (by ext x; obtain ⟨w, rfl⟩ := exists_ofPair x; simp [pairAction_ofPair])
    (by ext w <;> simp [pairAction_ofPair])

@[simp]
theorem optionEquivProd_symm_apply (hp : p ^ 2 = 1) (y z : SkewExteriorAlgebra R p S) :
    (optionEquivProd hp).symm (y, z) = map R p some y + gen R p none * map R p some z := (rfl)

/-- The decomposition of `map R p some y + gen R p none * map R p some z` is `(y, z)`. -/
@[simp]
theorem optionEquivProd_map_some_add_gen_none_mul (hp : p ^ 2 = 1)
    (y z : SkewExteriorAlgebra R p S) :
    optionEquivProd hp (map R p some y + gen R p none * map R p some z) = (y, z) := by
  rw [← optionEquivProd_symm_apply hp, LinearEquiv.apply_symm_apply]

/-! ### The death map -/

/-- The **death** of the circle `none` for `p ^ 2 = 1`: the left contraction
`V(Option S) → V(S)`, sending `map R p some y + gen R p none * map R p some z` to `z`. -/
noncomputable def death (hp : p ^ 2 = 1) :
    SkewExteriorAlgebra R p (Option S) →ₗ[R] SkewExteriorAlgebra R p S :=
  LinearMap.snd R _ _ ∘ₗ (optionEquivProd hp).toLinearMap

/-- The death is the second coordinate of the decomposition. -/
theorem death_apply (hp : p ^ 2 = 1) (x : SkewExteriorAlgebra R p (Option S)) :
    death hp x = (optionEquivProd hp x).2 := (rfl)

/-- The death of `map R p some y + gen R p none * map R p some z` is `z`. -/
@[simp]
theorem death_map_some_add_gen_none_mul (hp : p ^ 2 = 1) (y z : SkewExteriorAlgebra R p S) :
    death hp (map R p some y + gen R p none * map R p some z) = z := by
  rw [death_apply, optionEquivProd_map_some_add_gen_none_mul]

/-- **Death after birth is zero.** -/
@[simp]
theorem death_map_some (hp : p ^ 2 = 1) (y : SkewExteriorAlgebra R p S) :
    death hp (map R p some y) = 0 := by
  simpa using death_map_some_add_gen_none_mul hp y 0

/-- The death of `gen R p none * map R p some z` is `z`. -/
theorem death_gen_none_mul_map_some (hp : p ^ 2 = 1) (z : SkewExteriorAlgebra R p S) :
    death hp (gen R p none * map R p some z) = z := by
  simpa using death_map_some_add_gen_none_mul hp 0 z

/-- The death of the generator of the dying circle is `1`. -/
@[simp]
theorem death_gen_none (hp : p ^ 2 = 1) : death hp (gen R p (none : Option S)) = 1 := by
  simpa using death_gen_none_mul_map_some (R := R) (S := S) hp 1

/-- The death of a scalar is zero. -/
@[simp]
theorem death_algebraMap (hp : p ^ 2 = 1) (r : R) :
    death hp (algebraMap R (SkewExteriorAlgebra R p (Option S)) r) = 0 := by
  rw [← (map R p some).commutes r, death_map_some]

/-- The death of the unit is zero. -/
@[simp]
theorem death_one (hp : p ^ 2 = 1) : death hp (1 : SkewExteriorAlgebra R p (Option S)) = 0 := by
  rw [← map_one (map R p (some : S → Option S)), death_map_some]

/-- The death of the generator of a surviving circle is zero. -/
@[simp]
theorem death_gen_some (hp : p ^ 2 = 1) (s : S) : death hp (gen R p (some s)) = 0 := by
  rw [← map_gen, death_map_some]

/-- The death is linear for right multiplication by the image of the birth. -/
@[simp]
theorem death_mul_map_some (hp : p ^ 2 = 1) (x : SkewExteriorAlgebra R p (Option S))
    (y : SkewExteriorAlgebra R p S) : death hp (x * map R p some y) = death hp x * y := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (optionEquivProd hp).symm.surjective x
  rw [optionEquivProd_symm_apply, add_mul, mul_assoc, ← map_mul, ← map_mul,
    death_map_some_add_gen_none_mul, death_map_some_add_gen_none_mul]

/-- The right-nested form of `death_mul_map_some`. -/
@[simp]
theorem death_mul_mul_map_some (hp : p ^ 2 = 1) (x x' : SkewExteriorAlgebra R p (Option S))
    (y : SkewExteriorAlgebra R p S) :
    death hp (x * (x' * map R p some y)) = death hp (x * x') * y := by
  rw [← mul_assoc, death_mul_map_some]

/-- The death is linear for right multiplication by the generator of a surviving circle. -/
@[simp]
theorem death_mul_gen_some (hp : p ^ 2 = 1) (x : SkewExteriorAlgebra R p (Option S)) (s : S) :
    death hp (x * gen R p (some s)) = death hp x * gen R p s := by
  rw [← map_gen, death_mul_map_some]

/-- The right-nested form of `death_mul_gen_some`. -/
@[simp]
theorem death_mul_mul_gen_some (hp : p ^ 2 = 1) (x x' : SkewExteriorAlgebra R p (Option S))
    (s : S) : death hp (x * (x' * gen R p (some s))) = death hp (x * x') * gen R p s := by
  rw [← mul_assoc, death_mul_gen_some]

/-- **The right contraction.** For `z` of superdegree `k`, the death of
`map R p some z * gen R p none` is `p ^ k.val • z`. -/
theorem death_map_some_mul_gen_none (hp : p ^ 2 = 1) {k : ZMod 2} {z : SkewExteriorAlgebra R p S}
    (hz : z ∈ superGrading R p S k) :
    death hp (map R p some z * gen R p none) = p ^ k.val • z := by
  have hz' : map R p some z ∈ superGrading R p (Option S) k := map_mem_wordSpan (fun _ ↦ rfl) hz
  rw [mul_eq_pow_smul_mul_of_mem_superGrading hz'
    (TauCeti.GradedAlgebra.mem_wordSpan_self (gen R p) _ none), mul_one, map_smul,
    death_gen_none_mul_map_some]

/-- Left multiplication by the image of the birth of `y` of superdegree `k` passes through the
death up to `p ^ k.val`. -/
theorem death_map_some_mul (hp : p ^ 2 = 1) {k : ZMod 2} {y : SkewExteriorAlgebra R p S}
    (hy : y ∈ superGrading R p S k) (x : SkewExteriorAlgebra R p (Option S)) :
    death hp (map R p some y * x) = p ^ k.val • (y * death hp x) := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (optionEquivProd hp).symm.surjective x
  rw [optionEquivProd_symm_apply, mul_add, ← mul_assoc, map_add, death_mul_map_some,
    death_mul_map_some, death_map_some, death_map_some_mul_gen_none hp hy, zero_mul, zero_add,
    death_map_some_add_gen_none_mul, smul_mul_assoc]

/-- Left multiplication by the generator of a surviving circle passes through the death up to
`p`. -/
@[simp]
theorem death_gen_some_mul (hp : p ^ 2 = 1) (s : S) (x : SkewExteriorAlgebra R p (Option S)) :
    death hp (gen R p (some s) * x) = p • (gen R p s * death hp x) := by
  rw [← map_gen, death_map_some_mul hp (TauCeti.GradedAlgebra.mem_wordSpan_self (gen R p) _ s),
    ZMod.val_one, pow_one]

/-- The map of circles `Option.map g` commutes with the birth. -/
private theorem map_optionMap_map_some {T : Type*} (g : S → T) (u : SkewExteriorAlgebra R p S) :
    map R p (Option.map g) (map R p some u) = map R p some (map R p g u) := by
  rw [map_map, map_map, Option.map_comp_some]

/-- **Naturality of the death** in the surviving circles. -/
theorem death_map_optionMap {T : Type*} (hp : p ^ 2 = 1) (g : S → T)
    (x : SkewExteriorAlgebra R p (Option S)) :
    death hp (map R p (Option.map g) x) = map R p g (death hp x) := by
  obtain ⟨⟨u, v⟩, rfl⟩ := (optionEquivProd hp).symm.surjective x
  simp only [optionEquivProd_symm_apply, map_add, map_mul, map_gen, Option.map_none,
    map_optionMap_map_some, death_map_some, death_gen_none_mul_map_some, zero_add]

/-! ### Degrees -/

section Degrees

open TauCeti.GradedAlgebra (mem_wordSpan_self wordSpan wordSpan_induction
  wordSpan_zero_eq_span_one)

/-- A monomial of `V(Option S)` has homogeneous coordinates: it is `ofPair p (y, z)` with `y` of
the degree of the monomial, and with `z` zero or of that degree with the degree of the generator
of `none` removed. -/
private theorem exists_ofPair_eq_prod {Γ : Type*} [AddCommMonoid Γ] (deg : Option S → Γ)
    (l : List (Option S)) :
    ∃ y z, ofPair p (y, z) = (l.map (gen R p)).prod ∧
      y ∈ wordSpan R (gen R p) (fun s ↦ deg (some s)) (l.map deg).sum ∧
      (z = 0 ∨ ∃ n, (l.map deg).sum = deg none + n ∧
        z ∈ wordSpan R (gen R p) (fun s ↦ deg (some s)) n) := by
  induction l with
  | nil => exact ⟨1, 0, by simp [ofPair_apply], SetLike.one_mem_graded _, .inl rfl⟩
  | cons i l ih =>
    obtain ⟨y, z, h, hy, hz⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ← h, gen_mul_ofPair]
    cases i with
    | none => exact ⟨0, y, by rw [pairOp_none], zero_mem _, .inr ⟨_, rfl, hy⟩⟩
    | some s =>
      have hs := mem_wordSpan_self (R := R) (gen R p) (fun s ↦ deg (some s)) s
      refine ⟨_, _, by rw [pairOp_some], SetLike.mul_mem_graded hs hy, ?_⟩
      obtain rfl | ⟨n, hn, hz⟩ := hz
      · simp
      · exact .inr ⟨_, by rw [hn, add_left_comm],
          Submodule.smul_mem _ _ (SetLike.mul_mem_graded hs hz)⟩

/-- For any degrees of the generators in a cancellative commutative monoid, the death lowers the
degree by the degree of the generator of the dying circle. -/
theorem death_mem_wordSpan {Γ : Type*} [AddCancelCommMonoid Γ] (hp : p ^ 2 = 1)
    {deg : Option S → Γ} {n : Γ} {x : SkewExteriorAlgebra R p (Option S)}
    (hx : x ∈ wordSpan R (gen R p) deg (deg none + n)) :
    death hp x ∈ wordSpan R (gen R p) (fun s ↦ deg (some s)) n := by
  induction hx using wordSpan_induction with
  | word l hl =>
    obtain ⟨y, z, h, -, hz⟩ := exists_ofPair_eq_prod (R := R) (p := p) deg l
    rw [← h, ofPair_apply, death_map_some_add_gen_none_mul]
    obtain rfl | ⟨m, hm, hz⟩ := hz
    · exact zero_mem _
    · rwa [add_left_cancel (hl.symm.trans hm)]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The death lowers the length by one. In length zero it vanishes, by `death_algebraMap`. -/
theorem death_mem_lengthGrading (hp : p ^ 2 = 1) {n : ℕ} {x : SkewExteriorAlgebra R p (Option S)}
    (hx : x ∈ lengthGrading R p (Option S) (n + 1)) : death hp x ∈ lengthGrading R p S n := by
  rw [add_comm] at hx
  exact death_mem_wordSpan hp hx

/-- The death changes the superdegree by one. -/
theorem death_mem_superGrading (hp : p ^ 2 = 1) {k : ZMod 2}
    {x : SkewExteriorAlgebra R p (Option S)} (hx : x ∈ superGrading R p (Option S) k) :
    death hp x ∈ superGrading R p S (k + 1) := by
  have hk : k = 1 + (k + 1) := by rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  rw [hk] at hx
  exact death_mem_wordSpan hp hx

/-- The death raises the quantum degree by one. -/
theorem death_mem_quantumGrading_piece [Fintype S] (hp : p ^ 2 = 1) {j : ℤ}
    {x : SkewExteriorAlgebra R p (Option S)} (hx : x ∈ (quantumGrading R p (Option S)).piece j) :
    death hp x ∈ (quantumGrading R p S).piece (j + 1) := by
  rw [quantumGrading_piece] at hx
  refine coarsenGrading_induction hx (fun b hb y hy ↦ ?_) (by simp) fun y z hy hz ↦ by
    rw [map_add]; exact add_mem hy hz
  cases b with
  | zero =>
    -- An element of length zero is a scalar, which the death kills.
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1
      ((wordSpan_zero_eq_span_one R (by simp) (by simp)).le hy)
    simp
  | succ b =>
    rw [← hb, show (Fintype.card (Option S) - 2 * (b + 1 : ℕ) + 1 : ℤ) = Fintype.card S - 2 * b by
      rw [Fintype.card_option]; push_cast; ring, quantumGrading_piece_card_sub]
    exact death_mem_lengthGrading hp hy

end Degrees

/-! ### Extension of scalars -/

section BaseChange

variable {R' : Type*} [CommSemiring R'] [Algebra R R'] {p' : R'}

/-- **The death commutes with extension of scalars.** -/
theorem baseChangeEquiv_tmul_death (hp : p ^ 2 = 1) (hp' : algebraMap R R' p = p') (r : R')
    (x : SkewExteriorAlgebra R p (Option S)) :
    baseChangeEquiv hp' (r ⊗ₜ[R] death hp x) =
      death (p := p') (by rw [← hp', ← map_pow, hp, map_one])
        (baseChangeEquiv hp' (r ⊗ₜ[R] x)) := by
  obtain ⟨⟨y, z⟩, rfl⟩ := (optionEquivProd hp).symm.surjective x
  simp [TensorProduct.tmul_add, baseChangeEquiv_tmul_mul, baseChangeEquiv_tmul_map]

end BaseChange

end TauCeti.Khovanov.SkewExteriorAlgebra
