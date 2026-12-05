/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.JamesReducedProduct.Filtration

/-!
# The James–Hopf map

Let `(X, x₀)` be a pointed space, `J X` its James reduced product and `X ∧ X` its smash square,
the quotient of `X²` by the fat wedge `X × {x₀} ∪ {x₀} × X`, with the smash `x ∧ y` of two points
(`TauCeti.smashMk`). The **James–Hopf map** `h : J X → J(X ∧ X)`
(`TauCeti.JamesReducedProduct.jamesHopf`) sends a reduced word to the word of its ordered
length-two subwords, in lexicographic order:

`h(x₁ x₂ ⋯ xₙ) = ∏_{i < j} (xᵢ ∧ xⱼ)`.

So `h` kills one-letter words, sends `x y` to the one-letter word `x ∧ y`, and sends `x y z` to
`(x ∧ y)(x ∧ z)(y ∧ z)`. It is well defined because a pair containing the basepoint smashes to
the basepoint, and it is continuous for the compactly generated topologies of the two James
reduced products. For spheres, `J(Sⁿ) ≃ ΩSⁿ⁺¹` and `J(S²ⁿ) ≃ ΩS²ⁿ⁺¹`, and `h` induces the Hopf
invariant `H : π_q(Sⁿ⁺¹) → π_q(S²ⁿ⁺¹)` of the EHP sequence.

The map is determined by `h 1 = 1` and the recursion
`h (x w) = (x ∧ w) · h w` (`TauCeti.JamesReducedProduct.jamesHopf_letter_mul`), where `x ∧ w`
smashes `x` with each letter of `w`, that is the image of `w` under the map `J X → J(X ∧ X)`
induced by `y ↦ x ∧ y`. On a word `v` of length `n` it is the reduced word of the word
`TauCeti.JamesReducedProduct.jamesHopfWord` of length `n.choose 2`.

## Main definitions

* `TauCeti.JamesReducedProduct.jamesHopfWord`: the word of the smashes `v i ∧ v j`, `i < j`, of a
  word `v`, in lexicographic order.
* `TauCeti.JamesReducedProduct.jamesHopf`: the James–Hopf map `J X → J(X ∧ X)`.

## Main results

* `TauCeti.JamesReducedProduct.jamesHopf_mk`, `TauCeti.JamesReducedProduct.jamesHopf_letter_mul`:
  the value on words and the recursion.
* `TauCeti.JamesReducedProduct.length_jamesHopf`: a reduced word of length `r` goes to a reduced
  word of length `r.choose 2`, so `h` maps `J_r X` into `J_(r.choose 2)(X ∧ X)`
  (`TauCeti.JamesReducedProduct.mapsTo_jamesHopf_filtration`).
* `TauCeti.JamesReducedProduct.jamesHopf_eq_letter_filtrationQuotientHomeomorph_symm`: on `J₂ X`
  the James–Hopf map is the collapse `J₂ X → J₂ X / J₁ X ≅ X ∧ X` followed by the inclusion of the
  one-letter words `X ∧ X → J(X ∧ X)`.
* `TauCeti.JamesReducedProduct.jamesHopf_map`: naturality, `h ∘ J f = J(f ∧ f) ∘ h` for a based
  continuous map `f`.

## References

* I. M. James, *On the suspension sequence*, Ann. of Math. (2) 65 (1957), 74–107.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.J.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.2.
-/

public section

noncomputable section

universe u

open Set Topology

namespace TauCeti

namespace JamesReducedProduct

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-! ### The word of ordered pairs -/

variable (x₀) in
/-- The word of the **ordered pairs** of a word `v` of length `n`: the smashes `v i ∧ v j` for
`i < j`, in lexicographic order of `(i, j)`, a word of length `n.choose 2`. For `v = x y z` it is
`(x ∧ y)(x ∧ z)(y ∧ z)`. -/
def jamesHopfWord :
    {n : ℕ} → (Fin n → X) → Fin (n.choose 2) → (fatWedgePair X x₀ 2).ordinaryPairQuotient
  | 0, _ => fun i => absurd i.isLt (by simp)
  | n + 1, v => Fin.append (fun j : Fin n => smashMk x₀ (v 0) (v j.succ))
      (jamesHopfWord (Fin.tail v)) ∘ Fin.cast ((Nat.choose_succ_succ' n 1).trans
        (by rw [Nat.choose_one_right]))

/-- The word of ordered pairs of `x v` lists the pairs `x ∧ v j`, then the ordered pairs of `v`. -/
theorem jamesHopfWord_cons {n : ℕ} (x : X) (v : Fin n → X) :
    jamesHopfWord x₀ (Fin.cons x v) =
      Fin.append (fun j => smashMk x₀ x (v j)) (jamesHopfWord x₀ v) ∘
        Fin.cast ((Nat.choose_succ_succ' n 1).trans (by rw [Nat.choose_one_right])) := by
  simp only [jamesHopfWord, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]

/-- The reduced word of the ordered pairs of `x v` is the reduced word of the pairs `x ∧ v j`,
followed by the reduced word of the ordered pairs of `v`. -/
@[simp]
theorem mk_jamesHopfWord_cons {n : ℕ} (x : X) (v : Fin n → X) :
    (mk (jamesHopfWord x₀ (Fin.cons x v)) :
        JamesReducedProduct _ (fatWedgePair X x₀ 2).ordinaryPairQuotientBasepoint) =
      mk (fun j => smashMk x₀ x (v j)) * mk (jamesHopfWord x₀ v) := by
  simp [jamesHopfWord_cons]

/-- The word of ordered pairs depends continuously on the word. -/
@[fun_prop]
theorem continuous_jamesHopfWord {n : ℕ} :
    Continuous (jamesHopfWord x₀ : (Fin n → X) → _) := by
  induction n with
  | zero => exact continuous_pi fun i => absurd i.isLt (by simp)
  | succ n ih =>
    have hA : Continuous fun v : Fin (n + 1) → X => fun j : Fin n => smashMk x₀ (v 0) (v j.succ) :=
      by fun_prop
    have hB : Continuous fun v : Fin (n + 1) → X => jamesHopfWord x₀ (Fin.tail v) :=
      ih.comp continuous_id.finTail
    refine continuous_pi fun i => ?_
    simp only [jamesHopfWord, Function.comp_apply]
    exact (continuous_apply _).comp ((Fin.continuous_append _ _).comp (hA.prodMk hB))

/-! ### The James–Hopf map -/

private theorem mk_jamesHopfWord_fin_zero (v : Fin 0 → X) :
    (mk (jamesHopfWord x₀ v) :
      JamesReducedProduct _ (fatWedgePair X x₀ 2).ordinaryPairQuotientBasepoint) = 1 := by
  rw [mk_def, List.ofFn_eq_nil_iff.2 (Nat.choose_zero_succ 1), List.prod_nil]

/-- Smashing `x` with each letter of the reduced word of `v` gives the reduced word of the smashes
`x ∧ v j`. -/
theorem map_smashMk_mk (x : X) {n : ℕ} (v : Fin n → X) :
    map ⟨smashMk x₀ x, by fun_prop⟩ (smashMk_basepoint_right x) (mk v : JamesReducedProduct X x₀) =
      mk fun j => smashMk x₀ x (v j) :=
  map_mk _ _ v

/-- The James–Hopf map on reduced words, given by their lists of letters. -/
private def jamesHopfFun (w : JamesReducedProduct X x₀) :
    JamesReducedProduct _ (fatWedgePair X x₀ 2).ordinaryPairQuotientBasepoint :=
  mk (jamesHopfWord x₀ fun i => ((freeMonoidEquiv X x₀ w).toList.get i : X))

private theorem jamesHopfFun_letter_mul_of_ne {x : X} (hx : x ≠ x₀)
    (w : JamesReducedProduct X x₀) :
    jamesHopfFun (letter x * w) =
      map ⟨smashMk x₀ x, by fun_prop⟩ (smashMk_basepoint_right x) w * jamesHopfFun w := by
  -- The letters of `x w` are `x` followed by the letters `l` of `w`.
  set l := (freeMonoidEquiv X x₀ w).toList with hl
  have hw : w = mk fun i : Fin l.length => (l.get i : X) :=
    (freeMonoidEquiv X x₀).injective <| by
      rw [freeMonoidEquiv_mk_coe, List.ofFn_get, FreeMonoid.ofList_toList]
  have hxw : (freeMonoidEquiv X x₀ (letter x * w)).toList = ⟨x, hx⟩ :: l := by
    simp [letter_of_ne hx, hl, -freeMonoidEquiv_symm_of]
  -- Stated for every list `l'` equal to `x :: l`, to avoid rewriting inside `Fin l'.length`.
  have hcons : ∀ l' : List {y : X // y ≠ x₀}, l' = ⟨x, hx⟩ :: l →
      (mk (jamesHopfWord x₀ fun i : Fin l'.length => (l'.get i : X)) :
        JamesReducedProduct _ (fatWedgePair X x₀ 2).ordinaryPairQuotientBasepoint) =
      mk (jamesHopfWord x₀ (Fin.cons x fun i : Fin l.length => (l.get i : X))) := by
    rintro _ rfl
    congr 2
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [jamesHopfFun, hcons _ hxw, mk_jamesHopfWord_cons, jamesHopfFun, ← hl]
  conv_rhs => rw [hw, map_smashMk_mk]

private theorem jamesHopfFun_mk {n : ℕ} (v : Fin n → X) :
    jamesHopfFun (mk v : JamesReducedProduct X x₀) = mk (jamesHopfWord x₀ v) := by
  induction n with
  | zero =>
    rw [mk_fin_zero, mk_jamesHopfWord_fin_zero]
    simp [jamesHopfFun, mk_def, List.ofFn_eq_nil_iff.2]
  | succ n ih =>
    rw [← Fin.cons_self_tail v, mk_cons, mk_jamesHopfWord_cons]
    by_cases hx : v 0 = x₀
    · simp [hx, ih]
    · rw [jamesHopfFun_letter_mul_of_ne hx, ih, map_smashMk_mk]

variable (x₀) in
/-- The **James–Hopf map** `h : J X → J(X ∧ X)`, sending a reduced word `x₁ ⋯ xₙ` to the word
`∏_{i < j} (xᵢ ∧ xⱼ)` of its ordered length-two subwords, in lexicographic order
(`TauCeti.JamesReducedProduct.jamesHopf_mk`). -/
def jamesHopf :
    C(JamesReducedProduct X x₀,
      JamesReducedProduct _ (fatWedgePair X x₀ 2).ordinaryPairQuotientBasepoint) where
  toFun := jamesHopfFun
  continuous_toFun := continuous_iff.2 fun n S g => by
    simp_rw [jamesHopfFun_mk]
    exact continuous_mk (continuous_jamesHopfWord.comp g.continuous)

/-- The James–Hopf map sends the reduced word of `v` to the reduced word of the word of ordered
pairs of `v`. -/
@[simp]
theorem jamesHopf_mk {n : ℕ} (v : Fin n → X) :
    jamesHopf x₀ (mk v) = mk (jamesHopfWord x₀ v) :=
  jamesHopfFun_mk v

/-- The James–Hopf map is based: it sends the empty word to the empty word. -/
@[simp]
theorem jamesHopf_one : jamesHopf x₀ (1 : JamesReducedProduct X x₀) = 1 := by
  rw [← mk_fin_zero (x₀ := x₀) Fin.elim0, jamesHopf_mk, mk_jamesHopfWord_fin_zero]

/-- **The recursion for the James–Hopf map**: `h (x w) = (x ∧ w) · h w`, where `x ∧ w` smashes
`x` with each letter of `w`. -/
theorem jamesHopf_letter_mul (x : X) (w : JamesReducedProduct X x₀) :
    jamesHopf x₀ (letter x * w) =
      map ⟨smashMk x₀ x, by fun_prop⟩ (smashMk_basepoint_right x) w * jamesHopf x₀ w := by
  obtain ⟨n, v, rfl⟩ := exists_mk_eq w
  rw [← mk_cons, jamesHopf_mk, jamesHopf_mk, mk_jamesHopfWord_cons, map_smashMk_mk]

/-- The James–Hopf map kills the one-letter words. -/
@[simp]
theorem jamesHopf_letter (x : X) : jamesHopf x₀ (letter x : JamesReducedProduct X x₀) = 1 := by
  simpa using jamesHopf_letter_mul (x₀ := x₀) x 1

/-- The James–Hopf map sends the two-letter word `x y` to the one-letter word `x ∧ y`. -/
@[simp]
theorem jamesHopf_letter_mul_letter (x y : X) :
    jamesHopf x₀ (letter x * letter y : JamesReducedProduct X x₀) = letter (smashMk x₀ x y) := by
  simp [jamesHopf_letter_mul]

/-- The James–Hopf map sends the three-letter word `x y z` to the word `(x ∧ y)(x ∧ z)(y ∧ z)` of
its three ordered pairs. -/
theorem jamesHopf_letter_mul_letter_mul_letter (x y z : X) :
    jamesHopf x₀ (letter x * letter y * letter z : JamesReducedProduct X x₀) =
      letter (smashMk x₀ x y) * letter (smashMk x₀ x z) * letter (smashMk x₀ y z) := by
  simp [mul_assoc, jamesHopf_letter_mul]

/-- The James–Hopf map sends a reduced word of length `r` to a reduced word of length
`r.choose 2`, one letter for each pair of its letters. -/
@[simp]
theorem length_jamesHopf (w : JamesReducedProduct X x₀) :
    length (jamesHopf x₀ w) = (length w).choose 2 := by
  induction w using induction_on with
  | one => simp
  | letter_mul x hx w ih =>
    rw [jamesHopf_letter_mul, length_mul, length_mul,
      length_map _ _ fun y hy => (smashMk_eq_basepoint_iff.1 hy).resolve_left hx,
      length_letter_of_ne hx, ih]
    grind [Nat.choose_succ_succ', Nat.choose_one_right]

/-- The James–Hopf map sends the stage `J_r X` of the word-length filtration into the stage
`J_(r.choose 2)(X ∧ X)`. -/
theorem mapsTo_jamesHopf_filtration (r : ℕ) :
    MapsTo (jamesHopf x₀) (filtration X x₀ r)
      (filtration _ (fatWedgePair X x₀ 2).ordinaryPairQuotientBasepoint (r.choose 2)) :=
  fun w hw => by
    rw [mem_filtration_iff, length_jamesHopf]
    exact Nat.choose_le_choose 2 (mem_filtration_iff.1 hw)

/-- **The James–Hopf map on `J₂ X`.** For a closed basepoint and compactly generated `X²`, the
James–Hopf map restricted to the stage `J₂ X` is the collapse `J₂ X → J₂ X / J₁ X`, followed by
the identification `J₂ X / J₁ X ≅ X ∧ X` and the inclusion of the one-letter words
`X ∧ X → J(X ∧ X)`. -/
theorem jamesHopf_eq_letter_filtrationQuotientHomeomorph_symm (h : IsClosed ({x₀} : Set X))
    [UCompactlyGeneratedSpace.{u} (Fin 2 → X)] (w : filtration X x₀ 2) :
    jamesHopf x₀ (w : JamesReducedProduct X x₀) =
      letter ((filtrationQuotientHomeomorph h 1).symm
        ((filtrationPair X x₀ 1).ordinaryPairQuotientπ w)) := by
  obtain ⟨v, rfl⟩ := filtrationMk_surjective w
  have hmk : (mk v : JamesReducedProduct X x₀) = letter (v 0) * letter (v 1) := by
    simp [mk_def, List.ofFn_succ]
  rw [filtrationQuotientHomeomorph_symm_π, coe_filtrationMk, hmk, jamesHopf_letter_mul_letter,
    smashMk_def]
  congr 2
  funext i
  fin_cases i <;> simp

/-! ### Naturality -/

-- The James reduced product is a functor on the spaces of one universe.
variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y}

/-- **Naturality of the James–Hopf map**: for a based continuous map `f : X → Y`, the James–Hopf
map intertwines `J f` with `J(f ∧ f)`, where `f ∧ f : X ∧ X → Y ∧ Y` is the smash square of `f`. -/
theorem jamesHopf_map (f : C(X, Y)) (hf : f x₀ = y₀) (w : JamesReducedProduct X x₀) :
    jamesHopf y₀ (map f hf w) =
      map (TopPair.ordinaryPairQuotientMap (fatWedgePairMap f hf 2)).hom
        (TopPair.ordinaryPairQuotientMap_basepoint _) (jamesHopf x₀ w) := by
  induction w using induction_on with
  | one => simp
  | letter_mul x _ w ih =>
    rw [map_mul, map_letter, jamesHopf_letter_mul, jamesHopf_letter_mul, ih, map_mul]
    congr 1
    -- Both sides smash `f x` with the image under `f` of each letter of `w`.
    obtain ⟨n, v, rfl⟩ := exists_mk_eq w
    simp [Function.comp_def]

end JamesReducedProduct

end TauCeti
