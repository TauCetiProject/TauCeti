/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Topology.Compactness.CompactlyGeneratedSpace
public import TauCeti.Topology.Convenient.KContinuousMul

/-!
# The James reduced product

For a pointed space `(X, x₀)`, the **James reduced product** `J X` is the space of finite words
`x₁ x₂ ⋯ xₙ` in the points of `X`, two words being identified when they agree after every
occurrence of the basepoint has been deleted. Concatenation of words makes it a monoid with the
empty word as unit, and as a monoid it is the free monoid on the points other than the basepoint
(`TauCeti.JamesReducedProduct.freeMonoidEquiv`). Its topology is the final topology of the maps
`k(Xⁿ) → J X` sending a word of length `n` to its reduced word
(`TauCeti.JamesReducedProduct.mk`), for all `n`, where `k(Xⁿ)` is the power `Xⁿ` with its
compactly generated topology (`TopologicalSpace.compactlyGenerated`). So `J X` is formed in the
category of compactly generated spaces: it is compactly generated, and a map out of it is
continuous exactly when its composites with the continuous maps `S → Xⁿ` from compact Hausdorff
spaces are. For a connected CW complex `X`, James proved that `J X` is a model for the loop space
`ΩΣX` of the suspension; this is what makes it the basic tool for computing the homology of loop
spaces of suspensions and, through the word-length filtration, for the EHP sequence and the James
splitting.

This file sets up the construction for an arbitrary pointed topological space, with no separation
or connectivity hypothesis:

* the reduced word of a finite word, the letters `X → J X`, and the monoid structure;
* the universal property: a map `g : X → M` to a monoid with `g x₀ = 1` extends uniquely to a
  monoid homomorphism `J X →* M`, which is continuous when `g` is continuous and `M` is a
  topological monoid (`TauCeti.JamesReducedProduct.lift`);
* the characterization of continuous maps, open sets and closed sets out of `J X`, and of
  continuous maps out of its products `J X × K` with locally compact spaces, its compact
  generation, and the continuity of the letters (for compactly generated `X`);
* the continuity of the multiplication on compactly generated spaces: the product of two
  continuous maps `Z → J X` from a compactly generated space is continuous, so the multiplication
  `k(J X × J X) → J X` on the compactly generated product is continuous and `J X` is a monoid in
  compactly generated spaces, and a topological monoid whenever `J X × J X` is compactly generated;
* the word-length filtration `J₀ X ⊆ J₁ X ⊆ ⋯`, where `J_r X` is the image of `Xʳ`; it is
  exhaustive, multiplicative, closed when the basepoint is closed, and compact when `X` is compact
  Hausdorff;
* the functoriality of `J` in based continuous maps, by continuous monoid homomorphisms that
  preserve the filtration and depend continuously on the map;
* the `T₁` property of `J X` for `T₁` spaces `X`, and path-connectedness of `J X` for
  path-connected `X`.

## Main definitions

* `TauCeti.JamesReducedProduct X x₀`: the James reduced product of `(X, x₀)`.
* `TauCeti.JamesReducedProduct.mk`: the reduced word `J X` of a word `v : Fin n → X`.
* `TauCeti.JamesReducedProduct.letter`: the one-letter words, the inclusion `X → J X`.
* `TauCeti.JamesReducedProduct.length`: the length of a reduced word.
* `TauCeti.JamesReducedProduct.filtration`: the word-length filtration `J_r X`.
* `TauCeti.JamesReducedProduct.liftMonoidHom`, `TauCeti.JamesReducedProduct.lift`: the universal
  property of `J X` among monoids and among topological monoids.
* `TauCeti.JamesReducedProduct.map`: the continuous monoid homomorphism `J X → J Y` induced by a
  based continuous map `X → Y`.

## Main results

* `TauCeti.JamesReducedProduct.continuous_iff`: a map out of `J X` is continuous if and only if
  its composites with the reduced words of the continuous families of words `S → Xⁿ` over compact
  Hausdorff spaces `S` are, and `J X` is compactly generated.
* `TauCeti.JamesReducedProduct.continuous_prod_iff`: a map out of `J X × K`, for `K` locally
  compact, is continuous if and only if its composites with the maps `S × K → J X × K` induced by
  the continuous families of words `S → Xⁿ` over compact Hausdorff spaces `S` are.
* The multiplication of `J X` is continuous on the compactly generated product `k(J X × J X)`: `J X`
  is an instance of `TauCeti.KContinuousMul`. So products of continuous families of reduced words
  over compactly generated spaces are continuous (`Continuous.mul_of_kContinuousMul`).
* `TauCeti.JamesReducedProduct.continuous_letter_mul_prod`,
  `TauCeti.JamesReducedProduct.continuous_map_prod`: for a continuous family of letters, or of based
  maps, over a locally compact space `K`, the products with the letters, or the induced maps, are
  jointly continuous on `J X × K`.
* `TauCeti.JamesReducedProduct.range_mk`: the image of `Xʳ` is the set of reduced words of length
  at most `r`.
* `TauCeti.JamesReducedProduct.isClosed_filtration`,
  `TauCeti.JamesReducedProduct.isCompact_filtration`: closedness and compactness of `J_r X`.
* `TauCeti.JamesReducedProduct.finite_preimage_mk_singleton`: only finitely many words of a given
  length have a given reduced word, so `J X` is `T₁` when `X` is.
* `TauCeti.JamesReducedProduct.hom_ext`: monoid homomorphisms out of `J X` agreeing on letters
  are equal.
* `TauCeti.JamesReducedProduct.mk_insertNth_basepoint`,
  `TauCeti.JamesReducedProduct.mk_removeNth_of_eq_basepoint`: inserting or deleting a basepoint
  letter does not change the reduced word.
* `TauCeti.JamesReducedProduct.mk_injOn`: words with no basepoint letter are determined by their
  reduced words.
* `TauCeti.JamesReducedProduct.mk_mem_image_univ_pi`: a word of length at most `n` with letters in
  a set containing the basepoint has the reduced word of a word of length `n` with letters there.
* `TauCeti.JamesReducedProduct.monotone_image_mk_univ_pi_insert`,
  `TauCeti.JamesReducedProduct.iUnion_image_mk_univ_pi_insert`: for an increasing sequence of sets
  `A n` covering `X`, the reduced words of length at most `n` with letters in `A n` increase and
  cover `J X`.
* `TauCeti.JamesReducedProduct.mk_eq_one_iff`: a word has the empty reduced word exactly when all
  its letters are the basepoint.
* `TauCeti.JamesReducedProduct.mk_cons_eq_mk_cons_iff`: two words have the same reduced word
  exactly when a first letter is the basepoint and deleting it leaves the same reduced word, or the
  first letters agree and so do the reduced words of the rest.

## References

* I. M. James, *Reduced product spaces*, Ann. of Math. (2) 62 (1955), 170–197.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.C.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter VII.2.
-/

public section

noncomputable section

universe u v w

open Set Topology

namespace TauCeti

/-- The **James reduced product** `J X` of a pointed set `(X, x₀)`: the finite words in the points
of `X`, two words being identified when they agree after every occurrence of the basepoint has
been deleted. Its elements are the reduced words, the finite sequences of points different from
`x₀`; concatenation makes it the free monoid on `X ∖ {x₀}`
(`TauCeti.JamesReducedProduct.freeMonoidEquiv`). For a topological space `X` it carries the final
topology of the maps from the compactly generated powers `k(Xⁿ)`
(`TauCeti.JamesReducedProduct.instTopologicalSpace`). -/
def JamesReducedProduct (X : Type u) (x₀ : X) : Type u :=
  FreeMonoid {x : X // x ≠ x₀}

namespace JamesReducedProduct

variable {X : Type u} {x₀ : X}

instance : CancelMonoid (JamesReducedProduct X x₀) :=
  inferInstanceAs (CancelMonoid (FreeMonoid {x : X // x ≠ x₀}))

instance : Inhabited (JamesReducedProduct X x₀) :=
  ⟨1⟩

/-- The only unit of the James reduced product is the empty word. -/
instance : Unique (JamesReducedProduct X x₀)ˣ :=
  inferInstanceAs (Unique (FreeMonoid {x : X // x ≠ x₀})ˣ)

/-- The James reduced product of a one-point space is a point. -/
instance [Subsingleton X] : Unique (JamesReducedProduct X x₀) :=
  haveI : IsEmpty {x : X // x ≠ x₀} := ⟨fun x => x.property (Subsingleton.elim _ _)⟩
  inferInstanceAs (Unique (FreeMonoid {x : X // x ≠ x₀}))

variable (X x₀) in
/-- As a monoid, the James reduced product is the free monoid on the points other than the
basepoint. -/
def freeMonoidEquiv : JamesReducedProduct X x₀ ≃* FreeMonoid {x : X // x ≠ x₀} :=
  MulEquiv.refl _

/-! ### Letters and reduced words -/

/-- The one-letter word on a point `x` of `X`; it is the empty word when `x` is the basepoint.
This is the inclusion `X → J X`. -/
def letter (x : X) : JamesReducedProduct X x₀ :=
  open Classical in
  if h : x = x₀ then 1 else (freeMonoidEquiv X x₀).symm (FreeMonoid.of ⟨x, h⟩)

@[simp]
theorem letter_basepoint : (letter x₀ : JamesReducedProduct X x₀) = 1 := by
  simp [letter]

theorem letter_of_ne {x : X} (h : x ≠ x₀) :
    (letter x : JamesReducedProduct X x₀) = (freeMonoidEquiv X x₀).symm (FreeMonoid.of ⟨x, h⟩) := by
  simp [letter, h]

@[simp]
theorem freeMonoidEquiv_symm_of (x : {x : X // x ≠ x₀}) :
    (freeMonoidEquiv X x₀).symm (FreeMonoid.of x) = letter (x : X) :=
  (letter_of_ne x.property).symm

@[simp]
theorem freeMonoidEquiv_letter_coe (x : {x : X // x ≠ x₀}) :
    freeMonoidEquiv X x₀ (letter x) = FreeMonoid.of x := by
  rw [letter_of_ne x.property, MulEquiv.apply_symm_apply]

/-- For `x ≠ x₀`, the reduced word of `letter x * w` is `x` followed by the reduced word of `w`. -/
theorem toList_freeMonoidEquiv_letter_mul {x : X} (hx : x ≠ x₀) (w : JamesReducedProduct X x₀) :
    (freeMonoidEquiv X x₀ (letter x * w)).toList = ⟨x, hx⟩ :: (freeMonoidEquiv X x₀ w).toList := by
  simp [freeMonoidEquiv_letter_coe ⟨x, hx⟩]

@[simp]
theorem letter_eq_one_iff {x : X} : (letter x : JamesReducedProduct X x₀) = 1 ↔ x = x₀ := by
  refine ⟨fun h => by_contra fun hx => ?_, fun h => h ▸ letter_basepoint⟩
  rw [letter_of_ne hx, MulEquiv.symm_apply_eq, map_one] at h
  exact FreeMonoid.of_ne_one _ h

theorem letter_injective : Function.Injective (letter : X → JamesReducedProduct X x₀) := by
  intro x y h
  by_cases hx : x = x₀
  · rw [hx, letter_basepoint, eq_comm, letter_eq_one_iff] at h
    rw [hx, h]
  by_cases hy : y = x₀
  · rw [hy, letter_basepoint, letter_eq_one_iff] at h
    exact absurd h hx
  rw [letter_of_ne hx, letter_of_ne hy] at h
  exact congrArg Subtype.val (FreeMonoid.of_injective ((freeMonoidEquiv X x₀).symm.injective h))

@[simp]
theorem letter_inj {x y : X} : (letter x : JamesReducedProduct X x₀) = letter y ↔ x = y :=
  letter_injective.eq_iff

/-- The **reduced word** of a word `v = v 0 v 1 ⋯ v (n - 1)` of length `n` in the points of `X`:
the product of its letters, which deletes the occurrences of the basepoint. -/
def mk {n : ℕ} (v : Fin n → X) : JamesReducedProduct X x₀ :=
  (List.ofFn fun i => letter (v i)).prod

theorem mk_def {n : ℕ} (v : Fin n → X) :
    (mk v : JamesReducedProduct X x₀) = (List.ofFn fun i => letter (v i)).prod :=
  (rfl)

@[simp]
theorem mk_fin_zero (v : Fin 0 → X) : (mk v : JamesReducedProduct X x₀) = 1 := by
  simp [mk_def]

@[simp]
theorem mk_cons {n : ℕ} (x : X) (v : Fin n → X) :
    (mk (Fin.cons x v) : JamesReducedProduct X x₀) = letter x * mk v := by
  simp [mk_def, List.ofFn_succ]

@[simp]
theorem mk_fin_one (v : Fin 1 → X) : (mk v : JamesReducedProduct X x₀) = letter (v 0) := by
  simp [mk_def]

@[simp]
theorem mk_append {m n : ℕ} (u : Fin m → X) (v : Fin n → X) :
    (mk (Fin.append u v) : JamesReducedProduct X x₀) = mk u * mk v := by
  simp only [mk_def]
  rw [← List.prod_append, ← List.ofFn_fin_append]
  congr 1
  refine List.ofFn_inj.2 (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

@[simp]
theorem mk_const_basepoint (n : ℕ) :
    (mk (fun _ : Fin n => x₀) : JamesReducedProduct X x₀) = 1 := by
  simp [mk_def]

@[simp]
theorem mk_comp_cast {m n : ℕ} (h : m = n) (v : Fin n → X) :
    (mk (v ∘ Fin.cast h) : JamesReducedProduct X x₀) = mk v := by
  subst h
  rfl

/-- Inserting the basepoint anywhere in a word does not change its reduced word. -/
@[simp]
theorem mk_insertNth_basepoint {n : ℕ} (i : Fin (n + 1)) (v : Fin n → X) :
    (mk (Fin.insertNth i x₀ v) : JamesReducedProduct X x₀) = mk v := by
  induction n with
  | zero => rw [Fin.fin_one_eq_zero i, Fin.insertNth_zero', mk_cons, letter_basepoint, one_mul]
  | succ n ih =>
    induction i using Fin.cases with
    | zero => rw [Fin.insertNth_zero', mk_cons, letter_basepoint, one_mul]
    | succ i => rw [← Fin.cons_self_tail v, Fin.insertNth_succ_cons, mk_cons, mk_cons, ih]

/-- Appending the basepoint to a word does not change its reduced word. -/
theorem mk_snoc_basepoint {n : ℕ} (v : Fin n → X) :
    (mk (Fin.snoc v x₀ : Fin (n + 1) → X) : JamesReducedProduct X x₀) = mk v := by
  rw [← Fin.insertNth_last', mk_insertNth_basepoint]

/-- Appending a letter to a word multiplies its reduced word on the right by that letter. -/
@[simp]
theorem mk_snoc {n : ℕ} (v : Fin n → X) (x : X) :
    (mk (Fin.snoc v x : Fin (n + 1) → X) : JamesReducedProduct X x₀) = mk v * letter x := by
  rw [← Fin.append_right_eq_snoc v fun _ ↦ x, mk_append, mk_fin_one]

/-- Deleting a letter equal to the basepoint from a word does not change its reduced word. -/
theorem mk_removeNth_of_eq_basepoint {n : ℕ} {v : Fin (n + 1) → X} {i : Fin (n + 1)}
    (h : v i = x₀) : (mk (i.removeNth v) : JamesReducedProduct X x₀) = mk v := by
  conv_rhs => rw [← Fin.insertNth_self_removeNth i v, h, mk_insertNth_basepoint]

/-- The reduced word of a word none of whose letters is the basepoint is that word itself. -/
theorem freeMonoidEquiv_mk_coe {n : ℕ} (v : Fin n → {x : X // x ≠ x₀}) :
    freeMonoidEquiv X x₀ (mk fun i => (v i : X)) = FreeMonoid.ofList (List.ofFn v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Fin.comp_cons Subtype.val (v 0) (Fin.tail v)
    simp only [Function.comp_def] at this
    rw [← Fin.cons_self_tail v, List.ofFn_cons, FreeMonoid.ofList_cons, this, mk_cons, map_mul, ih,
      freeMonoidEquiv_letter_coe]

/-- Right multiplication by letters other than the basepoint is jointly injective: such a letter is
the last letter of the product. -/
theorem mul_letter_eq_mul_letter_iff {w w' : JamesReducedProduct X x₀} {x x' : X} (hx : x ≠ x₀)
    (hx' : x' ≠ x₀) : w * letter x = w' * letter x' ↔ w = w' ∧ x = x' := by
  refine ⟨fun h ↦ ?_, fun ⟨h, h'⟩ ↦ h ▸ h' ▸ rfl⟩
  replace h := congrArg (fun w ↦ (freeMonoidEquiv X x₀ w).toList) h
  simp only [map_mul, letter_of_ne hx, letter_of_ne hx', MulEquiv.apply_symm_apply,
    FreeMonoid.toList_mul, FreeMonoid.toList_of] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
  exact ⟨(freeMonoidEquiv X x₀).injective (FreeMonoid.ext h₁), by simpa using h₂⟩

/-! ### Length -/

/-- The **length** of a reduced word: the number of its letters, each different from the
basepoint. -/
def length (w : JamesReducedProduct X x₀) : ℕ :=
  (freeMonoidEquiv X x₀ w).toList.length

@[simp]
theorem length_toList_freeMonoidEquiv (w : JamesReducedProduct X x₀) :
    (freeMonoidEquiv X x₀ w).toList.length = length w :=
  (rfl)

@[simp]
theorem length_one : length (1 : JamesReducedProduct X x₀) = 0 := by
  simp [length, -length_toList_freeMonoidEquiv]

@[simp]
theorem length_mul (w w' : JamesReducedProduct X x₀) :
    length (w * w') = length w + length w' := by
  simp [length, -length_toList_freeMonoidEquiv]

@[simp]
theorem length_eq_zero_iff {w : JamesReducedProduct X x₀} : length w = 0 ↔ w = 1 := by
  rw [length, List.length_eq_zero_iff, ← FreeMonoid.toList_one,
    ← FreeMonoid.ext_iff, MulEquiv.map_eq_one_iff]

@[grind =]
theorem length_letter_of_ne {x : X} (h : x ≠ x₀) :
    length (letter x : JamesReducedProduct X x₀) = 1 := by
  rw [length, letter_of_ne h, MulEquiv.apply_symm_apply, FreeMonoid.toList_of,
    List.length_singleton]

@[simp]
theorem length_letter_le (x : X) : length (letter x : JamesReducedProduct X x₀) ≤ 1 := by
  by_cases h : x = x₀
  · simp [h]
  · exact (length_letter_of_ne h).le

/-- The length of the reduced word of `v` is the number of letters of `v` different from the
basepoint. -/
theorem length_mk [DecidableEq X] {n : ℕ} (v : Fin n → X) :
    length (mk v : JamesReducedProduct X x₀) = (Finset.univ.filter fun i => v i ≠ x₀).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fin.cons_self_tail v, mk_cons, length_mul, ih, Fin.card_filter_univ_succ']
    -- The two filtered sets differ only in their decidability instances.
    by_cases h : v 0 = x₀ <;> simp [h, length_letter_of_ne, Fin.tail] <;> congr 1

/-- The reduced word of a word `v` of length `n` has length `n` exactly when no letter of `v` is
the basepoint. -/
@[simp]
theorem length_mk_eq_iff {n : ℕ} {v : Fin n → X} :
    length (mk v : JamesReducedProduct X x₀) = n ↔ ∀ i, v i ≠ x₀ := by
  classical
  rw [length_mk]
  simpa using (Finset.card_filter_eq_iff (s := Finset.univ) (p := fun i ↦ v i ≠ x₀))

@[simp]
theorem length_mk_le {n : ℕ} (v : Fin n → X) : length (mk v : JamesReducedProduct X x₀) ≤ n := by
  classical
  exact (length_mk v).trans_le ((Finset.card_filter_le _ _).trans (Finset.card_fin n).le)

/-- Every reduced word is the reduced word of a word of each length at least its own. -/
theorem exists_mk_eq_of_length_le {w : JamesReducedProduct X x₀} {n : ℕ} (h : length w ≤ n) :
    ∃ v : Fin n → X, mk v = w := by
  let l := FreeMonoid.toList (freeMonoidEquiv X x₀ w)
  let u : Fin l.length → X := fun i => (l.get i : X)
  have hu : mk u = w := (freeMonoidEquiv X x₀).injective <| by
    rw [freeMonoidEquiv_mk_coe, List.ofFn_get, FreeMonoid.ofList_toList]
  have hn : (FreeMonoid.toList (freeMonoidEquiv X x₀ w)).length + (n - length w) = n := by
    rw [length] at h ⊢
    omega
  refine ⟨Fin.append u (fun _ : Fin (n - length w) => x₀) ∘ Fin.cast hn.symm, ?_⟩
  rw [mk_comp_cast, mk_append, mk_const_basepoint, mul_one, hu]

theorem exists_mk_eq (w : JamesReducedProduct X x₀) : ∃ (n : ℕ) (v : Fin n → X), mk v = w :=
  ⟨length w, exists_mk_eq_of_length_le le_rfl⟩

/-- **Induction on reduced words**: a property of reduced words that holds for the empty word and
passes from `w` to `letter x * w` for every point `x` other than the basepoint holds for every
reduced word. -/
@[elab_as_elim]
theorem induction_on {motive : JamesReducedProduct X x₀ → Prop} (w : JamesReducedProduct X x₀)
    (one : motive 1) (letter_mul : ∀ x, x ≠ x₀ → ∀ w, motive w → motive (letter x * w)) :
    motive w := by
  obtain ⟨u, rfl⟩ := (freeMonoidEquiv X x₀).symm.surjective w
  induction u using FreeMonoid.inductionOn' with
  | one => simpa using one
  | of_mul x u ih => simpa using letter_mul x x.property _ ih

/-- The letters of the reduced word of `v` are the letters of `v` different from the basepoint. -/
theorem mem_toList_freeMonoidEquiv_mk {n : ℕ} (v : Fin n → X) (a : {x : X // x ≠ x₀}) :
    a ∈ (freeMonoidEquiv X x₀ (mk v)).toList ↔ ∃ i, v i = a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fin.cons_self_tail v, mk_cons, map_mul, FreeMonoid.toList_mul, List.mem_append, ih,
      Fin.exists_fin_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    by_cases h : v 0 = x₀
    · simp [h, a.property.symm]
    · rw [letter_of_ne h, MulEquiv.apply_symm_apply, FreeMonoid.toList_of, List.mem_singleton,
        Subtype.ext_iff, eq_comm]

/-- A word of length at most `n` whose letters lie in a set `s` containing the basepoint has the
reduced word of a word of length `n` with letters in `s`. -/
theorem mk_mem_image_univ_pi {s : Set X} (hs : x₀ ∈ s) {m n : ℕ} (hmn : m ≤ n) {v : Fin m → X}
    (hv : ∀ i, v i ∈ s) : (mk v : JamesReducedProduct X x₀) ∈ mk '' univ.pi fun _ : Fin n => s := by
  obtain ⟨u, hu⟩ := exists_mk_eq_of_length_le (x₀ := x₀) ((length_mk_le v).trans hmn)
  refine ⟨u, fun i _ => ?_, hu⟩
  by_cases hi : u i = x₀
  · exact hi ▸ hs
  · -- A letter of `u` other than the basepoint is a letter of the reduced word of `v`.
    obtain ⟨j, hj : v j = u i⟩ := (mem_toList_freeMonoidEquiv_mk v ⟨u i, hi⟩).1
      (hu ▸ (mem_toList_freeMonoidEquiv_mk u ⟨u i, hi⟩).2 ⟨i, rfl⟩)
    exact hj ▸ hv j

/-- The words of length `n` with a given reduced word `w` form a finite subset of `Xⁿ`: their
letters are the basepoint and the letters of `w`. -/
theorem finite_preimage_mk_singleton (w : JamesReducedProduct X x₀) (n : ℕ) :
    (mk ⁻¹' {w} : Set (Fin n → X)).Finite := by
  let s : Set X := insert x₀ (Subtype.val '' {a | a ∈ (freeMonoidEquiv X x₀ w).toList})
  refine (Finite.pi fun _ : Fin n => ((List.finite_toSet _).image _).insert x₀ :
    (univ.pi fun _ : Fin n => s).Finite).subset fun v hv => fun i _ => ?_
  by_cases hi : v i = x₀
  · exact hi ▸ mem_insert _ _
  · rw [mem_preimage, mem_singleton_iff] at hv
    exact mem_insert_of_mem _
      ⟨⟨v i, hi⟩, hv ▸ (mem_toList_freeMonoidEquiv_mk v ⟨v i, hi⟩).2 ⟨i, rfl⟩, rfl⟩

/-- For an increasing sequence of sets `A n`, a word of length `m` with letters in `A N` has the
reduced word of a word of length `max N m` with letters in `A (max N m)` or the basepoint. -/
theorem mk_mem_image_univ_pi_insert_of_forall_mem {A : ℕ → Set X} (hA : Monotone A) {N m : ℕ}
    {v : Fin m → X} (hv : ∀ i, v i ∈ A N) : (mk v : JamesReducedProduct X x₀) ∈
      mk '' univ.pi fun _ : Fin (max N m) => insert x₀ (A (max N m)) :=
  mk_mem_image_univ_pi (mem_insert _ _) (le_max_right N m) fun i =>
    mem_insert_of_mem _ (hA (le_max_left N m) (hv i))

/-- For an increasing sequence of sets `A n`, the reduced words of length at most `n` with letters
in `A n` increase with `n`. -/
theorem monotone_image_mk_univ_pi_insert {A : ℕ → Set X} (hA : Monotone A) :
    Monotone fun n =>
      (mk '' univ.pi fun _ : Fin n => insert x₀ (A n) : Set (JamesReducedProduct X x₀)) :=
  monotone_nat_of_le_succ fun n => by
    rintro _ ⟨v, hv, rfl⟩
    exact mk_mem_image_univ_pi (mem_insert _ _) n.le_succ fun i =>
      insert_subset_insert (hA n.le_succ) (hv i (mem_univ i))

/-- If `X` is the union of an increasing sequence of sets `A n`, every reduced word has length at
most `n` and letters in `A n` for some `n`. -/
theorem iUnion_image_mk_univ_pi_insert {A : ℕ → Set X} (hA : Monotone A) (hAX : ⋃ n, A n = univ) :
    ⋃ n, (mk '' univ.pi fun _ : Fin n => insert x₀ (A n) : Set (JamesReducedProduct X x₀)) =
      univ := by
  refine eq_univ_of_forall fun w => ?_
  obtain ⟨m, v, rfl⟩ := exists_mk_eq w
  -- The finitely many letters of `v` lie in some `A N`.
  choose n hn using fun i => mem_iUnion.1 (hAX ▸ mem_univ (v i))
  obtain ⟨N, hN⟩ := (finite_range n).bddAbove
  exact mem_iUnion.2 ⟨_, mk_mem_image_univ_pi_insert_of_forall_mem hA fun i =>
    hA (hN (mem_range_self i)) (hn i)⟩

/-- Two words none of whose letters is the basepoint have the same reduced word only if they are
equal. -/
theorem mk_injOn {n : ℕ} :
    Set.InjOn (mk : (Fin n → X) → JamesReducedProduct X x₀) {v | ∀ i, v i ≠ x₀} := by
  intro v hv w hw h
  -- `v` and `w` are the coercions of the words `fun i => ⟨v i, hv i⟩` and `fun i => ⟨w i, hw i⟩`.
  have h' : FreeMonoid.ofList (List.ofFn fun i => (⟨v i, hv i⟩ : {x : X // x ≠ x₀})) =
      FreeMonoid.ofList (List.ofFn fun i => ⟨w i, hw i⟩) :=
    (freeMonoidEquiv_mk_coe fun i => ⟨v i, hv i⟩).symm.trans
      ((congrArg (freeMonoidEquiv X x₀) h).trans (freeMonoidEquiv_mk_coe fun i => ⟨w i, hw i⟩))
  have h'' := List.ofFn_inj.1 (FreeMonoid.ofList.inj h')
  exact funext fun i => congrArg Subtype.val (congrFun h'' i)

/-- A word has the empty reduced word exactly when all its letters are the basepoint. -/
@[simp]
theorem mk_eq_one_iff {n : ℕ} {v : Fin n → X} :
    (mk v : JamesReducedProduct X x₀) = 1 ↔ ∀ i, v i = x₀ := by
  classical
  rw [← length_eq_zero_iff, length_mk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Two words beginning with letters `x` and `y` have the same reduced word if and only if one of
these letters is the basepoint and deleting it leaves the same reduced word, or the two letters
agree and so do the reduced words of the rest. -/
theorem mk_cons_eq_mk_cons_iff {m n : ℕ} {x y : X} {u : Fin m → X} {v : Fin n → X} :
    (mk (Fin.cons x u) : JamesReducedProduct X x₀) = mk (Fin.cons y v) ↔
      x = x₀ ∧ (mk u : JamesReducedProduct X x₀) = mk (Fin.cons y v) ∨
        y = x₀ ∧ (mk (Fin.cons x u) : JamesReducedProduct X x₀) = mk v ∨
        x = y ∧ (mk u : JamesReducedProduct X x₀) = mk v := by
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hx : x = x₀
    · exact Or.inl ⟨hx, by simpa [hx] using h⟩
    by_cases hy : y = x₀
    · exact Or.inr (Or.inl ⟨hy, by simpa [hy] using h⟩)
    -- Both first letters are letters of the reduced words, whose lists of letters agree.
    rw [mk_cons, mk_cons, letter_of_ne hx, letter_of_ne hy] at h
    have h' := congrArg (fun w => FreeMonoid.toList (freeMonoidEquiv X x₀ w)) h
    simp only [map_mul, MulEquiv.apply_symm_apply, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.singleton_append, List.cons.injEq, Subtype.mk.injEq] at h'
    exact Or.inr (Or.inr ⟨h'.1, (freeMonoidEquiv X x₀).injective (FreeMonoid.ext h'.2)⟩)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp [mk_cons, h]

/-! ### The universal property among monoids -/

section Monoid

variable {M : Type w} [Monoid M]

/-- Monoid homomorphisms out of the James reduced product agreeing on the letters different from
the basepoint are equal. -/
theorem hom_ext {F : Type*} [FunLike F (JamesReducedProduct X x₀) M]
    [MonoidHomClass F (JamesReducedProduct X x₀) M] {f g : F}
    (h : ∀ x ≠ x₀, f (letter x) = g (letter x)) : f = g := by
  have h' (x : X) : f (letter x) = g (letter x) := by
    by_cases hx : x = x₀
    · simp [hx]
    · exact h x hx
  refine DFunLike.ext _ _ fun w => ?_
  obtain ⟨n, v, rfl⟩ := exists_mk_eq w
  simp [mk_def, map_list_prod, List.map_ofFn, Function.comp_def, h']

/-- The extensionality lemma `TauCeti.JamesReducedProduct.hom_ext` for monoid homomorphisms. -/
@[ext]
theorem monoidHom_ext {f g : JamesReducedProduct X x₀ →* M}
    (h : ∀ x ≠ x₀, f (letter x) = g (letter x)) : f = g :=
  hom_ext h

/-- The monoid homomorphism `J X →* M` sending a reduced word `x₁ ⋯ xₙ` to `g x₁ ⋯ g xₙ`, for a map
`g` sending the basepoint to `1`. It is the unique monoid homomorphism extending `g` along the
letters (`TauCeti.JamesReducedProduct.liftMonoidHom_letter`,
`TauCeti.JamesReducedProduct.liftMonoidHom_unique`). -/
def liftMonoidHom (g : X → M) (_hg : g x₀ = 1) : JamesReducedProduct X x₀ →* M :=
  (FreeMonoid.lift fun x : {x : X // x ≠ x₀} => g x).comp (freeMonoidEquiv X x₀).toMonoidHom

@[simp]
theorem liftMonoidHom_letter {g : X → M} (hg : g x₀ = 1) (x : X) :
    liftMonoidHom g hg (letter x : JamesReducedProduct X x₀) = g x := by
  by_cases hx : x = x₀
  · rw [hx, letter_basepoint, map_one, hg]
  · simp [liftMonoidHom, letter_of_ne hx, -freeMonoidEquiv_symm_of]

@[simp]
theorem liftMonoidHom_mk {g : X → M} (hg : g x₀ = 1) {n : ℕ} (v : Fin n → X) :
    liftMonoidHom g hg (mk v : JamesReducedProduct X x₀) = (List.ofFn fun i => g (v i)).prod := by
  simp [mk_def, map_list_prod, List.map_ofFn, Function.comp_def]

/-- The uniqueness half of the universal property: `liftMonoidHom g hg` is the only monoid
homomorphism out of `J X` extending `g` along the letters. -/
theorem liftMonoidHom_unique {g : X → M} (hg : g x₀ = 1) {f : JamesReducedProduct X x₀ →* M}
    (hf : ∀ x ≠ x₀, f (letter x) = g x) : f = liftMonoidHom g hg :=
  hom_ext fun x hx => by rw [hf x hx, liftMonoidHom_letter]

end Monoid

/-! ### The word-length filtration -/

variable (X x₀) in
/-- The `r`-th stage `J_r X` of the **word-length filtration** of the James reduced product: the
reduced words of length at most `r`. It is the image of `Xʳ`
(`TauCeti.JamesReducedProduct.range_mk`). -/
def filtration (r : ℕ) : Set (JamesReducedProduct X x₀) :=
  {w | length w ≤ r}

@[simp]
theorem mem_filtration_iff {r : ℕ} {w : JamesReducedProduct X x₀} :
    w ∈ filtration X x₀ r ↔ length w ≤ r :=
  Iff.rfl

/-- The `r`-th stage `J_r X` of the word-length filtration is the image of `Xʳ` under the
reduction of words. -/
theorem range_mk (r : ℕ) :
    range (mk : (Fin r → X) → JamesReducedProduct X x₀) = filtration X x₀ r := by
  ext w
  exact ⟨fun ⟨v, hv⟩ => hv ▸ length_mk_le v, fun h => exists_mk_eq_of_length_le h⟩

theorem mk_mem_filtration {r : ℕ} (v : Fin r → X) :
    (mk v : JamesReducedProduct X x₀) ∈ filtration X x₀ r :=
  length_mk_le v

theorem filtration_monotone : Monotone (filtration X x₀) :=
  fun _ _ hrs _ hw => le_trans hw hrs

@[simp]
theorem iUnion_filtration : ⋃ r, filtration X x₀ r = univ :=
  eq_univ_of_forall fun w => mem_iUnion.2 ⟨length w, mem_filtration_iff.2 le_rfl⟩

@[simp]
theorem filtration_zero : filtration X x₀ 0 = {1} := by
  ext w
  simp [mem_filtration_iff]

/-- The stage `J_0 X` consists of the empty word. -/
instance : Unique (filtration X x₀ 0) where
  default := ⟨1, by simp⟩
  uniq w := Subtype.ext (by simpa using w.property)

theorem filtration_one : filtration X x₀ 1 = range letter := by
  rw [← range_mk]
  ext w
  exact ⟨fun ⟨v, hv⟩ => ⟨v 0, by rw [← hv, mk_fin_one]⟩,
    fun ⟨x, hx⟩ => ⟨fun _ => x, by rw [mk_fin_one, hx]⟩⟩

theorem one_mem_filtration (r : ℕ) : (1 : JamesReducedProduct X x₀) ∈ filtration X x₀ r := by
  simp [mem_filtration_iff]

theorem letter_mem_filtration_one (x : X) :
    (letter x : JamesReducedProduct X x₀) ∈ filtration X x₀ 1 := by
  rw [filtration_one]
  exact mem_range_self x

/-- The word-length filtration is multiplicative: the product of a word of `J_r X` and a word of
`J_s X` lies in `J_(r + s) X`. -/
theorem mul_mem_filtration {r s : ℕ} {w w' : JamesReducedProduct X x₀}
    (hw : w ∈ filtration X x₀ r) (hw' : w' ∈ filtration X x₀ s) :
    w * w' ∈ filtration X x₀ (r + s) := by
  rw [mem_filtration_iff, length_mul]
  exact Nat.add_le_add hw hw'

/-- Left multiplication by a letter carries `J_r X` into `J_(r+1) X`. -/
theorem letter_mul_mem_filtration {r : ℕ} (x : X) {w : JamesReducedProduct X x₀}
    (hw : w ∈ filtration X x₀ r) : letter x * w ∈ filtration X x₀ (r + 1) :=
  add_comm 1 r ▸ mul_mem_filtration (letter_mem_filtration_one x) hw

/-- The product of a word of `J_(r + 1) X` and a letter stays in `J_(r + 1) X` exactly when the word
lies in `J_r X` or the letter is the basepoint. -/
theorem mul_letter_mem_filtration_iff {r : ℕ} {w : JamesReducedProduct X x₀} {x : X}
    (hw : w ∈ filtration X x₀ (r + 1)) :
    w * letter x ∈ filtration X x₀ (r + 1) ↔ w ∈ filtration X x₀ r ∨ x = x₀ := by
  by_cases hx : x = x₀
  · simpa [hx] using hw
  · simp [length_letter_of_ne hx, hx]

/-! ### The topology -/

section Topology

variable [TopologicalSpace X]

/-- The topology of the James reduced product: the final topology of the maps `k(Xⁿ) → J X`
sending a word to its reduced word, for all `n`, where `k(Xⁿ)` is the power `Xⁿ` with its
compactly generated topology. -/
instance instTopologicalSpace : TopologicalSpace (JamesReducedProduct X x₀) :=
  ⨆ n, .coinduced (mk : (Fin n → X) → JamesReducedProduct X x₀)
    (TopologicalSpace.compactlyGenerated.{u} (Fin n → X))

/-- A map out of the James reduced product is continuous if and only if, for every `n`, its
composite with the reduced words of every continuous family of words `S → Xⁿ` parametrized by a
compact Hausdorff space `S` is continuous. -/
theorem continuous_iff {Y : Type v} [TopologicalSpace Y] {f : JamesReducedProduct X x₀ → Y} :
    Continuous f ↔
      ∀ (n : ℕ) (S : CompHaus.{u}) (g : C(S, Fin n → X)), Continuous fun s => f (mk (g s)) := by
  refine continuous_iSup_dom.trans (forall_congr' fun n => ?_)
  rw [continuous_coinduced_dom, continuous_compactlyGenerated_iff]
  rfl

/-- A set of reduced words is open if and only if its preimage under the reduced words of every
continuous family of words `S → Xⁿ` over a compact Hausdorff space `S` is open. -/
theorem isOpen_iff {s : Set (JamesReducedProduct X x₀)} :
    IsOpen s ↔ ∀ (n : ℕ) (S : CompHaus.{u}) (g : C(S, Fin n → X)),
      IsOpen ((fun t => (mk (g t) : JamesReducedProduct X x₀)) ⁻¹' s) := by
  simp only [isOpen_iff_continuous_mem, continuous_iff]
  rfl

/-- A set of reduced words is closed if and only if its preimage under the reduced words of every
continuous family of words `S → Xⁿ` over a compact Hausdorff space `S` is closed. -/
theorem isClosed_iff {s : Set (JamesReducedProduct X x₀)} :
    IsClosed s ↔ ∀ (n : ℕ) (S : CompHaus.{u}) (g : C(S, Fin n → X)),
      IsClosed ((fun t => (mk (g t) : JamesReducedProduct X x₀)) ⁻¹' s) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

/-- The reduced words of a continuous family of words parametrized by a compactly generated space
depend continuously on the parameter. -/
@[fun_prop]
theorem continuous_mk {Z : Type v} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z] {n : ℕ}
    {g : Z → Fin n → X} (hg : Continuous g) :
    Continuous fun z => (mk (g z) : JamesReducedProduct X x₀) :=
  continuous_from_uCompactlyGeneratedSpace _ fun S h =>
    continuous_iff.1 continuous_id n S ⟨g ∘ h, hg.comp h.continuous⟩

/-- The James reduced product is compactly generated. -/
instance : UCompactlyGeneratedSpace.{u} (JamesReducedProduct X x₀) :=
  uCompactlyGeneratedSpace_of_isOpen fun _ hs => isOpen_iff.2 fun _ S g =>
    hs S ⟨_, continuous_mk g.continuous⟩

/-- The letters of a continuous family of points parametrized by a compactly generated space depend
continuously on the parameter. -/
@[fun_prop]
theorem continuous_letter {Z : Type v} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    {g : Z → X} (hg : Continuous g) :
    Continuous fun z => (letter (g z) : JamesReducedProduct X x₀) := by
  simpa only [mk_fin_one] using
    continuous_mk (x₀ := x₀) (g := fun z (_ : Fin 1) => g z) (by fun_prop)

/-- The letters `X → J X` of a compactly generated space form a topological embedding. -/
theorem isEmbedding_letter [CompactlyGeneratedSpace X] :
    IsEmbedding (letter : X → JamesReducedProduct X x₀) := by
  refine ⟨⟨le_antisymm (continuous_letter continuous_id).le_induced fun U hU => ?_⟩,
    letter_injective⟩
  rw [isOpen_induced_iff]
  by_cases h₀ : x₀ ∈ U
  · -- The reduced words all of whose letters lie in `U`.
    let V : Set (JamesReducedProduct X x₀) := {w | ∀ a ∈ (freeMonoidEquiv X x₀ w).toList, ↑a ∈ U}
    have hV {n : ℕ} (v : Fin n → X) : mk v ∈ V ↔ ∀ i, v i ∈ U := by
      simp only [V, mem_ofPred_eq, mem_toList_freeMonoidEquiv_mk]
      refine ⟨fun hv i => ?_, fun hv a ⟨i, hi⟩ => hi ▸ hv i⟩
      by_cases hi : v i = x₀
      · exact hi ▸ h₀
      · exact hv ⟨v i, hi⟩ ⟨i, rfl⟩
    refine ⟨V, isOpen_iff.2 fun n _ g => ?_, ext fun x => ?_⟩
    · have hpre : (fun t => (mk (g t) : JamesReducedProduct X x₀)) ⁻¹' V =
          g ⁻¹' ⋂ i, (fun v : Fin n → X => v i) ⁻¹' U := ext fun t => by simp [hV]
      rw [hpre]
      exact (isOpen_iInter_of_finite fun i => hU.preimage (continuous_apply i)).preimage
        g.continuous
    · rw [mem_preimage, ← mk_fin_one (x₀ := x₀) (fun _ => x), hV]
      exact ⟨fun hx => hx 0, fun hx _ => hx⟩
  · -- The reduced words some letter of which lies in `U`.
    let V : Set (JamesReducedProduct X x₀) := {w | ∃ a ∈ (freeMonoidEquiv X x₀ w).toList, ↑a ∈ U}
    have hV {n : ℕ} (v : Fin n → X) : mk v ∈ V ↔ ∃ i, v i ∈ U := by
      simp only [V, mem_ofPred_eq, mem_toList_freeMonoidEquiv_mk]
      exact ⟨fun ⟨_, ⟨i, hi⟩, ha⟩ => ⟨i, hi ▸ ha⟩,
        fun ⟨i, hi⟩ => ⟨⟨v i, fun h => h₀ (h ▸ hi)⟩, ⟨i, rfl⟩, hi⟩⟩
    refine ⟨V, isOpen_iff.2 fun n _ g => ?_, ext fun x => ?_⟩
    · have hpre : (fun t => (mk (g t) : JamesReducedProduct X x₀)) ⁻¹' V =
          g ⁻¹' ⋃ i, (fun v : Fin n → X => v i) ⁻¹' U := ext fun t => by simp [hV]
      rw [hpre]
      exact (isOpen_iUnion fun i => hU.preimage (continuous_apply i)).preimage g.continuous
    · rw [mem_preimage, ← mk_fin_one (x₀ := x₀) (fun _ => x), hV]
      exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0, hx⟩⟩

/-! ### Continuity of the multiplication -/

/-- The product `J X × K` of the James reduced product with a locally compact space `K` carries the
final topology of the maps `k(Xⁿ) × K → J X × K`: a map out of it is continuous if and only if, for
every `n`, its composite with the reduced words of every continuous family of words `S → Xⁿ`
parametrized by a compact Hausdorff space `S`, times the identity of `K`, is continuous. -/
theorem continuous_prod_iff {K : Type v} [TopologicalSpace K] [LocallyCompactSpace K]
    {T : Type w} [TopologicalSpace T] {f : JamesReducedProduct X x₀ × K → T} :
    Continuous f ↔ ∀ (n : ℕ) (S : CompHaus.{u}) (g : C(S, Fin n → X)),
      Continuous fun p : S × K => f (mk (g p.1), p.2) := by
  refine ⟨fun hf n S g => hf.comp (((continuous_mk g.continuous).comp continuous_fst).prodMk
    continuous_snd), fun h => ?_⟩
  -- Curry, as in `Topology.IsQuotientMap.continuous_lift_prod_left` for a single quotient map: `f`
  -- is continuous once `w ↦ f (w, ·)` is continuous into `C(K, T)`, which can be tested on the
  -- families of reduced words.
  have hslice (w : JamesReducedProduct X x₀) : Continuous fun k => f (w, k) := by
    obtain ⟨n, v, rfl⟩ := exists_mk_eq w
    exact (h n (CompHaus.of PUnit) (.const _ v)).comp (Continuous.prodMk_right PUnit.unit)
  refine ContinuousMap.continuous_uncurry_of_continuous
    ⟨fun w => ⟨fun k => f (w, k), hslice w⟩, continuous_iff.2 fun n S g => ?_⟩
  exact (ContinuousMap.curry ⟨_, h n S g⟩).continuous

/-- Left multiplication by a continuous family of reduced words over a compact Hausdorff space is
jointly continuous with the right factor. -/
private theorem continuous_mk_mul {S : CompHaus.{u}} {m : ℕ} (g : C(S, Fin m → X)) :
    Continuous fun p : JamesReducedProduct X x₀ × S => mk (g p.2) * p.1 := by
  refine continuous_prod_iff.2 fun n S' g' => ?_
  simp_rw [← mk_append]
  exact continuous_mk ((Fin.continuous_append m n).comp
    ((g.continuous.comp continuous_snd).prodMk (g'.continuous.comp continuous_fst)))

/-- Right multiplication by a continuous family of reduced words over a locally compact space is
jointly continuous with the left factor. -/
private theorem continuous_mul_right {K : Type v} [TopologicalSpace K] [LocallyCompactSpace K]
    {f : K → JamesReducedProduct X x₀} (hf : Continuous f) :
    Continuous fun p : JamesReducedProduct X x₀ × K => p.1 * f p.2 :=
  continuous_prod_iff.2 fun _ _ g =>
    (continuous_mk_mul g).comp ((hf.comp continuous_snd).prodMk continuous_fst)

/-- Left multiplication by a continuous family of letters over a locally compact space `K` is
jointly continuous with the right factor. The products of `K` with compact Hausdorff spaces are
required to be compactly generated, which holds for locally compact Hausdorff spaces of the same
universe and for the unit interval. -/
theorem continuous_letter_mul_prod {K : Type v} [TopologicalSpace K] [LocallyCompactSpace K]
    [∀ S : CompHaus.{u}, UCompactlyGeneratedSpace.{u} (S × K)] {g : K → X} (hg : Continuous g) :
    Continuous fun p : JamesReducedProduct X x₀ × K => letter (g p.2) * p.1 := by
  refine continuous_prod_iff.2 fun n S v => ?_
  simp only [← mk_cons]
  exact continuous_mk ((hg.comp continuous_snd).finCons (v.continuous.comp continuous_fst))

/-- The James reduced product is a monoid in compactly generated spaces: the multiplication
`k(J X × J X) → J X` is continuous on the compactly generated product. So the product of two
continuous families of reduced words over a compactly generated space, such as a simplex, is
continuous (`Continuous.mul_of_kContinuousMul`), with no assumption that `J X × J X` is compactly
generated. If it is, then `J X` is a topological monoid
(`TauCeti.KContinuousMul.continuousMul`). -/
instance : KContinuousMul (JamesReducedProduct X x₀) :=
  ⟨continuous_from_compactlyGenerated _ fun _ g =>
    (continuous_mul_right (continuous_snd.comp g.continuous)).comp
      ((continuous_fst.comp g.continuous).prodMk continuous_id)⟩

/-- Left and right translations by a reduced word are continuous. -/
instance : SeparatelyContinuousMul (JamesReducedProduct X x₀) where
  continuous_const_mul := continuous_const.mul_of_kContinuousMul continuous_id
  continuous_mul_const := continuous_id.mul_of_kContinuousMul continuous_const

/-- The words of length `n` whose reduced word lies in `J_r X` form a closed subset of the power
`Xⁿ` when the basepoint is closed. -/
private theorem isClosed_preimage_mk_filtration (h : IsClosed ({x₀} : Set X)) (r n : ℕ) :
    IsClosed (mk ⁻¹' filtration X x₀ r : Set (Fin n → X)) := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  simp only [mem_compl_iff, mem_preimage, mem_filtration_iff, length_mk, not_le] at hv
  -- The words different from the basepoint at each position where `v` is form a neighbourhood
  -- of `v`, on which the length of the reduced word is at least that of `v`.
  have hnhds : (⋂ i ∈ Finset.univ.filter fun i => v i ≠ x₀,
      (fun u : Fin n → X => u i) ⁻¹' {x₀}ᶜ) ∈ 𝓝 v :=
    (Filter.biInter_finset_mem _).2 fun i hi => (continuous_apply i).continuousAt.preimage_mem_nhds
      (h.isOpen_compl.mem_nhds (Finset.mem_filter.1 hi).2)
  refine Filter.mem_of_superset hnhds fun u hu => ?_
  simp only [mem_iInter, mem_preimage, mem_compl_iff, mem_singleton_iff] at hu
  simp only [mem_compl_iff, mem_preimage, mem_filtration_iff, length_mk, not_le]
  exact hv.trans_le (Finset.card_le_card fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hu i hi⟩)

/-- The stages of the word-length filtration are closed when the basepoint is closed. -/
theorem isClosed_filtration (h : IsClosed ({x₀} : Set X)) (r : ℕ) :
    IsClosed (filtration X x₀ r) :=
  isClosed_iff.2 fun n _ g => (isClosed_preimage_mk_filtration h r n).preimage g.continuous

/-- The letters `X → J X` of a compactly generated space with closed basepoint form a closed
embedding, onto the first stage `J₁ X` of the word-length filtration. -/
theorem isClosedEmbedding_letter [CompactlyGeneratedSpace X] (h : IsClosed ({x₀} : Set X)) :
    IsClosedEmbedding (letter : X → JamesReducedProduct X x₀) :=
  ⟨isEmbedding_letter, by rw [← filtration_one]; exact isClosed_filtration h 1⟩

/-- The stages of the word-length filtration are compact when `X` is compact Hausdorff. -/
theorem isCompact_filtration [CompactSpace X] [T2Space X] (r : ℕ) :
    IsCompact (filtration X x₀ r) := by
  rw [← range_mk]
  exact isCompact_range (continuous_mk continuous_id)

/-- The James reduced product of a `T₁` space is `T₁`. -/
instance [T1Space X] : T1Space (JamesReducedProduct X x₀) :=
  ⟨fun w => isClosed_iff.2 fun n _ g =>
    (finite_preimage_mk_singleton w n).isClosed.preimage g.continuous⟩

/-- The James reduced product of a path-connected space is path-connected. -/
instance [PathConnectedSpace X] : PathConnectedSpace (JamesReducedProduct X x₀) := by
  have hjoined (w : JamesReducedProduct X x₀) : Joined 1 w := by
    obtain ⟨n, v, rfl⟩ := exists_mk_eq w
    obtain ⟨γ⟩ := PathConnectedSpace.joined (fun _ : Fin n => x₀) v
    exact ⟨{ toFun t := mk (γ t)
             continuous_toFun := continuous_mk γ.continuous
             source' := by simp
             target' := by simp }⟩
  exact ⟨⟨1⟩, fun w w' => (hjoined w).symm.trans (hjoined w')⟩

/-! ### The universal property among topological monoids -/

section Lift

variable {M : Type w} [Monoid M] [TopologicalSpace M]

/-- The extensionality lemma `TauCeti.JamesReducedProduct.hom_ext` for continuous monoid
homomorphisms. -/
@[ext]
theorem continuousMonoidHom_ext {f g : JamesReducedProduct X x₀ →ₜ* M}
    (h : ∀ x ≠ x₀, f (letter x) = g (letter x)) : f = g :=
  hom_ext h

variable [ContinuousMul M]

/-- The **universal property** of the James reduced product: a continuous map `g : X → M` to a
topological monoid sending the basepoint to `1` extends to the continuous monoid homomorphism
`J X → M` sending a reduced word `x₁ ⋯ xₙ` to `g x₁ ⋯ g xₙ`. It is the only monoid homomorphism
extending `g` (`TauCeti.JamesReducedProduct.lift_unique`). -/
def lift (g : C(X, M)) (hg : g x₀ = 1) : JamesReducedProduct X x₀ →ₜ* M where
  toMonoidHom := liftMonoidHom g hg
  continuous_toFun := by
    refine continuous_iff.2 fun n S h => ?_
    simp only [MonoidHom.toOneHom_coe, OneHom.toFun_eq_coe, liftMonoidHom_mk, List.ofFn_eq_map]
    exact continuous_list_prod _ fun i _ =>
      g.continuous.comp ((continuous_apply i).comp h.continuous)

@[simp]
theorem lift_letter (g : C(X, M)) (hg : g x₀ = 1) (x : X) :
    lift g hg (letter x : JamesReducedProduct X x₀) = g x :=
  liftMonoidHom_letter hg x

@[simp]
theorem lift_mk (g : C(X, M)) (hg : g x₀ = 1) {n : ℕ} (v : Fin n → X) :
    lift g hg (mk v : JamesReducedProduct X x₀) = (List.ofFn fun i => g (v i)).prod :=
  liftMonoidHom_mk hg v

theorem toMonoidHom_lift (g : C(X, M)) (hg : g x₀ = 1) :
    (lift g hg).toMonoidHom = liftMonoidHom (x₀ := x₀) g hg :=
  (rfl)

/-- The uniqueness half of the universal property among topological monoids: `lift g hg` is the
only continuous monoid homomorphism out of `J X` extending `g` along the letters. -/
theorem lift_unique (g : C(X, M)) (hg : g x₀ = 1) {f : JamesReducedProduct X x₀ →ₜ* M}
    (hf : ∀ x ≠ x₀, f (letter x) = g x) : f = lift g hg :=
  hom_ext fun x hx => by rw [hf x hx, lift_letter]

end Lift

/-! ### Functoriality -/

section Map

-- The source and target live in one universe: `J` is a functor on the compactly generated spaces
-- of that universe, tested by the compact Hausdorff spaces of the same universe.
variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y} {Z : Type u} [TopologicalSpace Z] {z₀ : Z}

private theorem liftMonoidHom_letter_comp_mk (f : C(X, Y)) (hf : f x₀ = y₀) {n : ℕ}
    (v : Fin n → X) :
    liftMonoidHom (fun x => (letter (f x) : JamesReducedProduct Y y₀)) (by simp [hf])
      (mk v : JamesReducedProduct X x₀) = mk (f ∘ v) :=
  (liftMonoidHom_mk _ v).trans (mk_def _).symm

/-- The continuous monoid homomorphism `J f : J X → J Y` induced by a based continuous map
`f : X → Y`: it applies `f` to each letter. -/
def map (f : C(X, Y)) (hf : f x₀ = y₀) :
    JamesReducedProduct X x₀ →ₜ* JamesReducedProduct Y y₀ where
  toMonoidHom := liftMonoidHom (fun x => letter (f x)) (by simp [hf])
  continuous_toFun := by
    refine continuous_iff.2 fun n S h => ?_
    simp only [MonoidHom.toOneHom_coe, OneHom.toFun_eq_coe, liftMonoidHom_letter_comp_mk f hf]
    -- The composite is the reduced word of `f ∘ v`, by definition of `mk`.
    exact continuous_mk (continuous_pi fun i =>
      f.continuous.comp ((continuous_apply i).comp h.continuous))

@[simp]
theorem map_letter (f : C(X, Y)) (hf : f x₀ = y₀) (x : X) :
    map f hf (letter x : JamesReducedProduct X x₀) = letter (f x) :=
  liftMonoidHom_letter _ x

@[simp]
theorem map_mk (f : C(X, Y)) (hf : f x₀ = y₀) {n : ℕ} (v : Fin n → X) :
    map f hf (mk v : JamesReducedProduct X x₀) = mk (f ∘ v) :=
  liftMonoidHom_letter_comp_mk f hf v

@[simp]
theorem map_id :
    map (ContinuousMap.id X) (ContinuousMap.id_apply x₀) =
      ContinuousMonoidHom.id (JamesReducedProduct X x₀) :=
  hom_ext fun _ _ => map_letter _ _ _

theorem map_comp (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀) :
    map (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) =
      (map g hg).comp (map f hf : JamesReducedProduct X x₀ →ₜ* JamesReducedProduct Y y₀) :=
  hom_ext fun _ _ => by simp

/-- `TauCeti.JamesReducedProduct.map_comp` on a reduced word. -/
theorem map_map (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀)
    (w : JamesReducedProduct X x₀) :
    map g hg (map f hf w) = map (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) w :=
  (DFunLike.congr_fun (map_comp g hg f hf) w).symm

/-- The homomorphism induced by a constant map sends every word to the unit. -/
theorem map_eq_one_of_forall_eq (f : C(X, Y)) (hf : ∀ x, f x = y₀) (w : JamesReducedProduct X x₀) :
    map f (hf x₀) w = 1 := by
  induction w using induction_on with
  | one => exact map_one _
  | letter_mul x _ w ih => rw [map_mul, map_letter, hf, letter_basepoint, one_mul, ih]

/-- The homomorphisms induced by a continuous family of based maps `F k : X → Y`, parametrized by a
locally compact space `K`, are jointly continuous in the word and the parameter. As in
`TauCeti.JamesReducedProduct.continuous_letter_mul_prod`, the products of `K` with compact
Hausdorff spaces are required to be compactly generated. -/
theorem continuous_map_prod {K : Type v} [TopologicalSpace K] [LocallyCompactSpace K]
    [∀ S : CompHaus.{u}, UCompactlyGeneratedSpace.{u} (S × K)] {F : K → C(X, Y)}
    (hF : Continuous fun p : K × X => F p.1 p.2) (h₀ : ∀ k, F k x₀ = y₀) :
    Continuous fun p : JamesReducedProduct X x₀ × K => map (F p.2) (h₀ p.2) p.1 := by
  refine continuous_prod_iff.2 fun n S g => ?_
  simp only [map_mk]
  exact continuous_mk (continuous_pi fun i => hF.comp
    (continuous_snd.prodMk ((continuous_apply i).comp (g.continuous.comp continuous_fst))))

theorem length_map_le (f : C(X, Y)) (hf : f x₀ = y₀) (w : JamesReducedProduct X x₀) :
    length (map f hf w) ≤ length w := by
  classical
  obtain ⟨n, v, rfl⟩ := exists_mk_eq w
  rw [map_mk, length_mk, length_mk]
  refine Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h => ?_⟩
  exact (Finset.mem_filter.1 hi).2 (by rw [Function.comp_apply, h, hf])

/-- A based continuous map sending no point other than the basepoint to the basepoint preserves
the length of reduced words. -/
theorem length_map (f : C(X, Y)) (hf : f x₀ = y₀) (h : ∀ x, f x = y₀ → x = x₀)
    (w : JamesReducedProduct X x₀) : length (map f hf w) = length w := by
  classical
  obtain ⟨n, v, rfl⟩ := exists_mk_eq w
  rw [map_mk, length_mk, length_mk]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun hi hv => hi (by rw [hv, hf]), fun hi hv => hi (h _ hv)⟩

/-- The homomorphism `map f hf` is injective on the reduced words whose letters lie in a set `s`
containing the basepoint on which `f` is injective. -/
theorem injOn_map (f : C(X, Y)) (hf : f x₀ = y₀) {s : Set X} (hs : x₀ ∈ s) (h : InjOn f s) :
    InjOn (map f hf) {w | ∀ a ∈ (freeMonoidEquiv X x₀ w).toList, (a : X) ∈ s} := by
  have : Nonempty X := ⟨x₀⟩
  -- A left inverse of `map f hf` on these words, inverting `f` letter by letter on `s`.
  let ψ : JamesReducedProduct Y y₀ →* JamesReducedProduct X x₀ :=
    liftMonoidHom (fun y => letter (Function.invFunOn f s y))
      (by rw [← hf, h.leftInvOn_invFunOn hs, letter_basepoint])
  have hψ (w : JamesReducedProduct X x₀) (hw : ∀ a ∈ (freeMonoidEquiv X x₀ w).toList, ↑a ∈ s) :
      ψ (map f hf w) = w := by
    induction w using induction_on with
    | one => rw [map_one, map_one]
    | letter_mul x hx w ih =>
      rw [toList_freeMonoidEquiv_letter_mul hx, List.forall_mem_cons] at hw
      rw [map_mul, map_mul, map_letter, liftMonoidHom_letter, h.leftInvOn_invFunOn hw.1,
        ih hw.2]
  exact fun w hw w' hw' e => (hψ w hw).symm.trans ((congrArg ψ e).trans (hψ w' hw'))

/-- The homomorphism `map f hf` induced by a based continuous map preserves each stage `J_r` of
the word-length filtration. -/
theorem mapsTo_map_filtration (f : C(X, Y)) (hf : f x₀ = y₀) (r : ℕ) :
    MapsTo (map f hf) (filtration X x₀ r) (filtration Y y₀ r) :=
  fun w hw => (length_map_le f hf w).trans hw

/-- The restriction of the induced James map to the `r`-th stage of the word filtration. -/
def filtrationMap (f : C(X, Y)) (hf : f x₀ = y₀) (r : ℕ) :
    C(filtration X x₀ r, filtration Y y₀ r) :=
  ⟨(mapsTo_map_filtration f hf r).restrict _ _ _,
    (map f hf).continuous.restrict (mapsTo_map_filtration f hf r)⟩

@[simp]
theorem coe_filtrationMap (f : C(X, Y)) (hf : f x₀ = y₀) (r : ℕ) (w : filtration X x₀ r) :
    (filtrationMap f hf r w : JamesReducedProduct Y y₀) = map f hf w :=
  (rfl)

@[simp]
theorem filtrationMap_id (r : ℕ) :
    filtrationMap (ContinuousMap.id X) (ContinuousMap.id_apply x₀) r =
      ContinuousMap.id (filtration X x₀ r) := by
  ext w
  simp

theorem filtrationMap_comp (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀)
    (r : ℕ) :
    filtrationMap (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) r =
      (filtrationMap g hg r).comp (filtrationMap f hf r) := by
  ext w
  simp [map_comp g hg f hf]

end Map

end Topology

end JamesReducedProduct

end TauCeti
