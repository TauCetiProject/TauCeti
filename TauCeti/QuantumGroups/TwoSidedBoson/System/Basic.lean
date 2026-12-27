/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.QuantumGroups.TwoSidedBoson.Decomposition
import TauCeti.RingTheory.Ideal.Operations.LinearMap

/-!
# Boson operators for several indices, and the lattice spanned by words

A `TauCeti.BosonSystem` consists of a graded vector space `V` with a `TauCeti.TwoSidedBoson` for
every index `i`, Kashiwara's lowering and raising operators `Fᵢ`, `Eᵢ` for the strings of the left
action and `Fᵢ'`, `Eᵢ'` for those of the right action, and a vector `u` of degree zero. For `i ≠ j`
it is assumed that `Fᵢ` commutes with `Fⱼ'`, `Eᵢ` with `Fⱼ'`, and `Eᵢ'` with `Fⱼ`. It is also
assumed that the scaling operators act on the part of degree `β` through a weight, that `r - l S` is
locally nilpotent on the kernel of the removal operator of the other side, for both sides, and that
the `(βᵢ + 1)`-st powers of the two removal operators at `i` are zero on the part of degree `β`.

The names lowering and raising refer to the weight, as for the negative half of a quantum group: the
lowering operator `Fᵢ` adds the unit vector of `i` to the degree.

For a ring `A` that acts on `V`, the `A`-span of the words `F_(i₁) ⋯ F_(iₙ) u` of content `β` is
`TauCeti.BosonSystem.lattice`. If `A` is local, the vectors congruent to such a word modulo the
maximal ideal form `TauCeti.BosonSystem.classes`. The intended example is Lusztig's half algebra
with `u = 1`, where these are the homogeneous parts of Kashiwara's `L(∞)` and of the preimage of
`B(∞)` in it.

## Main definitions

* `TauCeti.BosonSystem`, `TauCeti.BosonSystem.flip`: the structure, and the exchange of its sides.
* `TauCeti.BosonSystem.IsWord`: the words in the lowering operators, with their content.
* `TauCeti.BosonSystem.lattice`, `TauCeti.BosonSystem.classes`: the lattice spanned by the words of
  given content, and the vectors congruent to one of them.

## Main results

* `TauCeti.BosonSystem.param_ne_zero`: the parameters are not zero if there is a nonzero homogeneous
  vector.
* `TauCeti.BosonSystem.finite_setOf_isWord`, `TauCeti.BosonSystem.lattice_fg`: there are finitely
  many words of given content, so the lattices are finitely generated.
* `TauCeti.BosonSystem.iSup_lattice`: the sum of the lattices is spanned by all words.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §§3-4.
-/

public section

noncomputable section

namespace TauCeti

open Finsupp _root_.IsLocalRing

/-- A graded vector space with a two-sided boson action for every index `i`, together with
Kashiwara's lowering and raising operators `Fᵢ`, `Eᵢ` for the left strings and `Fᵢ'`, `Eᵢ'` for the
right strings, and a vector `u` of degree zero. For `i ≠ j` the operators `Fᵢ` and `Eᵢ` commute with
`Fⱼ'`, and `Eᵢ'` with `Fⱼ`. On both sides `r - l S` is locally nilpotent on the kernel of the
removal operator, the scaling operators act through a weight, and the removal operators at `i` are
nilpotent of order `βᵢ + 1` on degree `β`. The intended example is Lusztig's half algebra with
`u = 1`. -/
structure BosonSystem (I K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The parameter of the index `i`. -/
  param : I → K
  /-- The two-sided action at the index `i`. -/
  boson (i : I) : TwoSidedBoson (param i) V
  /-- The lowering operators `Fᵢ` for the left strings. -/
  F : I → Module.End K V
  /-- The raising operators `Eᵢ` for the left strings. -/
  E : I → Module.End K V
  /-- The lowering operators `Fᵢ'` for the right strings. -/
  flipF : I → Module.End K V
  /-- The raising operators `Eᵢ'` for the right strings. -/
  flipE : I → Module.End K V
  /-- The homogeneous parts. -/
  piece : (I →₀ ℕ) → Submodule K V
  /-- The weight of the degree `β` at the index `i`. -/
  wt : I → (I →₀ ℕ) → ℤ
  /-- The vector of degree zero. -/
  u : V
  /-- `Fᵢ` and `Eᵢ` are Kashiwara's operators for the left strings. -/
  isStringOperators (i : I) : (boson i).IsStringOperators (F i) (E i)
  /-- `Fᵢ'` and `Eᵢ'` are Kashiwara's operators for the right strings. -/
  flip_isStringOperators (i : I) : (boson i).flip.IsStringOperators (flipF i) (flipE i)
  /-- `r - l S` is locally nilpotent on the kernel of the left removal operator. -/
  isAdLocallyNilpotentOnKer (i : I) : (boson i).IsAdLocallyNilpotentOnKer
  /-- `l - r S` is locally nilpotent on the kernel of the right removal operator. -/
  flip_isAdLocallyNilpotentOnKer (i : I) : (boson i).flip.IsAdLocallyNilpotentOnKer
  /-- `Fᵢ Fⱼ' = Fⱼ' Fᵢ` for `i ≠ j`. -/
  F_flipF {i j : I} (h : i ≠ j) (x : V) : F i (flipF j x) = flipF j (F i x)
  /-- `Eᵢ Fⱼ' = Fⱼ' Eᵢ` for `i ≠ j`. -/
  E_flipF {i j : I} (h : i ≠ j) (x : V) : E i (flipF j x) = flipF j (E i x)
  /-- `Eᵢ' Fⱼ = Fⱼ Eᵢ'` for `i ≠ j`. -/
  flipE_F {i j : I} (h : i ≠ j) (x : V) : flipE i (F j x) = F j (flipE i x)
  /-- `Fᵢ` adds the unit vector of `i` to the degree. -/
  F_mem_piece {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) : F i x ∈ piece (β + single i 1)
  /-- `Fᵢ'` adds the unit vector of `i` to the degree. -/
  flipF_mem_piece {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) :
    flipF i x ∈ piece (β + single i 1)
  /-- The scaling operators act through the weight of the degree. -/
  scale_eq {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) :
    (boson i).scale x = param i ^ wt i β • x
  /-- The right removal operator at `i` is nilpotent of order `βᵢ + 1` on degree `β`. -/
  removeRight_pow {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) :
    ((boson i).removeRight ^ (β i + 1)) x = 0
  /-- The left removal operator at `i` is nilpotent of order `βᵢ + 1` on degree `β`. -/
  removeLeft_pow {i : I} {β : I →₀ ℕ} {x : V} (hx : x ∈ piece β) :
    ((boson i).removeLeft ^ (β i + 1)) x = 0
  /-- The degree zero has weight zero. -/
  wt_zero (i : I) : wt i 0 = 0
  /-- Adding the unit vector of `i` to the degree subtracts `2` from the weight at `i`. -/
  wt_add_single (i : I) (β : I →₀ ℕ) : wt i (β + single i 1) = wt i β - 2
  /-- The vector `u` has degree zero. -/
  u_mem_piece : u ∈ piece 0

namespace BosonSystem

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : BosonSystem I K V)

/-- The same operators with the two sides exchanged. -/
@[expose, simps]
def flip : BosonSystem I K V where
  param := S.param
  boson i := (S.boson i).flip
  F := S.flipF
  E := S.flipE
  flipF := S.F
  flipE := S.E
  piece := S.piece
  wt := S.wt
  u := S.u
  isStringOperators := S.flip_isStringOperators
  flip_isStringOperators i := by
    simpa only [TwoSidedBoson.flip_flip] using S.isStringOperators i
  isAdLocallyNilpotentOnKer := S.flip_isAdLocallyNilpotentOnKer
  flip_isAdLocallyNilpotentOnKer i := by
    simpa only [TwoSidedBoson.flip_flip] using S.isAdLocallyNilpotentOnKer i
  F_flipF h x := (S.F_flipF h.symm x).symm
  E_flipF := S.flipE_F
  flipE_F := S.E_flipF
  F_mem_piece := S.flipF_mem_piece
  flipF_mem_piece := S.F_mem_piece
  scale_eq hx := by simpa only [TwoSidedBoson.flip_scale] using S.scale_eq hx
  removeRight_pow hx := by
    simpa only [TwoSidedBoson.flip_removeRight] using S.removeLeft_pow hx
  removeLeft_pow hx := by
    simpa only [TwoSidedBoson.flip_removeLeft] using S.removeRight_pow hx
  wt_zero := S.wt_zero
  wt_add_single := S.wt_add_single
  u_mem_piece := S.u_mem_piece

@[simp] theorem flip_flip : S.flip.flip = S := by
  cases S
  simp only [flip, TwoSidedBoson.flip_flip]

/-- The primitive vectors of `S` and of `S.flip` are the same. -/
theorem isPrimitive_flip_boson_iff {i : I} {m : ℤ} {c : V} :
    (S.flip.boson i).IsPrimitive m c ↔ (S.boson i).IsPrimitive m c :=
  ⟨fun h => (TwoSidedBoson.flip_flip (S.boson i)) ▸ h.flip, fun h => h.flip⟩

/-- The strings of the actions of `S.flip` are those of the exchanged actions of `S`. -/
theorem stringVec_flip_boson (i : I) (c : V) (n s : ℕ) :
    (S.flip.boson i).stringVec c n s = (S.boson i).flip.stringVec c n s := rfl

variable {S}

/-- Adding `n` times the unit vector of `i` to the degree subtracts `2 n` from the weight at
`i`. -/
theorem wt_add_single_nat (i : I) (β : I →₀ ℕ) (n : ℕ) :
    S.wt i (β + single i n) = S.wt i β - 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [single_add, ← add_assoc, S.wt_add_single, ih]
    push_cast
    ring

/-- The vector `u` is primitive of weight zero at every index. -/
theorem isPrimitive_u (i : I) : (S.boson i).IsPrimitive 0 S.u where
  removeLeft_eq_zero := by simpa using S.removeLeft_pow (i := i) S.u_mem_piece
  removeRight_eq_zero := by simpa using S.removeRight_pow (i := i) S.u_mem_piece
  scale_eq := by simpa only [S.wt_zero] using S.scale_eq (i := i) S.u_mem_piece

/-- `Eᵢ` is zero on the parts whose degree does not contain `i`. -/
theorem E_eq_zero_of_apply_eq_zero {i : I} {β : I →₀ ℕ} (hβ : β i = 0) {x : V}
    (hx : x ∈ S.piece β) : S.E i x = 0 :=
  (S.isStringOperators i).E_eq_zero x (by simpa [hβ] using S.removeLeft_pow (i := i) hx)

/-- **The parameters are not zero** if there is a nonzero homogeneous vector: for the parameter `0`
the divided power `l^(1)` is zero, so the axioms for `Fᵢ` and `Eᵢ` make `Lᵢ` injective, and `Lᵢ` is
nilpotent on homogeneous vectors. -/
theorem param_ne_zero {β : I →₀ ℕ} {x : V} (hx : x ∈ S.piece β) (hx0 : x ≠ 0) (i : I) :
    S.param i ≠ 0 := by
  intro h
  have hq : quantumInteger (S.param i) 1 = 0 := by simp [quantumInteger_def, h]
  have hL (y : V) (hy : (S.boson i).removeLeft y = 0) : y = 0 := by
    have h1 := (S.isStringOperators i).E_dividedLeft_succ 0 y hy
    rw [TwoSidedBoson.dividedLeft_succ, Nat.cast_zero, zero_add, hq] at h1
    simpa using h1.symm
  have hinj : Function.Injective (S.boson i).removeLeft :=
    (injective_iff_map_eq_zero _).2 hL
  refine hx0 ((hinj.iterate (β i + 1)) ?_)
  rw [← pow_apply_eq_iterate, ← pow_apply_eq_iterate, S.removeLeft_pow hx, map_zero]

/-! ### Words -/

variable (S) in
/-- `S.IsWord β x`: the vector `x` is obtained from `u` by lowering operators on the left whose
indices have content `β`. -/
inductive IsWord : (I →₀ ℕ) → V → Prop
  /-- The empty word is `u`. -/
  | nil : IsWord 0 S.u
  /-- A word is extended on the left by an operator `Fᵢ`. -/
  | cons (i : I) {β : I →₀ ℕ} {x : V} : IsWord β x → IsWord (β + single i 1) (S.F i x)

/-- A word is `u`, or it is `Fᵢ y` for a word `y`. -/
theorem isWord_iff_eq_or_exists {β : I →₀ ℕ} {x : V} : S.IsWord β x ↔
    β = 0 ∧ x = S.u ∨ ∃ i γ y, β = γ + single i 1 ∧ S.IsWord γ y ∧ x = S.F i y := by
  constructor
  · rintro (_ | ⟨i, h⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨i, _, _, rfl, h, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨i, γ, y, rfl, h, rfl⟩)
    exacts [.nil, h.cons i]

/-- The words are the vectors `F_(i₁) ⋯ F_(iₙ) u`, and the content of such a word is the number of
occurrences of each index. -/
theorem isWord_iff_exists_list {β : I →₀ ℕ} {x : V} : S.IsWord β x ↔
    ∃ w : List I, (w.map fun i => single i 1).sum = β ∧ (w.map S.F).prod S.u = x := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons i _ ih =>
      obtain ⟨w, rfl, rfl⟩ := ih
      exact ⟨i :: w, by simp [add_comm], by simp⟩
  · rintro ⟨w, rfl, rfl⟩
    induction w with
    | nil => simpa using IsWord.nil
    | cons i w ih => simpa [add_comm] using ih.cons i

/-- A word of content `β` has degree `β`. -/
theorem IsWord.mem_piece {β : I →₀ ℕ} {x : V} (h : S.IsWord β x) : x ∈ S.piece β := by
  induction h with
  | nil => exact S.u_mem_piece
  | cons i _ ih => exact S.F_mem_piece ih

/-- The only word of content zero is `u`. -/
@[simp] theorem isWord_zero {x : V} : S.IsWord 0 x ↔ x = S.u := by
  refine ⟨fun h => ?_, fun h => h ▸ .nil⟩
  rcases isWord_iff_eq_or_exists.1 h with ⟨-, h⟩ | ⟨i, γ, y, h, -⟩
  · exact h
  · simpa using DFunLike.congr_fun h i

/-- There is a word of every content. -/
theorem exists_isWord (β : I →₀ ℕ) : ∃ x, S.IsWord β x := by
  induction β using Finsupp.induction_linear with
  | zero => exact ⟨S.u, .nil⟩
  | add β γ hβ hγ =>
    obtain ⟨_, h⟩ := hβ
    obtain ⟨_, h'⟩ := hγ
    obtain ⟨w, rfl, -⟩ := isWord_iff_exists_list.1 h
    obtain ⟨w', rfl, -⟩ := isWord_iff_exists_list.1 h'
    exact ⟨_, isWord_iff_exists_list.2 ⟨w ++ w', by simp, rfl⟩⟩
  | single i n =>
    exact ⟨_, isWord_iff_exists_list.2 ⟨List.replicate n i, by simp, rfl⟩⟩

/-- There are finitely many words of given content. -/
theorem finite_setOf_isWord (β : I →₀ ℕ) : {x | S.IsWord β x}.Finite := by
  obtain ⟨n, hn⟩ : ∃ n, β.degree = n := ⟨_, rfl⟩
  induction n generalizing β with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff β).1 hn
    simp
  | succ n ih =>
    refine (β.support.finite_toSet.biUnion
      (t := fun i => S.F i '' {x | S.IsWord (β - single i 1) x}) fun i hi =>
        (ih _ ?_).image _).subset fun x hx => ?_
    · have h1 : β - single i 1 + single i 1 = β :=
        Finsupp.sub_add_single_one_cancel (by simpa using hi)
      rw [← h1, map_add, Finsupp.degree_single] at hn
      omega
    · rcases isWord_iff_eq_or_exists.1 hx with ⟨rfl, -⟩ | ⟨i, γ, y, rfl, hy, rfl⟩
      · simp at hn
      · exact Set.mem_biUnion (x := i) (by simp) ⟨y, by simpa using hy, rfl⟩

/-! ### The lattices -/

section Lattice

variable (S) (A : Type*) [Semiring A] [Module A V]

/-- The `A`-span of the words of content `β`. -/
def lattice (β : I →₀ ℕ) : Submodule A V := Submodule.span A {x | S.IsWord β x}

/-- The lattice of degree `β` as a span. -/
theorem lattice_def (β : I →₀ ℕ) : S.lattice A β = Submodule.span A {x | S.IsWord β x} := (rfl)

variable {S A}

/-- A submodule contains the lattice of degree `β` exactly when it contains the words of content
`β`. -/
theorem lattice_le_iff {β : I →₀ ℕ} {N : Submodule A V} :
    S.lattice A β ≤ N ↔ ∀ x, S.IsWord β x → x ∈ N := Submodule.span_le

/-- The lattices are finitely generated. -/
theorem lattice_fg (β : I →₀ ℕ) : (S.lattice A β).FG := Submodule.fg_span (finite_setOf_isWord β)

/-- The words are in the lattices. -/
theorem IsWord.mem_lattice {β : I →₀ ℕ} {x : V} (h : S.IsWord β x) : x ∈ S.lattice A β :=
  Submodule.subset_span h

/-- The lattice of degree zero is spanned by `u`. -/
theorem lattice_zero : S.lattice A 0 = Submodule.span A {S.u} := by
  simp only [lattice_def, isWord_zero, Set.ofPred_eq_eq_singleton]

/-- If `u = 0`, then all lattices are zero. -/
theorem lattice_eq_bot (hu : S.u = 0) (β : I →₀ ℕ) : S.lattice A β = ⊥ := by
  refine eq_bot_iff.2 (lattice_le_iff.2 fun x hx => ?_)
  obtain ⟨w, -, rfl⟩ := isWord_iff_exists_list.1 hx
  rw [hu, map_zero]
  exact zero_mem _

/-- The sum of the lattices of all degrees is spanned by all words `F_(i₁) ⋯ F_(iₙ) u`. -/
theorem iSup_lattice : ⨆ β, S.lattice A β =
    Submodule.span A (Set.range fun w : List I => (w.map S.F).prod S.u) := by
  simp only [lattice_def, ← Submodule.span_iUnion, isWord_iff_exists_list]
  congr 1
  ext x
  simp

/-- The vectors of the lattice of degree `β` have degree `β`. -/
theorem mem_piece_of_mem_lattice [SMul A K] [IsScalarTower A K V] {β : I →₀ ℕ} {x : V}
    (h : x ∈ S.lattice A β) : x ∈ S.piece β :=
  (Submodule.restrictScalars_mem A _ _).1
    (lattice_le_iff.2 (fun _ hy => (Submodule.restrictScalars_mem A _ _).2 hy.mem_piece) h)

variable [LinearMap.CompatibleSMul V V A K]

/-- `Fᵢ` maps the lattice of degree `β` into that of degree `β + αᵢ`. -/
theorem F_mem_lattice {β : I →₀ ℕ} {x : V} (i : I) (h : x ∈ S.lattice A β) :
    S.F i x ∈ S.lattice A (β + single i 1) := by
  have hle : S.lattice A β ≤ (S.lattice A (β + single i 1)).comap ((S.F i).restrictScalars A) :=
    lattice_le_iff.2 fun y hy => by
      rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
      exact (hy.cons i).mem_lattice
  simpa only [Submodule.mem_comap, LinearMap.restrictScalars_apply] using hle h

/-- `Fᵢ` preserves congruences modulo an ideal multiple of the lattices. -/
theorem F_mem_smul_lattice {I' : Ideal A} {β : I →₀ ℕ} {x : V} (i : I)
    (h : x ∈ I' • S.lattice A β) : S.F i x ∈ I' • S.lattice A (β + single i 1) :=
  Submodule.map_mem_smul (fun _ => F_mem_lattice i) h

/-- `Fᵢ'` maps the lattice of the words in the operators on the right of degree `β` into that of
degree `β + αᵢ`. -/
theorem flipF_mem_lattice_flip {β : I →₀ ℕ} {x : V} (i : I) (h : x ∈ S.flip.lattice A β) :
    S.flipF i x ∈ S.flip.lattice A (β + single i 1) := by
  simpa only [flip_F] using F_mem_lattice i h

end Lattice

/-! ### The classes of the words -/

section Classes

variable (S) (A : Type*) [CommSemiring A] [IsLocalRing A] [Module A V]

/-- The vectors congruent to a word of content `β` modulo the maximal ideal. -/
def classes (β : I →₀ ℕ) : Set V :=
  {x | ∃ w, S.IsWord β w ∧ x - w ∈ maximalIdeal A • S.lattice A β}

variable {S A}

/-- Membership in `S.classes A β`. -/
theorem mem_classes {β : I →₀ ℕ} {x : V} : x ∈ S.classes A β ↔
    ∃ w, S.IsWord β w ∧ x - w ∈ maximalIdeal A • S.lattice A β := Iff.rfl

/-- A word is a member of its class. -/
theorem IsWord.mem_classes {β : I →₀ ℕ} {x : V} (h : S.IsWord β x) : x ∈ S.classes A β :=
  BosonSystem.mem_classes.2 ⟨x, h, by simp⟩

/-- The members of the classes are in the lattices. -/
theorem mem_lattice_of_mem_classes {β : I →₀ ℕ} {x : V} (h : x ∈ S.classes A β) :
    x ∈ S.lattice A β := by
  obtain ⟨w, hw, h⟩ := mem_classes.1 h
  simpa using add_mem (Submodule.smul_le_right h) hw.mem_lattice

/-- A vector congruent to a member of `S.classes A β` is a member. -/
theorem mem_classes_of_sub_mem {β : I →₀ ℕ} {x y : V} (h : x ∈ S.classes A β)
    (hxy : y - x ∈ maximalIdeal A • S.lattice A β) : y ∈ S.classes A β := by
  obtain ⟨w, hw, h⟩ := mem_classes.1 h
  exact mem_classes.2 ⟨w, hw, by simpa using add_mem hxy h⟩

/-- A vector in a class of positive degree is congruent to the image of a word under a lowering
operator. -/
theorem exists_sub_F_mem_of_mem_classes {β : I →₀ ℕ} {x : V} (hβ : β ≠ 0)
    (h : x ∈ S.classes A β) : ∃ i γ y, β = γ + single i 1 ∧ S.IsWord γ y ∧
      x - S.F i y ∈ maximalIdeal A • S.lattice A β := by
  obtain ⟨w, hw, h⟩ := mem_classes.1 h
  rcases isWord_iff_eq_or_exists.1 hw with ⟨h0, -⟩ | ⟨i, γ, y, h1, hy, rfl⟩
  · exact absurd h0 hβ
  · exact ⟨i, γ, y, h1, hy, h⟩

/-- `Fᵢ` maps the classes of degree `β` into those of degree `β + αᵢ`. -/
theorem F_mem_classes [LinearMap.CompatibleSMul V V A K] {β : I →₀ ℕ} {x : V} (i : I)
    (h : x ∈ S.classes A β) : S.F i x ∈ S.classes A (β + single i 1) := by
  obtain ⟨w, hw, h⟩ := mem_classes.1 h
  exact mem_classes.2 ⟨_, hw.cons i, by simpa using F_mem_smul_lattice i h⟩

/-- `Fᵢ'` maps the classes of the words in the operators on the right of degree `β` into those of
degree `β + αᵢ`. -/
theorem flipF_mem_classes_flip [LinearMap.CompatibleSMul V V A K] {β : I →₀ ℕ} {x : V} (i : I)
    (h : x ∈ S.flip.classes A β) : S.flipF i x ∈ S.flip.classes A (β + single i 1) := by
  simpa only [flip_F] using F_mem_classes i h

end Classes

end BosonSystem

end TauCeti
