/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.TwoSidedBoson.Decomposition
public import TauCeti.RepresentationTheory.Crystal.Basis.Content
import TauCeti.Algebra.Module.Submodule.RestrictScalars

/-!
# Boson operators for several indices, and the lattice spanned by words

A `TauCeti.BosonSystem` consists of a graded vector space `V` with a `TauCeti.TwoSidedBoson` for
every index `i`, Kashiwara's lowering and raising operators `Fᵢ`, `Eᵢ` for the strings of the left
action and `Fᵢ'`, `Eᵢ'` for those of the right action, and a vector `u` of degree zero. For `i ≠ j`
it is assumed that `Fᵢ` commutes with `Fⱼ'`, `Eᵢ` with `Fⱼ'`, and `Eᵢ'` with `Fⱼ`. It is also
assumed that the scaling operators act on the part of degree `β` through a weight that is additive
in `β`, that `r - l S` is locally nilpotent on the kernel of the left removal operator, and
`l - r S` on the kernel of the right one, and that the `(βᵢ + 1)`-st powers of the two removal
operators at `i` are zero on the part of degree `β`.

The names lowering and raising refer to the weight, as for the negative half of a quantum group: the
lowering operator `Fᵢ` adds the unit vector of `i` to the degree.

For a ring `A` that acts on `V`, the lattice `TauCeti.BosonSystem.lattice` of degree `β` is the
`A`-span of the words `F_(i₁) ⋯ F_(iₙ) u` of content `β`. If `A` is local, the vectors congruent to
such a word modulo the maximal ideal form `TauCeti.BosonSystem.classes`. These are the cases of
`TauCeti.contentWordLattice` and `TauCeti.contentWordClasses` for the operators `Fᵢ` and the vector
`u`. The intended example is Lusztig's half algebra with `u = 1`, where they are the homogeneous
parts of Kashiwara's `L(∞)` and of the preimage of `B(∞)` in it.

## Main definitions

* `TauCeti.BosonSystem`, `TauCeti.BosonSystem.flip`: the structure, and the exchange of its sides.
* `TauCeti.BosonSystem.IsWord`: the words in the lowering operators, with their content.
* `TauCeti.BosonSystem.lattice`, `TauCeti.BosonSystem.classes`: the lattice spanned by the words of
  given content, and the vectors congruent to one of them.
* `TauCeti.BosonSystem.ClassIndex`, `TauCeti.BosonSystem.classRep`: for a commutative local ring,
  the classes of the words of given content modulo the maximal ideal, and the family of the words
  chosen in them, indexed by the classes of all degrees. These are the cases of
  `TauCeti.ContentWordClassIndex` and `TauCeti.contentWordClassRep` for `Fᵢ` and `u`.

## Main results

* `TauCeti.BosonSystem.isGenericQuantumParameter`: if `V` is not zero, then no parameter is zero or
  a root of unity.
* `TauCeti.BosonSystem.E_F_eq_self`, `TauCeti.BosonSystem.flipE_flipF_eq_self`: `Eᵢ Fᵢ = 1` and
  `Eᵢ' Fᵢ' = 1` on `V`.
* `TauCeti.BosonSystem.exists_isPrimitive_of_apply_eq_zero`: the vectors of a degree that does not
  contain `i` are primitive at `i`, of weight `m ≥ 0`.
* `TauCeti.BosonSystem.iSupIndep_span_isWord`: the spans of the words of different content are
  independent.
* `TauCeti.BosonSystem.mem_smul_wordLattice_iff`: a vector of degree `β` is in an ideal multiple of
  the lattice of all words if and only if it is in that of the lattice of degree `β`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §§3-4, for the crystal lattice of the half algebra and `B(∞)`.
* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke
  Math. J. 71 (1993), for using the operators of both sides together.
-/

public section

noncomputable section

namespace TauCeti

open Finsupp TwoSidedBoson

/-- A graded vector space with a two-sided boson action for every index `i`, together with
Kashiwara's lowering and raising operators `Fᵢ`, `Eᵢ` for the left strings and `Fᵢ'`, `Eᵢ'` for the
right strings, and a vector `u` of degree zero. For `i ≠ j` the operators `Fᵢ` and `Eᵢ` commute with
`Fⱼ'`, and `Eᵢ'` with `Fⱼ`. The operator `r - l S` is locally nilpotent on the kernel of the left
removal operator, and `l - r S` on the kernel of the right one. The scaling operators act through a
weight, and the removal operators at `i` are nilpotent of order `βᵢ + 1` on degree `β`. The intended
example is Lusztig's half algebra with `u = 1`. -/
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
  wt : I → (I →₀ ℕ) →+ ℤ
  /-- The vector of degree zero. -/
  u : V
  /-- The homogeneous parts are independent. -/
  iSupIndep_piece : iSupIndep piece
  /-- The homogeneous parts span `V`. -/
  iSup_piece : ⨆ β, piece β = ⊤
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
  /-- The unit vector of `i` has weight `-2` at `i`. -/
  wt_single_one_self (i : I) : wt i (single i 1) = -2
  /-- The vector `u` has degree zero. -/
  u_mem_piece : u ∈ piece 0

namespace BosonSystem

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : BosonSystem I K V)

/-- The same operators with the two sides exchanged. -/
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
  iSupIndep_piece := S.iSupIndep_piece
  iSup_piece := S.iSup_piece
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
  wt_single_one_self := S.wt_single_one_self
  u_mem_piece := S.u_mem_piece

@[simp] theorem flip_param (i : I) : S.flip.param i = S.param i := (rfl)

@[simp] theorem flip_boson_mulLeft (i : I) :
    (S.flip.boson i).mulLeft = (S.boson i).mulRight := (S.boson i).flip_mulLeft

@[simp] theorem flip_boson_mulRight (i : I) :
    (S.flip.boson i).mulRight = (S.boson i).mulLeft := (S.boson i).flip_mulRight

@[simp] theorem flip_boson_removeLeft (i : I) :
    (S.flip.boson i).removeLeft = (S.boson i).removeRight := (S.boson i).flip_removeLeft

@[simp] theorem flip_boson_removeRight (i : I) :
    (S.flip.boson i).removeRight = (S.boson i).removeLeft := (S.boson i).flip_removeRight

@[simp] theorem flip_boson_scale (i : I) :
    (S.flip.boson i).scale = (S.boson i).scale := (S.boson i).flip_scale

-- The next three proofs unfold `BosonSystem.flip`: its action at `i` is `(S.boson i).flip`.
/-- Exchanging the sides does not change the primitive vectors. -/
@[simp] theorem isPrimitive_flip_boson_iff {i : I} {m : ℤ} {c : V} :
    (S.flip.boson i).IsPrimitive m c ↔ (S.boson i).IsPrimitive m c :=
  TwoSidedBoson.isPrimitive_flip_iff (M := S.boson i)

@[simp] theorem flip_boson_adString (i : I) (c : V) (s : ℕ) :
    (S.flip.boson i).adString c s = (S.boson i).flip.adString c s := (rfl)

@[simp] theorem flip_boson_stringVec (i : I) (c : V) (n s : ℕ) :
    (S.flip.boson i).stringVec c n s = (S.boson i).flip.stringVec c n s := (rfl)

@[simp] theorem flip_F (i : I) : S.flip.F i = S.flipF i := (rfl)

@[simp] theorem flip_E (i : I) : S.flip.E i = S.flipE i := (rfl)

@[simp] theorem flip_flipF (i : I) : S.flip.flipF i = S.F i := (rfl)

@[simp] theorem flip_flipE (i : I) : S.flip.flipE i = S.E i := (rfl)

@[simp] theorem flip_piece (β : I →₀ ℕ) : S.flip.piece β = S.piece β := (rfl)

@[simp] theorem flip_wt (i : I) : S.flip.wt i = S.wt i := (rfl)

@[simp] theorem flip_u : S.flip.u = S.u := (rfl)

@[simp] theorem flip_flip : S.flip.flip = S := by
  cases S
  simp only [flip, TwoSidedBoson.flip_flip]

variable {S}

/-- Adding `n` times the unit vector of `i` to the degree subtracts `2 n` from the weight at
`i`. -/
theorem wt_add_single (i : I) (β : I →₀ ℕ) (n : ℕ) :
    S.wt i (β + single i n) = S.wt i β - 2 * n := by
  rw [map_add, ← Finsupp.smul_single_one, map_nsmul, S.wt_single_one_self, nsmul_eq_mul]
  ring

/-- The vector `u` is primitive of weight zero at every index. -/
theorem isPrimitive_u (i : I) : (S.boson i).IsPrimitive 0 S.u where
  removeLeft_eq_zero := by simpa using S.removeLeft_pow (i := i) S.u_mem_piece
  removeRight_eq_zero := by simpa using S.removeRight_pow (i := i) S.u_mem_piece
  scale_eq := by simpa only [map_zero] using S.scale_eq (i := i) S.u_mem_piece

/-- If `c` is primitive of weight `m ≥ 0` at `i`, then the vector `κ_(m+1)` of its string at `i` is
zero. -/
theorem adString_eq_zero {i : I} {m : ℕ} {c : V} (hc : (S.boson i).IsPrimitive m c) :
    (S.boson i).adString c (m + 1) = 0 :=
  (S.isStringOperators i).adString_eq_zero (S.isAdLocallyNilpotentOnKer i) hc

/-- `Eᵢ` is zero on the parts whose degree does not contain `i`. -/
theorem E_eq_zero_of_apply_eq_zero {i : I} {β : I →₀ ℕ} (hβ : β i = 0) {x : V}
    (hx : x ∈ S.piece β) : S.E i x = 0 :=
  (S.isStringOperators i).E_eq_zero x (by simpa [hβ] using S.removeLeft_pow (i := i) hx)

/-- **The parameters are generic**, that is, neither zero nor roots of unity, if `V` is not zero. -/
theorem isGenericQuantumParameter [Nontrivial V] (i : I) :
    IsGenericQuantumParameter (S.param i) := by
  -- Otherwise the left removal operator at `i` is injective. It is nilpotent on homogeneous
  -- vectors, so they are all zero.
  by_contra h
  have hinj : Function.Injective (S.boson i).removeLeft :=
    (injective_iff_map_eq_zero _).2 fun y hy => by
      by_contra hy0
      exact h ((S.isStringOperators i).isGenericQuantumParameter hy hy0)
  have hbot (β : I →₀ ℕ) : S.piece β = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => hinj.iterate (β i + 1) ?_
    rw [← pow_apply_eq_iterate, ← pow_apply_eq_iterate, S.removeLeft_pow hx, map_zero]
  exact bot_ne_top (α := Submodule K V) (by simpa only [hbot, iSup_bot] using S.iSup_piece)

/-- `Eᵢ Fᵢ = 1`. -/
@[simp] theorem E_F_eq_self (i : I) (x : V) : S.E i (S.F i x) = x := by
  have hx : x ∈ ⨆ β, S.piece β := by simp [S.iSup_piece]
  induction hx using Submodule.iSup_induction' with
  | mem β x hx =>
    exact (S.isStringOperators i).E_F_eq_self_of_removeLeft_pow_eq_zero (S.removeLeft_pow hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- `Eᵢ' Fᵢ' = 1`. -/
@[simp] theorem flipE_flipF_eq_self (i : I) (x : V) : S.flipE i (S.flipF i x) = x :=
  S.flip.E_F_eq_self i x

/-- In a degree that does not contain `i` every vector is primitive at `i`, of some weight
`m ≥ 0`. -/
theorem exists_isPrimitive_of_apply_eq_zero {i : I} {β : I →₀ ℕ} (hβ : β i = 0) {x : V}
    (hx : x ∈ S.piece β) : ∃ m : ℕ, (S.boson i).IsPrimitive m x := by
  have hprim : (S.boson i).IsPrimitive (S.wt i β) x :=
    ⟨by simpa [hβ] using S.removeLeft_pow (i := i) hx,
      by simpa [hβ] using S.removeRight_pow (i := i) hx, S.scale_eq hx⟩
  obtain ⟨m, -, hm⟩ := hprim.exists_le (s := 0) fun hw =>
    (S.isStringOperators i).eq_zero_of_isPrimitive (S.isAdLocallyNilpotentOnKer i) hw hprim
  exact ⟨m, hm⟩

/-! ### Words, lattices and classes -/

variable (S) in
/-- `S.IsWord β x`: the vector `x` is obtained from `u` by lowering operators `Fᵢ` whose indices
have content `β`. -/
abbrev IsWord : (I →₀ ℕ) → V → Prop := IsOperatorWord S.F S.u

/-- A word of content `β` has degree `β`. -/
theorem IsWord.mem_piece {β : I →₀ ℕ} {x : V} (h : S.IsWord β x) : x ∈ S.piece β := by
  induction h with
  | nil => exact S.u_mem_piece
  | cons i _ ih => exact S.F_mem_piece ih

/-- **The words of different content are independent**: the `K`-spans of the words of content `β`,
for all `β`, are independent, because the homogeneous parts of a `BosonSystem` are. -/
theorem iSupIndep_span_isWord (S : BosonSystem I K V) :
    iSupIndep fun β => Submodule.span K {x | S.IsWord β x} :=
  S.iSupIndep_piece.mono fun _ => Submodule.span_le.2 fun _ h => IsWord.mem_piece h

section Lattice

variable (S) (A : Type*) [Semiring A] [Module A V]

/-- The `A`-span of the words of content `β` in the lowering operators `Fᵢ`. -/
abbrev lattice (β : I →₀ ℕ) : Submodule A V := contentWordLattice A S.F S.u β

variable {S A}

/-- The vectors of the lattice of degree `β` have degree `β`. -/
theorem mem_piece_of_mem_lattice [SMul A K] [IsScalarTower A K V] {β : I →₀ ℕ} {x : V}
    (h : x ∈ S.lattice A β) : x ∈ S.piece β :=
  (Submodule.restrictScalars_mem A _ _).1 (contentWordLattice_le_iff.2
    (fun _ hy => (Submodule.restrictScalars_mem A _ _).2 (IsWord.mem_piece hy)) h)

/-- `Fᵢ'` maps the lattice of degree `β` for the operators on the right into that of degree
`β + αᵢ`. -/
theorem flipF_mem_lattice_flip [LinearMap.CompatibleSMul V V A K] {β : I →₀ ℕ} {x : V}
    (i : I) (h : x ∈ S.flip.lattice A β) : S.flipF i x ∈ S.flip.lattice A (β + single i 1) := by
  simpa only [flip_F] using apply_mem_contentWordLattice i h

end Lattice

section Homogeneous

variable {A : Type*} [Ring A] [Module A V] [SMul A K] [IsScalarTower A K V] {J : Ideal A}
  {β : I →₀ ℕ} {x y : V}

/-- Let `A` act on `V` through `K`. If a vector `x` of degree `β` is congruent, modulo `J` times the
lattice of all words, to a sum `y` of vectors of other degrees, then `x` is in `J` times the lattice
of degree `β`. -/
theorem mem_smul_lattice_of_sub_mem (hx : x ∈ S.piece β) (hy : y ∈ ⨆ γ ≠ β, S.piece γ)
    (h : x - y ∈ J • wordLattice A S.F S.u) : x ∈ J • S.lattice A β :=
  mem_smul_contentWordLattice_of_sub_mem (P := fun γ => (S.piece γ).restrictScalars A)
    ((Submodule.iSupIndep_restrictScalars_iff A).2 S.iSupIndep_piece)
    (fun _ _ hw => (Submodule.restrictScalars_mem A _ _).2 (IsWord.mem_piece hw))
    ((Submodule.restrictScalars_mem A _ _).2 hx)
    (by simpa only [← Submodule.restrictScalars_iSup, Submodule.restrictScalars_mem] using hy) h

/-- Let `A` act on `V` through `K`. A vector of degree `β` is in `J` times the lattice of all words
if and only if it is in `J` times the lattice of degree `β`. -/
theorem mem_smul_wordLattice_iff (hx : x ∈ S.piece β) :
    x ∈ J • wordLattice A S.F S.u ↔ x ∈ J • S.lattice A β :=
  ⟨fun h => mem_smul_lattice_of_sub_mem hx (zero_mem _) (by simpa only [sub_zero] using h),
    fun h => Submodule.smul_mono le_rfl (contentWordLattice_le_wordLattice β) h⟩

end Homogeneous

section Classes

variable (S) (A : Type*) [CommSemiring A] [IsLocalRing A] [Module A V]

/-- The vectors congruent, modulo the maximal ideal, to a word of content `β` in the lowering
operators `Fᵢ`. -/
abbrev classes (β : I →₀ ℕ) : Set V := contentWordClasses A S.F S.u β

variable {S A}

/-- The members of the classes of degree `β` have degree `β`. -/
theorem mem_piece_of_mem_classes [SMul A K] [IsScalarTower A K V] {β : I →₀ ℕ} {x : V}
    (h : x ∈ S.classes A β) : x ∈ S.piece β :=
  mem_piece_of_mem_lattice (mem_contentWordLattice_of_mem_contentWordClasses h)

/-- `Fᵢ'` maps the classes of degree `β` for the operators on the right into those of degree
`β + αᵢ`. -/
theorem flipF_mem_classes_flip [LinearMap.CompatibleSMul V V A K] {β : I →₀ ℕ} {x : V}
    (i : I) (h : x ∈ S.flip.classes A β) : S.flipF i x ∈ S.flip.classes A (β + single i 1) := by
  simpa only [flip_F] using apply_mem_contentWordClasses i h

end Classes

section ClassRep

variable (S) (A : Type*) [CommRing A] [IsLocalRing A] [Module A V]

/-- The classes of the words of content `β` modulo the maximal ideal of the local ring `A`. -/
abbrev ClassIndex (β : I →₀ ℕ) : Type _ := ContentWordClassIndex A S.F S.u β

/-- A word chosen in every class, for the classes of all degrees. -/
abbrev classRep : (Σ β, S.ClassIndex A β) → V := contentWordClassRep A S.F S.u

end ClassRep

end BosonSystem

end TauCeti
