/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic
public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString
public import TauCeti.RingTheory.GradedAlgebra.Generators
public import TauCeti.RingTheory.GradedAlgebra.Rescale

import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.DirectSum.Supported
import TauCeti.Algebra.FreeAlgebra

/-!
# Root-lattice grading on a quantized enveloping algebra

Assigning `Eᵢ` degree `εᵢ := Finsupp.single i 1` (`εᵢ ∈ ι →₀ ℤ`), `Fᵢ` degree `-εᵢ`, and `K_y`
degree `0` equips `QuantizedEnvelopingAlgebra D q` with homogeneous pieces `gradedPiece D q c`
(`c : ι →₀ ℤ`) for arbitrary `q : K`, without finiteness assumptions on `ι` or freeness
assumptions on `X` and `Y`.

The homogeneous pieces form an internal direct sum (`isInternal_gradedPiece`) because the radical of
Lusztig's form is homogeneous (`TauCeti.map_eq_zero_of_mem_halfRadical`), yielding the
`(ι →₀ ℤ)`-grading `instGradedAlgebra`, componentwise membership (`mem_gradedPiece_iff`), and
compatibility of `DirectSum.decompose` with `map`, `rescale`, and `chevalleyInvolution`.

If `w` is homogeneous, then so are the terms of its `q`-commutator strings under `Eᵢ` and `Fᵢ`
(`qCommString_e_mem_gradedPiece`, `qCommString_f_mem_gradedPiece`).

The maps from Lusztig's half algebra to `U` that send `θᵢ` to `Eᵢ`, respectively to `Fᵢ`, are
compatible with homogeneous components (`coe_decompose_positiveHalf`, `coe_decompose_negativeHalf`).
The maps from Lusztig's half algebra to the positive and negative parts of `U` identify their
homogeneous pieces as images of the corresponding half-algebra pieces
(`range_positiveHalf_inf_gradedPiece`, `range_negativeHalf_inf_gradedPiece`). These pieces are
finite-dimensional, and the degree-zero piece of the positive part is the scalar line.

## Attribution

The word-span and direct-sum lift construction is adapted from
`TauCeti.Algebra.Lie.UniversalEnveloping.Grading` (via the shared `TauCeti.GradedAlgebra.wordSpan`
machinery in `TauCeti.RingTheory.GradedAlgebra.Generators`), itself adapted from
`Mei/Algebra/Lie/UniversalEnveloping/Grading.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`68536122a97fed8e87bc6870b9427151971b9ab2` (Apache 2.0).

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §3.1.
* J. C. Jantzen, *Lectures on Quantum Groups*, American Mathematical Society, 1996, §4.7.
-/

public section

open DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

section Degree

variable {ι Y : Type*}

/-- The formal root-lattice degree in `ι →₀ ℤ` of a generator: `+εᵢ` on `Eᵢ`, `-εᵢ` on `Fᵢ`, and
`0` on every toral generator `K_y`, where `εᵢ := Finsupp.single i 1`. -/
noncomputable def generatorDegree : Generator ι Y → (ι →₀ ℤ)
  | .e i => Finsupp.single i 1
  | .f i => -Finsupp.single i 1
  | .k _ => 0
@[simp] theorem generatorDegree_e (i : ι) :
    generatorDegree (.e i : Generator ι Y) = Finsupp.single i 1 := (rfl)
@[simp] theorem generatorDegree_f (i : ι) :
    generatorDegree (.f i : Generator ι Y) = -Finsupp.single i 1 := (rfl)
@[simp] theorem generatorDegree_k (y : Y) : generatorDegree (.k y : Generator ι Y) = 0 := (rfl)

end Degree

section Pieces

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]

/-- The homogeneous piece of `QuantizedEnvelopingAlgebra D q` of degree `c : ι →₀ ℤ`, spanned over
`K` by products of presentation generators whose degrees sum to `c`. -/
noncomputable def gradedPiece (D : CartanDatum ι X Y) (q : K) (c : ι →₀ ℤ) :
    Submodule K (QuantizedEnvelopingAlgebra D q) :=
  TauCeti.GradedAlgebra.wordSpan K (generator D q) generatorDegree c
theorem gradedPiece_def (D : CartanDatum ι X Y) (q : K) (c : ι →₀ ℤ) :
    gradedPiece D q c = TauCeti.GradedAlgebra.wordSpan K (generator D q) generatorDegree c :=
  (rfl)

variable {D : CartanDatum ι X Y} {q : K}

/-- The product of a generator list `l` lies in `gradedPiece D q c` when the sum of its formal
generator degrees equals `c`. -/
theorem word_mem_gradedPiece {c : ι →₀ ℤ} {l : List (Generator ι Y)}
    (hl : (l.map generatorDegree).sum = c) :
    (l.map (generator D q)).prod ∈ gradedPiece D q c :=
  TauCeti.GradedAlgebra.prod_mem_wordSpan_of_eq hl

/-- A submodule contains the degree-`c` piece `gradedPiece D q c` exactly when it contains every
generator word of total degree `c`. -/
theorem gradedPiece_le_iff (c : ι →₀ ℤ) (p : Submodule K (QuantizedEnvelopingAlgebra D q)) :
    gradedPiece D q c ≤ p ↔
      ∀ l : List (Generator ι Y), (l.map generatorDegree).sum = c →
        (l.map (generator D q)).prod ∈ p :=
  TauCeti.GradedAlgebra.wordSpan_le_iff c p

/-- Structural induction on `gradedPiece D q c` from generator words of degree `c` under zero,
addition, and `K`-scalar multiplication. -/
@[elab_as_elim]
theorem gradedPiece_induction {c : ι →₀ ℤ} {x : QuantizedEnvelopingAlgebra D q}
    {P : (x : QuantizedEnvelopingAlgebra D q) → x ∈ gradedPiece D q c → Prop}
    (hx : x ∈ gradedPiece D q c)
    (word : ∀ l : List (Generator ι Y), (hl : (l.map generatorDegree).sum = c) →
      P (l.map (generator D q)).prod (word_mem_gradedPiece hl))
    (zero : P 0 (Submodule.zero_mem _))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x + y) (Submodule.add_mem _ hx hy))
    (smul : ∀ (a : K) x hx, P x hx → P (a • x) (Submodule.smul_mem _ a hx)) : P x hx :=
  TauCeti.GradedAlgebra.wordSpan_induction hx word zero add smul

theorem generator_mem_gradedPiece (g : Generator ι Y) :
    generator D q g ∈ gradedPiece D q (generatorDegree g) :=
  TauCeti.GradedAlgebra.mem_wordSpan_self (generator D q) generatorDegree g
theorem e_mem_gradedPiece (i : ι) : e D q i ∈ gradedPiece D q (Finsupp.single i 1) := by
  simpa using generator_mem_gradedPiece (D := D) (q := q) (.e i)
theorem f_mem_gradedPiece (i : ι) : f D q i ∈ gradedPiece D q (-Finsupp.single i 1) := by
  simpa using generator_mem_gradedPiece (D := D) (q := q) (.f i)
theorem k_mem_gradedPiece (y : Y) : k D q y ∈ gradedPiece D q 0 := by
  simpa using generator_mem_gradedPiece (D := D) (q := q) (.k y)
theorem simpleK_mem_gradedPiece (i : ι) : simpleK D q i ∈ gradedPiece D q 0 :=
  simpleK_def D q i ▸ k_mem_gradedPiece (D.simpleTorus i)
theorem simpleKInv_mem_gradedPiece (i : ι) : simpleKInv D q i ∈ gradedPiece D q 0 :=
  simpleKInv_def D q i ▸ k_mem_gradedPiece (-D.simpleTorus i)

/-- The torus map `K[Y] → U` takes values in degree `0`. -/
theorem torusAlgHom_mem_gradedPiece (x : AddMonoidAlgebra K Y) :
    torusAlgHom D q x ∈ gradedPiece D q 0 := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single y c =>
    rw [torusAlgHom_single]
    exact Submodule.smul_mem _ _ (k_mem_gradedPiece y)

/-- Multiplication respects `gradedPiece D q`, giving a graded monoid structure for all `q : K`. -/
instance instGradedMonoid (D : CartanDatum ι X Y) (q : K) :
    SetLike.GradedMonoid (gradedPiece D q) :=
  inferInstanceAs (SetLike.GradedMonoid
    (TauCeti.GradedAlgebra.wordSpan K (generator D q) generatorDegree))

/-- The anti-involution `reverse`, fixing the `Eᵢ`, `Fᵢ` and inverting the torus, preserves each
homogeneous piece. -/
theorem reverse_mem_gradedPiece {c : ι →₀ ℤ} {x : QuantizedEnvelopingAlgebra D q}
    (hx : x ∈ gradedPiece D q c) : reverse D q x ∈ gradedPiece D q c := by
  rw [gradedPiece_def] at hx
  rw [reverse_apply]
  refine TauCeti.GradedAlgebra.unop_map_mem_of_mem_wordSpan (reverseOpEquiv D q)
    (AddMonoidHom.id _) ?_ hx
  rintro (j | j | y)
  · simpa using e_mem_gradedPiece j
  · simpa using f_mem_gradedPiece j
  · simpa using k_mem_gradedPiece (D := D) (q := q) (-y)

@[simp]
theorem reverse_mem_gradedPiece_iff {c : ι →₀ ℤ} {x : QuantizedEnvelopingAlgebra D q} :
    reverse D q x ∈ gradedPiece D q c ↔ x ∈ gradedPiece D q c :=
  ⟨fun h => by simpa using reverse_mem_gradedPiece h, reverse_mem_gradedPiece⟩

/-- The normalized raising generator `eᵢ = Kᵢ⁻¹ Eᵢ` lies in degree `εᵢ := Finsupp.single i 1`. -/
theorem normalizedE_mem_gradedPiece (i : ι) :
    normalizedE D q i ∈ gradedPiece D q (Finsupp.single i 1) := by
  rw [normalizedE_def, ← zero_add (Finsupp.single i 1)]
  exact SetLike.mul_mem_graded (simpleKInv_mem_gradedPiece i) (e_mem_gradedPiece i)

/-- The normalized lowering generator `fᵢ = Fᵢ Kᵢ` lies in degree `-εᵢ`
(`εᵢ := Finsupp.single i 1`). -/
theorem normalizedF_mem_gradedPiece (i : ι) :
    normalizedF D q i ∈ gradedPiece D q (-Finsupp.single i 1) := by
  rw [normalizedF_def, ← add_zero (-Finsupp.single i 1)]
  exact SetLike.mul_mem_graded (f_mem_gradedPiece i) (simpleK_mem_gradedPiece i)

/-- The `n`-th divided power of the raising generator `Eᵢ` lies in degree `n • εᵢ`
(`εᵢ := Finsupp.single i 1`) for any `q : K`, even when `[n]_(qᵢ)! = 0`. -/
theorem quantumDividedPower_e_mem_gradedPiece (i : ι) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) n ∈
      gradedPiece D q (n • Finsupp.single i 1) :=
  quantumDividedPower_mem_graded _ (e_mem_gradedPiece i) n

/-- The `n`-th divided power of the lowering generator `Fᵢ` lies in degree `-(n • εᵢ)`
(`εᵢ := Finsupp.single i 1`) for any `q : K`, even when `[n]_(qᵢ)! = 0`. -/
theorem quantumDividedPower_f_mem_gradedPiece (i : ι) (n : ℕ) :
    quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n ∈
      gradedPiece D q (-(n • Finsupp.single i 1)) := by
  rw [← smul_neg]; exact quantumDividedPower_mem_graded _ (f_mem_gradedPiece i) n

/-- If `w` has degree `c`, then the term of length `r` of its string under `Eᵢ` has degree
`c + r αᵢ`. -/
theorem qCommString_e_mem_gradedPiece {c : ι →₀ ℤ} {w : QuantizedEnvelopingAlgebra D q}
    (hw : w ∈ gradedPiece D q c) (p : K) (a : ℤ) (i : ι) (r : ℕ) :
    qCommString p a (e D q i) w r ∈ gradedPiece D q (c + r • Finsupp.single i 1) :=
  qCommString_mem_graded (e_mem_gradedPiece i) hw p a r

/-- If `w` has degree `c`, then the term of length `r` of its string under `Fᵢ` has degree
`c - r αᵢ`. -/
theorem qCommString_f_mem_gradedPiece {c : ι →₀ ℤ} {w : QuantizedEnvelopingAlgebra D q}
    (hw : w ∈ gradedPiece D q c) (p : K) (a : ℤ) (i : ι) (r : ℕ) :
    qCommString p a (f D q i) w r ∈ gradedPiece D q (c - r • Finsupp.single i 1) := by
  rw [sub_eq_add_neg, ← smul_neg]
  exact qCommString_mem_graded (f_mem_gradedPiece i) hw p a r

/-- A Cartan-datum morphism `φ : CartanDatum.Hom D D'` carries `gradedPiece D q c` into
`gradedPiece D' q c`. -/
theorem map_mem_gradedPiece {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {D' : CartanDatum ι X' Y'} (φ : CartanDatum.Hom D D') {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    map φ q x ∈ gradedPiece D' q c := by
  refine TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (map φ q) (AddMonoidHom.id (ι →₀ ℤ)) ?_ hx
  rintro (_ | _ | _)
  · simpa using e_mem_gradedPiece (D := D') (q := q) _
  · simpa using f_mem_gradedPiece (D := D') (q := q) _
  · simpa using k_mem_gradedPiece (D := D') (q := q) _

/-- Diagonal rescaling `rescale D q s` preserves each homogeneous piece `gradedPiece D q c`. -/
theorem rescale_mem_gradedPiece (s : ι → Kˣ) {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    rescale D q s x ∈ gradedPiece D q c := by
  refine TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (rescale D q s)
    (AddMonoidHom.id (ι →₀ ℤ)) ?_ hx
  rintro (_ | _ | _)
  · rw [generator_e, rescale_e]; exact Submodule.smul_mem _ _ (e_mem_gradedPiece _)
  · rw [generator_f, rescale_f]; exact Submodule.smul_mem _ _ (f_mem_gradedPiece _)
  · rw [generator_k, rescale_k]; exact k_mem_gradedPiece _

/-- `rescale D q s x` lies in `gradedPiece D q c` iff `x` lies in `gradedPiece D q c`. -/
@[simp]
theorem rescale_mem_gradedPiece_iff (s : ι → Kˣ) {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} :
    rescale D q s x ∈ gradedPiece D q c ↔ x ∈ gradedPiece D q c :=
  ⟨fun h => by simpa [← rescale_symm] using rescale_mem_gradedPiece (fun i => (s i)⁻¹) h,
    rescale_mem_gradedPiece s⟩

/-- The Chevalley involution sends `gradedPiece D q c` into `gradedPiece D q (-c)`. -/
theorem chevalleyInvolution_mem_gradedPiece {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    chevalleyInvolution D q x ∈ gradedPiece D q (-c) := by
  refine TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (chevalleyInvolution D q)
    (-AddMonoidHom.id (ι →₀ ℤ)) ?_ hx
  rintro (_ | _ | _)
  · simpa using f_mem_gradedPiece _
  · simpa using e_mem_gradedPiece _
  · simpa using k_mem_gradedPiece _

/-- `chevalleyInvolution D q x` lies in `gradedPiece D q c` iff `x` lies in
`gradedPiece D q (-c)`. -/
@[simp]
theorem chevalleyInvolution_mem_gradedPiece_iff {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} :
    chevalleyInvolution D q x ∈ gradedPiece D q c ↔ x ∈ gradedPiece D q (-c) :=
  ⟨fun h => by simpa using chevalleyInvolution_mem_gradedPiece h,
    fun h => neg_neg c ▸ chevalleyInvolution_mem_gradedPiece h⟩

private theorem k_mul_generator_mul_k_neg (y : Y) (g : Generator ι Y) :
    k D q y * generator D q g * k D q (-y) =
      q ^ D.pairing (Finsupp.linearCombination ℤ D.root (generatorDegree g)) y •
        generator D q g := by
  cases g with
  | e i => simp [k_mul_e_mul_k_neg]
  | f i => simp [k_mul_f_mul_k_neg]
  | k z => simp [add_right_comm y z (-y)]

private theorem k_mul_mul_mul_k_neg (y : Y) (a b : QuantizedEnvelopingAlgebra D q) :
    k D q y * (a * b) * k D q (-y) =
      (k D q y * a * k D q (-y)) * (k D q y * b * k D q (-y)) := by
  calc k D q y * (a * b) * k D q (-y)
      = k D q y * (a * (k D q (-y) * k D q y) * b) * k D q (-y) := by rw [k_neg_mul_k, mul_one]
    _ = (k D q y * a * k D q (-y)) * (k D q y * b * k D q (-y)) := by simp only [mul_assoc]

private theorem k_mul_word_mul_k_neg (y : Y) (l : List (Generator ι Y)) :
    k D q y * (l.map (generator D q)).prod * k D q (-y) =
      q ^ D.pairing (Finsupp.linearCombination ℤ D.root (l.map generatorDegree).sum) y •
        (l.map (generator D q)).prod := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, k_mul_mul_mul_k_neg,
      k_mul_generator_mul_k_neg, ih, smul_mul_smul_comm]
    cases g with
    | k z => simp
    | e _ | f _ =>
      rcases eq_or_ne q 0 with rfl | hq
      · simp
      · simp only [map_add, LinearMap.add_apply, zpow_add₀ hq]

/-- Conjugating `x ∈ gradedPiece D q c` by `K_y` multiplies it by `q^⟨∑ cᵢ αᵢ, y⟩`. -/
theorem k_mul_mul_k_neg_of_mem_gradedPiece {c : ι →₀ ℤ} (y : Y)
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    k D q y * x * k D q (-y) =
      q ^ D.pairing (Finsupp.linearCombination ℤ D.root c) y • x := by
  induction hx using gradedPiece_induction with
  | word l hl => simpa only [hl] using k_mul_word_mul_k_neg y l
  | zero => simp only [mul_zero, zero_mul, smul_zero]
  | add _ _ _ _ ha hb => simp only [mul_add, add_mul, ha, hb, smul_add]
  | smul _ _ _ ha => rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ha, smul_comm]

/-- Moving `K_y` from left to right past `x ∈ gradedPiece D q c` multiplies by `q^⟨∑ cᵢ αᵢ, y⟩`
(the weight pairing). -/
theorem k_mul_of_mem_gradedPiece {c : ι →₀ ℤ} (y : Y)
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    k D q y * x = q ^ D.pairing (Finsupp.linearCombination ℤ D.root c) y • (x * k D q y) := by
  rw [← mul_one (k D q y * x), ← k_neg_mul_k D q y, ← mul_assoc,
    k_mul_mul_k_neg_of_mem_gradedPiece y hx, smul_mul_assoc]

/-- Moving `K_y` from right to left past `x ∈ gradedPiece D q c` multiplies by
`q^(-⟨∑ cᵢ αᵢ, y⟩)` (the negated weight pairing). -/
theorem mul_k_of_mem_gradedPiece {c : ι →₀ ℤ} (y : Y)
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    x * k D q y =
      q ^ (-D.pairing (Finsupp.linearCombination ℤ D.root c) y) • (k D q y * x) := by
  have h := k_mul_mul_k_neg_of_mem_gradedPiece (-y) hx
  rw [neg_neg, map_neg] at h
  rw [← one_mul (x * k D q y), ← k_mul_k_neg D q y, mul_assoc (k D q y),
    ← mul_assoc (k D q (-y)), h, mul_smul_comm]

end Pieces

section GradedAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

private theorem mul_mem_summand {a b c : ι →₀ ℤ} (h : a + b = c)
    {z₁ z₂ : ⨁ d, gradedPiece D q d}
    (hz₁ : z₁ ∈ DirectSum.summand K (fun d => ↥(gradedPiece D q d)) a)
    (hz₂ : z₂ ∈ DirectSum.summand K (fun d => ↥(gradedPiece D q d)) b) :
    z₁ * z₂ ∈ DirectSum.summand K (fun d => ↥(gradedPiece D q d)) c :=
  h ▸ SetLike.mul_mem_graded hz₁ hz₂

private theorem of_mul_mem_summand {a b c : ι →₀ ℤ} (h : a + b = c)
    (x : gradedPiece D q a) (y : gradedPiece D q b) :
    of (fun d => gradedPiece D q d) a x * of (fun d => gradedPiece D q d) b y ∈
      DirectSum.summand K (fun d => ↥(gradedPiece D q d)) c :=
  mul_mem_summand h (DirectSum.of_mem_summand (R := K) _ _) (DirectSum.of_mem_summand (R := K) _ _)

private theorem decompose_conjugate (y : Y) {c : ι →₀ ℤ} (g : gradedPiece D q c)
    (r : K) (hg : k D q y * g * k D q (-y) = r • (g : QuantizedEnvelopingAlgebra D q)) :
    of (fun d => gradedPiece D q d) 0 ⟨k D q y, k_mem_gradedPiece y⟩ *
      of (fun d => gradedPiece D q d) c g *
      of (fun d => gradedPiece D q d) 0 ⟨k D q (-y), k_mem_gradedPiece (-y)⟩ =
      r • of (fun d => gradedPiece D q d) c g := by
  rw [← of_smul]
  refine DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (gradedPiece D q)
    (mul_mem_summand (add_zero c) (of_mul_mem_summand (zero_add c) _ _)
      (DirectSum.of_mem_summand (R := K) _ _)) ?_
  simp [DirectSum.coeAlgHom_of, hg]

/-- A relation of Lusztig's radical between homogeneous elements of `U` holds between the
corresponding elements of the external direct sum, since the radical is homogeneous. -/
private theorem decompose_lift_eq_zero {c : ι → ι →₀ ℤ} (a : ∀ i, gradedPiece D q (c i))
    (ha : ∀ x ∈ halfRadical (cartanBraiding D q),
      FreeAlgebra.lift K (fun i => (a i : QuantizedEnvelopingAlgebra D q)) x = 0)
    {x : FreeAlgebra K ι} (hx : x ∈ halfRadical (cartanBraiding D q)) :
    FreeAlgebra.lift K (fun i => of (fun d => gradedPiece D q d) (c i) (a i)) x = 0 := by
  refine map_eq_zero_of_mem_halfRadical _ _ (fun ν x hν hx => ?_) hx
  refine (DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (gradedPiece D q)
    (TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan
      (ℬ := DirectSum.summand K fun d => ↥(gradedPiece D q d)) (FreeAlgebra.lift K _)
      (Finsupp.liftAddHom fun i => multiplesHom _ (c i)) (fun i => ?_) hν) (x := 0) ?_).trans
    (map_zero _)
  · simpa using DirectSum.of_mem_summand (R := K) _ _
  · rw [FreeAlgebra.hom_map_lift, ZeroMemClass.coe_zero, ← ha x hx]
    exact congrArg (FreeAlgebra.lift K · x) (funext fun i => DirectSum.coeAlgHom_of _ _ _)

private noncomputable def decomposeAlgHom (D : CartanDatum ι X Y) (q : K) :
    QuantizedEnvelopingAlgebra D q →ₐ[K] ⨁ c, gradedPiece D q c :=
  lift
    { e i := of (fun c => gradedPiece D q c) (Finsupp.single i 1) ⟨e D q i, e_mem_gradedPiece i⟩
      f i := of (fun c => gradedPiece D q c) (-Finsupp.single i 1) ⟨f D q i, f_mem_gradedPiece i⟩
      k y := of (fun c => gradedPiece D q c) 0 ⟨k D q y, k_mem_gradedPiece y⟩
      k_zero := (DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (gradedPiece D q)
        (SetLike.one_mem_graded _) (by simp [k_zero])).symm
      k_mul_k y z := DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (gradedPiece D q)
        (of_mul_mem_summand (zero_add 0) _ _) (by simp [DirectSum.coeAlgHom_of, k_mul_k])
      conjugate_e y i := decompose_conjugate y _ _ (k_mul_e_mul_k_neg D q y i)
      conjugate_f y i := decompose_conjugate y _ _ (k_mul_f_mul_k_neg D q y i)
      commutator_self i := by
        rw [← map_sub (of (fun c => gradedPiece D q c) 0), ← of_smul]
        refine DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (gradedPiece D q)
          (Decomposition.sub_mem (of_mul_mem_summand (add_neg_cancel _) _ _)
            (of_mul_mem_summand (neg_add_cancel _) _ _)) ?_
        simp [DirectSum.coeAlgHom_of, ← simpleK_def, ← simpleKInv_def, e_mul_f_sub_f_mul_e_self]
      commutator_ne {i j} hij := by
        rw [← map_zero (of (fun c => gradedPiece D q c) (Finsupp.single i 1 + -Finsupp.single j 1))]
        refine DirectSum.eq_of_mem_summand_of_coeAlgHom_eq (gradedPiece D q)
          (Decomposition.sub_mem (of_mul_mem_summand rfl _ _)
            (of_mul_mem_summand (add_comm _ _) _ _)) ?_
        simp [DirectSum.coeAlgHom_of, (commute_e_f D q hij).eq]
      radical_e x hx :=
        decompose_lift_eq_zero _ (fun _ => freeAlgebraLift_e_eq_zero_of_mem_halfRadical) hx
      radical_f x hx :=
        decompose_lift_eq_zero _ (fun _ => freeAlgebraLift_f_eq_zero_of_mem_halfRadical) hx }

/-- `gradedPiece D q` forms an internal direct sum for every `q : K`,
giving unique finite homogeneous decompositions and a genuine `(ι →₀ ℤ)`-grading. -/
theorem isInternal_gradedPiece (D : CartanDatum ι X Y) (q : K) : IsInternal (gradedPiece D q) := by
  have hcoe : (DirectSum.coeAlgHom (gradedPiece D q)).comp (decomposeAlgHom D q) =
      AlgHom.id K _ := by ext <;> simp [decomposeAlgHom]
  have hf (g : Generator ι Y) :
      decomposeAlgHom D q (generator D q g) ∈
        DirectSum.summand K (fun c => ↥(gradedPiece D q c)) (generatorDegree g) := by
    cases g
    · simp only [generator_e, generatorDegree_e, decomposeAlgHom, lift_e]
      exact DirectSum.of_mem_summand (R := K) _ _
    · simp only [generator_f, generatorDegree_f, decomposeAlgHom, lift_f]
      exact DirectSum.of_mem_summand (R := K) _ _
    · simp only [generator_k, generatorDegree_k, decomposeAlgHom, lift_k]
      exact DirectSum.of_mem_summand (R := K) _ _
  exact TauCeti.GradedAlgebra.isInternal_wordSpan_of_algHom _ _ (decomposeAlgHom D q) hcoe hf

/-- `QuantizedEnvelopingAlgebra D q` is internally `(ι →₀ ℤ)`-graded by `gradedPiece D q`. -/
noncomputable instance instGradedAlgebra (D : CartanDatum ι X Y) (q : K) :
    GradedAlgebra (gradedPiece D q) :=
  (isInternal_gradedPiece D q).gradedAlgebra

/-- An element `x` lies in `gradedPiece D q c` iff all homogeneous components of
`DirectSum.decompose (gradedPiece D q) x` of degree `d ≠ c` vanish. -/
theorem mem_gradedPiece_iff {c : ι →₀ ℤ} {x : QuantizedEnvelopingAlgebra D q} :
    x ∈ gradedPiece D q c ↔
      ∀ d, d ≠ c → (decompose (gradedPiece D q) x d : QuantizedEnvelopingAlgebra D q) = 0 := by
  have hsup : gradedPiece D q c = ⨆ d : ({c} : Set (ι →₀ ℤ)), gradedPiece D q d := by simp
  rw [hsup, TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero (gradedPiece D q) {c}]
  simp [Set.mem_singleton_iff]

section Halves

variable {ν : ι →₀ ℕ} {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}

/-- `f → U`, `θᵢ ↦ Eᵢ`, sends the piece of degree `ν ∈ Q⁺` into the piece of degree `ν`. -/
theorem positiveHalf_mem_gradedPiece (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q) ν) :
    positiveHalf D q x ∈ gradedPiece D q (Finsupp.mapRange.addMonoidHom
      (Nat.castAddMonoidHom ℤ) ν) :=
  TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (positiveHalf D q) _
    (fun i => by simpa using e_mem_gradedPiece (D := D) (q := q) i)
    (halfGradedPiece_eq_wordSpan _ (cartanBraiding_symm D q) ν ▸ hx)

/-- `f → U`, `θᵢ ↦ Fᵢ`, sends the piece of degree `ν ∈ Q⁺` into the piece of degree `-ν`. -/
theorem negativeHalf_mem_gradedPiece (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q) ν) :
    negativeHalf D q x ∈ gradedPiece D q (-Finsupp.mapRange.addMonoidHom
      (Nat.castAddMonoidHom ℤ) ν) :=
  TauCeti.GradedAlgebra.map_mem_of_mem_wordSpan (negativeHalf D q)
    (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
    (fun i => by simpa using f_mem_gradedPiece (D := D) (q := q) i)
    (halfGradedPiece_eq_wordSpan _ (cartanBraiding_symm D q) ν ▸ hx)

/-- The map `f → U`, `θᵢ ↦ Eᵢ`, sends the component of degree `ν` of `x` to the component of degree
`ν` of the image of `x`. -/
theorem coe_decompose_positiveHalf (x : Half (cartanBraiding D q) (cartanBraiding_symm D q))
    (ν : ι →₀ ℕ) :
    (decompose (gradedPiece D q) (positiveHalf D q x)
      (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) :
        QuantizedEnvelopingAlgebra D q) =
      positiveHalf D q (decompose (halfGradedPiece _ (cartanBraiding_symm D q)) x ν) :=
  (DirectSum.map_decompose_shift _ (gradedPiece D q) (positiveHalf D q).toAddMonoidHom _
    (Finsupp.mapRange_injective Int.ofNat rfl Int.ofNat_injective)
    (fun _ _ h ↦ positiveHalf_mem_gradedPiece h) ν x).symm

/-- The map `f → U`, `θᵢ ↦ Fᵢ`, sends the component of degree `ν` of `x` to the component of degree
`-ν` of the image of `x`. -/
theorem coe_decompose_negativeHalf (x : Half (cartanBraiding D q) (cartanBraiding_symm D q))
    (ν : ι →₀ ℕ) :
    (decompose (gradedPiece D q) (negativeHalf D q x)
      (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) :
        QuantizedEnvelopingAlgebra D q) =
      negativeHalf D q (decompose (halfGradedPiece _ (cartanBraiding_symm D q)) x ν) :=
  (DirectSum.map_decompose_shift _ (gradedPiece D q) (negativeHalf D q).toAddMonoidHom
    (fun ν ↦ -Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)
    (neg_injective.comp (Finsupp.mapRange_injective Int.ofNat rfl Int.ofNat_injective))
    (fun _ _ h ↦ negativeHalf_mem_gradedPiece h) ν x).symm

private theorem range_half_inf_gradedPiece_eq_map
    (φ : Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₐ[K] QuantizedEnvelopingAlgebra D q)
    {degree : (ι →₀ ℕ) → (ι →₀ ℤ)} (hinj : Function.Injective degree)
    (hφ : ∀ μ y, y ∈ halfGradedPiece _ (cartanBraiding_symm D q) μ →
      φ y ∈ gradedPiece D q (degree μ)) (ν : ι →₀ ℕ) :
    φ.range.toSubmodule ⊓ gradedPiece D q (degree ν) =
      (halfGradedPiece _ (cartanBraiding_symm D q) ν).map φ.toLinearMap := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr fun y hy ↦ ⟨⟨y, rfl⟩, hφ ν y hy⟩)
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  let ℋ := halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)
  refine ⟨decompose ℋ y ν, (decompose ℋ y ν).property, ?_⟩
  exact (DirectSum.map_decompose_shift ℋ (gradedPiece D q) φ.toAddMonoidHom
    degree hinj hφ ν y).trans (decompose_of_mem_same (gradedPiece D q) hy)

/-- The piece of `U⁺` of degree `ν` is the image of the degree-`ν` piece of Lusztig's half. -/
theorem range_positiveHalf_inf_gradedPiece (D : CartanDatum ι X Y) (q : K) (ν : ι →₀ ℕ) :
    (positiveHalf D q).range.toSubmodule ⊓
        gradedPiece D q (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) =
      (halfGradedPiece _ (cartanBraiding_symm D q) ν).map (positiveHalf D q).toLinearMap :=
  range_half_inf_gradedPiece_eq_map _
    (Finsupp.mapRange_injective Int.ofNat rfl Int.ofNat_injective)
    (fun _ _ h ↦ positiveHalf_mem_gradedPiece h) ν

/-- The piece of `U⁻` of degree `-ν` is the image of the degree-`ν` piece of Lusztig's half. -/
theorem range_negativeHalf_inf_gradedPiece (D : CartanDatum ι X Y) (q : K) (ν : ι →₀ ℕ) :
    (negativeHalf D q).range.toSubmodule ⊓
        gradedPiece D q (-Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν) =
      (halfGradedPiece _ (cartanBraiding_symm D q) ν).map (negativeHalf D q).toLinearMap :=
  range_half_inf_gradedPiece_eq_map _
    (neg_injective.comp (Finsupp.mapRange_injective Int.ofNat rfl Int.ofNat_injective))
    (fun _ _ h ↦ negativeHalf_mem_gradedPiece h) ν

private theorem finite_range_half_inf_gradedPiece
    (φ : Half (cartanBraiding D q) (cartanBraiding_symm D q) →ₐ[K] QuantizedEnvelopingAlgebra D q)
    {degree : (ι →₀ ℕ) → (ι →₀ ℤ)} (hinj : Function.Injective degree)
    (hφ : ∀ μ y, y ∈ halfGradedPiece _ (cartanBraiding_symm D q) μ →
      φ y ∈ gradedPiece D q (degree μ)) (c : ι →₀ ℤ) :
    Module.Finite K (φ.range.toSubmodule ⊓ gradedPiece D q c : Submodule K _) := by
  classical
  by_cases hc : ∃ ν, degree ν = c
  · obtain ⟨ν, rfl⟩ := hc
    rw [range_half_inf_gradedPiece_eq_map φ hinj hφ]
    infer_instance
  · have hbot : φ.range.toSubmodule ⊓ gradedPiece D q c = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨⟨y, rfl⟩, hy⟩
      have h := DirectSum.decompose_map_eq_sum (halfGradedPiece _ (cartanBraiding_symm D q))
        (gradedPiece D q) φ.toAddMonoidHom degree hφ y c
      rw [Finset.filter_false_of_mem fun ν _ hν ↦ hc ⟨ν, hν⟩, Finset.sum_empty] at h
      rw [Submodule.mem_bot]
      exact (decompose_of_mem_same (gradedPiece D q) hy).symm.trans h
    rw [hbot]
    infer_instance

/-- Every root-lattice piece of the positive part is finite-dimensional. -/
theorem finite_range_positiveHalf_inf_gradedPiece (D : CartanDatum ι X Y) (q : K) (c : ι →₀ ℤ) :
    Module.Finite K ((positiveHalf D q).range.toSubmodule ⊓ gradedPiece D q c : Submodule K _) :=
  finite_range_half_inf_gradedPiece _
    (Finsupp.mapRange_injective Int.ofNat rfl Int.ofNat_injective)
    (fun _ _ h ↦ positiveHalf_mem_gradedPiece h) c

/-- Every root-lattice piece of the negative part is finite-dimensional. -/
theorem finite_range_negativeHalf_inf_gradedPiece (D : CartanDatum ι X Y) (q : K) (c : ι →₀ ℤ) :
    Module.Finite K ((negativeHalf D q).range.toSubmodule ⊓ gradedPiece D q c : Submodule K _) :=
  finite_range_half_inf_gradedPiece _
    (neg_injective.comp (Finsupp.mapRange_injective Int.ofNat rfl Int.ofNat_injective))
    (fun _ _ h ↦ negativeHalf_mem_gradedPiece h) c

/-- The degree-zero piece of the positive part is the scalar line. -/
theorem range_positiveHalf_inf_gradedPiece_zero :
    (positiveHalf D q).range.toSubmodule ⊓ gradedPiece D q 0 = K ∙ 1 := by
  simpa only [map_zero, halfGradedPiece_zero, Submodule.map_span, Set.image_singleton,
    AlgHom.toLinearMap_apply, map_one] using range_positiveHalf_inf_gradedPiece D q 0

end Halves

@[simp] theorem decompose_e (i : ι) :
    decompose (gradedPiece D q) (e D q i) =
      of (fun c => gradedPiece D q c) (Finsupp.single i 1) ⟨e D q i, e_mem_gradedPiece i⟩ :=
  decompose_of_mem (gradedPiece D q) (e_mem_gradedPiece i)
@[simp] theorem decompose_f (i : ι) :
    decompose (gradedPiece D q) (f D q i) =
      of (fun c => gradedPiece D q c) (-Finsupp.single i 1) ⟨f D q i, f_mem_gradedPiece i⟩ :=
  decompose_of_mem (gradedPiece D q) (f_mem_gradedPiece i)
@[simp] theorem decompose_k (y : Y) :
    decompose (gradedPiece D q) (k D q y) =
      of (fun c => gradedPiece D q c) 0 ⟨k D q y, k_mem_gradedPiece y⟩ :=
  decompose_of_mem (gradedPiece D q) (k_mem_gradedPiece y)
@[simp] theorem decompose_simpleK (i : ι) :
    decompose (gradedPiece D q) (simpleK D q i) =
      of (fun c => gradedPiece D q c) 0 ⟨simpleK D q i, simpleK_mem_gradedPiece i⟩ :=
  decompose_of_mem (gradedPiece D q) (simpleK_mem_gradedPiece i)
@[simp] theorem decompose_simpleKInv (i : ι) :
    decompose (gradedPiece D q) (simpleKInv D q i) =
      of (fun c => gradedPiece D q c) 0 ⟨simpleKInv D q i, simpleKInv_mem_gradedPiece i⟩ :=
  decompose_of_mem (gradedPiece D q) (simpleKInv_mem_gradedPiece i)

/-- `decompose (gradedPiece D q)` sends `normalizedE D q i` to degree `Finsupp.single i 1`. -/
@[simp] theorem decompose_normalizedE (i : ι) :
    decompose (gradedPiece D q) (normalizedE D q i) =
      of (fun c => gradedPiece D q c) (Finsupp.single i 1)
        ⟨normalizedE D q i, normalizedE_mem_gradedPiece i⟩ :=
  decompose_of_mem (gradedPiece D q) (normalizedE_mem_gradedPiece i)

/-- `decompose (gradedPiece D q)` sends `normalizedF D q i` to degree `-Finsupp.single i 1`. -/
@[simp] theorem decompose_normalizedF (i : ι) :
    decompose (gradedPiece D q) (normalizedF D q i) =
      of (fun c => gradedPiece D q c) (-Finsupp.single i 1)
        ⟨normalizedF D q i, normalizedF_mem_gradedPiece i⟩ :=
  decompose_of_mem (gradedPiece D q) (normalizedF_mem_gradedPiece i)

/-- A Cartan-datum morphism `φ : CartanDatum.Hom D D'` induces a graded `K`-algebra homomorphism
`gradedPiece D q →ₐᵍ[K] gradedPiece D' q`. -/
noncomputable def mapGradedAlgHom {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {D' : CartanDatum ι X' Y'} (φ : CartanDatum.Hom D D') (q : K) :
    gradedPiece D q →ₐᵍ[K] gradedPiece D' q where
  __ := map φ q
  map_mem hx := map_mem_gradedPiece φ hx

/-- The underlying `K`-algebra homomorphism of `mapGradedAlgHom φ q` is `map φ q`. -/
@[simp]
theorem mapGradedAlgHom_toAlgHom {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {D' : CartanDatum ι X' Y'} (φ : CartanDatum.Hom D D') (q : K) :
    (mapGradedAlgHom φ q).toAlgHom = map φ q :=
  (rfl)

/-- Evaluating `mapGradedAlgHom φ q` agrees with `map φ q`. -/
@[simp]
theorem mapGradedAlgHom_apply {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {D' : CartanDatum ι X' Y'} (φ : CartanDatum.Hom D D') (q : K)
    (x : QuantizedEnvelopingAlgebra D q) :
    mapGradedAlgHom φ q x = map φ q x :=
  (rfl)

/-- The graded algebra homomorphism induced by the identity Cartan-datum morphism is the
identity. -/
@[simp]
theorem mapGradedAlgHom_id (D : CartanDatum ι X Y) (q : K) :
    mapGradedAlgHom (CartanDatum.Hom.id D) q = GradedAlgHom.id K (gradedPiece D q) :=
  GradedAlgHom.coe_toAlgHom_injective (map_id D q)

/-- Functoriality of `mapGradedAlgHom` under composition of Cartan-datum morphisms. -/
theorem mapGradedAlgHom_comp {X' Y' X'' Y'' : Type*}
    [AddCommGroup X'] [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
    {D' : CartanDatum ι X' Y'} {D'' : CartanDatum ι X'' Y''}
    (ψ : CartanDatum.Hom D' D'') (φ : CartanDatum.Hom D D') (q : K) :
    mapGradedAlgHom (ψ.comp φ) q = (mapGradedAlgHom ψ q).comp (mapGradedAlgHom φ q) :=
  GradedAlgHom.coe_toAlgHom_injective (map_comp ψ φ q)

/-- `map φ q` commutes with homogeneous projections onto `gradedPiece`. -/
@[simp]
theorem coe_decompose_map {X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {D' : CartanDatum ι X' Y'} (φ : CartanDatum.Hom D D') (q : K)
    (x : QuantizedEnvelopingAlgebra D q) (c : ι →₀ ℤ) :
    (decompose (gradedPiece D' q) (map φ q x) c : QuantizedEnvelopingAlgebra D' q) =
      map φ q (decompose (gradedPiece D q) x c : QuantizedEnvelopingAlgebra D q) :=
  (GradedRingHom.map_directSumDecompose (gradedPiece D q) (gradedPiece D' q)
    (mapGradedAlgHom φ q).toGradedRingHom).symm

/-- The underlying `K`-algebra homomorphism of
`TauCeti.GradedAlgebra.rescale (gradedPiece D q) (TauCeti.GradedAlgebra.rescaleChar s)` is
`(rescale D q s).toAlgHom`. -/
@[simp]
theorem gradedAlgebraRescale_toAlgHom (D : CartanDatum ι X Y) (q : K) (s : ι → Kˣ) :
    (TauCeti.GradedAlgebra.rescale (gradedPiece D q)
      (TauCeti.GradedAlgebra.rescaleChar s)).toAlgHom = (rescale D q s).toAlgHom := by
  ext i
  · simp [TauCeti.GradedAlgebra.rescale_of_mem _ _ (e_mem_gradedPiece i)]
  · simp [TauCeti.GradedAlgebra.rescale_of_mem _ _ (f_mem_gradedPiece i)]
  · simp [TauCeti.GradedAlgebra.rescale_of_mem _ _ (k_mem_gradedPiece i)]

/-- Evaluating `TauCeti.GradedAlgebra.rescale (gradedPiece D q)` at
`TauCeti.GradedAlgebra.rescaleChar s` agrees with `rescale D q s`. -/
@[simp]
theorem gradedAlgebraRescale_apply (s : ι → Kˣ) (x : QuantizedEnvelopingAlgebra D q) :
    TauCeti.GradedAlgebra.rescale (gradedPiece D q) (TauCeti.GradedAlgebra.rescaleChar s) x =
      rescale D q s x :=
  AlgHom.congr_fun (gradedAlgebraRescale_toAlgHom D q s) x

/-- Diagonal rescaling `rescale D q s` multiplies the degree-`c` homogeneous component of `x` by
`∏ i ∈ c.support, (s i : K) ^ c i`. -/
@[simp]
theorem decompose_rescale (s : ι → Kˣ) (x : QuantizedEnvelopingAlgebra D q) (c : ι →₀ ℤ) :
    decompose (gradedPiece D q) (rescale D q s x) c =
      (∏ i ∈ c.support, (s i : K) ^ c i) • decompose (gradedPiece D q) x c := by
  simp only [← gradedAlgebraRescale_apply, TauCeti.GradedAlgebra.decompose_rescale,
    TauCeti.GradedAlgebra.rescaleChar_apply, Units.val_zpow_eq_zpow_val]

/-- The degree-`c` component of `chevalleyInvolution D q x` is the image of the degree-`(-c)`
component of `x`. -/
@[simp]
theorem coe_decompose_chevalleyInvolution (x : QuantizedEnvelopingAlgebra D q) (c : ι →₀ ℤ) :
    (decompose (gradedPiece D q) (chevalleyInvolution D q x) c :
        QuantizedEnvelopingAlgebra D q) =
      chevalleyInvolution D q
        (decompose (gradedPiece D q) x (-c) : QuantizedEnvelopingAlgebra D q) := by
  have h := DirectSum.map_decompose_shift (gradedPiece D q) (gradedPiece D q)
    (chevalleyInvolution D q : QuantizedEnvelopingAlgebra D q →+ QuantizedEnvelopingAlgebra D q)
    (fun d : ι →₀ ℤ => -d) neg_injective
    (fun _ _ hx => chevalleyInvolution_mem_gradedPiece hx) (-c) x
  dsimp only at h
  rw [neg_neg] at h
  simpa only [AddMonoidHom.coe_ofClass] using h.symm

/-- On any homogeneous element `x ∈ gradedPiece D q c`, diagonal rescaling `rescale D q s` acts
by multiplication by the scalar `TauCeti.GradedAlgebra.rescaleChar s c`. -/
theorem rescale_eq_rescaleChar_smul (s : ι → Kˣ) {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    rescale D q s x = TauCeti.GradedAlgebra.rescaleChar s c • x := by
  rw [← gradedAlgebraRescale_apply, TauCeti.GradedAlgebra.rescale_of_mem _ _ hx]

/-- On any homogeneous element `x ∈ gradedPiece D q c`, diagonal rescaling `rescale D q s` acts
by multiplication by `∏ i ∈ c.support, (s i : K) ^ c i`. -/
theorem rescale_of_mem_gradedPiece (s : ι → Kˣ) {c : ι →₀ ℤ}
    {x : QuantizedEnvelopingAlgebra D q} (hx : x ∈ gradedPiece D q c) :
    rescale D q s x = (∏ i ∈ c.support, (s i : K) ^ c i) • x := by
  simp only [rescale_eq_rescaleChar_smul s hx, TauCeti.GradedAlgebra.rescaleChar_apply,
    Units.val_zpow_eq_zpow_val]

/-- Two algebra homomorphisms out of `QuantizedEnvelopingAlgebra D q` which agree on every
homogeneous piece are equal. -/
theorem algHom_ext_of_gradedPiece {A : Type*} [Semiring A] [Algebra K A]
    {φ ψ : QuantizedEnvelopingAlgebra D q →ₐ[K] A}
    (h : ∀ c, ∀ x ∈ gradedPiece D q c, φ x = ψ x) : φ = ψ :=
  hom_ext (fun i => h _ _ (e_mem_gradedPiece i)) (fun i => h _ _ (f_mem_gradedPiece i))
    fun y => h _ _ (k_mem_gradedPiece y)

end GradedAlgebra

end TauCeti.QuantizedEnvelopingAlgebra
