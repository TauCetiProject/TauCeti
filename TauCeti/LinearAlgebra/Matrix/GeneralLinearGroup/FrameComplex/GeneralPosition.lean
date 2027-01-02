/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.Semilocal

/-!
# Tuples of vectors in general position

Vectors `v₁, …, v_p` of `Rⁿ` are in **general position** when any `r ≤ n` of them form a unimodular
frame. For `p ≤ n` this says that `(v₁, …, v_p)` is a frame. Tuples in general position may have
more than `n` entries, which frames cannot if `R` satisfies the rank condition (`RankCondition`),
for instance if it is commutative and nontrivial. The tuples in general position form a
`TauCeti.ColumnSystem`, the system `TauCeti.generalPositionSystem R n`, whose augmented chain
complex agrees with the complex of frames in degrees `≤ n`.

If finitely many tuples in general position with the same number of entries always have a common
vector prepending to each of them (`TauCeti.HasGeneralPositionVector`), this complex is exact in
every degree (`TauCeti.generalPositionSystem_chainComplex_exactAt`). This is the case over a
commutative ring with finitely many maximal ideals and infinite residue fields, for instance an
infinite field, and over every ring if `n ≤ 1`. The terms in degrees `n + 1` and `n + 2` then give
generators and, if the ring satisfies the rank condition, relations for the homology of the complex
of frames in degree `n`.

Over a commutative ring these terms are described up to the action of `GL_n(R)`:

* `GL_n(R)` acts freely on the `(n + 1)`-tuples in general position, and every orbit contains
  exactly one tuple `(e₁, …, eₙ, ∑ aᵢ eᵢ)` with `aᵢ ∈ Rˣ`
  (`TauCeti.standardGeneralPosition`). The `aᵢ` are the coordinates of the last vector in the basis
  formed by the first `n`, `TauCeti.generalPositionCoord`.
* An `(n + 2)`-tuple in general position is a translate of `(e₁, …, eₙ, ∑ aᵢ eᵢ, ∑ lᵢ aᵢ eᵢ)` with
  `aᵢ`, `lᵢ` and `lᵢ - lⱼ`, `i ≠ j`, in `Rˣ`. Its face omitting `eᵢ` has the coordinates
  `(a₁ (l₁ - lᵢ), …, aₙ (lₙ - lᵢ), lᵢ)`, with the entry `aᵢ (lᵢ - lᵢ)` omitted
  (`TauCeti.exists_units_generalPositionCoord_face_eq` and
  `TauCeti.exists_mem_generalPositionSystem_generalPositionCoord_face_eq`).

## Main definitions

* `TauCeti.generalPositionSystem R m`: the column system of tuples in general position.
* `TauCeti.HasGeneralPositionVector R m`: finitely many tuples in general position, with the same
  number of entries, have a common vector prepending to each of them.
* `TauCeti.standardGeneralPosition a`: the tuple `(e₁, …, eₙ, ∑ aᵢ eᵢ)`.
* `TauCeti.generalPositionCoord A`: the coordinates of the last vector of an `(n + 1)`-tuple in
  general position in the basis formed by the first `n`.

## Main results

* `TauCeti.generalPositionSystem_chainComplex_exactAt`: exactness of the augmented chain complex,
  if tuples in general position have common extensions.
* `TauCeti.exists_forall_mulVec_eq`: under the same hypothesis, some vector has unit coordinates in
  each of finitely many bases of `Rⁿ`.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
* Yu. P. Nesterenko and A. A. Suslin, *Homology of the full linear group over a local ring, and
  Milnor's K-theory*, Math. USSR-Izv. 34 (1990), 121–145, §3.
-/

public section

noncomputable section

open Matrix

namespace TauCeti

/-! ### The column system -/

section Ring

variable (R : Type*) [Ring R] (m : Type*) [Fintype m] [DecidableEq m]

/-- The tuples of vectors of `Rᵐ` in **general position**, any `r ≤ card m` of which form a
unimodular frame, as the columns of matrices with `GL m R` acting by left multiplication. -/
def generalPositionSystem : ColumnSystem (MonoidHom.id (GL m R)) where
  carrier p := {A | ∀ ⦃r : ℕ⦄, r ≤ Fintype.card m → ∀ s : Fin r → Fin p, Function.Injective s →
    A.submatrix id s ∈ unimodularFrames R m (Fin r)}
  submatrix_succAbove_mem _ hA _ hr _ hs := hA hr _ (Fin.succAbove_right_injective.comp hs)
  mul_mem g A hA r hr s hs := by
    rw [MonoidHom.id_apply, submatrix_mul _ _ id id s Function.bijective_id, submatrix_id_id]
    exact mul_mem_unimodularFrames g (hA hr s hs)

variable {R m} {p : ℕ}

theorem mem_generalPositionSystem_carrier_iff {A : Matrix m (Fin p) R} :
    A ∈ (generalPositionSystem R m).carrier p ↔
      ∀ ⦃r : ℕ⦄, r ≤ Fintype.card m → ∀ s : Fin r → Fin p, Function.Injective s →
        A.submatrix id s ∈ unimodularFrames R m (Fin r) :=
  Iff.rfl

/-- Choosing some of the vectors of a tuple in general position, without repetition and in any
order, gives a tuple in general position. -/
theorem submatrix_mem_generalPositionSystem_carrier {A : Matrix m (Fin p) R}
    (hA : A ∈ (generalPositionSystem R m).carrier p) {q : ℕ} {s : Fin q → Fin p}
    (hs : Function.Injective s) : A.submatrix id s ∈ (generalPositionSystem R m).carrier q :=
  fun _ hr _ ht ↦ hA hr _ (hs.comp ht)

/-- At most `card m` vectors of `Rᵐ` are in general position exactly when they form a frame. -/
theorem generalPositionSystem_carrier_eq_frameSystem_carrier_of_le (hp : p ≤ Fintype.card m) :
    (generalPositionSystem R m).carrier p = (frameSystem R m).carrier p := by
  ext A
  rw [frameSystem_carrier]
  exact ⟨fun h ↦ by simpa using h hp id Function.injective_id,
    fun h _ _ _ hs ↦ submatrix_mem_unimodularFrames h hs⟩

/-- At most `card m` vectors of `Rᵐ` are in general position exactly when they form a frame: the
membership form of `TauCeti.generalPositionSystem_carrier_eq_frameSystem_carrier_of_le`. -/
theorem mem_generalPositionSystem_carrier_iff_of_le (hp : p ≤ Fintype.card m)
    {A : Matrix m (Fin p) R} :
    A ∈ (generalPositionSystem R m).carrier p ↔ A ∈ unimodularFrames R m (Fin p) := by
  rw [generalPositionSystem_carrier_eq_frameSystem_carrier_of_le hp, frameSystem_carrier]

/-- The vectors of a unimodular frame are in general position. -/
theorem frameSystem_carrier_subset_generalPositionSystem_carrier (p : ℕ) :
    (frameSystem R m).carrier p ⊆ (generalPositionSystem R m).carrier p :=
  fun A hA _ _ _ hs ↦ submatrix_mem_unimodularFrames (by simpa using hA) hs

/-- If the columns of `A` other than the `i`-th are in general position, any choice of at most
`card m` columns which misses the `i`-th is a frame. -/
private theorem submatrix_mem_unimodularFrames_of_forall_ne {A : Matrix m (Fin (p + 1)) R}
    {i : Fin (p + 1)} (hA : A.submatrix id i.succAbove ∈ (generalPositionSystem R m).carrier p)
    {r : ℕ} (hr : r ≤ Fintype.card m) {s : Fin r → Fin (p + 1)} (hs : Function.Injective s)
    (hi : ∀ j, s j ≠ i) : A.submatrix id s ∈ unimodularFrames R m (Fin r) := by
  choose t ht using fun j ↦ Fin.exists_succAbove_eq (hi j)
  obtain rfl : i.succAbove ∘ t = s := funext ht
  exact hA hr t hs.of_comp

/-- More than `card m` vectors of `Rᵐ` are in general position as soon as they are after deleting
any one of them. -/
theorem mem_generalPositionSystem_carrier_succ_iff (hp : Fintype.card m ≤ p)
    {A : Matrix m (Fin (p + 1)) R} :
    A ∈ (generalPositionSystem R m).carrier (p + 1) ↔
      ∀ i : Fin (p + 1), A.submatrix id i.succAbove ∈ (generalPositionSystem R m).carrier p := by
  refine ⟨fun h i ↦ ColumnSystem.submatrix_succAbove_mem _ i h, fun h r hr s hs ↦ ?_⟩
  -- a choice of at most `card m` of the columns misses one of them
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, s j ≠ i := by
    by_contra! hsurj
    have := Fintype.card_le_of_surjective s hsurj
    simp only [Fintype.card_fin] at this
    omega
  exact submatrix_mem_unimodularFrames_of_forall_ne (h i) hr hs hi

end Ring

/-! ### Exactness -/

/-- A vector prepends to a tuple in general position as soon as the choices of at most `card m` of
the columns which contain the new one are frames. -/
private theorem of_vecCons_mem_generalPositionSystem_carrier {R : Type*} [Ring R] {m : Type*}
    [Fintype m] [DecidableEq m] {p : ℕ} {A : Matrix m (Fin p) R}
    (hA : A ∈ (generalPositionSystem R m).carrier p) {v : m → R}
    (h : ∀ ⦃r : ℕ⦄, r ≤ Fintype.card m → ∀ s : Fin r → Fin (p + 1), Function.Injective s →
      ∀ j, s j = 0 →
        (of fun r ↦ vecCons (v r) (A r)).submatrix id s ∈ unimodularFrames R m (Fin r)) :
    (of fun r ↦ vecCons (v r) (A r)) ∈ (generalPositionSystem R m).carrier (p + 1) := by
  intro r hr s hs
  by_cases h0 : ∃ j, s j = 0
  · obtain ⟨j, hj⟩ := h0
    exact h hr s hs j hj
  · -- the choice consists of columns of `A`
    push Not at h0
    refine submatrix_mem_unimodularFrames_of_forall_ne ?_ hr hs h0
    rwa [submatrix_zero_succAbove_of_vecCons]

/-- Vectors of `Rᵐ` in general position **have common extensions** if any finitely many tuples in
general position with the same number of entries admit a common vector `v` which prepends to each of
them as a tuple in general position. This holds over commutative rings with finitely many maximal
ideals and infinite residue fields (`TauCeti.HasGeneralPositionVector.of_finite_maximalSpectrum`),
in particular over infinite fields (`TauCeti.HasGeneralPositionVector.of_infinite_field`), and over
every ring if `m` has at most one element
(`TauCeti.HasGeneralPositionVector.of_subsingleton`). -/
class HasGeneralPositionVector (R : Type*) [Ring R] (m : Type*) [Fintype m] [DecidableEq m] :
    Prop where
  /-- Finitely many tuples in general position have a common vector prepending to each of them. -/
  exists_forall_vecCons_mem (R m) {p : ℕ} (S : Finset ((generalPositionSystem R m).carrier p)) :
    ∃ v : m → R, ∀ A ∈ S, (of fun r ↦ vecCons (v r) ((A : Matrix m (Fin p) R) r)) ∈
      (generalPositionSystem R m).carrier (p + 1)

/-- **Vectors in general position have common extensions** over a commutative ring with finitely
many maximal ideals and infinite residue fields. -/
instance HasGeneralPositionVector.of_finite_maximalSpectrum {R : Type*} [CommRing R]
    [Finite (MaximalSpectrum R)] [∀ 𝔪 : MaximalSpectrum R, Infinite (R ⧸ 𝔪.asIdeal)] {m : Type*}
    [Fintype m] [DecidableEq m] : HasGeneralPositionVector R m where
  exists_forall_vecCons_mem {p} S := by
    -- `v` has to prepend to every choice of fewer than `card m` columns of a member of `S`
    let ι := Σ (_ : S) (r : Fin (Fintype.card m)), {s : Fin r → Fin p // Function.Injective s}
    obtain ⟨v, hv⟩ := exists_forall_of_vecCons_mem_unimodularFrames (ι := ι) (p := fun x ↦ x.2.1)
      (fun x ↦ x.2.1.isLt) (A := fun x ↦ (x.1.val : Matrix m (Fin p) R).submatrix id x.2.2.val)
      fun x ↦ x.1.val.property x.2.1.isLt.le _ x.2.2.property
    refine ⟨v, fun A hA ↦ of_vecCons_mem_generalPositionSystem_carrier A.property
      fun r hr s hs j hj ↦ ?_⟩
    obtain _ | r := r
    · exact j.elim0
    -- the other columns chosen are the columns `t` of `A`
    choose t ht using fun i ↦ Fin.exists_succ_eq.2 fun h : s (j.succAbove i) = 0 ↦
      j.succAbove_ne i (hs (h.trans hj.symm))
    have ht' : Function.Injective t := .of_comp (f := Fin.succ) <| by
      simpa only [Function.comp_def, ht] using hs.comp Fin.succAbove_right_injective
    convert submatrix_mem_unimodularFrames (hv ⟨⟨A, hA⟩, ⟨r, hr⟩, t, ht'⟩)
      j.cycleRange.injective using 1
    ext a b
    cases b using Fin.succAboveCases j with
    | x => simp [hj]
    | p b => simp [← ht]

/-- Vectors of `Fᵐ` in general position have common extensions over every infinite field `F`. -/
instance HasGeneralPositionVector.of_infinite_field {F : Type*} [Field F] [Infinite F] {m : Type*}
    [Fintype m] [DecidableEq m] : HasGeneralPositionVector F m :=
  have (𝔪 : MaximalSpectrum F) : Infinite (F ⧸ 𝔪.asIdeal) :=
    .of_injective _ (Ideal.Quotient.mk 𝔪.asIdeal).injective
  .of_finite_maximalSpectrum

/-- For `m` with at most one element, vectors of `Rᵐ` in general position have common extensions
over every ring: the vector `1` prepends to all tuples in general position. -/
instance HasGeneralPositionVector.of_subsingleton {R : Type*} [Ring R] {m : Type*} [Fintype m]
    [DecidableEq m] [Subsingleton m] : HasGeneralPositionVector R m where
  exists_forall_vecCons_mem {p} S := by
    refine ⟨1, fun A _ ↦ of_vecCons_mem_generalPositionSystem_carrier A.property
      fun r hr s _ j hj ↦ ?_⟩
    -- the choice consists of the new column only
    have hr1 : r ≤ 1 := hr.trans (Fintype.card_le_one_iff_subsingleton.2 ‹_›)
    have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.2 hr1
    have : Nonempty m := Fintype.card_pos_iff.1 (j.pos.trans_le hr)
    obtain ⟨_⟩ := nonempty_unique m
    refine mem_unimodularFrames_iff.2 ⟨of fun _ _ ↦ 1, ?_⟩
    ext a b
    obtain rfl := Subsingleton.elim a j
    obtain rfl := Subsingleton.elim b a
    simp [Matrix.mul_apply, hj]

/-- **The complex of tuples in general position is exact**, in every degree, when tuples in general
position have common extensions. -/
theorem generalPositionSystem_chainComplex_exactAt {R : Type*} [Ring R] {m : Type*} [Fintype m]
    [DecidableEq m] [HasGeneralPositionVector R m] (k : Type*) [Ring k] (p : ℕ) :
    ((generalPositionSystem R m).chainComplex k).ExactAt p :=
  ColumnSystem.chainComplex_exactAt_of_exists_vecCons_mem _ k
    (HasGeneralPositionVector.exists_forall_vecCons_mem R m)

/-! ### Tuples with `n + 1` entries -/

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The vectors `e₁, …, eₙ, v` are in general position exactly when the entries of `v` are units. -/
theorem snocCol_one_mem_generalPositionSystem_carrier_iff {v : Fin n → R} :
    snocCol 1 v ∈ (generalPositionSystem R (Fin n)).carrier (n + 1) ↔ ∀ i, IsUnit (v i) := by
  have hU (i : Fin n) :
      updateCol 1 i v ∈ unimodularFrames R (Fin n) (Fin n) ↔ IsUnit (v i) := by
    rw [mem_unimodularFrames_iff_isUnit, isUnit_iff_isUnit_det, det_one_updateCol]
  refine ⟨fun h i ↦ (hU i).1 ?_, fun h ↦
    (mem_generalPositionSystem_carrier_succ_iff (by simp)).2 fun i ↦ ?_⟩
  · -- the columns `e₁, …, eₙ` with `eᵢ` replaced by `v` are a choice of `n` of the columns
    have hinj : Function.Injective fun k : Fin n ↦ if k = i then Fin.last n else k.castSucc := by
      intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i <;>
        simp_all [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
    convert h (by simp) _ hinj using 1
    ext a b
    by_cases hb : b = i <;> simp [hb]
  · rw [generalPositionSystem_carrier_eq_frameSystem_carrier_of_le (by simp), frameSystem_carrier]
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succAbove_last, snocCol_submatrix_castSucc]
      exact mem_unimodularFrames_iff_isUnit.2 isUnit_one
    | cast i =>
      -- deleting `eᵢ` leaves the columns `e₁, …, eₙ` with `eᵢ` replaced by `v`, reordered
      let t : Fin (n + 1) → Fin n := Fin.snoc id i
      have ht : Function.Injective (t ∘ i.castSucc.succAbove) := by
        have hlast : t ∘ (Fin.last n).succAbove = id := funext fun k ↦ by simp [t]
        exact Fin.injective_comp_succAbove_of_eq (p := Fin.last n) (by simp [t])
          (hlast ▸ Function.injective_id)
      convert submatrix_mem_unimodularFrames ((hU i).2 (h i)) ht using 1
      ext a b
      have hb := Fin.succAbove_ne i.castSucc b
      simp only [submatrix_apply, Function.comp_apply, id]
      generalize i.castSucc.succAbove b = y at *
      cases y using Fin.lastCases <;> simp_all [t]

/-- The tuple `(e₁, …, eₙ, ∑ aᵢ eᵢ)` of vectors of `Rⁿ` attached to units `a₁, …, aₙ`, which is in
general position. -/
def standardGeneralPosition (a : Fin n → Rˣ) :
    (generalPositionSystem R (Fin n)).carrier (n + 1) :=
  ⟨snocCol 1 fun r ↦ (a r : R),
    snocCol_one_mem_generalPositionSystem_carrier_iff.2 fun i ↦ (a i).isUnit⟩

@[simp]
theorem coe_standardGeneralPosition (a : Fin n → Rˣ) :
    (standardGeneralPosition a : Matrix (Fin n) (Fin (n + 1)) R) = snocCol 1 fun r ↦ (a r : R) :=
  (rfl)

/-- `GL_n(R)` acts freely on the tuples `g • (e₁, …, eₙ, ∑ aᵢ eᵢ)`, and the `aᵢ` are determined by
the orbit. -/
theorem smul_standardGeneralPosition_inj {g h : GL (Fin n) R} {a b : Fin n → Rˣ} :
    g • standardGeneralPosition a = h • standardGeneralPosition b ↔ g = h ∧ a = b := by
  refine ⟨fun H ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have H' := congrArg (Subtype.val (p := _)) H
  simp only [ColumnSystem.coe_smul, MonoidHom.id_apply, coe_standardGeneralPosition, mul_snocCol,
    Matrix.mul_one] at H'
  have hgh : g = h := Units.ext <| by
    ext r k
    simpa using congrFun₂ H' r k.castSucc
  subst hgh
  refine ⟨rfl, funext fun i ↦ Units.ext ?_⟩
  have hv : (g : Matrix (Fin n) (Fin n) R) *ᵥ (fun i ↦ (a i : R)) = g *ᵥ fun i ↦ (b i : R) := by
    ext r
    simpa using congrFun₂ H' r (Fin.last n)
  exact congrFun (mulVec_injective_of_isUnit g.isUnit hv) i

/-- Every `(n + 1)`-tuple of vectors of `Rⁿ` in general position is a translate of some
`(e₁, …, eₙ, ∑ aᵢ eᵢ)` with `aᵢ ∈ Rˣ`. -/
theorem exists_smul_standardGeneralPosition_eq
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) :
    ∃ (g : GL (Fin n) R) (a : Fin n → Rˣ), g • standardGeneralPosition a = A := by
  -- `g` has the first `n` vectors as columns
  obtain ⟨g, hg⟩ : IsUnit ((A : Matrix (Fin n) (Fin (n + 1)) R).submatrix id Fin.castSucc) :=
    mem_unimodularFrames_iff_isUnit.1 (A.property (by simp) _ (Fin.castSucc_injective n))
  have hA : (A : Matrix (Fin n) (Fin (n + 1)) R) = (g : Matrix (Fin n) (Fin n) R) *
      snocCol 1 ((g⁻¹ : GL (Fin n) R) *ᵥ
        fun r ↦ (A : Matrix (Fin n) (Fin (n + 1)) R) r (Fin.last n)) := by
    simp only [mul_snocCol, Matrix.mul_one, mulVec_mulVec, Units.mul_inv, one_mulVec]
    ext r k
    cases k using Fin.lastCases <;> simp [hg]
  have hv := (g⁻¹ • A).property
  rw [ColumnSystem.coe_smul, hA] at hv
  simp only [MonoidHom.id_apply, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
    snocCol_one_mem_generalPositionSystem_carrier_iff] at hv
  refine ⟨g, fun i ↦ (hv i).unit, Subtype.ext ?_⟩
  simpa only [ColumnSystem.coe_smul, MonoidHom.id_apply, coe_standardGeneralPosition,
    IsUnit.unit_spec] using hA.symm

/-- The coordinates of the last vector of an `(n + 1)`-tuple of vectors of `Rⁿ` in general position,
in the basis formed by the first `n`. They are units. -/
def generalPositionCoord (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) : Fin n → Rˣ :=
  (exists_smul_standardGeneralPosition_eq A).choose_spec.choose

/-- The coordinates of a translate of `(e₁, …, eₙ, ∑ aᵢ eᵢ)` are the `aᵢ`. -/
theorem generalPositionCoord_smul_standardGeneralPosition (g : GL (Fin n) R) (a : Fin n → Rˣ) :
    generalPositionCoord (g • standardGeneralPosition a) = a :=
  (smul_standardGeneralPosition_inj.1 (exists_smul_standardGeneralPosition_eq
    (g • standardGeneralPosition a)).choose_spec.choose_spec).right

@[simp]
theorem generalPositionCoord_standardGeneralPosition (a : Fin n → Rˣ) :
    generalPositionCoord (standardGeneralPosition a) = a := by
  simpa using generalPositionCoord_smul_standardGeneralPosition 1 a

@[simp]
theorem generalPositionCoord_smul (g : GL (Fin n) R)
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) :
    generalPositionCoord (g • A) = generalPositionCoord A := by
  obtain ⟨h, a, rfl⟩ := exists_smul_standardGeneralPosition_eq A
  rw [smul_smul, generalPositionCoord_smul_standardGeneralPosition,
    generalPositionCoord_smul_standardGeneralPosition]

/-- The coordinates of an `(n + 1)`-tuple in general position are the `aᵢ` for which its last vector
is the sum of the `aᵢ vᵢ`, for `v₁, …, vₙ` the other vectors. -/
theorem generalPositionCoord_eq_iff {A : (generalPositionSystem R (Fin n)).carrier (n + 1)}
    {a : Fin n → Rˣ} : generalPositionCoord A = a ↔
      (A : Matrix (Fin n) (Fin (n + 1)) R).submatrix id Fin.castSucc *ᵥ (fun i ↦ (a i : R)) =
        fun r ↦ (A : Matrix (Fin n) (Fin (n + 1)) R) r (Fin.last n) := by
  obtain ⟨g, b, rfl⟩ := exists_smul_standardGeneralPosition_eq A
  have hg : (g • standardGeneralPosition b : (generalPositionSystem R (Fin n)).carrier (n + 1)) =
      snocCol (g : Matrix (Fin n) (Fin n) R) (g *ᵥ fun i ↦ (b i : R)) := by
    simp
  rw [generalPositionCoord_smul_standardGeneralPosition, hg, snocCol_submatrix_castSucc]
  simp only [snocCol_apply_last]
  refine ⟨by rintro rfl; rfl, fun h ↦ funext fun i ↦ Units.ext ?_⟩
  exact (congrFun (mulVec_injective_of_isUnit g.isUnit h) i).symm

/-- The last vector of an `(n + 1)`-tuple in general position is the sum of the others, multiplied
by the coordinates. -/
theorem submatrix_castSucc_mulVec_generalPositionCoord
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) :
    (A : Matrix (Fin n) (Fin (n + 1)) R).submatrix id Fin.castSucc *ᵥ
        (fun i ↦ (generalPositionCoord A i : R)) =
      fun r ↦ (A : Matrix (Fin n) (Fin (n + 1)) R) r (Fin.last n) :=
  generalPositionCoord_eq_iff.1 rfl

/-- If tuples in general position have common extensions, there is a vector whose coordinates in
each of finitely many bases of `Rⁿ` are units. -/
theorem exists_forall_mulVec_eq [HasGeneralPositionVector R (Fin n)]
    (S : Finset ((generalPositionSystem R (Fin n)).carrier n)) :
    ∃ (v : Fin n → R) (a : (generalPositionSystem R (Fin n)).carrier n → Fin n → Rˣ),
      ∀ A ∈ S, (A : Matrix (Fin n) (Fin n) R) *ᵥ (fun i ↦ (a A i : R)) = v := by
  obtain ⟨v, hv⟩ := HasGeneralPositionVector.exists_forall_vecCons_mem R (Fin n) S
  refine ⟨v, ?_⟩
  suffices h : ∀ A : (generalPositionSystem R (Fin n)).carrier n, ∃ a : Fin n → Rˣ,
      A ∈ S → (A : Matrix (Fin n) (Fin n) R) *ᵥ (fun i ↦ (a i : R)) = v from
    ⟨fun A ↦ (h A).choose, fun A ↦ (h A).choose_spec⟩
  intro A
  by_cases hA : A ∈ S
  · -- moving `v` to the end
    have hsnoc : snocCol (A : Matrix (Fin n) (Fin n) R) v ∈
        (generalPositionSystem R (Fin n)).carrier (n + 1) := by
      convert submatrix_mem_generalPositionSystem_carrier (hv A hA)
        (finRotate (n + 1)).injective using 1
      ext i j
      cases j using Fin.lastCases <;> simp
    refine ⟨generalPositionCoord ⟨_, hsnoc⟩, fun _ ↦ ?_⟩
    have h := generalPositionCoord_eq_iff.1 (rfl : generalPositionCoord ⟨_, hsnoc⟩ = _)
    simpa [snocCol_submatrix_castSucc] using h
  · exact ⟨1, fun h ↦ (hA h).elim⟩

/-- Every `(n + 1)`-tuple in general position is a translate of the standard one with the same
coordinates. -/
theorem exists_smul_standardGeneralPosition_generalPositionCoord_eq
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) :
    ∃ g : GL (Fin n) R, g • standardGeneralPosition (generalPositionCoord A) = A := by
  obtain ⟨g, a, rfl⟩ := exists_smul_standardGeneralPosition_eq A
  exact ⟨g, by rw [generalPositionCoord_smul_standardGeneralPosition]⟩

/-! ### Tuples with `n + 2` entries -/

/-- The coordinates of `∑ lᵢ vᵢ eᵢ` in terms of `e₁, …, eₙ, ∑ vᵢ eᵢ` with `eᵢ` omitted. -/
private theorem submatrix_snocCol_one_mulVec (v l : Fin n → R) (i : Fin n) :
    (snocCol 1 v).submatrix id i.castSucc.succAbove *ᵥ
      i.castSucc.removeNth (Fin.snoc (fun k ↦ v k * (l k - l i)) (l i) : Fin (n + 1) → R) =
        fun r ↦ l r * v r := by
  funext r
  have h := Fin.sum_univ_succAbove (fun k : Fin (n + 1) ↦ snocCol 1 v r k *
    (Fin.snoc (fun k ↦ v k * (l k - l i)) (l i) : Fin (n + 1) → R) k) i.castSucc
  rw [Fin.sum_univ_castSucc] at h
  simp only [snocCol_apply_castSucc, snocCol_apply_last, Fin.snoc_castSucc, Fin.snoc_last, sub_self,
    mul_zero, zero_add, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  simp only [mulVec, dotProduct, Fin.removeNth_apply, submatrix_apply, id, ← h]
  ring

/-- Omitting `eᵢ` from `(e₁, …, eₙ, ∑ vᵢ eᵢ, ∑ lᵢ vᵢ eᵢ)`. -/
private theorem snocCol_snocCol_submatrix_castSucc_castSucc (v l : Fin n → R) (i : Fin n) :
    (snocCol (snocCol 1 v) fun r ↦ l r * v r).submatrix id i.castSucc.castSucc.succAbove =
      (snocCol 1 v).submatrix id i.castSucc.succAbove *
        snocCol 1 (i.castSucc.removeNth
          (Fin.snoc (fun k ↦ v k * (l k - l i)) (l i) : Fin (n + 1) → R)) := by
  rw [mul_snocCol, Matrix.mul_one, submatrix_snocCol_one_mulVec,
    snocCol_submatrix_castSucc_succAbove]

/-- Omitting `eᵢ` from `(e₁, …, eₙ, ∑ aᵢ eᵢ)` leaves an invertible matrix. -/
private theorem isUnit_submatrix_snocCol_one (a : Fin n → Rˣ) (i : Fin n) :
    IsUnit ((snocCol 1 fun r ↦ (a r : R)).submatrix id i.castSucc.succAbove) :=
  mem_unimodularFrames_iff_isUnit.1
    (snocCol_one_mem_generalPositionSystem_carrier_iff.2 (fun r ↦ (a r).isUnit) (by simp) _
      Fin.succAbove_right_injective)

private theorem coe_removeNth_snoc {a l : Fin n → Rˣ} {u : Fin n → Fin n → Rˣ}
    (hu : ∀ i k, k ≠ i → (u i k : R) = l k - l i) (i : Fin n) :
    (fun k ↦ ((i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ) k : Rˣ) : R)) =
      i.castSucc.removeNth (Fin.snoc (fun k ↦ (a k : R) * (l k - l i)) (l i) :
        Fin (n + 1) → R) := by
  funext k
  have hk := Fin.succAbove_ne i.castSucc k
  simp only [Fin.removeNth_apply]
  generalize i.castSucc.succAbove k = j at *
  cases j using Fin.lastCases with
  | last => simp
  | cast j => simp [hu i j fun h ↦ hk (congrArg _ h)]

private theorem snocCol_snocCol_submatrix_eq_smul {a l : Fin n → Rˣ} {u : Fin n → Fin n → Rˣ}
    (hu : ∀ i k, k ≠ i → (u i k : R) = l k - l i) (i : Fin n) :
    (snocCol (snocCol 1 fun r ↦ (a r : R)) fun r ↦ l r * a r).submatrix id
        i.castSucc.castSucc.succAbove =
      ((isUnit_submatrix_snocCol_one a i).unit • standardGeneralPosition
        (i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ)) :
          (generalPositionSystem R (Fin n)).carrier (n + 1)) := by
  rw [snocCol_snocCol_submatrix_castSucc_castSucc _ fun r ↦ (l r : R), ColumnSystem.coe_smul,
    MonoidHom.id_apply, coe_standardGeneralPosition, IsUnit.unit_spec, ← coe_removeNth_snoc hu]

/-- The coordinates of the faces of `(e₁, …, eₙ, ∑ aᵢ eᵢ, ∑ lᵢ aᵢ eᵢ)`. -/
private theorem generalPositionCoord_face_of_coe_eq {a l : Fin n → Rˣ} {u : Fin n → Fin n → Rˣ}
    (hu : ∀ i k, k ≠ i → (u i k : R) = l k - l i)
    {B : (generalPositionSystem R (Fin n)).carrier (n + 2)}
    (hB : (B : Matrix (Fin n) (Fin (n + 2)) R) =
      snocCol (snocCol 1 fun r ↦ (a r : R)) fun r ↦ l r * a r) :
    generalPositionCoord (ColumnSystem.face _ (Fin.last (n + 1)) B) = a ∧
      generalPositionCoord (ColumnSystem.face _ (Fin.last n).castSucc B) = l * a ∧
      ∀ i : Fin n, generalPositionCoord (ColumnSystem.face _ i.castSucc.castSucc B) =
        i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [show ColumnSystem.face _ (Fin.last (n + 1)) B = standardGeneralPosition a from
      Subtype.ext (by simp [hB]), generalPositionCoord_standardGeneralPosition]
  · rw [show ColumnSystem.face _ (Fin.last n).castSucc B = standardGeneralPosition (l * a) from
      Subtype.ext (by simp [hB]), generalPositionCoord_standardGeneralPosition]
  · have h : ColumnSystem.face _ i.castSucc.castSucc B = _ :=
      Subtype.ext <| (ColumnSystem.coe_face ..).trans <|
        (congrArg (submatrix · id _) hB).trans (snocCol_snocCol_submatrix_eq_smul hu i)
    rw [h, generalPositionCoord_smul_standardGeneralPosition]

/-- **The faces of an `(n + 2)`-tuple in general position.** For units `aᵢ` and `lᵢ` of `R` whose
differences `u i k = l k - l i`, `k ≠ i`, are units, some `(n + 2)`-tuple in general position has
faces with coordinates `a` (omitting the last vector), `l * a` (omitting the one before) and
`(a₁ (l₁ - lᵢ), …, aₙ (lₙ - lᵢ), lᵢ)` without its `i`-th entry (omitting the `i`-th vector). -/
theorem exists_mem_generalPositionSystem_generalPositionCoord_face_eq (a l : Fin n → Rˣ)
    (u : Fin n → Fin n → Rˣ)
    (hu : ∀ i k, k ≠ i → (u i k : R) = l k - l i) :
    ∃ B : (generalPositionSystem R (Fin n)).carrier (n + 2),
      generalPositionCoord (ColumnSystem.face _ (Fin.last (n + 1)) B) = a ∧
      generalPositionCoord (ColumnSystem.face _ (Fin.last n).castSucc B) = l * a ∧
      ∀ i : Fin n, generalPositionCoord (ColumnSystem.face _ i.castSucc.castSucc B) =
        i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ) := by
  refine ⟨⟨snocCol (snocCol 1 fun r ↦ (a r : R)) fun r ↦ l r * a r, ?_⟩,
    generalPositionCoord_face_of_coe_eq hu rfl⟩
  refine (mem_generalPositionSystem_carrier_succ_iff (by simp)).2 fun i ↦ ?_
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succAbove_last, snocCol_submatrix_castSucc]
    exact snocCol_one_mem_generalPositionSystem_carrier_iff.2 fun r ↦ (a r).isUnit
  | cast i =>
    cases i using Fin.lastCases with
    | last =>
      simpa using (standardGeneralPosition (l * a)).property
    | cast i =>
      rw [snocCol_snocCol_submatrix_eq_smul hu]
      exact Subtype.prop _

/-- **The faces of an `(n + 2)`-tuple in general position**, converse to
`TauCeti.exists_mem_generalPositionSystem_generalPositionCoord_face_eq`: the coordinates of the
faces of every `(n + 2)`-tuple in general position have the form described there. -/
theorem exists_units_generalPositionCoord_face_eq
    (B : (generalPositionSystem R (Fin n)).carrier (n + 2)) :
    ∃ (a l : Fin n → Rˣ) (u : Fin n → Fin n → Rˣ), (∀ i k, k ≠ i → (u i k : R) = l k - l i) ∧
      generalPositionCoord (ColumnSystem.face _ (Fin.last (n + 1)) B) = a ∧
      generalPositionCoord (ColumnSystem.face _ (Fin.last n).castSucc B) = l * a ∧
      ∀ i : Fin n, generalPositionCoord (ColumnSystem.face _ i.castSucc.castSucc B) =
        i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ) := by
  -- translate the first `n + 1` vectors to `(e₁, …, eₙ, ∑ aᵢ eᵢ)`
  obtain ⟨g, a, hg⟩ := exists_smul_standardGeneralPosition_eq
    (ColumnSystem.face _ (Fin.last (n + 1)) B)
  obtain ⟨B, rfl⟩ : ∃ B', g • B' = B := ⟨g⁻¹ • B, smul_inv_smul g B⟩
  rw [ColumnSystem.face_smul, smul_left_cancel_iff] at hg
  simp only [ColumnSystem.face_smul, generalPositionCoord_smul]
  let w (r : Fin n) : R := (B : Matrix (Fin n) (Fin (n + 2)) R) r (Fin.last (n + 1))
  have hB : (B : Matrix (Fin n) (Fin (n + 2)) R) = snocCol (snocCol 1 fun r ↦ (a r : R)) w := by
    ext r k
    cases k using Fin.lastCases with
    | last => simp [w]
    | cast k => simpa using (congrFun₂ (congrArg (Subtype.val (p := _)) hg) r k).symm
  -- omitting the last but one vector shows that the coordinates of the last one are units
  have hw : ∀ i, IsUnit (w i) := snocCol_one_mem_generalPositionSystem_carrier_iff.1 <| by
    simpa [hB] using ColumnSystem.submatrix_succAbove_mem _ (Fin.last n).castSucc B.property
  let l (i : Fin n) : Rˣ := (hw i).unit * (a i)⁻¹
  have hl : w = fun r ↦ (l r : R) * a r := by
    funext r
    simp [l]
  -- omitting the `i`-th vector shows that the `l k - l i` are units
  have hu (i k : Fin n) (hk : k ≠ i) : IsUnit ((l k : R) - l i) := by
    have h := ColumnSystem.submatrix_succAbove_mem _ i.castSucc.castSucc B.property
    rw [hB, hl, snocCol_snocCol_submatrix_castSucc_castSucc _ fun r ↦ (l r : R)] at h
    have h' := ColumnSystem.mul_mem _ (isUnit_submatrix_snocCol_one a i).unit⁻¹ h
    simp only [MonoidHom.id_apply, ← Matrix.mul_assoc, IsUnit.val_inv_mul, Matrix.one_mul,
      snocCol_one_mem_generalPositionSystem_carrier_iff] at h'
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (x := k.castSucc) (y := i.castSucc)
      fun h ↦ hk (Fin.castSucc_injective _ h)
    have := h' j
    rw [Fin.removeNth_apply, hj, Fin.snoc_castSucc] at this
    exact isUnit_of_mul_isUnit_right this
  exact ⟨a, l, fun i k ↦ if hk : k ≠ i then (hu i k hk).unit else 1,
    fun i k hk ↦ by simp [hk],
    generalPositionCoord_face_of_coe_eq (fun i k hk ↦ by simp [hk]) (hB.trans (by rw [hl]))⟩

end TauCeti
