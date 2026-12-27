/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import TauCeti.CategoryTheory.Triangulated.HomExact

/-!
# Harder–Narasimhan filtrations and slicings

Let `C` be a pretriangulated category and `P : ℝ → ObjectProperty C` a family of properties of
objects, indexed by real phases. A *Harder–Narasimhan filtration* of `E : C` with respect to `P`
is a chain `0 = E₀ → E₁ → ⋯ → Eₙ ≅ E` whose steps extend to distinguished triangles
`Eᵢ₋₁ → Eᵢ → Aᵢ → Eᵢ₋₁⟦1⟧` with nonzero factors `Aᵢ ∈ P(φᵢ)` and strictly decreasing phases
`φ₁ > ⋯ > φₙ`. A *slicing* of `C` (Bridgeland, *Stability conditions on triangulated
categories*, Definition 3.3) is such a family, with each `P φ` closed under isomorphisms and
containing the zero objects, satisfying `X⟦1⟧ ∈ P (φ + 1) ↔ X ∈ P φ`, with no nonzero morphisms from
an object of `P φ₁` to an object of `P φ₂` when `φ₁ > φ₂`, and such that every object has a
Harder–Narasimhan filtration.

Slicings are the phase data of Bridgeland stability conditions: the slices `P φ` are the
semistable objects of phase `φ`.

## Main definitions

* `TauCeti.HNFiltration P E`: Harder–Narasimhan filtrations of `E` with respect to `P`.
* `TauCeti.HNFiltration.ofIso`, `TauCeti.HNFiltration.shift`: transport of filtrations along
  isomorphisms and along shifts by integers, the latter adding the integer to every phase.
* `TauCeti.HNFiltration.ofIsZero`, `TauCeti.HNFiltration.single`: the filtration of a zero
  object with no factors, and the filtration of a nonzero object of `P φ` with one factor.
* `TauCeti.HNFiltration.snoc`: the extension of a filtration of `E` by one more step `E → E'`
  whose factor has a phase smaller than every phase of the filtration.
* `TauCeti.HNFiltration.truncate`: the truncation of a filtration at a step `Eₖ`, a filtration
  of `Eₖ` with the first `k` factors.
* `TauCeti.HNFiltration.mapPhase`: a filtration with its phases moved along a map that is strictly
  increasing on them, as a filtration for a family that contains each factor at its new phase.
* `TauCeti.HNFiltration.ι`: the map `Eᵢ → E` from a step of a filtration to the filtered object.
* `TauCeti.Slicing C`: slicings of `C`.

## Main results

* `TauCeti.HNFiltration.exists_n_eq_zero_iff`: an object has a Harder–Narasimhan filtration with
  no factors exactly when it is zero.
* `TauCeti.HNFiltration.exists_castSucc_lt_iff_lt_phase`: every filtration has a step separating
  its factors of phase greater than a given `φ` from those of phase at most `φ`.
* `TauCeti.HNFiltration.comp_ι_injective`: postcomposition with `Eᵢ → E` is injective on maps
  from an object with no nonzero map to `Aⱼ⟦-1⟧` for any factor `Aⱼ` with `i ≤ j`.
* `TauCeti.Slicing.ext`: a slicing is determined by its slices.
* `TauCeti.Slicing.shift_int_iff`: `P (φ + n) (X⟦n⟧) ↔ P φ X` for every integer `n`, and its
  form `TauCeti.Slicing.shift_P` as an equality of properties of objects.
* `TauCeti.Slicing.isZero_of_forall_P_isZero`: if the slices contain only zero objects, every
  object is zero; so the family of zero objects is a slicing only of a category whose objects are
  all zero.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  Definition 3.3.
* Arend Bayer, *A short proof of the deformation property of Bridgeland stability conditions*,
  Math. Ann. 375 (2019), Definition 2.1.
-/

@[expose] public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A Harder–Narasimhan filtration of `E` with respect to a family `P : ℝ → ObjectProperty C`
of phase slices: a chain `0 = E₀ → E₁ → ⋯ → Eₙ ≅ E` in which each map `Eᵢ → Eᵢ₊₁` extends to a
distinguished triangle `Eᵢ → Eᵢ₊₁ → Aᵢ → Eᵢ⟦1⟧` whose third vertex `Aᵢ` is nonzero and lies in
`P (phase i)`, with strictly decreasing phases (Bridgeland, Definition 3.3(c); Bayer,
Definition 2.1(3)). The zero object has the filtration with `n = 0`
(`TauCeti.HNFiltration.ofIsZero`). -/
structure HNFiltration (P : ℝ → ObjectProperty C) (E : C) where
  /-- The number of factors. -/
  n : ℕ
  /-- The filtration steps `E₀, …, Eₙ`. -/
  obj : Fin (n + 1) → C
  isZero_obj_zero : IsZero (obj 0)
  /-- The last step is isomorphic to `E`. -/
  isoTop : obj (Fin.last n) ≅ E
  /-- The maps `Eᵢ → Eᵢ₊₁`. -/
  mor : ∀ i : Fin n, obj i.castSucc ⟶ obj i.succ
  /-- The factors `Aᵢ`, the third vertices of the triangles. -/
  factor : Fin n → C
  /-- The phase of the `i`-th factor. -/
  phase : Fin n → ℝ
  phase_strictAnti : StrictAnti phase
  exists_distTriang : ∀ i : Fin n, ∃ (g : obj i.succ ⟶ factor i)
    (h : factor i ⟶ (obj i.castSucc)⟦(1 : ℤ)⟧), Triangle.mk (mor i) g h ∈ distTriang C
  not_isZero_factor : ∀ i : Fin n, ¬ IsZero (factor i)
  mem_factor : ∀ i : Fin n, P (phase i) (factor i)

namespace HNFiltration

variable {P : ℝ → ObjectProperty C} {E E' A : C}

/-- Transport of a Harder–Narasimhan filtration along an isomorphism `E ≅ E'`: the steps,
factors and phases are unchanged. -/
@[simps]
def ofIso (F : HNFiltration P E) (e : E ≅ E') : HNFiltration P E' where
  __ := F
  isoTop := F.isoTop ≪≫ e

/-- The phases of `F.ofIso e` are those of `F`. -/
@[simp]
lemma range_ofIso_phase (F : HNFiltration P E) (e : E ≅ E') :
    Set.range (F.ofIso e).phase = Set.range F.phase :=
  (rfl)

/-- The Harder–Narasimhan filtration of a zero object, with no factors. -/
@[simps n obj isoTop]
def ofIsZero (hE : IsZero E) : HNFiltration P E where
  n := 0
  obj _ := E
  isZero_obj_zero := hE
  isoTop := Iso.refl E
  mor i := i.elim0
  factor i := i.elim0
  phase i := i.elim0
  phase_strictAnti i := i.elim0
  exists_distTriang i := i.elim0
  not_isZero_factor i := i.elim0
  mem_factor i := i.elim0

/-- An object with a Harder–Narasimhan filtration without factors is zero. -/
lemma isZero_of_n_eq_zero (F : HNFiltration P E) (hF : F.n = 0) : IsZero E := by
  have h : Fin.last F.n = 0 := Fin.ext (by simp [hF])
  have h' : IsZero (F.obj (Fin.last F.n)) := by
    rw [h]
    exact F.isZero_obj_zero
  exact h'.of_iso F.isoTop.symm

/-- An object has a Harder–Narasimhan filtration without factors exactly when it is zero. -/
lemma exists_n_eq_zero_iff : (∃ F : HNFiltration P E, F.n = 0) ↔ IsZero E :=
  ⟨fun ⟨F, hF⟩ ↦ F.isZero_of_n_eq_zero hF, fun hE ↦ ⟨ofIsZero hE, rfl⟩⟩

-- The body is not exposed, so the rewrite rules are written by hand rather than by `@[simps]`;
-- they are stated at the indices of the filtration `single hA hA'`, which `@[simps]` would state
-- at `Fin 2` and `Fin 1`
/-- The Harder–Narasimhan filtration `0 → A` of a nonzero object `A` of `P φ`, with the single
factor `A` of phase `φ`. -/
@[no_expose]
noncomputable def single {φ : ℝ} {A : C} (hA : P φ A) (hA' : ¬ IsZero A) : HNFiltration P A where
  n := 1
  obj := ![0, A]
  isZero_obj_zero := isZero_zero C
  isoTop := Iso.refl A
  mor _ := 0
  factor _ := A
  phase _ := φ
  phase_strictAnti := Subsingleton.strictAnti _
  exists_distTriang i := by
    obtain rfl := Subsingleton.elim i 0
    -- The vertices `![0, A] (Fin.castSucc 0)` and `![0, A] (Fin.succ 0)` are `0` and `A`.
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨𝟙 A, 0, contractible_distinguished₁ A⟩
  not_isZero_factor _ := hA'
  mem_factor _ := hA

section single

variable {φ : ℝ} (hA : P φ A) (hA' : ¬ IsZero A)

/-- The one-factor filtration has one factor. -/
@[simp]
lemma single_n : (single hA hA').n = 1 :=
  (rfl)

/-- The steps of `single hA hA'` at its own indices: the step at
`j : Fin ((single hA hA').n + 1)` is the entry of `![0, A]` at `j`, with `j` carried to `Fin 2`
along `HNFiltration.single_n`. -/
-- `low`, so that `simp` rewrites the steps at `j.castSucc`, `1` and `⊤` by `single_obj_castSucc`,
-- `single_obj_one` and `single_obj_top`, whose indices the `Fin.cast` would hide, and the step at
-- `j.succ` by `single_obj_succ`
@[simp low]
lemma single_obj (j : Fin ((single hA hA').n + 1)) :
    (single hA hA').obj j = ![0, A] (j.cast (congrArg (· + 1) (single_n hA hA'))) :=
  -- the steps of `single hA hA'` are `![0, A]`, by definition, with `n := 1`
  (rfl)

/-- The map `E₀ → E₁` of `single hA hA'` at its own index is zero. -/
@[simp]
lemma single_mor (j : Fin (single hA hA').n) : (single hA hA').mor j = 0 :=
  -- the maps of `single hA hA'` are zero, by definition, with `n := 1`
  (rfl)

/-- The isomorphism `E₁ ≅ A` of `single hA hA'` is the identity of `A`, with the top step of
`single hA hA'` identified with `A` by `HNFiltration.single_obj`. -/
@[simp]
lemma single_isoTop : (single hA hA').isoTop = eqToIso (by simp) :=
  -- the `eqToIso` is the identity and `(single hA hA').isoTop` is `Iso.refl A`, by definition of
  -- `single`, whose top step `![0, A] (Fin.last 1)` is `A` with `n := 1`
  (rfl)

/-- The factor of `single hA hA'` at its own index is `A`. -/
@[simp]
lemma single_factor (j : Fin (single hA hA').n) : (single hA hA').factor j = A :=
  (rfl)

/-- The phase of `single hA hA'` at its own index is `φ`. -/
@[simp]
lemma single_phase (j : Fin (single hA hA').n) : (single hA hA').phase j = φ :=
  (rfl)

/-- The one-factor filtration of a nonzero object has a factor. -/
instance : NeZero (single hA hA').n :=
  ⟨by simp⟩

/-- The step of `single hA hA'` before its factor is the zero object `0`. -/
@[simp]
lemma single_obj_castSucc (j : Fin (single hA hA').n) : (single hA hA').obj j.castSucc = 0 := by
  obtain rfl : j = 0 := Fin.ext (by simpa using j.isLt)
  simp

/-- The step of `single hA hA'` after its factor is `A`. -/
@[simp]
lemma single_obj_succ (j : Fin (single hA hA').n) : (single hA hA').obj j.succ = A := by
  rw [single_obj, Fin.cast_succ_eq]
  simp

/-- The step `E₁` of `single hA hA'`, after its factor, is `A`. -/
@[simp]
lemma single_obj_one : (single hA hA').obj 1 = A := by
  simpa using single_obj_succ hA hA' 0

/-- The top step of `single hA hA'`, at the index `⊤`, is `A`. -/
@[simp]
lemma single_obj_top : (single hA hA').obj ⊤ = A := by
  rw [← Fin.succ_top]
  exact single_obj_succ hA hA' ⊤

end single

/-- The step `E₁` of a Harder–Narasimhan filtration with a factor is isomorphic to the first
factor `A₀`. -/
lemma nonempty_iso_obj_one_factor_zero (F : HNFiltration P E) [NeZero F.n] :
    Nonempty (F.obj (0 : Fin F.n).succ ≅ F.factor 0) := by
  obtain ⟨g, h, hT⟩ := F.exists_distTriang 0
  have h₀ : IsZero (F.obj (0 : Fin F.n).castSucc) := by
    rw [Fin.castSucc_zero]
    exact F.isZero_obj_zero
  have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).1 h₀
  exact ⟨asIso g⟩

/-- Every Harder–Narasimhan filtration of a nonzero object has a factor. -/
lemma n_pos (F : HNFiltration P E) (hE : ¬ IsZero E) : 0 < F.n :=
  Nat.pos_of_ne_zero fun h ↦ hE (F.isZero_of_n_eq_zero h)

/-- An object with a Harder–Narasimhan filtration for a family `P` whose members contain only zero
objects is zero. -/
lemma isZero_of_forall_isZero (F : HNFiltration P E) (h : ∀ φ X, P φ X → IsZero X) : IsZero E :=
  F.isZero_of_n_eq_zero <| Nat.eq_zero_of_not_pos fun hn ↦
    F.not_isZero_factor ⟨0, hn⟩ (h _ _ (F.mem_factor _))

/-- Every phase of a Harder–Narasimhan filtration is at most the first phase `φ₀`. -/
lemma phase_le_phase_zero (F : HNFiltration P E) [NeZero F.n] (j : Fin F.n) :
    F.phase j ≤ F.phase 0 :=
  F.phase_strictAnti.antitone (Fin.zero_le j)

/-- The last phase `φₙ₋₁` of a Harder–Narasimhan filtration, at the last index `⊤`, is at most
every phase. -/
lemma phase_last_le_phase (F : HNFiltration P E) [NeZero F.n] (j : Fin F.n) :
    F.phase ⊤ ≤ F.phase j :=
  F.phase_strictAnti.antitone le_top

/-- The isomorphism `Eₙ ≅ E` of the top step of a Harder–Narasimhan filtration with a factor,
with `Eₙ` indexed as the step after the last factor index `⊤`. -/
@[simps!]
def isoSuccTop (F : HNFiltration P E) [NeZero F.n] : F.obj (⊤ : Fin F.n).succ ≅ E :=
  eqToIso (congrArg F.obj (by rw [Fin.succ_top, Fin.top_eq_last])) ≪≫ F.isoTop

section ι

variable (F : HNFiltration P E)

/-- The map `Eᵢ → E` from the step `Eᵢ` of a Harder–Narasimhan filtration to the filtered object:
the composite of the maps `Eᵢ → Eᵢ₊₁ → ⋯ → Eₙ` and of the isomorphism `Eₙ ≅ E`. -/
@[no_expose]
def ι (i : Fin (F.n + 1)) : F.obj i ⟶ E :=
  Fin.reverseInduction (motive := fun i ↦ F.obj i ⟶ E) F.isoTop.hom (fun i f ↦ F.mor i ≫ f) i

/-- `Eᵢ → E` is defined by descending induction from `Eₙ ≅ E`, through the maps `Eᵢ → Eᵢ₊₁`. -/
lemma ι_def (i : Fin (F.n + 1)) :
    F.ι i =
      Fin.reverseInduction (motive := fun i ↦ F.obj i ⟶ E) F.isoTop.hom (fun i f ↦ F.mor i ≫ f) i :=
  (rfl)

/-- The map from the last step `Eₙ` to `E` is the isomorphism `Eₙ ≅ E`. -/
@[simp]
lemma ι_last : F.ι (Fin.last F.n) = F.isoTop.hom := by
  rw [ι_def, Fin.reverseInduction_last]

/-- The map `Eᵢ → E` is `Eᵢ → Eᵢ₊₁` followed by `Eᵢ₊₁ → E`. -/
@[reassoc (attr := simp)]
lemma mor_ι (i : Fin F.n) : F.mor i ≫ F.ι i.succ = F.ι i.castSucc := by
  rw [ι_def, ι_def, Fin.reverseInduction_castSucc]

/-- Postcomposition with the map `Eᵢ → E` from a step of a Harder–Narasimhan filtration is
injective on maps from an object `W` with no nonzero map to `Aⱼ⟦-1⟧` for any factor `Aⱼ` with
`i ≤ j`. -/
theorem comp_ι_injective (i : Fin (F.n + 1)) {W : C}
    (hW : ∀ j : Fin F.n, i ≤ j.castSucc → ∀ f : W ⟶ (F.factor j)⟦(-1 : ℤ)⟧, f = 0) :
    Function.Injective fun f : W ⟶ F.obj i ↦ f ≫ F.ι i := by
  induction i using Fin.reverseInduction with
  | last =>
    intro f₁ f₂ h
    simpa using h
  | cast i ih =>
    have h₁ := ih fun j hj ↦ hW j (Fin.castSucc_le_succ i |>.trans hj)
    obtain ⟨g, k, hT⟩ := F.exists_distTriang i
    have h₂ := Triangle.comp_mor₁_injective _ hT (by simpa using hW i le_rfl)
    simpa [Function.comp_def] using h₁.comp h₂

end ι

-- Only `n` is generated: the rewrite rules for the other fields (`shift_obj`, `shift_factor`,
-- `shift_mor`, `shift_isoTop`, `shift_phase_eq_add`) are stated at the indices of the shifted
-- filtration, which `@[simps]` would state at the indices of `F`
/-- Transport of a Harder–Narasimhan filtration of `E` to one of `E⟦a⟧` for an integer `a`,
when `P φ X` implies `P (φ + a) (X⟦a⟧)`: the steps and factors are shifted by `a`, the phases
are increased by `a`, and the maps are shifted by `a` and multiplied by the sign `(-1) ^ a` of
Mathlib's shift of triangles (`CategoryTheory.Pretriangulated.Triangle.shiftFunctor`). -/
@[simps n]
def shift (F : HNFiltration P E) (a : ℤ) (hP : ∀ (φ : ℝ) (X : C), P φ X → P (φ + a) (X⟦a⟧)) :
    HNFiltration P (E⟦a⟧) where
  n := F.n
  obj i := (F.obj i)⟦a⟧
  isZero_obj_zero := (shiftFunctor C a).map_isZero F.isZero_obj_zero
  isoTop := (shiftFunctor C a).mapIso F.isoTop
  mor i := a.negOnePow • (F.mor i)⟦a⟧'
  factor i := (F.factor i)⟦a⟧
  phase i := F.phase i + a
  phase_strictAnti _ _ hij := add_lt_add_left (F.phase_strictAnti hij) _
  exists_distTriang i := by
    obtain ⟨g, h, hT⟩ := F.exists_distTriang i
    have hT' := Triangle.shift_distinguished _ hT a
    rw [Triangle.shiftFunctor_eq, Triangle.shiftFunctor_obj] at hT'
    exact ⟨a.negOnePow • g⟦a⟧', a.negOnePow • h⟦a⟧' ≫ (shiftFunctorComm C 1 a).hom.app _, hT'⟩
  not_isZero_factor i h :=
    F.not_isZero_factor i (IsZero.of_full_of_faithful_of_isZero (shiftFunctor C a) _ h)
  mem_factor i := hP _ _ (F.mem_factor i)

/-- The steps of `F.shift a hP` at its own indices: the step at `j : Fin ((F.shift a hP).n + 1)`
is `Eⱼ⟦a⟧`, with `j` carried to `Fin (F.n + 1)` along `HNFiltration.shift_n`. -/
@[simp]
lemma shift_obj (F : HNFiltration P E) (a : ℤ)
    (hP : ∀ (φ : ℝ) (X : C), P φ X → P (φ + a) (X⟦a⟧)) (j : Fin ((F.shift a hP).n + 1)) :
    (F.shift a hP).obj j = (F.obj (j.cast (congrArg (· + 1) (F.shift_n a hP))))⟦a⟧ :=
  (rfl)

/-- The factors of `F.shift a hP` at its own indices: the factor at `j : Fin (F.shift a hP).n` is
`Aⱼ⟦a⟧`, with `j` carried to `Fin F.n` along `HNFiltration.shift_n`. -/
@[simp]
lemma shift_factor (F : HNFiltration P E) (a : ℤ)
    (hP : ∀ (φ : ℝ) (X : C), P φ X → P (φ + a) (X⟦a⟧)) (j : Fin (F.shift a hP).n) :
    (F.shift a hP).factor j = (F.factor (j.cast (F.shift_n a hP)))⟦a⟧ :=
  (rfl)

/-- The maps of `F.shift a hP` at its own indices: the map at `j : Fin (F.shift a hP).n` is
`(-1) ^ a • fⱼ⟦a⟧`, with `j` carried to `Fin F.n` along `HNFiltration.shift_n` and its source and
target identified by `HNFiltration.shift_obj`. -/
@[simp]
lemma shift_mor (F : HNFiltration P E) (a : ℤ)
    (hP : ∀ (φ : ℝ) (X : C), P φ X → P (φ + a) (X⟦a⟧)) (j : Fin (F.shift a hP).n) :
    (F.shift a hP).mor j = eqToHom (X := (F.shift a hP).obj j.castSucc) (by simp) ≫
      (a.negOnePow • (F.mor (j.cast (F.shift_n a hP)))⟦a⟧') ≫
        eqToHom (Y := (F.shift a hP).obj j.succ) (by simp) :=
  -- both `eqToHom`s are identities and `(F.shift a hP).mor j` is the shifted map, by definition
  -- of `shift`
  (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- The isomorphism `Eₙ⟦a⟧ ≅ E⟦a⟧` of `F.shift a hP` is the shift of `Eₙ ≅ E`, with the top step
of `F.shift a hP` identified by `HNFiltration.shift_obj`. -/
@[simp]
lemma shift_isoTop (F : HNFiltration P E) (a : ℤ)
    (hP : ∀ (φ : ℝ) (X : C), P φ X → P (φ + a) (X⟦a⟧)) :
    (F.shift a hP).isoTop = eqToIso (by simp) ≪≫ (shiftFunctor C a).mapIso F.isoTop :=
  -- the `eqToIso` is the identity and `(F.shift a hP).isoTop` is the shifted isomorphism, by
  -- definition of `shift`
  Iso.ext (Category.id_comp _).symm

/-- The phases of `F.shift a hP` at its own indices: the phase at `j : Fin (F.shift a hP).n` is
`φⱼ + a`, with `j` carried to `Fin F.n` along `HNFiltration.shift_n`. -/
@[simp]
lemma shift_phase_eq_add (F : HNFiltration P E) (a : ℤ)
    (hP : ∀ (φ : ℝ) (X : C), P φ X → P (φ + a) (X⟦a⟧)) (j : Fin (F.shift a hP).n) :
    (F.shift a hP).phase j = F.phase (j.cast (F.shift_n a hP)) + a :=
  (rfl)

/-- The phases of `F.shift a hP` are those of `F`, increased by `a`. -/
@[simp]
lemma range_shift_phase (F : HNFiltration P E) (a : ℤ)
    (hP : ∀ (φ : ℝ) (X : C), P φ X → P (φ + a) (X⟦a⟧)) :
    Set.range (F.shift a hP).phase = (· + (a : ℝ)) '' Set.range F.phase :=
  Set.range_comp (· + (a : ℝ)) F.phase

/-- A shifted filtration has a factor whenever the original filtration has a factor. -/
instance (F : HNFiltration P E) [NeZero F.n] (a : ℤ)
    (hP : ∀ (φ : ℝ) (X : C), P φ X → P (φ + a) (X⟦a⟧)) : NeZero (F.shift a hP).n :=
  ⟨by simpa using NeZero.ne F.n⟩

/-- The extension of a Harder–Narasimhan filtration `0 = E₀ → ⋯ → Eₙ ≅ E` of `E` by one step
`E → E'`, along a distinguished triangle `E → E' → A → E⟦1⟧` whose third vertex `A` is nonzero
and lies in `P φ` for a phase `φ` smaller than every phase of the filtration: the filtration
`0 = E₀ → ⋯ → Eₙ → E'` of `E'`, with the factors of `F` followed by `A`. -/
@[simps n obj isoTop factor phase]
def snoc (F : HNFiltration P E) {φ : ℝ} (f : E ⟶ E') (g : E' ⟶ A)
    (h : A ⟶ E⟦(1 : ℤ)⟧) (hT : Triangle.mk f g h ∈ distTriang C) (hA : P φ A)
    (hA' : ¬ IsZero A) (hφ : ∀ i, φ < F.phase i) : HNFiltration P E' where
  n := F.n + 1
  obj := Fin.snoc (α := fun _ ↦ C) F.obj E'
  isZero_obj_zero := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    exact F.isZero_obj_zero
  isoTop := eqToIso (Fin.snoc_last (α := fun _ ↦ C) _ _)
  mor := Fin.lastCases (motive := fun i ↦ Fin.snoc (α := fun _ ↦ C) F.obj E' i.castSucc ⟶
      Fin.snoc (α := fun _ ↦ C) F.obj E' i.succ)
    (eqToHom (Fin.snoc_castSucc (α := fun _ ↦ C) _ _ _) ≫ F.isoTop.hom ≫ f ≫
      eqToHom (by rw [Fin.succ_last, Fin.snoc_last]))
    (fun i ↦ eqToHom (Fin.snoc_castSucc (α := fun _ ↦ C) _ _ _) ≫ F.mor i ≫
      eqToHom (by rw [Fin.succ_castSucc, Fin.snoc_castSucc]))
  factor := Fin.snoc (α := fun _ ↦ C) F.factor A
  phase := Fin.snoc (α := fun _ ↦ ℝ) F.phase φ
  phase_strictAnti i j hij := by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt hij)
    rcases j.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
    · simpa using F.phase_strictAnti (Fin.castSucc_lt_castSucc_iff.mp hij)
    · simpa using hφ i
  exists_distTriang i := by
    induction i using Fin.lastCases with
    | last =>
      have e₁ : Fin.snoc (α := fun _ ↦ C) F.obj E' (Fin.last F.n).castSucc =
          F.obj (Fin.last F.n) := Fin.snoc_castSucc ..
      have e₂ : Fin.snoc (α := fun _ ↦ C) F.obj E' (Fin.last F.n).succ = E' := by
        rw [Fin.succ_last, Fin.snoc_last]
      have e₃ : Fin.snoc (α := fun _ ↦ C) F.factor A (Fin.last F.n) = A := Fin.snoc_last ..
      rw [Fin.lastCases_last]
      refine ⟨eqToHom e₂ ≫ g ≫ eqToHom e₃.symm,
        eqToHom e₃ ≫ h ≫ (F.isoTop.inv ≫ eqToHom e₁.symm)⟦(1 : ℤ)⟧', ?_⟩
      refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _
        (eqToIso e₁ ≪≫ F.isoTop) (eqToIso e₂) (eqToIso e₃) ?_ ?_ ?_)
      · simp
      · simp
      · simp [← Functor.map_comp]
    | cast i =>
      have e₁ : Fin.snoc (α := fun _ ↦ C) F.obj E' i.castSucc.castSucc = F.obj i.castSucc :=
        Fin.snoc_castSucc ..
      have e₂ : Fin.snoc (α := fun _ ↦ C) F.obj E' i.castSucc.succ = F.obj i.succ := by
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      have e₃ : Fin.snoc (α := fun _ ↦ C) F.factor A i.castSucc = F.factor i :=
        Fin.snoc_castSucc ..
      rw [Fin.lastCases_castSucc]
      obtain ⟨g, h, hT⟩ := F.exists_distTriang i
      refine ⟨eqToHom e₂ ≫ g ≫ eqToHom e₃.symm,
        eqToHom e₃ ≫ h ≫ (eqToHom e₁.symm)⟦(1 : ℤ)⟧', ?_⟩
      refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _
        (eqToIso e₁) (eqToIso e₂) (eqToIso e₃) ?_ ?_ ?_)
      · simp
      · simp
      · simp [eqToHom_map]
  not_isZero_factor i := by
    rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
    · simpa using F.not_isZero_factor i
    · simpa using hA'
  mem_factor i := by
    rcases i.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
    · simpa using F.mem_factor i
    · simpa using hA

section snoc

variable (F : HNFiltration P E) {φ : ℝ} (f : E ⟶ E') (g : E' ⟶ A) (h : A ⟶ E⟦(1 : ℤ)⟧)
  (hT : Triangle.mk f g h ∈ distTriang C) (hA : P φ A) (hA' : ¬ IsZero A)
  (hφ : ∀ i, φ < F.phase i)

/-- The last map of `F.snoc f g h hT hA hA' hφ` is `f`, up to the identifications of its source
with `F.obj (Fin.last F.n)` (through `F.isoTop`) and of its target with `E'`. -/
@[simp]
lemma snoc_mor_last :
    (F.snoc f g h hT hA hA' hφ).mor (Fin.last F.n) =
      eqToHom (Fin.snoc_castSucc (α := fun _ ↦ C) _ _ _) ≫ F.isoTop.hom ≫ f ≫
        eqToHom (Fin.snoc_last (α := fun _ ↦ C) (p := F.obj) (x := E')).symm := by
  simp only [snoc, Fin.lastCases_last]

/-- The maps of `F.snoc f g h hT hA hA' hφ` before the last one are those of `F`, up to the
identifications of the steps. -/
@[simp]
lemma snoc_mor_castSucc (i : Fin F.n) :
    (F.snoc f g h hT hA hA' hφ).mor i.castSucc =
      eqToHom (Fin.snoc_castSucc (α := fun _ ↦ C) _ _ _) ≫ F.mor i ≫
        eqToHom (Fin.snoc_castSucc (α := fun _ ↦ C) (p := F.obj) (x := E') (i := i.succ)).symm := by
  simp only [snoc, Fin.lastCases_castSucc]

/-- The phases of `F.snoc f g h hT hA hA' hφ` are `φ` and those of `F`. -/
@[simp]
lemma range_snoc_phase :
    Set.range (F.snoc f g h hT hA hA' hφ).phase = insert φ (Set.range F.phase) :=
  -- the phases of `F.snoc ..` are `Fin.snoc F.phase φ`, by definition
  Fin.range_snoc _ _

end snoc

/-- The truncation of a Harder–Narasimhan filtration `0 = E₀ → ⋯ → Eₙ ≅ E` at a step `Eₖ`: the
filtration `0 = E₀ → ⋯ → Eₖ` of `Eₖ`, with the first `k` maps, factors and phases of `F`. -/
@[simps n obj isoTop mor factor phase]
def truncate (F : HNFiltration P E) (k : Fin (F.n + 1)) : HNFiltration P (F.obj k) where
  n := k
  obj i := F.obj (Fin.castLE k.isLt i)
  isZero_obj_zero := by
    rw [Fin.castLE_zero]
    exact F.isZero_obj_zero
  -- the last step `Fin.castLE _ (Fin.last k)` is `⟨k, _⟩`, which is `k` by eta for `Fin`; likewise
  -- the steps `Fin.castLE _ i.castSucc` and `(Fin.castLE _ i).castSucc` (and those for `succ`)
  -- are both `⟨i, _⟩`, so the identity, and the maps, factors and triangles of `F`, fit
  isoTop := Iso.refl (F.obj k)
  mor i := F.mor (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)
  factor i := F.factor (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)
  phase i := F.phase (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)
  phase_strictAnti := F.phase_strictAnti.comp_strictMono (Fin.strictMono_castLE _)
  exists_distTriang i := F.exists_distTriang (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)
  not_isZero_factor i := F.not_isZero_factor _
  mem_factor i := F.mem_factor _

/-- The phases of the truncation of `F` at the step `Eₖ` are the first `k` phases of `F`. -/
@[simp]
lemma range_truncate_phase (F : HNFiltration P E) (k : Fin (F.n + 1)) :
    Set.range (F.truncate k).phase = F.phase '' {j | j.castSucc < k} :=
  -- the phases of `F.truncate k` are `F.phase ∘ Fin.castLE _`, by definition
  (Set.range_comp F.phase _).trans (congrArg (F.phase '' ·) (Fin.range_castLE _))

/-- **Cutting a filtration at a phase.** For every real `φ`, some step `Eₖ` of a
Harder–Narasimhan filtration separates the factors of phase greater than `φ`, those before it, from
the factors of phase at most `φ`, those after it. The truncation `F.truncate k` is then a filtration
of `Eₖ` whose phases are the phases of `F` greater than `φ`. -/
theorem exists_castSucc_lt_iff_lt_phase (F : HNFiltration P E) (φ : ℝ) :
    ∃ k : Fin (F.n + 1), ∀ i : Fin F.n, i.castSucc < k ↔ φ < F.phase i := by
  classical
  -- `k` is the first index that is `n` or the index of a factor of phase at most `φ`
  have hp : ∃ m, m = F.n ∨ ∃ hm : m < F.n, F.phase ⟨m, hm⟩ ≤ φ := ⟨F.n, Or.inl rfl⟩
  refine ⟨⟨Nat.find hp, Nat.lt_succ_of_le (Nat.find_min' hp (Or.inl rfl))⟩, fun i ↦ ⟨fun hi ↦ ?_,
    fun hi ↦ Fin.lt_def.2 (lt_of_not_ge fun hk ↦ ?_)⟩⟩
  · have := Nat.find_min hp (m := i) hi
    simp only [not_or, not_exists, not_le] at this
    exact this.2 i.isLt
  · rcases Nat.find_spec hp with h | ⟨h, h'⟩
    · exact absurd i.isLt (by simp only [Fin.val_castSucc] at hk; omega)
    · exact hi.not_ge ((F.phase_strictAnti.antitone (Fin.le_def.2 hk)).trans h')

section mapPhase

variable {Q : ℝ → ObjectProperty C} (F : HNFiltration P E) (f : ℝ → ℝ)
  (hf : StrictMonoOn f (Set.range F.phase)) (hQ : ∀ i, Q (f (F.phase i)) (F.factor i))

-- The body is not exposed, so the rewrite rules are written by hand rather than by `@[simps]`;
-- those for the fields other than `n` (`mapPhase_obj`, `mapPhase_factor`, `mapPhase_mor`,
-- `mapPhase_isoTop`, `mapPhase_phase`) are stated at the indices of the mapped filtration
/-- A Harder–Narasimhan filtration of `E` for `P` with its phases moved along a map `f` that is
strictly increasing on them, as a filtration for `Q` when `Q (f φᵢ)` contains the factor `Aᵢ`
for every `i`: the steps, the maps and the factors are unchanged, and the phases are `f φᵢ`. -/
@[no_expose]
def mapPhase : HNFiltration Q E where
  __ := F
  phase i := f (F.phase i)
  phase_strictAnti _ _ hij := hf ⟨_, rfl⟩ ⟨_, rfl⟩ (F.phase_strictAnti hij)
  mem_factor := hQ

/-- Moving the phases of a filtration keeps its number of factors. -/
@[simp]
lemma mapPhase_n : (F.mapPhase f hf hQ).n = F.n :=
  (rfl)

/-- The steps of `F.mapPhase f hf hQ` at its own indices: the step at
`j : Fin ((F.mapPhase f hf hQ).n + 1)` is `Eⱼ`, with `j` carried to `Fin (F.n + 1)` along
`HNFiltration.mapPhase_n`. -/
@[simp]
lemma mapPhase_obj (j : Fin ((F.mapPhase f hf hQ).n + 1)) :
    (F.mapPhase f hf hQ).obj j = F.obj (j.cast (congrArg (· + 1) (F.mapPhase_n f hf hQ))) :=
  (rfl)

/-- The factors of `F.mapPhase f hf hQ` at its own indices: the factor at
`j : Fin (F.mapPhase f hf hQ).n` is `Aⱼ`, with `j` carried to `Fin F.n` along
`HNFiltration.mapPhase_n`. -/
@[simp]
lemma mapPhase_factor (j : Fin (F.mapPhase f hf hQ).n) :
    (F.mapPhase f hf hQ).factor j = F.factor (j.cast (F.mapPhase_n f hf hQ)) :=
  (rfl)

/-- The maps of `F.mapPhase f hf hQ` at its own indices: the map at
`j : Fin (F.mapPhase f hf hQ).n` is `Eⱼ → Eⱼ₊₁`, with `j` carried to `Fin F.n` along
`HNFiltration.mapPhase_n` and its source and target identified by `HNFiltration.mapPhase_obj`. -/
@[simp]
lemma mapPhase_mor (j : Fin (F.mapPhase f hf hQ).n) :
    (F.mapPhase f hf hQ).mor j = eqToHom (X := (F.mapPhase f hf hQ).obj j.castSucc) (by simp) ≫
      F.mor (j.cast (F.mapPhase_n f hf hQ)) ≫
        eqToHom (Y := (F.mapPhase f hf hQ).obj j.succ) (by simp) :=
  -- both `eqToHom`s are identities and `(F.mapPhase f hf hQ).mor j` is the map of `F`, by
  -- definition of `mapPhase`
  (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- The isomorphism `Eₙ ≅ E` of `F.mapPhase f hf hQ` is that of `F`, with the top step of
`F.mapPhase f hf hQ` identified by `HNFiltration.mapPhase_obj`. -/
@[simp]
lemma mapPhase_isoTop : (F.mapPhase f hf hQ).isoTop = eqToIso (by simp) ≪≫ F.isoTop :=
  -- the `eqToIso` is the identity and `(F.mapPhase f hf hQ).isoTop` is `F.isoTop`, by definition
  -- of `mapPhase`
  Iso.ext (Category.id_comp _).symm

/-- The phases of `F.mapPhase f hf hQ` at its own indices: the phase at
`j : Fin (F.mapPhase f hf hQ).n` is `f φⱼ`, with `j` carried to `Fin F.n` along
`HNFiltration.mapPhase_n`. -/
@[simp]
lemma mapPhase_phase (j : Fin (F.mapPhase f hf hQ).n) :
    (F.mapPhase f hf hQ).phase j = f (F.phase (j.cast (F.mapPhase_n f hf hQ))) :=
  (rfl)

/-- The map `Eⱼ → E` of `F.mapPhase f hf hQ` at its own indices is that of `F`, with its source
identified by `HNFiltration.mapPhase_obj`. -/
@[simp]
lemma mapPhase_ι (j : Fin ((F.mapPhase f hf hQ).n + 1)) :
    (F.mapPhase f hf hQ).ι j =
      eqToHom (by simp) ≫ F.ι (j.cast (congrArg (· + 1) (F.mapPhase_n f hf hQ))) :=
  -- the `eqToHom` is the identity, and `mapPhase` keeps `obj`, `mor` and `isoTop`, by definition
  (Category.id_comp _).symm

/-- A filtration with its phases moved has a factor whenever the original filtration has a
factor. -/
instance [NeZero F.n] : NeZero (F.mapPhase f hf hQ).n :=
  ⟨by simpa using NeZero.ne F.n⟩

end mapPhase

end HNFiltration

variable (C) in
/-- A slicing of `C` (Bridgeland, Definition 3.3): a family `P` of isomorphism-closed phase
slices containing the zero objects, with `X⟦1⟧ ∈ P (φ + 1) ↔ X ∈ P φ`, no nonzero maps from an
object of a higher phase to an object of a lower phase, and a Harder–Narasimhan filtration of
every object. -/
@[ext]
structure Slicing where
  /-- The semistable objects of phase `φ`, together with the zero objects. -/
  P : ℝ → ObjectProperty C
  isClosedUnderIsomorphisms (φ : ℝ) : (P φ).IsClosedUnderIsomorphisms
  containsZero (φ : ℝ) : (P φ).ContainsZero
  shift_iff (φ : ℝ) (X : C) : P (φ + 1) (X⟦(1 : ℤ)⟧) ↔ P φ X
  hom_eq_zero ⦃φ₁ φ₂ : ℝ⦄ (h : φ₂ < φ₁) ⦃A B : C⦄ (hA : P φ₁ A) (hB : P φ₂ B) (f : A ⟶ B) : f = 0
  nonempty_hnFiltration (E : C) : Nonempty (HNFiltration P E)

attribute [simp] Slicing.shift_iff

namespace Slicing

variable (s : Slicing C)

instance (φ : ℝ) : (s.P φ).IsClosedUnderIsomorphisms := s.isClosedUnderIsomorphisms φ

instance (φ : ℝ) : (s.P φ).ContainsZero := s.containsZero φ

/-- An object lying in two slices of different phases is zero. -/
lemma isZero_of_lt {φ₁ φ₂ : ℝ} (h : φ₂ < φ₁) {X : C} (h₁ : s.P φ₁ X) (h₂ : s.P φ₂ X) :
    IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (s.hom_eq_zero h h₁ h₂ _)

/-- The shift axiom for every integer, as an equality of properties of objects: an object `X`
satisfies `X⟦n⟧ ∈ P φ` exactly when `X ∈ P (φ - n)`. -/
@[simp]
lemma shift_P (φ : ℝ) (n : ℤ) : (s.P φ).shift n = s.P (φ - n) := by
  have h₁ (ψ : ℝ) : (s.P ψ).shift (1 : ℤ) = s.P (ψ - 1) := by
    ext X
    rw [ObjectProperty.prop_shift_iff, ← s.shift_iff (ψ - 1), sub_add_cancel]
  induction n using Int.induction_on generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [← ObjectProperty.shift_shift _ (n : ℤ) 1 _ rfl, h₁, ih]
    congr 1
    push_cast
    ring
  | pred n ih =>
    -- write `φ` as `ψ - 1`, so that `s.P φ = (s.P ψ).shift 1` by `h₁`
    obtain ⟨ψ, rfl⟩ : ∃ ψ, φ = ψ - 1 := ⟨φ + 1, by ring⟩
    rw [← h₁ ψ, ObjectProperty.shift_shift _ (-(n : ℤ) - 1) 1 (-n) (by omega), ih]
    congr 1
    push_cast
    ring

/-- The shift axiom for every integer: `X⟦n⟧ ∈ P (φ + n) ↔ X ∈ P φ`. -/
@[simp]
lemma shift_int_iff (φ : ℝ) (n : ℤ) (X : C) : s.P (φ + n) (X⟦n⟧) ↔ s.P φ X := by
  rw [← (s.P (φ + n)).prop_shift_iff, shift_P, add_sub_cancel_right]

/-- **The family of zero objects is a slicing only of a category whose objects are all zero.** If
every slice of `s` contains only zero objects, every object of `C` is zero. -/
theorem isZero_of_forall_P_isZero (h : ∀ φ X, s.P φ X → IsZero X) (E : C) : IsZero E :=
  (s.nonempty_hnFiltration E).elim fun F ↦ F.isZero_of_forall_isZero h

end Slicing

end TauCeti
