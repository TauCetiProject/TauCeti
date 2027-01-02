/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.Basic
public import Mathlib.Algebra.GradedMonoid

/-!
# The filtration of the enveloping algebra of a Lie–Rinehart algebra

The enveloping algebra `V(A, L)` of a Lie–Rinehart algebra `(A, L)` over `R` is filtered by the
number of factors from `L`: the step of index `p` is spanned by the products `a x₁ ⋯ xₙ` with
`a : A`, `xᵢ : L` and `n ≤ p`.

The filtration is indexed by `ℤ`, as the associated graded algebra
`TauCeti.laurentCoeffSubalgebra.AssociatedGraded` requires; its steps of negative index vanish and
the step of index `0` is the image of `A`. It is multiplicative because a factor from `A` can be
moved to the left past one from `L`: `x a = a x + ⁅x, a⁆`.

## Main definitions and results

* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.filtration`: the filtration.
* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.filtration_induction`: induction on elements of a
  step.
* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.filtration_zero`,
  `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.filtration_one`: the first two steps.
* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.exists_mem_filtration`,
  `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.iSup_filtration`: the filtration is exhaustive.
* `TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.map_mem_filtration`: morphisms of Lie–Rinehart
  algebras preserve the filtration.

## References

* G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc. 108
  (1963), 195–222, §3.
-/

public section

namespace TauCeti.LieRinehartAlgebra.EnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L]
  [Module A L] [LieRingModule L A]

/-- The step of index `p` of the filtration of the enveloping algebra `V(A, L)`: the span of the
products of an element of `A` and at most `p` elements of `L`. -/
noncomputable def filtration (p : ℤ) : Submodule R (EnvelopingAlgebra R A L) :=
  Submodule.span R {v | ∃ (a : A) (l : List L), (l.length : ℤ) ≤ p ∧
    ιAlg R A L a * (l.map (ιLie R A L)).prod = v}

variable {R A L}

/-- A product of an element of `A` and at most `p` elements of `L` lies in the step of index `p`. -/
theorem ιAlg_mul_prod_map_ιLie_mem_filtration (a : A) {l : List L} {p : ℤ}
    (hl : (l.length : ℤ) ≤ p) :
    ιAlg R A L a * (l.map (ιLie R A L)).prod ∈ filtration R A L p :=
  Submodule.subset_span ⟨a, l, hl, rfl⟩

/-- A submodule contains a step of the filtration when it contains the products spanning it. -/
theorem filtration_le_iff {p : ℤ} {N : Submodule R (EnvelopingAlgebra R A L)} :
    filtration R A L p ≤ N ↔ ∀ (a : A) (l : List L), (l.length : ℤ) ≤ p →
      ιAlg R A L a * (l.map (ιLie R A L)).prod ∈ N := by
  rw [filtration, Submodule.span_le]
  exact ⟨fun h a l hl ↦ h ⟨a, l, hl, rfl⟩, by rintro h _ ⟨a, l, hl, rfl⟩; exact h a l hl⟩

/-- Induction on elements of a step of the filtration: a property which is stable under sums holds
on the step of index `p` when it holds for `0` and for the products of an element of `A` and at most
`p` elements of `L`. -/
@[elab_as_elim]
theorem filtration_induction {p : ℤ}
    {motive : ∀ v : EnvelopingAlgebra R A L, v ∈ filtration R A L p → Prop}
    (mul_prod : ∀ (a : A) (l : List L) (hl : (l.length : ℤ) ≤ p),
      motive _ (ιAlg_mul_prod_map_ιLie_mem_filtration a hl))
    (zero : motive 0 (zero_mem _))
    (add : ∀ v w hv hw, motive v hv → motive w hw → motive (v + w) (add_mem hv hw))
    {v : EnvelopingAlgebra R A L} (hv : v ∈ filtration R A L p) : motive v hv := by
  refine Submodule.closure_induction (p := motive) zero add ?_ hv
  rintro r _ ⟨a, l, hl, rfl⟩
  simpa only [map_smul, smul_mul_assoc] using mul_prod (r • a) l hl

/-- A product of at most `p` elements of `L` lies in the step of index `p`. -/
theorem prod_map_ιLie_mem_filtration {l : List L} {p : ℤ} (hl : (l.length : ℤ) ≤ p) :
    (l.map (ιLie R A L)).prod ∈ filtration R A L p := by
  simpa using ιAlg_mul_prod_map_ιLie_mem_filtration (R := R) (1 : A) hl

variable (R A L) in
/-- The filtration is increasing. -/
theorem filtration_mono : Monotone (filtration R A L) := fun _ _ hpq ↦
  filtration_le_iff.2 fun a _ hl ↦ ιAlg_mul_prod_map_ιLie_mem_filtration a (hl.trans hpq)

/-- The steps of negative index vanish. -/
theorem filtration_eq_bot {p : ℤ} (hp : p < 0) : filtration R A L p = ⊥ :=
  eq_bot_iff.2 <| filtration_le_iff.2 fun _ _ hl ↦ absurd hl (by omega)

/-- Elements of `A` lie in the step of index `0`. -/
theorem ιAlg_mem_filtration_zero (a : A) : ιAlg R A L a ∈ filtration R A L 0 := by
  simpa using ιAlg_mul_prod_map_ιLie_mem_filtration (R := R) (L := L) a (l := []) (p := 0) (by simp)

/-- Elements of `L` lie in the step of index `1`. -/
theorem ιLie_mem_filtration_one (x : L) : ιLie R A L x ∈ filtration R A L 1 := by
  simpa using prod_map_ιLie_mem_filtration (R := R) (A := A) (l := [x]) (p := 1) (by simp)

variable (R A L) in
/-- The step of index `0` is the image of `A`. -/
@[simp]
theorem filtration_zero : filtration R A L 0 = LinearMap.range (ιAlg R A L).toLinearMap := by
  refine le_antisymm (filtration_le_iff.2 fun a l hl ↦ ⟨a, ?_⟩) ?_
  · have : l = [] := List.length_eq_zero_iff.1 (by omega)
    simp [this]
  · rintro _ ⟨a, rfl⟩
    exact ιAlg_mem_filtration_zero a

variable (R A L) in
/-- The step of index `1` is the sum of the images of `A` and `L`. -/
theorem filtration_one : filtration R A L 1 =
    LinearMap.range (ιAlg R A L).toLinearMap ⊔ LinearMap.range (ιLie R A L).toLinearMap := by
  refine le_antisymm (filtration_le_iff.2 fun a l hl ↦ ?_) (sup_le ?_ ?_)
  · match l with
    | [] => exact Submodule.mem_sup_left ⟨a, by simp⟩
    | [x] => exact Submodule.mem_sup_right ⟨a • x, by simp⟩
    | _ :: _ :: _ => simp only [List.length_cons] at hl; omega
  · rw [← filtration_zero]
    exact filtration_mono R A L zero_le_one
  · rintro _ ⟨x, rfl⟩
    exact ιLie_mem_filtration_one x

/-- Left multiplication by an element of `A` preserves the filtration. -/
theorem ιAlg_mul_mem_filtration (a : A) {p : ℤ} {v : EnvelopingAlgebra R A L}
    (hv : v ∈ filtration R A L p) : ιAlg R A L a * v ∈ filtration R A L p := by
  suffices filtration R A L p ≤ (filtration R A L p).comap (LinearMap.mulLeft R (ιAlg R A L a)) from
    this hv
  refine filtration_le_iff.2 fun b l hl ↦ ?_
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ← map_mul]
  exact ιAlg_mul_prod_map_ιLie_mem_filtration _ hl

/-- The steps of the filtration are stable under division by a natural number invertible in `A`. -/
theorem nsmul_mem_filtration_iff {n : ℕ} (hn : IsUnit (n : A)) {p : ℤ}
    {v : EnvelopingAlgebra R A L} : n • v ∈ filtration R A L p ↔ v ∈ filtration R A L p := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ nsmul_mem hv n⟩
  obtain ⟨b, hb⟩ := hn.exists_left_inv
  convert ιAlg_mul_mem_filtration b hv using 1
  rw [nsmul_eq_mul, ← map_natCast (ιAlg R A L), ← mul_assoc, ← map_mul, hb, map_one, one_mul]

/-- Left multiplication by an element of `L` raises the filtration by one. -/
theorem ιLie_mul_mem_filtration (x : L) {p : ℤ} {v : EnvelopingAlgebra R A L}
    (hv : v ∈ filtration R A L p) : ιLie R A L x * v ∈ filtration R A L (p + 1) := by
  suffices filtration R A L p ≤
      (filtration R A L (p + 1)).comap (LinearMap.mulLeft R (ιLie R A L x)) from this hv
  refine filtration_le_iff.2 fun a l hl ↦ ?_
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ιLie_mul_ιAlg, add_mul, mul_assoc]
  refine add_mem ?_ (ιAlg_mul_prod_map_ιLie_mem_filtration _ (by omega))
  exact ιAlg_mul_prod_map_ιLie_mem_filtration a (l := x :: l) (by simpa using hl)

/-- The filtration is multiplicative. -/
instance : SetLike.GradedMonoid (filtration R A L) where
  one_mem := by simpa using ιAlg_mem_filtration_zero (R := R) (L := L) (1 : A)
  mul_mem p q v w hv hw := by
    suffices filtration R A L p ≤
        (filtration R A L (p + q)).comap (LinearMap.mulRight R w) from this hv
    refine filtration_le_iff.2 fun a l hl ↦ ?_
    have hprod : (l.map (ιLie R A L)).prod * w ∈ filtration R A L (l.length + q) := by
      clear hl
      induction l with
      | nil => simpa using hw
      | cons x l ih =>
        rw [List.map_cons, List.prod_cons, mul_assoc, List.length_cons, Nat.cast_succ,
          add_right_comm]
        exact ιLie_mul_mem_filtration x ih
    rw [Submodule.mem_comap, LinearMap.mulRight_apply, mul_assoc]
    exact ιAlg_mul_mem_filtration a (filtration_mono R A L (by omega) hprod)

variable (R A L) in
/-- The unit lies in the step of index `1`, as the construction of the associated graded algebra
requires. -/
theorem one_mem_filtration_one : (1 : EnvelopingAlgebra R A L) ∈ filtration R A L 1 :=
  filtration_mono R A L zero_le_one SetLike.GradedOne.one_mem

/-- Every element of `V(A, L)` lies in a step of the filtration. -/
theorem exists_mem_filtration (v : EnvelopingAlgebra R A L) :
    ∃ m : ℕ, v ∈ filtration R A L m := by
  induction v using induction with
  | ιAlg a => exact ⟨0, ιAlg_mem_filtration_zero a⟩
  | ιLie x => exact ⟨1, ιLie_mem_filtration_one x⟩
  | mul v w hv hw =>
    obtain ⟨p, hv⟩ := hv
    obtain ⟨q, hw⟩ := hw
    exact ⟨p + q, Nat.cast_add (R := ℤ) p q ▸ SetLike.mul_mem_graded hv hw⟩
  | add v w hv hw =>
    obtain ⟨p, hv⟩ := hv
    obtain ⟨q, hw⟩ := hw
    exact ⟨max p q, add_mem (filtration_mono R A L (by simp) hv)
      (filtration_mono R A L (by simp) hw)⟩

variable (R A L) in
/-- The filtration is exhaustive. -/
theorem iSup_filtration : ⨆ p, filtration R A L p = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  obtain ⟨m, hm⟩ := exists_mem_filtration v
  exact Submodule.mem_iSup_of_mem (m : ℤ) hm

/-- The map of enveloping algebras induced by a morphism of Lie–Rinehart algebras preserves the
filtrations. -/
theorem map_mem_filtration {A' L' : Type*} [CommRing A'] [Algebra R A'] [LieRing L']
    [LieAlgebra R L'] [Module A' L'] [LieRingModule L' A'] {σ : A →ₐ[R] A'}
    (f : LieRinehartAlgebra.Hom σ L L') (p : ℤ) :
    ∀ v ∈ filtration R A L p, map f v ∈ filtration R A' L' p := by
  suffices filtration R A L p ≤ (filtration R A' L' p).comap (map f).toLinearMap from this
  refine filtration_le_iff.2 fun a l hl ↦ ?_
  have : map f (ιAlg R A L a * (l.map (ιLie R A L)).prod) =
      ιAlg R A' L' (σ a) * ((l.map f).map (ιLie R A' L')).prod := by
    simp [map_list_prod, Function.comp_def]
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, this]
  exact ιAlg_mul_prod_map_ιLie_mem_filtration _ (by simpa using hl)

end TauCeti.LieRinehartAlgebra.EnvelopingAlgebra
