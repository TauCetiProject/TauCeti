/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Slicing.Phases

/-!
# Moving the phases of a slicing by a real number

For a slicing `s` of a pretriangulated category and a real number `c`, the family
`φ ↦ P (φ + c)` is again a slicing, `s.shift c`: its slices are those of `s`, each with its phase
decreased by `c`. The extreme phases of a nonzero object for `s.shift c` are those for `s`
decreased by `c`, and for `c ≠ 0` the slicing `s.shift c` differs from `s` whenever the category
has a nonzero object, also for integer `c`, where `P (φ + 1)` is `P φ` shifted by `1`, not `P φ`.

A map `f : ℝ → ℝ` that is strictly increasing on the phases `φᵢ` of a Harder–Narasimhan filtration
turns it into one for a family `Q` with `Aᵢ ∈ Q (f φᵢ)`, with the same steps, maps and factors and
the phases `f φᵢ`.

## Main definitions

* `TauCeti.HNFiltration.mapPhase`: a Harder–Narasimhan filtration with its phases moved along a
  map that is strictly increasing on them, as a filtration for a family that contains each factor
  at its new phase.
* `TauCeti.Slicing.shift`: the slicing `φ ↦ P (φ + c)`.

## Main results

* `TauCeti.Slicing.shift_zero`, `TauCeti.Slicing.shift_shift`: `s.shift 0 = s` and
  `(s.shift a).shift b = s.shift (a + b)`.
* `TauCeti.Slicing.shift_phiPlus`, `TauCeti.Slicing.shift_phiMinus`: for nonzero `E`, the extreme
  phases of `E` for `s.shift c` are those for `s` decreased by `c`.
* `TauCeti.Slicing.shift_injective`, `TauCeti.Slicing.shift_ne_self`: when `C` has a nonzero
  object, `c ↦ s.shift c` is injective, and `s.shift c ≠ s` for `c ≠ 0`.

## References

* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. 166 (2007),
  §3, Definition 3.3, and §8, Lemma 8.2.
-/

public section

namespace TauCeti

open CategoryTheory Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace HNFiltration

variable {P Q : ℝ → ObjectProperty C} {E : C}

/-- A Harder–Narasimhan filtration of `E` for `P` with its phases moved along a map `f` that is
strictly increasing on them, as a filtration for `Q` when `Q (f φᵢ)` contains the factor `Aᵢ`
for every `i`: the steps, the maps and the factors are unchanged, and the phases are `f φᵢ`. -/
-- `phase` is left out: its rewrite rule is `mapPhase_phase`, stated at the indices of the mapped
-- filtration
@[expose, simps n obj isoTop mor factor]
def mapPhase (F : HNFiltration P E) (f : ℝ → ℝ) (hf : StrictMonoOn f (Set.range F.phase))
    (hQ : ∀ i, Q (f (F.phase i)) (F.factor i)) : HNFiltration Q E where
  __ := F
  phase i := f (F.phase i)
  phase_strictAnti _ _ hij := hf ⟨_, rfl⟩ ⟨_, rfl⟩ (F.phase_strictAnti hij)
  mem_factor := hQ

/-- The phases of `F.mapPhase f hf hQ` at its own indices: the phase at
`j : Fin (F.mapPhase f hf hQ).n` is `f φⱼ`, with `j` carried to `Fin F.n` along
`HNFiltration.mapPhase_n`. -/
@[simp]
lemma mapPhase_phase (F : HNFiltration P E) (f : ℝ → ℝ) (hf : StrictMonoOn f (Set.range F.phase))
    (hQ : ∀ i, Q (f (F.phase i)) (F.factor i)) (j : Fin (F.mapPhase f hf hQ).n) :
    (F.mapPhase f hf hQ).phase j = f (F.phase (j.cast (F.mapPhase_n f hf hQ))) :=
  (rfl)

/-- A filtration with its phases moved has a factor whenever the original filtration has a
factor. -/
instance (F : HNFiltration P E) [NeZero F.n] (f : ℝ → ℝ) (hf : StrictMonoOn f (Set.range F.phase))
    (hQ : ∀ i, Q (f (F.phase i)) (F.factor i)) : NeZero (F.mapPhase f hf hQ).n :=
  ⟨by simpa using NeZero.ne F.n⟩

end HNFiltration

namespace Slicing

variable (s : Slicing C) {E : C}

/-- The slicing `φ ↦ P (φ + c)` for a real number `c`: the slices of `s`, each with its phase
decreased by `c`. -/
def shift (c : ℝ) : Slicing C where
  P φ := s.P (φ + c)
  isClosedUnderIsomorphisms φ := s.isClosedUnderIsomorphisms (φ + c)
  containsZero φ := s.containsZero (φ + c)
  shift_iff φ X := by simpa only [add_right_comm φ 1 c] using s.shift_iff (φ + c) X
  hom_eq_zero _ _ h _ _ hA hB f := s.hom_eq_zero ((add_lt_add_iff_right c).2 h) hA hB f
  nonempty_hnFiltration E := (s.nonempty_hnFiltration E).map fun F ↦
    F.mapPhase (· - c) (fun _ _ _ _ h ↦ sub_lt_sub_right h c) fun i ↦ by
      simpa using F.mem_factor i

/-- The slices of `s.shift c`: `(s.shift c).P φ = s.P (φ + c)`. -/
@[simp]
lemma shift_def (c φ : ℝ) : (s.shift c).P φ = s.P (φ + c) :=
  (rfl)

/-- Moving the phases by `0` gives back `s`. -/
@[simp]
lemma shift_zero : s.shift 0 = s :=
  Slicing.ext (funext fun φ ↦ by rw [shift_def, add_zero])

/-- Moving the phases by `a` and then by `b` moves them by `a + b`. -/
@[simp]
lemma shift_shift (a b : ℝ) : (s.shift a).shift b = s.shift (a + b) :=
  Slicing.ext (funext fun φ ↦ by rw [shift_def, shift_def, shift_def, add_assoc, add_comm b])

/-- For nonzero `E`, `φ⁺(E)` for `s.shift c` is `φ⁺(E)` for `s` decreased by `c`. -/
theorem shift_phiPlus (c : ℝ) (hE : ¬ IsZero E) : (s.shift c).phiPlus E = s.phiPlus E - c := by
  obtain ⟨⟨A, f, hA, hf⟩, h⟩ := s.isGreatest_phiPlus hE
  refine ((s.shift c).isGreatest_phiPlus hE).unique ⟨⟨A, f, by simpa using hA, hf⟩, ?_⟩
  rintro φ ⟨B, g, hB, hg⟩
  have := h ⟨B, g, by simpa using hB, hg⟩
  linarith

/-- For nonzero `E`, `φ⁻(E)` for `s.shift c` is `φ⁻(E)` for `s` decreased by `c`. -/
theorem shift_phiMinus (c : ℝ) (hE : ¬ IsZero E) :
    (s.shift c).phiMinus E = s.phiMinus E - c := by
  obtain ⟨⟨B, f, hB, hf⟩, h⟩ := s.isLeast_phiMinus hE
  refine ((s.shift c).isLeast_phiMinus hE).unique ⟨⟨B, f, by simpa using hB, hf⟩, ?_⟩
  rintro φ ⟨B', g, hB', hg⟩
  have := h ⟨B', g, by simpa using hB', hg⟩
  linarith

/-- When `C` has a nonzero object `E`, slicings moved by different real numbers differ. -/
theorem shift_injective (hE : ¬ IsZero E) : Function.Injective s.shift := fun a b h ↦ by
  have ha := s.shift_phiPlus a hE
  rw [h, s.shift_phiPlus b hE] at ha
  linarith

/-- For `c ≠ 0`, `s.shift c` differs from `s` when `C` has a nonzero object `E`. -/
theorem shift_ne_self {c : ℝ} (hc : c ≠ 0) (hE : ¬ IsZero E) : s.shift c ≠ s := fun h ↦
  hc (s.shift_injective hE (h.trans s.shift_zero.symm))

end Slicing

end TauCeti
