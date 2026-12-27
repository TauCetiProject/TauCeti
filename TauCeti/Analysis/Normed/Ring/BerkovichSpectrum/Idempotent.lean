/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Topology.Sets.Closeds
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum

import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.Units

/-!
# Idempotents and clopen subsets of the Berkovich spectrum

A point of the Berkovich spectrum takes the value `0` or `1` on an idempotent `e`, so the points
with `x e = 1` form a clopen subset of `M(A)`. This assignment is injective for every commutative
normed ring; completeness is not needed.

## Main definitions and results

* `TauCeti.Spectrum.idempotentClopen`: the clopen subset of `M(A)` cut out by an idempotent.
* `TauCeti.Spectrum.existsUnique_apply_eq_one`: for a finite complete orthogonal family of
  idempotents, each point of `M(A)` lies in exactly one of the corresponding clopen subsets.
* `TauCeti.Spectrum.idempotentClopen_le_iff`, `TauCeti.Spectrum.idempotentClopen_inj`: for a
  commutative normed ring, inclusion of the clopen subsets is divisibility of the idempotents, and
  distinct idempotents give distinct clopen subsets.

## References

* P. Scholze, *Berkovich Motives*, Theorem 2.18.
-/

public section

open TopologicalSpace UniformSpace

namespace TauCeti.Spectrum

section SeminormedRing

variable {A B : Type*} [SeminormedRing A] [SeminormedRing B] {e f : A}

/-- A point of the Berkovich spectrum takes the value `0` or `1` on an idempotent. -/
theorem apply_eq_zero_or_one_of_isIdempotentElem (x : Spectrum A) (he : IsIdempotentElem e) :
    x e = 0 ∨ x e = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.1 (he.map x)

/-- A point of the Berkovich spectrum exchanges the values `0` and `1` on complementary
idempotents. -/
theorem apply_one_sub_of_isIdempotentElem (x : Spectrum A) (he : IsIdempotentElem e) :
    x (1 - e) = 1 - x e := by
  rcases x.apply_eq_zero_or_one_of_isIdempotentElem he with h | h
  · have hle : (1 : ℝ) ≤ x (1 - e) := by
      simpa [h] using map_add_le_add x e (1 - e)
    rcases x.apply_eq_zero_or_one_of_isIdempotentElem he.one_sub with h' | h'
    · linarith
    · simp [h, h']
  · have hmul : x e * x (1 - e) = 0 := by rw [← map_mul, he.mul_one_sub_self, map_zero]
    simpa [h] using hmul

/-- The clopen subset of the Berkovich spectrum formed by the points that take the value `1` on
the idempotent `e`. -/
def idempotentClopen (he : IsIdempotentElem e) : Clopens (Spectrum A) where
  carrier := {x | x e = 1}
  isClopen' := by
    refine ⟨isClosed_eq (continuous_eval e) continuous_const, ?_⟩
    have h : {x : Spectrum A | x e = 1} = {x | 0 < x e} := by
      ext x
      rcases x.apply_eq_zero_or_one_of_isIdempotentElem he with h | h <;> simp [h]
    rw [h]
    exact isOpen_lt continuous_const (continuous_eval e)

@[simp]
theorem mem_idempotentClopen {he : IsIdempotentElem e} {x : Spectrum A} :
    x ∈ idempotentClopen he ↔ x e = 1 :=
  (Iff.rfl)

@[simp]
theorem idempotentClopen_zero : idempotentClopen (IsIdempotentElem.zero (M₀ := A)) = ⊥ := by
  ext x
  simp

@[simp]
theorem idempotentClopen_one : idempotentClopen (IsIdempotentElem.one (M := A)) = ⊤ := by
  ext x
  simp

/-- Complementary idempotents cut out complementary clopen subsets. -/
@[simp]
theorem idempotentClopen_one_sub (he : IsIdempotentElem e) :
    idempotentClopen he.one_sub = (idempotentClopen he)ᶜ := by
  ext x
  rcases x.apply_eq_zero_or_one_of_isIdempotentElem he with h | h <;>
    simp [x.apply_one_sub_of_isIdempotentElem he, h]

/-- The product of two commuting idempotents cuts out the intersection of their clopen subsets. -/
theorem idempotentClopen_mul (hc : Commute e f) (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    idempotentClopen (he.mul_of_commute hc hf) = idempotentClopen he ⊓ idempotentClopen hf := by
  ext x
  rcases x.apply_eq_zero_or_one_of_isIdempotentElem he with h | h <;> simp [h]

/-- For commuting idempotents `e` and `f`, the idempotent `e + f - e * f` cuts out the union of
their clopen subsets. -/
theorem idempotentClopen_add_sub_mul (hc : Commute e f) (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) :
    idempotentClopen (he.add_sub_mul_of_commute hc hf) =
      idempotentClopen he ⊔ idempotentClopen hf := by
  have hc' : Commute (1 - e) (1 - f) :=
    (Commute.one_left _).sub_left ((Commute.one_right e).sub_right hc)
  have h : 1 - (e + f - e * f) = (1 - e) * (1 - f) := by noncomm_ring
  rw [← compl_inj_iff, compl_sup, ← idempotentClopen_one_sub, ← idempotentClopen_one_sub he,
    ← idempotentClopen_one_sub hf, ← idempotentClopen_mul hc']
  simp only [h]

/-- The clopen subset of the image of an idempotent under a bounded ring homomorphism is the
preimage under the induced map of spectra. -/
theorem coe_idempotentClopen_map (g : A →+* B) (hg : g.IsBounded) (he : IsIdempotentElem e) :
    (idempotentClopen (he.map g) : Set (Spectrum B)) =
      comap g hg ⁻¹' idempotentClopen he := by
  ext x
  simp

/-- A point of the Berkovich spectrum takes the value `1` on exactly one member of a finite
complete orthogonal family of idempotents. -/
theorem existsUnique_apply_eq_one {ι : Type*} [Fintype ι] {e : ι → A}
    (he : CompleteOrthogonalIdempotents e) (x : Spectrum A) : ∃! i, x (e i) = 1 := by
  have h : ∃ i, x (e i) = 1 := by
    by_contra! h
    have h0 (i : ι) : x (e i) = 0 :=
      (x.apply_eq_zero_or_one_of_isIdempotentElem (he.idem i)).resolve_right (h i)
    have hle := Finset.le_sum_of_subadditive x (map_zero x).le (map_add_le_add x) Finset.univ e
    rw [he.complete, map_one, Finset.sum_eq_zero fun i _ ↦ h0 i] at hle
    exact not_lt_of_ge hle one_pos
  obtain ⟨i, hi⟩ := h
  refine ⟨i, hi, fun j hj ↦ by_contra fun hne ↦ ?_⟩
  have hmul := map_mul x (e j) (e i)
  rw [he.ortho hne, map_zero, hi, hj, one_mul] at hmul
  exact zero_ne_one hmul

end SeminormedRing

section NormedCommRing

variable {A : Type*} [NormedCommRing A] {e f : A}

/-- Only the zero idempotent cuts out the empty subset of the Berkovich spectrum. -/
@[simp]
theorem idempotentClopen_eq_bot_iff (he : IsIdempotentElem e) :
    idempotentClopen he = ⊥ ↔ e = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact idempotentClopen_zero⟩
  have h0 (x : Spectrum A) : x e = 0 :=
    (x.apply_eq_zero_or_one_of_isIdempotentElem he).resolve_right fun hx ↦ by
      have hx' := mem_idempotentClopen (he := he).2 hx
      rw [h, ← SetLike.mem_coe, Clopens.coe_bot] at hx'
      exact Set.notMem_empty x hx'
  -- In the completion, `1 - e` is positive at every point of the spectrum, hence a unit.
  have he' : IsIdempotentElem (e : Completion A) := he.map Completion.coeRingHom
  have hu : IsUnit (1 - (e : Completion A)) := by
    rw [isUnit_iff]
    intro y
    have hy : y (e : Completion A) = 0 := by simpa using h0 (completionHomeomorph y)
    simp [y.apply_one_sub_of_isIdempotentElem he', hy]
  exact Completion.coe_eq_zero_iff.1 (hu.mul_left_eq_zero.1 he'.mul_one_sub_self)

/-- Inclusion of the clopen subsets cut out by two idempotents is divisibility of the
idempotents. -/
theorem idempotentClopen_le_iff (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    idempotentClopen he ≤ idempotentClopen hf ↔ e * f = e := by
  constructor
  · intro h
    have h0 : idempotentClopen (he.mul hf.one_sub) = ⊥ := by
      rw [idempotentClopen_mul (Commute.all _ _) he hf.one_sub, idempotentClopen_one_sub]
      exact (disjoint_compl_right.mono_left h).eq_bot
    rw [idempotentClopen_eq_bot_iff, mul_one_sub, sub_eq_zero] at h0
    exact h0.symm
  · refine fun h ↦ IsMemLE.le_iff_mem_imp_mem.2 fun x hx ↦ ?_
    rw [mem_idempotentClopen] at hx ⊢
    rw [← one_mul (x f), ← hx, ← map_mul, h]

/-- Two idempotents cut out the same subset of the Berkovich spectrum exactly when they are
equal. -/
@[simp]
theorem idempotentClopen_inj {he : IsIdempotentElem e} {hf : IsIdempotentElem f} :
    idempotentClopen he = idempotentClopen hf ↔ e = f := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  have hef := (idempotentClopen_le_iff he hf).1 h.le
  have hfe := (idempotentClopen_le_iff hf he).1 h.ge
  rw [← hef, mul_comm, hfe]

/-- Only the idempotent `1` cuts out the whole Berkovich spectrum. -/
@[simp]
theorem idempotentClopen_eq_top_iff (he : IsIdempotentElem e) :
    idempotentClopen he = ⊤ ↔ e = 1 := by
  rw [← idempotentClopen_one, idempotentClopen_inj]

end NormedCommRing

end TauCeti.Spectrum
