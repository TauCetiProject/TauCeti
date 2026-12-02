/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.LinearAlgebra.BilinearForm.Symmetric
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Symmetric bilinear forms modulo norms and the Wu class

Let the group `C₂` act on the bilinear forms on a module `M` over a commutative ring `R` by
`B ↦ B.flip`; this is the action on forms with values in `R` with the trivial involution. Its
fixed points are the symmetric forms (`LinearMap.BilinForm.symmSubmodule`) and its norms are the
forms `C + C.flip` (`LinearMap.BilinForm.symmNorm`), the *even* forms. The quotient of the former
by the latter is the zeroth Tate cohomology group of `C₂` with coefficients in the bilinear forms.
This file computes it for a projective module `M` through the diagonal modulo `2`,
`B ↦ (x ↦ B x x mod 2)` (`LinearMap.BilinForm.symmDiagonal`), with values in `R ⧸ 2R`, the
zeroth Tate cohomology of `C₂` acting trivially on `R`. This is Ranicki's Wu class `v₀` of a
symmetric form, the obstruction to refining it to an even form.

The diagonal modulo `2` of a symmetric form is a quadratic map to `R ⧸ 2R` with zero polar form:
an additive map `Q` with `Q (r • x) = r ^ 2 • Q x`. Equivalently, it is an `R`-linear map from `M`
to `R ⧸ 2R`, on which `R` acts through `r ↦ r ^ 2`. The diagonal of a norm `C + C.flip` is
`2 * C x x`, so it vanishes modulo `2`. For projective `M` both bounds are attained:

* `LinearMap.BilinForm.IsSymm.exists_add_flip_eq` (in `TauCeti.LinearAlgebra.BilinearForm.Basic`):
  every symmetric form on a projective module whose diagonal values are even is a norm
  `C + C.flip`.
* `LinearMap.BilinForm.exact_symmNorm_symmDiagonal`: on a projective module, the symmetric forms
  with vanishing Wu class are exactly the norms.
* `LinearMap.BilinForm.mem_range_symmDiagonal`: on a projective module, the Wu classes of the
  symmetric forms are exactly the quadratic maps to `R ⧸ 2R` with zero polar form. So the Wu class
  identifies the symmetric forms modulo norms with these quadratic maps.

None of this needs `2` to be invertible, and the Tate group need not vanish: for `a : R` that is
not even, the symmetric form `(x, y) ↦ a * (x * y)` on `R` is not a norm
(`LinearMap.BilinForm.add_flip_ne_smul_mul`). For instance the unit form `⟨1⟩` over `ℤ` or over
`ZMod 2` is symmetric but not even; over `ℤ` its Wu class is reduction modulo `2`
(`LinearMap.BilinForm.symmDiagonal_int_mul`).

The skew-symmetric counterpart, for the involution `B ↦ -B.flip`, is
`TauCeti.LinearAlgebra.BilinearForm.Tate.Skew`.

## Main definitions

* `LinearMap.BilinForm.symmNorm`: the norm `C ↦ C + C.flip`, valued in symmetric forms.
* `LinearMap.BilinForm.symmDiagonal`: the Wu class `B ↦ (x ↦ B x x mod 2)` of a symmetric form.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), §1 (Wu classes) and §3 (even symmetric complexes).
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Remark R.4 and the proof of Theorem 1.2.22.
-/

public section

open LinearMap (BilinForm)
open QuadraticMap

namespace LinearMap.BilinForm

variable {R : Type*} [CommRing R]

section AddCommMonoid

variable (R) (M : Type*) [AddCommMonoid M] [Module R M]

/-- The norm `C ↦ C + C.flip` of the involution `B ↦ B.flip`, as a linear map into the
symmetric bilinear forms. Its values are the even forms. -/
def symmNorm : BilinForm R M →ₗ[R] symmSubmodule R M where
  toFun C := ⟨C + C.flip, mem_symmSubmodule.2 (isSymm_add_flip C)⟩
  map_add' C₁ C₂ := Subtype.ext <| LinearMap.ext₂ fun x y => by simp; abel
  map_smul' c C := Subtype.ext <| LinearMap.ext₂ fun x y => by simp

/-- The **Wu class** of a symmetric bilinear form: its diagonal `x ↦ B x x` modulo `2`, as a
quadratic map with values in `R ⧸ 2R`, the zeroth Tate cohomology of `C₂` acting trivially
on `R`. -/
def symmDiagonal : symmSubmodule R M →ₗ[R] QuadraticMap R M (R ⧸ Ideal.span {(2 : R)}) where
  toFun B := (Ideal.span {(2 : R)}).mkQ.compQuadraticMap (B : BilinForm R M).toQuadraticMap
  map_add' B₁ B₂ := by ext; simp
  map_smul' c B := by ext; simp [Algebra.smul_def]

variable {R M}

@[simp]
theorem coe_symmNorm_apply (C : BilinForm R M) :
    (symmNorm R M C : BilinForm R M) = C + C.flip :=
  (rfl)

@[simp]
theorem symmDiagonal_apply (B : symmSubmodule R M) (x : M) :
    symmDiagonal R M B x = Ideal.Quotient.mk (Ideal.span {(2 : R)}) ((B : BilinForm R M) x x) :=
  (rfl)

/-- The Wu class of a symmetric form vanishes exactly when all its diagonal values are even. -/
theorem symmDiagonal_eq_zero_iff {B : symmSubmodule R M} :
    symmDiagonal R M B = 0 ↔ ∀ x, Even ((B : BilinForm R M) x x) := by
  simp [QuadraticMap.ext_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    even_iff_two_dvd]

/-- **The Tate group of symmetric forms.** On a projective module, the symmetric forms whose Wu
class vanishes are exactly the norms `C + C.flip`, the even forms. Together with
`LinearMap.BilinForm.mem_range_symmDiagonal`, the Wu class identifies the symmetric forms modulo
norms with the quadratic maps to `R ⧸ 2R` of zero polar form. -/
theorem exact_symmNorm_symmDiagonal [Module.Projective R M] :
    Function.Exact (symmNorm R M) (symmDiagonal R M) := fun B => by
  rw [symmDiagonal_eq_zero_iff]
  refine ⟨fun hB => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := IsSymm.exists_add_flip_eq (mem_symmSubmodule.1 B.property) hB
    exact ⟨C, Subtype.ext hC⟩
  · rintro ⟨C, rfl⟩ x
    exact ⟨C x x, by simp⟩

end AddCommMonoid

section AddCommGroup

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The Wu class of a symmetric form has zero polar form: its polar form is `2 * B x y`
modulo `2`. -/
@[simp]
theorem polarBilin_symmDiagonal (B : symmSubmodule R M) :
    polarBilin (symmDiagonal R M B) = 0 := by
  have hB := mem_symmSubmodule.1 B.property
  refine LinearMap.ext₂ fun x y => ?_
  rw [polarBilin_apply_apply, polar, symmDiagonal_apply, symmDiagonal_apply, symmDiagonal_apply,
    ← map_sub, ← map_sub, LinearMap.zero_apply, LinearMap.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨(B : BilinForm R M) x y, ?_⟩
  simp only [map_add, LinearMap.add_apply, hB.eq y x]
  ring

/-- On a free module every quadratic map to `R ⧸ 2R` with zero polar form is the Wu class of a
diagonal symmetric form, whose diagonal entries lift the values on a basis. -/
private theorem exists_symmDiagonal_eq_of_free [Module.Free R M]
    {Q : QuadraticMap R M (R ⧸ Ideal.span {(2 : R)})} (hQ : polarBilin Q = 0) :
    ∃ B, symmDiagonal R M B = Q := by
  classical
  let b := Module.Free.chooseBasis R M
  let : LinearOrder (Module.Free.ChooseBasisIndex R M) := linearOrderOfSTO WellOrderingRel
  have hpolar (x y : M) : polar Q x y = 0 := by
    simpa using LinearMap.congr_fun₂ hQ x y
  choose a ha using fun i => Ideal.Quotient.mk_surjective (Q (b i))
  let B : BilinForm R M := b.constr R fun i => b.constr R fun j => if i = j then a i else 0
  have key (i j) : B (b i) (b j) = if i = j then a i else 0 := by
    simp [B, Module.Basis.constr_basis]
  have hB : B.IsSymm := by
    refine ⟨fun x y => ?_⟩
    have : B.flip = B := ext_basis b fun i j => by
      rw [flip_apply, key, key]
      rcases eq_or_ne i j with rfl | h
      · rfl
      · simp [h, h.symm]
    simpa using LinearMap.congr_fun₂ this y x
  -- The triangular form `Q.toBilin b` of `Q` is diagonal, with the reductions of `B` as entries.
  have hBQ : B.compr₂ (Ideal.span {(2 : R)}).mkQ = Q.toBilin b :=
    LinearMap.ext_basis b b fun i j => by
      rw [LinearMap.compr₂_apply, key, toBilin_apply]
      rcases eq_or_ne i j with rfl | h
      · simp [← ha]
      · simp [h, hpolar]
  refine ⟨⟨B, mem_symmSubmodule.2 hB⟩, QuadraticMap.ext fun x => ?_⟩
  rw [symmDiagonal_apply, ← toQuadraticMap_toBilin Q b, BilinMap.toQuadraticMap_apply, ← hBQ,
    LinearMap.compr₂_apply, Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk]

/-- On a projective module, the Wu classes of the symmetric bilinear forms are exactly the
quadratic maps to `R ⧸ 2R` with zero polar form. -/
theorem mem_range_symmDiagonal [Module.Projective R M]
    {Q : QuadraticMap R M (R ⧸ Ideal.span {(2 : R)})} :
    Q ∈ LinearMap.range (symmDiagonal R M) ↔ polarBilin Q = 0 := by
  constructor
  · rintro ⟨B, rfl⟩
    exact polarBilin_symmDiagonal B
  intro hQ
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := R) (P := M)).mp ‹_›
  let π := Finsupp.linearCombination R (_root_.id : M → M)
  have hπ (x : M) : π (s x) = x := LinearMap.congr_fun hs x
  obtain ⟨B, hB⟩ := exists_symmDiagonal_eq_of_free (Q := Q.comp π)
    (by rw [polarBilin_comp, hQ]; ext; simp)
  refine ⟨⟨(B : BilinForm R _).compl₁₂ s s, mem_symmSubmodule.2
    ((mem_symmSubmodule.1 B.property).compl₁₂ s)⟩, QuadraticMap.ext fun x => ?_⟩
  simpa [hπ] using congr($hB (s x))

end AddCommGroup

/-- **The Tate group need not vanish.** For `a : R` that is not even, the symmetric form
`(x, y) ↦ a * (x * y)` on `R` is not a norm `C + C.flip`, since its value at `(1, 1)` is not
even. For `a = 1` this is the unit form `⟨1⟩`, for instance over `ℤ` or over `ZMod 2`. -/
theorem add_flip_ne_smul_mul {a : R} (ha : ¬Even a) (C : BilinForm R R) :
    C + C.flip ≠ a • LinearMap.mul R R := by
  intro h
  exact ha ⟨C 1 1, by simpa using congr($h 1 1).symm⟩

/-- The Wu class of the integral unit form `⟨1⟩, (x, y) ↦ x * y`, is reduction modulo `2`, since
`x * x ≡ x` modulo `2`. -/
theorem symmDiagonal_int_mul (x : ℤ) :
    symmDiagonal ℤ ℤ ⟨LinearMap.mul ℤ ℤ, mem_symmSubmodule.2 ⟨fun y z => mul_comm y z⟩⟩ x =
      Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) x := by
  rw [symmDiagonal_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, ← even_iff_two_dvd]
  simpa [mul_sub] using Int.even_mul_pred_self x

end LinearMap.BilinForm
