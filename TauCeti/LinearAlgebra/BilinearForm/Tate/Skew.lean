/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Symmetric
public import TauCeti.LinearAlgebra.QuadraticForm.TwoTorsion
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Skew-symmetric bilinear forms modulo norms

Let the group `C₂` act on the bilinear forms on a module `M` over a commutative ring `R` by
`B ↦ -B.flip`; this is the action on forms with values in the sign-twisted coefficient `-R`. Its
fixed points are the skew-symmetric forms, `B y x = -B x y`
(`LinearMap.BilinForm.skewSubmodule`, in `TauCeti.LinearAlgebra.BilinearForm.Symmetric`), and
its norms are the forms `C - C.flip` (`LinearMap.BilinForm.skewNorm`). The quotient of the former
by the latter is the zeroth Tate cohomology group of `C₂` with coefficients in the bilinear forms.
This file computes it for a projective module `M` through the diagonal `B ↦ (x ↦ B x x)`
(`LinearMap.BilinForm.skewDiagonal`).

The diagonal of a skew-symmetric form is a quadratic form with zero polar form: an additive map
`Q` with `Q (r • x) = r ^ 2 * Q x`, whose values are therefore killed by `2`. Equivalently, it is
an `R`-linear map from `M` to the `2`-torsion `R[2]` of `R`, on which `R` acts through `r ↦ r ^ 2`:
a map `M →ₛₗ[frobeniusModTwo R] R[2]` semilinear along the Frobenius modulo `2`
(`LinearMap.BilinForm.skewDiagonalTwoTorsion`; see
`TauCeti.LinearAlgebra.QuadraticForm.TwoTorsion`).
The diagonal of a norm vanishes. For projective `M` both bounds are attained:

* `LinearMap.BilinForm.IsAlt.exists_sub_flip_eq`: every alternating form on a projective module
  is a norm `C - C.flip`. Conversely every norm is alternating
  (`LinearMap.BilinForm.isAlt_sub_flip`). So the forms in the image of the norm for `-R`, the
  `(-1)`-even forms, are exactly the alternating forms.
* `LinearMap.BilinForm.mem_range_skewDiagonal`: on a projective module, the diagonals of the
  skew-symmetric forms are exactly the quadratic forms with zero polar form.
* `LinearMap.BilinForm.exact_skewNorm_skewDiagonal`: on a projective module, the skew-symmetric
  forms with vanishing diagonal are exactly the norms. So the diagonal identifies the
  skew-symmetric forms modulo norms with the quadratic forms of zero polar form.
* `LinearMap.BilinForm.exact_skewNorm_skewDiagonalTwoTorsion` and
  `LinearMap.BilinForm.skewDiagonalTwoTorsion_surjective`: on a projective module, the sequence
  `BilinForm R M → skew-symmetric forms → (M →ₛₗ[frobeniusModTwo R] R[2]) → 0` of the norm and the
  semilinear diagonal is exact. So the Tate group is `Hom_R(M, φ_* R[2])`, the `R`-linear maps into
  the `2`-torsion with `r` acting by `r ^ 2`, on which `R` acts through its action on `R[2] ⊆ R`.

None of this needs `2` to be invertible, and the Tate group need not vanish: for nonzero `a : R`
with `2 * a = 0`, the form `(x, y) ↦ a * (x * y)` on `R` is skew-symmetric but is not a norm
(`LinearMap.BilinForm.smul_mul_mem_skewSubmodule`,
`LinearMap.BilinForm.sub_flip_ne_smul_mul`). Nor can the Frobenius twist be dropped: over `𝔽₂[t]`
the diagonal `x ↦ x * x` of the form `(x, y) ↦ x * y` is not linear
(`LinearMap.BilinForm.not_exists_linearMap_eq_skewDiagonalTwoTorsion`).

The symmetric counterpart, for the involution `B ↦ B.flip`, is
`TauCeti.LinearAlgebra.BilinearForm.Tate.Symm`.

## Main definitions

* `LinearMap.BilinForm.skewNorm`: the norm `C ↦ C - C.flip`, valued in skew-symmetric forms.
* `LinearMap.BilinForm.skewDiagonal`: the diagonal `B ↦ (x ↦ B x x)` of a skew-symmetric form.
* `LinearMap.BilinForm.skewDiagonalTwoTorsion`: the same diagonal, as a map into the `2`-torsion
  `R[2]` semilinear along the Frobenius `r ↦ r ^ 2` modulo `2`.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Remark R.7.
-/

public section

open LinearMap (BilinForm)
open QuadraticMap
open TauCeti (frobeniusModTwo)

namespace LinearMap.BilinForm

variable {R : Type*} [CommRing R]

section AddCommMonoid

variable (R) (M : Type*) [AddCommMonoid M] [Module R M]

/-- The norm `C ↦ C - C.flip` of the involution `B ↦ -B.flip`, as a linear map into the
skew-symmetric bilinear forms. -/
def skewNorm : BilinForm R M →ₗ[R] skewSubmodule R M where
  toFun C := ⟨C - C.flip, mem_skewSubmodule.2 fun x y => by simp⟩
  map_add' C₁ C₂ := Subtype.ext <| LinearMap.ext₂ fun x y => by simp; abel
  map_smul' c C := Subtype.ext <| LinearMap.ext₂ fun x y => by simp [mul_sub]

/-- The diagonal `B ↦ (x ↦ B x x)` of a skew-symmetric bilinear form, as a quadratic form. -/
def skewDiagonal : skewSubmodule R M →ₗ[R] QuadraticForm R M :=
  BilinMap.toQuadraticMapLinearMap R R M ∘ₗ (skewSubmodule R M).subtype

variable {R M}

@[simp]
theorem coe_skewNorm_apply (C : BilinForm R M) :
    (skewNorm R M C : BilinForm R M) = C - C.flip :=
  (rfl)

@[simp]
theorem skewDiagonal_apply (B : skewSubmodule R M) :
    skewDiagonal R M B = (B : BilinForm R M).toQuadraticMap :=
  (rfl)

/-- **The Tate group of skew-symmetric forms.** On a projective module, the skew-symmetric forms
whose diagonal vanishes are exactly the norms `C - C.flip`. Together with
`LinearMap.BilinForm.mem_range_skewDiagonal`, the diagonal identifies the skew-symmetric forms
modulo norms with the quadratic forms of zero polar form. -/
theorem exact_skewNorm_skewDiagonal [Module.Projective R M] :
    Function.Exact (skewNorm R M) (skewDiagonal R M) := fun B => by
  refine ⟨fun hB => ?_, ?_⟩
  · rw [skewDiagonal_apply] at hB
    obtain ⟨C, hC⟩ := IsAlt.exists_sub_flip_eq (BilinMap.toQuadraticMap_eq_zero.mp hB)
    exact ⟨C, Subtype.ext hC⟩
  · rintro ⟨C, rfl⟩
    ext x
    simp

end AddCommMonoid

section AddCommGroup

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A bilinear form is skew-symmetric exactly when the polar form of its diagonal vanishes. -/
theorem mem_skewSubmodule_iff_polarBilin_toQuadraticMap_eq_zero {B : BilinForm R M} :
    B ∈ skewSubmodule R M ↔ polarBilin B.toQuadraticMap = 0 := by
  simp [BilinMap.polarBilin_toQuadraticMap, LinearMap.ext_iff, eq_neg_iff_add_eq_zero, add_comm]

/-- On a free module every quadratic form with zero polar form is the diagonal of a
skew-symmetric bilinear form: its triangular bilinear form `QuadraticMap.toBilin` is diagonal. -/
private theorem exists_mem_skewSubmodule_toQuadraticMap_eq_of_free [Module.Free R M]
    {Q : QuadraticForm R M} (hQ : polarBilin Q = 0) :
    ∃ B ∈ skewSubmodule R M, B.toQuadraticMap = Q := by
  let b := Module.Free.chooseBasis R M
  let : LinearOrder (Module.Free.ChooseBasisIndex R M) :=
    IsWellOrder.linearOrder WellOrderingRel
  have hpolar (x y : M) : polar Q x y = 0 := by
    simpa using LinearMap.congr_fun₂ hQ x y
  refine ⟨Q.toBilin b, mem_skewSubmodule.2 ?_, toQuadraticMap_toBilin Q b⟩
  have hflip : (Q.toBilin b).flip = -Q.toBilin b := by
    refine b.ext fun i => b.ext fun j => ?_
    rcases eq_or_ne i j with rfl | h
    · have h2 : Q (b i) + Q (b i) = 0 := by rw [← two_nsmul, ← polar_self, hpolar]
      simpa [toBilin_apply, eq_neg_iff_add_eq_zero] using h2
    · simp [toBilin_apply, h, h.symm, hpolar]
  intro x y
  simpa using LinearMap.congr_fun₂ hflip x y

/-- On a projective module, the quadratic forms with zero polar form are exactly the diagonals of
the skew-symmetric bilinear forms. -/
theorem mem_range_skewDiagonal [Module.Projective R M] {Q : QuadraticForm R M} :
    Q ∈ LinearMap.range (skewDiagonal R M) ↔ polarBilin Q = 0 := by
  constructor
  · rintro ⟨B, rfl⟩
    rw [skewDiagonal_apply]
    exact mem_skewSubmodule_iff_polarBilin_toQuadraticMap_eq_zero.mp B.property
  intro hQ
  obtain ⟨s, hπ⟩ := Module.projective_def.mp ‹Module.Projective R M›
  set π := Finsupp.linearCombination R (_root_.id : M → M)
  obtain ⟨B, hB, hBQ⟩ := exists_mem_skewSubmodule_toQuadraticMap_eq_of_free
    (Q := Q.comp π) (by rw [polarBilin_comp, hQ]; ext; simp)
  refine ⟨⟨B.compl₁₂ s s, mem_skewSubmodule.2 fun x y => by
    simpa using mem_skewSubmodule.1 hB (s x) (s y)⟩, ?_⟩
  ext x
  simpa [hπ x] using congr($hBQ (s x))

variable (R M) in
/-- The diagonal `x ↦ B x x` of a skew-symmetric bilinear form, as a map into the `2`-torsion
`R[2]` of `R` that is semilinear along the Frobenius `r ↦ r ^ 2` modulo `2`: an `R`-linear map
into the Frobenius twist `φ_* R[2]`. -/
def skewDiagonalTwoTorsion :
    skewSubmodule R M →ₗ[R] (M →ₛₗ[frobeniusModTwo R] Submodule.torsionBy R R 2) where
  toFun B := (skewDiagonal R M B).toTwoTorsion <| by
    rw [skewDiagonal_apply]
    exact mem_skewSubmodule_iff_polarBilin_toQuadraticMap_eq_zero.mp B.property
  map_add' B C := by ext; simp
  map_smul' r B := by ext; simp

@[simp]
theorem coe_skewDiagonalTwoTorsion_apply (B : skewSubmodule R M) (x : M) :
    (skewDiagonalTwoTorsion R M B x : R) = (B : BilinForm R M) x x := by
  simp [skewDiagonalTwoTorsion]

variable (R M) in
/-- The semilinear diagonal, read as a quadratic form, is the diagonal. -/
theorem ofTwoTorsion_comp_skewDiagonalTwoTorsion :
    ofTwoTorsion ∘ₗ skewDiagonalTwoTorsion R M = skewDiagonal R M := by
  ext B x
  simp

/-- On a projective module, the skew-symmetric forms whose diagonal vanishes are exactly the
norms `C - C.flip`. -/
theorem exact_skewNorm_skewDiagonalTwoTorsion [Module.Projective R M] :
    Function.Exact (skewNorm R M) (skewDiagonalTwoTorsion R M) := by
  rw [← ofTwoTorsion_injective.comp_exact_iff_exact, ofTwoTorsion_comp_skewDiagonalTwoTorsion]
  exact exact_skewNorm_skewDiagonal

/-- **The Tate group of skew-symmetric forms as twisted `2`-torsion.** On a projective module,
every map into the `2`-torsion `R[2]` that is semilinear along the Frobenius `r ↦ r ^ 2` modulo
`2` is the diagonal of a skew-symmetric form. With
`LinearMap.BilinForm.exact_skewNorm_skewDiagonalTwoTorsion`, the diagonal identifies the
skew-symmetric forms modulo norms, the zeroth Tate cohomology of `C₂` acting on the forms with
values in `-R`, with these maps, `Hom_R(M, φ_* R[2])`. The identification is `R`-linear when `R`
acts on the maps through its action on `R[2] ⊆ R`. -/
theorem skewDiagonalTwoTorsion_surjective [Module.Projective R M] :
    Function.Surjective (skewDiagonalTwoTorsion R M) := fun f ↦ by
  obtain ⟨B, hB⟩ := mem_range_skewDiagonal.2 (polarBilin_ofTwoTorsion f)
  refine ⟨B, ofTwoTorsion_injective ?_⟩
  rw [← LinearMap.comp_apply, ofTwoTorsion_comp_skewDiagonalTwoTorsion, hB]

end AddCommGroup

/-- The form `(x, y) ↦ a * (x * y)` on `R` is skew-symmetric when `2 * a = 0`. -/
theorem smul_mul_mem_skewSubmodule {a : R} (ha : 2 * a = 0) :
    a • LinearMap.mul R R ∈ skewSubmodule R R := by
  refine mem_skewSubmodule.2 fun x y => ?_
  simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
  linear_combination (x * y) * ha

/-- **The Tate group need not vanish.** For `a ≠ 0`, the form `(x, y) ↦ a * (x * y)` on `R` is
not a norm `C - C.flip`, since its diagonal does not vanish at `1`. When `2 * a = 0` it is
skew-symmetric (`LinearMap.BilinForm.smul_mul_mem_skewSubmodule`); over `ZMod 2` with `a = 1` it
is the skew-symmetric line `(x, y) ↦ x * y`. -/
theorem sub_flip_ne_smul_mul {a : R} (ha : a ≠ 0) (C : BilinForm R R) :
    C - C.flip ≠ a • LinearMap.mul R R := by
  intro h
  exact ha (by simpa using congr($h 1 1) : (0 : R) = a).symm

open Polynomial in
/-- **The Frobenius twist is needed.** Over `𝔽₂[t]`, the diagonal of the skew-symmetric form
`(x, y) ↦ x * y`, which is semilinear along the Frobenius modulo `2`
(`LinearMap.BilinForm.skewDiagonalTwoTorsion`), is not `𝔽₂[t]`-linear: it sends `t = t • 1` to
`t * t`, while a linear map would send it to `t * 1 = t`. -/
theorem not_exists_linearMap_eq_skewDiagonalTwoTorsion :
    ¬∃ f : (ZMod 2)[X] →ₗ[(ZMod 2)[X]] (ZMod 2)[X], ∀ x, f x =
      skewDiagonalTwoTorsion (ZMod 2)[X] (ZMod 2)[X]
        ⟨LinearMap.mul _ _, mem_skewSubmodule.2 fun x y ↦ by simp [mul_comm, CharTwo.neg_eq]⟩
        x := by
  rintro ⟨f, hf⟩
  have h : X * X = (X : (ZMod 2)[X]) := by simpa [hf] using f.map_smul X 1
  simpa [natDegree_mul X_ne_zero X_ne_zero] using congrArg natDegree h

end LinearMap.BilinForm
