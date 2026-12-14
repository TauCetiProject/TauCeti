/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.RingTheory.Ideal.Quotient.PowLift

/-!
# Quadratic maps with zero polar form

Over a commutative ring `R`, a quadratic map `Q : M → N` whose polar form vanishes is additive and
satisfies `Q (r • x) = r ^ 2 • Q x`. Its values are killed by `2`, since
`2 • Q x = polar Q x x = 0`. As the `2`-torsion `N[2]` of `N` is a module over `R ⧸ 2R`, this says
that `Q` is a map into `N[2]` that is semilinear along the Frobenius `r ↦ r ^ 2` modulo `2`
(`TauCeti.frobeniusModTwo`), through which `r` acts on `N[2]` by `r ^ 2`
(`TauCeti.frobeniusModTwo_smul`): an `R`-linear map into the Frobenius twist `φ_* N[2]`.
Conversely every such map is a quadratic map with zero polar form, so the quadratic maps with zero
polar form are exactly the maps `M →ₛₗ[frobeniusModTwo R] N[2]`
(`QuadraticMap.mem_range_ofTwoTorsion`, `QuadraticMap.ofTwoTorsion_injective`). The
correspondence is `R`-linear when `R` acts on the semilinear maps through its action on `N`.

For instance, the diagonal of a skew-symmetric bilinear form is a quadratic form with zero polar
form (`TauCeti.LinearAlgebra.BilinearForm.Tate.Skew`), and so is the diagonal modulo `2` of a
symmetric one, its Wu class, with values in `R ⧸ 2R`
(`TauCeti.LinearAlgebra.BilinearForm.Tate.Symm`).

## Main definitions

* `QuadraticMap.ofTwoTorsion`: the quadratic map `x ↦ f x` of a map `f` into the `2`-torsion
  semilinear along `TauCeti.frobeniusModTwo`, as an `R`-linear map.
* `QuadraticMap.toTwoTorsion`: a quadratic map with zero polar form, as such a semilinear map.

## Main results

* `QuadraticMap.mem_range_ofTwoTorsion`: a quadratic map comes from a semilinear map into the
  `2`-torsion exactly when its polar form vanishes.
* `QuadraticMap.ofTwoTorsion_injective`: and then from exactly one.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus,
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, Remark R.7.
-/

public section

namespace TauCeti

/-- Through the Frobenius modulo `2`, `r` acts on the `2`-torsion of an `R`-module by `r ^ 2`. -/
@[simp]
theorem frobeniusModTwo_smul {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (r : R)
    (x : Submodule.torsionBy R N 2) : frobeniusModTwo R r • x = r ^ 2 • x := by
  rw [frobeniusModTwo_apply, Submodule.torsionBy.mk_ideal_smul]

end TauCeti

open TauCeti

namespace QuadraticMap

variable {R M N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

section AddCommMonoid

variable [AddCommMonoid M] [Module R M]

/-- The quadratic map `x ↦ f x` of a map `f` into the `2`-torsion `N[2]` that is semilinear along
the Frobenius `r ↦ r ^ 2` modulo `2`. Its polar form vanishes
(`QuadraticMap.polarBilin_ofTwoTorsion`). -/
def ofTwoTorsion :
    (M →ₛₗ[frobeniusModTwo R] Submodule.torsionBy R N 2) →ₗ[R] QuadraticMap R M N where
  toFun f :=
    { toFun x := f x
      toFun_smul r x := by simp [← pow_two]
      exists_companion' := ⟨0, fun x y => by simp⟩ }
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp

@[simp]
theorem ofTwoTorsion_apply (f : M →ₛₗ[frobeniusModTwo R] Submodule.torsionBy R N 2) (x : M) :
    ofTwoTorsion f x = f x := by
  simp [ofTwoTorsion]

/-- A semilinear map into the `2`-torsion is determined by its quadratic map. -/
theorem ofTwoTorsion_injective :
    Function.Injective (ofTwoTorsion (R := R) (M := M) (N := N)) :=
  fun f g h ↦ LinearMap.ext fun x ↦ Subtype.ext <| by simpa using congr($h x)

end AddCommMonoid

variable [AddCommGroup M] [Module R M]

/-- The quadratic map of a semilinear map into the `2`-torsion has zero polar form. -/
@[simp]
theorem polarBilin_ofTwoTorsion (f : M →ₛₗ[frobeniusModTwo R] Submodule.torsionBy R N 2) :
    polarBilin (ofTwoTorsion f) = 0 := by
  ext x y
  simp [polar]

/-- A quadratic map with zero polar form, as a map into the `2`-torsion that is semilinear along
the Frobenius `r ↦ r ^ 2` modulo `2`. -/
def toTwoTorsion (Q : QuadraticMap R M N) (hQ : polarBilin Q = 0) :
    M →ₛₗ[frobeniusModTwo R] Submodule.torsionBy R N 2 where
  toFun x := ⟨Q x, (Submodule.mem_torsionBy_iff _ _).2 <| by
    simpa [two_smul, two_nsmul] using LinearMap.congr_fun₂ hQ x x⟩
  map_add' x y := Subtype.ext <| by
    simpa [polar, sub_sub, sub_eq_zero] using LinearMap.congr_fun₂ hQ x y
  map_smul' r x := Subtype.ext <| by simpa [pow_two] using Q.map_smul r x

@[simp]
theorem coe_toTwoTorsion_apply (Q : QuadraticMap R M N) (hQ : polarBilin Q = 0) (x : M) :
    (Q.toTwoTorsion hQ x : N) = Q x := by
  simp [toTwoTorsion]

@[simp]
theorem ofTwoTorsion_toTwoTorsion (Q : QuadraticMap R M N) (hQ : polarBilin Q = 0) :
    ofTwoTorsion (Q.toTwoTorsion hQ) = Q := by
  ext x
  simp

@[simp]
theorem toTwoTorsion_ofTwoTorsion (f : M →ₛₗ[frobeniusModTwo R] Submodule.torsionBy R N 2) :
    (ofTwoTorsion f).toTwoTorsion (polarBilin_ofTwoTorsion f) = f :=
  ofTwoTorsion_injective (ofTwoTorsion_toTwoTorsion _ _)

/-- **Quadratic maps with zero polar form.** A quadratic map comes from a map into the `2`-torsion
that is semilinear along the Frobenius modulo `2` exactly when its polar form vanishes. -/
theorem mem_range_ofTwoTorsion {Q : QuadraticMap R M N} :
    Q ∈ LinearMap.range (ofTwoTorsion (R := R) (M := M) (N := N)) ↔ polarBilin Q = 0 :=
  ⟨by rintro ⟨f, rfl⟩; exact polarBilin_ofTwoTorsion f,
    fun hQ ↦ ⟨Q.toTwoTorsion hQ, ofTwoTorsion_toTwoTorsion Q hQ⟩⟩

end QuadraticMap
