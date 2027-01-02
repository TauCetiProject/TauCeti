/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AffineHeckeAlgebra.Laurent
public import TauCeti.Algebra.TypeAHeckeAlgebra.Faithful

import TauCeti.Algebra.Algebra.Basic

/-!
# The finite Hecke algebra inside the affine Hecke algebra

The type-A Hecke algebra `TauCeti.TypeAHeckeAlgebra k v n` has generators with
`(T i - v) * (T i + v⁻¹) = 0`, while the generators of the affine Hecke algebra `H_n(q)` satisfy
`(T i - q) * (T i + 1) = 0`. For `q = v ^ 2` the two normalizations differ by the scalar `v`: the
element `v • T i` of the type-A Hecke algebra satisfies the quadratic relation of `H_n(v ^ 2)`.
So there is an algebra map from the type-A Hecke algebra to `H_n(v ^ 2)` sending `T i` to
`v⁻¹ • T i` (`TauCeti.TypeAHeckeAlgebra.toAffineHeckeAlgebra`).

Composed with the polynomial representation of `H_n(v ^ 2)` it is the Laurent representation of
the type-A Hecke algebra, which is faithful. Hence the map is injective: the type-A Hecke algebra
is a subalgebra of the affine Hecke algebra.

## Main definitions

* `TauCeti.TypeAHeckeAlgebra.toAffineHeckeAlgebra v n`: the map `T i ↦ v⁻¹ • T i` to the affine
  Hecke algebra at `q = v ^ 2`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.laurentRepresentation_comp_toAffineHeckeAlgebra`: the map is
  compatible with the Laurent representations.
* `TauCeti.TypeAHeckeAlgebra.toAffineHeckeAlgebra_injective`: the map is injective.

## References

* J. Brundan and A. Kleshchev, *Blocks of cyclotomic Hecke algebras and Khovanov-Lauda algebras*,
  Invent. Math. 178 (2009), Section 4.1.
-/

public section

noncomputable section

namespace TauCeti.TypeAHeckeAlgebra

variable {k : Type*} [CommRing k] (v : kˣ) (n : ℕ)

/-- The type-A Hecke algebra with parameter `v` inside the affine Hecke algebra at `q = v ^ 2`:
the generator `T i` goes to `v⁻¹ • T i`, which satisfies `(T - v) * (T + v⁻¹) = 0`. -/
def toAffineHeckeAlgebra : TypeAHeckeAlgebra k v n →ₐ[k] AffineHeckeAlgebra k (v ^ 2) n :=
  lift (fun i ↦ (↑v⁻¹ : k) • AffineHeckeAlgebra.T i)
    (fun i ↦ inv_smul_mul_self_of_mul_self v (by
      rw [AffineHeckeAlgebra.T_mul_self, Units.val_pow_eq_pow_val,
        Algebra.algebraMap_eq_smul_one]))
    (fun h ↦ by
      simp only [smul_mul_smul_comm]
      rw [AffineHeckeAlgebra.T_braid (.inl h)])
    (fun h ↦ by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, (AffineHeckeAlgebra.commute_T (.inl h)).eq])

variable {v n}

/-- The map to the affine Hecke algebra sends `T i` to `v⁻¹ • T i`. -/
@[simp]
theorem toAffineHeckeAlgebra_T (i : Fin (n - 1)) :
    toAffineHeckeAlgebra v n (T v i) = (↑v⁻¹ : k) • AffineHeckeAlgebra.T i :=
  lift_T _ _ _ _ i

variable (v n)

/-- The polynomial representation of the affine Hecke algebra at `q = v ^ 2` restricts to the
Laurent representation of the type-A Hecke algebra. -/
theorem laurentRepresentation_comp_toAffineHeckeAlgebra :
    (AffineHeckeAlgebra.laurentRepresentation k (v ^ 2) n).comp (toAffineHeckeAlgebra v n) =
      laurentRepresentation k v n :=
  hom_ext fun i ↦ by
    simp [Units.val_pow_eq_pow_val, LaurentRing.adjDemazureLusztig_eq_demazureLusztig_strand]

/-- The type-A Hecke algebra with parameter `v` embeds in the affine Hecke algebra at
`q = v ^ 2`. -/
theorem toAffineHeckeAlgebra_injective : Function.Injective (toAffineHeckeAlgebra v n) :=
  fun a b h ↦ laurentRepresentation_injective v n (by
    rw [← laurentRepresentation_comp_toAffineHeckeAlgebra, AlgHom.comp_apply, AlgHom.comp_apply,
      h])

end TauCeti.TypeAHeckeAlgebra
