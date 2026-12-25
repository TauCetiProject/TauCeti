/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.SemilinearAction
public import TauCeti.LinearAlgebra.ExteriorPower.ExteriorStar

import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# The quaternionic exterior space

Let `E = QuadraticAlgebra F a b` with its conjugation `σ`, let `U` be a free `E`-module of rank
four, `H` a `σ`-Hermitian form on `U` and `vol : ⋀⁴U ≃ E` a trivialisation, and suppose that the
volume `J = vol(H)` lies in `F`. The exterior operator `L` of `H` on `⋀²U` is
`σ`-semilinear with `L ∘ L = J` (`LinearMap.IsSymm.exteriorStar_exteriorStar`), so `⋀²U` is a right
module over the quaternion algebra `B = ℍ[F,a,b,J] = E ⊕ j E` in which `j` acts by `L`
(`TauCeti.QuaternionAlgebra.rightAction`).

For a trace-zero `i ∈ E` (`σ i = -i`), the form `b = i • h` built from the Gram form `h` of `H`
on `⋀²U` is skew-Hermitian (`LinearMap.IsSymm.smul_apply_eq_neg_star`) and satisfies
`b (L x) y = b (L y) x` (`LinearMap.IsSymm.smul_sesqExteriorPower_exteriorStar_apply_comm`). Hence

`⟨x, y⟩ = b x y - j (J⁻¹ b (L x) y)`

(`TauCeti.QuaternionAlgebra.skewHermitianForm`), defined when `J` is a unit of `F`, is a
`B`-skew-Hermitian form on `⋀²U`: `⟨x β, y γ⟩ = β* ⟨x, y⟩ γ` and `⟨y, x⟩ = -⟨x, y⟩*`. It is
nondegenerate when `i` is not a zero divisor and the volume is a unit, because the Gram form `h` is
then nondegenerate (`LinearMap.IsSymm.separatingLeft_sesqExteriorPower`).

This is the quaternionic skew-Hermitian space of Ichino–Prasanna, (5.6). The exterior square of a
unitary similitude `g` of `U` with multiplier `ν` acts on it `B`-linearly when `det g = ν ^ 2`,
since it then commutes with `L` (`LinearMap.IsExteriorStar.map_similitude_of_det_eq`).

## Main results

* `LinearMap.IsSymm.exteriorStar_exteriorStar_eq_algebraMap_smul`: `L (L x) = J x`, the relation
  defining the right action of `B` on `⋀²U`.
* `LinearMap.IsSymm.skewHermitianForm_exteriorStar_rightAction_right`,
  `LinearMap.IsSymm.skewHermitianForm_exteriorStar_rightAction_left`,
  `LinearMap.IsSymm.skewHermitianForm_exteriorStar_swap`: the form on `⋀²U` is
  `B`-skew-Hermitian.
* `LinearMap.IsSymm.forall_skewHermitianForm_exteriorStar_eq_zero_iff`: it is nondegenerate.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*, §5.2,
  Lemma 5.4, Remark 5.5 and (5.6).
-/

public section

open Module exteriorPower MulOpposite TauCeti.QuaternionAlgebra
open scoped Quaternion

namespace LinearMap

variable {F : Type*} [CommRing F] {a b : F} {U : Type*} [AddCommGroup U]
  [Module (QuadraticAlgebra F a b) U] [Module.Finite (QuadraticAlgebra F a b) U]
  [Module.Free (QuadraticAlgebra F a b) U]
  {H : U →ₛₗ[starRingEnd (QuadraticAlgebra F a b)] U →ₗ[QuadraticAlgebra F a b]
    QuadraticAlgebra F a b}
  {vol : ⋀[QuadraticAlgebra F a b]^(finrank (QuadraticAlgebra F a b) U) U ≃ₗ[QuadraticAlgebra F a b]
    QuadraticAlgebra F a b}
  {J : F}

/-- **The square of the exterior operator on `⋀²`**: for a Hermitian form `H` on a module of rank
four over `QuadraticAlgebra F a b` whose volume is `J ∈ F`, the exterior operator `L` on `⋀²U`
satisfies `L (L x) = J x`. -/
theorem IsSymm.exteriorStar_exteriorStar_eq_algebraMap_smul (hH : H.IsSymm)
    (hkk : 2 + 2 = finrank (QuadraticAlgebra F a b) U)
    (hJ : algebraMap F (QuadraticAlgebra F a b) J = H.sesqVolume vol)
    (x : ⋀[QuadraticAlgebra F a b]^2 U) :
    H.exteriorStar vol hkk (H.exteriorStar vol hkk x) =
      algebraMap F (QuadraticAlgebra F a b) J • x := by
  rw [hH.exteriorStar_exteriorStar starRingEnd_self_apply vol hkk hkk, hJ]
  norm_num

/-- The first skew-pairing identity on `⋀²`: `b (L x) y = b (L y) x` for `b = i • h`. -/
private theorem IsSymm.smul_sesqExteriorPower_two_exteriorStar_apply_comm (hH : H.IsSymm)
    (hkk : 2 + 2 = finrank (QuadraticAlgebra F a b) U) (i : QuadraticAlgebra F a b)
    (x y : ⋀[QuadraticAlgebra F a b]^2 U) :
    (i • H.sesqExteriorPower 2) (H.exteriorStar vol hkk x) y =
      (i • H.sesqExteriorPower 2) (H.exteriorStar vol hkk y) x := by
  rw [hH.smul_sesqExteriorPower_exteriorStar_apply_comm starRingEnd_self_apply vol hkk i x y,
    neg_one_sq, one_mul]

variable [Invertible J] {i : QuadraticAlgebra F a b}

/-- **Sesquilinearity of the quaternionic form on `⋀²`, on the right**: `⟨x, y γ⟩ = ⟨x, y⟩ γ`
for the form `⟨x, y⟩ = b x y - j (J⁻¹ b (L x) y)` on `⋀²U`, `b = i • h`, and the right action of
`ℍ[F,a,b,J]` in which `j` acts by the exterior operator `L`. -/
theorem IsSymm.skewHermitianForm_exteriorStar_rightAction_right (hH : H.IsSymm)
    (hkk : 2 + 2 = finrank (QuadraticAlgebra F a b) U)
    (hJ : algebraMap F (QuadraticAlgebra F a b) J = H.sesqVolume vol) (hi : star i = -i)
    (x y : ⋀[QuadraticAlgebra F a b]^2 U) (γ : ℍ[F,a,b,J]) :
    skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2) x
        (rightAction (H.exteriorStar vol hkk)
          (hH.exteriorStar_exteriorStar_eq_algebraMap_smul hkk hJ) (op γ) y) =
      skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2) x y * γ :=
  skewHermitianForm_rightAction_right _
    ((hH.sesqExteriorPower starRingEnd_self_apply 2).smul_apply_eq_neg_star hi)
    (hH.smul_sesqExteriorPower_two_exteriorStar_apply_comm hkk i) x y γ

/-- **Sesquilinearity of the quaternionic form on `⋀²`, on the left**: `⟨x β, y⟩ = β* ⟨x, y⟩`
for the form `⟨x, y⟩ = b x y - j (J⁻¹ b (L x) y)` on `⋀²U`, `b = i • h`, and the right action of
`ℍ[F,a,b,J]` in which `j` acts by the exterior operator `L`. -/
theorem IsSymm.skewHermitianForm_exteriorStar_rightAction_left (hH : H.IsSymm)
    (hkk : 2 + 2 = finrank (QuadraticAlgebra F a b) U)
    (hJ : algebraMap F (QuadraticAlgebra F a b) J = H.sesqVolume vol) (hi : star i = -i)
    (x y : ⋀[QuadraticAlgebra F a b]^2 U) (β : ℍ[F,a,b,J]) :
    skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2)
        (rightAction (H.exteriorStar vol hkk)
          (hH.exteriorStar_exteriorStar_eq_algebraMap_smul hkk hJ) (op β) x) y =
      star β * skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2) x y :=
  skewHermitianForm_rightAction_left _
    ((hH.sesqExteriorPower starRingEnd_self_apply 2).smul_apply_eq_neg_star hi)
    (hH.smul_sesqExteriorPower_two_exteriorStar_apply_comm hkk i) x y β

/-- **Skew-Hermitian symmetry of the quaternionic form on `⋀²`**: `⟨y, x⟩ = -⟨x, y⟩*` for the form
`⟨x, y⟩ = b x y - j (J⁻¹ b (L x) y)` on `⋀²U`, `b = i • h`. -/
theorem IsSymm.skewHermitianForm_exteriorStar_swap (hH : H.IsSymm)
    (hkk : 2 + 2 = finrank (QuadraticAlgebra F a b) U) (hi : star i = -i)
    (x y : ⋀[QuadraticAlgebra F a b]^2 U) :
    skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2) y x =
      -star (skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2) x y) :=
  skewHermitianForm_swap
    ((hH.sesqExteriorPower starRingEnd_self_apply 2).smul_apply_eq_neg_star hi)
    (hH.smul_sesqExteriorPower_two_exteriorStar_apply_comm hkk i) x y

/-- **Nondegeneracy of the quaternionic form on `⋀²`**: if the volume of `H` is a unit and `i` is
not a zero divisor, then `⟨x, y⟩ = 0` for all `y` only when `x = 0`, for the form
`⟨x, y⟩ = b x y - j (J⁻¹ b (L x) y)` on `⋀²U`, `b = i • h`. When the volume is `J`, it is a unit
exactly when `J` is a unit of `F`. -/
theorem IsSymm.forall_skewHermitianForm_exteriorStar_eq_zero_iff (hH : H.IsSymm)
    (hkk : 2 + 2 = finrank (QuadraticAlgebra F a b) U)
    (hvol : IsUnit (H.sesqVolume vol)) (hi : i ∈ nonZeroDivisors (QuadraticAlgebra F a b))
    (x : ⋀[QuadraticAlgebra F a b]^2 U) :
    (∀ y, skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2) x y = 0) ↔
      x = 0 := by
  refine forall_skewHermitianForm_eq_zero_iff (fun x hx ↦ ?_) x
  refine hH.separatingLeft_sesqExteriorPower starRingEnd_self_apply vol hvol x fun y ↦ ?_
  exact (mul_left_mem_nonZeroDivisorsLeft_eq_zero_iff hi.1).1
    (by simpa only [LinearMap.smul_apply, smul_eq_mul] using hx y)

end LinearMap
