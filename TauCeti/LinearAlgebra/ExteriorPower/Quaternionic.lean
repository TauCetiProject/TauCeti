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

When `F` is a field and `J` and the discriminant of `E` are nonzero, `⋀²U`, free of rank six over
`E`, is free of rank three over `B`. Here `E` may be a field or split.

Replacing `vol` by `vol'` with `vol = σ(z) vol'` replaces `L` by `σ(z) L` and `J` by `N(z) J`. The
resulting structure over `ℍ[F,a,b,N(z) J]` is carried to the one over `ℍ[F,a,b,J]` by
`TauCeti.QuaternionAlgebra.normMulEquiv`, which sends `j` to `z j`.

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
* `LinearMap.IsSymm.nonempty_basis_rightModule_exteriorStar`: `⋀²U` is a free right `B`-module of
  rank three.
* `LinearMap.algebraMap_norm_mul_eq_sesqVolume`,
  `LinearMap.IsSymm.rightAction_exteriorStar_normMulEquiv`,
  `LinearMap.normMulEquiv_skewHermitianForm_exteriorStar`: rescaling the trivialisation by a unit
  of `E` changes the volume by its norm and gives the same quaternionic structure, transported
  along `normMulEquiv`.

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

section Rescale

variable {vol' : ⋀[QuadraticAlgebra F a b]^(finrank (QuadraticAlgebra F a b) U) U
    ≃ₗ[QuadraticAlgebra F a b] QuadraticAlgebra F a b}
  (z : (QuadraticAlgebra F a b)ˣ)

omit [Module.Finite (QuadraticAlgebra F a b) U] [Module.Free (QuadraticAlgebra F a b) U] in
/-- **The volume under rescaling of the trivialisation**: if `vol = σ(z) vol'` for a unit `z` and
the volume of `H` for `vol` is `J ∈ F`, then its volume for `vol'` is `N(z) J`. -/
theorem algebraMap_norm_mul_eq_sesqVolume
    (hvol : ∀ w, vol w = star (z : QuadraticAlgebra F a b) * vol' w)
    (hJ : algebraMap F (QuadraticAlgebra F a b) J = H.sesqVolume vol) :
    algebraMap F (QuadraticAlgebra F a b) ((z : QuadraticAlgebra F a b).norm * J) =
      H.sesqVolume vol' := by
  rw [← H.mul_sesqVolume_of_apply_eq_mul hvol, map_mul, hJ,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star, starRingEnd_apply, star_star]

/-- **Rescaling the trivialisation, for the action**: if `vol = σ(z) vol'` for a unit `z`, then
the exterior operator of `vol'` is `σ(z) L`, and the right action of `ℍ[F,a,b,N(z) J]` on `⋀²U`
through it is the right action of `ℍ[F,a,b,J]` through `L`, composed with
`TauCeti.QuaternionAlgebra.normMulEquiv`, which sends `j` to `z j`. -/
theorem IsSymm.rightAction_exteriorStar_normMulEquiv (hH : H.IsSymm)
    (hkk : 2 + 2 = finrank (QuadraticAlgebra F a b) U)
    (hJ : algebraMap F (QuadraticAlgebra F a b) J = H.sesqVolume vol)
    (hvol : ∀ w, vol w = star (z : QuadraticAlgebra F a b) * vol' w)
    (y : ℍ[F,a,b,(z : QuadraticAlgebra F a b).norm * J]) (x : ⋀[QuadraticAlgebra F a b]^2 U) :
    rightAction (H.exteriorStar vol hkk) (hH.exteriorStar_exteriorStar_eq_algebraMap_smul hkk hJ)
        (op (normMulEquiv a b J z y)) x =
      rightAction (H.exteriorStar vol' hkk)
        (hH.exteriorStar_exteriorStar_eq_algebraMap_smul hkk
          (algebraMap_norm_mul_eq_sesqVolume z hvol hJ)) (op y) x :=
  rightAction_normMulEquiv _ z _
    (fun x ↦ by rw [← H.smul_exteriorStar_of_apply_eq_mul hkk hvol, LinearMap.smul_apply]) y x

/-- **Rescaling the trivialisation, for the form**: if `vol = σ(z) vol'` for a unit `z`, then
`TauCeti.QuaternionAlgebra.normMulEquiv` carries the `ℍ[F,a,b,N(z) J]`-valued form on `⋀²U`
built from the exterior operator of `vol'` to the `ℍ[F,a,b,J]`-valued form built from that of
`vol`. With `LinearMap.IsSymm.rightAction_exteriorStar_normMulEquiv`, the identity of `⋀²U` is an
isometry between the two quaternionic structures, transported along `normMulEquiv`. -/
theorem normMulEquiv_skewHermitianForm_exteriorStar [Invertible J]
    [Invertible ((z : QuadraticAlgebra F a b).norm * J)]
    (hkk : 2 + 2 = finrank (QuadraticAlgebra F a b) U)
    (hvol : ∀ w, vol w = star (z : QuadraticAlgebra F a b) * vol' w) (i : QuadraticAlgebra F a b)
    (x y : ⋀[QuadraticAlgebra F a b]^2 U) :
    normMulEquiv a b J z (skewHermitianForm ((z : QuadraticAlgebra F a b).norm * J)
        (H.exteriorStar vol' hkk) (i • H.sesqExteriorPower 2) x y) =
      skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2) x y :=
  normMulEquiv_skewHermitianForm z
    (fun x ↦ by rw [← H.smul_exteriorStar_of_apply_eq_mul hkk hvol, LinearMap.smul_apply]) x y

end Rescale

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

/-- **`⋀²U` is free of rank three over the quaternion algebra**: if `E = QuadraticAlgebra K a b`
over a field `K` has nonzero discriminant and the volume `J ∈ K` of the Hermitian form `H` on `U` is
nonzero, then `⋀²U`, of rank six over `E`, is a free right `ℍ[K,a,b,J]`-module of rank three for the
action in which `j` acts by the exterior operator. The algebra `E` may be a field or split. -/
theorem IsSymm.nonempty_basis_rightModule_exteriorStar {K : Type*} [Field K] {a b J : K}
    {U : Type*} [AddCommGroup U] [Module (QuadraticAlgebra K a b) U]
    [Module.Finite (QuadraticAlgebra K a b) U] [Module.Free (QuadraticAlgebra K a b) U]
    {H : U →ₛₗ[starRingEnd (QuadraticAlgebra K a b)] U →ₗ[QuadraticAlgebra K a b]
      QuadraticAlgebra K a b}
    {vol : ⋀[QuadraticAlgebra K a b]^(finrank (QuadraticAlgebra K a b) U) U
      ≃ₗ[QuadraticAlgebra K a b] QuadraticAlgebra K a b}
    (hd : QuadraticAlgebra.discr a b ≠ 0) (hH : H.IsSymm)
    (hkk : 2 + 2 = finrank (QuadraticAlgebra K a b) U)
    (hJ : algebraMap K (QuadraticAlgebra K a b) J = H.sesqVolume vol) (hJ0 : J ≠ 0) :
    letI := rightModule (H.exteriorStar vol hkk)
      (hH.exteriorStar_exteriorStar_eq_algebraMap_smul hkk hJ)
    Nonempty (Basis (Fin 3) ℍ[K,a,b,J]ᵐᵒᵖ (⋀[QuadraticAlgebra K a b]^2 U)) :=
  nonempty_basis_rightModule (mul_ne_zero hJ0 hd) _ _
    (by rw [exteriorPower.finrank_eq, ← hkk]; rfl)

end LinearMap
