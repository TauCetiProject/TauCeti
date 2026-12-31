/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Prod.ExteriorStar
public import TauCeti.LinearAlgebra.ExteriorPower.Quaternionic

import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The quaternionic two-plane decomposition

Let `E = QuadraticAlgebra F a b` with its conjugation `σ`, and let `U = M × N` be the orthogonal
sum of two `E`-planes for a `σ`-sesquilinear form `H`. The exterior square of `U` splits as
`⋀²U = W ⊕ W₀` into the mixed summand `W = M ⊗ N`
(`TauCeti.exteriorPower.prodSquareMixed`) and the diagonal summand `W₀ = ⋀²M ⊕ ⋀²N`
(`TauCeti.exteriorPower.prodSquareDiag`), and the exterior operator `L` of `H` preserves both
(`LinearMap.IsExteriorStar.apply_mem_prodSquareMixed`,
`LinearMap.IsExteriorStar.apply_mem_prodSquareDiag`).

When `H` is Hermitian with volume `J ∈ F`, `⋀²U` is a right module over the quaternion algebra
`B = ℍ[F,a,b,J]` in which `j` acts by `L`. For `i ∈ E` and `J` a unit, the form
`⟨x, y⟩ = b x y - j (J⁻¹ b (L x) y)`, `b = i • h`, built from the Gram form `h` of `H`, is
skew-Hermitian when `σ i = -i`
(`LinearMap.IsSymm.nonempty_basis_rightModule_exteriorStar`,
`LinearMap.IsSymm.skewHermitianForm_exteriorStar_swap`). Since `L` preserves `W` and `W₀`, both
are right `B`-submodules (`TauCeti.QuaternionAlgebra.coe_rightAction_restrict`), and they are
orthogonal for `⟨·, ·⟩`, because they are orthogonal for the Gram form `h`; these orthogonality
theorems hold for every `i ∈ E`. Over a field, when
`J` and the discriminant of `E` are nonzero, `W` has `B`-rank two and `W₀` has `B`-rank one.

This is the decomposition `⋀²U = W ⊕ W₀` of Ichino–Prasanna, (5.11), for `U = B₁ ⊥ B₂`, which
underlies the block restriction of the exceptional isogeny (Proposition 5.10).

## Main results

* `LinearMap.skewHermitianForm_exteriorStar_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag`,
  `LinearMap.skewHermitianForm_exteriorStar_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed`:
  `W` and `W₀` are orthogonal for the quaternionic form.
* `LinearMap.IsSymm.nonempty_basis_rightModule_prodSquareMixed`: `W` is a free right `B`-module of
  rank two.
* `LinearMap.IsSymm.nonempty_basis_rightModule_prodSquareDiag`: `W₀` is a free right `B`-module of
  rank one.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*, (5.11) and
  Proposition 5.10.
-/

public section

open Module exteriorPower MulOpposite TauCeti.QuaternionAlgebra TauCeti.exteriorPower
open scoped Quaternion

namespace LinearMap

section Orthogonal

variable {F : Type*} [CommRing F] {a b : F} {M N : Type*}
  [AddCommGroup M] [Module (QuadraticAlgebra F a b) M]
  [Module.Free (QuadraticAlgebra F a b) M] [Module.Finite (QuadraticAlgebra F a b) M]
  [Subsingleton (⋀[QuadraticAlgebra F a b]^3 M)]
  [AddCommGroup N] [Module (QuadraticAlgebra F a b) N]
  [Module.Free (QuadraticAlgebra F a b) N] [Module.Finite (QuadraticAlgebra F a b) N]
  [Subsingleton (⋀[QuadraticAlgebra F a b]^3 N)]
  {H : M × N →ₛₗ[starRingEnd (QuadraticAlgebra F a b)] M × N →ₗ[QuadraticAlgebra F a b]
    QuadraticAlgebra F a b}
  {vol : ⋀[QuadraticAlgebra F a b]^(finrank (QuadraticAlgebra F a b) (M × N)) (M × N)
    ≃ₗ[QuadraticAlgebra F a b] QuadraticAlgebra F a b}
  {J : F} [Invertible J]
  (h₁ : ∀ m n, H (m, 0) (0, n) = 0) (h₂ : ∀ m n, H (0, n) (m, 0) = 0)
  (hkk : 2 + 2 = finrank (QuadraticAlgebra F a b) (M × N)) (i : QuadraticAlgebra F a b)

include h₁ h₂

/-- **`W ⊥ W₀` for the quaternionic form**: if `M` and `N` are free with vanishing `⋀³` (for
instance of rank two) and orthogonal for `H` on `M × N`, then the form
`⟨x, y⟩ = b x y - j (J⁻¹ b (L x) y)` on `⋀²(M × N)`, `b = i • h`, vanishes for `x` in the mixed
summand and `y` in the diagonal summand. -/
theorem skewHermitianForm_exteriorStar_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag
    {x y : ⋀[QuadraticAlgebra F a b]^2 (M × N)}
    (hx : x ∈ prodSquareMixed (QuadraticAlgebra F a b) M N)
    (hy : y ∈ prodSquareDiag (QuadraticAlgebra F a b) M N) :
    skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2) x y = 0 := by
  rw [skewHermitianForm_eq_zero_iff, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply,
    sesqExteriorPower_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag h₁ h₂ hx hy,
    sesqExteriorPower_eq_zero_of_mem_prodSquareMixed_of_mem_prodSquareDiag h₁ h₂
      ((isExteriorStar_exteriorStar H vol hkk).apply_mem_prodSquareMixed h₁ h₂ x hx) hy,
    smul_zero]
  exact ⟨rfl, rfl⟩

/-- **`W₀ ⊥ W` for the quaternionic form**: if `M` and `N` are free with vanishing `⋀³` (for
instance of rank two) and orthogonal for `H` on `M × N`, then the form
`⟨x, y⟩ = b x y - j (J⁻¹ b (L x) y)` on `⋀²(M × N)`, `b = i • h`, vanishes for `x` in the diagonal
summand and `y` in the mixed summand. -/
theorem skewHermitianForm_exteriorStar_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed
    {x y : ⋀[QuadraticAlgebra F a b]^2 (M × N)}
    (hx : x ∈ prodSquareDiag (QuadraticAlgebra F a b) M N)
    (hy : y ∈ prodSquareMixed (QuadraticAlgebra F a b) M N) :
    skewHermitianForm J (H.exteriorStar vol hkk) (i • H.sesqExteriorPower 2) x y = 0 := by
  rw [skewHermitianForm_eq_zero_iff, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply,
    sesqExteriorPower_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed h₁ h₂ hx hy,
    sesqExteriorPower_eq_zero_of_mem_prodSquareDiag_of_mem_prodSquareMixed h₁ h₂
      ((isExteriorStar_exteriorStar H vol hkk).apply_mem_prodSquareDiag h₁ h₂ x hx) hy,
    smul_zero]
  exact ⟨rfl, rfl⟩

end Orthogonal

section Rank

variable {K : Type*} [Field K] {a b J : K} {M N : Type*}
  [AddCommGroup M] [Module (QuadraticAlgebra K a b) M]
  [Module.Free (QuadraticAlgebra K a b) M] [Module.Finite (QuadraticAlgebra K a b) M]
  [Subsingleton (⋀[QuadraticAlgebra K a b]^3 M)]
  [AddCommGroup N] [Module (QuadraticAlgebra K a b) N]
  [Module.Free (QuadraticAlgebra K a b) N] [Module.Finite (QuadraticAlgebra K a b) N]
  [Subsingleton (⋀[QuadraticAlgebra K a b]^3 N)]
  {H : M × N →ₛₗ[starRingEnd (QuadraticAlgebra K a b)] M × N →ₗ[QuadraticAlgebra K a b]
    QuadraticAlgebra K a b}
  {vol : ⋀[QuadraticAlgebra K a b]^(finrank (QuadraticAlgebra K a b) (M × N)) (M × N)
    ≃ₗ[QuadraticAlgebra K a b] QuadraticAlgebra K a b}

/-- If `M × N` has rank four and `⋀³M`, `⋀³N` vanish, then `M` and `N` both have rank two. -/
private theorem finrank_eq_two_and_finrank_eq_two
    (hkk : 2 + 2 = finrank (QuadraticAlgebra K a b) (M × N)) :
    finrank (QuadraticAlgebra K a b) M = 2 ∧ finrank (QuadraticAlgebra K a b) N = 2 := by
  have hM : finrank (QuadraticAlgebra K a b) M < 3 :=
    exteriorPower.subsingleton_iff_finrank_lt.1 inferInstance
  have hN : finrank (QuadraticAlgebra K a b) N < 3 :=
    exteriorPower.subsingleton_iff_finrank_lt.1 inferInstance
  rw [Module.finrank_prod] at hkk
  omega

/-- **The mixed summand has quaternionic rank two**: let `E = QuadraticAlgebra K a b` over a field
`K` have nonzero discriminant, and let `M` and `N` be free `E`-modules of rank two, orthogonal for
the Hermitian form `H` on `M × N`, whose volume `J ∈ K` is nonzero. Then the mixed summand
`M ⊗ N` of `⋀²(M × N)`, with the right action of `ℍ[K,a,b,J]` in which `j` acts by the exterior
operator, is free of rank two. -/
theorem IsSymm.nonempty_basis_rightModule_prodSquareMixed (hd : QuadraticAlgebra.discr a b ≠ 0)
    (hH : H.IsSymm) (hkk : 2 + 2 = finrank (QuadraticAlgebra K a b) (M × N))
    (hJ : algebraMap K (QuadraticAlgebra K a b) J = H.sesqVolume vol) (hJ0 : J ≠ 0)
    (h₁ : ∀ m n, H (m, 0) (0, n) = 0) :
    letI := rightModule (X := prodSquareMixed (QuadraticAlgebra K a b) M N) _
      (restrict_restrict_eq_algebraMap_smul _
        (hH.exteriorStar_exteriorStar_eq_algebraMap_smul hkk hJ)
        ((isExteriorStar_exteriorStar H vol hkk).apply_mem_prodSquareMixed h₁
          fun m n ↦ hH.eq_iff.1 (h₁ m n)))
    Nonempty (Basis (Fin 2) ℍ[K,a,b,J]ᵐᵒᵖ (prodSquareMixed (QuadraticAlgebra K a b) M N)) := by
  have := Module.Free.of_equiv (prodSquareMixedEquiv (QuadraticAlgebra K a b) M N)
  have := Module.Finite.equiv (prodSquareMixedEquiv (QuadraticAlgebra K a b) M N)
  obtain ⟨hM, hN⟩ := finrank_eq_two_and_finrank_eq_two hkk
  have hr : finrank (QuadraticAlgebra K a b) (prodSquareMixed (QuadraticAlgebra K a b) M N) =
      2 * 2 := by
    rw [← (prodSquareMixedEquiv (QuadraticAlgebra K a b) M N).finrank_eq, finrank_tensorProduct,
      hM, hN]
  exact nonempty_basis_rightModule (X := prodSquareMixed (QuadraticAlgebra K a b) M N)
    (mul_ne_zero hJ0 hd) _ _ hr

/-- **The diagonal summand has quaternionic rank one**: let `E = QuadraticAlgebra K a b` over a
field `K` have nonzero discriminant, and let `M` and `N` be free `E`-modules of rank two,
orthogonal for the Hermitian form `H` on `M × N`, whose volume `J ∈ K` is nonzero. Then the
diagonal summand `⋀²M ⊕ ⋀²N` of `⋀²(M × N)`, with the right action of `ℍ[K,a,b,J]` in which `j`
acts by the exterior operator, is free of rank one. -/
theorem IsSymm.nonempty_basis_rightModule_prodSquareDiag (hd : QuadraticAlgebra.discr a b ≠ 0)
    (hH : H.IsSymm) (hkk : 2 + 2 = finrank (QuadraticAlgebra K a b) (M × N))
    (hJ : algebraMap K (QuadraticAlgebra K a b) J = H.sesqVolume vol) (hJ0 : J ≠ 0)
    (h₁ : ∀ m n, H (m, 0) (0, n) = 0) :
    letI := rightModule (X := prodSquareDiag (QuadraticAlgebra K a b) M N) _
      (restrict_restrict_eq_algebraMap_smul _
        (hH.exteriorStar_exteriorStar_eq_algebraMap_smul hkk hJ)
        ((isExteriorStar_exteriorStar H vol hkk).apply_mem_prodSquareDiag h₁
          fun m n ↦ hH.eq_iff.1 (h₁ m n)))
    Nonempty (Basis (Fin 1) ℍ[K,a,b,J]ᵐᵒᵖ (prodSquareDiag (QuadraticAlgebra K a b) M N)) := by
  have := Module.Free.of_equiv (prodSquareDiagEquiv (QuadraticAlgebra K a b) M N)
  have := Module.Finite.equiv (prodSquareDiagEquiv (QuadraticAlgebra K a b) M N)
  obtain ⟨hM, hN⟩ := finrank_eq_two_and_finrank_eq_two hkk
  have hr : finrank (QuadraticAlgebra K a b) (prodSquareDiag (QuadraticAlgebra K a b) M N) =
      2 * 1 := by
    rw [← (prodSquareDiagEquiv (QuadraticAlgebra K a b) M N).finrank_eq, Module.finrank_prod,
      exteriorPower.finrank_eq, exteriorPower.finrank_eq, hM, hN]
    rfl
  exact nonempty_basis_rightModule (X := prodSquareDiag (QuadraticAlgebra K a b) M N)
    (mul_ne_zero hJ0 hd) _ _ hr

end Rank

end LinearMap
