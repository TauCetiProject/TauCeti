/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Galois
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Etale

/-!
# The order of the kernel of an isogeny on points over a separable closure

Let `φ : A ⟶ B` be an étale isogeny of abelian varieties over a field `K`, for instance any isogeny
in characteristic zero, and let `L` be an extension of `K`. The Galois module `A(Lˢ)[φ]`, here
`KerCoeff L φ`, has `deg φ` elements. In particular it is finite, which is what finiteness theorems
in Galois cohomology ask of a coefficient module.

## Main results

* `AbelianVariety.IsIsogeny.natCard_kerCoeff`: `A(Lˢ)[φ]` has `deg φ` elements.
* `AbelianVariety.IsIsogeny.finite_kerCoeff`: `A(Lˢ)[φ]` is finite.
* `AbelianVariety.finite_kerCoeff_of_comp_eq_mulBy`: in characteristic zero `A(Lˢ)[φ]` is finite for
  every `φ` that divides some `[n]` with `n ≠ 0`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {φ : A ⟶ B} (L : Type u) [Field L]
  [Algebra K L]

/-- **The kernel of an étale isogeny on `A(Lˢ)` has as many elements as the degree.** -/
theorem IsIsogeny.natCard_kerCoeff (hφ : IsIsogeny φ) [Etale (Hom.toSchemeHom φ)] :
    Nat.card (KerCoeff L φ) = deg φ := by
  rw [← hφ.natCard_ker_eq_deg (SeparableClosure L)]
  refine Nat.card_congr <| ((A.pointCoeffEquiv L).symm.toEquiv.trans Additive.toMul).subtypeEquiv
    fun P ↦ ?_
  rw [AddMonoidHom.mem_ker, MonoidHom.mem_ker, IsMonHom.monoidHom_apply, Equiv.trans_apply,
    AddEquiv.coe_toEquiv, ← Points.toMul_mapHom, ← pointCoeffEquiv_symm_pointCoeffMap,
    toMul_eq_one, EmbeddingLike.map_eq_zero_iff, AddMonoidHom.coe_ofClass]

/-- **The kernel of an étale isogeny on `A(Lˢ)` is finite.** -/
theorem IsIsogeny.finite_kerCoeff (hφ : IsIsogeny φ) [Etale (Hom.toSchemeHom φ)] :
    Finite (KerCoeff L φ) :=
  Nat.finite_of_card_ne_zero (by rw [hφ.natCard_kerCoeff L]; exact (deg_pos hφ).ne')

/-- **The kernel on `A(Lˢ)` of a homomorphism that divides `[n]` is finite**, for `n ≠ 0`, in
characteristic zero. -/
theorem finite_kerCoeff_of_comp_eq_mulBy [CharZero K] {ψ : B ⟶ A} {n : ℤ} (hn : n ≠ 0)
    (h : φ ≫ ψ = mulBy A n) : Finite (KerCoeff L φ) := by
  have hA := isIsogeny_mulBy A hn
  have := hA.etale_of_charZero
  have := hA.finite_kerCoeff L
  -- `A[φ]` is contained in `A[n]`
  refine Finite.of_injective (kerCoeffMap L (𝟙 A) ψ (h.trans (Category.id_comp _).symm))
    fun P Q hPQ ↦ Subtype.ext ?_
  have h' := congrArg Subtype.val hPQ
  rwa [coe_kerCoeffMap, coe_kerCoeffMap, pointCoeffMap_id, DistribMulActionHom.id_apply,
    DistribMulActionHom.id_apply] at h'

end TauCeti.AlgebraicGeometry.AbelianVariety
