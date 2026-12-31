/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Galois
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber

/-!
# The kernel of a finite homomorphism on points over a separable closure

Let `φ : A ⟶ B` be a finite homomorphism of abelian varieties over a field `K`, for instance an
isogeny, and let `L` be an extension of `K`. The Galois module `A(Lˢ)[φ]`, here `KerCoeff L φ`, is
finite, which is what finiteness theorems in Galois cohomology ask of a coefficient module. If `φ`
is étale, for instance an isogeny over a field of characteristic zero, it has `deg φ` elements.

## Main results

* `AbelianVariety.kerMapHomEquivKerCoeff`: `A(Lˢ)[φ]` is the kernel of `φ` on the points `A(Lˢ)`.
* `AbelianVariety.natCard_kerCoeff_eq_deg`: for `φ` étale, `A(Lˢ)[φ]` has `deg φ` elements.
* `AbelianVariety.finite_kerCoeff`: for `φ` finite, `A(Lˢ)[φ]` is finite.
* `AbelianVariety.finite_kerCoeff_of_comp_eq_mulBy`: `A(Lˢ)[φ]` is finite for every `φ` that divides
  some `[n]` with `n ≠ 0`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §3 and §6.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} (L : Type u) [Field L] [Algebra K L]
  (φ : A ⟶ B)

/-- The Galois module `A(Lˢ)[φ]` is the kernel of `φ` on the group of points `A(Lˢ)`. -/
noncomputable def kerMapHomEquivKerCoeff :
    (Points.mapHom (SeparableClosure L) φ).ker ≃+ KerCoeff L φ :=
  (A.pointCoeffEquiv L).kerEquivOfComp (ψ := (pointCoeffMap L φ).toAddMonoidHom)
    (B.pointCoeffEquiv L) (pointCoeffMap_pointCoeffEquiv φ)

@[simp]
theorem coe_kerMapHomEquivKerCoeff_apply (P : (Points.mapHom (SeparableClosure L) φ).ker) :
    (kerMapHomEquivKerCoeff L φ P : A.PointCoeff L) = A.pointCoeffEquiv L P := by
  rw [kerMapHomEquivKerCoeff]
  exact AddEquiv.coe_kerEquivOfComp_apply _ _ _ P

@[simp]
theorem coe_kerMapHomEquivKerCoeff_symm_apply (P : KerCoeff L φ) :
    ((kerMapHomEquivKerCoeff L φ).symm P : A.Points (SeparableClosure L)) =
      (A.pointCoeffEquiv L).symm P := by
  rw [kerMapHomEquivKerCoeff]
  exact AddEquiv.coe_kerEquivOfComp_symm_apply _ _ _ P

/-- **The kernel of an étale homomorphism on `A(Lˢ)` has as many elements as the degree.** -/
theorem natCard_kerCoeff_eq_deg [Etale (Hom.toSchemeHom φ)] :
    Nat.card (KerCoeff L φ) = deg φ := by
  rw [← Nat.card_congr (kerMapHomEquivKerCoeff L φ).toEquiv,
    ← natCard_fiber_eq_deg φ (Ω := SeparableClosure L) 1]
  exact Nat.card_congr (Additive.toMul.subtypeEquiv fun P ↦ by
    rw [AddMonoidHom.mem_ker, ← Points.toMul_mapHom, ← toMul_zero,
      Additive.toMul.injective.eq_iff])

/-- **The kernel of a finite homomorphism on `A(Lˢ)` is finite**, in every characteristic. This
applies in particular to isogenies. -/
theorem finite_kerCoeff [IsFinite (Hom.toSchemeHom φ)] : Finite (KerCoeff L φ) :=
  (kerMapHomEquivKerCoeff L φ).toEquiv.finite_iff.mp
    (Points.finite_ker_mapHom φ (SeparableClosure L))

variable {φ} in
/-- **The kernel on `A(Lˢ)` of a homomorphism that divides `[n]` is finite**, for `n ≠ 0`. -/
theorem finite_kerCoeff_of_comp_eq_mulBy {ψ : B ⟶ A} {n : ℤ} (hn : n ≠ 0)
    (h : φ ≫ ψ = mulBy A n) : Finite (KerCoeff L φ) := by
  have : IsFinite (Hom.toSchemeHom φ ≫ Hom.toSchemeHom ψ) := by
    rw [← Hom.toSchemeHom_comp, h]
    exact (isIsogeny_mulBy A hn).isFinite
  have : IsFinite (Hom.toSchemeHom φ) := .of_comp _ (Hom.toSchemeHom ψ)
  exact finite_kerCoeff L φ

end TauCeti.AlgebraicGeometry.AbelianVariety
