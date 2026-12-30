/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.FiniteKernel
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints

/-!
# The kernel of a homomorphism on geometric points

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `Ω` an algebraically
closed extension of `K`. The order of the kernel of `A(Ω) → B(Ω)` does not change when `Ω` is
replaced by an extension that is a domain (`AbelianVariety.Points.natCard_ker_mapHom_congr`). If `f`
is finite, then the geometric points of its kernel do not change under such an extension; otherwise
both kernels are infinite.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety.Points

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- **The order of the kernel on geometric points is invariant under extension of scalars.** For an
algebraically closed extension `Ω` of `K` and a homomorphism `ψ : Ω → L` of `K`-algebras to a
domain, the kernels of `A(Ω) → B(Ω)` and `A(L) → B(L)` have the same number of elements. If they are
infinite, both sides are `0`. -/
theorem natCard_ker_mapHom_congr (f : A ⟶ B) {Ω L : Type u} [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [CommRing L] [IsDomain L] [Algebra K L] (ψ : Ω →ₐ[K] L) :
    Nat.card (mapHom Ω f).ker = Nat.card (mapHom L f).ker := by
  by_cases hf : IsFinite (Hom.toSchemeHom f)
  · -- extension of scalars along `ψ` maps the lifts of `0` bijectively onto the lifts of `0`
    have h0 : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (mapHom Ω f 0).toMul.left =
        (mapHom L f 0).toMul.left := by
      rw [← map_zero (map ψ), ← map_mapHom, toMul_map_left]
    rw [natCard_ker_mapHom_eq_natCard_comp_eq f 0, natCard_ker_mapHom_eq_natCard_comp_eq f 0, ← h0]
    exact Nat.card_congr (.ofBijective _ ((Hom.toSchemeHom f).bijective_comp_of_isIntegralHom _ _))
  · -- both kernels are infinite, since `ψ` maps the first one injectively to the second one
    have : Infinite (mapHom Ω f).ker :=
      not_finite_iff_infinite.mp (mt (isFinite_toSchemeHom_iff_finite_ker_mapHom f Ω).mpr hf)
    have : Infinite (mapHom L f).ker := .of_injective (β := (mapHom Ω f).ker)
      (Subtype.map (map ψ)
        (AddMonoidHom.ker_le_comap_ker_of_comp_eq (AddMonoidHom.ext (map_mapHom ψ f))))
      (Subtype.map_injective _ (map_injective ψ))
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

end TauCeti.AlgebraicGeometry.AbelianVariety.Points
