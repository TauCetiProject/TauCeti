/-
Copyright (c) 2026 Nicolas Diaz-Wahl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Diaz-Wahl, Claude
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.CategoryTheory.Abelian.LeftDerived.Additive
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.Flat.Extensions

/-!
# `Tor` with a quotient of the ring by an ideal

Let `K` be an ideal of a commutative ring `A`. We relate the vanishing of `Tor` with `A ⧸ K` to
elementary conditions on modules.

## Main results

* `ModuleCat.isZero_Tor_one_quotient_of_ker_inf_le`: for a surjection `π : F → M` with
  `ker π ∩ K F ⊆ K (ker π)`, if `Tor₁(F, A ⧸ K)` vanishes, so does `Tor₁(M, A ⧸ K)`.
* `ModuleCat.isZero_Tor_quotient_of_bijective_smul`: if `r` acts bijectively on `C`, then
  `Torₙ(C, A ⧸ r) = 0` for all `n`.
* `ModuleCat.torsionBy_le_annihilator_smul_top_of_isZero_Tor_one`: if `Tor₁(A ⧸ r, N) = 0`, the
  elements of `N` killed by `r` are combinations of multiples `a • z` with `a r = 0`.

Adapted from LogPrismatic (https://github.com/NicolasDiaz-WahlMath/LogPrismatic, Apache 2.0) by the
same authors.
-/

public section

open CategoryTheory Limits MonoidalCategory TensorProduct TauCeti

universe u

namespace ModuleCat

variable {A : Type u} [CommRing A]

/-- Let `π : F → M` be surjective with `ker π ∩ K F ⊆ K (ker π)`. Then `Tor₁(M, A ⧸ K)` vanishes
if `Tor₁(F, A ⧸ K)` does. -/
theorem isZero_Tor_one_quotient_of_ker_inf_le {K : Ideal A} {F M : Type u} [AddCommGroup F]
    [Module A F] [AddCommGroup M] [Module A M] {π : F →ₗ[A] M} (hπ : Function.Surjective π)
    (h : LinearMap.ker π ⊓ K • ⊤ ≤ K • LinearMap.ker π)
    (hF : IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A F)).obj (.of A (A ⧸ K)))) :
    IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A M)).obj (.of A (A ⧸ K))) := by
  have hS := shortComplex_shortExact
    (shortComplexOfCompEqZero (LinearMap.ker π).subtype π (LinearMap.comp_ker_subtype π))
    (LinearMap.exact_subtype_ker_map π) (Submodule.subtype_injective _) hπ
  exact hS.isZero_Tor_one_X₃ _ hF ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp
    ((LinearMap.ker π).lTensor_quotient_subtype_injective h))

/-- If `r` acts bijectively on `C`, then `Torₙ(C, A ⧸ r) = 0` for all `n`: this is `Tor` over
`A[1/r]`, and `A[1/r] ⊗ A ⧸ r = 0`. -/
theorem isZero_Tor_quotient_of_bijective_smul {r : A} {C : Type u} [AddCommGroup C]
    [Module A C] (h : Function.Bijective fun c : C ↦ r • c) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj (.of A C)).obj (.of A (A ⧸ Ideal.span {r}))) := by
  let B := Localization.Away r
  let := h.localizationAwayModule B
  have := h.isScalarTower_localizationAwayModule B
  refine IsZero.of_iso ?_ (((Tor (ModuleCat.{u} A) n).mapIso
    (restrictScalarsAlgebraMapIso (R := A) (S := B) C).symm).app _)
  have hf : (algebraMap A B).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers r))
  refine (isZero_Tor_restrictScalars_iff _ hf _ _ n).mpr ?_
  have : Subsingleton (B ⊗[A] (A ⧸ Ideal.span {r})) :=
    subsingleton_tensorProduct_of_isTorsionBySet_right (I := Ideal.span {r}) (by
      rw [Ideal.smul_top_eq_map, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_eq_top.mpr (IsLocalization.Away.algebraMap_isUnit r),
        Submodule.restrictScalars_top])
      ((Ideal.span {r}).isTorsionBySet_of_isScalarTower _)
  have : (((Tor (ModuleCat.{u} B) n).obj (.of B C))).Additive :=
    inferInstanceAs (((tensoringLeft (ModuleCat.{u} B)).obj (.of B C)).leftDerived n).Additive
  exact Functor.map_isZero _ ((isZero_of_subsingleton
    (.of B (B ⊗[A] (A ⧸ Ideal.span {r})))).of_iso
      (extendScalarsAlgebraMapIso (S := B) (.of A (A ⧸ Ideal.span {r}))))

/-- If `Tor₁(A ⧸ r, N) = 0`, every element of `N` killed by `r` is a combination of multiples
`a • z` with `a r = 0`. For flat `N` this is `Module.Flat.torsionBy_eq_annihilator_smul_top`. -/
theorem torsionBy_le_annihilator_smul_top_of_isZero_Tor_one {r : A} {N : Type u} [AddCommGroup N]
    [Module A N] (h : IsZero (((Tor (ModuleCat.{u} A) 1).obj (.of A (A ⧸ Ideal.span {r}))).obj
      (.of A N))) :
    Submodule.torsionBy A N r ≤ (Ideal.span {r}).annihilator • ⊤ := by
  intro y hy
  have hinj : Function.Injective ((Ideal.span {r}).subtype.rTensor N) :=
    (Ideal.span {r}).shortExact_quotientShortComplex.rTensor_injective_of_isZero_Tor_one
      (.of A N) h
  obtain ⟨κ, a, z, hz, ha⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective A
      (m := fun _ : Unit ↦ r) (n := fun _ ↦ y) (by rwa [Set.range_const])
      ((TensorProduct.lid A N).injective (by simpa using hy))
  rw [show y = ∑ j, a () j • z j from hz ()]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [Submodule.mem_annihilator_span_singleton]
  simpa using ha j

end ModuleCat
