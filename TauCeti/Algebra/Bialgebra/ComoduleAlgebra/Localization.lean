/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Coinvariants of a localization of a comodule algebra

Let `A` be a commutative comodule algebra over a bialgebra `H`, let `S` be a submonoid of
coinvariants of `A`, and let `B` be a localization of `A` at `S` that is a comodule algebra for
which `A → B` intertwines the coactions. Then the coinvariants of `B` are the localization of the
coinvariants of `A` at `S`: taking invariants commutes with inverting invariant functions.
Geometrically, the invariant functions on the invariant open subscheme `Spec B` of `Spec A` are
the invariant functions on `Spec A` with the elements of `S` inverted.

No flatness is assumed. The proof uses that `B ⊗[R] H` is the localization of the `A`-module
`A ⊗[R] H` at `S`: if the image of `a` in `B` is coinvariant, then `coact a` and `a ⊗ 1` agree in
this localization, so `c • coact a = c • (a ⊗ 1)` for some `c ∈ S`, which says that `c * a` is
coinvariant because `c` is.

## Main definitions

* `TauCeti.ComoduleAlgebra.coinvariantsMap`: the restriction to coinvariants of an algebra map
  intertwining the coactions.

## Main results

* `TauCeti.ComoduleAlgebra.map_mem_coinvariants`: an algebra map intertwining the coactions maps
  coinvariants to coinvariants.
* `TauCeti.ComoduleAlgebra.exists_mul_mem_coinvariants_of_algebraMap_mem`: an element of `A` whose
  image in the localization is coinvariant becomes coinvariant after multiplication by an element
  of `S`.
* `TauCeti.ComoduleAlgebra.mem_coinvariants_iff_exists_mul_eq`: the coinvariants of the
  localization are the fractions of a coinvariant of `A` by an element of `S`.
* `TauCeti.ComoduleAlgebra.isLocalization_coinvariants` and
  `TauCeti.ComoduleAlgebra.isLocalization_away_coinvariants`: the coinvariants of the localization
  are the localization of the coinvariants, at `S` and away from one coinvariant element.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, §2 and Chapter 1, §2.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

section Map

variable {R H A B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [Semiring B] [Algebra R B] [ComoduleAlgebra R H B]

/-- An algebra map that intertwines the coactions maps coinvariants to coinvariants. -/
theorem map_mem_coinvariants (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    {a : A} (ha : a ∈ coinvariants R H A) : φ a ∈ coinvariants R H B := by
  rw [mem_coinvariants] at ha ⊢
  rw [hφ, ha, Algebra.TensorProduct.map_tmul, map_one]

/-- The restriction to the coinvariants of an algebra map that intertwines the coactions. -/
noncomputable def coinvariantsMap (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a)) :
    coinvariants R H A →ₐ[R] coinvariants R H B :=
  (φ.comp (coinvariants R H A).val).codRestrict (coinvariants R H B) fun a ↦
    map_mem_coinvariants φ hφ a.property

/-- The restriction to the coinvariants of an algebra map intertwining the coactions is that
map on the underlying elements. -/
@[simp]
theorem coe_coinvariantsMap (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    (a : coinvariants R H A) : (coinvariantsMap φ hφ a : B) = φ a :=
  (rfl)

end Map

section Localization

variable {R H A B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommSemiring B] [Algebra R B] [ComoduleAlgebra R H B] [Algebra A B] [IsScalarTower R A B]

/-- **Clearing the denominator of an invariant.** If `B` is the localization of `A` at a
submonoid `S` of coinvariants and `A → B` intertwines the coactions, then an element of `A` whose
image in `B` is coinvariant becomes coinvariant after multiplication by an element of `S`. -/
theorem exists_mul_mem_coinvariants_of_algebraMap_mem (S : Submonoid A) [IsLocalization S B]
    (hS : S ≤ (coinvariants R H A).toSubmonoid)
    (hAB : ∀ a : A, Comodule.coact (R := R) (C := H) (algebraMap A B a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a))
    {a : A} (ha : algebraMap A B a ∈ coinvariants R H B) :
    ∃ c ∈ S, c * a ∈ coinvariants R H A := by
  -- `B ⊗[R] H` is the localization of the `A`-module `A ⊗[R] H` at `S`.
  let g : A ⊗[R] H →ₗ[A] B ⊗[R] H :=
    TensorProduct.AlgebraTensorModule.rTensor R H (Algebra.linearMap A B)
  have hg (x : A ⊗[R] H) :
      g x = Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R H) x := by
    induction x with
    | tmul a h => simp [g]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [mem_coinvariants, hAB] at ha
  have h : g (Comodule.coact (R := R) (C := H) a) = g (a ⊗ₜ[R] 1) := by
    rw [hg, ha, hg, Algebra.TensorProduct.map_tmul, map_one, IsScalarTower.coe_toAlgHom']
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S g).mp h
  refine ⟨c, c.property, ?_⟩
  rw [mem_coinvariants, coact_mul, mem_coinvariants.mp (hS c.property)]
  simpa [Submonoid.smul_def, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply] using hc

/-- **The coinvariants of a localization.** If `B` is the localization of `A` at a submonoid `S`
of coinvariants and `A → B` intertwines the coactions, then the coinvariants of `B` are the
fractions of a coinvariant of `A` by an element of `S`. -/
theorem mem_coinvariants_iff_exists_mul_eq (S : Submonoid A) [IsLocalization S B]
    (hS : S ≤ (coinvariants R H A).toSubmonoid)
    (hAB : ∀ a : A, Comodule.coact (R := R) (C := H) (algebraMap A B a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a))
    {b : B} :
    b ∈ coinvariants R H B ↔
      ∃ a ∈ coinvariants R H A, ∃ s ∈ S, b * algebraMap A B s = algebraMap A B a := by
  have hmap {a : A} (ha : a ∈ coinvariants R H A) : algebraMap A B a ∈ coinvariants R H B :=
    map_mem_coinvariants (IsScalarTower.toAlgHom R A B) hAB ha
  constructor
  · intro hb
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj S b
    obtain ⟨c, hc, hca⟩ := exists_mul_mem_coinvariants_of_algebraMap_mem S hS hAB
      (has ▸ mul_mem hb (hmap (hS s.property)))
    exact ⟨c * a, hca, c * s, mul_mem hc s.property, by
      rw [map_mul, map_mul, ← has]; ring⟩
  · rintro ⟨a, ha, s, hs, hbs⟩
    have hunit : IsUnit ((algebraMap A B s ⊗ₜ[R] 1 : B ⊗[R] H)) :=
      (IsLocalization.map_units B ⟨s, hs⟩).map
        (Algebra.TensorProduct.includeLeft : B →ₐ[R] B ⊗[R] H)
    have h := mem_coinvariants.mp (hmap ha)
    have hmul : (b * algebraMap A B s) ⊗ₜ[R] (1 : H) = b ⊗ₜ[R] 1 * algebraMap A B s ⊗ₜ[R] 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [← hbs, coact_mul, mem_coinvariants.mp (hmap (hS hs)), hmul] at h
    exact mem_coinvariants.mpr (hunit.mul_left_injective h)

/-- **Taking invariants commutes with localization at invariants.** If `B` is the localization of
`A` at a submonoid `S` of coinvariants and `A → B` intertwines the coactions, then the coinvariants
of `B` are the localization of the coinvariants of `A` at `S`. -/
theorem isLocalization_coinvariants (S : Submonoid A) [IsLocalization S B]
    (hS : S ≤ (coinvariants R H A).toSubmonoid)
    (hAB : ∀ a : A, Comodule.coact (R := R) (C := H) (algebraMap A B a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a)) :
    letI := (coinvariantsMap (IsScalarTower.toAlgHom R A B) hAB).toRingHom.toAlgebra
    IsLocalization (S.comap (coinvariants R H A).val) (coinvariants R H B) := by
  let _ := (coinvariantsMap (IsScalarTower.toAlgHom R A B) hAB).toRingHom.toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨fun s ↦ ?_, fun b ↦ ?_, fun {a a'} h ↦ ?_⟩
  · exact isUnit_coinvariants_iff.mpr (IsLocalization.map_units B ⟨(s : A), s.property⟩)
  · obtain ⟨a, ha, s, hs, hbs⟩ := (mem_coinvariants_iff_exists_mul_eq S hS hAB).mp b.property
    exact ⟨⟨⟨a, ha⟩, ⟨⟨s, hS hs⟩, hs⟩⟩, Subtype.ext hbs⟩
  · obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := S) (S := B)
      (show algebraMap A B a = algebraMap A B a' from congrArg Subtype.val h)
    exact ⟨⟨⟨c, hS c.property⟩, c.property⟩, Subtype.ext hc⟩

/-- **Taking invariants commutes with inverting an invariant.** If `B` is the localization of `A`
away from a coinvariant `x` and `A → B` intertwines the coactions, then the coinvariants of `B`
are the localization of the coinvariants of `A` away from `x`. -/
theorem isLocalization_away_coinvariants {x : A} (hx : x ∈ coinvariants R H A)
    [IsLocalization.Away x B]
    (hAB : ∀ a : A, Comodule.coact (R := R) (C := H) (algebraMap A B a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R H)
        (Comodule.coact (R := R) (C := H) a)) :
    letI := (coinvariantsMap (IsScalarTower.toAlgHom R A B) hAB).toRingHom.toAlgebra
    IsLocalization.Away (⟨x, hx⟩ : coinvariants R H A) (coinvariants R H B) := by
  have hS : Submonoid.powers x ≤ (coinvariants R H A).toSubmonoid :=
    Submonoid.powers_le.mpr hx
  have hpow : Submonoid.powers (⟨x, hx⟩ : coinvariants R H A) =
      (Submonoid.powers x).comap (coinvariants R H A).val := by
    ext a
    simp only [Submonoid.mem_powers_iff, Submonoid.mem_comap]
    exact exists_congr fun m ↦ Subtype.ext_iff
  rw [IsLocalization.Away, hpow]
  exact isLocalization_coinvariants (Submonoid.powers x) hS hAB

end Localization

end TauCeti.ComoduleAlgebra
