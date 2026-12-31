/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Kummer.Cohomology
import TauCeti.CategoryTheory.Sites.SheafCohomology.Kummer
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

/-!
# The second Kummer sequence and the étale first Chern class

Let `X` be a scheme on which `n` is invertible. The boundary map of the Kummer sequence
`0 → μ_n → 𝔾_m → 𝔾_m → 0` on the small étale site, in degree one, composed with étale Hilbert 90
`Pic(X) ≃ H¹(X_ét, 𝔾_m)`, is the *first Chern class*
`c₁ : Pic(X) → H²(X_ét, μ_n)` (`AlgebraicGeometry.Scheme.etaleFirstChernClass`). The long exact
cohomology sequence gives the second Kummer sequence

`1 → Pic(X)/n → H²(X_ét, μ_n) → H²(X_ét, 𝔾_m)[n] → 1`

(`AlgebraicGeometry.Scheme.etale_brauer_kummer_sequence`), the first map induced by `c₁` and the
second by the inclusion `μ_n ⊂ 𝔾_m`. The `n`-torsion of `H²(X_ét, 𝔾_m)` lies in the torsion
subgroup `Br′(X)`, so the last term is the `n`-torsion of the cohomological Brauer group.

Read elementwise: `c₁(L)` vanishes exactly when `L` is an `n`-th power
(`AlgebraicGeometry.Scheme.etaleFirstChernClass_eq_one_iff`), a class of `H²(X_ét, μ_n)` maps to
zero in `H²(X_ét, 𝔾_m)` exactly when it is a Chern class
(`AlgebraicGeometry.Scheme.exists_etaleFirstChernClass_eq_iff`), and every `n`-torsion class of
`H²(X_ét, 𝔾_m)` comes from `H²(X_ét, μ_n)`. The last statement holds in every degree
(`AlgebraicGeometry.Scheme.exists_map_muToGmEtale_eq`).

## References

* [Stacks Project, Lemma 59.28.1 (03PL)](https://stacks.math.columbia.edu/tag/03PL) and the
  long exact sequence after
  [Remark 59.28.2 (03PM)](https://stacks.math.columbia.edu/tag/03PM).
-/

public noncomputable section

open CategoryTheory Sheaf TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u w

variable (X : Scheme.{u}) {n : ℕ}

section Boundary

variable (hn : IsUnit (n : Γ(X, ⊤)))

/-- The Kummer boundary `Pic(X)/n → H²(X_ét, μ_n)` for an invertible exponent `n`: the connecting
map of the étale Kummer sequence in degree one, read on Picard classes through Hilbert 90. -/
def etalePicKummerBoundary :
    TauCeti.powerClassQuotient (LineBundleClass X) n →* Multiplicative ((muEtale X n).H 2) :=
  H.kummerBoundary (shortExact_muToGmEtale_powHomEtale X hn) (powHomEtale_eq_nsmul_id X n) 1
    X.hilbert90

/-- The first Chern class `c₁ : Pic(X) → H²(X_ét, μ_n)` for an invertible exponent `n`: the
connecting map of the étale Kummer sequence `0 → μ_n → 𝔾_m → 𝔾_m → 0` applied to the class of a
line bundle in `H¹(X_ét, 𝔾_m)` given by Hilbert 90. -/
def etaleFirstChernClass : LineBundleClass X →* Multiplicative ((muEtale X n).H 2) :=
  (etalePicKummerBoundary X hn).comp (TauCeti.powerClassHom (LineBundleClass X) n)

/-- The Chern class is the Kummer connecting map applied to the Hilbert 90 class. -/
lemma etaleFirstChernClass_apply (L : LineBundleClass X) :
    etaleFirstChernClass X hn L = .ofAdd
      (H.δ (shortExact_muToGmEtale_powHomEtale X hn) 1 2 rfl (X.hilbert90 L).toAdd) := by
  rw [etaleFirstChernClass, MonoidHom.comp_apply, TauCeti.powerClassHom_apply,
    etalePicKummerBoundary, H.kummerBoundary_mk]

/-- On the class of a line bundle, the Kummer boundary is its Chern class. -/
@[simp]
lemma etalePicKummerBoundary_mk (L : LineBundleClass X) :
    etalePicKummerBoundary X hn (QuotientGroup.mk L) = etaleFirstChernClass X hn L := by
  rw [etaleFirstChernClass, MonoidHom.comp_apply, TauCeti.powerClassHom_apply]

end Boundary

section Projection

variable [HasExt.{w} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]

/-- The map `H²(X_ét, μ_n) → H²(X_ét, 𝔾_m)[n]` induced by the inclusion `μ_n ⊂ 𝔾_m`. -/
def etaleBrauerKummerProj (n : ℕ) : Multiplicative ((muEtale X n).H 2) →*
    (powMonoidHom (α := Multiplicative ((GmEtale X).H 2)) n).ker :=
  H.kummerProj (f := muToGmEtale X n)
    (by rw [← powHomEtale_eq_nsmul_id, muToGmEtale_comp_powHomEtale]) 2 (MulEquiv.refl _)

/-- The projection is the map induced on second cohomology by the inclusion `μ_n ⊂ 𝔾_m`. -/
@[simp]
lemma coe_etaleBrauerKummerProj (y : Multiplicative ((muEtale X n).H 2)) :
    (etaleBrauerKummerProj X n y : Multiplicative ((GmEtale X).H 2)) =
      .ofAdd (H.map (muToGmEtale X n) 2 y.toAdd) := by
  rw [etaleBrauerKummerProj, H.coe_kummerProj, MulEquiv.refl_symm, MulEquiv.refl_apply]

/-- For `n` invertible on `X`, every `n`-torsion class of `H^q(X_ét, 𝔾_m)` comes from
`H^q(X_ét, μ_n)`, in every degree `q`. -/
theorem exists_map_muToGmEtale_eq (hn : IsUnit (n : Γ(X, ⊤))) {q : ℕ} {x : (GmEtale X).H q}
    (hx : n • x = 0) : ∃ y : (muEtale X n).H q, H.map (muToGmEtale X n) q y = x :=
  (H.exact_map_map (shortExact_muToGmEtale_powHomEtale X hn) q x).1
    ((map_powHomEtale_apply X n q x).trans hx)

end Projection

variable (hn : IsUnit (n : Γ(X, ⊤)))

/-- **The second étale Kummer sequence.** For `n` invertible on `X`, the sequence
`1 → Pic(X)/n → H²(X_ét, μ_n) → H²(X_ét, 𝔾_m)[n] → 1` is exact. -/
theorem etale_brauer_kummer_sequence :
    Function.Injective (etalePicKummerBoundary X hn) ∧
      Function.MulExact (etalePicKummerBoundary X hn) (etaleBrauerKummerProj X n) ∧
      Function.Surjective (etaleBrauerKummerProj X n) :=
  H.kummer_sequence (shortExact_muToGmEtale_powHomEtale X hn)
    (powHomEtale_eq_nsmul_id X n) 1 X.hilbert90 (MulEquiv.refl _)

/-- The Chern class of a line bundle vanishes in `H²(X_ét, μ_n)` exactly when the bundle is an
`n`-th power in `Pic(X)`. -/
theorem etaleFirstChernClass_eq_one_iff {L : LineBundleClass X} :
    etaleFirstChernClass X hn L = 1 ↔ ∃ M : LineBundleClass X, M ^ n = L := by
  rw [← etalePicKummerBoundary_mk, ← map_one (etalePicKummerBoundary X hn),
    (etale_brauer_kummer_sequence X hn).1.eq_iff, QuotientGroup.eq_one_iff,
    TauCeti.mem_powerSubgroup_iff]

/-- A class of `H²(X_ét, μ_n)` maps to zero in `H²(X_ét, 𝔾_m)` exactly when it is the Chern class
of a line bundle. -/
theorem exists_etaleFirstChernClass_eq_iff {y : (muEtale X n).H 2} :
    (∃ L : LineBundleClass X, etaleFirstChernClass X hn L = .ofAdd y) ↔
      H.map (muToGmEtale X n) 2 y = 0 := by
  have h := (etale_brauer_kummer_sequence X hn).2.1 (.ofAdd y)
  rw [← Subtype.coe_inj, coe_etaleBrauerKummerProj, OneMemClass.coe_one, toAdd_ofAdd,
    ← ofAdd_zero, Equiv.apply_eq_iff_eq] at h
  rw [h, Set.mem_range, (TauCeti.powerClassHom_surjective (LineBundleClass X) n).exists]
  simp only [TauCeti.powerClassHom_apply, etalePicKummerBoundary_mk]

end AlgebraicGeometry.Scheme
