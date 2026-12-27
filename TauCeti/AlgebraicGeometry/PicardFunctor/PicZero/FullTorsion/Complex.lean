/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.FullTorsion
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Complex
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Torsion

/-!
# Full `ℓ`-torsion of the Picard group of a curve over a subfield of `ℂ`

Let `X` be a smooth proper geometrically connected curve of genus `g` over a field `K` together
with an embedding `K → ℂ` (an instance `[Algebra K ℂ]`), for instance a number field, `ℝ`, `ℂ`, or
a finite extension of `ℚ_p` with a chosen complex embedding. For every prime `ℓ` this file proves,
with no further hypothesis, that there is a finite separable extension `L / K` such that `X_L` has
an `L`-rational point and `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ (2g)`; for `g ≥ 2`, the extension can be chosen of
degree at most `(2g - 2) · (ℓ ^ (2g))!`. These are the extension and the degree bound of the
Stacks Project's proof of the semistable reduction theorem, Section 55.18.

The extension is built in
`AlgebraicGeometry.Scheme.exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`
from three inputs on the group scheme `Pic⁰_{X/K}[ℓ]`: it is finite and étale over `K`, and of rank
`ℓ ^ (2g)`. The first two hold whenever `ℓ` is nonzero in `K`
(`isFinite_torsion_picardComponent_zero`, `etale_torsion_picardComponent_zero`), in particular in
characteristic zero. The rank is the degree of multiplication by `ℓ` on the Jacobian
(`finrank_torsion_picardComponent_zero`), an abelian variety of dimension `g`
(`dim_jacobian`), and over a subfield of `ℂ` that degree is `ℓ ^ (2g)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`, proved by complex
uniformisation).

## Main results

In the namespace `AlgebraicGeometry.Scheme`:

* `finrank_torsion_picardComponent_zero_complex`: for `n ≠ 0`, the `n`-torsion of
  `Pic⁰_{X/K}` has rank `|n| ^ (2g)` over `K`.
* `exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_complex`:
  after a finite separable extension `L / K`, the curve `X_L` has a rational point and
  `Pic(X_L)[ℓ] ≅ (ℤ/ℓℤ) ^ (2g)`.
* `exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus_complex`:
  in genus `g ≥ 2`, such an extension exists of degree at most `(2g - 2) · (ℓ ^ (2g))!`.

## References

* The Stacks Project, [Section 55.18](https://stacks.math.columbia.edu/tag/0CDL), Theorem
  [0CDM](https://stacks.math.columbia.edu/tag/0CDM), with the degree bound
  [55.18.0.1 (0CEJ)](https://stacks.math.columbia.edu/tag/0CEJ).
* D. Mumford, *Abelian Varieties*, §1 and §4, Application 2.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open Module (finrank)

namespace AlgebraicGeometry.Scheme

variable {K : Type} [Field K] [Algebra K ℂ] (X : Scheme.{0}) [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))]

/-- **The rank of the torsion of `Pic⁰` over a subfield of `ℂ`.** Let `X` be a smooth proper
geometrically connected curve of genus `g` over a subfield `K` of `ℂ`. For every nonzero integer
`n`, the `n`-torsion `Pic⁰_{X/K}[n]` of the scheme `picardComponent (X ↘ Spec K) 0` representing
`Pic⁰_{X/K}` has rank `|n| ^ (2g)` over `K`. -/
theorem finrank_torsion_picardComponent_zero_complex {n : ℤ} (hn : n ≠ 0)
    (s : Spec (.of K)) :
    (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) n).X.hom.finrank s =
      n.natAbs ^ (2 * X.genus K) := by
  rw [X.finrank_torsion_picardComponent_zero hn s,
    AbelianVariety.deg_mulBy_of_dim_eq _ X.dim_jacobian]

variable {ℓ : ℕ} (hℓ : ℓ.Prime)
include hℓ

/-- **Full `ℓ`-torsion of the Picard group over a subfield of `ℂ`.** Let `X` be a smooth proper
geometrically connected curve of genus `g` over a subfield `K` of `ℂ`, and let `ℓ` be a prime. Then
there is a finite separable extension `L / K` such that `X_L` has an `L`-rational point and the
`ℓ`-torsion of the Picard group of `X_L` is isomorphic to `(ℤ/ℓℤ) ^ (2g)`. -/
theorem exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_complex :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), Module.Finite K L ∧ Algebra.IsSeparable K L ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin (2 * X.genus K) → ZMod ℓ)) := by
  have : CharZero K := (algebraMap K ℂ).charZero
  have hℓK : ((ℓ : ℤ) : K) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have := X.isFinite_torsion_picardComponent_zero hℓK
  have := X.etale_torsion_picardComponent_zero hℓK
  exact X.exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom hℓ
    (IsLocalRing.closedPoint K) ((X.finrank_torsion_picardComponent_zero_complex
      (by exact_mod_cast hℓ.ne_zero) _).trans (by rw [Int.natAbs_natCast]))

/-- **Full `ℓ`-torsion of the Picard group over a subfield of `ℂ`, with the degree bound.** Let `X`
be a smooth proper geometrically connected curve of genus `g ≥ 2` over a subfield `K` of `ℂ`, and
let `ℓ` be a prime. Then there is a finite separable extension `L / K` of degree at most
`(2g - 2) · (ℓ ^ (2g))!` such that `X_L` has an `L`-rational point and the `ℓ`-torsion of the
Picard group of `X_L` is isomorphic to `(ℤ/ℓℤ) ^ (2g)`. -/
theorem exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus_complex
    (hg : 2 ≤ X.genus K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), Module.Finite K L ∧
      finrank K L ≤ (2 * X.genus K - 2) * (ℓ ^ (2 * X.genus K)).factorial ∧
      Algebra.IsSeparable K L ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin (2 * X.genus K) → ZMod ℓ)) := by
  have : CharZero K := (algebraMap K ℂ).charZero
  have hℓK : ((ℓ : ℤ) : K) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have := X.isFinite_torsion_picardComponent_zero hℓK
  have := X.etale_torsion_picardComponent_zero hℓK
  have h := X.exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus
    hℓ (IsLocalRing.closedPoint K) ((X.finrank_torsion_picardComponent_zero_complex
      (by exact_mod_cast hℓ.ne_zero) _).trans (by rw [Int.natAbs_natCast]))
    (by rwa [genus_def] at hg)
  rwa [← genus_def] at h

end AlgebraicGeometry.Scheme
