/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Etale.Cohomology
public import TauCeti.AlgebraicGeometry.Sites.Etale.Kummer.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Kummer

/-!
# The first Kummer sequence on the small étale site

For an invertible exponent `n`, first cohomology of `μ_n` is an extension of
the `n`-torsion in the Picard group by global units modulo `n`-th powers.
Here `CategoryTheory.Sheaf.H.kummer_sequence` gives the extension in degree one,
with `unitsMulEquivEtaleH0` from `MultiplicativeGroup` identifying global units with
`H⁰(X_ét, 𝔾_m)` and `hilbert90` identifying the Picard group with `H¹(X_ét, 𝔾_m)`.
When the Picard group has no `n`-torsion, for instance on the spectrum of a local ring, the
boundary is an isomorphism `Γ(X, 𝒪_X)ˣ ⧸ (Γ(X, 𝒪_X)ˣ)ⁿ ≃ H¹(X_ét, μ_n)`
(`AlgebraicGeometry.Scheme.etaleMuH1MulEquivPowerClassQuotient`), and on `Spec R` it identifies
`H¹(X_ét, μ_n)` with `Rˣ ⧸ (Rˣ)ⁿ`
(`AlgebraicGeometry.Scheme.etaleMuH1MulEquivPowerClassQuotientSpec`).

## References

* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK).
-/

public noncomputable section

open CategoryTheory Sheaf TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u w

variable (X : Scheme.{u}) {n : ℕ}

variable (hn : IsUnit (n : Γ(X, ⊤)))

section Boundary

variable [HasExt.{w} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]

/-- The étale Kummer boundary on global units modulo `n`-th powers for invertible `n`. -/
def etaleKummerBoundary : TauCeti.powerClassQuotient Γ(X, ⊤)ˣ n →*
    Multiplicative ((muEtale X n).H 1) :=
  H.kummerBoundary (shortExact_muToGmEtale_powHomEtale X hn)
    (powHomEtale_eq_nsmul_id X n) 0 (unitsMulEquivEtaleH0 X)

/-- The class of a global unit maps to its connecting class. -/
@[simp]
lemma etaleKummerBoundary_mk (x : Γ(X, ⊤)ˣ) :
    etaleKummerBoundary X hn (QuotientGroup.mk x) = .ofAdd
      (H.δ (shortExact_muToGmEtale_powHomEtale X hn) 0 1 rfl
        ((H.equiv₀ (GmEtale X) (Etale.mkIdTerminal X)).symm (Additive.ofMul x))) := by
  rw [etaleKummerBoundary, H.kummerBoundary_mk, unitsMulEquivEtaleH0_apply, toAdd_ofAdd]

end Boundary

/-- For every `n`, inclusion of `μ_n` into the units gives a Picard class killed by `n`. -/
def etaleKummerProj (n : ℕ) : Multiplicative ((muEtale X n).H 1) →*
    (powMonoidHom (α := LineBundleClass X) n).ker :=
  H.kummerProj (f := muToGmEtale X n)
    (by rw [← powHomEtale_eq_nsmul_id, muToGmEtale_comp_powHomEtale]) 1 X.hilbert90

/-- Under Hilbert 90 the projected line bundle corresponds to the class induced by
the inclusion of the roots of unity into the units. -/
@[simp]
lemma hilbert90_etaleKummerProj (y : Multiplicative ((muEtale X n).H 1)) :
    X.hilbert90 (etaleKummerProj X n y) = .ofAdd (H.map (muToGmEtale X n) 1 y.toAdd) := by
  simp only [etaleKummerProj, H.coe_kummerProj, MulEquiv.apply_symm_apply]

/-- The first étale Kummer sequence for an invertible exponent. -/
theorem etale_kummer_sequence :
    Function.Injective (etaleKummerBoundary X hn) ∧
      Function.MulExact (etaleKummerBoundary X hn) (etaleKummerProj X n) ∧
      Function.Surjective (etaleKummerProj X n) :=
  -- At degree zero the two maps are the boundary and projection above by definition.
  -- The proofs that the composite with multiplication by n vanishes agree by proof irrelevance.
  H.kummer_sequence (shortExact_muToGmEtale_powHomEtale X hn)
    (powHomEtale_eq_nsmul_id X n) 0 (unitsMulEquivEtaleH0 X) X.hilbert90

section PowerClass

variable [Subsingleton (powMonoidHom (α := LineBundleClass X) n).ker]

/-- **First étale cohomology of `μ_n` with trivial Picard `n`-torsion.** For `n` invertible on `X`,
if no nontrivial line bundle on `X` has trivial `n`-th power, then first étale cohomology of `μ_n`
is the group of global units modulo `n`-th powers. The inverse is the Kummer boundary
(`etaleMuH1MulEquivPowerClassQuotient_symm_apply`). -/
def etaleMuH1MulEquivPowerClassQuotient :
    Multiplicative ((muEtale X n).H 1) ≃* TauCeti.powerClassQuotient Γ(X, ⊤)ˣ n :=
  (H.kummerBoundaryMulEquiv (shortExact_muToGmEtale_powHomEtale X hn)
    (powHomEtale_eq_nsmul_id X n) 0 (unitsMulEquivEtaleH0 X) X.hilbert90).symm

/-- The inverse equivalence sends each power class to its Kummer boundary. -/
lemma etaleMuH1MulEquivPowerClassQuotient_symm_apply
    (q : TauCeti.powerClassQuotient Γ(X, ⊤)ˣ n) :
    (etaleMuH1MulEquivPowerClassQuotient X hn).symm q = etaleKummerBoundary X hn q :=
  H.kummerBoundaryMulEquiv_apply _ _ _ _ _ q

/-- The equivalence cancels the Kummer boundary. -/
@[simp↓]
lemma etaleMuH1MulEquivPowerClassQuotient_apply_boundary
    (q : TauCeti.powerClassQuotient Γ(X, ⊤)ˣ n) :
    etaleMuH1MulEquivPowerClassQuotient X hn (etaleKummerBoundary X hn q) = q :=
  H.kummerBoundaryMulEquiv_symm_kummerBoundary _ _ _ _ _ q

/-- The Kummer boundary cancels the equivalence. -/
@[simp↓]
lemma etaleKummerBoundary_apply_etaleMuH1MulEquivPowerClassQuotient
    (y : Multiplicative ((muEtale X n).H 1)) :
    etaleKummerBoundary X hn (etaleMuH1MulEquivPowerClassQuotient X hn y) = y :=
  H.kummerBoundary_kummerBoundaryMulEquiv_symm _ _ _ _ _ y

/-- The Kummer connecting class of a global unit maps to its class modulo powers. -/
@[simp↓]
lemma etaleMuH1MulEquivPowerClassQuotient_apply_δ (x : Γ(X, ⊤)ˣ) :
    etaleMuH1MulEquivPowerClassQuotient X hn (.ofAdd
      (H.δ (shortExact_muToGmEtale_powHomEtale X hn) 0 1 rfl
        (unitsMulEquivEtaleH0 X x).toAdd)) = QuotientGroup.mk x :=
  H.kummerBoundaryMulEquiv_symm_δ _ _ _ _ _ x

end PowerClass

section Spec

variable (R : Type u) [CommRing R]
  [Subsingleton (powMonoidHom (α := LineBundleClass (Spec (.of R))) n).ker]

/-- **First étale cohomology of `μ_n` on a spectrum.** For `n` invertible in `R`, if the Picard
group of `Spec R` has no `n`-torsion, then first étale cohomology of `μ_n` on `Spec R` is the group
`Rˣ ⧸ (Rˣ)ⁿ` of units modulo `n`-th powers. The inverse sends the class of a unit to its Kummer
boundary (`etaleMuH1MulEquivPowerClassQuotientSpec_symm_mk`). -/
def etaleMuH1MulEquivPowerClassQuotientSpec (hn : IsUnit (n : R)) :
    Multiplicative ((muEtale (Spec (.of R)) n).H 1) ≃* TauCeti.powerClassQuotient Rˣ n :=
  (H.kummerBoundaryMulEquiv (shortExact_muToGmEtale_powHomEtale (Spec (.of R))
      (by simpa using hn.map (ΓSpecIso (.of R)).inv.hom))
    (powHomEtale_eq_nsmul_id _ n) 0
    ((Units.mapEquiv (ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toMulEquiv).trans
      (unitsMulEquivEtaleH0 (Spec (.of R)))) (hilbert90 (Spec (.of R)))).symm

/-- On a spectrum the Kummer connecting class of a unit maps to its class modulo powers. -/
@[simp↓]
lemma etaleMuH1MulEquivPowerClassQuotientSpec_apply_δ (hn : IsUnit (n : R)) (x : Rˣ) :
    etaleMuH1MulEquivPowerClassQuotientSpec R hn (.ofAdd
      (H.δ (shortExact_muToGmEtale_powHomEtale (Spec (.of R))
        (by simpa using hn.map (ΓSpecIso (.of R)).inv.hom)) 0 1 rfl
        (unitsMulEquivEtaleH0 (Spec (.of R)) (Units.mapEquiv
          (ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toMulEquiv x)).toAdd)) =
      QuotientGroup.mk x :=
  -- `MulEquiv.trans_apply` identifies the two maps applied to `x` with their composite.
  H.kummerBoundaryMulEquiv_symm_δ _ _ _ _ _ x

/-- On a spectrum the inverse equivalence sends the class of a unit to its Kummer connecting
class. -/
lemma etaleMuH1MulEquivPowerClassQuotientSpec_symm_mk (hn : IsUnit (n : R)) (x : Rˣ) :
    (etaleMuH1MulEquivPowerClassQuotientSpec R hn).symm (QuotientGroup.mk x) =
      .ofAdd (H.δ (shortExact_muToGmEtale_powHomEtale (Spec (.of R))
        (by simpa using hn.map (ΓSpecIso (.of R)).inv.hom)) 0 1 rfl
        (unitsMulEquivEtaleH0 (Spec (.of R)) (Units.mapEquiv
          (ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toMulEquiv x)).toAdd) := by
  rw [etaleMuH1MulEquivPowerClassQuotientSpec, MulEquiv.symm_symm,
    H.kummerBoundaryMulEquiv_apply, H.kummerBoundary_mk, MulEquiv.trans_apply]

end Spec

end AlgebraicGeometry.Scheme
