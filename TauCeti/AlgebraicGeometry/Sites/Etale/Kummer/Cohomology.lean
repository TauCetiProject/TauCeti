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

end AlgebraicGeometry.Scheme
