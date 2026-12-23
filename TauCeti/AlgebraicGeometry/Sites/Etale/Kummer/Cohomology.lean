/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Etale.Cohomology
public import TauCeti.AlgebraicGeometry.Sites.Etale.Kummer.Basic
public import Mathlib.GroupTheory.QuotientGroup.UnitsModPow
import TauCeti.CategoryTheory.Sites.SheafCohomology.Kummer

/-!
# The first Kummer sequence on the small étale site

For an invertible exponent `n`, first cohomology of `μ_n` is an extension of
the `n`-torsion in the Picard group by global units modulo `n`-th powers.
See Stacks Project, Section 59.28 (03PK).
-/

public noncomputable section

open CategoryTheory Sheaf TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable (X : Scheme.{u}) {n : ℕ}

variable (hn : IsUnit (n : Γ(X, ⊤)))

/-- The étale Kummer boundary on global units modulo `n`-th powers for invertible `n`. -/
def etaleKummerBoundary : Units.ModPow Γ(X, ⊤) n →* Multiplicative ((muEtale X n).H 1) :=
  H.kummerBoundary (shortExact_muToGmEtale_powHomEtale X hn)
    (powHomEtale_eq_nsmul_id X n) 0
    (AddEquiv.toMultiplicativeRight (H.equiv₀ (GmEtale X) (Etale.mkIdTerminal X)).symm)

@[simp]
lemma etaleKummerBoundary_mk (x : Γ(X, ⊤)ˣ) :
    etaleKummerBoundary X hn (QuotientGroup.mk x) = .ofAdd
      (H.δ (shortExact_muToGmEtale_powHomEtale X hn) 0 1 rfl
        ((H.equiv₀ (GmEtale X) (Etale.mkIdTerminal X)).symm (Additive.ofMul x))) :=
  H.kummerBoundary_mk _ _ 0 _ x

/-- For every `n`, inclusion of `μ_n` into the units gives a Picard torsion class. -/
def etaleKummerProj (n : ℕ) : Multiplicative ((muEtale X n).H 1) →*
    (powMonoidHom (α := LineBundleClass X) n).ker :=
  H.kummerProj (f := muToGmEtale X n)
    (by rw [← powHomEtale_eq_nsmul_id, muToGmEtale_comp_powHomEtale]) 1 X.hilbert90

@[simp]
lemma hilbert90_etaleKummerProj (y : Multiplicative ((muEtale X n).H 1)) :
    X.hilbert90 (etaleKummerProj X n y) = .ofAdd (H.map (muToGmEtale X n) 1 y.toAdd) :=
  H.apply_kummerProj _ 1 X.hilbert90 y

/-- The first étale Kummer sequence for an invertible exponent. -/
theorem etale_kummer_sequence :
    Function.Injective (etaleKummerBoundary X hn) ∧
      Function.MulExact (etaleKummerBoundary X hn) (etaleKummerProj X n) ∧
      Function.Surjective (etaleKummerProj X n) :=
  H.kummer_sequence (n := n) (A := Γ(X, ⊤)ˣ) (shortExact_muToGmEtale_powHomEtale X hn)
    (powHomEtale_eq_nsmul_id X n) 0
    (AddEquiv.toMultiplicativeRight (H.equiv₀ (GmEtale X) (Etale.mkIdTerminal X)).symm)
    X.hilbert90

end AlgebraicGeometry.Scheme
