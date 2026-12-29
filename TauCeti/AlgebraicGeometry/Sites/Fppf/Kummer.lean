/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Cohomology
public import TauCeti.AlgebraicGeometry.Sites.Fppf.MultiplicativeGroup
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Kummer

/-!
# The fppf Kummer sequences

For every positive exponent `n`, the first fppf cohomology of `μ_n` is an extension of Picard
`n`-torsion by global units modulo `n`-th powers. Its second cohomology is an extension of the
`n`-torsion in `H²(𝔾_m)` by the Picard group modulo `n`. The injections send power classes to
connecting classes. For all `n` the inclusion of roots of unity into the units induces the
projections. For positive `n` with trivial Picard `n`-torsion the first injection is an isomorphism.
On a spectrum this identifies the first cohomology group with power classes in the base ring.

The two sequences specialize `CategoryTheory.Sheaf.H.kummer_sequence` in degrees zero and one, and
the isomorphisms specialize `CategoryTheory.Sheaf.H.kummerBoundaryMulEquiv` in degree zero.

## References

* Stacks Project, Section 59.28 (03PK), especially Lemma 59.28.3 (040N).
* The sequences and boundary maps are adapted from Tau Ceti PR #64801 to
  `TauCeti.powerClassQuotient` and the projection formula `CategoryTheory.Sheaf.H.coe_kummerProj`.
-/

public noncomputable section

open CategoryTheory Sheaf TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable (X : Scheme.{u})

local notation "Gₘ" => Functor.obj (fppfSheafLift X) (Gm X)

variable {n : ℕ}

local notation "μₙ" => Functor.obj (fppfSheafLift X) (mu X n)

variable (hn : n ≠ 0)

-- Specify the lifted inclusion in the exactness proofs and the isomorphisms to avoid
-- unfolding the restriction along the identity inside the big-site Kummer complex.

/-- The fppf Kummer boundary on global units modulo `n`-th powers. -/
def fppfKummerBoundary :
    TauCeti.powerClassQuotient Γ(X, ⊤)ˣ n →* Multiplicative (H.{u + 1} μₙ 1) :=
  H.kummerBoundary
    (kummerSequence_map_fppfSheafLift_shortExact X hn) (fppfSheafLift_map_powHom_eq_nsmul_id X n) 0
    (unitsMulEquivFppfH0 X)

@[simp low]
lemma fppfKummerBoundary_mk (x : Γ(X, ⊤)ˣ) :
    (dsimp% only [Functor.comp_obj] (fppfKummerBoundary X hn (QuotientGroup.mk x))) =
      .ofAdd (H.δ (kummerSequence_map_fppfSheafLift_shortExact X hn)
        0 1 rfl (unitsMulEquivFppfH0 X x).toAdd) :=
  H.kummerBoundary_mk _ _ _ _ x

variable (n) in
/-- The Picard class, killed by `n`, of a first fppf cohomology class of roots of unity. -/
def fppfKummerProj : Multiplicative (H.{u + 1} μₙ 1) →*
    (powMonoidHom (α := LineBundleClass X) n).ker :=
  H.kummerProj (fppfSheafLift_map_muToGm_comp_nsmul_id X n) 1 (lineBundleClassMulEquivFppfH1 X)

@[simp↓]
lemma coe_fppfKummerProj (y : Multiplicative (H.{u + 1} μₙ 1)) :
    (fppfKummerProj X n y).val = (lineBundleClassMulEquivFppfH1 X).symm
      (.ofAdd (H.map ((fppfSheafLift X).map (muToGm X n)) 1 y.toAdd)) :=
  H.coe_kummerProj (fppfSheafLift_map_muToGm_comp_nsmul_id X n) 1
    (lineBundleClassMulEquivFppfH1 X) y

/-- The first fppf Kummer sequence for any positive exponent. -/
theorem fppf_kummer_sequence :
    Function.Injective (fppfKummerBoundary X hn) ∧
      Function.MulExact (fppfKummerBoundary X hn) (fppfKummerProj X n) ∧
      Function.Surjective (fppfKummerProj X n) :=
  H.kummer_sequence (f := (fppfSheafLift X).map (muToGm X n))
    (kummerSequence_map_fppfSheafLift_shortExact X hn) (fppfSheafLift_map_powHom_eq_nsmul_id X n) 0
    (unitsMulEquivFppfH0 X) (lineBundleClassMulEquivFppfH1 X)

/-- The fppf Kummer boundary on the Picard group modulo `n`-th powers. -/
def fppfKummerBoundary₂ :
    TauCeti.powerClassQuotient (LineBundleClass X) n →* Multiplicative (H.{u + 1} μₙ 2) :=
  H.kummerBoundary
    (kummerSequence_map_fppfSheafLift_shortExact X hn) (fppfSheafLift_map_powHom_eq_nsmul_id X n) 1
    (lineBundleClassMulEquivFppfH1 X)

@[simp low]
lemma fppfKummerBoundary₂_mk (L : LineBundleClass X) :
    (dsimp% only [Functor.comp_obj] (fppfKummerBoundary₂ X hn (QuotientGroup.mk L))) =
      .ofAdd (H.δ (kummerSequence_map_fppfSheafLift_shortExact X hn)
        1 2 rfl (lineBundleClassMulEquivFppfH1 X L).toAdd) :=
  H.kummerBoundary_mk _ _ _ _ L

variable (n) in
/-- The map to the `n`-torsion in second fppf cohomology of the units. -/
def fppfKummerProj₂ : Multiplicative (H.{u + 1} μₙ 2) →*
    (powMonoidHom (α := Multiplicative (H.{u + 1} Gₘ 2)) n).ker :=
  H.kummerProj (fppfSheafLift_map_muToGm_comp_nsmul_id X n) 2 (MulEquiv.refl _)

@[simp↓]
lemma coe_fppfKummerProj₂ (y : Multiplicative (H.{u + 1} μₙ 2)) :
    (fppfKummerProj₂ X n y).val =
      .ofAdd (H.map ((fppfSheafLift X).map (muToGm X n)) 2 y.toAdd) := by
  rw [fppfKummerProj₂, H.coe_kummerProj, MulEquiv.refl_symm, MulEquiv.refl_apply]

/-- For `n ≠ 0`, the second fppf Kummer sequence ends in the `n`-torsion subgroup
of `H²_fppf(X, 𝔾_m)`. -/
theorem fppf_kummer_sequence₂ :
    Function.Injective (fppfKummerBoundary₂ X hn) ∧
      Function.MulExact (fppfKummerBoundary₂ X hn) (fppfKummerProj₂ X n) ∧
      Function.Surjective (fppfKummerProj₂ X n) :=
  H.kummer_sequence (f := (fppfSheafLift X).map (muToGm X n))
    (kummerSequence_map_fppfSheafLift_shortExact X hn) (fppfSheafLift_map_powHom_eq_nsmul_id X n) 1
    (lineBundleClassMulEquivFppfH1 X) (MulEquiv.refl _)

variable [Subsingleton (powMonoidHom (α := LineBundleClass X) n).ker]

/-- For positive `n` and trivial Picard `n`-torsion, first fppf cohomology of `μ_n`
is the group of global units modulo `n`-th powers. -/
def fppfMuH1MulEquivPowerClassQuotient :
    Multiplicative (H.{u + 1} μₙ 1) ≃* TauCeti.powerClassQuotient Γ(X, ⊤)ˣ n :=
  (H.kummerBoundaryMulEquiv (f := (fppfSheafLift X).map (muToGm X n))
    (kummerSequence_map_fppfSheafLift_shortExact X hn) (fppfSheafLift_map_powHom_eq_nsmul_id X n) 0
    (unitsMulEquivFppfH0 X) (lineBundleClassMulEquivFppfH1 X)).symm

/-- The inverse equivalence sends each power class to its Kummer boundary. -/
lemma fppfMuH1MulEquivPowerClassQuotient_symm_apply (q : TauCeti.powerClassQuotient Γ(X, ⊤)ˣ n) :
    (fppfMuH1MulEquivPowerClassQuotient X hn).symm q = fppfKummerBoundary X hn q :=
  H.kummerBoundaryMulEquiv_apply _ _ _ _ _ q

@[simp↓]
lemma fppfMuH1MulEquivPowerClassQuotient_apply_boundary
    (q : TauCeti.powerClassQuotient Γ(X, ⊤)ˣ n) :
    fppfMuH1MulEquivPowerClassQuotient X hn (fppfKummerBoundary X hn q) = q :=
  H.kummerBoundaryMulEquiv_symm_kummerBoundary _ _ _ _ _ q

@[simp↓]
lemma fppfKummerBoundary_apply_fppfMuH1MulEquivPowerClassQuotient
    (y : Multiplicative (H.{u + 1} μₙ 1)) :
    fppfKummerBoundary X hn (fppfMuH1MulEquivPowerClassQuotient X hn y) = y :=
  H.kummerBoundary_kummerBoundaryMulEquiv_symm _ _ _ _ _ y

/-- The Kummer connecting class of a global unit maps to its class modulo powers. -/
@[simp↓]
lemma fppfMuH1MulEquivPowerClassQuotient_apply_δ (x : Γ(X, ⊤)ˣ) :
    fppfMuH1MulEquivPowerClassQuotient X hn (.ofAdd
      (H.δ (kummerSequence_map_fppfSheafLift_shortExact X hn)
        0 1 rfl (unitsMulEquivFppfH0 X x).toAdd)) = QuotientGroup.mk x :=
  H.kummerBoundaryMulEquiv_symm_δ _ _ _ _ _ x

variable (R : Type u) [CommRing R]
  [Subsingleton (powMonoidHom (α := LineBundleClass (Spec (.of R))) n).ker]

/-- Over a ring with trivial Picard `n`-torsion, first fppf cohomology of `μ_n`
for positive `n` is the group of units modulo `n`-th powers. -/
def fppfMuH1MulEquivPowerClassQuotientSpec (hn : n ≠ 0) :
    Multiplicative (H.{u + 1} ((fppfSheafLift (Spec (.of R))).obj
      (mu (Spec (.of R)) n)) 1) ≃* TauCeti.powerClassQuotient Rˣ n :=
  (H.kummerBoundaryMulEquiv (f := (fppfSheafLift (Spec (.of R))).map (muToGm _ n))
    (kummerSequence_map_fppfSheafLift_shortExact _ hn) (fppfSheafLift_map_powHom_eq_nsmul_id _ n) 0
    ((Units.mapEquiv (ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toMulEquiv).trans
      (unitsMulEquivFppfH0 _)) (lineBundleClassMulEquivFppfH1 _)).symm

/-- On a spectrum the Kummer connecting class of a unit maps to its class modulo powers. -/
@[simp↓]
lemma fppfMuH1MulEquivPowerClassQuotientSpec_apply_δ (hn : n ≠ 0) (x : Rˣ) :
    fppfMuH1MulEquivPowerClassQuotientSpec R hn (.ofAdd
      (H.δ (kummerSequence_map_fppfSheafLift_shortExact (Spec (.of R)) hn) 0 1 rfl
        (unitsMulEquivFppfH0 (Spec (.of R)) (Units.mapEquiv (ΓSpecIso
          (.of R)).commRingCatIsoToRingEquiv.symm.toMulEquiv x)).toAdd)) = QuotientGroup.mk x :=
  -- `MulEquiv.trans_apply` identifies the two maps applied to `x` with their composite.
  H.kummerBoundaryMulEquiv_symm_δ _ _ _ _ _ x

/-- On a spectrum the inverse equivalence sends the class of a unit to its connecting class. -/
lemma fppfMuH1MulEquivPowerClassQuotientSpec_symm_mk (hn : n ≠ 0) (x : Rˣ) :
    (fppfMuH1MulEquivPowerClassQuotientSpec R hn).symm (QuotientGroup.mk x) =
      .ofAdd (H.δ (kummerSequence_map_fppfSheafLift_shortExact (Spec (.of R)) hn) 0 1 rfl
        (unitsMulEquivFppfH0 (Spec (.of R)) (Units.mapEquiv
          (ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.toMulEquiv x)).toAdd) :=
  (MulEquiv.symm_apply_eq _).mpr (fppfMuH1MulEquivPowerClassQuotientSpec_apply_δ R hn x).symm

end AlgebraicGeometry.Scheme
