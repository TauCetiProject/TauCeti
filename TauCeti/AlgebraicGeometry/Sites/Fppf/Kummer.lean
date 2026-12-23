/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.FrameTorsor.Cohomology
public import TauCeti.AlgebraicGeometry.Sites.Fppf.MultiplicativeGroup
import TauCeti.CategoryTheory.Sites.SheafCohomology.Kummer
public import Mathlib.GroupTheory.QuotientGroup.UnitsModPow

/-!
# The fppf Kummer sequences

For every positive exponent `n`, the first fppf cohomology of `μ_n` is an extension
of Picard `n`-torsion by global units modulo `n`-th powers. Its second cohomology
is an extension of the `n`-torsion in `H²(𝔾_m)` by the Picard group modulo `n`.
The injections send power classes to connecting classes. For all `n` the inclusion
of roots of unity into the units induces the projections. For positive `n` with trivial
Picard `n`-torsion the first injection is an isomorphism. On a spectrum this
identifies the first cohomology group with power classes in the base ring.
See Stacks Project, Section 59.28 (03PK), especially Lemma 59.28.3 (040N).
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

-- Specify the lifted inclusion in the exactness proofs to avoid
-- unfolding the restriction along the identity inside the big-site Kummer complex.

/-- The fppf Kummer boundary on global units modulo `n`-th powers. -/
def fppfKummerBoundary : Units.ModPow Γ(X, ⊤) n →* Multiplicative (H.{u + 1} μₙ 1) :=
  H.kummerBoundary
    (kummerSequence_map_fppfSheafLift_shortExact X hn) (fppfSheafLift_map_powHom_eq_nsmul_id X n) 0
    (unitsMulEquivFppfH0 X)

@[simp↓]
lemma fppfKummerBoundary_mk (x : Γ(X, ⊤)ˣ) :
    fppfKummerBoundary X hn (QuotientGroup.mk x) = .ofAdd
      (H.δ (kummerSequence_map_fppfSheafLift_shortExact X hn)
        0 1 rfl (unitsMulEquivFppfH0 X x).toAdd) :=
  H.kummerBoundary_mk _ _ _ _ x

variable (n) in
/-- The Picard torsion class of a first fppf cohomology class of roots of unity. -/
def fppfKummerProj : Multiplicative (H.{u + 1} μₙ 1) →*
    (powMonoidHom (α := LineBundleClass X) n).ker :=
  H.kummerProj (fppfSheafLift_map_muToGm_comp_nsmul_id X n) 1 (lineBundleClassMulEquivFppfH1 X)

@[simp↓]
lemma lineBundleClassMulEquivFppfH1_fppfKummerProj (y : Multiplicative (H.{u + 1} μₙ 1)) :
    lineBundleClassMulEquivFppfH1 X (fppfKummerProj X n y) =
      .ofAdd (H.map ((fppfSheafLift X).map (muToGm X n)) 1 y.toAdd) :=
  H.apply_kummerProj (fppfSheafLift_map_muToGm_comp_nsmul_id X n) 1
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
def fppfKummerBoundary₂ : LineBundleClass X ⧸ (powMonoidHom n).range →*
    Multiplicative (H.{u + 1} μₙ 2) :=
  H.kummerBoundary
    (kummerSequence_map_fppfSheafLift_shortExact X hn) (fppfSheafLift_map_powHom_eq_nsmul_id X n) 1
    (lineBundleClassMulEquivFppfH1 X)

@[simp↓]
lemma fppfKummerBoundary₂_mk (L : LineBundleClass X) :
    fppfKummerBoundary₂ X hn (QuotientGroup.mk L) = .ofAdd
      (H.δ (kummerSequence_map_fppfSheafLift_shortExact X hn)
        1 2 rfl (lineBundleClassMulEquivFppfH1 X L).toAdd) :=
  H.kummerBoundary_mk _ _ _ _ L

variable (n) in
/-- The map to the `n`-torsion in second fppf cohomology of the units. -/
def fppfKummerProj₂ : Multiplicative (H.{u + 1} μₙ 2) →*
    (powMonoidHom (α := Multiplicative (H.{u + 1} Gₘ 2)) n).ker :=
  H.kummerProj (fppfSheafLift_map_muToGm_comp_nsmul_id X n) 2 (MulEquiv.refl _)

@[simp↓]
lemma coe_fppfKummerProj₂_apply (y : Multiplicative (H.{u + 1} μₙ 2)) :
    (fppfKummerProj₂ X n y).val =
      .ofAdd (H.map ((fppfSheafLift X).map (muToGm X n)) 2 y.toAdd) := by
  simpa only [fppfKummerProj₂, MulEquiv.refl_apply] using
    H.apply_kummerProj (fppfSheafLift_map_muToGm_comp_nsmul_id X n) 2 (MulEquiv.refl _) y

/-- For `n ≠ 0`, the second fppf Kummer sequence ends in the `n`-torsion subgroup
of `H²_fppf(X, 𝔾_m)`. -/
theorem fppf_kummer_sequence₂ :
    Function.Injective (fppfKummerBoundary₂ X hn) ∧
      Function.MulExact (fppfKummerBoundary₂ X hn) (fppfKummerProj₂ X n) ∧
      Function.Surjective (fppfKummerProj₂ X n) :=
  H.kummer_sequence (f := (fppfSheafLift X).map (muToGm X n))
    (kummerSequence_map_fppfSheafLift_shortExact X hn) (fppfSheafLift_map_powHom_eq_nsmul_id X n) 1
    (lineBundleClassMulEquivFppfH1 X) (MulEquiv.refl _)

section

variable [Subsingleton (powMonoidHom (α := LineBundleClass X) n).ker]

/-- For positive `n` and trivial Picard `n`-torsion, first fppf cohomology of `μ_n`
is the group of global units modulo `n`-th powers. -/
def fppfMuH1MulEquivUnitsModPow : Multiplicative (H.{u + 1} μₙ 1) ≃* Units.ModPow Γ(X, ⊤) n :=
  (MulEquiv.ofBijective (fppfKummerBoundary X hn)
    ⟨(fppf_kummer_sequence X hn).1, fun y ↦
      ((fppf_kummer_sequence X hn).2.1 y).mp (Subsingleton.elim _ _)⟩).symm

@[simp↓]
lemma fppfMuH1MulEquivUnitsModPow_symm_mk (x : Γ(X, ⊤)ˣ) :
    (fppfMuH1MulEquivUnitsModPow X hn).symm (QuotientGroup.mk x) = .ofAdd
      (H.δ (kummerSequence_map_fppfSheafLift_shortExact X hn)
        0 1 rfl (unitsMulEquivFppfH0 X x).toAdd) := by
  rw [fppfMuH1MulEquivUnitsModPow, MulEquiv.symm_symm]
  exact (MulEquiv.ofBijective_apply (fppfKummerBoundary X hn) _ _).trans
    (fppfKummerBoundary_mk X hn x)

/-- The Kummer connecting class of a global unit maps to its class modulo powers. -/
@[simp↓]
lemma fppfMuH1MulEquivUnitsModPow_apply_δ (x : Γ(X, ⊤)ˣ) :
    fppfMuH1MulEquivUnitsModPow X hn (.ofAdd
      (H.δ (kummerSequence_map_fppfSheafLift_shortExact X hn)
        0 1 rfl (unitsMulEquivFppfH0 X x).toAdd)) = QuotientGroup.mk x :=
  ((MulEquiv.symm_apply_eq _).mp (fppfMuH1MulEquivUnitsModPow_symm_mk X hn x)).symm

end

variable (K : Type u) [CommRing K]
  [Subsingleton (powMonoidHom (α := LineBundleClass (Spec (.of K))) n).ker]

/-- Over a ring with trivial Picard `n`-torsion, first fppf cohomology of `μ_n`
for positive `n` is the group of units modulo `n`-th powers. -/
def fppfMuH1MulEquivUnitsModPowSpec (hn : n ≠ 0) :
    Multiplicative (H.{u + 1} ((fppfSheafLift (Spec (.of K))).obj
      (mu (Spec (.of K)) n)) 1) ≃* Units.ModPow K n :=
  (fppfMuH1MulEquivUnitsModPow (Spec (.of K)) hn).trans
    (Units.ModPow.congr (ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.toMulEquiv n).symm

@[simp↓]
lemma fppfMuH1MulEquivUnitsModPowSpec_symm_mk (hn : n ≠ 0) (x : Kˣ) :
    (fppfMuH1MulEquivUnitsModPowSpec K hn).symm (QuotientGroup.mk x) = .ofAdd
      (H.δ (kummerSequence_map_fppfSheafLift_shortExact (Spec (.of K)) hn) 0 1 rfl
        (unitsMulEquivFppfH0 (Spec (.of K))
          (Units.mapEquiv (ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.toMulEquiv
            x)).toAdd) := by
  rw [fppfMuH1MulEquivUnitsModPowSpec, MulEquiv.symm_trans, MulEquiv.symm_symm,
    MulEquiv.trans_apply, Units.ModPow.congr_mk, fppfMuH1MulEquivUnitsModPow_symm_mk]

/-- On a spectrum the Kummer connecting class of a unit maps to its class modulo powers. -/
@[simp↓]
lemma fppfMuH1MulEquivUnitsModPowSpec_apply_δ (hn : n ≠ 0) (x : Kˣ) :
    fppfMuH1MulEquivUnitsModPowSpec K hn (.ofAdd
      (H.δ (kummerSequence_map_fppfSheafLift_shortExact (Spec (.of K)) hn) 0 1 rfl
        (unitsMulEquivFppfH0 (Spec (.of K))
          (Units.mapEquiv (ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.toMulEquiv
            x)).toAdd)) = QuotientGroup.mk x :=
  ((MulEquiv.symm_apply_eq _).mp (fppfMuH1MulEquivUnitsModPowSpec_symm_mk K hn x)).symm

end AlgebraicGeometry.Scheme
