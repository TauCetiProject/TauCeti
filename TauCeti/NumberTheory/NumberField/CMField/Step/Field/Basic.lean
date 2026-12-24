/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Conjugation
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Basic
public import TauCeti.NumberTheory.NumberField.CMField.Step.Basic
import TauCeti.FieldTheory.Galois.Abelian.Maximal
import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.TotallyPositiveNorm
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Image
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# The step field of a Galois character of a CM field

Let `E` be a CM field, `Ω = Eᵃˡᵍ` its algebraic closure, `c` a ring automorphism of `Ω` restricting
to the complex conjugation of `E`, and `μ` a character of `G_E^ab` with values in a commutative
group `C`. Write `χ = μ ∘ (G_E → G_E^ab)` and `χ^{sym}(g) = χ(g) χ(g^c)` for its symmetrisation
(`TauCeti.NumberField.symmetrize`). The *step field* `E_μ` is the subfield of `Ω` fixed by the
kernel of `χ^{sym}` (`TauCeti.NumberField.IsCMField.stepField`). It does not depend on `c`.

`E_μ / E` is an abelian Galois extension. When `μ` has open kernel, it is finite, with group
`G_E / ker χ^{sym}`. Through the global Artin map `Art_E` on finite ideles,
`μ(Art_E(z · star z)) = χ^{sym}(Art_E(z))`, and global class field theory (the kernel of the
Artin symbol of `E_μ / E` is `Eˣ · N(𝔸_{E_μ,f}ˣ)`, every element of the totally complex field
`E` being totally positive) gives the norm condition of a step: `μ(Art_E(z · star z)) = 1`
exactly when `z ∈ Eˣ · N(𝔸_{E_μ,f}ˣ)`. If `χ^{sym}` kills the inertia groups above a finite
place `v`, then `v` is unramified in `E_μ`, so no prime above `v` divides the relative
different. With the degree formula `TauCeti.NumberField.finrank_fixedField_ker_symmetrize_eq_prime`
this shows that `E_μ / E` is a step of prime degree `p` for the character `μ ∘ Art_E`
(`TauCeti.NumberField.IsCMField.IsStep`) when `μ ^ p = 1`, `χ^{sym} ≠ 1`, `χ^{sym}` kills inertia
above `p` and `E` contains a primitive `5040`-th root of unity. The integer of trace `1` comes
from the surjectivity of the integral trace when no prime above `p` ramifies.

## Main definitions

* `TauCeti.NumberField.IsCMField.stepField hc μ`: the field `E_μ`.

## Main results

* `TauCeti.NumberField.IsCMField.mem_stepField_iff`: `x ∈ E_μ` exactly when `x` is fixed by the
  kernel of `χ^{sym}`.
* `TauCeti.NumberField.IsCMField.stepField_eq_stepField`: `E_μ` does not depend on `c`.
* `TauCeti.NumberField.IsCMField.ker_symmetrize_le_fixingSubgroup_stepField`:
  `ker χ^{sym} ≤ G_{E_μ}`, and `TauCeti.NumberField.IsCMField.fixingSubgroup_stepField`:
  `G_{E_μ} = ker χ^{sym}` when `μ` has open kernel.
* `TauCeti.NumberField.IsCMField.restrictNormalHom_stepField_eq_one_iff`: `g ∈ G_E` restricts to
  the identity of `E_μ` exactly when `χ^{sym}(g) = 1`, for `μ` with open kernel.
* `TauCeti.NumberField.IsCMField.isAbelianGalois_stepField`: `E_μ / E` is abelian Galois.
* `TauCeti.NumberField.IsCMField.finiteDimensional_stepField`,
  `TauCeti.NumberField.IsCMField.numberField_stepField`: it is finite when `μ` has open kernel.
* `TauCeti.NumberField.IsCMField.isCMField_stepField`: `E_μ` is a CM field.
* `TauCeti.NumberField.IsCMField.finrank_stepField`: it has degree `p` under the hypotheses above.
* `TauCeti.NumberField.IsCMField.apply_finiteIdeleArtinMap_mul_star_eq_one_iff`: the norm
  condition.
* `TauCeti.NumberField.IsCMField.not_dvd_differentIdeal_stepField`: inertia in the kernel of
  `χ^{sym}` keeps the relative different prime to the places above.
* `TauCeti.NumberField.IsCMField.isStep_stepField`: `E_μ / E` is a step.

## Provenance

Adapted from `New.QZChar.stepField`, `New.QZChar.not_dvd_differentIdeal_stepField`, the private
`range_intTrace_stepField_eq_top` and `New.isStep_stepField` in `src/Lib/ClassField/Grunwald.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
characters take values in `ℚ/ℤ` and `Ω` is a fixed algebraic closure of `ℚ` with a chosen complex
conjugation; here `μ` is a character of `G_E^ab` with values in any commutative group, `Ω` is the
algebraic closure of `E` on which `TauCeti.ClassFieldTheory.finiteIdeleArtinMap` is defined, and
`c` is any automorphism of `Ω` restricting to the complex conjugation of `E`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField IntermediateField TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.NumberField.IsCMField

variable {E : Type} [Field E] [NumberField E] [_root_.NumberField.IsCMField E] {C : Type*}
  [CommGroup C] {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
  (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
    algebraMap E (AlgebraicClosure E) (_root_.NumberField.IsCMField.complexConj E x))
  (μ : Field.absoluteGaloisGroupAbelianization E →* C)

/-- The **step field** `E_μ` of a character `μ` of `G_E^ab`, for a CM field `E`: the subfield of
`Eᵃˡᵍ` fixed by the kernel of the symmetrisation `g ↦ μ(g) μ(g^c)` of `μ ∘ (G_E → G_E^ab)`, where
`c` is a ring automorphism of `Eᵃˡᵍ` restricting to the complex conjugation of `E`. -/
def stepField : IntermediateField E (AlgebraicClosure E) :=
  fixedField (symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))).ker

/-- `E_μ` is the field fixed by the kernel of the symmetrisation of `μ ∘ (G_E → G_E^ab)`. -/
theorem stepField_def : stepField hc μ =
    fixedField
      (symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))).ker :=
  (rfl)

/-- An element of `Eᵃˡᵍ` lies in `E_μ` exactly when every `g` in the kernel of the symmetrisation of
`μ ∘ (G_E → G_E^ab)` fixes it. -/
theorem mem_stepField_iff {x : AlgebraicClosure E} : x ∈ stepField hc μ ↔
    ∀ g : Gal(AlgebraicClosure E/E),
      symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _)) g = 1 →
        g x = x := by
  rw [stepField_def, IntermediateField.mem_fixedField_iff]
  exact forall_congr' fun g ↦ by rw [MonoidHom.mem_ker]

/-- **The step field does not depend on the conjugation.** -/
theorem stepField_eq_stepField {c' : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc' : ∀ x : E, c' (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (_root_.NumberField.IsCMField.complexConj E x)) :
    stepField hc μ = stepField hc' μ := by
  rw [stepField_def, stepField_def, symmetrize_eq_symmetrize hc hc']

/-- The symmetrised character `μ ∘ (G_E → G_E^ab)` has open kernel when `μ` has. -/
private theorem isOpen_ker_symmetrize_comp {μ : Field.absoluteGaloisGroupAbelianization E →* C}
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E))) :
    IsOpen ((symmetrize hc
      (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))).ker :
        Set Gal(AlgebraicClosure E/E)) :=
  isOpen_ker_symmetrize hc (hμ.preimage QuotientGroup.continuous_mk)

/-- The kernel of the symmetrisation of `μ ∘ (G_E → G_E^ab)` fixes `E_μ`, for every `μ`. -/
theorem ker_symmetrize_le_fixingSubgroup_stepField :
    (symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))).ker ≤
      (stepField hc μ).fixingSubgroup :=
  (le_fixedField_iff_le_fixingSubgroup _ _).mp (stepField_def hc μ).le

/-- **The Galois group of the step field.** For `μ` with open kernel, the subgroup of `G_E` fixing
`E_μ` is the kernel of the symmetrisation of `μ ∘ (G_E → G_E^ab)`. -/
theorem fixingSubgroup_stepField {μ : Field.absoluteGaloisGroupAbelianization E →* C}
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E))) :
    (stepField hc μ).fixingSubgroup =
      (symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))).ker :=
  IntermediateField.fixingSubgroup_fixedField_of_isOpen (isOpen_ker_symmetrize_comp hc hμ)

/-- **The step field is abelian Galois** over `E`. -/
instance isAbelianGalois_stepField : IsAbelianGalois E (stepField hc μ) :=
  IntermediateField.isAbelianGalois_fixedField_ker
    (symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _)))

/-- An element `g` of `G_E` restricts to the identity of `E_μ` exactly when the symmetrisation of
`μ ∘ (G_E → G_E^ab)` is trivial at `g`, for `μ` with open kernel. -/
theorem restrictNormalHom_stepField_eq_one_iff {μ : Field.absoluteGaloisGroupAbelianization E →* C}
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E)))
    (g : Gal(AlgebraicClosure E/E)) :
    AlgEquiv.restrictNormalHom (stepField hc μ) g = 1 ↔
      symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _)) g = 1 := by
  rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
    fixingSubgroup_stepField hc hμ, MonoidHom.mem_ker]

/-- **The step field is finite** over `E` when `μ` has open kernel. -/
theorem finiteDimensional_stepField {μ : Field.absoluteGaloisGroupAbelianization E →* C}
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E))) :
    FiniteDimensional E (stepField hc μ) :=
  IntermediateField.finiteDimensional_fixedField_of_isOpen (isOpen_ker_symmetrize_comp hc hμ)

/-- **The step field is a number field** when `μ` has open kernel. -/
theorem numberField_stepField {μ : Field.absoluteGaloisGroupAbelianization E →* C}
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E))) :
    NumberField (stepField hc μ) :=
  have := finiteDimensional_stepField hc hμ
  .of_module_finite E _

/-- **The step field is a CM field.** -/
instance isCMField_stepField : _root_.NumberField.IsCMField (stepField hc μ) := by
  -- `Eᵃˡᵍ` is an algebraic closure of `ℚ`, hence normal over `ℚ`
  have : IsAlgClosure ℚ (AlgebraicClosure E) :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ E (AlgebraicClosure E)⟩
  exact isCMField_fixedField_ker_symmetrize hc _

variable {μ}

/-- On the Artin symbol of `z · star z`, `μ` is the symmetrised character at a representative of the
Artin symbol of `z`. -/
private theorem apply_finiteIdeleArtinMap_mul_star {g : Field.absoluteGaloisGroup E}
    {z : (𝔸ᶠ[E])ˣ}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E z) :
    μ (finiteIdeleArtinMap E (z * star z)) =
      symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _)) g := by
  rw [symmetrize_comp_apply_of_mk_eq hc μ hg, map_mul, map_mul]

open scoped IsMulCommutative in
/-- **The norm condition of the step field.** For `μ` with open kernel and a finite idele `z` of
`E`, `μ(Art_E(z · star z)) = 1` exactly when `z = x · N(y)` with `x ∈ Eˣ` and `y` a finite idele of
`E_μ`. -/
theorem apply_finiteIdeleArtinMap_mul_star_eq_one_iff [NumberField (stepField hc μ)]
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E))) (z : (𝔸ᶠ[E])ˣ) :
    μ (finiteIdeleArtinMap E (z * star z)) = 1 ↔ ∃ (x : Eˣ) (y : (𝔸ᶠ[stepField hc μ])ˣ),
      z = FiniteAdeleRing.unitEmbedding (𝓞 E) E x *
        Units.map (finiteAdeleNorm E (stepField hc μ)) y := by
  obtain ⟨g, hg⟩ : ∃ g : Gal(AlgebraicClosure E/E),
      (QuotientGroup.mk g : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E z :=
    QuotientGroup.mk_surjective _
  -- the Artin symbol of `z` restricts to `E_μ` as `g` does
  have hres : decompositionRestrict E E (stepField hc μ) (finiteIdeleArtinMap E z) =
      Group.Abelianization.of
        (AlgEquiv.restrictNormalHom (stepField hc μ) g) := by
    rw [← hg]
    exact decompositionRestrict_mk (stepField hc μ).val g _
      fun y ↦ AlgEquiv.restrictNormal_commutes g (stepField hc μ) y
  -- `μ(Art_E(z · star z)) = 1` exactly when `g` fixes `E_μ`: when its restriction is trivial
  have hfix : μ (finiteIdeleArtinMap E (z * star z)) = 1 ↔
      AlgEquiv.restrictNormalHom (stepField hc μ) g = 1 := by
    rw [apply_finiteIdeleArtinMap_mul_star hc hg]
    exact (restrictNormalHom_stepField_eq_one_iff hc hμ g).symm
  -- `Gal(E_μ/E)` is abelian, so a class in its abelianization is trivial only for `1`
  have hof (σ : Gal(stepField hc μ/E)) : Group.Abelianization.of σ = 1 ↔ σ = 1 :=
    map_eq_one_iff (Group.Abelianization.equivOfComm (H := Gal(stepField hc μ/E)))
      (MulEquiv.injective _)
  rw [hfix, ← hof, ← hres, Units.decompositionRestrict_finiteIdeleArtinMap_eq_one_iff,
    mem_finiteIdeleNormGroupWithTotallyPositiveUnits_iff]
  -- every element of the totally complex field `E` is totally positive
  have hpos (x : E) : IsTotallyPositive x := isTotallyPositive_iff.mpr fun w hw ↦
    absurd hw (not_isReal_of_isTotallyComplex w)
  exact ⟨fun ⟨x, _, y, hxy⟩ ↦ ⟨x, y, hxy.symm⟩, fun ⟨x, y, hxy⟩ ↦ ⟨x, hpos x, y, hxy.symm⟩⟩

variable (μ) in
/-- **The degree of the step field.** If `μ` has open kernel and `μ ^ p = 1` for a prime `p`, `C`
has exactly `p` elements killed by `p`, and the symmetrisation of `μ ∘ (G_E → G_E^ab)` is
nontrivial, then `E_μ` has degree `p` over `E`. -/
theorem finrank_stepField {p : ℕ} (hp : p.Prime) (hC : Nat.card (powMonoidHom p : C →* C).ker = p)
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E)))
    (hμp : ∀ g, μ g ^ p = 1)
    (hsym : symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _)) ≠ 1) :
    Module.finrank E (stepField hc μ) = p :=
  finrank_fixedField_ker_symmetrize_eq_prime hc hp hC (hμ.preimage QuotientGroup.continuous_mk)
    (fun _ ↦ hμp _) hsym

/-- **Unramified where the symmetrised character kills inertia.** Let `E_μ` be a number field and
let the symmetrisation of `μ ∘ (G_E → G_E^ab)` kill the inertia group of every maximal ideal of the
integral closure of `𝓞 E` in `Eᵃˡᵍ` above a finite place `v` of `E`. Then no prime of `E_μ` above
`v` divides the relative different of `E_μ / E`. -/
theorem not_dvd_differentIdeal_stepField [NumberField (stepField hc μ)]
    {v : HeightOneSpectrum (𝓞 E)}
    (hv : ∀ Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)), Q.IsMaximal →
      Q.under (𝓞 E) = v.asIdeal → GaloisRep.inertiaGroup E Q ≤
        (symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))).ker)
    (P : Ideal (𝓞 (stepField hc μ))) [P.IsPrime] [P.LiesOver v.asIdeal] :
    ¬ P ∣ differentIdeal (𝓞 E) (𝓞 (stepField hc μ)) := by
  -- the inertia groups above `v` fix `E_μ`, so `v` is unramified in `E_μ`
  have hv' : v ∉ Chebotarev.ramifiedPrimes E (stepField hc μ) :=
    (GaloisRep.forall_inertiaGroup_le_fixingSubgroup_iff (stepField hc μ) v).mp fun Q hQ hQv ↦
      (hv Q hQ hQv).trans (ker_symmetrize_le_fixingSubgroup_stepField hc μ)
  rw [Chebotarev.mem_ramifiedPrimes_iff, not_not] at hv'
  exact not_dvd_differentIdeal_iff.mpr (hv' P)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
/-- **The step field is a step**. Let `E` be a CM field containing a primitive
`5040`-th root of unity, `p` a prime, `C` a commutative group with exactly `p` elements killed by
`p` (such as `ℂˣ`), and `μ` a character of `G_E^ab` with open kernel and `μ ^ p = 1`. Suppose that
the symmetrisation `χ^{sym}` of `μ ∘ (G_E → G_E^ab)` is nontrivial and kills the inertia groups
above `p`. Then `E_μ / E` is a step of degree `p` for the character `μ ∘ Art_E` of the finite
ideles of `E`. -/
theorem isStep_stepField [HasEnoughRootsOfUnity E 5040] [NumberField (stepField hc μ)] {p : ℕ}
    (hp : p.Prime) (hC : Nat.card (powMonoidHom p : C →* C).ker = p)
    (hμ : IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization E)))
    (hμp : ∀ g, μ g ^ p = 1)
    (hsym : symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _)) ≠ 1)
    (hram : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      ∀ Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E)), Q.IsMaximal →
        Q.under (𝓞 E) = v.asIdeal → GaloisRep.inertiaGroup E Q ≤
          (symmetrize hc (μ.comp (QuotientGroup.mk' _ : Field.absoluteGaloisGroup E →* _))).ker) :
    IsStep E (stepField hc μ) (μ.comp (finiteIdeleArtinMap E)) where
  toIsGalois := inferInstance
  toFact := ⟨finrank_stepField hc μ hp hC hμ hμp hsym ▸ hp⟩
  isOpen_ker := hμ.preimage (continuous_finiteIdeleArtinMap E)
  -- `E` has no real places, so the Artin map kills the principal ideles
  apply_unitEmbedding_eq_one := map_finiteIdeleArtinMap_unitEmbedding_eq_one μ fun w hw ↦
    absurd hw (not_isReal_of_isTotallyComplex w)
  apply_mul_star_eq_one_iff := apply_finiteIdeleArtinMap_mul_star_eq_one_iff hc hμ
  exists_trace_eq_one := by
    -- the integral trace is onto, since no prime above `p = [E_μ : E]` ramifies
    have hdeg : Module.finrank (FractionRing (𝓞 E)) (FractionRing (𝓞 (stepField hc μ))) = p := by
      rw [IsFractionRing.finrank_eq (𝓞 E) (FractionRing (𝓞 E)) (𝓞 (stepField hc μ))
          (FractionRing (𝓞 (stepField hc μ))),
        ← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 (stepField hc μ)) (stepField hc μ),
        finrank_stepField hc μ hp hC hμ hμp hsym]
    have hsurj : Function.Surjective (Algebra.intTrace (𝓞 E) (𝓞 (stepField hc μ))) :=
      TauCeti.intTrace_surjective_of_forall_not_dvd_differentIdeal (𝓞 E) fun P _ hpP ↦ by
        rw [hdeg] at hpP
        have hne : P.under (𝓞 E) ≠ ⊥ := fun h ↦ by
          rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hpP
          exact hp.ne_zero hpP
        let v : HeightOneSpectrum (𝓞 E) := ⟨P.under (𝓞 E), inferInstance, hne⟩
        have : P.LiesOver v.asIdeal := ⟨rfl⟩
        exact not_dvd_differentIdeal_stepField hc (hram v hpP) P
    obtain ⟨β, hβ⟩ := hsurj 1
    exact ⟨β, by rw [← Algebra.algebraMap_intTrace (A := 𝓞 E), hβ, map_one]⟩

end TauCeti.NumberField.IsCMField
