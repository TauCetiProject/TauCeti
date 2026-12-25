/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ScalarQuotient
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
public import TauCeti.RingTheory.DiscreteValuationRing.QuotientSelfDual

/-!
# Coherent homology with finite coefficients

Let `O` be a commutative ring with fraction field `K`, let `Y` be a scheme over `O`, let `d` be a
natural number (the relative dimension, in the intended application to `Y` smooth and proper of
pure relative dimension `d` over `O`), and let `ωd = Ωᵈ_{Y/O}` be the sheaf of top-degree relative
differential forms. For a sheaf of modules `F` on `Y` and `a ∈ O`, the *coherent homology*
`H_i(Y, F ⊗ O/(a))` is the Matlis dual
`Hom_O(Hⁱ(Y, Hom(F, ωd) ⊗ O/(a)), K/O)`
of the cohomology of the Serre-dual coefficient `Hom(F, ωd)` reduced modulo `a`. For a
discrete valuation ring `O` with uniformizer `ϖ` and `a = ϖⁿ` this is the homology with
coefficients in `Aₙ = O/(ϖⁿ)` of Calegari–Geraghty. When `Y` is smooth and proper of pure
relative dimension `d` and `F` is finite locally free, finite-coefficient Serre duality (not
proved here) identifies it with `H^{d-i}(Y_{Aₙ}, F ⊗ Aₙ)`.

Matlis duality into `K/O`, rather than Pontryagin duality into `ℚₚ/ℤₚ`, is what makes the
definition independent of a choice of trace character: over a ramified `O` the two differ by the
inverse different.

The construction is covariant in `F`: a morphism `F ⟶ G` induces precomposition
`Hom(G, ωd) → Hom(F, ωd)`, hence a map on cohomology, whose Matlis dual is the map
`H_i(Y, F ⊗ O/(a)) → H_i(Y, G ⊗ O/(a))`. Since `a` annihilates `Hⁱ(Y, Hom(F, ωd) ⊗ O/(a))`, for
`a ≠ 0` the Matlis self-duality of `O/(a)` identifies coherent homology with the
`O/(a)`-linear dual of that cohomology module; this is the form in which Serre duality over the
Artinian coefficient ring `O/(a)` is stated. Over a principal ideal domain that is not a field,
in particular over a discrete valuation ring, coherent homology has the same length as the
cohomology it dualizes, so it vanishes exactly when that cohomology does.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.CoherentHomology O K d F a i`: the homology
  `H_i(Y, F ⊗ O/(a)) = Hom_O(Hⁱ(Y, Hom(F, Ωᵈ_{Y/O}) ⊗ O/(a)), K/O)`.
* `CoherentHomology.map`: the `O`-linear map induced by a morphism of coefficient sheaves.
* `CoherentHomology.equivDual`: for `a ≠ 0`, the identification with the `O/(a)`-linear dual of
  `Hⁱ(Y, Hom(F, Ωᵈ_{Y/O}) ⊗ O/(a))`.

## Main results

* `CoherentHomology.map_id` and `CoherentHomology.map_comp`: functoriality in the coefficient.
* `CoherentHomology.equivDual_map`: the identification with the `O/(a)`-linear dual is natural.
* `CoherentHomology.length_eq` and `CoherentHomology.subsingleton_iff`: over a principal ideal
  domain that is not a field, coherent homology has the length of the cohomology it dualizes.

## References

* [F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  Invent. Math. 211 (2018)], Section 7.2, pp. 395–396 (definition of the homology).
* [F. Calegari and D. Geraghty, *Minimal modularity lifting for non-regular symplectic
  representations*, Duke Math. J. 169 (2020)], Section 7.2, p. 51 of the author manuscript
  (the same homology for Siegel threefolds).
-/

public section

noncomputable section

open CategoryTheory MonoidalClosed AlgebraicGeometry LinearMap
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u v

section Defs

variable (O : Type u) [CommRing O] (K : Type v) [CommRing K] [Algebra O K]
  {Y : Scheme.{u}} [Y.Over (Spec (.of O))] (d : ℕ)

/-- The **coherent homology** `H_i(Y, F ⊗ O/(a))` of a sheaf of modules `F` on a scheme `Y` over
`O`, in degree `i`, with coefficients in `O/(a)`: the Matlis dual
`Hom_O(Hⁱ(Y, Hom(F, Ωᵈ_{Y/O}) ⊗ O/(a)), K/O)` of the cohomology of the Serre-dual coefficient
reduced modulo `a`. The parameter `d` is the relative dimension of `Y` over `O` in the intended
application, where `Y` is smooth and proper and `Ωᵈ_{Y/O}` is its canonical sheaf. -/
abbrev CoherentHomology (F : Y.Modules) (a : O) (i : ℕ) : Type (max u v) :=
  MatlisDual O (K ⧸ range (Algebra.linearMap O K))
    (Cohomology (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
      (baseRingToGlobalSections O Y a)) i)

namespace CoherentHomology

variable {O} {F G H : Y.Modules}

/-- The map `Hⁱ(Y, Hom(G, Ωᵈ_{Y/O}) ⊗ O/(a)) → Hⁱ(Y, Hom(F, Ωᵈ_{Y/O}) ⊗ O/(a))` on the cohomology
of the Serre-dual coefficients induced by precomposition with `φ : F ⟶ G`. -/
def dualCoefficientMap (φ : F ⟶ G) (a : O) (i : ℕ) :
    Cohomology (((ihom G).obj (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O Y a)) i →ₗ[O]
      Cohomology (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O Y a)) i :=
  cohomologyMapBaseLinear O Y
    (scalarQuotientMap ((pre φ).app (differentialForms O (Y ↘ Spec (.of O)) d)) _) i

/-- `dualCoefficientMap φ` is the map on cohomology induced by reducing modulo `a` the
precomposition `Hom(G, Ωᵈ_{Y/O}) ⟶ Hom(F, Ωᵈ_{Y/O})` with `φ`. -/
theorem dualCoefficientMap_apply (φ : F ⟶ G) (a : O) (i : ℕ) (x) :
    dualCoefficientMap d φ a i x =
      (cohomologyFunctor Y i).map
        (scalarQuotientMap ((pre φ).app (differentialForms O (Y ↘ Spec (.of O)) d)) _) x :=
  cohomologyMapBaseLinear_apply ..

/-- The underlying map of `dualCoefficientMap φ` is the map `cohomologyMap` induced on cohomology
by reducing modulo `a` the precomposition with `φ`. -/
@[simp]
theorem coe_dualCoefficientMap (φ : F ⟶ G) (a : O) (i : ℕ) :
    ⇑(dualCoefficientMap d φ a i) =
      ⇑(cohomologyMap
        (scalarQuotientMap ((pre φ).app (differentialForms O (Y ↘ Spec (.of O)) d)) _) i) :=
  coe_cohomologyMapBaseLinear ..

@[simp]
theorem dualCoefficientMap_id (a : O) (i : ℕ) :
    dualCoefficientMap d (𝟙 F) a i = LinearMap.id := by
  simp [dualCoefficientMap]

@[simp]
theorem dualCoefficientMap_comp (φ : F ⟶ G) (ψ : G ⟶ H) (a : O) (i : ℕ) :
    dualCoefficientMap d (φ ≫ ψ) a i =
      dualCoefficientMap d φ a i ∘ₗ dualCoefficientMap d ψ a i := by
  simp [dualCoefficientMap, cohomologyMapBaseLinear_comp]

/-- A morphism `φ : F ⟶ G` of coefficient sheaves induces the `O`-linear map
`H_i(Y, F ⊗ O/(a)) → H_i(Y, G ⊗ O/(a))`, the Matlis dual of `dualCoefficientMap`. -/
def map (φ : F ⟶ G) (a : O) (i : ℕ) :
    CoherentHomology O K d F a i →ₗ[O] CoherentHomology O K d G a i :=
  (MatlisDual.map (dualCoefficientMap d φ a i)).restrictScalars O

/-- **Evaluation is natural**: `⟨H_i(φ) λ, x⟩ = ⟨λ, Hⁱ(φ^∨) x⟩`. -/
@[simp]
theorem map_apply (φ : F ⟶ G) (a : O) (i : ℕ) (l : CoherentHomology O K d F a i) (x) :
    MatlisDual.equivLinearMap _ _ _ (map K d φ a i l) x =
      MatlisDual.equivLinearMap _ _ _ l (dualCoefficientMap d φ a i x) :=
  MatlisDual.map_apply _ l x

/-- The identity of `F` induces the identity on `H_i(Y, F ⊗ O/(a))`. -/
@[simp]
theorem map_id (a : O) (i : ℕ) : map K d (𝟙 F) a i = LinearMap.id := by
  ext l x
  simp

/-- The maps induced on coherent homology respect composition. -/
@[simp]
theorem map_comp (φ : F ⟶ G) (ψ : G ⟶ H) (a : O) (i : ℕ) :
    map K d (φ ≫ ψ) a i = map K d ψ a i ∘ₗ map K d φ a i := by
  ext l x
  simp

end CoherentHomology

end Defs

namespace CoherentHomology

variable {O : Type u} [CommRing O] (K : Type v) [Field K] [Algebra O K] [IsFractionRing O K]
  {Y : Scheme.{u}} [Y.Over (Spec (.of O))] (d : ℕ) {F G : Y.Modules}

/-- **Coherent homology is a linear dual over `O/(a)`.** For `a ≠ 0`, the Matlis self-duality of
`O/(a)` identifies `H_i(Y, F ⊗ O/(a))` with the `O/(a)`-linear dual of
`Hⁱ(Y, Hom(F, Ωᵈ_{Y/O}) ⊗ O/(a))`: a functional `λ` with values in `K/O` corresponds to the
`O/(a)`-valued functional `f` with `f(x)/a = λ(x)` modulo `O`. -/
def equivDual (F : Y.Modules) {a : O} (ha : a ≠ 0) (i : ℕ) :
    CoherentHomology O K d F a i ≃ₗ[O]
      Module.Dual (O ⧸ Ideal.span {a})
        (Cohomology (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
          (baseRingToGlobalSections O Y a)) i) :=
  (IsDiscreteValuationRing.dualEquivMatlisDual _ ha).symm

/-- The functional `equivDual λ`, divided by `a`, is `λ`. -/
@[simp]
theorem divQuotient_equivDual_apply {a : O} (ha : a ≠ 0) (i : ℕ)
    (l : CoherentHomology O K d F a i) (x) :
    divQuotient a (equivDual K d F ha i l x) = MatlisDual.equivLinearMap _ _ _ l x :=
  IsDiscreteValuationRing.divQuotient_dualEquivMatlisDual_symm_apply _ ha l x

@[simp]
theorem equivDual_symm_apply_apply {a : O} (ha : a ≠ 0) (i : ℕ)
    (f : Module.Dual (O ⧸ Ideal.span {a})
      (Cohomology (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
        (baseRingToGlobalSections O Y a)) i)) (x) :
    MatlisDual.equivLinearMap _ _ _ ((equivDual K d F ha i).symm f) x = divQuotient a (f x) :=
  IsDiscreteValuationRing.dualEquivMatlisDual_apply_apply _ ha f x

/-- **`equivDual` is natural in the coefficient.** Under the identification with `O/(a)`-linear
duals, `CoherentHomology.map φ` is precomposition with `dualCoefficientMap φ`. -/
theorem equivDual_map (φ : F ⟶ G) {a : O} (ha : a ≠ 0) (i : ℕ)
    (l : CoherentHomology O K d F a i) :
    equivDual K d G ha i (map K d φ a i l) =
      equivDual K d F ha i l ∘ₗ
        (dualCoefficientMap d φ a i).extendScalarsOfSurjective Ideal.Quotient.mk_surjective := by
  ext x
  apply divQuotient_injective (K := K) ha
  simp

/-- **Coherent homology has the length of the cohomology it dualizes**, over a principal ideal
domain `O` that is not a field, in particular over a discrete valuation ring. -/
theorem length_eq [IsPrincipalIdealRing O] (hO : ¬IsField O) (a : O) (i : ℕ) :
    Module.length O (CoherentHomology O K d F a i) =
      Module.length O
        (Cohomology (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
          (baseRingToGlobalSections O Y a)) i) :=
  (MatlisDual.equivLinearMap _ _ _).length_eq.trans (length_linearMap_fractionRing_quotient hO _)

/-- **Coherent homology vanishes exactly when the cohomology it dualizes does**, over a principal
ideal domain `O` that is not a field, in particular over a discrete valuation ring. -/
theorem subsingleton_iff [IsPrincipalIdealRing O] (hO : ¬IsField O) (a : O) (i : ℕ) :
    Subsingleton (CoherentHomology O K d F a i) ↔
      Subsingleton
        (Cohomology (((ihom F).obj (differentialForms O (Y ↘ Spec (.of O)) d)).scalarQuotient
          (baseRingToGlobalSections O Y a)) i) := by
  rw [← Module.length_eq_zero_iff (R := O), ← Module.length_eq_zero_iff (R := O),
    length_eq K d hO a i]

end CoherentHomology

end AlgebraicGeometry.Scheme.Modules
