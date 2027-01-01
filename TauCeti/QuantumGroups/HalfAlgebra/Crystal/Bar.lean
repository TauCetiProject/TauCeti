/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Lattice
public import TauCeti.QuantumGroups.HalfAlgebra.KashiwaraComparison
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.RingTheory.LocalRing.ResidueField.Semilinear

/-!
# The bar map on the crystal of the half algebra

Kashiwara uses the skew derivative for the inverse of Lusztig's braiding. The bar map followed
by the identification of the two half algebras exchanges these derivatives. It carries each
divided-power string to the corresponding string, so it intertwines both crystal operators.

For a Cartan datum over `k(v)`, take the braidings at `v⁻¹` and `v`, and the substitution
`v ↦ v⁻¹`. This takes the lowering words at zero to those at infinity. It identifies the
two lattices and matches their nonzero word classes without assuming that these classes are
linearly independent.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §3.
* G. Lusztig, *Introduction to Quantum Groups*, Chapter 14.
-/

public section

noncomputable section

namespace TauCeti

variable {K I : Type*} [Field K] [DecidableEq I] {χ χ' : I → I → K}
  {hχ : ∀ i j, χ i j = χ j i} {hχ' : ∀ i j, χ' i j = χ' j i}
  (hinv : ∀ i j, χ' i j * χ i j = 1) {τ : K →+* K} (hτ : ∀ i j, τ (χ i j) * χ i j = 1)

local notation "β(" x ")" => halfEquivInv hχ hχ' hinv (halfBar χ hχ τ hτ x)

local notation "B" =>
  LinearMap.comp (AlgEquiv.toLinearMap (halfEquivInv hχ hχ' hinv)) (halfBarₛₗ χ hχ τ hτ)

section Operators

variable {i : I} {t t' : K} (ht : χ i i = t ^ 2) (hg : ∀ n, quantumFactorial t n ≠ 0)
  (ht' : χ' i i = t' ^ 2) (hg' : ∀ n, quantumFactorial t' n ≠ 0) (hp : τ t = t')

private theorem bar_generator_mul (x : Half χ hχ) :
    B (halfGenerator χ hχ i * x) = halfGenerator χ' hχ' i * B x := by
  simp [halfBarₛₗ_apply]

private theorem bar_mem_kernel {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ i) :
    B c ∈ halfRemoveKer χ' hχ' i := by
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, halfBarₛₗ_apply]
  rw [mem_halfRemoveKer, halfRemove_halfEquivInv_halfBar, mem_halfRemoveKer.mp hc, map_zero,
    map_zero]

include hp in
/-- The bar map intertwines the lowering operators for the two braidings. -/
theorem halfKashiwaraF_halfEquivInv_halfBar (x : Half χ hχ) :
    halfKashiwaraF χ' hχ' i ht' hg' (β(x)) = β(halfKashiwaraF χ hχ i ht hg x) := by
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, halfBarₛₗ_apply] using
    halfKashiwaraF_apply_comm ht hg ht' hg' hp (G := B) (bar_generator_mul hinv hτ)
      (fun _ => bar_mem_kernel hinv hτ) x

include hp in
/-- The bar map intertwines the raising operators for the two braidings. -/
theorem halfKashiwaraE_halfEquivInv_halfBar (x : Half χ hχ) :
    halfKashiwaraE χ' hχ' i ht' hg' (β(x)) = β(halfKashiwaraE χ hχ i ht hg x) := by
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, halfBarₛₗ_apply] using
    halfKashiwaraE_apply_comm ht hg ht' hg' hp (G := B) (bar_generator_mul hinv hτ)
      (fun _ => bar_mem_kernel hinv hτ) x

end Operators

section Lattice

variable {t t' : I → K} (ht : ∀ i, χ i i = t i ^ 2)
  (hg : ∀ i n, quantumFactorial (t i) n ≠ 0) (ht' : ∀ i, χ' i i = t' i ^ 2)
  (hg' : ∀ i n, quantumFactorial (t' i) n ≠ 0) (hp : ∀ i, τ (t i) = t' i)

local notation "𝐟" => fun j => halfKashiwaraF χ hχ j (ht j) (hg j)
local notation "𝐟'" => fun j => halfKashiwaraF χ' hχ' j (ht' j) (hg' j)

include hp in
/-- A lowering word on the unit goes to the same lowering word for the inverse braiding. -/
theorem halfEquivInv_halfBar_list_prod_halfKashiwaraF (w : List I) :
    β((w.map 𝐟).prod 1) = (w.map 𝐟').prod 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [← halfKashiwaraF_halfEquivInv_halfBar hinv hτ (ht i) (hg i) (ht' i) (hg' i) (hp i), ih]

section Image

variable {O O' : Type*} [CommSemiring O] [CommSemiring O'] [Algebra O K] [Algebra O' K]
  {σ : O →+* O'} (hσ : ∀ a, τ (algebraMap O K a) = algebraMap O' K (σ a))

local notation "fβ" => LinearMap.restrictScalarsₛₗ hσ B

private theorem barLinearMap_apply (x : Half χ hχ) : fβ x = β(x) := by
  rw [LinearMap.restrictScalarsₛₗ_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    halfBarₛₗ_apply]

local notation "L" => halfCrystalLattice χ hχ ht hg O
local notation "L'" => halfCrystalLattice χ' hχ' ht' hg' O'

include hp hσ in
/-- **The image of Kashiwara's lattice is Lusztig's lattice.** The scalar substitution need
only map the coefficient ring onto the new coefficient ring. -/
theorem image_halfCrystalLattice_halfEquivInv_halfBar [RingHomSurjective σ] :
    (fun x => β(x)) '' (L : Set _) = (L' : Set _) := by
  have hm : Submodule.map fβ L = L' := by
    rw [halfCrystalLattice_def, halfCrystalLattice_def, wordLattice_def, wordLattice_def,
      Submodule.map_span, ← Set.range_comp]
    simp only [Function.comp_def, barLinearMap_apply,
      halfEquivInv_halfBar_list_prod_halfKashiwaraF hinv hτ ht hg ht' hg' hp]
  rw [← hm, Submodule.map_coe]
  simp only [show ⇑fβ = fun x => β(x) from funext (barLinearMap_apply hinv hτ hσ)]

variable {σ' : O' →+* O} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

include hp hσ in
/-- Bar identifies the two crystal lattices semilinearly over the coefficient rings.
Nondegeneracy of the pairing gives injectivity even when `τ` is not involutive. -/
def halfCrystalLatticeBar : L ≃ₛₗ[σ] L' := by
  have hi : Function.Injective fβ := by
    intro x y h
    rw [barLinearMap_apply, barLinearMap_apply] at h
    apply half_ext_halfPairing χ hχ
    intro z
    apply τ.injective
    rw [← halfPairing_halfEquivInv_halfBar hχ hχ' hinv τ hτ, h,
      halfPairing_halfEquivInv_halfBar]
  refine (Submodule.equivMapOfInjective fβ hi L).trans (LinearEquiv.ofEq _ _ ?_)
  apply SetLike.coe_injective
  rw [Submodule.map_coe, show ⇑fβ = fun x => β(x) from funext (barLinearMap_apply hinv hτ hσ)]
  exact image_halfCrystalLattice_halfEquivInv_halfBar hinv hτ ht hg ht' hg' hp hσ

@[simp]
theorem halfCrystalLatticeBar_apply (x : L) :
    (halfCrystalLatticeBar hinv hτ ht hg ht' hg' hp hσ x : Half χ' hχ') = β(x) := by
  rw [halfCrystalLatticeBar, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact (Submodule.coe_equivMapOfInjective_apply fβ _ L x).trans
    (barLinearMap_apply hinv hτ hσ x)

end Image

open IsLocalRing

variable {O O' : Type*} [CommRing O] [CommRing O'] [Algebra O K] [Algebra O' K]
  {σ : O →+* O'} (hσ : ∀ a, τ (algebraMap O K a) = algebraMap O' K (σ a))
  {σ' : O' →+* O} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [IsLocalRing O] [IsLocalRing O']

local notation "L" => halfCrystalLattice χ hχ ht hg O
local notation "L'" => halfCrystalLattice χ' hχ' ht' hg' O'

local notation "eL" => halfCrystalLatticeBar (hχ := hχ) (hχ' := hχ') hinv hτ
  ht hg ht' hg' hp hσ
local notation "𝔪L" => (maximalIdeal O • ⊤ : Submodule O L)
local notation "𝔪L'" => (maximalIdeal O' • ⊤ : Submodule O' L')

/-- The bar equivalence reduced modulo the maximal ideals. -/
def halfCrystalResidueBar : (L ⧸ 𝔪L) ≃ₛₗ[σ] (L' ⧸ 𝔪L') :=
  Submodule.Quotient.equiv _ _ eL (LinearEquiv.map_maximalIdeal_smul_top eL)

local notation "eB" => halfCrystalResidueBar (hχ := hχ) (hχ' := hχ') hinv hτ
  ht hg ht' hg' hp hσ

@[simp]
theorem halfCrystalResidueBar_mk (x : L) :
    eB (Submodule.Quotient.mk x) = Submodule.Quotient.mk (eL x) := by
  simp [halfCrystalResidueBar]

/-- **The crystal at infinity is the bar image of the crystal at zero.** More generally,
the bar equivalence on the quotients takes the nonzero classes of lowering words exactly
onto those for the inverse braiding. -/
theorem image_halfCrystalClasses_halfCrystalResidueBar :
    eB '' halfCrystalClasses χ hχ ht hg O = halfCrystalClasses χ' hχ' ht' hg' O' := by
  have hw (w : List I) : (w.map 𝐟).prod 1 ∈ L := by
    rw [halfCrystalLattice_def]
    exact list_prod_apply_mem_wordLattice w
  have hw' (w : List I) : (w.map 𝐟').prod 1 ∈ L' := by
    rw [halfCrystalLattice_def]
    exact list_prod_apply_mem_wordLattice w
  have he (w : List I) :
      eB (Submodule.Quotient.mk ⟨_, hw w⟩) = Submodule.Quotient.mk ⟨_, hw' w⟩ := by
    rw [halfCrystalResidueBar_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    rw [halfCrystalLatticeBar_apply]
    exact halfEquivInv_halfBar_list_prod_halfKashiwaraF hinv hτ ht hg ht' hg' hp w
  ext b
  obtain ⟨a, rfl⟩ := LinearEquiv.surjective eB b
  simp only [Set.mem_image, (LinearEquiv.injective eB).eq_iff, exists_eq_right,
    mem_halfCrystalClasses]
  simp only [ne_eq, LinearEquiv.map_eq_zero_iff, hw, hw', exists_true_left, ← he,
    LinearEquiv.injective eB |>.eq_iff]

end Lattice

end TauCeti
