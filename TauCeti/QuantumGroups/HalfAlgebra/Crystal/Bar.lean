/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Crystal.Lattice
public import TauCeti.QuantumGroups.HalfAlgebra.Bar
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.RingTheory.LocalRing.ResidueField.Semilinear

/-!
# Coefficient change on the crystal of the half algebra

Kashiwara uses the skew derivative for the inverse of Lusztig's braiding. The bar map followed
by the identification of the two half algebras exchanges these derivatives. It carries each
divided-power string to the corresponding string, so it intertwines both crystal operators.

The proofs work for coefficient change along any field homomorphism. When it inverts the
braiding, `halfEquivInv_halfBar` identifies this change with bar followed by the identification
of the halves. In particular, `halfCrystalResidueEquiv` then acts by bar on representatives.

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

variable {K K' I : Type*} [Field K] [Field K'] [DecidableEq I] {χ : I → I → K}
  {hχ : ∀ i j, χ i j = χ j i} {τ : K →+* K'}

local notation "χτ" => (fun i j => τ (χ i j))
local notation "hχτ" => (fun i j => congrArg τ (hχ i j))
local notation "B" => RingHom.toSemilinearMapOfAlgebra (halfMapRingHom χ hχ τ)
  (halfMapRingHom_algebraMap χ hχ τ)

section Operators

variable {i : I} {t : K} {t' : K'} (ht : χ i i = t ^ 2) (hg : ∀ n, quantumFactorial t n ≠ 0)
  (ht' : τ (χ i i) = t' ^ 2) (hg' : ∀ n, quantumFactorial t' n ≠ 0) (hp : τ t = t')

private theorem map_generator_mul (x : Half χ hχ) :
    B (halfGenerator χ hχ i * x) = halfGenerator χτ hχτ i * B x := by
  simp [RingHom.toSemilinearMapOfAlgebra_apply]

private theorem map_mem_kernel {c : Half χ hχ} (hc : c ∈ halfRemoveKer χ hχ i) :
    B c ∈ halfRemoveKer χτ hχτ i := by
  simp only [RingHom.toSemilinearMapOfAlgebra_apply]
  rw [mem_halfRemoveKer, halfRemove_halfMapRingHom, mem_halfRemoveKer.mp hc, map_zero]

include hp in
/-- Coefficient change intertwines the lowering operators for the two braidings. -/
theorem halfKashiwaraF_halfMapRingHom (x : Half χ hχ) :
    halfKashiwaraF χτ hχτ i ht' hg' (halfMapRingHom χ hχ τ x) =
      halfMapRingHom χ hχ τ (halfKashiwaraF χ hχ i ht hg x) := by
  simpa only [RingHom.toSemilinearMapOfAlgebra_apply] using
    halfKashiwaraF_apply_comm ht hg ht' hg' hp (G := B) map_generator_mul
      (fun _ => map_mem_kernel) x

include hp in
/-- Coefficient change intertwines the raising operators for the two braidings. -/
theorem halfKashiwaraE_halfMapRingHom (x : Half χ hχ) :
    halfKashiwaraE χτ hχτ i ht' hg' (halfMapRingHom χ hχ τ x) =
      halfMapRingHom χ hχ τ (halfKashiwaraE χ hχ i ht hg x) := by
  simpa only [RingHom.toSemilinearMapOfAlgebra_apply] using
    halfKashiwaraE_apply_comm ht hg ht' hg' hp (G := B) map_generator_mul
      (fun _ => map_mem_kernel) x

end Operators

section Lattice

variable {t : I → K} {t' : I → K'} (ht : ∀ i, χ i i = t i ^ 2)
  (hg : ∀ i n, quantumFactorial (t i) n ≠ 0) (ht' : ∀ i, τ (χ i i) = t' i ^ 2)
  (hg' : ∀ i n, quantumFactorial (t' i) n ≠ 0) (hp : ∀ i, τ (t i) = t' i)

local notation "𝐟" => fun j => halfKashiwaraF χ hχ j (ht j) (hg j)
local notation "𝐟'" => fun j => halfKashiwaraF χτ hχτ j (ht' j) (hg' j)

include hp in
/-- A lowering word on the unit goes to the same lowering word after coefficient change. -/
theorem halfMapRingHom_list_prod_halfKashiwaraF (w : List I) :
    halfMapRingHom χ hχ τ ((w.map 𝐟).prod 1) = (w.map 𝐟').prod 1 := by
  rw [map_list_prod_apply_of_intertwines (F' := 𝐟') (halfMapRingHom χ hχ τ)
    (fun i x => (halfKashiwaraF_halfMapRingHom (ht i) (hg i) (ht' i) (hg' i) (hp i) x).symm),
    map_one]

section Image

variable {O O' : Type*} [CommSemiring O] [CommSemiring O'] [Algebra O K] [Algebra O' K']
  {σ : O →+* O'} (hσ : ∀ a, τ (algebraMap O K a) = algebraMap O' K' (σ a))

local notation "fτ" => LinearMap.restrictScalarsₛₗ hσ B

private theorem restrictedMap_apply (x : Half χ hχ) : fτ x = halfMapRingHom χ hχ τ x := by
  rw [LinearMap.restrictScalarsₛₗ_apply, RingHom.toSemilinearMapOfAlgebra_apply]

private theorem restrictedMap_injective : Function.Injective fτ := by
  let := τ.toAlgebra
  intro x y h
  rw [restrictedMap_apply, restrictedMap_apply] at h
  apply halfMap_injective K' χ hχ τ.injective
  exact (RingHom.congr_fun (halfMapRingHom_algebraMap_eq_halfMap χ hχ) x).symm.trans
    (h.trans (RingHom.congr_fun (halfMapRingHom_algebraMap_eq_halfMap χ hχ) y))

local notation "L" => halfCrystalLattice χ hχ ht hg O
local notation "L'" => halfCrystalLattice χτ hχτ ht' hg' O'

include hp in
private theorem map_halfCrystalLattice [RingHomSurjective σ] : Submodule.map fτ L = L' := by
  rw [halfCrystalLattice_def, halfCrystalLattice_def, map_wordLattice (F' := 𝐟') fτ,
    restrictedMap_apply, map_one]
  intro i x
  rw [restrictedMap_apply, restrictedMap_apply, halfKashiwaraF_halfMapRingHom
    (ht i) (hg i) (ht' i) (hg' i) (hp i)]

include hp hσ in
/-- Coefficient change carries the crystal lattice onto the new lattice when the map of
coefficient rings is surjective. -/
theorem image_halfCrystalLattice_halfMapRingHom [RingHomSurjective σ] :
    halfMapRingHom χ hχ τ '' (L : Set _) = (L' : Set _) := by
  rw [← map_halfCrystalLattice ht hg ht' hg' hp hσ, Submodule.map_coe,
    show ⇑fτ = halfMapRingHom χ hχ τ from funext (restrictedMap_apply hσ)]

variable {σ' : O' →+* O} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]

include hp hσ in
/-- Coefficient change identifies the crystal lattices semilinearly when it identifies the
coefficient rings, even if the field map is not surjective. -/
def halfCrystalLatticeEquiv : L ≃ₛₗ[σ] L' :=
  (Submodule.equivMapOfInjective fτ (restrictedMap_injective hσ) L).trans
    (LinearEquiv.ofEq _ _ (map_halfCrystalLattice ht hg ht' hg' hp hσ))

@[simp]
theorem halfCrystalLatticeEquiv_apply (x : L) :
    (halfCrystalLatticeEquiv ht hg ht' hg' hp hσ x : Half χτ hχτ) = halfMapRingHom χ hχ τ x := by
  rw [halfCrystalLatticeEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact (Submodule.coe_equivMapOfInjective_apply fτ _ L x).trans
    (restrictedMap_apply (hχ := hχ) hσ x)

end Image

open IsLocalRing

variable {O O' : Type*} [CommRing O] [CommRing O'] [Algebra O K] [Algebra O' K']
  {σ : O →+* O'} (hσ : ∀ a, τ (algebraMap O K a) = algebraMap O' K' (σ a))
  {σ' : O' →+* O} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [IsLocalRing O] [IsLocalRing O']

local notation "L" => halfCrystalLattice χ hχ ht hg O
local notation "L'" => halfCrystalLattice χτ hχτ ht' hg' O'

local notation "eL" => halfCrystalLatticeEquiv (hχ := hχ)
  ht hg ht' hg' hp hσ
local notation "𝔪L" => (maximalIdeal O • ⊤ : Submodule O L)
local notation "𝔪L'" => (maximalIdeal O' • ⊤ : Submodule O' L')

/-- The coefficient-change equivalence reduced modulo the maximal ideals. -/
def halfCrystalResidueEquiv : (L ⧸ 𝔪L) ≃ₛₗ[σ] (L' ⧸ 𝔪L') :=
  Submodule.Quotient.equiv _ _ eL (LinearEquiv.map_maximalIdeal_smul_top eL)

local notation "eB" => halfCrystalResidueEquiv (hχ := hχ)
  ht hg ht' hg' hp hσ

@[simp]
theorem halfCrystalResidueEquiv_mk (x : L) :
    eB (Submodule.Quotient.mk x) = Submodule.Quotient.mk (eL x) := by
  simp [halfCrystalResidueEquiv]

/-- Coefficient change takes the nonzero classes of lowering words exactly onto those for
the new braiding. For inversion of the parameter this identifies Kashiwara's crystal at zero
with Lusztig's crystal at infinity. -/
theorem image_halfCrystalClasses_halfCrystalResidueEquiv :
    eB '' halfCrystalClasses χ hχ ht hg O = halfCrystalClasses χτ hχτ ht' hg' O' := by
  have hw (w : List I) : (w.map 𝐟).prod 1 ∈ L := by
    rw [halfCrystalLattice_def]
    exact list_prod_apply_mem_wordLattice w
  have hw' (w : List I) : (w.map 𝐟').prod 1 ∈ L' := by
    rw [halfCrystalLattice_def]
    exact list_prod_apply_mem_wordLattice w
  have he (w : List I) :
      eB (Submodule.Quotient.mk ⟨_, hw w⟩) = Submodule.Quotient.mk ⟨_, hw' w⟩ := by
    rw [halfCrystalResidueEquiv_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    rw [halfCrystalLatticeEquiv_apply]
    exact halfMapRingHom_list_prod_halfKashiwaraF ht hg ht' hg' hp w
  ext b
  obtain ⟨a, rfl⟩ := LinearEquiv.surjective eB b
  simp only [Set.mem_image, (LinearEquiv.injective eB).eq_iff, exists_eq_right,
    mem_halfCrystalClasses]
  simp only [ne_eq, LinearEquiv.map_eq_zero_iff, hw, hw', exists_true_left, ← he,
    LinearEquiv.injective eB |>.eq_iff]

end Lattice

section Bar

variable {τ : K →+* K} (hτ : ∀ i j, τ (χ i j) * χ i j = 1)
  {t t' : I → K} (ht : ∀ i, χ i i = t i ^ 2) (hg : ∀ i n, quantumFactorial (t i) n ≠ 0)
  (ht' : ∀ i, τ (χ i i) = t' i ^ 2) (hg' : ∀ i n, quantumFactorial (t' i) n ≠ 0)
  (hp : ∀ i, τ (t i) = t' i)
  {O O' : Type*} [CommSemiring O] [CommSemiring O'] [Algebra O K] [Algebra O' K]
  {σ : O →+* O'} (hσ : ∀ a, τ (algebraMap O K a) = algebraMap O' K (σ a))

local notation "χbar" => (fun i j => τ (χ i j))
local notation "hχbar" => (fun i j => congrArg τ (hχ i j))

include hp hσ in
/-- The bar image of Kashiwara's lattice is Lusztig's lattice for the inverse braiding. -/
theorem image_halfCrystalLattice_halfEquivInv_halfBar [RingHomSurjective σ] :
    (fun x => halfEquivInv hχ hχbar hτ (halfBar χ hχ τ hτ x)) ''
      (halfCrystalLattice χ hχ ht hg O : Set _) =
        (halfCrystalLattice χbar hχbar ht' hg' O' : Set _) := by
  simp only [halfEquivInv_halfBar]
  exact image_halfCrystalLattice_halfMapRingHom ht hg ht' hg' hp hσ

/-- The equivalence inducing the crystal comparison acts on representatives by bar. -/
theorem halfCrystalLatticeEquiv_apply_eq_halfEquivInv_halfBar {σ' : O' →+* O}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (x : halfCrystalLattice χ hχ ht hg O) :
    (halfCrystalLatticeEquiv ht hg ht' hg' hp hσ x : Half χbar hχbar) =
      halfEquivInv hχ hχbar hτ (halfBar χ hχ τ hτ x) := by
  rw [halfCrystalLatticeEquiv_apply, halfEquivInv_halfBar]

end Bar

end TauCeti
