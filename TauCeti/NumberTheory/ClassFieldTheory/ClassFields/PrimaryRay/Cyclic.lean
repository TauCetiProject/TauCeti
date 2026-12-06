/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PrimaryRay.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Tower
import TauCeti.GroupTheory.Index.PrimePart

/-!
# Cyclic relative primary ray extensions

For a purely finite prime modulus, residue-unit reciprocity makes the ray extension over the
Hilbert class field cyclic. Restriction to the primary ray field has kernel of order prime to
`p`, so its image has the full relative primary degree. Consequently the primary ray extension
over the primary Hilbert class field is cyclic, including when that extension is trivial.
The argument uses `residueUnitsQuotientArtinEquiv` and the prime-part index formula
`Subgroup.ordProj_index_eq_ordProj_natCard`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press,
  2000, Chapter IV, §1.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public noncomputable section

open NumberField IntermediateField TauCeti.GlobalNumberFields
open scoped Nat

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

section Restriction

variable (𝔪 : Modulus K) {p : ℕ}
  [Algebra (hilbertClassField K) (rayClassField 𝔪)]
  [IsScalarTower K (hilbertClassField K) (rayClassField 𝔪)]
  [Algebra (primaryRayClassField 𝔪 p) (rayClassField 𝔪)]
  [IsScalarTower K (primaryRayClassField 𝔪 p) (rayClassField 𝔪)]

/-- Restriction from the ray extension over the Hilbert class field to the primary ray field,
viewed as an automorphism over the ground field. -/
private def primaryRayRestriction : Gal(rayClassField 𝔪/hilbertClassField K) →*
    Gal(primaryRayClassField 𝔪 p/K) :=
  (AlgEquiv.restrictNormalHom (primaryRayClassField 𝔪 p)).comp
    (AlgEquiv.restrictScalarsHom K)

/-- Restricting to the primary ray field commutes with its embedding in the ray field. -/
@[simp]
private theorem algebraMap_primaryRayRestriction (σ : Gal(rayClassField 𝔪/hilbertClassField K))
    (x : primaryRayClassField 𝔪 p) :
    algebraMap (primaryRayClassField 𝔪 p) (rayClassField 𝔪)
        (primaryRayRestriction 𝔪 σ x) =
      σ (algebraMap (primaryRayClassField 𝔪 p) (rayClassField 𝔪) x) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) _ x

/-- Restriction to the primary ray field has kernel of order prime to `p`. -/
private theorem not_dvd_card_ker_primaryRayRestriction (hp : p.Prime) :
    ¬ p ∣ Nat.card (primaryRayRestriction (p := p) 𝔪).ker := by
  have := IsGalois.tower_top_of_isGalois K (primaryRayClassField 𝔪 p) (rayClassField 𝔪)
  have := FiniteDimensional.right K (primaryRayClassField 𝔪 p) (rayClassField 𝔪)
  have hd := Subgroup.card_comap_dvd_of_injective
    (AlgEquiv.restrictNormalHom (F := K) (K₁ := rayClassField 𝔪)
      (primaryRayClassField 𝔪 p)).ker
    (AlgEquiv.restrictScalarsHom (S := hilbertClassField K) (A := rayClassField 𝔪) K)
    (AlgEquiv.restrictScalarsHom_injective K)
  rw [MonoidHom.comap_ker] at hd
  rw [AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K
    (primaryRayClassField 𝔪 p) (rayClassField 𝔪) |>.symm,
    ← Subgroup.map_top, Subgroup.card_map_of_injective
      (AlgEquiv.restrictScalarsHom_injective K), Subgroup.card_top,
    IsGalois.card_aut_eq_finrank] at hd
  exact fun h ↦ not_dvd_finrank_over_primaryRayClassField 𝔪 hp
    (h.trans (by simpa only [primaryRayRestriction] using hd))

/-- The image of restriction has order equal to the `p`-part of the relative ray degree. -/
private theorem card_range_primaryRayRestriction (hp : p.Prime) :
    Nat.card (primaryRayRestriction (p := p) 𝔪).range =
      ordProj[p] (Nat.card (rayClassToClassGroup 𝔪).ker) := by
  have : Fact p.Prime := ⟨hp⟩
  have := IsGalois.tower_top_of_isGalois K (hilbertClassField K) (rayClassField 𝔪)
  have := FiniteDimensional.right K (hilbertClassField K) (rayClassField 𝔪)
  have hP : IsPGroup p Gal(primaryRayClassField 𝔪 p/K) :=
    IsPGroup.of_card (IsGalois.card_aut_eq_finrank K _ |>.trans
      (finrank_primaryRayClassField 𝔪 p))
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (primaryRayRestriction 𝔪).range)
  have h := (primaryRayRestriction (p := p) 𝔪).ker.ordProj_index_eq_ordProj_natCard
    (not_dvd_card_ker_primaryRayRestriction 𝔪 hp)
  rw [Subgroup.index_ker, hn, Nat.ordProj_self_pow hp,
    IsGalois.card_aut_eq_finrank, finrank_hilbertClassField_rayClassField] at h
  exact hn.trans h

end Restriction

/-- For a purely finite prime modulus, the relative primary ray Galois group is cyclic.
This holds for every compatible algebra structure on the relative extension. -/
theorem isCyclic_primaryRayClassField_over_primaryRayClassField_one {𝔪 : Modulus K}
    (hprime : 𝔪.finitePart.IsPrime) (hempty : 𝔪.infinitePart = ∅) {p : ℕ}
    [Algebra (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p)]
    [IsScalarTower K (primaryRayClassField (Modulus.one K) p) (primaryRayClassField 𝔪 p)] :
    IsCyclic Gal(primaryRayClassField 𝔪 p/primaryRayClassField (Modulus.one K) p) := by
  let Q := primaryRayClassField (Modulus.one K) p
  let P := primaryRayClassField 𝔪 p
  by_cases hp : p.Prime
  swap
  · have hcard : Nat.card Gal(P/K) = 1 := by
      rw [IsGalois.card_aut_eq_finrank, finrank_primaryRayClassField,
        Nat.ordProj_of_not_prime _ _ hp]
    have := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact isCyclic_of_injective (AlgEquiv.restrictScalarsHom (S := Q) (A := P) K)
      (AlgEquiv.restrictScalarsHom_injective K)
  let H := hilbertClassField K
  let E := rayClassField 𝔪
  let : Algebra H E := (inclusion (rayClassField_mono (Modulus.one_dvd 𝔪))).toAlgebra
  have : IsScalarTower K H E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra P E := (inclusion (primaryRayClassField_le_rayClassField 𝔪 p)).toAlgebra
  have : IsScalarTower K P E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := IsGalois.tower_top_of_isGalois K Q P
  have := FiniteDimensional.right K Q P
  let f := primaryRayRestriction (p := p) 𝔪
  let s : Gal(P/Q) →* Gal(P/K) := AlgEquiv.restrictScalarsHom K
  have hle : f.range ≤ s.range := by
    rintro _ ⟨σ, rfl⟩
    apply (AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one K Q P _).mpr
    apply (AlgEquiv.restrictNormal_eq_one_iff_algebraMap K Q P _).mpr
    intro x
    apply (algebraMap P E).injective
    rw [algebraMap_primaryRayRestriction]
    let j : Q →ₐ[K] SeparableClosure K := P.val.comp (IsScalarTower.toAlgHom K Q P)
    have hj : j x ∈ Q := j.fieldRange_of_normal.le ⟨x, rfl⟩
    -- Normality of Q identifies every K-embedding image with the same subfield.
    -- Both embeddings into E are inclusions with underlying value j x in the separable closure;
    -- toAlgebra and inclusion only add subtype membership proofs, so the equality is definitional.
    have hx : algebraMap P E (algebraMap Q P x) =
        algebraMap H E (inclusion (primaryRayClassField_le_rayClassField (Modulus.one K) p)
          ⟨j x, hj⟩) := (rfl)
    rw [hx, σ.commutes]
  have hcard : Nat.card f.range = Nat.card s.range := by
    rw [card_range_primaryRayRestriction 𝔪 hp,
      ← Subgroup.map_top, Subgroup.card_map_of_injective
        (AlgEquiv.restrictScalarsHom_injective K), Subgroup.card_top,
      IsGalois.card_aut_eq_finrank, finrank_primaryRayClassField_one_primaryRayClassField]
  have heq := Subgroup.eq_of_le_of_card_ge hle hcard.ge
  have : IsCyclic Gal(E/H) := isCyclic_rayClassField_over_hilbertClassField hprime hempty
  have : IsCyclic s.range := heq ▸ isCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  exact (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K
    (S := Q) (A := P))).isCyclic.mpr inferInstance

end TauCeti.ClassFieldTheory
