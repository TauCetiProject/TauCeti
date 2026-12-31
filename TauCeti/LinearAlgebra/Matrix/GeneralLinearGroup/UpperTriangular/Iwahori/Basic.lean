/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `IsLocalRing.residue` and `IsLocalRing.ker_residue`.
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
-- `TauCeti.GL2Borel.index_eq` computes the index of the Borel subgroup of `GL₂(𝔽_q)`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Index
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Iwahori subgroups of `GL_m` over a local ring

For a commutative local ring `R` with maximal ideal `𝔪` and residue field `k`, the **Iwahori
subgroup** `Iw ⊆ GL_m(R)` consists of the invertible matrices that are upper triangular modulo `𝔪`,
and the **pro-`p` Iwahori subgroup** `Iw₁ ⊆ Iw` of those that are upper unitriangular modulo `𝔪`.
When `R` is the valuation ring of a nonarchimedean local field, these are the Iwahori and pro-`p`
Iwahori subgroups of `GL_m(R)`, the local factors of the Iwahori-type levels of automorphic forms
and of locally symmetric spaces.

They are the upper-triangular and upper-unitriangular congruence subgroups modulo `𝔪`, so they
inherit the API of `TauCeti.upperTriangularCongruenceSubgroup`. Since `𝔪` is the Jacobson radical,
reduction to `GL_m(k)` is surjective, and this file computes in terms of the residue field:

* `Iw` and `Iw₁` are the preimages of the upper-triangular and upper-unitriangular subgroups of
  `GL_m(k)` under the residue map;
* `[GL_m(R) : Iw]` is the index of the upper-triangular subgroup of `GL_m(k)`, the number of
  complete flags in `k^m`; for `m = 2` and `#k = q` it is `q + 1`;
* the diagonal modulo `𝔪` identifies `Iw ⧸ Iw₁` with `m → kˣ`, so `[Iw : Iw₁] = (q - 1) ^ #m`.

## Main declarations

* `TauCeti.iwahori`, `TauCeti.iwahoriOne`: the subgroups `Iw` and `Iw₁` of `GL_m(R)`.
* `TauCeti.comap_generalLinearGroupMap_residue_upperTriangularGroup`: `Iw` is the preimage of
  the upper-triangular subgroup of `GL_m(k)`.
* `TauCeti.comap_generalLinearGroupMap_iwahori`, `TauCeti.map_map_algebraMap_iwahori_le`: `Iw` is
  the preimage of `Iw` under a local homomorphism of local rings, and such a homomorphism maps `Iw`
  into `Iw`, also inside `GL_m` of algebras over the two rings.
* `TauCeti.map_iwahori_of_surjective`, `TauCeti.map_map_algebraMap_iwahori_of_surjective`: a
  surjective homomorphism of local rings maps `Iw` onto `Iw`, also inside `GL_m` of algebras over
  the two rings.
* `TauCeti.index_iwahori`: `[GL_m(R) : Iw]` is the index of the upper-triangular subgroup of
  `GL_m(k)`.
* `TauCeti.index_iwahori_eq_qFactorial`: `[GL_m(R) : Iw]` is the q-factorial of `#m`.
* `TauCeti.index_iwahori_fin_two`: `[GL₂(R) : Iw] = q + 1`; `TauCeti.relIndex_map_iwahori_fin_two`
  is the same index for the images in `GL₂(K)`, for `R ⊆ K`.
* `TauCeti.iwahoriDiag`: the diagonal modulo `𝔪`, as a homomorphism `Iw →* (m → kˣ)`, surjective
  (`TauCeti.iwahoriDiag_surjective`) with kernel `Iw₁` (`TauCeti.ker_iwahoriDiag`); a homomorphism
  out of `Iw` trivial on `Iw₁` only depends on it (`TauCeti.apply_eq_of_iwahoriDiag_eq`).
* `TauCeti.iwahoriQuotientEquiv`: `Iw ⧸ Iw₁ ≃* (m → kˣ)`.
* `TauCeti.relIndex_iwahoriOne_iwahori`: `[Iw : Iw₁] = (q - 1) ^ #m`.
* `TauCeti.iwahoriOne_le_parahoricSubgroup_decide_eq_bot`: `Iw₁` lies in the line-stabilizer
  parahoric subgroup `parahoricSubgroup (fun i ↦ decide (i = ⊥)) 𝔪`.
* `TauCeti.exists_mem_iwahoriOne_mul_row_bot_eq_zero`: an element of the line-stabilizer parahoric
  subgroup (`g i ⊥ ∈ 𝔪` for `i ≠ ⊥`) can be left-multiplied by an element of `Iw₁` to clear its
  `⊥`-row off the diagonal.

## Implementation notes

Mathlib defines `IsLocalRing.ResidueField R` as `R ⧸ maximalIdeal R`, with `IsLocalRing.residue R`
the quotient map (`IsLocalRing.residue_def`). The results for the general congruence subgroups
modulo `maximalIdeal R` are stated over `R ⧸ maximalIdeal R`; this file restates them over
`ResidueField R` through this definitional identification, where the residue field structure
(`Field`, `Finite`) lives.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §5.2.1.
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965).
* `Antitone.iwahoriOne_le_parahoricSubgroup` is adapted from `New.proIwahori_le_blockParahoric` in
  `grh/src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` of `lsernau/grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC).
* `TauCeti.exists_mem_iwahoriOne_mul_row_bot_eq_zero` is adapted from
  `New.Patching.exists_clear_first_row` in `grh/src/Lib/LocalGL/Iwahori/SphericalExponents.lean`
  of `lsernau/grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
  Anthropic PBC), generalized here to an arbitrary commutative local ring `R` and finite linearly
  ordered index type `m`.
-/

public section

namespace TauCeti

open Matrix IsLocalRing UpperTriangularCongruenceSubgroup

variable (m : Type*) [Fintype m] [LinearOrder m] (R : Type*) [CommRing R] [IsLocalRing R]

/-- The **Iwahori subgroup** of `GL_m(R)` for a local ring `R`: the invertible matrices that are
upper triangular modulo the maximal ideal. -/
abbrev iwahori : Subgroup (GL m R) :=
  upperTriangularCongruenceSubgroup m (maximalIdeal R)

/-- The **pro-`p` Iwahori subgroup** of `GL_m(R)` for a local ring `R`: the invertible matrices
that are upper unitriangular modulo the maximal ideal. -/
abbrev iwahoriOne : Subgroup (GL m R) :=
  upperUnitriangularCongruenceSubgroup m (maximalIdeal R)

variable {m R}

/-- The pro-`p` Iwahori subgroup lies in the Iwahori subgroup. -/
theorem iwahoriOne_le_iwahori : iwahoriOne m R ≤ iwahori m R :=
  upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup

/-- For any antitone labelling `τ : m → α`, the pro-`p` Iwahori subgroup `iwahoriOne m R` is
contained in `parahoricSubgroup τ (maximalIdeal R)`. -/
theorem _root_.Antitone.iwahoriOne_le_parahoricSubgroup {α : Type*} [LinearOrder α] {τ : m → α}
    (hτ : Antitone τ) :
    iwahoriOne m R ≤ parahoricSubgroup τ (maximalIdeal R) :=
  iwahoriOne_le_iwahori.trans
    (hτ.upperTriangularCongruenceSubgroup_le_parahoricSubgroup (maximalIdeal R))

/-- For a linearly ordered type with bottom element `⊥`, the indicator `i ↦ decide (i = ⊥)` is
antitone, so `iwahoriOne m R` lies in the line-stabilizer parahoric subgroup
`parahoricSubgroup (fun i ↦ decide (i = ⊥)) (maximalIdeal R)`. -/
theorem iwahoriOne_le_parahoricSubgroup_decide_eq_bot [OrderBot m] :
    iwahoriOne m R ≤ parahoricSubgroup (fun i : m ↦ decide (i = ⊥)) (maximalIdeal R) :=
  Antitone.iwahoriOne_le_parahoricSubgroup fun _ b hab ↦ by
    by_cases hb : b = ⊥
    · subst hb; simp [le_bot_iff.mp hab]
    · simp [hb]

/-- The Iwahori subgroup is the preimage of the upper-triangular subgroup of `GL_m` of the residue
field. -/
theorem comap_generalLinearGroupMap_residue_upperTriangularGroup :
    (upperTriangularGroup m (ResidueField R)).comap (GeneralLinearGroup.map (residue R)) =
      iwahori m R := by
  rw [comap_generalLinearGroupMap_upperTriangularGroup, ker_residue]

/-- The pro-`p` Iwahori subgroup is the preimage of the upper-unitriangular subgroup of `GL_m` of
the residue field. -/
theorem comap_generalLinearGroupMap_residue_upperUnitriangularGroup :
    (upperUnitriangularGroup m (ResidueField R)).comap (GeneralLinearGroup.map (residue R)) =
      iwahoriOne m R := by
  rw [comap_generalLinearGroupMap_upperUnitriangularGroup, ker_residue]

/-- The kernel of change of scalars to a nontrivial ring is contained in the standard Iwahori. -/
theorem _root_.RingHom.ker_map_le_iwahori {S : Type*} [CommRing S] [Nontrivial S] (f : R →+* S) :
    (GeneralLinearGroup.map f : GL m R →* GL m S).ker ≤ iwahori m R := by
  refine (MonoidHom.ker_le_comap _ (upperTriangularGroup m S)).trans ?_
  rw [comap_generalLinearGroupMap_upperTriangularGroup]
  exact upperTriangularCongruenceSubgroup_mono (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f))

/-- The preimage of the Iwahori subgroup under entrywise application of a local homomorphism of
local rings is the Iwahori subgroup. -/
theorem comap_generalLinearGroupMap_iwahori {S : Type*} [CommRing S] [IsLocalRing S] (f : R →+* S)
    [IsLocalHom f] : (iwahori m S).comap (GeneralLinearGroup.map f) = iwahori m R := by
  rw [iwahori, comap_generalLinearGroupMap_upperTriangularCongruenceSubgroup, maximalIdeal_comap]

/-- A surjective homomorphism of local rings maps the Iwahori subgroup onto the Iwahori subgroup. -/
theorem map_iwahori_of_surjective {S : Type*} [CommRing S] [IsLocalRing S] {f : R →+* S}
    (hf : Function.Surjective f) :
    (iwahori m R).map (GeneralLinearGroup.map f) = iwahori m S := by
  have : IsLocalHom f := .of_surjective f hf
  rw [iwahori, ← maximalIdeal_comap f, map_upperTriangularCongruenceSubgroup_comap hf]

/-- Let `K` and `L` be algebras over local rings `R` and `S`, for instance their fraction fields,
and let `g : K → L` extend a local homomorphism `f : R → S`. Then `g` maps the Iwahori subgroup of
`GL_m(R)`, as a subgroup of `GL_m(K)`, into the one of `GL_m(S)`, as a subgroup of `GL_m(L)`. If `f`
is surjective, the image is the whole subgroup
(`TauCeti.map_map_algebraMap_iwahori_of_surjective`). -/
theorem map_map_algebraMap_iwahori_le {S K L : Type*} [CommRing S] [IsLocalRing S]
    [CommRing K] [Algebra R K] [CommRing L] [Algebra S L] {f : R →+* S} [IsLocalHom f] {g : K →+* L}
    (hg : ∀ x, g (algebraMap R K x) = algebraMap S L (f x)) :
    ((iwahori m R).map (GeneralLinearGroup.map (algebraMap R K))).map (GeneralLinearGroup.map g) ≤
      (iwahori m S).map (GeneralLinearGroup.map (algebraMap S L)) := by
  have h : g.comp (algebraMap R K) = (algebraMap S L).comp f := RingHom.ext hg
  rw [Subgroup.map_map, ← GeneralLinearGroup.map_comp, h, GeneralLinearGroup.map_comp,
    ← Subgroup.map_map]
  exact Subgroup.map_mono <|
    Subgroup.map_le_iff_le_comap.2 (comap_generalLinearGroupMap_iwahori f).ge

/-- Let `K` and `L` be algebras over local rings `R` and `S`, for instance their fraction fields,
and let `g : K → L` extend a surjective homomorphism `f : R → S`. Then `g` maps the Iwahori
subgroup of `GL_m(R)`, as a subgroup of `GL_m(K)`, onto the one of `GL_m(S)`, as a subgroup of
`GL_m(L)`. In particular the Iwahori subgroup is stable under an endomorphism of `K` which
restricts to a surjective endomorphism of `R`, such as a Frobenius lift
(`TauCeti.IsLocalRing.surjective_of_residue_eq_pow`). -/
theorem map_map_algebraMap_iwahori_of_surjective {S K L : Type*} [CommRing S] [IsLocalRing S]
    [CommRing K] [Algebra R K] [CommRing L] [Algebra S L] {f : R →+* S} {g : K →+* L}
    (hg : ∀ x, g (algebraMap R K x) = algebraMap S L (f x)) (hf : Function.Surjective f) :
    ((iwahori m R).map (GeneralLinearGroup.map (algebraMap R K))).map (GeneralLinearGroup.map g) =
      (iwahori m S).map (GeneralLinearGroup.map (algebraMap S L)) := by
  have h : g.comp (algebraMap R K) = (algebraMap S L).comp f := RingHom.ext hg
  rw [← map_iwahori_of_surjective hf, Subgroup.map_map, Subgroup.map_map,
    ← GeneralLinearGroup.map_comp, ← GeneralLinearGroup.map_comp, h]

/-- The index of the Iwahori subgroup in `GL_m(R)` is the index of the upper-triangular subgroup
in `GL_m` of the residue field. -/
theorem index_iwahori :
    (iwahori m R).index = (upperTriangularGroup m (ResidueField R)).index :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  index_upperTriangularCongruenceSubgroup (ringJacobson_eq_maximalIdeal R).ge

/-- The index of the pro-`p` Iwahori subgroup in `GL_m(R)` is the index of the
upper-unitriangular subgroup in `GL_m` of the residue field. -/
theorem index_iwahoriOne :
    (iwahoriOne m R).index = (upperUnitriangularGroup m (ResidueField R)).index :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  index_upperUnitriangularCongruenceSubgroup (ringJacobson_eq_maximalIdeal R).ge

variable (m R) in
/-- The Iwahori index over a local ring with finite residue field of size `q` is the
q-factorial of the matrix size. Taking the order dual of the index type gives the same
formula for lower-triangular reduction. -/
theorem index_iwahori_eq_qFactorial [Finite (ResidueField R)] :
    (iwahori m R).index = qFactorial (Nat.card (ResidueField R)) (Fintype.card m) := by
  rw [index_iwahori, index_upperTriangularGroup_eq_qFactorial]

/-- For a finite residue field with `q` elements, the Iwahori subgroup of `GL₂(R)` has index
`q + 1`, the number of points of the projective line over the residue field. -/
theorem index_iwahori_fin_two [Finite (ResidueField R)] :
    (iwahori (Fin 2) R).index = Nat.card (ResidueField R) + 1 := by
  have := Fintype.ofFinite (ResidueField R)
  rw [index_iwahori, GL2Borel.index_eq, Nat.card_eq_fintype_card]

/-- For an injective ring homomorphism `f : R → K`, the image in `GL₂(K)` of the Iwahori subgroup
has index `q + 1` in that of `GL₂(R)`. -/
theorem relIndex_map_iwahori_fin_two [Finite (ResidueField R)] {K : Type*} [CommRing K]
    {f : R →+* K} (hf : Function.Injective f) :
    ((iwahori (Fin 2) R).map (GeneralLinearGroup.map f)).relIndex
      (GeneralLinearGroup.map (n := Fin 2) f).range = Nat.card (ResidueField R) + 1 := by
  rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _
    (GeneralLinearGroup.map_injective hf), Subgroup.relIndex_top_right, index_iwahori_fin_two]

variable (m R) in
/-- The **diagonal modulo the maximal ideal** of an element of the Iwahori subgroup, as a
homomorphism to `m → kˣ` for the residue field `k`. This is
`TauCeti.UpperTriangularCongruenceSubgroup.diag` stated over the residue field. -/
def iwahoriDiag : iwahori m R →* (m → (ResidueField R)ˣ) :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  diag (maximalIdeal R)

/-- The `i`-th coordinate of the diagonal modulo the maximal ideal is the `i`-th diagonal entry,
reduced to the residue field. -/
@[simp]
theorem iwahoriDiag_apply_val (g : iwahori m R) (i : m) :
    ((iwahoriDiag m R g i : (ResidueField R)ˣ) : ResidueField R) =
      residue R (((g : GL m R) : Matrix m m R) i i) :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  diag_apply_val g i

/-- The kernel of the diagonal modulo the maximal ideal is the pro-`p` Iwahori subgroup. -/
theorem ker_iwahoriDiag : (iwahoriDiag m R).ker = (iwahoriOne m R).subgroupOf (iwahori m R) :=
  ker_diag

/-- A homomorphism out of the Iwahori subgroup which is trivial on the pro-`p` Iwahori subgroup only
depends on the diagonal modulo the maximal ideal. -/
theorem apply_eq_of_iwahoriDiag_eq {H : Type*} [Monoid H] {f : iwahori m R →* H}
    (hf : ∀ g : iwahori m R, (g : GL m R) ∈ iwahoriOne m R → f g = 1) {g h : iwahori m R}
    (hgh : iwahoriDiag m R g = iwahoriDiag m R h) : f g = f h := by
  rw [MonoidHom.eq_iff, ker_iwahoriDiag] at hgh
  exact f.eq_iff.mpr (hf _ (Subgroup.mem_subgroupOf.mp hgh))

/-- The diagonal modulo the maximal ideal is surjective: every family of units of the residue field
is the reduced diagonal of an element of the Iwahori subgroup. -/
theorem iwahoriDiag_surjective : Function.Surjective (iwahoriDiag m R) :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  diag_surjective (ringJacobson_eq_maximalIdeal R).ge

variable (m R) in
/-- The diagonal modulo the maximal ideal identifies the quotient of the Iwahori subgroup by the
pro-`p` Iwahori subgroup with `m → kˣ`, for the residue field `k`. -/
noncomputable def iwahoriQuotientEquiv :
    iwahori m R ⧸ (iwahoriOne m R).subgroupOf (iwahori m R) ≃* (m → (ResidueField R)ˣ) :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  quotientEquiv (ringJacobson_eq_maximalIdeal R).ge

/-- The identification of the Iwahori quotient sends a class to the diagonal modulo the maximal
ideal of a representative. -/
@[simp]
theorem iwahoriQuotientEquiv_mk (g : iwahori m R) :
    iwahoriQuotientEquiv m R (g : iwahori m R ⧸ (iwahoriOne m R).subgroupOf (iwahori m R)) =
      iwahoriDiag m R g :=
  quotientEquiv_mk _ g

/-- The index of the pro-`p` Iwahori subgroup in the Iwahori subgroup is `(q - 1) ^ #m`, where `q`
is the cardinality of the residue field. -/
theorem relIndex_iwahoriOne_iwahori :
    (iwahoriOne m R).relIndex (iwahori m R) = (Nat.card (ResidueField R) - 1) ^ Fintype.card m := by
  rw [← Nat.card_units]
  -- `(ResidueField R)ˣ` is `(R ⧸ maximalIdeal R)ˣ`, as `ResidueField R` is `R ⧸ maximalIdeal R`
  -- by definition.
  exact relIndex_upperUnitriangularCongruenceSubgroup_upperTriangularCongruenceSubgroup
    (ringJacobson_eq_maximalIdeal R).ge

/-- **Clearing the `⊥`-row in the line-stabilizer parahoric.** Over a commutative local ring `R`,
if `g : GL m R` lies in the parahoric subgroup `parahoricSubgroup (fun i ↦ decide (i = ⊥)) 𝔪`
(so `g i ⊥ ∈ 𝔪` for all `i ≠ ⊥`), then there exists `u ∈ iwahoriOne m R` such that the `⊥`-row of
`u * g` vanishes off `(⊥, ⊥)`. -/
theorem exists_mem_iwahoriOne_mul_row_bot_eq_zero [OrderBot m] {g : GL m R}
    (hg : g ∈ parahoricSubgroup (fun i : m ↦ decide (i = ⊥)) (maximalIdeal R)) :
    ∃ u ∈ iwahoriOne m R, ∀ j ≠ (⊥ : m), ((u * g : GL m R) : Matrix m m R) ⊥ j = 0 := by
  obtain ⟨r, hr_inv, hr⟩ := Matrix.GeneralLinearGroup.exists_isUnit_inv_apply_and_apply g ⊥
  rw [mem_parahoricSubgroup] at hg
  have hr_eq : r = ⊥ := by
    by_contra hne
    exact (mem_maximalIdeal _).mp (hg r ⊥ (by simp [hne])) hr
  subst hr_eq
  obtain ⟨u, hu, hrow⟩ := exists_mem_upperUnitriangularGroup_mul_row_bot_eq_zero hr_inv
  exact ⟨u, upperUnitriangularGroup_le_upperUnitriangularCongruenceSubgroup hu, hrow⟩

end TauCeti
