/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.BigCell
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Block
import TauCeti.MeasureTheory.Measure.Haar.Matrix.UnipotentRadical
import TauCeti.MeasureTheory.Measure.Haar.NormalizerConj
import TauCeti.NumberTheory.LocalField.Haar.Character

/-!
# The modulus character of a standard parabolic subgroup of `GL_n` and its square root

Let `F` be a nonarchimedean local field with residue field of order `q`, let `P` be the standard
parabolic subgroup of `GL m F` of the block upper triangular matrices for a ranking `b` of the
indices, and let `N` be its unipotent radical, with Lie algebra `𝔫`. The map `u ↦ u - 1` identifies
Haar measure on `N` with additive Haar measure on `𝔫`, so conjugation by `p ∈ P` scales Haar
measure on `N` by

`mod_N(p) = |det(Ad(p) | 𝔫)|_F = q ^ (-v(det(Ad(p) | 𝔫)))`.

So for a unit `u` of a monoid `A` there is a character `P →* Aˣ`, written `blockModulusChar F b u`
here, with value `u ^ (-v(det(Ad(p) | 𝔫)))` at `p`. For `u = q` it is the modulus character `δ_P`
with coefficients in `A`, and for a square root `u` of `q` in `A` it is the square root `δ_P^{1/2}`.
The convention is that `δ_P(p)` is the factor by which `u ↦ p u p⁻¹` scales Haar measure on `N`.
For the upper triangular subgroup of `GL₂` this gives `δ_P(p) = |p₀| / |p₁|`.

## Main definitions

* `TauCeti.blockModulusChar F b u`: the modulus character of `P` for the unit `u`.

## Main results

* `TauCeti.conjModulus_unitriangularSubgroup`: `mod_N(p) = |det(Ad(p) | 𝔫)|`.
* `TauCeti.conjModulus_unitriangularSubgroup_toDual_mul`: on block diagonal matrices, the moduli for
  the unipotent radicals of two opposite parabolic subgroups are inverse to each other.
* `TauCeti.conjModulus_unitriangularSubgroup_id`: for the upper triangular subgroup,
  `mod_N(p) = |∏_{i < j} p_i / p_j|`.
* `TauCeti.conjModulus_upperUnitriangularGroup`: the same for
  `TauCeti.upperUnitriangularGroup`.
* `TauCeti.normalizedAbsoluteValue_borelModulusChar`: for `n × n` matrices this is
  `∏ᵢ |p_i| ^ (n - 1 - 2 i)`.
* `TauCeti.conjModulus_unitriangularSubgroup_fin_two`: for `GL₂` this is `|p₀| / |p₁|`;
  `TauCeti.conjModulus_unitriangularSubgroup_fin_two_leviSubgroup` is the case of diagonal matrices.
* `TauCeti.conjModulus_gl2WeylConj`: conjugation by the Weyl element of `GL₂` inverts the modulus.
* `Units.blockModulusChar_apply`: `blockModulusChar F b u p = u ^ (-v(det(Ad(p) | 𝔫)))`.
* `Units.blockModulusChar_mul`, `Units.blockModulusChar_inv`, `Units.blockModulusChar_pow`:
  the character is multiplicative in `u`.
* `TauCeti.sq_blockModulusChar_of_sq_eq`: the character for a square root of `q` is a square root
  of `δ_P`.
* `Units.blockModulusChar_id`: for the upper triangular subgroup the character is
  `TauCeti.borelModulusChar` of the diagonal entries, and `Units.blockModulusChar_id_diagGL` is
  its value at the diagonal matrices `ϖ ^ a`.
* `Units.blockModulusChar_const`: for a constant ranking the character is trivial.
* `Units.blockModulusChar_eq_one_of_mem_range_map`: the character is trivial on `P ∩ GL_m(𝒪)`.
* `Units.isSmoothCharacter_blockModulusChar`: the character is smooth.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5 and Lemma 1.5.1.
-/

public section

open MeasureTheory MeasureTheory.Measure Matrix ValuativeRel
open scoped NNReal

open TauCeti

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] {F : Type*} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {b : m → α}

namespace TauCeti

/-- **The conjugation modulus of the unipotent radical is the absolute value of the determinant of
the adjoint action**: over a nonarchimedean local field, a block upper triangular `p` scales Haar
measure on the block upper unitriangular group by `|det(Ad(p) | 𝔫)|` under conjugation. -/
theorem conjModulus_unitriangularSubgroup (p : blockTriangularGroup F b) :
    (unitriangularSubgroup b F).conjModulus
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b) p) =
      normalizedAbsoluteValue F (blockRadicalAdDet F b p : F) := by
  borelize ↥(unitriangularSubgroup b F)
  have h := mulEquivHaarChar_normalizerConj_unitriangularSubgroup p
  rw [← Subgroup.conjHaarChar_eq_mulEquivHaarChar, Subgroup.conjHaarChar_eq_conjModulus,
    distribHaarChar_eq_normalizedAbsoluteValue] at h
  exact_mod_cast h

/-- The conjugation modulus of the unipotent radical is `q ^ (-v(det(Ad(p) | 𝔫)))`, for `q` the
order of the residue field. -/
theorem conjModulus_unitriangularSubgroup_eq_zpow (p : blockTriangularGroup F b) :
    (unitriangularSubgroup b F).conjModulus
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b) p) =
      (Nat.card 𝓀[F] : ℚ≥0) ^ (-(normalizedValuation F (blockRadicalAdDet F b p)).toAdd) := by
  rw [conjModulus_unitriangularSubgroup, normalizedAbsoluteValue_coe]

/-- **The conjugation moduli of the unipotent radicals of two opposite parabolic subgroups** are
inverse to each other on block diagonal matrices. -/
theorem conjModulus_unitriangularSubgroup_toDual_mul {p : blockTriangularGroup F b}
    {p' : blockTriangularGroup F (OrderDual.toDual ∘ b)} (h : (p' : GL m F) = p) :
    (unitriangularSubgroup (OrderDual.toDual ∘ b) F).conjModulus (Subgroup.inclusion
        (blockTriangularGroup_le_normalizer_unitriangularSubgroup F (OrderDual.toDual ∘ b)) p') *
      (unitriangularSubgroup b F).conjModulus (Subgroup.inclusion
        (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b) p) = 1 := by
  rw [conjModulus_unitriangularSubgroup_eq_zpow, conjModulus_unitriangularSubgroup_eq_zpow,
    ← zpow_add₀ (by simpa using Nat.card_pos.ne'), ← neg_add, ← toAdd_mul, ← map_mul,
    blockRadicalAdDet_toDual_mul h, map_one, toAdd_one, neg_zero, zpow_zero]

section Borel

variable {m : Type*} [Fintype m] [LinearOrder m]

/-- **The conjugation modulus for the upper triangular subgroup** of `GL m F` is
`|∏_{i < j} p_i / p_j|`, in terms of the diagonal entries `p_i`. -/
theorem conjModulus_unitriangularSubgroup_id (p : upperTriangularGroup m F) :
    (unitriangularSubgroup (id : m → m) F).conjModulus
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
          (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p)) =
      normalizedAbsoluteValue F
        (borelModulusChar (MonoidHom.id Fˣ) (UpperTriangularGroup.diag p) : Fˣ) := by
  rw [conjModulus_unitriangularSubgroup, blockRadicalAdDet_id]

/-- Conjugation by an upper triangular matrix with diagonal entries `pᵢ` scales the Haar measures of
the group of upper unitriangular matrices by `|∏_{i < j} pᵢ / pⱼ|`. This is
`TauCeti.conjModulus_unitriangularSubgroup_id` for the group `TauCeti.upperUnitriangularGroup`. -/
theorem conjModulus_upperUnitriangularGroup (p : upperTriangularGroup m F) :
    (upperUnitriangularGroup m F).conjModulus
        (Subgroup.inclusion (UpperTriangularGroup.le_normalizer_upperUnitriangularGroup m F) p) =
      normalizedAbsoluteValue F
        (borelModulusChar (MonoidHom.id Fˣ) (UpperTriangularGroup.diag p) : Fˣ) := by
  -- Replace the group by the equal group `unitriangularSubgroup id F`.
  have key (H : Subgroup (GL m F)) [LocallyCompactSpace H]
      (hH : H = unitriangularSubgroup (id : m → m) F)
      (h : upperTriangularGroup m F ≤ Subgroup.normalizer (H : Set (GL m F))) :
      H.conjModulus (Subgroup.inclusion h p) = normalizedAbsoluteValue F
        (borelModulusChar (MonoidHom.id Fˣ) (UpperTriangularGroup.diag p) : Fˣ) := by
    subst hH
    rw [← conjModulus_unitriangularSubgroup_id]
    exact congrArg _ (Subtype.ext (by simp only [Subgroup.coe_inclusion]))
  exact key _ (upperUnitriangularGroup_eq_unitriangularSubgroup_id m F) _

/-- For the upper triangular subgroup of `GL₂(F)`, the conjugation modulus is `|a| / |d|` at a
matrix with diagonal entries `a` and `d`. In particular it is `q⁻¹` at `diag(ϖ, 1)` for a
uniformizer `ϖ`. -/
theorem conjModulus_unitriangularSubgroup_fin_two (p : upperTriangularGroup (Fin 2) F) :
    (unitriangularSubgroup (id : Fin 2 → Fin 2) F).conjModulus
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
          (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p)) =
      normalizedAbsoluteValue F ((p : GL (Fin 2) F).val 0 0) /
        normalizedAbsoluteValue F ((p : GL (Fin 2) F).val 1 1) := by
  have h : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun x ↦ x.1 < x.2) = {(0, 1)} := by
    decide
  rw [conjModulus_unitriangularSubgroup_id, borelModulusChar_apply, h, Finset.prod_singleton]
  simp [div_eq_mul_inv]

/-- For a diagonal matrix in `GL₂(F)` with diagonal entries `a` and `d`, seen as an element of the
Levi subgroup, the conjugation modulus is `|a| / |d|`. -/
theorem conjModulus_unitriangularSubgroup_fin_two_leviSubgroup
    (t : leviSubgroup (id : Fin 2 → Fin 2) F) :
    (unitriangularSubgroup (id : Fin 2 → Fin 2) F).conjModulus
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
          (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t)) =
      normalizedAbsoluteValue F ((t : GL (Fin 2) F).val 0 0) /
        normalizedAbsoluteValue F ((t : GL (Fin 2) F).val 1 1) := by
  -- The diagonal matrix `t`, seen as an upper triangular matrix.
  let t' : upperTriangularGroup (Fin 2) F := ⟨t,
    (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono (R := F)
      (strictMono_id (α := Fin 2))).le (leviSubgroup_le_blockTriangularGroup t.property)⟩
  have ht : Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t =
      Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) t' :=
    Subtype.ext <| by rw [Subgroup.coe_inclusion, Subgroup.coe_inclusion]
  rw [ht, conjModulus_unitriangularSubgroup_fin_two]

/-- Conjugation by the Weyl element inverts the modulus of conjugation on the upper unitriangular
matrices in `GL₂`: `mod_N(w t w⁻¹) = mod_N(t)⁻¹` for diagonal `t`. -/
theorem conjModulus_gl2WeylConj (t : leviSubgroup (id : Fin 2 → Fin 2) F) :
    (unitriangularSubgroup (id : Fin 2 → Fin 2) F).conjModulus
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
          (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup (gl2WeylConj F t))) =
      ((unitriangularSubgroup (id : Fin 2 → Fin 2) F).conjModulus
        (Subgroup.inclusion (blockTriangularGroup_le_normalizer_unitriangularSubgroup F id)
          (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup t)))⁻¹ := by
  rw [conjModulus_unitriangularSubgroup_fin_two_leviSubgroup,
    conjModulus_unitriangularSubgroup_fin_two_leviSubgroup, inv_div, gl2WeylConj_apply_zero_zero,
    gl2WeylConj_apply_one_one]

/-- The absolute value of `∏_{i < j} tᵢ / tⱼ` is `∏ᵢ |tᵢ| ^ (n - 1 - 2 i)`, with the indices `i`
running from `0` to `n - 1`. -/
theorem normalizedAbsoluteValue_borelModulusChar {n : ℕ} (t : Fin n → Fˣ) :
    normalizedAbsoluteValue F (borelModulusChar (MonoidHom.id Fˣ) t : Fˣ) =
      ∏ i, normalizedAbsoluteValue F (t i) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [borelModulusChar_eq_prod_zpow_fin, Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MonoidHom.id_apply, Units.val_zpow_eq_zpow_val, map_zpow₀]

end Borel

variable {A : Type*}

variable (F b) in
/-- **The modulus character of a standard parabolic subgroup `P` of `GL m F` with coefficients**,
for `F` a nonarchimedean local field with residue field of order `q`: for a unit `u` of `A`, it
sends `p` to `u ^ k` if conjugation by `p` scales Haar measure on the unipotent radical by `q ^ k`.
For `u = q` it is `δ_P`, and for a square root `u` of `q` it is `δ_P^{1/2}`. -/
noncomputable def blockModulusChar [Monoid A] (u : Aˣ) : blockTriangularGroup F b →* Aˣ :=
  (unitriangularSubgroup b F).modulusChar
    (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
    (one_lt_natCard_residueField (K := F) (R := ℕ))
    (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) u

/-- The character for `1` is trivial. -/
@[simp]
theorem blockModulusChar_one [Monoid A] : blockModulusChar F b (1 : Aˣ) = 1 :=
  Subgroup.modulusChar_one _ _ _

end TauCeti

namespace Units

section Monoid

variable [Monoid A]

/-- `blockModulusChar` is the modulus character `Subgroup.modulusChar` of the unipotent radical. -/
theorem blockModulusChar_def (u : Aˣ) :
    blockModulusChar F b u =
      (unitriangularSubgroup b F).modulusChar
        (blockTriangularGroup_le_normalizer_unitriangularSubgroup F b)
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun p ↦ ⟨_, conjModulus_unitriangularSubgroup_eq_zpow p⟩) u :=
  (rfl)

/-- The modulus character for `u` sends `p` to `u ^ (-v(det(Ad(p) | 𝔫)))`. -/
theorem blockModulusChar_apply (u : Aˣ) (p : blockTriangularGroup F b) :
    blockModulusChar F b u p = u ^ (-(normalizedValuation F (blockRadicalAdDet F b p)).toAdd) :=
  Subgroup.modulusChar_apply_of_conjModulus_eq _ _ _ u
    (conjModulus_unitriangularSubgroup_eq_zpow p)

/-- The modulus character is trivial on the unipotent radical, and more generally at every element
of the parabolic subgroup that is block upper unitriangular for some ranking `b'`. -/
theorem blockModulusChar_eq_one_of_mem_unitriangularSubgroup {β : Type*} [LinearOrder β]
    {b' : m → β} (u : Aˣ) {p : blockTriangularGroup F b}
    (hp : (p : GL m F) ∈ unitriangularSubgroup b' F) :
    blockModulusChar F b u p = 1 := by
  simp [blockModulusChar_apply, blockRadicalAdDet_eq_one_of_mem_unitriangularSubgroup p hp]

/-- For a constant ranking the parabolic subgroup is the whole group, and its modulus character is
trivial. -/
@[simp]
theorem blockModulusChar_const (c : α) (u : Aˣ) : blockModulusChar F (fun _ : m ↦ c) u = 1 := by
  ext1 p
  simp [blockModulusChar_apply]

/-- The modulus character of a standard parabolic subgroup `P`, and its square roots, are trivial on
`P ∩ GL_m(𝒪)`: the integral matrices in `P` with integral inverse. -/
theorem blockModulusChar_eq_one_of_mem_range_map (u : Aˣ) {p : blockTriangularGroup F b}
    (hp : (p : GL m F) ∈ (GeneralLinearGroup.map (n := m) (algebraMap 𝒪[F] F)).range) :
    blockModulusChar F b u p = 1 := by
  obtain ⟨p, hP⟩ := p
  obtain ⟨k, rfl⟩ := hp
  have hk := (comap_generalLinearGroupMap_blockTriangularGroup_of_injective b
    (FaithfulSMul.algebraMap_injective 𝒪[F] F)).le hP
  have hv : normalizedValuation F (blockRadicalAdDet F b ⟨_, hP⟩) = 1 := by
    rw [← (algebraMap 𝒪[F] F).map_blockRadicalAdDet (p := ⟨k, hk⟩) rfl,
      normalizedValuation_eq_one_iff]
    exact (Valuation.integer.integers (valuation F)).one_of_isUnit (Units.isUnit _)
  rw [blockModulusChar_apply, hv, toAdd_one, neg_zero, zpow_zero]

/-- The modulus character of the upper triangular subgroup of `GL_m(F)` for the unit `s` has the
value `s ^ (-∑_{i < j} (a_i - a_j))` at `ϖ ^ a`, for a uniformizer `ϖ`. -/
theorem blockModulusChar_id_diagGL {m : Type*} [Fintype m] [LinearOrder m] (s : Aˣ) {ϖ : Fˣ}
    (hϖ : normalizedValuation F ϖ = .ofAdd 1) (a : m → ℤ) :
    blockModulusChar F (id : m → m) s (Subgroup.inclusion leviSubgroup_le_blockTriangularGroup
        ⟨_, diagGL_mem_leviSubgroup id fun i ↦ ϖ ^ a i⟩) =
      s ^ (-∑ p : m × m with p.1 < p.2, (a p.1 - a p.2)) := by
  have h : Subgroup.inclusion leviSubgroup_le_blockTriangularGroup
      ⟨_, diagGL_mem_leviSubgroup id fun i ↦ ϖ ^ a i⟩ =
        Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id)
          (UpperTriangularGroup.diagonalHom fun i ↦ ϖ ^ a i) :=
    Subtype.ext (UpperTriangularGroup.coe_diagonalHom _).symm
  rw [h, blockModulusChar_apply, blockRadicalAdDet_id, UpperTriangularGroup.diag_diagonalHom,
    borelModulusChar_apply, map_prod, toAdd_prod]
  simp [normalizedValuation_zpow_of_eq_ofAdd_one hϖ, sub_eq_add_neg]

/-- **The modulus character of a standard parabolic subgroup is smooth**: its kernel is open. -/
theorem isSmoothCharacter_blockModulusChar (u : Aˣ) :
    IsSmoothCharacter (blockModulusChar F b u) :=
  Subgroup.isSmoothCharacter_modulusChar _ _ _ u

end Monoid

section CommMonoid

variable [CommMonoid A]

/-- The modulus character is multiplicative in the unit `u`. -/
@[simp]
theorem blockModulusChar_mul (u v : Aˣ) :
    blockModulusChar F b (u * v) = blockModulusChar F b u * blockModulusChar F b v :=
  Subgroup.modulusChar_mul _ _ _ u v

/-- The character for `u⁻¹` is the inverse of the character for `u`. For a square root `u` of `q`
this is `δ_P^{-1/2}`. -/
@[simp]
theorem blockModulusChar_inv (u : Aˣ) : blockModulusChar F b u⁻¹ = (blockModulusChar F b u)⁻¹ :=
  Subgroup.modulusChar_inv _ _ _ u

/-- The character for `u ^ n` is the `n`-th power of the character for `u`. -/
@[simp]
theorem blockModulusChar_pow (u : Aˣ) (n : ℕ) :
    blockModulusChar F b (u ^ n) = blockModulusChar F b u ^ n :=
  Subgroup.modulusChar_pow _ _ _ u n

/-- **The modulus character of the upper triangular subgroup** of `GL m F` for the unit `u` is
`borelModulusChar` of the unramified character `x ↦ u ^ (-v(x))` of `Fˣ`, at the diagonal entries:
`∏_{i < j} u ^ (v(p_j) - v(p_i))`. -/
theorem blockModulusChar_id {m : Type*} [Fintype m] [LinearOrder m] (u : Aˣ)
    (p : upperTriangularGroup m F) :
    blockModulusChar F (id : m → m) u
        (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p) =
      borelModulusChar ((zpowersHom Aˣ u⁻¹).comp (normalizedValuation F))
        (UpperTriangularGroup.diag p) := by
  have h (x : Fˣ) : u ^ (-(normalizedValuation F x).toAdd) =
      (zpowersHom Aˣ u⁻¹).comp (normalizedValuation F) x := by
    simp [zpowersHom_apply]
  rw [blockModulusChar_apply, blockRadicalAdDet_id, h, map_borelModulusChar, MonoidHom.comp_id]

end CommMonoid

end Units

/-- Changing coefficients along `f` replaces `u` by `f u`. -/
theorem MonoidHom.unitsMap_comp_blockModulusChar [Monoid A] {B : Type*} [Monoid B] (f : A →* B)
    (u : Aˣ) :
    (Units.map f).comp (blockModulusChar F b u) = blockModulusChar F b (Units.map f u) :=
  Subgroup.unitsMap_comp_modulusChar _ _ _ f u

namespace TauCeti

/-- **The square root of the modulus character of a standard parabolic subgroup.** If `r` is a
square root of `u`, the character for `r` is a square root of the character for `u`. For `u = q`
this is `(δ_P^{1/2})² = δ_P`. -/
theorem sq_blockModulusChar_of_sq_eq [CommMonoid A] {r u : Aˣ} (hr : r ^ 2 = u) :
    blockModulusChar F b r ^ 2 = blockModulusChar F b u := by
  rw [← Units.blockModulusChar_pow, hr]

/-- Over a division semiring, the modulus character for `u = q` is `|det(Ad(p) | 𝔫)|`. -/
theorem val_blockModulusChar_eq_normalizedAbsoluteValue {K : Type*} [DivisionSemiring K]
    {u : Kˣ} (hu : (u : K) = Nat.card 𝓀[F]) (p : blockTriangularGroup F b) :
    (blockModulusChar F b u p : K) =
      (normalizedAbsoluteValue F (blockRadicalAdDet F b p : F) : K) :=
  (Subgroup.val_modulusChar_eq_conjModulus _ _ _ hu p).trans <|
    congrArg _ (conjModulus_unitriangularSubgroup p)

end TauCeti
