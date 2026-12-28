/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import TauCeti.GroupTheory.DoubleCoset.Orbits
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# The arithmetic subgroups attached to a level

Let `R` be a Dedekind domain with fraction field `K` and let `G = Spec H` be an affine group over
`K`. A level is a subgroup `U` of the finite adelic points `G(𝔸_{K,f})`, typically compact and
open. For `x ∈ G(𝔸_{K,f})` the rational points whose diagonal image lies in the conjugate
`x U x⁻¹` form the subgroup

`Γ_{x,U} = G(K) ∩ x U x⁻¹ = TauCeti.AdelicPoints.levelArithmetic x U`

of `G(K)`. These are the arithmetic groups of the level: the part of the level quotient
`G(K)\G(𝔸_K)/K_∞U` lying over the double coset `G(K) x U` is `Γ_{x,U}\G(K_∞)/K_∞`. For `GL₂`
over `ℚ`, the integral level `GL₂(ℤ̂)` and `x = 1` the group is `GL₂(ℤ)`.

The group `Γ_{x,U}` only depends on the double coset `G(K) x U`, up to conjugation in `G(K)`:
right multiplication of `x` by `u ∈ U` does not change it
(`TauCeti.AdelicPoints.levelArithmetic_mul_of_mem`), and left multiplication by the diagonal
image of `γ ∈ G(K)` conjugates it by `γ`
(`TauCeti.AdelicPoints.levelArithmetic_finiteDiagonal_mul`). So
`levelArithmetic (γ x u) U = γ (levelArithmetic x U) γ⁻¹`. Conjugating the level instead moves
`x` (`TauCeti.AdelicPoints.levelArithmetic_map_conj`).

For compact open levels the groups are all commensurable: if `U'` is open and `U` is compact then
`Γ_{x,U'} ∩ Γ_{x,U}` has finite index in `Γ_{x,U}`, because `x U' x⁻¹` has finite index in the
compact group `x U x⁻¹`; and for two compact open levels `U, U'` and any `x, x'` the groups
`Γ_{x,U}` and `Γ_{x',U'}` are commensurable. Both are preimages under the rational diagonal of
facts about compact open subgroups of `G(𝔸_{K,f})`.

## Main declarations

* `TauCeti.AdelicPoints.levelArithmetic`: the group `Γ_{x,U} = G(K) ∩ x U x⁻¹`.
* `TauCeti.AdelicPoints.mem_levelArithmetic_iff`: `γ ∈ Γ_{x,U}` exactly when `x⁻¹ γ x ∈ U`.
* `TauCeti.AdelicPoints.levelArithmetic_mul_of_mem`,
  `TauCeti.AdelicPoints.levelArithmetic_finiteDiagonal_mul`: dependence on the double coset.
* `TauCeti.AdelicPoints.levelArithmetic_map_conj`: conjugating the level.
* `TauCeti.AdelicPoints.levelArithmetic_top`, `TauCeti.AdelicPoints.levelArithmetic_bot`: the
  whole level gives all rational points; the trivial level gives only the identity.
* `TauCeti.AdelicPoints.relIndex_levelArithmetic_ne_zero`: an open level cuts out a subgroup of
  finite index in the group of a compact level.
* `TauCeti.AdelicPoints.commensurable_levelArithmetic`: the groups of two compact open levels are
  commensurable.
* The rational points act on `G(𝔸_{K,f})` and on `G(𝔸_{K,f}) ⧸ U` by left multiplication through
  the diagonal. The stabilizer of the coset `x U` is `Γ_{x,U}`
  (`TauCeti.AdelicPoints.stabilizer_mk`), and the orbits are the double cosets
  `G(K)\G(𝔸_{K,f})/U` (`TauCeti.AdelicPoints.doubleCosetEquivOrbitRelQuotient`).
  For a subgroup `Γ` of `G(K)` the orbits are the double cosets `Γ\G(𝔸_{K,f})/U`
  (`TauCeti.AdelicPoints.doubleCosetSubgroupEquivOrbitRelQuotient`).

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §4, p. 42 and
  Lemma 5.13, p. 57.
-/

public section

open IsDedekindDomain

open scoped Pointwise

namespace TauCeti.AdelicPoints

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]

/-- The arithmetic subgroup `Γ_{x,U} = G(K) ∩ x U x⁻¹` attached to a level `U ≤ G(𝔸_{K,f})` and a
finite adelic point `x`: the rational points whose diagonal image in `G(𝔸_{K,f})` lies in the
conjugate `x U x⁻¹`. -/
noncomputable def levelArithmetic (x : FiniteAdelicPoints R K H)
    (U : Subgroup (FiniteAdelicPoints R K H)) : Subgroup (WithConv (H →ₐ[K] K)) :=
  (U.map (MulAut.conj x : FiniteAdelicPoints R K H →* FiniteAdelicPoints R K H)).comap
    (finiteDiagonal R K H)

/-- A rational point `γ` lies in `Γ_{x,U}` exactly when `x⁻¹ γ x ∈ U`. -/
@[simp]
theorem mem_levelArithmetic_iff {x : FiniteAdelicPoints R K H}
    {U : Subgroup (FiniteAdelicPoints R K H)} {γ : WithConv (H →ₐ[K] K)} :
    γ ∈ levelArithmetic x U ↔ x⁻¹ * finiteDiagonal R K H γ * x ∈ U := by
  simp [levelArithmetic, Subgroup.map_equiv_eq_comap_symm]

/-- At `x = 1`, `Γ_{1,U}` is the preimage of `U` under the rational diagonal. -/
theorem levelArithmetic_one (U : Subgroup (FiniteAdelicPoints R K H)) :
    levelArithmetic 1 U = U.comap (finiteDiagonal R K H) := by
  ext γ
  simp

/-- The whole group as level gives all rational points. -/
@[simp]
theorem levelArithmetic_top (x : FiniteAdelicPoints R K H) : levelArithmetic x ⊤ = ⊤ := by
  ext γ
  simp

/-- When `R` is not a field, the trivial level gives only the identity: `G(K)` embeds in
`G(𝔸_{K,f})`. -/
theorem levelArithmetic_bot (hR : ¬IsField R) (x : FiniteAdelicPoints R K H) :
    levelArithmetic x ⊥ = ⊥ := by
  ext γ
  simp [mul_assoc, inv_mul_eq_one, map_eq_one_iff _ (finiteDiagonal_injective hR)]

/-- `Γ_{x,U}` is monotone in the level `U`. -/
@[gcongr]
theorem levelArithmetic_mono (x : FiniteAdelicPoints R K H)
    {U U' : Subgroup (FiniteAdelicPoints R K H)} (h : U' ≤ U) :
    levelArithmetic x U' ≤ levelArithmetic x U :=
  Subgroup.comap_mono (Subgroup.map_mono h)

/-- **Right translation by the level.** `Γ_{xu,U} = Γ_{x,U}` for `u ∈ U`. -/
theorem levelArithmetic_mul_of_mem (x : FiniteAdelicPoints R K H)
    {U : Subgroup (FiniteAdelicPoints R K H)} {u : FiniteAdelicPoints R K H} (hu : u ∈ U) :
    levelArithmetic (x * u) U = levelArithmetic x U := by
  ext γ
  rw [mem_levelArithmetic_iff, mem_levelArithmetic_iff, mul_inv_rev,
    show u⁻¹ * x⁻¹ * finiteDiagonal R K H γ * (x * u) =
      u⁻¹ * (x⁻¹ * finiteDiagonal R K H γ * x) * u by group,
    Subgroup.mul_mem_cancel_right U hu, Subgroup.mul_mem_cancel_left U (inv_mem hu)]

/-- **Left translation by a rational point.** `Γ_{γx,U} = γ Γ_{x,U} γ⁻¹` for `γ ∈ G(K)`, acting
through its diagonal image. Together with `TauCeti.AdelicPoints.levelArithmetic_mul_of_mem`,
`Γ_{γxu,U} = γ Γ_{x,U} γ⁻¹` for `u ∈ U`. -/
theorem levelArithmetic_finiteDiagonal_mul (γ : WithConv (H →ₐ[K] K))
    (x : FiniteAdelicPoints R K H) (U : Subgroup (FiniteAdelicPoints R K H)) :
    levelArithmetic (finiteDiagonal R K H γ * x) U =
      (levelArithmetic x U).map
        (MulAut.conj γ : WithConv (H →ₐ[K] K) →* WithConv (H →ₐ[K] K)) := by
  ext δ
  simp [Subgroup.map_equiv_eq_comap_symm, mul_assoc]

/-- **Conjugating the level.** `Γ_{x, yUy⁻¹} = Γ_{xy,U}`. -/
@[simp]
theorem levelArithmetic_map_conj (x y : FiniteAdelicPoints R K H)
    (U : Subgroup (FiniteAdelicPoints R K H)) :
    levelArithmetic x
        (U.map (MulAut.conj y : FiniteAdelicPoints R K H →* FiniteAdelicPoints R K H)) =
      levelArithmetic (x * y) U := by
  ext γ
  simp [Subgroup.map_equiv_eq_comap_symm, mul_assoc]

/-- **Finite index between levels.** If `U'` is open and `U` is compact, then `Γ_{x,U'}` meets
`Γ_{x,U}` in a subgroup of finite index in `Γ_{x,U}`. No containment `U' ≤ U` is assumed. -/
theorem relIndex_levelArithmetic_ne_zero (x : FiniteAdelicPoints R K H)
    {U U' : Subgroup (FiniteAdelicPoints R K H)}
    (hU' : IsOpen (U' : Set (FiniteAdelicPoints R K H)))
    (hU : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    (levelArithmetic x U').relIndex (levelArithmetic x U) ≠ 0 := by
  -- The conjugate `x U x⁻¹` is compact, as the pointwise conjugate `MulAut.conj x • U`.
  exact Subgroup.relIndex_comap_ne_zero _ <| Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact
    ((Subgroup.isOpen_map_conj_iff x).mpr hU')
    (TauCeti.map_conj_eq_conj_smul x U ▸ Subgroup.isCompact_conj_smul x hU)

/-- **Commensurability of arithmetic groups of levels.** For compact open levels `U, U'` and any
finite adelic points `x, x'`, the groups `Γ_{x,U}` and `Γ_{x',U'}` are commensurable. -/
theorem commensurable_levelArithmetic (x x' : FiniteAdelicPoints R K H)
    {U U' : Subgroup (FiniteAdelicPoints R K H)}
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hU'c : IsCompact (U' : Set (FiniteAdelicPoints R K H)))
    (hU'o : IsOpen (U' : Set (FiniteAdelicPoints R K H))) :
    (levelArithmetic x U).Commensurable (levelArithmetic x' U') := by
  -- The conjugates `x U x⁻¹` and `x' U' x'⁻¹` are compact open, hence commensurable. They are
  -- compact as the pointwise conjugates `MulAut.conj y • V`.
  exact (Subgroup.Commensurable.of_isCompact_of_isOpen
    (TauCeti.map_conj_eq_conj_smul x U ▸ Subgroup.isCompact_conj_smul x hUc)
    ((Subgroup.isOpen_map_conj_iff x).mpr hUo)
    (TauCeti.map_conj_eq_conj_smul x' U' ▸ Subgroup.isCompact_conj_smul x' hU'c)
    ((Subgroup.isOpen_map_conj_iff x').mpr hU'o)).comap _

/-! ### The rational action on the finite adelic points -/

/-- The rational points `G(K)` act on the finite adelic points `G(𝔸_{K,f})` by left multiplication
through the rational diagonal. -/
noncomputable instance : MulAction (WithConv (H →ₐ[K] K)) (FiniteAdelicPoints R K H) :=
  MulAction.compHom _ (finiteDiagonal R K H)

/-- A rational point acts by multiplication with its diagonal image. -/
theorem rational_smul_def (γ : WithConv (H →ₐ[K] K)) (x : FiniteAdelicPoints R K H) :
    γ • x = finiteDiagonal R K H γ * x :=
  (rfl)

/-- The action of the rational points descends to the level quotient `G(𝔸_{K,f}) ⧸ U`. -/
instance (U : Subgroup (FiniteAdelicPoints R K H)) :
    MulAction.QuotientAction (WithConv (H →ₐ[K] K)) U :=
  ⟨fun γ a a' h ↦ by simpa [rational_smul_def, mul_assoc] using h⟩

/-- On the level quotient a rational point sends the coset `x U` to `γ x U`. -/
theorem rational_smul_mk (U : Subgroup (FiniteAdelicPoints R K H)) (γ : WithConv (H →ₐ[K] K))
    (x : FiniteAdelicPoints R K H) :
    γ • (x : FiniteAdelicPoints R K H ⧸ U) =
      ((finiteDiagonal R K H γ * x : FiniteAdelicPoints R K H) : FiniteAdelicPoints R K H ⧸ U) :=
  (rfl)

/-- For `k ∈ U`, the coset of `γ x k` is the translate by the rational point `γ` of the coset
`x U`. -/
theorem mk_rational_smul_mul_of_mem {U : Subgroup (FiniteAdelicPoints R K H)}
    (γ : WithConv (H →ₐ[K] K)) (x : FiniteAdelicPoints R K H) {k : FiniteAdelicPoints R K H}
    (hk : k ∈ U) :
    ((γ • x * k : FiniteAdelicPoints R K H) : FiniteAdelicPoints R K H ⧸ U) =
      γ • (x : FiniteAdelicPoints R K H ⧸ U) := by
  rw [QuotientGroup.mk_mul_of_mem _ hk, rational_smul_mk, rational_smul_def]

/-- For `U' ≤ U`, the projection `G(𝔸_{K,f}) ⧸ U' → G(𝔸_{K,f}) ⧸ U` of level quotients is
equivariant for the rational points. -/
theorem quotientMapOfLE_rational_smul {U U' : Subgroup (FiniteAdelicPoints R K H)} (h : U' ≤ U)
    (γ : WithConv (H →ₐ[K] K)) (x : FiniteAdelicPoints R K H ⧸ U') :
    Subgroup.quotientMapOfLE h (γ • x) = γ • Subgroup.quotientMapOfLE h x := by
  induction x using QuotientGroup.induction_on
  simp only [rational_smul_mk, Subgroup.quotientMapOfLE_apply_mk]

instance : ContinuousConstSMul (WithConv (H →ₐ[K] K)) (FiniteAdelicPoints R K H) :=
  ⟨fun γ ↦ continuous_const_mul (finiteDiagonal R K H γ)⟩

instance (U : Subgroup (FiniteAdelicPoints R K H)) :
    ContinuousConstSMul (WithConv (H →ₐ[K] K)) (FiniteAdelicPoints R K H ⧸ U) :=
  ⟨fun γ ↦ continuous_const_smul (finiteDiagonal R K H γ)⟩

/-- **The arithmetic groups are the stabilizers of the level quotient**: the rational points fixing
the coset `x U` form `Γ_{x,U}`. -/
@[simp]
theorem stabilizer_mk (x : FiniteAdelicPoints R K H) (U : Subgroup (FiniteAdelicPoints R K H)) :
    MulAction.stabilizer (WithConv (H →ₐ[K] K)) (x : FiniteAdelicPoints R K H ⧸ U) =
      levelArithmetic x U := by
  rw [stabilizer_quotientGroup_mk_eq_comap (finiteDiagonal R K H) (rational_smul_mk U),
    levelArithmetic, map_conj_eq_conj_smul]

variable (U : Subgroup (FiniteAdelicPoints R K H))

/-- The orbits of `G(K)` on the level quotient `G(𝔸_{K,f}) ⧸ U` are the double cosets
`G(K)\G(𝔸_{K,f})/U`. -/
noncomputable def doubleCosetEquivOrbitRelQuotient :
    DoubleCoset.Quotient ((finiteDiagonal R K H).range : Set (FiniteAdelicPoints R K H)) U ≃
      MulAction.orbitRel.Quotient (WithConv (H →ₐ[K] K)) (FiniteAdelicPoints R K H ⧸ U) :=
  doubleCosetRangeEquivOrbitRelQuotient (finiteDiagonal R K H) (rational_smul_mk U)

/-- The double coset of `x` corresponds to the orbit of the coset `x U`. (Not a simp lemma: simp
rewrites the coercion of the range of the diagonal in the type of double cosets.) -/
theorem doubleCosetEquivOrbitRelQuotient_mk (x : FiniteAdelicPoints R K H) :
    doubleCosetEquivOrbitRelQuotient U (DoubleCoset.mk (finiteDiagonal R K H).range U x) =
      Quotient.mk'' (x : FiniteAdelicPoints R K H ⧸ U) :=
  doubleCosetRangeEquivOrbitRelQuotient_mk _ (rational_smul_mk U) x

/-- The orbit of the coset `x U` corresponds to the double coset of `x`. (Not a simp lemma, for the
same reason as `TauCeti.AdelicPoints.doubleCosetEquivOrbitRelQuotient_mk`.) -/
theorem doubleCosetEquivOrbitRelQuotient_symm_mk (x : FiniteAdelicPoints R K H) :
    (doubleCosetEquivOrbitRelQuotient U).symm
        (Quotient.mk'' (x : FiniteAdelicPoints R K H ⧸ U)) =
      DoubleCoset.mk (finiteDiagonal R K H).range U x :=
  doubleCosetRangeEquivOrbitRelQuotient_symm_mk _ (rational_smul_mk U) x

/-- For a subgroup `Γ` of `G(K)`, the orbits of `Γ` on the level quotient `G(𝔸_{K,f}) ⧸ U` are the
double cosets `Γ\G(𝔸_{K,f})/U`. -/
noncomputable def doubleCosetSubgroupEquivOrbitRelQuotient (Γ : Subgroup (WithConv (H →ₐ[K] K))) :
    DoubleCoset.Quotient
        (((finiteDiagonal R K H).domRestrict Γ).range : Set (FiniteAdelicPoints R K H)) U ≃
      MulAction.orbitRel.Quotient Γ (FiniteAdelicPoints R K H ⧸ U) :=
  doubleCosetRangeEquivOrbitRelQuotient ((finiteDiagonal R K H).domRestrict Γ) fun γ x ↦ by
    rw [Subgroup.smul_def, rational_smul_mk, MonoidHom.domRestrict_apply]

/-- The double coset `Γ x U` corresponds to the `Γ`-orbit of the coset `x U`. (Not a simp lemma, for
the same reason as `TauCeti.AdelicPoints.doubleCosetEquivOrbitRelQuotient_mk`.) -/
theorem doubleCosetSubgroupEquivOrbitRelQuotient_mk (Γ : Subgroup (WithConv (H →ₐ[K] K)))
    (x : FiniteAdelicPoints R K H) :
    doubleCosetSubgroupEquivOrbitRelQuotient U Γ
        (DoubleCoset.mk ((finiteDiagonal R K H).domRestrict Γ).range U x) =
      Quotient.mk'' (x : FiniteAdelicPoints R K H ⧸ U) :=
  doubleCosetRangeEquivOrbitRelQuotient_mk _ _ x

/-- The `Γ`-orbit of the coset `x U` corresponds to the double coset `Γ x U`. (Not a simp lemma, for
the same reason as `TauCeti.AdelicPoints.doubleCosetEquivOrbitRelQuotient_mk`.) -/
theorem doubleCosetSubgroupEquivOrbitRelQuotient_symm_mk (Γ : Subgroup (WithConv (H →ₐ[K] K)))
    (x : FiniteAdelicPoints R K H) :
    (doubleCosetSubgroupEquivOrbitRelQuotient U Γ).symm
        (Quotient.mk'' (x : FiniteAdelicPoints R K H ⧸ U)) =
      DoubleCoset.mk ((finiteDiagonal R K H).domRestrict Γ).range U x :=
  doubleCosetRangeEquivOrbitRelQuotient_symm_mk _ _ x

end TauCeti.AdelicPoints
