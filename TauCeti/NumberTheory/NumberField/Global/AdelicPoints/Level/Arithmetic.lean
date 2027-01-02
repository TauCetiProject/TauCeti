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
import TauCeti.Algebra.GroupAction.DiagonalOrbits
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Maps.OpenQuotient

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
* `TauCeti.AdelicPoints.mapDomain_mem_levelArithmetic`: a homomorphism `G' → G` carries `Γ_{x,U}`
  into the arithmetic group of the images of `x` and `U`.
* `TauCeti.AdelicPoints.levelArithmetic_top`, `TauCeti.AdelicPoints.levelArithmetic_bot`: the
  whole level gives all rational points; the trivial level gives only the identity.
* `TauCeti.AdelicPoints.relIndex_levelArithmetic_ne_zero`: an open level cuts out a subgroup of
  finite index in the group of a compact level.
* `TauCeti.AdelicPoints.commensurable_levelArithmetic`: the groups of two compact open levels are
  commensurable.
* The rational points act on `G(𝔸_{K,f})` and on `G(𝔸_{K,f}) ⧸ U` by left multiplication through
  the diagonal. The stabilizer of the coset `x U` is `Γ_{x,U}`
  (`TauCeti.AdelicPoints.stabilizer_mk`), and the stabilizer of a point `(e, x U)` of
  `E × G(𝔸_{K,f}) ⧸ U`, for a set `E` with an action of `G(K)`, is the stabilizer of `e` in
  `Γ_{x,U}` (`TauCeti.AdelicPoints.stabilizer_prodMk_mk`). The orbits are the double cosets
  `G(K)\G(𝔸_{K,f})/U` (`TauCeti.AdelicPoints.doubleCosetEquivOrbitRelQuotient`).
  For a subgroup `Γ` of `G(K)` the orbits are the double cosets `Γ\G(𝔸_{K,f})/U`
  (`TauCeti.AdelicPoints.doubleCosetSubgroupEquivOrbitRelQuotient`).
* The rational points also act on `G(K_∞)` and on `G(K_∞) ⧸ K_∞`, for a subgroup `K_∞` of
  `G(K_∞)`, by left multiplication through the diagonal
  (`TauCeti.AdelicPoints.rational_smul_infinitePoints_def`,
  `TauCeti.AdelicPoints.rational_smul_infinitePoints_mk`). This action commutes with right
  multiplication by `G(K_∞)`.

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

/-- **Functoriality in the group.** The homomorphism of affine groups `G' → G` with comorphism
`φ : H → H'` carries the arithmetic group `Γ_{x,U}` of `G'` into the arithmetic group of the images
of `x` and `U` in `G`. -/
theorem mapDomain_mem_levelArithmetic {H' : Type*} [Semiring H'] [HopfAlgebra K H']
    (φ : H →ₐc[K] H') {x : FiniteAdelicPoints R K H'} {U : Subgroup (FiniteAdelicPoints R K H')}
    {γ : WithConv (H' →ₐ[K] K)} (hγ : γ ∈ levelArithmetic x U) :
    BialgHom.mapDomain φ γ ∈
      levelArithmetic (BialgHom.mapDomain φ x)
        (U.map (BialgHom.mapDomain φ : FiniteAdelicPoints R K H' →* FiniteAdelicPoints R K H)) := by
  rw [mem_levelArithmetic_iff] at hγ ⊢
  exact ⟨_, hγ, by rw [map_mul, map_mul, map_inv, mapDomain_finiteDiagonal]⟩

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

/-- The action of the rational points descends to the coset space `G(𝔸_{K,f}) ⧸ U`. -/
instance (U : Subgroup (FiniteAdelicPoints R K H)) :
    MulAction.QuotientAction (WithConv (H →ₐ[K] K)) U :=
  ⟨fun γ a a' h ↦ by simpa [rational_smul_def, mul_assoc] using h⟩

/-- On the coset space `G(𝔸_{K,f}) ⧸ U` a rational point sends the coset `x U` to `γ x U`. -/
theorem rational_smul_mk (U : Subgroup (FiniteAdelicPoints R K H)) (γ : WithConv (H →ₐ[K] K))
    (x : FiniteAdelicPoints R K H) :
    γ • (x : FiniteAdelicPoints R K H ⧸ U) =
      ((finiteDiagonal R K H γ * x : FiniteAdelicPoints R K H) : FiniteAdelicPoints R K H ⧸ U) :=
  (rfl)

instance : ContinuousConstSMul (WithConv (H →ₐ[K] K)) (FiniteAdelicPoints R K H) :=
  ⟨fun γ ↦ continuous_const_mul (finiteDiagonal R K H γ)⟩

instance (U : Subgroup (FiniteAdelicPoints R K H)) :
    ContinuousConstSMul (WithConv (H →ₐ[K] K)) (FiniteAdelicPoints R K H ⧸ U) :=
  ⟨fun γ ↦ continuous_const_smul (finiteDiagonal R K H γ)⟩

/-- **The arithmetic groups are the stabilizers of the coset space `G(𝔸_{K,f}) ⧸ U`**: the
rational points fixing the coset `x U` form `Γ_{x,U}`. -/
@[simp]
theorem stabilizer_mk (x : FiniteAdelicPoints R K H) (U : Subgroup (FiniteAdelicPoints R K H)) :
    MulAction.stabilizer (WithConv (H →ₐ[K] K)) (x : FiniteAdelicPoints R K H ⧸ U) =
      levelArithmetic x U := by
  rw [stabilizer_quotientGroup_mk_eq_comap (finiteDiagonal R K H) (rational_smul_mk U),
    levelArithmetic, map_conj_eq_conj_smul]

section Stabilizer

variable {E : Type*} [MulAction (WithConv (H →ₐ[K] K)) E]

/-- Let `G(K)` act on `E`. The stabilizer of `(e, x U)` for the diagonal action of `G(K)` on
`E × G(𝔸_{K,f})/U` consists of the elements of `Γ_{x,U}` that fix `e`. -/
@[simp]
theorem stabilizer_prodMk_mk (e : E) (x : FiniteAdelicPoints R K H)
    (U : Subgroup (FiniteAdelicPoints R K H)) :
    MulAction.stabilizer (WithConv (H →ₐ[K] K)) (e, (x : FiniteAdelicPoints R K H ⧸ U)) =
      levelArithmetic x U ⊓ MulAction.stabilizer (WithConv (H →ₐ[K] K)) e := by
  rw [TauCeti.MulAction.stabilizer_prod, stabilizer_mk, inf_comm]

/-- The stabilizer of `e` in `Γ_{x,U}`, as a subgroup of `G(K)`, is the stabilizer of `(e, x U)` for
the diagonal action of `G(K)` on `E × G(𝔸_{K,f})/U`. -/
theorem map_subtype_stabilizer_levelArithmetic (e : E) (x : FiniteAdelicPoints R K H)
    (U : Subgroup (FiniteAdelicPoints R K H)) :
    (MulAction.stabilizer (levelArithmetic x U) e).map (levelArithmetic x U).subtype =
      MulAction.stabilizer (WithConv (H →ₐ[K] K)) (e, (x : FiniteAdelicPoints R K H ⧸ U)) := by
  rw [stabilizer_prodMk_mk, ← MulAction.stabilizer_subgroupOf, Subgroup.subgroupOf_map_subtype,
    inf_comm]

/-- If `G(K)` acts on `E` through the diagonal `G(K) → G(K_∞)` and an action of `G(K_∞)`, the
stabilizer of `(e, x U)` consists of the elements of `Γ_{x,U}` whose image in `G(K_∞)` fixes `e`. -/
theorem stabilizer_prodMk_mk_of_infiniteDiagonal [MulAction (InfinitePoints K H) E]
    (h : ∀ (γ : WithConv (H →ₐ[K] K)) (e : E), γ • e = infiniteDiagonal K H γ • e) (e : E)
    (x : FiniteAdelicPoints R K H) (U : Subgroup (FiniteAdelicPoints R K H)) :
    MulAction.stabilizer (WithConv (H →ₐ[K] K)) (e, (x : FiniteAdelicPoints R K H ⧸ U)) =
      levelArithmetic x U ⊓
        (MulAction.stabilizer (InfinitePoints K H) e).comap (infiniteDiagonal K H) := by
  rw [stabilizer_prodMk_mk]
  congr 1
  ext γ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, h]

end Stabilizer

variable (U : Subgroup (FiniteAdelicPoints R K H))

/-- The orbits of `G(K)` on the coset space `G(𝔸_{K,f}) ⧸ U` are the double cosets
`G(K)\G(𝔸_{K,f})/U`. -/
noncomputable def doubleCosetEquivOrbitRelQuotient :
    ClassSet U ≃
      MulAction.orbitRel.Quotient (WithConv (H →ₐ[K] K)) (FiniteAdelicPoints R K H ⧸ U) :=
  doubleCosetRangeEquivOrbitRelQuotient (finiteDiagonal R K H) (rational_smul_mk U)

/-- The double coset of `x` corresponds to the orbit of the coset `x U`. -/
@[simp]
theorem doubleCosetEquivOrbitRelQuotient_mk (x : FiniteAdelicPoints R K H) :
    doubleCosetEquivOrbitRelQuotient U (DoubleCoset.mk (finiteDiagonal R K H).range U x) =
      Quotient.mk'' (x : FiniteAdelicPoints R K H ⧸ U) :=
  doubleCosetRangeEquivOrbitRelQuotient_mk _ (rational_smul_mk U) x

/-- The orbit of the coset `x U` corresponds to the double coset of `x`. -/
@[simp]
theorem doubleCosetEquivOrbitRelQuotient_symm_mk (x : FiniteAdelicPoints R K H) :
    (doubleCosetEquivOrbitRelQuotient U).symm
        (Quotient.mk'' (x : FiniteAdelicPoints R K H ⧸ U)) =
      DoubleCoset.mk (finiteDiagonal R K H).range U x :=
  doubleCosetRangeEquivOrbitRelQuotient_symm_mk _ (rational_smul_mk U) x

variable {U} in
/-- For open `U`, the orbit space of `G(K)` on `G(𝔸_{K,f})/U` is discrete. -/
theorem discreteTopology_orbitRelQuotient (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    DiscreteTopology
      (MulAction.orbitRel.Quotient (WithConv (H →ₐ[K] K)) (FiniteAdelicPoints R K H ⧸ U)) :=
  have := QuotientGroup.discreteTopology hU
  isQuotientMap_quotient_mk'.discreteTopology

/-- For a subgroup `Γ` of `G(K)`, the orbits of `Γ` on the level quotient `G(𝔸_{K,f}) ⧸ U` are the
double cosets `Γ\G(𝔸_{K,f})/U`. -/
noncomputable def doubleCosetSubgroupEquivOrbitRelQuotient (Γ : Subgroup (WithConv (H →ₐ[K] K))) :
    DoubleCoset.Quotient
        (((finiteDiagonal R K H).domRestrict Γ).range : Set (FiniteAdelicPoints R K H)) U ≃
      MulAction.orbitRel.Quotient Γ (FiniteAdelicPoints R K H ⧸ U) :=
  doubleCosetRangeEquivOrbitRelQuotient ((finiteDiagonal R K H).domRestrict Γ) fun γ x ↦ by
    rw [Subgroup.smul_def, rational_smul_mk, MonoidHom.domRestrict_apply]

/-- The double coset `Γ x U` corresponds to the `Γ`-orbit of the coset `x U`. (Not a simp lemma:
`MonoidHom.coe_range` rewrites the range in the type of the double cosets on the left side.) -/
theorem doubleCosetSubgroupEquivOrbitRelQuotient_mk (Γ : Subgroup (WithConv (H →ₐ[K] K)))
    (x : FiniteAdelicPoints R K H) :
    doubleCosetSubgroupEquivOrbitRelQuotient U Γ
        (DoubleCoset.mk ((finiteDiagonal R K H).domRestrict Γ).range U x) =
      Quotient.mk'' (x : FiniteAdelicPoints R K H ⧸ U) :=
  doubleCosetRangeEquivOrbitRelQuotient_mk _ _ x

/-- The `Γ`-orbit of the coset `x U` corresponds to the double coset `Γ x U`. (Not a simp lemma, for
the same reason as `TauCeti.AdelicPoints.doubleCosetSubgroupEquivOrbitRelQuotient_mk`.) -/
theorem doubleCosetSubgroupEquivOrbitRelQuotient_symm_mk (Γ : Subgroup (WithConv (H →ₐ[K] K)))
    (x : FiniteAdelicPoints R K H) :
    (doubleCosetSubgroupEquivOrbitRelQuotient U Γ).symm
        (Quotient.mk'' (x : FiniteAdelicPoints R K H ⧸ U)) =
      DoubleCoset.mk ((finiteDiagonal R K H).domRestrict Γ).range U x :=
  doubleCosetRangeEquivOrbitRelQuotient_symm_mk _ _ x

/-! ### The rational action on the infinite points -/

section InfinitePoints

variable {K H : Type*} [Field K] [Semiring H] [HopfAlgebra K H]

/-- The rational points `G(K)` act on the infinite points `G(K_∞)` by left multiplication through
the rational diagonal. -/
noncomputable instance : MulAction (WithConv (H →ₐ[K] K)) (InfinitePoints K H) :=
  MulAction.compHom _ (infiniteDiagonal K H)

/-- A rational point acts on `G(K_∞)` by multiplication with its diagonal image. -/
theorem rational_smul_infinitePoints_def (γ : WithConv (H →ₐ[K] K)) (g : InfinitePoints K H) :
    γ • g = infiniteDiagonal K H γ * g :=
  (rfl)

/-- The action of the rational points descends to the coset space `G(K_∞) ⧸ K_∞`. -/
instance (Kinf : Subgroup (InfinitePoints K H)) :
    MulAction.QuotientAction (WithConv (H →ₐ[K] K)) Kinf :=
  ⟨fun γ a a' h ↦ by simpa [rational_smul_infinitePoints_def, mul_assoc] using h⟩

/-- On the coset space `G(K_∞) ⧸ K_∞` a rational point sends the coset `g K_∞` to `γ g K_∞`. -/
theorem rational_smul_infinitePoints_mk (Kinf : Subgroup (InfinitePoints K H))
    (γ : WithConv (H →ₐ[K] K)) (g : InfinitePoints K H) :
    γ • (g : InfinitePoints K H ⧸ Kinf) =
      ((infiniteDiagonal K H γ * g : InfinitePoints K H) : InfinitePoints K H ⧸ Kinf) := by
  rw [MulAction.Quotient.smul_mk, rational_smul_infinitePoints_def]

instance : ContinuousConstSMul (WithConv (H →ₐ[K] K)) (InfinitePoints K H) :=
  ⟨fun γ ↦ by
    simpa only [rational_smul_infinitePoints_def] using
      continuous_const_mul (infiniteDiagonal K H γ)⟩

instance (Kinf : Subgroup (InfinitePoints K H)) :
    ContinuousConstSMul (WithConv (H →ₐ[K] K)) (InfinitePoints K H ⧸ Kinf) :=
  ⟨fun γ ↦ (continuous_const_smul (infiniteDiagonal K H γ)).congr fun q ↦ by
    induction q using QuotientGroup.induction_on with | H g =>
    rw [rational_smul_infinitePoints_mk, MulAction.Quotient.smul_mk, smul_eq_mul]⟩

/-- The left action of the rational points on `G(K_∞)` commutes with right multiplication. -/
instance : SMulCommClass (InfinitePoints K H)ᵐᵒᵖ (WithConv (H →ₐ[K] K)) (InfinitePoints K H) :=
  ⟨fun h γ g ↦ by simp [rational_smul_infinitePoints_def, mul_assoc]⟩

end InfinitePoints

end TauCeti.AdelicPoints
