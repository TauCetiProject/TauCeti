/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.RealCharacter
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
public import TauCeti.Topology.Algebra.Group.PositiveCharacterKernel
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Hermitian.SpectralCharacter
import TauCeti.LinearAlgebra.BilinearForm.Coroot
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

/-!
# The split component of a self-adjoint linear group

Let `G` be a self-adjoint linear group (`Subgroup.IsSelfAdjointLinearGroup`): a closed,
transpose-stable subgroup of `GL m ℝ` with finitely many components. Let `𝔤` be its Lie algebra,
`𝔭` the symmetric part of `𝔤`, and `K = G ⊓ O(m)`. The *split centre* of `G` is `𝔷(𝔤) ∩ 𝔭`, and
its vectors fixed by the conjugation action of `G` form the subspace

`F = {X ∈ 𝔭 | X commutes with 𝔤 and with every element of G}`

(`Subgroup.fixedSplitCenter`). Let `⁰G` be the joint kernel of the continuous homomorphisms
`G → (ℝ, +)` (`TauCeti.positiveCharacterKernel`). This file proves that every `g ∈ G` is uniquely
`l * exp X` with `l ∈ ⁰G` and `X ∈ F`
(`Subgroup.IsSelfAdjointLinearGroup.existsUnique_positiveCharacterKernel_mul_expUnit`), so that
`⁰G × exp F ≃ G` with `exp F` central.

The components of `G` may act nontrivially on the split centre, and only its fixed part `F` splits
off. For example, for `O(1, 1)` the Lie algebra is the line through `Y = ((0, 1), (1, 0))`,
which is central in `𝔤` but negated by `diag (1, -1) ∈ G`; then `F = 0` and `⁰G = G`. For
`GL m ℝ` with `m` nonempty, `F` is the line of scalar matrices and `⁰G = {g | |det g| = 1}`.

## The proof

The continuous characters of `G` are controlled by their differentials. For a continuous
`χ : G → ℝ`, the map `A ↦ χ (exp A)` is linear on `𝔤`
(`ContinuousMonoidHom.linearLieDifferential`), so on `𝔭` it is `A ↦ tr (A Φ)` for a unique
`Φ ∈ 𝔭`, the trace form being positive definite there. Invariance of `χ` under conjugation by `K`
makes `Φ` commute with `K`, hence with the skew part `𝔨` of `𝔤`. For `A ∈ 𝔭` the commutator
`C = [A, Φ]` is skew, so it commutes with `Φ`, and then `tr (C C) = tr ([Φ, C] A) = 0` forces
`C = 0`. With the polar decomposition `G = K exp 𝔭`, this puts `Φ` in `F`
(`Subgroup.IsSelfAdjointLinearGroup.exists_mem_fixedSplitCenter_toAdd_apply_expUnit_eq_trace`).

For existence, write `g = k exp Y` with `k ∈ K` and `Y ∈ 𝔭`, and split `Y = X + Z` orthogonally for
the trace form with `X ∈ F`. Every continuous character vanishes on the compact `K`, and at
`exp Z` it is `tr (Z Φ) = 0` since `Φ ∈ F`; so `l = k exp Z` lies in `⁰G`. For uniqueness, if
`exp X ∈ ⁰G` with `X ∈ F`, the spectral character of the centralizer of `X`
(`Matrix.IsHermitian.spectralCharacter`) restricts to a continuous character of `G` whose value at
`exp X` is `tr (X X)`, so `X = 0`.

## Main definitions

* `Subgroup.fixedSplitCenter`: the subspace `F`.
* `Subgroup.fixedSplitCenterExpUnitHom`: the exponential `F → G`, as a continuous homomorphism.

## Main results

* `Subgroup.mk_expUnit_mem_center_of_mem_fixedSplitCenter`: `exp X` is central in `G` for `X ∈ F`.
* `Subgroup.eq_zero_of_mk_expUnit_mem_positiveCharacterKernel`: `exp` is injective from `F` to
  `G / ⁰G`.
* `Subgroup.fixedSplitCenterExpUnitHom_injective` and
  `Subgroup.range_fixedSplitCenterExpUnitHom_le_center`: `exp` maps `F` injectively into the centre
  of `G`.
* `Subgroup.IsSelfAdjointLinearGroup.exists_mem_fixedSplitCenter_toAdd_apply_expUnit_eq_trace`:
  every continuous character `χ` of `G` satisfies `χ (exp A) = tr (A Φ)` on `𝔭`, for some `Φ ∈ F`.
* `Subgroup.IsSelfAdjointLinearGroup.existsUnique_positiveCharacterKernel_mul_expUnit`: every
  `g ∈ G` is uniquely `l * exp X` with `l ∈ ⁰G` and `X ∈ F`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §2.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Ch. 2 §2.2.
-/

public section

noncomputable section

open Matrix TauCeti

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m : Type*} [Fintype m] [DecidableEq m]

namespace Subgroup

variable {G : Subgroup (GL m ℝ)}

/-- The **fixed split centre** `F` of a subgroup `G` of `GL m ℝ`: the symmetric elements of the Lie
algebra `𝔤` of `G` that commute with `𝔤` and with every element of `G`. For a self-adjoint linear
group these are the vectors of the split centre `𝔷(𝔤) ∩ 𝔭` fixed by the conjugation action of
`G`. -/
def fixedSplitCenter (G : Subgroup (GL m ℝ)) : Submodule ℝ (Matrix m m ℝ) :=
  G.hermitianLieSubmodule ⊓ Subalgebra.toSubmodule
    (Subalgebra.centralizer ℝ (G.linearLieAlgebra ∪ Units.val '' (G : Set (GL m ℝ))))

theorem mem_fixedSplitCenter_iff {X : Matrix m m ℝ} :
    X ∈ G.fixedSplitCenter ↔ X ∈ G.linearLieAlgebra ∧ X.IsSymm ∧
      (∀ Y ∈ G.linearLieAlgebra, Commute X Y) ∧ ∀ g ∈ G, Commute (g : Matrix m m ℝ) X := by
  rw [fixedSplitCenter, Submodule.mem_inf, mem_hermitianLieSubmodule_iff_isSymm,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.forall_mem_union,
    Set.forall_mem_image]
  simp only [SetLike.mem_coe, commute_iff_eq]
  exact ⟨fun ⟨⟨hs, h𝔤⟩, h1, h2⟩ ↦ ⟨h𝔤, hs, fun Y hY ↦ (h1 Y hY).symm, h2⟩,
    fun ⟨h𝔤, hs, h1, h2⟩ ↦ ⟨⟨hs, h𝔤⟩, fun Y hY ↦ (h1 Y hY).symm, h2⟩⟩

theorem expUnit_mem_of_mem_fixedSplitCenter {X : Matrix m m ℝ} (hX : X ∈ G.fixedSplitCenter) :
    expUnit X ∈ G :=
  expUnit_mem_of_mem_linearLieAlgebra (mem_fixedSplitCenter_iff.1 hX).1

/-- The exponential of an element of `F` is central in `G`. -/
theorem mk_expUnit_mem_center_of_mem_fixedSplitCenter {X : Matrix m m ℝ}
    (hX : X ∈ G.fixedSplitCenter) :
    (⟨expUnit X, expUnit_mem_of_mem_fixedSplitCenter hX⟩ : G) ∈ center G := by
  refine mem_center_iff.2 fun g ↦ Subtype.ext (Units.ext ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul, expUnit_coe]
  exact ((mem_fixedSplitCenter_iff.1 hX).2.2.2 g g.property).exp_right.eq

/-- **The exponential is injective from `F` to `G / ⁰G`.** If `X ∈ F` and `exp X` lies in the joint
kernel `⁰G` of the continuous homomorphisms `G → ℝ`, then `X = 0`: the spectral character of the
centralizer of `X` restricts to such a homomorphism, with value `tr (X X)` at `exp X`. -/
theorem eq_zero_of_mk_expUnit_mem_positiveCharacterKernel {X : Matrix m m ℝ}
    (hX : X ∈ G.fixedSplitCenter)
    (h : (⟨expUnit X, expUnit_mem_of_mem_fixedSplitCenter hX⟩ : G) ∈ positiveCharacterKernel G) :
    X = 0 := by
  obtain ⟨-, hXs, -, hXG⟩ := mem_fixedSplitCenter_iff.1 hX
  have hXh : X.IsHermitian := isHermitian_iff_isSymm.2 hXs
  have hle : G ≤ (Submonoid.centralizer {X}).units := fun g hg ↦
    Submonoid.mem_units_centralizer_singleton_iff.2 (hXG g hg)
  let ι : G →ₜ* (Submonoid.centralizer {X}).units :=
    ⟨Subgroup.inclusion hle, Subgroup.continuous_inclusion hle⟩
  have h0 := toAdd_apply_eq_zero_of_mem_positiveCharacterKernel h (hXh.spectralCharacter.comp ι)
  rw [ContinuousMonoidHom.comp_toFun, IsHermitian.toAdd_spectralCharacter_apply] at h0
  dsimp only [ι, ContinuousMonoidHom.coe_mk] at h0
  rw [Subgroup.coe_inclusion] at h0
  rw [expUnit_coe, hXh.spectralLogDet_exp (Commute.refl X), RCLike.re_to_real] at h0
  by_contra hne
  exact (hXs.trace_mul_self_pos hne).ne' h0

variable (G) in
/-- The exponential on the fixed split centre `F`, as a continuous homomorphism
`Multiplicative F →ₜ* G`, `X ↦ exp X`. It is a homomorphism because `F` is commutative. -/
def fixedSplitCenterExpUnitHom : Multiplicative G.fixedSplitCenter →ₜ* G where
  toFun X :=
    ⟨expUnit (X.toAdd : Matrix m m ℝ), expUnit_mem_of_mem_fixedSplitCenter X.toAdd.property⟩
  map_one' := Subtype.ext (by
    simp only [toAdd_one, ZeroMemClass.coe_zero, expUnit_zero, OneMemClass.coe_one])
  map_mul' X Y := Subtype.ext (by
    simp only [toAdd_mul, Submodule.coe_add, Subgroup.coe_mul]
    exact expUnit_add_of_commute ((mem_fixedSplitCenter_iff.1 X.toAdd.property).2.2.1 _
      (mem_fixedSplitCenter_iff.1 Y.toAdd.property).1))
  continuous_toFun := ((continuous_expUnit.comp
    (continuous_subtypeVal.comp continuous_toAdd)).subtype_mk _)

theorem fixedSplitCenterExpUnitHom_apply (X : Multiplicative G.fixedSplitCenter) :
    G.fixedSplitCenterExpUnitHom X = ⟨expUnit (X.toAdd : Matrix m m ℝ),
      expUnit_mem_of_mem_fixedSplitCenter X.toAdd.property⟩ :=
  (rfl)

@[simp]
theorem coe_fixedSplitCenterExpUnitHom_ofAdd (X : G.fixedSplitCenter) :
    (G.fixedSplitCenterExpUnitHom (Multiplicative.ofAdd X) : GL m ℝ) = expUnit (X : Matrix m m ℝ) :=
  (rfl)

/-- The exponential is injective on `F`: if `exp X = 1` then `exp X ∈ ⁰G`, so `X = 0`
(`Subgroup.eq_zero_of_mk_expUnit_mem_positiveCharacterKernel`). -/
theorem fixedSplitCenterExpUnitHom_injective :
    Function.Injective G.fixedSplitCenterExpUnitHom := by
  refine (injective_iff_map_eq_one G.fixedSplitCenterExpUnitHom).2 fun X hX ↦ ?_
  rw [fixedSplitCenterExpUnitHom_apply] at hX
  have h := eq_zero_of_mk_expUnit_mem_positiveCharacterKernel X.toAdd.property
    (by rw [hX]; exact one_mem _)
  exact toAdd_eq_zero.1 (Subtype.ext h)

/-- The image of `exp` on `F` is central in `G`. -/
theorem range_fixedSplitCenterExpUnitHom_le_center :
    (G.fixedSplitCenterExpUnitHom : Multiplicative G.fixedSplitCenter →* G).range ≤ center G := by
  rintro _ ⟨X, rfl⟩
  rw [MonoidHom.coe_ofClass, fixedSplitCenterExpUnitHom_apply]
  exact mk_expUnit_mem_center_of_mem_fixedSplitCenter X.toAdd.property

/-- The differential of a continuous character on the symmetric part `𝔭` of the Lie algebra is the
trace pairing with an element of `𝔭`, the trace form being positive definite on `𝔭`. -/
private theorem exists_isSymm_toAdd_apply_expUnit_eq_trace (χ : G →ₜ* Multiplicative ℝ) :
    ∃ Φ ∈ G.linearLieAlgebra, Φ.IsSymm ∧ ∀ A ∈ G.linearLieAlgebra, A.IsSymm →
      ∀ hA : expUnit A ∈ G, Multiplicative.toAdd (χ ⟨expUnit A, hA⟩) = (Φ * A).trace := by
  let 𝔭 := G.hermitianLieSubmodule
  have h𝔭 : 𝔭 ≤ G.linearLieSubalgebra.toSubmodule := fun _ hA ↦ (mem_hermitianLieSubmodule.1 hA).2
  obtain ⟨Φ, hΦ⟩ := LinearMap.BilinForm.exists_forall_apply_eq
    (posDef_reTraceForm_restrict 𝔭).anisotropic
    (χ.linearLieDifferential ∘ₗ Submodule.inclusion h𝔭)
  obtain ⟨hΦs, hΦG⟩ := mem_hermitianLieSubmodule_iff_isSymm.1 Φ.property
  refine ⟨Φ, hΦG, hΦs, fun A hA hAs hA' ↦ ?_⟩
  have h := hΦ ⟨A, mem_hermitianLieSubmodule_iff_isSymm.2 ⟨hAs, hA⟩⟩
  rw [reTraceForm_apply, conjTranspose_eq_transpose_of_trivial, hAs.eq, RCLike.re_to_real,
    LinearMap.comp_apply, Submodule.inclusion_apply] at h
  rw [ContinuousMonoidHom.toAdd_apply_expUnit χ hA hA', h]

/-- An element `Φ` of `𝔭` representing the differential of a continuous character commutes with the
orthogonal elements of `G`. -/
private theorem commute_of_toAdd_apply_expUnit_eq_trace {χ : G →ₜ* Multiplicative ℝ}
    {Φ : Matrix m m ℝ} (hΦ : Φ ∈ G.linearLieAlgebra) (hΦs : Φ.IsSymm)
    (hχ : ∀ A ∈ G.linearLieAlgebra, A.IsSymm →
      ∀ hA : expUnit A ∈ G, Multiplicative.toAdd (χ ⟨expUnit A, hA⟩) = (Φ * A).trace)
    {k : GL m ℝ} (hk : k ∈ G ⊓ unitarySubgroup (GL m ℝ)) : Commute (k : Matrix m m ℝ) Φ := by
  have hkU : k⁻¹ ∈ unitarySubgroup (GL m ℝ) := inv_mem hk.2
  -- Conjugation by `k` preserves `𝔭` and does not change the value of `χ`.
  have hconj {A : Matrix m m ℝ} (hA : A ∈ G.linearLieAlgebra) (hAs : A.IsSymm) :
      (Φ * ((k : Matrix m m ℝ) * A * ((k⁻¹ : GL m ℝ) : Matrix m m ℝ))).trace = (Φ * A).trace := by
    have hkA : (k : Matrix m m ℝ) * A * ((k⁻¹ : GL m ℝ) : Matrix m m ℝ) ∈ G.linearLieAlgebra :=
      mem_linearLieSubalgebra_iff.1 (conj_mem_linearLieSubalgebra hk.1
        (mem_linearLieSubalgebra_iff.2 hA))
    have hkAs : ((k : Matrix m m ℝ) * A * ((k⁻¹ : GL m ℝ) : Matrix m m ℝ)).IsSymm :=
      by simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] using
        (isSymm_toConjAct_smul_iff_of_mem_unitarySubgroup hk.2).2 hAs
    have hA' : expUnit A ∈ G := expUnit_mem_of_mem_linearLieAlgebra hA
    have hkA' : expUnit ((k : Matrix m m ℝ) * A * ((k⁻¹ : GL m ℝ) : Matrix m m ℝ)) ∈ G :=
      expUnit_mem_of_mem_linearLieAlgebra hkA
    have he : (⟨expUnit ((k : Matrix m m ℝ) * A * ((k⁻¹ : GL m ℝ) : Matrix m m ℝ)), hkA'⟩ : G) =
        ⟨k, hk.1⟩ * ⟨expUnit A, hA'⟩ * (⟨k, hk.1⟩ : G)⁻¹ :=
      Subtype.ext (expUnit_units_conj k A)
    rw [← hχ _ hkA hkAs hkA', ← hχ A hA hAs hA', he, map_mul χ, map_mul χ, map_inv χ, toAdd_mul,
      toAdd_mul, toAdd_inv, add_neg_cancel_comm]
  -- So `M = k⁻¹ Φ k - Φ ∈ 𝔭` is orthogonal to `𝔭`, hence zero.
  set M := ((k⁻¹ : GL m ℝ) : Matrix m m ℝ) * Φ * k - Φ
  have hM : M ∈ G.linearLieAlgebra := by
    have h := conj_mem_linearLieSubalgebra (inv_mem hk.1) (mem_linearLieSubalgebra_iff.2 hΦ)
    rw [inv_inv] at h
    exact add_mem_linearLieAlgebra (mem_linearLieSubalgebra_iff.1 h) (neg_mem_linearLieAlgebra hΦ)
  have hMs : M.IsSymm := by
    have h := (isSymm_toConjAct_smul_iff_of_mem_unitarySubgroup hkU).2 hΦs
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] at h
    exact h.sub hΦs
  have hMA {A : Matrix m m ℝ} (hA : A ∈ G.linearLieAlgebra) (hAs : A.IsSymm) :
      (M * A).trace = 0 := by
    have hcyc : (((k⁻¹ : GL m ℝ) : Matrix m m ℝ) * Φ * k * A).trace =
        (Φ * ((k : Matrix m m ℝ) * A * ((k⁻¹ : GL m ℝ) : Matrix m m ℝ))).trace := by
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, trace_sub, hcyc, hconj hA hAs, sub_self]
  have hM0 : M = 0 := by
    by_contra hne
    exact (hMs.trace_mul_self_pos hne).ne' (hMA hM hMs)
  rw [sub_eq_zero] at hM0
  have h := congrArg (fun X ↦ (k : Matrix m m ℝ) * X) hM0
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at h
  exact h.symm

/-- **The differentials of the continuous characters of a self-adjoint linear group.** For every
continuous homomorphism `χ : G → ℝ` there is `Φ ∈ F` with `χ (exp A) = tr (A Φ)` for every
symmetric `A` in the Lie algebra of `G`. -/
theorem IsSelfAdjointLinearGroup.exists_mem_fixedSplitCenter_toAdd_apply_expUnit_eq_trace
    (hG : G.IsSelfAdjointLinearGroup) (χ : G →ₜ* Multiplicative ℝ) :
    ∃ Φ ∈ G.fixedSplitCenter, ∀ A ∈ G.linearLieAlgebra, A.IsSymm →
      ∀ hA : expUnit A ∈ G, Multiplicative.toAdd (χ ⟨expUnit A, hA⟩) = (A * Φ).trace := by
  obtain ⟨Φ, hΦ, hΦs, hχ⟩ := exists_isSymm_toAdd_apply_expUnit_eq_trace χ
  have hK (k : GL m ℝ) (hk : k ∈ G ⊓ unitarySubgroup (GL m ℝ)) : Commute (k : Matrix m m ℝ) Φ :=
    commute_of_toAdd_apply_expUnit_eq_trace hΦ hΦs hχ hk
  have h𝔤 (X : Matrix m m ℝ) (hX : X ∈ G.linearLieAlgebra) : Commute Φ X :=
    commute_of_forall_commute_inf_unitarySubgroup hG.star_mem hΦ hΦs hK hX
  refine ⟨Φ, mem_fixedSplitCenter_iff.2 ⟨hΦ, hΦs, h𝔤, fun g hg ↦ ?_⟩,
    fun A hA hAs hA' ↦ by rw [hχ A hA hAs hA', trace_mul_comm]⟩
  -- By the polar decomposition `g = k * exp Y`, with `k` orthogonal and `Y ∈ 𝔤`.
  obtain ⟨⟨k, Y⟩, ⟨hk, hY, -, rfl⟩, -⟩ := hG.existsUnique_mul_expUnit hg
  rw [Units.val_mul, expUnit_coe]
  exact (hK k hk).mul_left (h𝔤 Y hY).exp_right.symm

/-- **Uniqueness of the splitting `G = ⁰G × exp F`.** If `l * exp X = l' * exp X'` with
`l, l' ∈ ⁰G` and `X, X' ∈ F`, then `l = l'` and `X = X'`. -/
theorem eq_and_eq_of_positiveCharacterKernel_mul_expUnit_eq {l l' : G} {X X' : Matrix m m ℝ}
    (hl : l ∈ positiveCharacterKernel G) (hl' : l' ∈ positiveCharacterKernel G)
    (hX : X ∈ G.fixedSplitCenter) (hX' : X' ∈ G.fixedSplitCenter)
    (h : (l : GL m ℝ) * expUnit X = l' * expUnit X') : l = l' ∧ X = X' := by
  have hD : X' - X ∈ G.fixedSplitCenter := sub_mem hX' hX
  have hcomm : Commute X' (-X) :=
    ((mem_fixedSplitCenter_iff.1 hX).2.2.1 X' (mem_fixedSplitCenter_iff.1 hX').1).symm.neg_right
  have hmem : (⟨expUnit (X' - X), expUnit_mem_of_mem_fixedSplitCenter hD⟩ : G) = l'⁻¹ * l := by
    refine Subtype.ext ?_
    dsimp only
    rw [sub_eq_add_neg, expUnit_add_of_commute hcomm, expUnit_neg, Subgroup.coe_mul,
      Subgroup.coe_inv, eq_comm, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h]
  have hXX : X = X' := (sub_eq_zero.1 (eq_zero_of_mk_expUnit_mem_positiveCharacterKernel hD
    (hmem ▸ mul_mem (inv_mem hl') hl))).symm
  subst hXX
  exact ⟨Subtype.ext (mul_right_cancel h), rfl⟩

/-- **The split component of a self-adjoint linear group.** Every `g ∈ G` is uniquely `l * exp X`
with `l` in the joint kernel `⁰G` of the continuous homomorphisms `G → ℝ` and `X` in the fixed
split centre `F`. -/
theorem IsSelfAdjointLinearGroup.existsUnique_positiveCharacterKernel_mul_expUnit
    (hG : G.IsSelfAdjointLinearGroup) (g : G) :
    ∃! p : G × Matrix m m ℝ, p.1 ∈ positiveCharacterKernel G ∧ p.2 ∈ G.fixedSplitCenter ∧
      (g : GL m ℝ) = p.1 * expUnit p.2 := by
  obtain ⟨⟨k, Y⟩, ⟨hk, hY, hYs, hgkY⟩, -⟩ := hG.existsUnique_mul_expUnit g.property
  dsimp only at hk hY hYs hgkY
  -- Split `Y = X + Z` orthogonally for the trace form, with `X ∈ F`.
  obtain ⟨X, hXF, -, Z, hZh, hYXZ, hZF⟩ := (isHermitian_iff_isSymm.2 hYs).exists_add_orthogonal
    (V := G.fixedSplitCenter) fun W hW ↦ by
      rwa [conjTranspose_eq_transpose_of_trivial, (mem_fixedSplitCenter_iff.1 hW).2.1.eq]
  obtain ⟨hX, -, hX𝔤, -⟩ := mem_fixedSplitCenter_iff.1 hXF
  have hZ : Z ∈ G.linearLieAlgebra := by
    rw [show Z = Y + -X by rw [hYXZ]; abel]
    exact add_mem_linearLieAlgebra hY (neg_mem_linearLieAlgebra hX)
  have hZG : expUnit Z ∈ G := expUnit_mem_of_mem_linearLieAlgebra hZ
  have hg : (g : GL m ℝ) = k * expUnit Z * expUnit X := by
    rw [hgkY, hYXZ, mul_assoc, ← expUnit_add_of_commute (hX𝔤 Z hZ).symm, add_comm]
  -- `l = k * exp Z` lies in `⁰G`: characters vanish on the compact `K`, and at `exp Z` they are
  -- the trace pairing with an element of `F`, to which `Z` is orthogonal.
  have hl : (⟨k * expUnit Z, mul_mem hk.1 hZG⟩ : G) ∈ positiveCharacterKernel G := by
    refine mem_positiveCharacterKernel.2 fun χ ↦ toAdd_eq_zero.1 ?_
    obtain ⟨Φ, hΦF, hχ⟩ := hG.exists_mem_fixedSplitCenter_toAdd_apply_expUnit_eq_trace χ
    have hkK : (⟨k, hk.1⟩ : G) ∈ positiveCharacterKernel G :=
      le_positiveCharacterKernel_of_isCompact hG.maximal_isCompact_unitarySubgroup_subgroupOf.prop
        (mem_subgroupOf.2 hk.2)
    have hsplit : (⟨k * expUnit Z, mul_mem hk.1 hZG⟩ : G) = ⟨k, hk.1⟩ * ⟨expUnit Z, hZG⟩ := rfl
    rw [hsplit, map_mul χ, toAdd_mul, toAdd_apply_eq_zero_of_mem_positiveCharacterKernel hkK χ,
      zero_add, hχ Z hZ (isHermitian_iff_isSymm.1 hZh) hZG]
    simpa using hZF Φ hΦF
  refine ⟨(⟨k * expUnit Z, mul_mem hk.1 hZG⟩, X), ⟨hl, hXF, hg⟩, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2⟩ := eq_and_eq_of_positiveCharacterKernel_mul_expUnit_eq hp.1 hl hp.2.1 hXF
    (hp.2.2.symm.trans hg)
  exact Prod.ext h1 h2

end Subgroup
