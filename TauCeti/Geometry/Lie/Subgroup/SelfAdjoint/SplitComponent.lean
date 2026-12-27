/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.RealCharacter
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
public import TauCeti.Topology.Algebra.Group.PositiveCharacterKernel
import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Hermitian.SpectralCharacter
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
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

## Main results

* `Subgroup.eq_zero_of_mk_expUnit_mem_positiveCharacterKernel`: `exp` is injective from `F` to
  `G / ⁰G`.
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
def fixedSplitCenter (G : Subgroup (GL m ℝ)) : Submodule ℝ (Matrix m m ℝ) where
  carrier := {X | X ∈ G.linearLieAlgebra ∧ X.IsSymm ∧ (∀ Y ∈ G.linearLieAlgebra, Commute X Y) ∧
    ∀ g ∈ G, Commute (g : Matrix m m ℝ) X}
  add_mem' hX hY := ⟨add_mem_linearLieAlgebra hX.1 hY.1, hX.2.1.add hY.2.1,
    fun Z hZ ↦ (hX.2.2.1 Z hZ).add_left (hY.2.2.1 Z hZ),
    fun g hg ↦ (hX.2.2.2 g hg).add_right (hY.2.2.2 g hg)⟩
  zero_mem' := ⟨zero_mem_linearLieAlgebra, isSymm_zero, fun _ _ ↦ Commute.zero_left _,
    fun _ _ ↦ Commute.zero_right _⟩
  smul_mem' c _ hX := ⟨smul_mem_linearLieAlgebra c hX.1, hX.2.1.smul c,
    fun Z hZ ↦ (hX.2.2.1 Z hZ).smul_left c, fun g hg ↦ (hX.2.2.2 g hg).smul_right c⟩

theorem mem_fixedSplitCenter_iff {X : Matrix m m ℝ} :
    X ∈ G.fixedSplitCenter ↔ X ∈ G.linearLieAlgebra ∧ X.IsSymm ∧
      (∀ Y ∈ G.linearLieAlgebra, Commute X Y) ∧ ∀ g ∈ G, Commute (g : Matrix m m ℝ) X :=
  Iff.rfl

theorem expUnit_mem_of_mem_fixedSplitCenter {X : Matrix m m ℝ} (hX : X ∈ G.fixedSplitCenter) :
    expUnit X ∈ G := by
  simpa using mem_linearLieAlgebra_iff.1 (mem_fixedSplitCenter_iff.1 hX).1 1

/-- **The exponential is injective from `F` to `G / ⁰G`.** If `X ∈ F` and `exp X` lies in the joint
kernel `⁰G` of the continuous homomorphisms `G → ℝ`, then `X = 0`: the spectral character of the
centralizer of `X` restricts to such a homomorphism, with value `tr (X X)` at `exp X`. -/
theorem eq_zero_of_mk_expUnit_mem_positiveCharacterKernel {X : Matrix m m ℝ}
    (hX : X ∈ G.fixedSplitCenter)
    (h : (⟨expUnit X, expUnit_mem_of_mem_fixedSplitCenter hX⟩ : G) ∈ positiveCharacterKernel G) :
    X = 0 := by
  obtain ⟨-, hXs, -, hXG⟩ := mem_fixedSplitCenter_iff.1 hX
  have hXh : X.IsHermitian := isHermitian_iff_isSymm.2 hXs
  have hmem (g : G) : (g : GL m ℝ) ∈ (Submonoid.centralizer {X}).units :=
    Submonoid.mem_units_centralizer_singleton_iff.2 (hXG g g.property)
  let ι : G →ₜ* (Submonoid.centralizer {X}).units :=
    { toFun g := ⟨g, hmem g⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_subtypeVal.subtype_mk _ }
  have h0 := toAdd_apply_eq_zero_of_mem_positiveCharacterKernel h (hXh.spectralCharacter.comp ι)
  rw [ContinuousMonoidHom.comp_toFun, IsHermitian.toAdd_spectralCharacter_apply] at h0
  dsimp only [ι, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at h0
  rw [expUnit_coe, hXh.spectralLogDet_exp (Commute.refl X), RCLike.re_to_real] at h0
  by_contra hne
  exact (hXs.trace_mul_self_pos hne).ne' h0

/-- The differential of a continuous character on the symmetric part `𝔭` of the Lie algebra is the
trace pairing with an element of `𝔭`, the trace form being positive definite on `𝔭`. -/
private theorem exists_isSymm_toAdd_apply_expUnit_eq_trace (χ : G →ₜ* Multiplicative ℝ) :
    ∃ Φ ∈ G.linearLieAlgebra, Φ.IsSymm ∧ ∀ A ∈ G.linearLieAlgebra, A.IsSymm →
      ∀ hA : expUnit A ∈ G, Multiplicative.toAdd (χ ⟨expUnit A, hA⟩) = (Φ * A).trace := by
  let 𝔭 := G.hermitianLieSubmodule
  have hmem {A : 𝔭} : (A : Matrix m m ℝ) ∈ G.linearLieSubalgebra :=
    mem_linearLieSubalgebra_iff.2 (mem_hermitianLieSubmodule_iff_isSymm.1 A.property).2
  let ℓ : 𝔭 →ₗ[ℝ] ℝ :=
    { toFun A := χ.linearLieDifferential ⟨A, hmem⟩
      map_add' A B := by rw [← map_add]; rfl
      map_smul' c A := by rw [← map_smul]; rfl }
  let B : LinearMap.BilinForm ℝ (Matrix m m ℝ) :=
    LinearMap.mk₂ ℝ (fun A B ↦ (A * B).trace) (fun _ _ _ ↦ by rw [Matrix.add_mul, trace_add])
      (fun _ _ _ ↦ by rw [Matrix.smul_mul, trace_smul])
      (fun _ _ _ ↦ by rw [Matrix.mul_add, trace_add])
      (fun _ _ _ ↦ by rw [Matrix.mul_smul, trace_smul])
  have hpos (A : 𝔭) (hA : B.restrict 𝔭 A A = 0) : A = 0 := by
    by_contra hne
    have hs := (mem_hermitianLieSubmodule_iff_isSymm.1 A.property).1
    exact (hs.trace_mul_self_pos (fun h ↦ hne (Subtype.ext h))).ne' hA
  have hB : (B.restrict 𝔭).Nondegenerate :=
    ⟨fun A hA ↦ hpos A (hA A), fun A hA ↦ hpos A (hA A)⟩
  set Φ := ((B.restrict 𝔭).toDual hB).symm ℓ
  obtain ⟨hΦs, hΦ⟩ := mem_hermitianLieSubmodule_iff_isSymm.1 Φ.property
  refine ⟨Φ, hΦ, hΦs, fun A hA hAs hA' ↦ ?_⟩
  have h := LinearMap.BilinForm.toDual_def hB (m := Φ)
    (n := ⟨A, mem_hermitianLieSubmodule_iff_isSymm.2 ⟨hAs, hA⟩⟩)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [ContinuousMonoidHom.toAdd_apply_expUnit χ hA hA']
  exact h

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
      (isSymm_toConjAct_smul_iff_of_mem_unitarySubgroup hk.2).2 hAs
    have hA' : expUnit A ∈ G := by simpa using mem_linearLieAlgebra_iff.1 hA 1
    have hkA' : expUnit ((k : Matrix m m ℝ) * A * ((k⁻¹ : GL m ℝ) : Matrix m m ℝ)) ∈ G := by
      simpa using mem_linearLieAlgebra_iff.1 hkA 1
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

/-- For transpose-stable `G`, a symmetric `Φ ∈ 𝔤` commuting with the orthogonal elements of `G`
commutes with all of `𝔤`. -/
private theorem commute_of_forall_commute_inf_unitarySubgroup (hstar : ∀ g ∈ G, star g ∈ G)
    {Φ : Matrix m m ℝ} (hΦ : Φ ∈ G.linearLieAlgebra) (hΦs : Φ.IsSymm)
    (hK : ∀ k ∈ G ⊓ unitarySubgroup (GL m ℝ), Commute (k : Matrix m m ℝ) Φ)
    {X : Matrix m m ℝ} (hX : X ∈ G.linearLieAlgebra) : Commute Φ X := by
  -- `Φ` commutes with the skew part `𝔨` of `𝔤`, the Lie algebra of `K`.
  have hskew {Z : Matrix m m ℝ} (hZ : Z ∈ G.linearLieAlgebra) (hZs : Zᵀ = -Z) : Commute Φ Z := by
    refine forall_commute_exp_smul_iff.1 fun t ↦ ?_
    have h : expUnit (t • Z) ∈ G ⊓ unitarySubgroup (GL m ℝ) :=
      mem_linearLieAlgebra_iff.1 (mem_linearLieAlgebra_inf_unitarySubgroup_iff.2
        ⟨hZ, by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hZs]⟩) t
    simpa using (hK _ h).symm
  -- For symmetric `A ∈ 𝔤`, the commutator `C = [A, Φ]` is skew, so it commutes with `Φ`, and then
  -- `tr (C C) = tr ([Φ, C] A) = 0` forces `C = 0`.
  have hsymm {A : Matrix m m ℝ} (hA : A ∈ G.linearLieAlgebra) (hAs : A.IsSymm) :
      Commute Φ A := by
    set C := A * Φ - Φ * A with hCdef
    have hC : C ∈ G.linearLieAlgebra := by
      have h := G.linearLieSubalgebra.lie_mem (mem_linearLieSubalgebra_iff.2 hA)
        (mem_linearLieSubalgebra_iff.2 hΦ)
      rwa [Ring.lie_def, mem_linearLieSubalgebra_iff] at h
    have hCs : Cᵀ = -C := by
      rw [hCdef, transpose_sub, transpose_mul, transpose_mul, hAs.eq, hΦs.eq, neg_sub]
    have hΦC := hskew hC hCs
    have hCC : (C * C).trace = 0 := by
      calc (C * C).trace = (C * A * Φ).trace - (C * Φ * A).trace := by
            conv_lhs => rw [hCdef]
            rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = 0 := by rw [trace_mul_cycle, hΦC.eq, sub_self]
    have hC0 : C = 0 := by
      by_contra hne
      exact (trace_mul_self_neg_of_transpose_eq_neg hCs hne).ne hCC
    exact (sub_eq_zero.1 hC0).symm
  obtain ⟨⟨P, Z⟩, ⟨⟨hP, hPs⟩, ⟨hZ, hZs⟩, hXPZ⟩, -⟩ :=
    existsUnique_isSymm_add_transpose_eq_neg_of_star_mem hstar hX
  rw [hXPZ]
  exact (hsymm hP hPs).add_right (hskew hZ hZs)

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
theorem eq_and_eq_of_mul_expUnit_eq {l l' : G} {X X' : Matrix m m ℝ}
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
  have hZG : expUnit Z ∈ G := by simpa using mem_linearLieAlgebra_iff.1 hZ 1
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
  obtain ⟨h1, h2⟩ := eq_and_eq_of_mul_expUnit_eq hp.1 hl hp.2.1 hXF (hp.2.2.symm.trans hg)
  exact Prod.ext h1 h2

end Subgroup
