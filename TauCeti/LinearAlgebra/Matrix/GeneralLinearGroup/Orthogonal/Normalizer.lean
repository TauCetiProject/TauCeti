/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Basic.Real.Star
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.Group.Units.Conjugation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Group.Action.MulDistribMulAction
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The orthogonal centralizer and normalizer of a space of matrices

Let `G` be a subgroup of `GL m ℝ` and `K = G ⊓ unitarySubgroup (GL m ℝ)` its orthogonal part, the
fixed group of the Cartan involution `g ↦ (gᵀ)⁻¹`. For a space `𝔞` of real matrices, typically a
maximal abelian subspace of the symmetric part of the Lie algebra of `G`, this file defines

* `Subgroup.orthogonalCentralizer G s`, the group `M = Z_K(s)` of the `k ∈ K` commuting with every
  matrix of a set `s`;
* `Subgroup.orthogonalNormalizer G 𝔞`, the group `N_K(𝔞)` of the `k ∈ K` with
  `k * 𝔞 * kᵀ = 𝔞`.

Both are written through Mathlib's conjugation action of `GL m ℝ` on matrices
(`ConjAct.toConjAct k • H = k * H * k⁻¹`), as a fixing subgroup and as the stabilizer of `𝔞`
under the induced pointwise action on subspaces; for `k ∈ K`, `k⁻¹ = kᵀ`.

The point of the normalizer is that a one-sided condition suffices: an orthogonal `k` with
`k * H * kᵀ ∈ 𝔞` for every `H ∈ 𝔞` already normalizes `𝔞`
(`Subgroup.mem_orthogonalNormalizer`), because `H ↦ k * H * kᵀ` is injective and `𝔞` is
finite-dimensional. So `N_K(𝔞)` acts on `𝔞` by the linear automorphisms `H ↦ k * H * kᵀ`
(`Subgroup.orthogonalNormalizerRepresentation`). The kernel of this action is `M`
(`Subgroup.ker_orthogonalNormalizerRepresentation`), so `M` is normal in `N_K(𝔞)` and the
quotient `N_K(𝔞) / M` acts faithfully on `𝔞` (`Subgroup.orthogonalWeylRepresentation_injective`).
When `G` is a closed self-adjoint linear group with finitely many components and `𝔞` is maximal
abelian in the symmetric part of its Lie algebra, this quotient is Knapp's `W(G, A)`; that
identification is not proved here. When `G` is closed both groups are compact, being closed in
the compact orthogonal group.

For example, for `G = GL₂(ℝ)` and diagonal `𝔞`, `M` is the four diagonal sign matrices and
`N_K(𝔞)` the eight signed permutation matrices; for `G = SL₂(ℝ)` and `𝔞 = ℝ • diag(1, -1)`,
`M = {±1}` and `N_K(𝔞)` adds the two rotations through `±π/2`, which act on `𝔞` by `-1`. For
`𝔞 = 0`, `M = N_K(𝔞) = K`. The case of `GL n` with the positive diagonal subgroup in place of `𝔞`
is `TauCeti.unitaryNormalizerPosDiagonal`.

## Main definitions

* `Subgroup.orthogonalCentralizer`, `Subgroup.orthogonalNormalizer`: `M = Z_K(s)` and `N_K(𝔞)`.
* `Subgroup.orthogonalNormalizerRepresentation`: the action of `N_K(𝔞)` on `𝔞`.
* `Subgroup.orthogonalNormalizerToLinearEquiv`: the same action, as a homomorphism to the group of
  linear automorphisms of `𝔞`.
* `Subgroup.orthogonalWeylRepresentation`: the induced faithful action of `N_K(𝔞) / M` on `𝔞`.

## Main results

* `Subgroup.mem_orthogonalCentralizer`, `Subgroup.mem_orthogonalNormalizer`: membership in terms of
  commuting matrices and of `k * H * kᵀ ∈ 𝔞`.
* `Subgroup.orthogonalCentralizer_smul`, `Subgroup.orthogonalNormalizer_smul`: conjugation by an
  orthogonal `k` normalizing `G` carries `Z_K(s)` to `Z_K(k * s * k⁻¹)` and `N_K(𝔞)` to
  `N_K(k * 𝔞 * k⁻¹)`.
* `Subgroup.smul_eq_of_mem_orthogonalNormalizer`: an element of `N_K(𝔞)` carries `𝔞` onto itself.
* `Subgroup.inv_mul_mul_mem_of_mem_orthogonalNormalizer`: `k⁻¹ * H * k ∈ 𝔞` for `k ∈ N_K(𝔞)` and
  `H ∈ 𝔞`.
* `Subgroup.orthogonalCentralizer_le_orthogonalNormalizer`: `M ≤ N_K(𝔞)`.
* `Subgroup.orthogonalNormalizer_eq_inf_conjStabilizer`,
  `Subgroup.orthogonalNormalizer_le_inf_conjStabilizer`: `N_K(𝔞)` is the orthogonal part of the
  conjugation stabilizer `G ⊓ 𝔞.conjStabilizer` of `𝔞` in `G`.
* `Subgroup.orthogonalNormalizerToLinearEquiv_apply_eq_self_iff`: an element of `N_K(𝔞)` fixes
  `H ∈ 𝔞` if and only if it commutes with `H`.
* `Subgroup.ker_orthogonalNormalizerRepresentation`: the kernel of the action on `𝔞` is `M`;
  `Subgroup.ker_orthogonalNormalizerToLinearEquiv` is the same for the homomorphism to the linear
  automorphisms.
* `Subgroup.semiconjBy_orthogonalNormalizerToLinearEquiv`: `k ∈ N_K(𝔞)` acts on `𝔞` by conjugation.
* `Subgroup.orthogonalWeylRepresentation_injective`: `N_K(𝔞) / M` acts faithfully on `𝔞`.
* `Subgroup.isClosed_orthogonalCentralizer`, `Subgroup.isClosed_orthogonalNormalizer`,
  `Subgroup.isCompact_orthogonalCentralizer`, `Subgroup.isCompact_orthogonalNormalizer`:
  closedness and compactness for closed `G`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 5 (the groups `M = Z_K(𝔞)`, `M' = N_K(𝔞)` and
  `W(G, A) = M' / M`), and Chapter VII, Section 2.
-/

public section

noncomputable section

open Matrix Pointwise

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The orthogonal centralizer** `M = Z_K(s)` of a set `s` of matrices in a subgroup `G` of
`GL m ℝ`: the elements `k` of `G` with `kᵀ * k = 1` that commute with every matrix of `s`
(`Subgroup.mem_orthogonalCentralizer`). -/
def orthogonalCentralizer (G : Subgroup (GL m ℝ)) (s : Set (Matrix m m ℝ)) : Subgroup (GL m ℝ) :=
  G ⊓ unitarySubgroup (GL m ℝ) ⊓
    (fixingSubgroup (ConjAct (GL m ℝ)) s).comap ConjAct.toConjAct.toMonoidHom

/-- **The orthogonal normalizer** `N_K(𝔞)` of a space `𝔞` of matrices in a subgroup `G` of
`GL m ℝ`: the elements `k` of `G` with `kᵀ * k = 1` and `k * 𝔞 * kᵀ = 𝔞`. By finite dimension
the inclusion `k * 𝔞 * kᵀ ⊆ 𝔞` suffices (`Subgroup.mem_orthogonalNormalizer`). -/
def orthogonalNormalizer (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    Subgroup (GL m ℝ) :=
  G ⊓ unitarySubgroup (GL m ℝ) ⊓
    (MulAction.stabilizer (ConjAct (GL m ℝ)) 𝔞).comap ConjAct.toConjAct.toMonoidHom

variable {G : Subgroup (GL m ℝ)} {s : Set (Matrix m m ℝ)} {𝔞 : Submodule ℝ (Matrix m m ℝ)}
  {k : GL m ℝ}

/-- An element of `GL m ℝ` lies in `M = Z_K(s)` exactly when it lies in `G`, is orthogonal and
commutes with every matrix of `s`. -/
@[simp]
theorem mem_orthogonalCentralizer : k ∈ G.orthogonalCentralizer s ↔
    k ∈ G ∧ k ∈ unitarySubgroup (GL m ℝ) ∧ ∀ H ∈ s, Commute (k : Matrix m m ℝ) H := by
  simp only [orthogonalCentralizer, mem_inf, mem_comap, MulEquiv.coe_toMonoidHom,
    mem_fixingSubgroup_iff, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct,
    Units.mul_inv_eq_iff_eq_mul, commute_iff_eq, and_assoc]

/-- An element of `GL m ℝ` lies in `N_K(𝔞)` exactly when it lies in `G`, is orthogonal and
satisfies `k * H * kᵀ ∈ 𝔞` for every `H ∈ 𝔞`. -/
@[simp]
theorem mem_orthogonalNormalizer : k ∈ G.orthogonalNormalizer 𝔞 ↔
    k ∈ G ∧ k ∈ unitarySubgroup (GL m ℝ) ∧
      ∀ H ∈ 𝔞, (k : Matrix m m ℝ) * H * (k : Matrix m m ℝ)ᵀ ∈ 𝔞 := by
  simp only [orthogonalNormalizer, mem_inf, mem_comap, MulEquiv.coe_toMonoidHom,
    Submodule.mem_stabilizer_iff_forall_smul_mem, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun hk ↦ ?_
  simp only [TauCeti.toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup hk]

/-- An element of `N_K(𝔞)` carries `𝔞` onto itself under conjugation. -/
theorem smul_eq_of_mem_orthogonalNormalizer (hk : k ∈ G.orthogonalNormalizer 𝔞) :
    ConjAct.toConjAct k • 𝔞 = 𝔞 :=
  MulAction.mem_stabilizer_iff.1 (mem_comap.1 (mem_inf.1 hk).2)

/-- An element `k` of `N_K(𝔞)` also satisfies `k⁻¹ * H * k ∈ 𝔞` for every `H ∈ 𝔞`. -/
theorem inv_mul_mul_mem_of_mem_orthogonalNormalizer (hk : k ∈ G.orthogonalNormalizer 𝔞)
    {H : Matrix m m ℝ} (hH : H ∈ 𝔞) : ((k⁻¹ : GL m ℝ) : Matrix m m ℝ) * H * k ∈ 𝔞 := by
  have h := Submodule.smul_mem_pointwise_smul H (ConjAct.toConjAct k⁻¹) 𝔞 hH
  rw [smul_eq_of_mem_orthogonalNormalizer (inv_mem hk)] at h
  simpa [ConjAct.units_smul_def] using h

/-- `M = Z_K(s)` lies in the orthogonal part `K = G ⊓ unitarySubgroup (GL m ℝ)` of `G`. -/
theorem orthogonalCentralizer_le (G : Subgroup (GL m ℝ)) (s : Set (Matrix m m ℝ)) :
    G.orthogonalCentralizer s ≤ G ⊓ unitarySubgroup (GL m ℝ) :=
  inf_le_left

/-- `N_K(𝔞)` lies in the orthogonal part `K = G ⊓ unitarySubgroup (GL m ℝ)` of `G`. -/
theorem orthogonalNormalizer_le (G : Subgroup (GL m ℝ)) (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    G.orthogonalNormalizer 𝔞 ≤ G ⊓ unitarySubgroup (GL m ℝ) :=
  inf_le_left

/-- `N_K(𝔞)` is the orthogonal part of the conjugation stabilizer `G ⊓ 𝔞.conjStabilizer` of `𝔞`
in `G`. -/
theorem orthogonalNormalizer_eq_inf_conjStabilizer (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    G.orthogonalNormalizer 𝔞 = G ⊓ unitarySubgroup (GL m ℝ) ⊓ 𝔞.conjStabilizer := by
  rw [Submodule.conjStabilizer_eq_comap]
  rfl

/-- `N_K(𝔞)` lies in the conjugation stabilizer `G ⊓ 𝔞.conjStabilizer` of `𝔞` in `G`. -/
theorem orthogonalNormalizer_le_inf_conjStabilizer (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    G.orthogonalNormalizer 𝔞 ≤ G ⊓ 𝔞.conjStabilizer :=
  (orthogonalNormalizer_eq_inf_conjStabilizer G 𝔞).trans_le (inf_le_inf_right _ inf_le_left)

/-- `M = Z_K(𝔞)` lies in `N_K(𝔞)`. -/
theorem orthogonalCentralizer_le_orthogonalNormalizer (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) : G.orthogonalCentralizer 𝔞 ≤ G.orthogonalNormalizer 𝔞 := by
  intro k hk
  obtain ⟨hG, hu, hc⟩ := mem_orthogonalCentralizer.1 hk
  refine mem_orthogonalNormalizer.2 ⟨hG, hu, fun H hH ↦ ?_⟩
  rwa [(TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hu H).2 (hc H hH)]

/-- For `𝔞 = 0`, `M = Z_K(𝔞)` is the whole orthogonal part `K` of `G`. -/
@[simp]
theorem orthogonalCentralizer_singleton_zero (G : Subgroup (GL m ℝ)) :
    G.orthogonalCentralizer {0} = G ⊓ unitarySubgroup (GL m ℝ) := by
  ext k
  simp [mem_orthogonalCentralizer]

/-- **Transport of `M = Z_K(s)`**: for an orthogonal `k` in the normalizer of `G`, the group
`Z_K(k * s * k⁻¹)` is the conjugate of `Z_K(s)` by `k`. -/
theorem orthogonalCentralizer_smul (hk : k ∈ normalizer (G : Set (GL m ℝ)))
    (hu : k ∈ unitarySubgroup (GL m ℝ)) :
    G.orthogonalCentralizer (ConjAct.toConjAct k • s) =
      ConjAct.toConjAct k • G.orthogonalCentralizer s := by
  ext g
  rw [mem_conjAct_smul_iff, mem_orthogonalCentralizer, mem_orthogonalCentralizer,
    ← mem_normalizer_iff''.1 hk, mul_mem_cancel_right hu, mul_mem_cancel_left (inv_mem hu)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Set.image_smul, Set.forall_mem_image]
  refine forall₂_congr fun H _ ↦ ?_
  have h : (g : Matrix m m ℝ) =
      ConjAct.toConjAct k • ((k⁻¹ * g * k : GL m ℝ) : Matrix m m ℝ) := by
    simp [ConjAct.units_smul_def, mul_assoc]
  rw [h, TauCeti.commute_smul_smul_iff]

/-- **Transport of `N_K(𝔞)`**: for an orthogonal `k` in the normalizer of `G`, the group
`N_K(k * 𝔞 * k⁻¹)` is the conjugate of `N_K(𝔞)` by `k`. -/
theorem orthogonalNormalizer_smul (hk : k ∈ normalizer (G : Set (GL m ℝ)))
    (hu : k ∈ unitarySubgroup (GL m ℝ)) :
    G.orthogonalNormalizer (ConjAct.toConjAct k • 𝔞) =
      ConjAct.toConjAct k • G.orthogonalNormalizer 𝔞 := by
  ext g
  simp only [mem_conjAct_smul_iff, orthogonalNormalizer, mem_inf, mem_comap,
    MulEquiv.coe_toMonoidHom, MulAction.mem_stabilizer_iff, ← mem_normalizer_iff''.1 hk,
    mul_mem_cancel_right hu, mul_mem_cancel_left (inv_mem hu), map_mul, map_inv, mul_smul,
    inv_smul_eq_iff]

/-- For `𝔞 = 0`, `N_K(𝔞)` is the whole orthogonal part `K` of `G`. -/
@[simp]
theorem orthogonalNormalizer_bot (G : Subgroup (GL m ℝ)) :
    G.orthogonalNormalizer ⊥ = G ⊓ unitarySubgroup (GL m ℝ) := by
  ext k
  simp [mem_orthogonalNormalizer]

/-! ### The action of `N_K(𝔞)` on `𝔞` -/

variable (G 𝔞) in
/-- **The action of `N_K(𝔞)` on `𝔞`** by `H ↦ k * H * kᵀ`
(`Subgroup.coe_orthogonalNormalizerRepresentation_apply`): the conjugation action of `GL m ℝ` on
matrices, restricted to `N_K(𝔞)` and to the invariant subspace `𝔞`. -/
def orthogonalNormalizerRepresentation :
    Representation ℝ (G.orthogonalNormalizer 𝔞) 𝔞 :=
  (⟨𝔞, fun k H hH ↦ by
      have h := Submodule.smul_mem_pointwise_smul H (ConjAct.toConjAct (k : GL m ℝ)) 𝔞 hH
      rw [smul_eq_of_mem_orthogonalNormalizer k.property] at h
      simpa using h⟩ :
    Subrepresentation ((Representation.ofDistribMulAction ℝ (ConjAct (GL m ℝ))
      (Matrix m m ℝ)).comp
        (ConjAct.toConjAct.toMonoidHom.comp (G.orthogonalNormalizer 𝔞).subtype))).toRepresentation

@[simp]
theorem coe_orthogonalNormalizerRepresentation_apply (k : G.orthogonalNormalizer 𝔞) (H : 𝔞) :
    (G.orthogonalNormalizerRepresentation 𝔞 k H : Matrix m m ℝ) =
      ((k : GL m ℝ) : Matrix m m ℝ) * H * ((k : GL m ℝ) : Matrix m m ℝ)ᵀ := by
  rw [← TauCeti.toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup
    (mem_orthogonalNormalizer.1 k.property).2.1]
  simp [orthogonalNormalizerRepresentation, Subrepresentation.toRepresentation]

/-- The action of `k ∈ N_K(𝔞)` on `𝔞` is the conjugation action of `GL m ℝ` on matrices. -/
theorem coe_orthogonalNormalizerRepresentation_eq_smul (k : G.orthogonalNormalizer 𝔞) (H : 𝔞) :
    (G.orthogonalNormalizerRepresentation 𝔞 k H : Matrix m m ℝ) =
      ConjAct.toConjAct (k : GL m ℝ) • (H : Matrix m m ℝ) := by
  rw [coe_orthogonalNormalizerRepresentation_apply,
    TauCeti.toConjAct_smul_eq_mul_mul_transpose_of_mem_unitarySubgroup
      (mem_orthogonalNormalizer.1 k.property).2.1]

/-- The kernel of the action of `N_K(𝔞)` on `𝔞` is `M = Z_K(𝔞)`. -/
theorem ker_orthogonalNormalizerRepresentation (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    (G.orthogonalNormalizerRepresentation 𝔞).ker =
      (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞) := by
  ext k
  obtain ⟨hG, hu, -⟩ := mem_orthogonalNormalizer.1 k.property
  rw [MonoidHom.mem_ker, mem_subgroupOf, mem_orthogonalCentralizer]
  simp only [hG, hu, true_and]
  refine ⟨fun h H hH ↦ ?_, fun h ↦ LinearMap.ext fun H ↦ Subtype.ext ?_⟩
  · have hH' := congrArg Subtype.val (LinearMap.congr_fun h ⟨H, hH⟩)
    rw [coe_orthogonalNormalizerRepresentation_apply, one_apply_eq_self] at hH'
    exact (TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hu H).1 hH'
  · rw [coe_orthogonalNormalizerRepresentation_apply, one_apply_eq_self]
    exact (TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hu H).2
      (h H H.property)

variable (G 𝔞) in
/-- The action `H ↦ k * H * kᵀ` of `N_K(𝔞)` on `𝔞`, as a homomorphism to the group of linear
automorphisms of `𝔞`. As a representation it is `Subgroup.orthogonalNormalizerRepresentation`. -/
def orthogonalNormalizerToLinearEquiv : G.orthogonalNormalizer 𝔞 →* 𝔞 ≃ₗ[ℝ] 𝔞 :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ 𝔞).toMonoidHom.comp
    (G.orthogonalNormalizerRepresentation 𝔞).asGroupHom

@[simp]
theorem coe_orthogonalNormalizerToLinearEquiv (k : G.orthogonalNormalizer 𝔞) :
    (G.orthogonalNormalizerToLinearEquiv 𝔞 k : 𝔞 →ₗ[ℝ] 𝔞) =
      G.orthogonalNormalizerRepresentation 𝔞 k := by
  simp [orthogonalNormalizerToLinearEquiv, Representation.asGroupHom_apply]

@[simp]
theorem orthogonalNormalizerToLinearEquiv_apply (k : G.orthogonalNormalizer 𝔞) (H : 𝔞) :
    G.orthogonalNormalizerToLinearEquiv 𝔞 k H = G.orthogonalNormalizerRepresentation 𝔞 k H :=
  LinearMap.congr_fun (coe_orthogonalNormalizerToLinearEquiv k) H

/-- The action of `k ∈ N_K(𝔞)` on `𝔞` is conjugation by `k`, stated without an inverse or a
transpose: `k * H = H' * k` for the image `H'` of `H`. -/
theorem semiconjBy_orthogonalNormalizerToLinearEquiv (k : G.orthogonalNormalizer 𝔞) (H : 𝔞) :
    SemiconjBy ((k : GL m ℝ) : Matrix m m ℝ) H (G.orthogonalNormalizerToLinearEquiv 𝔞 k H) := by
  rw [orthogonalNormalizerToLinearEquiv_apply, coe_orthogonalNormalizerRepresentation_apply,
    ← TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup
      (mem_orthogonalNormalizer.1 k.property).2.1]
  exact Units.mk_semiconjBy _ _

/-- An element `k` of `N_K(𝔞)` fixes `H ∈ 𝔞` if and only if it commutes with `H`. -/
theorem orthogonalNormalizerToLinearEquiv_apply_eq_self_iff {k : G.orthogonalNormalizer 𝔞} {H : 𝔞} :
    G.orthogonalNormalizerToLinearEquiv 𝔞 k H = H ↔ Commute ((k : GL m ℝ) : Matrix m m ℝ) H := by
  rw [← TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup
    (mem_orthogonalNormalizer.1 k.property).2.1, Subtype.ext_iff,
    orthogonalNormalizerToLinearEquiv_apply, coe_orthogonalNormalizerRepresentation_apply]

/-- The elements of `N_K(𝔞)` acting trivially on `𝔞` are those of `M = Z_K(𝔞)`. -/
theorem ker_orthogonalNormalizerToLinearEquiv (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) : (G.orthogonalNormalizerToLinearEquiv 𝔞).ker =
      (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞) := by
  rw [← ker_orthogonalNormalizerRepresentation]
  ext k
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← coe_orthogonalNormalizerToLinearEquiv,
    ← LinearEquiv.toLinearMap_inj, LinearEquiv.coe_toLinearMap_one, Module.End.one_eq_id]

/-- An element of `N_K(𝔞)` acts trivially on `𝔞` if and only if it lies in `M = Z_K(𝔞)`. -/
theorem orthogonalNormalizerToLinearEquiv_eq_one_iff {k : G.orthogonalNormalizer 𝔞} :
    G.orthogonalNormalizerToLinearEquiv 𝔞 k = 1 ↔ (k : GL m ℝ) ∈ G.orthogonalCentralizer 𝔞 := by
  rw [← MonoidHom.mem_ker, ker_orthogonalNormalizerToLinearEquiv, mem_subgroupOf]

/-- `M = Z_K(𝔞)` is a normal subgroup of `N_K(𝔞)`. -/
instance normal_orthogonalCentralizer_subgroupOf (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    ((G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞)).Normal :=
  ker_orthogonalNormalizerRepresentation G 𝔞 ▸ MonoidHom.normal_ker _

variable (G 𝔞) in
/-- **The action of the quotient `N_K(𝔞) / M` on `𝔞`**, induced by
`Subgroup.orthogonalNormalizerRepresentation`; it is faithful
(`Subgroup.orthogonalWeylRepresentation_injective`).

Let `G` be a closed self-adjoint linear group with finitely many components and `𝔞` maximal abelian
in the symmetric part of its Lie algebra. Then the image of this action contains the Weyl group
`W(Σ)` of the restricted roots (`Subgroup.restrictedWeylGroup`), and is equal to it if and only if
`G` satisfies the component condition `Subgroup.LinearComponentCondition`
(`Subgroup.IsMaximalAbelianSymmetric.linearComponentCondition_iff_range_eq`). The image of the
elements of the identity component of `K` is always `W(Σ)`
(`Subgroup.IsMaximalAbelianSymmetric.restrictedWeylGroupEquiv`). -/
def orthogonalWeylRepresentation :
    Representation ℝ
      (G.orthogonalNormalizer 𝔞 ⧸ (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞))
      𝔞 :=
  QuotientGroup.lift _ (G.orthogonalNormalizerRepresentation 𝔞)
    (ker_orthogonalNormalizerRepresentation G 𝔞).ge

@[simp]
theorem orthogonalWeylRepresentation_mk (k : G.orthogonalNormalizer 𝔞) :
    G.orthogonalWeylRepresentation 𝔞 (k : G.orthogonalNormalizer 𝔞 ⧸
        (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞)) =
      G.orthogonalNormalizerRepresentation 𝔞 k :=
  QuotientGroup.lift_mk _ _ _

/-- The quotient `N_K(𝔞) / M` acts faithfully on `𝔞`. -/
theorem orthogonalWeylRepresentation_injective (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    Function.Injective (G.orthogonalWeylRepresentation 𝔞) := by
  refine (injective_iff_map_eq_one _).2 fun w hw ↦ ?_
  induction w using QuotientGroup.induction_on with
  | H k =>
    rw [orthogonalWeylRepresentation_mk] at hw
    rw [QuotientGroup.eq_one_iff, ← ker_orthogonalNormalizerRepresentation]
    exact hw

/-! ### Closedness and compactness -/

/-- For closed `G`, `M = Z_K(s)` is closed in `GL m ℝ`. -/
theorem isClosed_orthogonalCentralizer (hG : IsClosed (G : Set (GL m ℝ)))
    (s : Set (Matrix m m ℝ)) : IsClosed (G.orthogonalCentralizer s : Set (GL m ℝ)) := by
  have heq : (G.orthogonalCentralizer s : Set (GL m ℝ)) = (G : Set (GL m ℝ)) ∩
      (unitarySubgroup (GL m ℝ) : Set (GL m ℝ)) ∩
        ⋂ H ∈ s, {k : GL m ℝ | (k : Matrix m m ℝ) * H = H * k} := by
    ext k
    simp [mem_orthogonalCentralizer, Commute, SemiconjBy, and_assoc]
  rw [heq]
  exact (hG.inter Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.isClosed).inter
    (isClosed_biInter fun H _ ↦ isClosed_eq (Units.continuous_val.mul continuous_const)
      (continuous_const.mul Units.continuous_val))

/-- For closed `G`, `N_K(𝔞)` is closed in `GL m ℝ`. -/
theorem isClosed_orthogonalNormalizer (hG : IsClosed (G : Set (GL m ℝ)))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    IsClosed (G.orthogonalNormalizer 𝔞 : Set (GL m ℝ)) := by
  have heq : (G.orthogonalNormalizer 𝔞 : Set (GL m ℝ)) = (G : Set (GL m ℝ)) ∩
      (unitarySubgroup (GL m ℝ) : Set (GL m ℝ)) ∩
        ⋂ H ∈ 𝔞, (fun k : GL m ℝ ↦ (k : Matrix m m ℝ) * H * (k : Matrix m m ℝ)ᵀ) ⁻¹'
          (𝔞 : Set (Matrix m m ℝ)) := by
    ext k
    simp [mem_orthogonalNormalizer, and_assoc]
  rw [heq]
  exact (hG.inter Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.isClosed).inter
    (isClosed_biInter fun H _ ↦ (Submodule.isClosed_of_finiteDimensional 𝔞).preimage
      ((Units.continuous_val.mul continuous_const).mul
        Units.continuous_val.matrix_transpose))

/-- For closed `G`, `M = Z_K(s)` is compact. -/
theorem isCompact_orthogonalCentralizer (hG : IsClosed (G : Set (GL m ℝ)))
    (s : Set (Matrix m m ℝ)) : IsCompact (G.orthogonalCentralizer s : Set (GL m ℝ)) :=
  Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.of_isClosed_subset
    (isClosed_orthogonalCentralizer hG s) ((orthogonalCentralizer_le G s).trans inf_le_right)

/-- For closed `G`, `N_K(𝔞)` is compact. -/
theorem isCompact_orthogonalNormalizer (hG : IsClosed (G : Set (GL m ℝ)))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    IsCompact (G.orthogonalNormalizer 𝔞 : Set (GL m ℝ)) :=
  Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.of_isClosed_subset
    (isClosed_orthogonalNormalizer hG 𝔞) ((orthogonalNormalizer_le G 𝔞).trans inf_le_right)

end Subgroup
