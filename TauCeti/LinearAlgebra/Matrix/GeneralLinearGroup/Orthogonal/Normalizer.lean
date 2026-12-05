/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Algebra.Module.Submodule.GroupAction
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The orthogonal centralizer and normalizer of a subspace of matrices

Let `G` be a subgroup of `GL m 𝕜` over a field `𝕜`, let `K = G ∩ O(m)` be its orthogonal part,
the elements `k` with `kᵀ k = 1`, and let `𝔞` be a subspace of `Matrix m m 𝕜`. This file defines

* the **orthogonal centralizer** `Z_K(𝔞) = G.orthogonalCentralizer 𝔞`, the elements of `K`
  commuting with every element of `𝔞`, and
* the **orthogonal normalizer** `N_K(𝔞) = G.orthogonalNormalizer 𝔞`, the elements `k` of `K` with
  `k 𝔞 kᵀ = 𝔞`.

For a closed subgroup `G` of `GL m ℝ` stable under transposition, with Cartan involution
`g ↦ (gᵀ)⁻¹` whose fixed group is `K`, and a maximal abelian subspace `𝔞` of the symmetric part of
its Lie algebra, these are Knapp's groups `M = Z_K(𝔞)` and `M' = N_K(𝔞)`, and `N_K(𝔞) / Z_K(𝔞)` is
the restricted Weyl group `W(G, A)`: `M` is the group from which the minimal parabolic subgroup
`P = M A N` is built, and `N_K(𝔞)` supplies the representatives of the Bruhat cells `P k P`. The
definitions here need neither maximality of `𝔞` nor any property of `G`.

Since `𝔞` is finite-dimensional, an orthogonal `k` with `k H kᵀ ∈ 𝔞` for every `H ∈ 𝔞` already
satisfies `k 𝔞 kᵀ = 𝔞` (`Subgroup.mem_orthogonalNormalizer_iff`), so the normalizer is defined as
the stabilizer of `𝔞` under the conjugation action `ConjAct (GL m 𝕜)` and is a subgroup. Each
`k ∈ N_K(𝔞)` acts on `𝔞` by the linear automorphism `H ↦ k H kᵀ`
(`Subgroup.orthogonalNormalizerConj`), with kernel `Z_K(𝔞)`; hence `Z_K(𝔞)` is normal in
`N_K(𝔞)` and the quotient `N_K(𝔞) / Z_K(𝔞)` acts faithfully on `𝔞`
(`Subgroup.orthogonalNormalizerQuotientConj_injective`). For `𝔞 = 0` both groups are `K`. The
centralizer needs no division, and is defined over any commutative semiring. Over
`ℝ`, when `G` is closed, both groups are compact, being closed in the compact group `O(m)`.

For `G = GL n ℝ` and the diagonal matrices, the same groups defined through the positive
diagonal group instead of its Lie algebra are `TauCeti.unitaryCentralizerPosDiagonal` and
`TauCeti.unitaryNormalizerPosDiagonal`, whose quotient is the symmetric group.

## Main definitions

* `Subgroup.orthogonalCentralizer`: the orthogonal centralizer `Z_K(𝔞)`.
* `Subgroup.orthogonalNormalizer`: the orthogonal normalizer `N_K(𝔞)`.
* `Subgroup.orthogonalNormalizerConj`: the action `k ↦ (H ↦ k H kᵀ)` of `N_K(𝔞)` on `𝔞`.
* `Subgroup.orthogonalNormalizerQuotientConj`: the induced action of `N_K(𝔞) / Z_K(𝔞)` on `𝔞`.

## Main results

* `Subgroup.mem_orthogonalCentralizer_iff`, `Subgroup.mem_orthogonalNormalizer_iff`: the
  membership criteria.
* `Subgroup.ker_orthogonalNormalizerConj`: the kernel of the action on `𝔞` is `Z_K(𝔞)`; so
  `Z_K(𝔞)` is normal in `N_K(𝔞)`.
* `Subgroup.orthogonalNormalizerQuotientConj_injective`: `N_K(𝔞) / Z_K(𝔞)` acts faithfully
  on `𝔞`.
* `Subgroup.isCompact_orthogonalCentralizer`, `Subgroup.isCompact_orthogonalNormalizer`: over `ℝ`
  both groups are compact when `G` is closed.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VI, Section 5 (the groups `M = Z_K(𝔞)`, `M' = N_K(𝔞)` and the Weyl
  group `W(G, A) = M' / M`), and Chapter VII, Section 2 (the same groups for reductive groups).
-/

public section

open Matrix Pointwise TauCeti

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m]

section CommSemiring

variable {R : Type*} [CommSemiring R]

variable (G : Subgroup (GL m R)) (𝔞 : Submodule R (Matrix m m R)) in
/-- The **orthogonal centralizer** `Z_K(𝔞)` of a subspace `𝔞` of matrices in a subgroup `G` of
`GL m R`: the elements `k` of `G` with `kᵀ k = 1` commuting with every element of `𝔞`. -/
def orthogonalCentralizer : Subgroup (GL m R) :=
  G ⊓ GLOrthogonal m R ⊓ (Submonoid.centralizer (𝔞 : Set (Matrix m m R))).units

variable {G : Subgroup (GL m R)} {𝔞 : Submodule R (Matrix m m R)} {k : GL m R}

/-- An element lies in `Z_K(𝔞)` exactly when it lies in `G`, is orthogonal and commutes with
every element of `𝔞`. -/
theorem mem_orthogonalCentralizer_iff :
    k ∈ G.orthogonalCentralizer 𝔞 ↔ k ∈ G ∧ (k : Matrix m m R)ᵀ * k = 1 ∧
      ∀ H ∈ 𝔞, (k : Matrix m m R) * H = H * k := by
  rw [orthogonalCentralizer, mem_inf, mem_inf, GLOrthogonal.mem_iff,
    Submonoid.mem_units_centralizer_iff, Submonoid.mem_centralizer_iff, and_assoc]
  simp only [SetLike.mem_coe, eq_comm (a := _ * (k : Matrix m m R))]

/-- The orthogonal centralizer lies in `G` and in the orthogonal group. -/
theorem orthogonalCentralizer_le_inf : G.orthogonalCentralizer 𝔞 ≤ G ⊓ GLOrthogonal m R :=
  inf_le_left

/-- For the zero subspace, the orthogonal centralizer is the whole orthogonal part of `G`. -/
@[simp]
theorem orthogonalCentralizer_bot :
    G.orthogonalCentralizer ⊥ = G ⊓ GLOrthogonal m R := by
  ext k
  rw [mem_orthogonalCentralizer_iff, mem_inf, GLOrthogonal.mem_iff]
  simp

/-- The orthogonal centralizer of a subspace in a closed subgroup is closed. -/
theorem isClosed_orthogonalCentralizer [TopologicalSpace R] [IsTopologicalSemiring R]
    [T2Space R] (hG : IsClosed (G : Set (GL m R))) :
    IsClosed (G.orthogonalCentralizer 𝔞 : Set (GL m R)) := by
  have h : (G.orthogonalCentralizer 𝔞 : Set (GL m R)) =
      ((G : Set (GL m R)) ∩ GLOrthogonal m R) ∩
        ⋂ H ∈ 𝔞, {k : GL m R | (k : Matrix m m R) * H = H * k} := by
    ext k
    simp only [SetLike.mem_coe, mem_orthogonalCentralizer_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, GLOrthogonal.mem_iff, and_assoc]
  rw [h]
  exact (hG.inter GLOrthogonal.isClosed).inter <| isClosed_biInter fun H _ ↦
    isClosed_eq (Units.continuous_val.matrix_mul continuous_const)
      (continuous_const.matrix_mul Units.continuous_val)

end CommSemiring

section Field

variable {𝕜 : Type*} [Field 𝕜]

section Defs

variable (G : Subgroup (GL m 𝕜)) (𝔞 : Submodule 𝕜 (Matrix m m 𝕜))

/-- The **orthogonal normalizer** `N_K(𝔞)` of a subspace `𝔞` of matrices in a subgroup `G` of
`GL m 𝕜`: the elements `k` of `G` with `kᵀ k = 1` and `k 𝔞 k⁻¹ = 𝔞`. It is the stabilizer of `𝔞`
under conjugation, intersected with `G` and the orthogonal group; see
`Subgroup.mem_orthogonalNormalizer_iff` for the elementwise criterion. -/
def orthogonalNormalizer : Subgroup (GL m 𝕜) :=
  G ⊓ GLOrthogonal m 𝕜 ⊓
    (MulAction.stabilizer (ConjAct (GL m 𝕜)) 𝔞).comap ConjAct.toConjAct.toMonoidHom

end Defs

variable {G : Subgroup (GL m 𝕜)} {𝔞 : Submodule 𝕜 (Matrix m m 𝕜)} {k : GL m 𝕜}

/-- Conjugation by an element of `N_K(𝔞)` maps `𝔞` into itself. -/
theorem mul_mul_coe_inv_mem_of_mem_orthogonalNormalizer (hk : k ∈ G.orthogonalNormalizer 𝔞)
    {H : Matrix m m 𝕜} (hH : H ∈ 𝔞) :
    (k : Matrix m m 𝕜) * H * ((k⁻¹ : GL m 𝕜) : Matrix m m 𝕜) ∈ 𝔞 := by
  simpa [ConjAct.units_smul_def] using
    Submodule.mem_stabilizer_iff_forall_smul_mem.1 (mem_comap.1 (mem_inf.1 hk).2) H hH

/-- An element lies in `N_K(𝔞)` exactly when it lies in `G`, is orthogonal and conjugates every
element of `𝔞` into `𝔞`: `k H kᵀ ∈ 𝔞` for `H ∈ 𝔞`. Since `𝔞` is finite-dimensional, this forces
`k 𝔞 kᵀ = 𝔞`. -/
theorem mem_orthogonalNormalizer_iff :
    k ∈ G.orthogonalNormalizer 𝔞 ↔ k ∈ G ∧ (k : Matrix m m 𝕜)ᵀ * k = 1 ∧
      ∀ H ∈ 𝔞, (k : Matrix m m 𝕜) * H * (k : Matrix m m 𝕜)ᵀ ∈ 𝔞 := by
  refine ⟨fun hk ↦ ?_, fun ⟨hG, hO, hH⟩ ↦ ?_⟩
  · have hK := (mem_inf.1 hk).1
    refine ⟨hK.1, GLOrthogonal.mem_iff.1 hK.2, fun H hH ↦ ?_⟩
    rw [← GLOrthogonal.coe_inv hK.2]
    exact mul_mul_coe_inv_mem_of_mem_orthogonalNormalizer hk hH
  · have hinv : ((k⁻¹ : GL m 𝕜) : Matrix m m 𝕜) = (k : Matrix m m 𝕜)ᵀ :=
      GLOrthogonal.coe_inv (GLOrthogonal.mem_iff.2 hO)
    refine mem_inf.2 ⟨mem_inf.2 ⟨hG, GLOrthogonal.mem_iff.2 hO⟩, mem_comap.2 <|
      Submodule.mem_stabilizer_iff_forall_smul_mem.2 fun H h ↦ ?_⟩
    simpa [ConjAct.units_smul_def, hinv] using hH H h

/-- The orthogonal normalizer lies in `G` and in the orthogonal group. -/
theorem orthogonalNormalizer_le_inf : G.orthogonalNormalizer 𝔞 ≤ G ⊓ GLOrthogonal m 𝕜 :=
  inf_le_left

/-- The orthogonal centralizer of a subspace lies in its orthogonal normalizer. -/
theorem orthogonalCentralizer_le_orthogonalNormalizer :
    G.orthogonalCentralizer 𝔞 ≤ G.orthogonalNormalizer 𝔞 := by
  intro k hk
  obtain ⟨hG, hO, hc⟩ := mem_orthogonalCentralizer_iff.1 hk
  refine mem_orthogonalNormalizer_iff.2 ⟨hG, hO, fun H hH ↦ ?_⟩
  rwa [hc H hH, Matrix.mul_assoc, mul_eq_one_comm.1 hO, Matrix.mul_one]

/-- For the zero subspace, the orthogonal normalizer is the whole orthogonal part of `G`. -/
@[simp]
theorem orthogonalNormalizer_bot :
    G.orthogonalNormalizer ⊥ = G ⊓ GLOrthogonal m 𝕜 := by
  ext k
  rw [mem_orthogonalNormalizer_iff, mem_inf, GLOrthogonal.mem_iff]
  simp

section Conj

variable (G 𝔞)

/-- The action of the orthogonal normalizer `N_K(𝔞)` on `𝔞` by conjugation `H ↦ k H kᵀ`, as a
group homomorphism into the linear automorphisms of `𝔞`. -/
noncomputable def orthogonalNormalizerConj : G.orthogonalNormalizer 𝔞 →* (𝔞 ≃ₗ[𝕜] 𝔞) :=
  𝔞.restrictLinearEquivHom
    (MonoidHom.mk' (fun k ↦ (GeneralLinearGroup.innerAut (k : GL m 𝕜)).toLinearEquiv)
      fun _ _ ↦ LinearEquiv.ext fun _ ↦ by simp [Matrix.mul_assoc])
    fun k H hH ↦ by
      simpa using mul_mul_coe_inv_mem_of_mem_orthogonalNormalizer k.property hH

variable {G 𝔞}

/-- The element `k` of `N_K(𝔞)` acts on `H ∈ 𝔞` by `H ↦ k H kᵀ`. -/
@[simp]
theorem coe_orthogonalNormalizerConj_apply (k : G.orthogonalNormalizer 𝔞) (H : 𝔞) :
    (orthogonalNormalizerConj G 𝔞 k H : Matrix m m 𝕜) =
      ((k : GL m 𝕜) : Matrix m m 𝕜) * H * ((k : GL m 𝕜) : Matrix m m 𝕜)ᵀ := by
  simp [orthogonalNormalizerConj,
    GLOrthogonal.coe_inv (orthogonalNormalizer_le_inf k.property).2]

/-- The kernel of the action of `N_K(𝔞)` on `𝔞` is `Z_K(𝔞)`. -/
theorem ker_orthogonalNormalizerConj :
    (orthogonalNormalizerConj G 𝔞).ker =
      (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞) := by
  ext k
  have hO : ((k : GL m 𝕜) : Matrix m m 𝕜)ᵀ * (k : GL m 𝕜) = 1 :=
    GLOrthogonal.mem_iff.1 (orthogonalNormalizer_le_inf k.property).2
  have hO' : ((k : GL m 𝕜) : Matrix m m 𝕜) * ((k : GL m 𝕜) : Matrix m m 𝕜)ᵀ = 1 :=
    mul_eq_one_comm.1 hO
  rw [MonoidHom.mem_ker, mem_subgroupOf, mem_orthogonalCentralizer_iff, LinearEquiv.ext_iff]
  simp only [one_apply_eq_self, Subtype.ext_iff, coe_orthogonalNormalizerConj_apply,
    Subtype.forall]
  refine ⟨fun h ↦ ⟨(orthogonalNormalizer_le_inf k.property).1, hO, fun H hH ↦ ?_⟩,
    fun ⟨_, _, h⟩ H hH ↦ ?_⟩
  · have h' := congrArg (· * ((k : GL m 𝕜) : Matrix m m 𝕜)) (h H hH)
    rwa [Matrix.mul_assoc _ _ ((k : GL m 𝕜) : Matrix m m 𝕜), hO, Matrix.mul_one] at h'
  · rw [h H hH, Matrix.mul_assoc, hO', Matrix.mul_one]

/-- An element of `N_K(𝔞)` acts trivially on `𝔞` exactly when it lies in `Z_K(𝔞)`. -/
theorem orthogonalNormalizerConj_eq_one_iff (k : G.orthogonalNormalizer 𝔞) :
    orthogonalNormalizerConj G 𝔞 k = 1 ↔ (k : GL m 𝕜) ∈ G.orthogonalCentralizer 𝔞 := by
  rw [← MonoidHom.mem_ker, ker_orthogonalNormalizerConj, mem_subgroupOf]

/-- The orthogonal centralizer `Z_K(𝔞)` is normal in the orthogonal normalizer `N_K(𝔞)`. -/
instance normal_orthogonalCentralizer_subgroupOf_orthogonalNormalizer :
    ((G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞)).Normal := by
  rw [← ker_orthogonalNormalizerConj]
  infer_instance

variable (G 𝔞)

/-- The action of the quotient `N_K(𝔞) / Z_K(𝔞)` on `𝔞` by conjugation `H ↦ k H kᵀ`. For a
maximal abelian subspace `𝔞` of the symmetric part of the Lie algebra of a self-adjoint real
matrix group, this quotient is the restricted Weyl group. -/
noncomputable def orthogonalNormalizerQuotientConj :
    G.orthogonalNormalizer 𝔞 ⧸ (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞)
      →* (𝔞 ≃ₗ[𝕜] 𝔞) :=
  QuotientGroup.lift _ (orthogonalNormalizerConj G 𝔞) ker_orthogonalNormalizerConj.ge

variable {G 𝔞}

/-- The class of `k` acts on `𝔞` as `k` does. -/
@[simp]
theorem orthogonalNormalizerQuotientConj_mk (k : G.orthogonalNormalizer 𝔞) :
    orthogonalNormalizerQuotientConj G 𝔞 (k : G.orthogonalNormalizer 𝔞 ⧸
        (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞)) =
      orthogonalNormalizerConj G 𝔞 k :=
  QuotientGroup.lift_mk _ _ k

/-- The quotient `N_K(𝔞) / Z_K(𝔞)` acts faithfully on `𝔞`. -/
theorem orthogonalNormalizerQuotientConj_injective :
    Function.Injective (orthogonalNormalizerQuotientConj G 𝔞) := by
  rw [← MonoidHom.ker_eq_bot_iff, orthogonalNormalizerQuotientConj, QuotientGroup.ker_lift,
    ker_orthogonalNormalizerConj, QuotientGroup.map_mk'_self]

end Conj

end Field

section Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {G : Subgroup (GL m 𝕜)}
  {𝔞 : Submodule 𝕜 (Matrix m m 𝕜)}

/-- The orthogonal normalizer of a subspace in a closed subgroup is closed. -/
theorem isClosed_orthogonalNormalizer (hG : IsClosed (G : Set (GL m 𝕜))) :
    IsClosed (G.orthogonalNormalizer 𝔞 : Set (GL m 𝕜)) := by
  have h : (G.orthogonalNormalizer 𝔞 : Set (GL m 𝕜)) =
      ((G : Set (GL m 𝕜)) ∩ GLOrthogonal m 𝕜) ∩
        ⋂ H ∈ 𝔞, (fun k : GL m 𝕜 ↦ (k : Matrix m m 𝕜) * H * (k : Matrix m m 𝕜)ᵀ) ⁻¹' 𝔞 := by
    ext k
    simp only [SetLike.mem_coe, mem_orthogonalNormalizer_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, GLOrthogonal.mem_iff, and_assoc]
  rw [h]
  exact (hG.inter GLOrthogonal.isClosed).inter <| isClosed_biInter fun H _ ↦
    𝔞.isClosed_of_finiteDimensional.preimage
      ((Units.continuous_val.matrix_mul continuous_const).matrix_mul
        Units.continuous_val.matrix_transpose)

end Topology

section Real

variable {G : Subgroup (GL m ℝ)} {𝔞 : Submodule ℝ (Matrix m m ℝ)}

/-- Over `ℝ`, the orthogonal centralizer of a subspace in a closed subgroup is compact: it is
closed in the compact orthogonal group. -/
theorem isCompact_orthogonalCentralizer (hG : IsClosed (G : Set (GL m ℝ))) :
    IsCompact (G.orthogonalCentralizer 𝔞 : Set (GL m ℝ)) :=
  (GLOrthogonal.eq_unitarySubgroup (n := m) (R := ℝ) ▸
      Matrix.GeneralLinearGroup.isCompact_unitarySubgroup).of_isClosed_subset
    (isClosed_orthogonalCentralizer hG) fun _ hk ↦ (orthogonalCentralizer_le_inf hk).2

/-- Over `ℝ`, the orthogonal normalizer of a subspace in a closed subgroup is compact: it is
closed in the compact orthogonal group. -/
theorem isCompact_orthogonalNormalizer (hG : IsClosed (G : Set (GL m ℝ))) :
    IsCompact (G.orthogonalNormalizer 𝔞 : Set (GL m ℝ)) :=
  (GLOrthogonal.eq_unitarySubgroup (n := m) (R := ℝ) ▸
      Matrix.GeneralLinearGroup.isCompact_unitarySubgroup).of_isClosed_subset
    (isClosed_orthogonalNormalizer hG) fun _ hk ↦ (orthogonalNormalizer_le_inf hk).2

end Real

end Subgroup
