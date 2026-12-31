/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Units.Conjugation
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.ComponentCondition
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The normalizer of a maximal abelian subspace in a self-adjoint linear group

Let `G` be a subgroup of `GL m ℝ` stable under transposition and containing the line
`t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G` (for instance a closed
transpose-stable subgroup with finitely many components), and let `𝔞` be a maximal abelian
subspace of the symmetric part of its Lie algebra. Write `K = G ⊓ unitarySubgroup (GL m ℝ)`,
`M = G.orthogonalCentralizer 𝔞`, `N_K(𝔞) = G.orthogonalNormalizer 𝔞`, `P = G.minimalParabolic 𝔞 H₀`
for some `H₀ ∈ 𝔞`, and

* `N_G(𝔞) = G ⊓ 𝔞.conjStabilizer`, the elements `g ∈ G` with `g * 𝔞 * g⁻¹ = 𝔞`; by finite dimension
  `g * 𝔞 * g⁻¹ ⊆ 𝔞` suffices (`Submodule.mem_conjStabilizer_iff_forall_mul_mul_inv_mem`).

This file shows that `N_G(𝔞) = N_K(𝔞) * exp 𝔞`, without any connectedness assumption: if
`g * H * g⁻¹` lies in `𝔞` for every `H ∈ 𝔞`, it is symmetric, so `gᵀ * g` commutes with `𝔞`, and
the polar factors of `g` are an element of `N_K(𝔞)` and the exponential of an element of `𝔞`. The
centralizer of `𝔞` in `G` is `M * exp 𝔞`
(`Subgroup.IsMaximalAbelianSymmetric.exists_mul_expUnit_eq_iff_forall_commute`), so the action of
`N_G(𝔞)` on `𝔞` by conjugation factors through that of `N_K(𝔞)`.

It follows that `P ∩ N_G(𝔞)` is the centralizer of `𝔞` in `G`, hence normal in `N_G(𝔞)`, and that
the inclusion `N_K(𝔞) ≤ N_G(𝔞)` induces an isomorphism `N_K(𝔞) / M ≃* N_G(𝔞) / (P ∩ N_G(𝔞))`. When
`H₀` is regular, `P` and `N_G(𝔞)` generate `G`, by the Bruhat decomposition. Under the component
condition (`Subgroup.LinearComponentCondition`) the quotient `N_G(𝔞) / (P ∩ N_G(𝔞))` is the Weyl
group `W(Σ)` of the restricted roots, acting on `𝔞` by conjugation. These are the properties of the
pair `(P, N_G(𝔞))` asked of the subgroups `B` and `N` of a Tits system (`TauCeti.TitsSystem`) that
do not involve the simple reflections.

For `G = O(1, 1)` the element `diag(1, -1)` lies in `N_K(𝔞)` but not in `M`, so
`N_G(𝔞) / (P ∩ N_G(𝔞))` has order two while `W(Σ)` is trivial: without the component condition the
quotient can be larger than `W(Σ)`.

## Main results

In the namespace `Subgroup.IsMaximalAbelianSymmetric`:

* `exists_mul_expUnit_eq_iff_mem_conjStabilizer`: `N_G(𝔞) = N_K(𝔞) * exp 𝔞`.
* `mem_minimalParabolic_inf_conjStabilizer_iff`: `P ∩ N_G(𝔞)` is the centralizer of `𝔞` in `G`.
* `normal_minimalParabolic_subgroupOf`: `P ∩ N_G(𝔞)` is normal in `N_G(𝔞)`.
* `closure_minimalParabolic_union_inf_conjStabilizer`: for regular `H₀` and closed `G`, `P` and
  `N_G(𝔞)` generate `G`.
* `conjStabilizerQuotientMulEquiv`: `N_G(𝔞) / (P ∩ N_G(𝔞)) ≃* N_K(𝔞) / M`.
* `conjStabilizerQuotientMulEquivRestrictedWeylGroup`: under the component condition,
  `N_G(𝔞) / (P ∩ N_G(𝔞)) ≃* W(Σ)`, the class of `n` acting by `H ↦ n * H * n⁻¹`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VI §5 and Ch. VII §§2, 4.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m]
  {G : Subgroup (GL m ℝ)} {𝔞 : Submodule ℝ (Matrix m m ℝ)} {H₀ : Matrix m m ℝ}

/-- `N_K(𝔞)` is the orthogonal part of `N_G(𝔞) = G ⊓ 𝔞.conjStabilizer`. -/
theorem orthogonalNormalizer_eq_inf_conjStabilizer (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    G.orthogonalNormalizer 𝔞 = G ⊓ unitarySubgroup (GL m ℝ) ⊓ 𝔞.conjStabilizer := by
  ext k
  simp only [mem_orthogonalNormalizer, mem_inf,
    Submodule.mem_conjStabilizer_iff_forall_mul_mul_inv_mem, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun hk ↦ ?_
  simp only [TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup hk]

/-- `N_K(𝔞)` lies in `N_G(𝔞) = G ⊓ 𝔞.conjStabilizer`. -/
theorem orthogonalNormalizer_le_inf_conjStabilizer (G : Subgroup (GL m ℝ))
    (𝔞 : Submodule ℝ (Matrix m m ℝ)) :
    G.orthogonalNormalizer 𝔞 ≤ G ⊓ 𝔞.conjStabilizer := by
  rw [orthogonalNormalizer_eq_inf_conjStabilizer]
  exact inf_le_inf_right _ inf_le_left

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-- The exponential of an element of `𝔞` lies in `N_G(𝔞)`. -/
theorem expUnit_mem_conjStabilizer {H : Matrix m m ℝ} (hH : H ∈ 𝔞) :
    TauCeti.expUnit H ∈ 𝔞.conjStabilizer :=
  Submodule.mem_conjStabilizer_of_forall_commute fun H' hH' ↦ by
    rw [TauCeti.expUnit_coe]
    exact (h𝔞.commute H hH H' hH').exp_left

/-- **`N_G(𝔞) = N_K(𝔞) * exp 𝔞`**: for a subgroup `G` of `GL m ℝ` stable under transposition and
containing the line `t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`, and a maximal
abelian subspace `𝔞` of the symmetric part of its Lie algebra, an element `z ∈ G` normalizes `𝔞` if
and only if it is `k * exp H` with `k ∈ N_K(𝔞) = G.orthogonalNormalizer 𝔞` and `H ∈ 𝔞`. -/
theorem exists_mul_expUnit_eq_iff_mem_conjStabilizer (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) {z : GL m ℝ} (hz : z ∈ G) :
    (∃ k ∈ G.orthogonalNormalizer 𝔞, ∃ H ∈ 𝔞, k * TauCeti.expUnit H = z) ↔
      z ∈ 𝔞.conjStabilizer := by
  refine ⟨?_, fun hzN ↦ ?_⟩
  · rintro ⟨k, hk, H, hH, rfl⟩
    exact mul_mem (orthogonalNormalizer_le_inf_conjStabilizer G 𝔞 hk).2
      (h𝔞.expUnit_mem_conjStabilizer hH)
  have hconj := Submodule.mem_conjStabilizer_iff_forall_mul_mul_inv_mem.1 hzN
  set a : Matrix m m ℝ := ↑z
  set b : Matrix m m ℝ := ↑z⁻¹
  have hba : b * a = 1 := z.inv_mul
  -- `z * H * z⁻¹ ∈ 𝔞` is symmetric, so `zᵀ * z` commutes with `H`.
  have hzz (H) (hH : H ∈ 𝔞) : Commute (star a * a) H := by
    have hs := (h𝔞.isSelfAdjoint (hconj H hH)).star_eq
    have hstar1 : star a * star b = 1 := by rw [← star_mul, hba, star_one]
    calc star a * a * H = star a * (a * H * b) * a := by simp only [mul_assoc, hba, mul_one]
      _ = star a * star (a * H * b) * a := by rw [hs]
      _ = H * (star a * a) := by
        rw [star_mul, star_mul, (h𝔞.isSelfAdjoint hH).star_eq]
        simp only [← mul_assoc, hstar1, one_mul]
  obtain ⟨k, hk, X, hX, hzk⟩ :=
    h𝔞.exists_mul_expUnit_eq_of_forall_commute_star_mul_self hstar hexp hz hzz
  -- The orthogonal factor `k = z * exp (-X)` normalizes `𝔞`, as `exp (-X)` commutes with `𝔞`.
  have hkz : k = z * TauCeti.expUnit (-X) := by
    rw [← hzk, TauCeti.expUnit_neg, mul_inv_cancel_right]
  refine ⟨k, ?_, X, hX, hzk⟩
  rw [orthogonalNormalizer_eq_inf_conjStabilizer]
  exact ⟨hk, hkz ▸ mul_mem hzN (h𝔞.expUnit_mem_conjStabilizer (neg_mem hX))⟩

/-- **`P ∩ N_G(𝔞)` is the centralizer of `𝔞` in `G`**: under the hypotheses of
`Subgroup.IsMaximalAbelianSymmetric.exists_mul_expUnit_eq_iff_mem_conjStabilizer`, and for any
`H₀ ∈ 𝔞`, an element of `GL m ℝ` lies in `P = G.minimalParabolic 𝔞 H₀` and normalizes `𝔞` if and
only if it lies in `G` and commutes with `𝔞`. -/
theorem mem_minimalParabolic_inf_conjStabilizer_iff (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) (hH₀ : H₀ ∈ 𝔞) {g : GL m ℝ} :
    g ∈ G.minimalParabolic 𝔞 H₀ ⊓ 𝔞.conjStabilizer ↔
      g ∈ G ∧ ∀ H ∈ 𝔞, Commute (g : Matrix m m ℝ) H := by
  refine ⟨fun ⟨hgP, hgN⟩ ↦ ?_, fun ⟨hg, hgH⟩ ↦
    ⟨h𝔞.mem_minimalParabolic_of_forall_commute hstar hexp hg hgH,
      Submodule.mem_conjStabilizer_of_forall_commute hgH⟩⟩
  have hg := h𝔞.minimalParabolic_le hH₀ hgP
  -- `g = k * exp H` with `k ∈ N_K(𝔞)`, and `k = g * exp (-H) ∈ K ∩ P = M`.
  obtain ⟨k, hk, H, hH, rfl⟩ :=
    (h𝔞.exists_mul_expUnit_eq_iff_mem_conjStabilizer hstar hexp hg).2 hgN
  have hkP : k ∈ G.minimalParabolic 𝔞 H₀ := by
    simpa using mul_mem hgP (expUnit_mem_minimalParabolic (H₀ := H₀) (G := G) (neg_mem hH))
  have hkM : k ∈ G.orthogonalCentralizer 𝔞 := by
    rw [← h𝔞.unitarySubgroup_inf_minimalParabolic hH₀]
    exact ⟨(mem_orthogonalNormalizer.1 hk).2.1, hkP⟩
  exact ⟨hg, (h𝔞.exists_mul_expUnit_eq_iff_forall_commute hstar hexp hg).1 ⟨k, hkM, H, hH, rfl⟩⟩

/-- **`P ∩ N_G(𝔞)` is normal in `N_G(𝔞)`**, under the hypotheses of
`Subgroup.IsMaximalAbelianSymmetric.mem_minimalParabolic_inf_conjStabilizer_iff`: it is the
centralizer of `𝔞` in `G`. -/
theorem normal_minimalParabolic_subgroupOf (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) (hH₀ : H₀ ∈ 𝔞) :
    ((G.minimalParabolic 𝔞 H₀).subgroupOf (G ⊓ 𝔞.conjStabilizer)).Normal := by
  have hiff {g : GL m ℝ} := h𝔞.mem_minimalParabolic_inf_conjStabilizer_iff hstar hexp hH₀ (g := g)
  refine ⟨fun p hp n ↦ ?_⟩
  rw [mem_subgroupOf] at hp ⊢
  obtain ⟨hpG, hpH⟩ := hiff.1 ⟨hp, (mem_inf.1 p.property).2⟩
  obtain ⟨hnG, hnN⟩ := mem_inf.1 n.property
  have hconj := Submodule.mem_conjStabilizer_iff_forall_mul_mul_inv_mem.1 (inv_mem hnN)
  refine (hiff.2 ⟨by simpa using G.mul_mem (G.mul_mem hnG hpG) (G.inv_mem hnG), fun H hH ↦ ?_⟩).1
  -- `p` commutes with `n⁻¹ * H * n ∈ 𝔞`, so `n * p * n⁻¹` commutes with `H`.
  set a : Matrix m m ℝ := ((n : GL m ℝ) : Matrix m m ℝ)
  set b : Matrix m m ℝ := (((n : GL m ℝ)⁻¹ : GL m ℝ) : Matrix m m ℝ)
  set c : Matrix m m ℝ := ((p : GL m ℝ) : Matrix m m ℝ)
  have hab : a * b = 1 := Units.mul_inv _
  have hc : Commute c (b * H * a) := by
    simpa [a, b] using hpH _ (hconj H hH)
  have hval : (((n * p * n⁻¹ : ↥(G ⊓ 𝔞.conjStabilizer)) : GL m ℝ) : Matrix m m ℝ) = a * c * b := by
    simp [a, b, c]
  rw [hval]
  calc a * c * b * H = a * (c * (b * H * a)) * b := by simp only [mul_assoc, hab, mul_one]
    _ = a * (b * H * a * c) * b := by rw [hc.eq]
    _ = H * (a * c * b) := by simp only [← mul_assoc, hab, one_mul]

/-- **`P` and `N_G(𝔞)` generate `G`**: for a closed subgroup `G` of `GL m ℝ` stable under
transposition and containing the line `t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`,
a maximal abelian subspace `𝔞` of the symmetric part of its Lie algebra and a regular `H₀ ∈ 𝔞`, the
subgroup generated by `P = G.minimalParabolic 𝔞 H₀` and `N_G(𝔞) = G ⊓ 𝔞.conjStabilizer` is `G`. By
the Bruhat decomposition, `G` is even the union of the `P * k * P` with `k ∈ N_K(𝔞)`
(`Subgroup.IsMaximalAbelianSymmetric.iUnion_doubleCoset_minimalParabolic`). -/
theorem closure_minimalParabolic_union_inf_conjStabilizer (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hH₀ : G.IsRegularElement 𝔞 H₀) :
    closure ((G.minimalParabolic 𝔞 H₀ : Set (GL m ℝ)) ∪ (G ⊓ 𝔞.conjStabilizer : Subgroup _)) =
      G := by
  refine le_antisymm ((closure_le _).2 (Set.union_subset (h𝔞.minimalParabolic_le hH₀.mem)
    fun g hg ↦ (mem_inf.1 hg).1)) fun g hg ↦ ?_
  obtain ⟨k, hk, hgk⟩ := h𝔞.exists_mem_doubleCoset_minimalParabolic hG hstar hexp hH₀ hg
  obtain ⟨p, hp, q, hq, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hgk
  exact mul_mem (mul_mem (subset_closure (.inl hp))
    (subset_closure (.inr (orthogonalNormalizer_le_inf_conjStabilizer G 𝔞 hk))))
    (subset_closure (.inl hq))

omit h𝔞 in
/-- `M` lies in `P ∩ N_K(𝔞)`, so the inclusion of `N_K(𝔞)` in `N_G(𝔞)` descends to the quotients
by `M` and by `P ∩ N_G(𝔞)`. -/
private theorem orthogonalCentralizer_subgroupOf_le_comap (H₀ : Matrix m m ℝ) :
    (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞) ≤
      ((G.minimalParabolic 𝔞 H₀).subgroupOf (G ⊓ 𝔞.conjStabilizer)).comap
        (inclusion (orthogonalNormalizer_le_inf_conjStabilizer G 𝔞)) := fun k hk ↦ by
  rw [mem_subgroupOf] at hk
  rw [mem_comap, mem_subgroupOf, coe_inclusion]
  exact orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ hk

omit h𝔞 in
/-- The map `N_K(𝔞) / M → N_G(𝔞) / (P ∩ N_G(𝔞))` induced by the inclusion. -/
private abbrev quotientMap
    [((G.minimalParabolic 𝔞 H₀).subgroupOf (G ⊓ 𝔞.conjStabilizer)).Normal] :
    G.orthogonalNormalizer 𝔞 ⧸ (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞) →*
      ↥(G ⊓ 𝔞.conjStabilizer) ⧸ (G.minimalParabolic 𝔞 H₀).subgroupOf (G ⊓ 𝔞.conjStabilizer) :=
  QuotientGroup.map _ _ (inclusion (orthogonalNormalizer_le_inf_conjStabilizer G 𝔞))
    (orthogonalCentralizer_subgroupOf_le_comap H₀)

/-- The map `N_K(𝔞) / M → N_G(𝔞) / (P ∩ N_G(𝔞))` induced by the inclusion is bijective. -/
private theorem bijective_quotientMap (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) (hH₀ : H₀ ∈ 𝔞) :
    haveI := h𝔞.normal_minimalParabolic_subgroupOf hstar hexp hH₀
    Function.Bijective (quotientMap (G := G) (𝔞 := 𝔞) (H₀ := H₀)) := by
  have := h𝔞.normal_minimalParabolic_subgroupOf hstar hexp hH₀
  refine ⟨(injective_iff_map_eq_one _).2 fun w hw ↦ ?_, fun w ↦ ?_⟩
  · -- An element of `N_K(𝔞)` in `P` lies in `K ∩ P = M`.
    induction w using QuotientGroup.induction_on with
    | H k =>
      rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff, mem_subgroupOf, coe_inclusion] at hw
      rw [QuotientGroup.eq_one_iff, mem_subgroupOf,
        ← h𝔞.unitarySubgroup_inf_minimalParabolic hH₀]
      exact ⟨(mem_orthogonalNormalizer.1 k.property).2.1, hw⟩
  · -- `n = k * exp H` with `k ∈ N_K(𝔞)`, and `exp H ∈ P`.
    induction w using QuotientGroup.induction_on with
    | H n =>
      obtain ⟨k, hk, H, hH, hkn⟩ := (h𝔞.exists_mul_expUnit_eq_iff_mem_conjStabilizer hstar hexp
        (mem_inf.1 n.property).1).2 (mem_inf.1 n.property).2
      refine ⟨QuotientGroup.mk ⟨k, hk⟩, ?_⟩
      rw [QuotientGroup.map_mk, QuotientGroup.eq, mem_subgroupOf, coe_mul, coe_inv, coe_inclusion,
        ← hkn, inv_mul_cancel_left]
      exact expUnit_mem_minimalParabolic hH

/-- **`N_G(𝔞) / (P ∩ N_G(𝔞)) ≃* N_K(𝔞) / M`**: under the hypotheses of
`Subgroup.IsMaximalAbelianSymmetric.mem_minimalParabolic_inf_conjStabilizer_iff`, the inclusion of
`N_K(𝔞) = G.orthogonalNormalizer 𝔞` in `N_G(𝔞) = G ⊓ 𝔞.conjStabilizer` induces an isomorphism
from `N_K(𝔞) / M` onto the quotient of `N_G(𝔞)` by its normal subgroup `P ∩ N_G(𝔞)`
(`Subgroup.IsMaximalAbelianSymmetric.conjStabilizerQuotientMulEquiv_symm_mk`); this is its
inverse. -/
def conjStabilizerQuotientMulEquiv (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) (hH₀ : H₀ ∈ 𝔞) :
    haveI := h𝔞.normal_minimalParabolic_subgroupOf hstar hexp hH₀
    ↥(G ⊓ 𝔞.conjStabilizer) ⧸ (G.minimalParabolic 𝔞 H₀).subgroupOf (G ⊓ 𝔞.conjStabilizer) ≃*
      G.orthogonalNormalizer 𝔞 ⧸
        (G.orthogonalCentralizer 𝔞).subgroupOf (G.orthogonalNormalizer 𝔞) :=
  haveI := h𝔞.normal_minimalParabolic_subgroupOf hstar hexp hH₀
  (MulEquiv.ofBijective _ (h𝔞.bijective_quotientMap hstar hexp hH₀)).symm

/-- The inverse of `Subgroup.IsMaximalAbelianSymmetric.conjStabilizerQuotientMulEquiv` sends the
class of `k ∈ N_K(𝔞)` modulo `M` to its class modulo `P ∩ N_G(𝔞)`. -/
@[simp]
theorem conjStabilizerQuotientMulEquiv_symm_mk (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) (hH₀ : H₀ ∈ 𝔞) (k : G.orthogonalNormalizer 𝔞) :
    haveI := h𝔞.normal_minimalParabolic_subgroupOf hstar hexp hH₀
    (h𝔞.conjStabilizerQuotientMulEquiv hstar hexp hH₀).symm (QuotientGroup.mk k) =
      QuotientGroup.mk (inclusion (orthogonalNormalizer_le_inf_conjStabilizer G 𝔞) k) := by
  simp only [conjStabilizerQuotientMulEquiv, MulEquiv.symm_symm, MulEquiv.ofBijective_apply,
    QuotientGroup.map_mk]

/-- **Under the component condition, `N_G(𝔞) / (P ∩ N_G(𝔞))` is the Weyl group `W(Σ)` of the
restricted roots**: for a closed subgroup `G` of `GL m ℝ` stable under transposition and
containing the line `t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`, satisfying
`Subgroup.LinearComponentCondition`, the composite of
`Subgroup.IsMaximalAbelianSymmetric.conjStabilizerQuotientMulEquiv` with the action of
`N_K(𝔞) / M` on `𝔞` is an isomorphism onto `G.restrictedWeylGroup 𝔞`. The class of `n` acts by
`H ↦ n * H * n⁻¹`
(`Subgroup.IsMaximalAbelianSymmetric.coe_conjStabilizerQuotientMulEquivRestrictedWeylGroup_apply`).
-/
def conjStabilizerQuotientMulEquivRestrictedWeylGroup (hG : IsClosed (G : Set (GL m ℝ)))
    (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) (hH₀ : H₀ ∈ 𝔞) (hc : G.LinearComponentCondition 𝔞) :
    haveI := h𝔞.normal_minimalParabolic_subgroupOf hstar hexp hH₀
    ↥(G ⊓ 𝔞.conjStabilizer) ⧸ (G.minimalParabolic 𝔞 H₀).subgroupOf (G ⊓ 𝔞.conjStabilizer) ≃*
      G.restrictedWeylGroup 𝔞 :=
  haveI := h𝔞.normal_minimalParabolic_subgroupOf hstar hexp hH₀
  (h𝔞.conjStabilizerQuotientMulEquiv hstar hexp hH₀).trans
    ((QuotientGroup.quotientMulEquivOfEq (ker_orthogonalNormalizerToLinearEquiv G 𝔞).symm).trans
      ((QuotientGroup.quotientKerEquivRange _).trans
        (MulEquiv.subgroupCongr ((h𝔞.linearComponentCondition_iff_range_eq hG hstar hexp).1 hc))))

/-- The isomorphism `N_G(𝔞) / (P ∩ N_G(𝔞)) ≃* W(Σ)` sends the class of `n` to the automorphism
`H ↦ n * H * n⁻¹` of `𝔞`. -/
@[simp]
theorem coe_conjStabilizerQuotientMulEquivRestrictedWeylGroup_apply
    (hG : IsClosed (G : Set (GL m ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G) (hH₀ : H₀ ∈ 𝔞) (hc : G.LinearComponentCondition 𝔞)
    (n : ↥(G ⊓ 𝔞.conjStabilizer)) (H : 𝔞) :
    haveI := h𝔞.normal_minimalParabolic_subgroupOf hstar hexp hH₀
    ((h𝔞.conjStabilizerQuotientMulEquivRestrictedWeylGroup hG hstar hexp hH₀ hc
        (QuotientGroup.mk n) : 𝔞 ≃ₗ[ℝ] 𝔞) H : Matrix m m ℝ) =
      ((n : GL m ℝ) : Matrix m m ℝ) * H * (((n : GL m ℝ)⁻¹ : GL m ℝ) : Matrix m m ℝ) := by
  have := h𝔞.normal_minimalParabolic_subgroupOf hstar hexp hH₀
  -- Replace `n = k * exp H₁` by its factor `k ∈ N_K(𝔞)`, which acts on `𝔞` in the same way.
  obtain ⟨k, hk, H₁, hH₁, hkn⟩ := (h𝔞.exists_mul_expUnit_eq_iff_mem_conjStabilizer hstar hexp
    (mem_inf.1 n.property).1).2 (mem_inf.1 n.property).2
  have hmk : (QuotientGroup.mk n : ↥(G ⊓ 𝔞.conjStabilizer) ⧸
      (G.minimalParabolic 𝔞 H₀).subgroupOf (G ⊓ 𝔞.conjStabilizer)) =
      QuotientGroup.mk (inclusion (orthogonalNormalizer_le_inf_conjStabilizer G 𝔞) ⟨k, hk⟩) := by
    rw [QuotientGroup.eq, mem_subgroupOf, coe_mul, coe_inv, coe_inclusion, ← hkn,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← TauCeti.expUnit_neg]
    exact expUnit_mem_minimalParabolic (neg_mem hH₁)
  have hc : Commute ((TauCeti.expUnit H₁ : GL m ℝ) : Matrix m m ℝ) H := by
    rw [TauCeti.expUnit_coe]
    exact (h𝔞.commute H₁ hH₁ H H.property).exp_left
  set φ := G.orthogonalNormalizerToLinearEquiv 𝔞
  have hφ (x : G.orthogonalNormalizer 𝔞) :
      (QuotientGroup.quotientKerEquivRange φ (QuotientGroup.mk x) : 𝔞 ≃ₗ[ℝ] 𝔞) = φ x := rfl
  rw [hmk, ← conjStabilizerQuotientMulEquiv_symm_mk h𝔞 hstar hexp hH₀ ⟨k, hk⟩]
  simp only [conjStabilizerQuotientMulEquivRestrictedWeylGroup, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, QuotientGroup.quotientMulEquivOfEq_mk, MulEquiv.subgroupCongr_apply,
    hφ, φ, orthogonalNormalizerToLinearEquiv_apply, coe_orthogonalNormalizerRepresentation_apply]
  rw [← hkn, ← TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup
    (mem_orthogonalNormalizer.1 hk).2.1]
  calc (k : Matrix m m ℝ) * H * ↑k⁻¹
      = k * (H * ↑(TauCeti.expUnit H₁) * ↑(TauCeti.expUnit H₁)⁻¹) * ↑k⁻¹ := by
        rw [Units.mul_inv_cancel_right]
    _ = _ := by
        rw [← hc.eq]
        simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]

end IsMaximalAbelianSymmetric

end Subgroup
