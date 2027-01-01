/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.ComponentCondition
public import TauCeti.Algebra.Group.Units.Conjugation
public import TauCeti.GroupTheory.TitsSystem.Basic
public import TauCeti.RepresentationTheory.ReflectingHyperplane.Wall
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Basic
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Bruhat
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Chamber
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Conjugacy
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Levi
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.Normalizer
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary

/-!
# The Tits system of a self-adjoint linear group

Let `G` be a closed subgroup of `GL m ℝ`, stable under transposition and containing the line
`t ↦ exp (t x)` through every symmetric `x` with `exp x ∈ G`; for instance a closed transpose-stable
subgroup with finitely many components (`Subgroup.expUnit_smul_mem_of_isClosed`). Let `𝔞` be a
maximal abelian subspace of the symmetric part of its Lie algebra and `H₀ ∈ 𝔞` a regular element,
and suppose that `G` satisfies the component condition (`Subgroup.LinearComponentCondition`). This
file shows that the minimal parabolic subgroup `P = G.minimalParabolic 𝔞 H₀` and the normalizer
`N_G(𝔞)`, the group of the `g ∈ G` with `g * 𝔞 * g⁻¹ = 𝔞`, are the subgroups `B` and `N` of a Tits
system in `G` (`TauCeti.TitsSystem`). Its simple reflections are the classes of the elements acting
on `𝔞` by the reflections in the walls of the chamber of `H₀` (`TauCeti.IsChamberWall`).

The component condition cannot be dropped: for `G = O(1, 1)` there are no restricted roots, while
`N_G(𝔞) / (P ∩ N_G(𝔞))` has order two, so these reflections do not generate it.

## The proof

Let `k ∈ N_K(𝔞)` act by the reflection `s` in a wall `ker β` of the chamber of `H₀`, and let `Y` be
a point of this chamber's closure which lies in `ker β` and in no other hyperplane `ker μ`. Let `L`
be the group of the elements of `G` commuting with `Y`. Then `P` lies in the dynamic parabolic
subgroup of `Y`, so `P = V * (P ∩ L)` for the dynamic unipotent subgroup `V ≤ P` of `Y`, which is
normalized by `k ∈ L`. Hence `k * P * n ⊆ P * L * n` for `n ∈ N_K(𝔞)`, and it remains to see that
`L * n ⊆ P * n * P ∪ P * k * n * P`. Replacing `n` by `k * n`, we may suppose that `β` has the same
sign at `n * H₀ * nᵀ` and at `H₀`. As the restricted roots of `L` are multiples of `β`, `n⁻¹`
then conjugates the minimal parabolic subgroup `P_L` of `L` into `P`. By the Bruhat decomposition of
`L`, and as only `1` and `s` in `W(Σ)` fix `Y`, `L = P_L ∪ P_L * k * P_L`, which gives the claim.

That the reflections in the walls generate `W(Σ)` is a general fact on finite reflection groups
(`Representation.closure_image_isChamberWall_eq_top`), so no base of the root system is chosen.

## Main definitions

* `Subgroup.IsMaximalAbelianSymmetric.titsSystem`: the Tits system in `G`.

## Main results

* `Subgroup.IsMaximalAbelianSymmetric.restrictedWeylGroup_le_of_isChamberWall`: the reflections in
  the walls of a chamber generate the Weyl group of the restricted roots.
* `Subgroup.IsMaximalAbelianSymmetric.mk_mem_titsSystem_simple_iff`: the simple reflections.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §4.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer (2002), Ch. IV, § 2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup Module

open scoped Matrix.Norms.L2Operator Pointwise

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

variable {m : Type*} [Fintype m] [DecidableEq m] {G : Subgroup (GL m ℝ)}
  {𝔞 : Submodule ℝ (Matrix m m ℝ)}

namespace IsMaximalAbelianSymmetric

variable (h𝔞 : G.IsMaximalAbelianSymmetric 𝔞)
include h𝔞

/-! ### The elements of the Weyl group fixing a point of a wall -/

omit h𝔞 in
/-- The reflection of `𝔞` in a non-zero form. -/
private abbrev rootReflection {μ : Dual ℝ 𝔞} (hμ : μ ≠ 0) : 𝔞 ≃ₗ[ℝ] 𝔞 :=
  reflection (LinearMap.BilinForm.apply_coroot
    (hB := (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic) hμ)

/-- `Y` lies in the closed chamber of `H₀` and on the kernel of the restricted root `β`, and the
restricted roots vanishing at `Y` are multiples of `β`. This is the condition of
`TauCeti.IsChamberWall` on a given point `Y`. -/
private structure IsWallPoint (G : Subgroup (GL m ℝ)) (H₀ Y : 𝔞) (β : Dual ℝ 𝔞) : Prop where
  mem : β ∈ G.restrictedRoots 𝔞
  apply_eq_zero : β Y = 0
  nonneg : ∀ μ ∈ G.restrictedRoots 𝔞, 0 ≤ μ Y * μ H₀
  exists_smul_eq : ∀ μ ∈ G.restrictedRoots 𝔞, μ Y = 0 → ∃ c : ℝ, c • β = μ

omit h𝔞 in
private theorem IsWallPoint.ne_zero {H₀ Y : 𝔞} {β : Dual ℝ 𝔞} (h : IsWallPoint G H₀ Y β) : β ≠ 0 :=
  (mem_restrictedRoots_iff_exists.1 h.mem).1

private theorem apply_ne_zero {H : 𝔞} (hH : G.IsRegularElement 𝔞 H) {μ : Dual ℝ 𝔞}
    (hμ : μ ∈ G.restrictedRoots 𝔞) : μ H ≠ 0 :=
  (isRegularElement_iff_forall_restrictedRoots_apply_ne_zero h𝔞.isSymm h𝔞.commute
    h𝔞.mem_linearLieAlgebra H).1 hH μ hμ

/-- A root positive at the wall point is positive at `H₀`. -/
private theorem IsWallPoint.pos {H₀ Y : 𝔞} (hH₀ : G.IsRegularElement 𝔞 H₀) {β : Dual ℝ 𝔞}
    (h : IsWallPoint G H₀ Y β) {μ : Dual ℝ 𝔞} (hμ : μ ∈ G.restrictedRoots 𝔞) (h0 : 0 < μ Y) :
    0 < μ H₀ :=
  (pos_iff_pos_of_mul_pos ((h.nonneg μ hμ).lt_of_ne
    (mul_ne_zero h0.ne' (h𝔞.apply_ne_zero hH₀ hμ)).symm)).1 h0

omit h𝔞 in
/-- A root vanishing at the wall point has the same sign at two points at which `β` has the same
sign. -/
private theorem IsWallPoint.pos_of_mul_pos {H₀ Y H : 𝔞} {β : Dual ℝ 𝔞}
    (h : IsWallPoint G H₀ Y β) (hβ : 0 < β H * β H₀) {μ : Dual ℝ 𝔞}
    (hμ : μ ∈ G.restrictedRoots 𝔞) (h0 : μ Y = 0) (hμH₀ : 0 < μ H₀) : 0 < μ H := by
  obtain ⟨c, rfl⟩ := h.exists_smul_eq μ hμ h0
  simp only [LinearMap.smul_apply, smul_eq_mul] at hμH₀ ⊢
  have hc : c ≠ 0 := fun hc ↦ by simp [hc] at hμH₀
  refine (pos_iff_pos_of_mul_pos ?_).2 hμH₀
  nlinarith [mul_pos (mul_self_pos.2 hc) hβ]

omit h𝔞 in
/-- The reflection in a restricted root lies in `W(Σ)`. -/
private theorem rootReflection_mem {μ : Dual ℝ 𝔞} (hμ : μ ∈ G.restrictedRoots 𝔞) (hμ0 : μ ≠ 0) :
    rootReflection hμ0 ∈ G.restrictedWeylGroup 𝔞 := by
  obtain ⟨-, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
  obtain ⟨hZG, hZμ⟩ := mem_restrictedRootSpace.1 hZ
  exact reflection_mem_restrictedWeylGroup hμ0 hZG hZ0 hZμ

/-- **The elements of `W(Σ)` fixing a point of a wall on no other hyperplane** are the identity and
the reflection in this wall. -/
private theorem eq_one_or_eq_rootReflection
    (hstar : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra) {H₀ Y : 𝔞}
    (hH₀ : G.IsRegularElement 𝔞 H₀) {β : Dual ℝ 𝔞} (h : IsWallPoint G H₀ Y β) {w : 𝔞 ≃ₗ[ℝ] 𝔞}
    (hw : w ∈ G.restrictedWeylGroup 𝔞) (hwY : w Y = Y) : w = 1 ∨ w = rootReflection h.ne_zero := by
  -- An element fixing `Y` and preserving the sign of `β` at `H₀` is the identity.
  have key {v : 𝔞 ≃ₗ[ℝ] 𝔞} (hv : v ∈ G.restrictedWeylGroup 𝔞) (hvY : v Y = Y)
      (hβ : 0 < β (v H₀) * β H₀) : v = 1 := by
    refine h𝔞.eq_one_of_forall_pos hstar hH₀ hv fun μ hμ h0 ↦ ?_
    by_cases hμY : μ Y = 0
    · exact h.pos_of_mul_pos hβ hμ hμY h0
    · have hμv := (h𝔞.comp_restrictedWeylGroup_mem_restrictedRoots_iff hstar hv).2 hμ
      have h1 := (pos_iff_pos_of_mul_pos ((h.nonneg μ hμ).lt_of_ne (mul_ne_zero hμY h0.ne').symm)).2
        h0
      exact h.pos h𝔞 hH₀ hμv (by simpa [hvY] using h1)
  have hs := rootReflection_mem h.mem h.ne_zero
  have hβw := h𝔞.apply_ne_zero (h𝔞.isRegularElement_restrictedWeylGroup_apply hstar hw hH₀) h.mem
  rcases lt_or_gt_of_ne (mul_ne_zero hβw (h𝔞.apply_ne_zero hH₀ h.mem)) with hlt | hgt
  · right
    have h1 := key (mul_mem hs hw)
      (by rw [mul_apply_eq_comp, hwY, reflection_apply, h.apply_eq_zero, zero_smul, sub_zero])
      (by rw [mul_apply_eq_comp, reflection_apply, map_sub, map_smul,
            LinearMap.BilinForm.apply_coroot h.ne_zero, smul_eq_mul]
          linarith)
    rw [eq_inv_of_mul_eq_one_right h1]
    exact LinearEquiv.ext fun x ↦ rfl
  · exact .inl (key hw hwY hgt)

/-! ### The group `P` and the Levi subgroup of a wall point -/

/-- If the restricted roots positive at `H₀` are non-negative at `Y`, then the dynamic parabolic
subgroup of `Y` contains `N`, hence `P`. -/
private theorem minimalParabolic_le_dynamicParabolic_of_nonneg (hG : IsClosed (G : Set (GL m ℝ)))
    {H₀ Y : 𝔞} (h : ∀ μ ∈ G.restrictedRoots 𝔞, 0 < μ H₀ → 0 ≤ μ Y) :
    G.minimalParabolic 𝔞 H₀ ≤ G.dynamicParabolic (Y : Matrix m m ℝ) := by
  intro g hg
  obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞.mem_minimalParabolic H₀.property).1 hg
  refine mul_mem (dynamicLevi_le_dynamicParabolic G _
    (h𝔞.mul_expUnit_mem_dynamicLevi Y.property hk hH)) ?_
  -- `u = exp Z` with `Z` in the sum of the `𝔤_μ`, `μ H₀ > 0`.
  obtain ⟨Z, hZ, rfl⟩ := (mem_dynamicUnipotent_iff_exists_expUnit hG
    (mem_linearLieAlgebra_iff.2 fun t ↦ le_normalizer
      (mem_linearLieAlgebra_iff.1 (h𝔞.mem_linearLieAlgebra H₀ H₀.property) t))).1 hu
  have hN : (G.dynamicUnipotent (H₀ : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule ≤
      (G.dynamicParabolic (Y : Matrix m m ℝ)).linearLieSubalgebra.toSubmodule := by
    rw [linearLieSubalgebra_dynamicUnipotent h𝔞.isSymm h𝔞.commute h𝔞.mem_linearLieAlgebra]
    refine iSup₂_le fun μ hμ A hA ↦ ?_
    rcases eq_or_ne A 0 with rfl | hA0
    · exact zero_mem _
    obtain ⟨hAG, hAμ⟩ := mem_restrictedRootSpace.1 hA
    rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff]
    refine mem_linearLieAlgebra_iff.2 fun t ↦ ?_
    have hμr := mem_restrictedRoots_iff_exists.2 ⟨fun h0 ↦ by simp [h0] at hμ, A, hA, hA0⟩
    rcases (h μ hμr hμ).eq_or_lt with h0 | h0
    · exact dynamicLevi_le_dynamicParabolic G _ (mem_linearLieAlgebra_iff.1
        (mem_linearLieAlgebra_dynamicLevi_iff.2 ⟨hAG,
          ((apply_eq_zero_iff_commute_of_mem_restrictedRootSpace hA hA0 Y).1 h0.symm).symm⟩) t)
    · exact dynamicUnipotent_le_dynamicParabolic G _
        (expUnit_smul_mem_dynamicUnipotent hAG h0 (hAμ Y) t)
  have hZY := hN ((LieSubalgebra.mem_toSubmodule _).2 (mem_linearLieSubalgebra_iff.2 hZ))
  rw [LieSubalgebra.mem_toSubmodule, mem_linearLieSubalgebra_iff] at hZY
  exact expUnit_mem_of_mem_linearLieAlgebra hZY

section

variable (hG : IsClosed (G : Set (GL m ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
  (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
    ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
  (hcomp : G.LinearComponentCondition 𝔞) {H₀ : 𝔞} (hH₀ : G.IsRegularElement 𝔞 H₀)

include hG in
/-- Every `p ∈ P` is the product of an element of `P` in the dynamic unipotent subgroup of the wall
point `Y` and of an element of `G` commuting with `Y`. -/
private theorem exists_dynamicUnipotent_mul_dynamicLevi_eq {Y : 𝔞} {β : Dual ℝ 𝔞}
    (h : IsWallPoint G H₀ Y β) {p : GL m ℝ} (hp : p ∈ G.minimalParabolic 𝔞 H₀) :
    ∃ v ∈ G.dynamicUnipotent (Y : Matrix m m ℝ), ∃ l ∈ G.dynamicLevi (Y : Matrix m m ℝ),
      v * l = p := by
  have hpY := h𝔞.minimalParabolic_le_dynamicParabolic_of_nonneg hG (Y := Y) (fun μ hμ h0 ↦
    nonneg_of_mul_nonneg_left (h.nonneg μ hμ) h0) hp
  obtain ⟨⟨l, v⟩, ⟨hl, hv, rfl⟩, -⟩ := existsUnique_dynamicLevi_mul_dynamicUnipotent hG
    (h𝔞.isSymm Y Y.property) (fun t g hg ↦ ⟨TauCeti.expUnit ((-t) • (Y : Matrix m m ℝ)) * g *
      TauCeti.expUnit (t • (Y : Matrix m m ℝ)),
      mul_mem (mul_mem (h𝔞.expUnit_mem (𝔞.smul_mem _ Y.property)) hg)
        (h𝔞.expUnit_mem (𝔞.smul_mem _ Y.property)),
      by simp only [Units.val_mul, TauCeti.expUnit_coe]⟩) hpY
  exact ⟨l * v * l⁻¹, mul_mul_inv_mem_dynamicUnipotent
    (dynamicLevi_le_dynamicParabolic G _ hl) hv, l, hl, by group⟩

include hG hH₀ in
/-- The dynamic unipotent subgroup of a wall point lies in `P`. -/
private theorem dynamicUnipotent_le_of_isWallPoint {Y : 𝔞} {β : Dual ℝ 𝔞}
    (h : IsWallPoint G H₀ Y β) :
    G.dynamicUnipotent (Y : Matrix m m ℝ) ≤ G.minimalParabolic 𝔞 H₀ :=
  ((dynamicUnipotent_le_iff h𝔞.isSymm h𝔞.commute h𝔞.mem_linearLieAlgebra hG Y H₀).2
    fun _ hμ ↦ h.pos h𝔞 hH₀ hμ).trans (dynamicUnipotent_le_minimalParabolic G 𝔞 H₀)

include hstar hexp in
/-- An element of `N_G(𝔞)` conjugates the elements of `P ∩ N_G(𝔞)` into `P`. -/
private theorem inv_mul_mul_mem_of_mem_conjStabilizer {a w : GL m ℝ}
    (ha : a ∈ G.minimalParabolic 𝔞 H₀) (haN : a ∈ 𝔞.conjStabilizer) (hw : w ∈ G)
    (hwN : w ∈ 𝔞.conjStabilizer) : w⁻¹ * a * w ∈ G.minimalParabolic 𝔞 H₀ := by
  have h1 := (h𝔞.normal_minimalParabolic_subgroupOf hstar hexp H₀.property).conj_mem
    ⟨a, h𝔞.minimalParabolic_le H₀.property ha, haN⟩ (mem_subgroupOf.2 ha) (⟨w, hw, hwN⟩⁻¹)
  simpa [mem_subgroupOf] using h1

include hG hstar hexp in
/-- If `n ∈ N_K(𝔞)` and `β` has the same sign at `n * H₀ * nᵀ` and at `H₀`, then `n⁻¹` conjugates
the minimal parabolic subgroup of the Levi subgroup of `Y` into `P`. -/
private theorem inv_mul_mul_mem_minimalParabolic {Y : 𝔞} {β : Dual ℝ 𝔞}
    (h : IsWallPoint G H₀ Y β) (n : G.orthogonalNormalizer 𝔞)
    (hn : 0 < β (G.orthogonalNormalizerToLinearEquiv 𝔞 n H₀) * β H₀) {q : GL m ℝ}
    (hq : q ∈ (G.dynamicLevi (Y : Matrix m m ℝ)).minimalParabolic 𝔞 H₀) :
    (n : GL m ℝ)⁻¹ * q * n ∈ G.minimalParabolic 𝔞 H₀ := by
  have hLG := dynamicLevi_le G (Y : Matrix m m ℝ)
  have h𝔞L := h𝔞.dynamicLevi Y.property
  have hnG := (mem_orthogonalNormalizer.1 n.property).1
  obtain ⟨k, hk, H, hH, u, hu, rfl⟩ := (h𝔞L.mem_minimalParabolic H₀.property).1 hq
  have hkM : k ∈ G.orthogonalCentralizer 𝔞 := by
    obtain ⟨hkL, hkU, hkc⟩ := mem_orthogonalCentralizer.1 hk
    exact mem_orthogonalCentralizer.2 ⟨hLG hkL, hkU, hkc⟩
  -- `n` normalizes `M * exp 𝔞`.
  have hkH : (n : GL m ℝ)⁻¹ * (k * TauCeti.expUnit H) * n ∈ G.minimalParabolic 𝔞 H₀ :=
    h𝔞.inv_mul_mul_mem_of_mem_conjStabilizer hstar hexp
      (mul_mem (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ hkM)
        (expUnit_mem_minimalParabolic hH))
      (mul_mem (orthogonalNormalizer_le_inf_conjStabilizer G 𝔞
        (orthogonalCentralizer_le_orthogonalNormalizer G 𝔞 hkM)).2
          (h𝔞.expUnit_mem_conjStabilizer hH)) hnG
      (orthogonalNormalizer_le_inf_conjStabilizer G 𝔞 n.property).2
  -- The roots of the Levi subgroup positive at `H₀` are positive at `n * H₀ * nᵀ`.
  have hu' : u ∈ G.dynamicUnipotent (G.orthogonalNormalizerToLinearEquiv 𝔞 n H₀ : Matrix m m ℝ) :=
    dynamicUnipotent_mono hLG _ <| (dynamicUnipotent_le_iff h𝔞L.isSymm h𝔞L.commute
      h𝔞L.mem_linearLieAlgebra (isClosed_dynamicLevi hG _) H₀ _).2 (fun μ hμ h0 ↦ by
        obtain ⟨hμ0, Z, hZ, hZ0⟩ := mem_restrictedRoots_iff_exists.1 hμ
        obtain ⟨hZL, hZμ⟩ := mem_restrictedRootSpace.1 hZ
        obtain ⟨hZG, hZY⟩ := mem_linearLieAlgebra_dynamicLevi_iff.1 hZL
        exact h.pos_of_mul_pos hn
          (mem_restrictedRoots_iff_exists.2 ⟨hμ0, Z, mem_restrictedRootSpace.2 ⟨hZG, hZμ⟩, hZ0⟩)
          ((apply_eq_zero_iff_commute_of_mem_restrictedRootSpace hZ hZ0 Y).2 hZY.symm) h0) hu
  have hu'' : (n : GL m ℝ)⁻¹ * u * n ∈ G.dynamicUnipotent (H₀ : Matrix m m ℝ) := by
    rw [orthogonalNormalizerToLinearEquiv_apply, coe_orthogonalNormalizerRepresentation_eq_smul,
      dynamicUnipotent_smul (le_normalizer hnG), mem_conjAct_smul_iff] at hu'
    exact hu'
  convert mul_mem hkH (dynamicUnipotent_le_minimalParabolic G 𝔞 H₀ hu'') using 1
  group

include hG hstar hexp hcomp hH₀ in
/-- Let `k ∈ N_K(𝔞)` act by the reflection in `β`, let `l ∈ G` commute with the wall point `Y`, and
let `β` have the same sign at `n * H₀ * nᵀ` and at `H₀`. Then `l * n` lies in
`P * n * P ∪ P * k * n * P`. -/
private theorem mul_mem_doubleCoset_union {Y : 𝔞} {β : Dual ℝ 𝔞} (h : IsWallPoint G H₀ Y β)
    {k : G.orthogonalNormalizer 𝔞}
    (hk : G.orthogonalNormalizerToLinearEquiv 𝔞 k = rootReflection h.ne_zero)
    (n : G.orthogonalNormalizer 𝔞)
    (hn : 0 < β (G.orthogonalNormalizerToLinearEquiv 𝔞 n H₀) * β H₀) {l : GL m ℝ}
    (hl : l ∈ G.dynamicLevi (Y : Matrix m m ℝ)) :
    (∃ p ∈ G.minimalParabolic 𝔞 H₀, ∃ q ∈ G.minimalParabolic 𝔞 H₀, l * n = p * n * q) ∨
      ∃ p ∈ G.minimalParabolic 𝔞 H₀, ∃ q ∈ G.minimalParabolic 𝔞 H₀, l * n = p * (k * n) * q := by
  have hstar' : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra := fun _ hX ↦
    mem_linearLieSubalgebra_iff.1
      (transpose_mem_linearLieSubalgebra_l2_opNorm hstar (mem_linearLieSubalgebra_iff.2 hX))
  have hLG := dynamicLevi_le G (Y : Matrix m m ℝ)
  have hYs := h𝔞.isSymm Y Y.property
  have h𝔞L := h𝔞.dynamicLevi Y.property
  have hP := minimalParabolic_mono hLG 𝔞 (H₀ : Matrix m m ℝ)
  -- The Bruhat decomposition of the Levi subgroup.
  obtain ⟨a, ha, hla⟩ := h𝔞L.exists_mem_doubleCoset_minimalParabolic (isClosed_dynamicLevi hG _)
    (fun _ ↦ star_mem_dynamicLevi hstar hYs)
    (fun _ hx hxL ↦ expUnit_smul_mem_dynamicLevi hexp _ hx hxL) (hH₀.mono hLG) hl
  obtain ⟨p, hp, q, hq, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hla
  obtain ⟨haL, haU, ha𝔞⟩ := mem_orthogonalNormalizer.1 ha
  obtain ⟨haG, haY⟩ := mem_dynamicLevi.1 haL
  let a' : G.orthogonalNormalizer 𝔞 := ⟨a, mem_orthogonalNormalizer.2 ⟨haG, haU, ha𝔞⟩⟩
  have haY' : G.orthogonalNormalizerToLinearEquiv 𝔞 a' Y = Y := Subtype.ext <| by
    rw [orthogonalNormalizerToLinearEquiv_apply, coe_orthogonalNormalizerRepresentation_apply]
    exact (TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup haU _).2 haY
  have hq' := h𝔞.inv_mul_mul_mem_minimalParabolic hG hstar hexp h n hn hq
  -- `a` acts on `𝔞` by an element of `W(Σ)` fixing `Y`.
  rcases h𝔞.eq_one_or_eq_rootReflection hstar' hH₀ h
    (((h𝔞.linearComponentCondition_iff_range_eq hG hstar hexp).1 hcomp).le ⟨a', rfl⟩) haY'
    with h1 | h1
  · refine .inl ⟨p * a, mul_mem (hP hp) (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀
      (orthogonalNormalizerToLinearEquiv_eq_one_iff.1 h1)), _, hq', by group⟩
  · have h2 : (a * (k : GL m ℝ)⁻¹) ∈ G.orthogonalCentralizer 𝔞 :=
      orthogonalNormalizerToLinearEquiv_eq_one_iff (k := a' * k⁻¹).1 <| by
        rw [map_mul, map_inv, h1, hk, mul_inv_cancel]
    exact .inr ⟨p * (a * (k : GL m ℝ)⁻¹), mul_mem (hP hp)
      (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ h2), _, hq', by group⟩

include hG hstar hexp hcomp hH₀ in
/-- **The multiplication axiom of a Tits system**: if `k ∈ N_K(𝔞)` acts by the reflection in a wall
of the chamber of `H₀`, then `k * P * n ⊆ P * k * n * P ∪ P * n * P` for every `n ∈ N_K(𝔞)`. -/
private theorem mul_mul_mem_union {Y : 𝔞} {β : Dual ℝ 𝔞} (h : IsWallPoint G H₀ Y β)
    {k : G.orthogonalNormalizer 𝔞}
    (hk : G.orthogonalNormalizerToLinearEquiv 𝔞 k = rootReflection h.ne_zero)
    (n : G.orthogonalNormalizer 𝔞) {b : GL m ℝ} (hb : b ∈ G.minimalParabolic 𝔞 H₀) :
    (∃ p ∈ G.minimalParabolic 𝔞 H₀, ∃ q ∈ G.minimalParabolic 𝔞 H₀,
        k * b * n = p * (k * n) * q) ∨
      ∃ p ∈ G.minimalParabolic 𝔞 H₀, ∃ q ∈ G.minimalParabolic 𝔞 H₀, k * b * n = p * n * q := by
  obtain ⟨hkG, hkU, -⟩ := mem_orthogonalNormalizer.1 k.property
  have hkL : (k : GL m ℝ) ∈ G.dynamicLevi (Y : Matrix m m ℝ) := mem_dynamicLevi.2 ⟨hkG, by
    rw [← TauCeti.mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hkU,
      ← coe_orthogonalNormalizerRepresentation_apply, ← orthogonalNormalizerToLinearEquiv_apply, hk,
      reflection_apply, h.apply_eq_zero, zero_smul, sub_zero]⟩
  obtain ⟨v, hv, l, hl, rfl⟩ := h𝔞.exists_dynamicUnipotent_mul_dynamicLevi_eq hG h hb
  have hv' : (k : GL m ℝ) * v * (k : GL m ℝ)⁻¹ ∈ G.minimalParabolic 𝔞 H₀ :=
    h𝔞.dynamicUnipotent_le_of_isWallPoint hG hH₀ h
      (mul_mul_inv_mem_dynamicUnipotent (dynamicLevi_le_dynamicParabolic G _ hkL) hv)
  have hβ := mul_ne_zero (h𝔞.apply_ne_zero (hH₀.orthogonalNormalizerRepresentation n) h.mem)
    (h𝔞.apply_ne_zero hH₀ h.mem)
  rw [← orthogonalNormalizerToLinearEquiv_apply] at hβ
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · -- `β` has the same sign at `H₀` and at the point `k * n * H₀ * nᵀ * kᵀ`.
    have hkn : 0 < β (G.orthogonalNormalizerToLinearEquiv 𝔞 (k * n) H₀) * β H₀ := by
      rw [map_mul, mul_apply_eq_comp, hk, reflection_apply, map_sub, map_smul,
        LinearMap.BilinForm.apply_coroot h.ne_zero, smul_eq_mul]
      linarith
    have hkk : (k : GL m ℝ) * k ∈ G.orthogonalCentralizer 𝔞 :=
      orthogonalNormalizerToLinearEquiv_eq_one_iff (k := k * k).1 <| by
        rw [map_mul, hk]
        exact LinearEquiv.ext fun x ↦ involutive_reflection _ x
    rcases h𝔞.mul_mem_doubleCoset_union hG hstar hexp hcomp hH₀ h hk (k * n) hkn
      (mul_mem (mul_mem hkL hl) (inv_mem hkL)) with ⟨p, hp, q, hq, he⟩ | ⟨p, hp, q, hq, he⟩
    · refine .inl ⟨_, mul_mem hv' hp, q, hq, ?_⟩
      rw [coe_mul] at he
      rw [mul_assoc (_ * p), mul_assoc _ p, ← mul_assoc p, ← he]
      group
    · refine .inr ⟨_, mul_mem (mul_mem hv' hp)
        (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀ hkk), q, hq, ?_⟩
      have he' : p * (k * k) * n * q = k * l * n := by
        rw [coe_mul] at he
        calc p * (k * k) * n * q = p * (k * (k * n)) * q := by group
          _ = k * l * n := by rw [← he]; group
      calc (k : GL m ℝ) * (v * l) * n = k * v * (k : GL m ℝ)⁻¹ * (k * l * n) := by group
        _ = _ := by rw [← he']; group
  · rcases h𝔞.mul_mem_doubleCoset_union hG hstar hexp hcomp hH₀ h hk n hgt (mul_mem hkL hl)
      with ⟨p, hp, q, hq, he⟩ | ⟨p, hp, q, hq, he⟩
    · refine .inr ⟨_, mul_mem hv' hp, q, hq, ?_⟩
      calc (k : GL m ℝ) * (v * l) * n = k * v * (k : GL m ℝ)⁻¹ * (k * l * n) := by group
        _ = _ := by rw [he]; group
    · refine .inl ⟨_, mul_mem hv' hp, q, hq, ?_⟩
      calc (k : GL m ℝ) * (v * l) * n = k * v * (k : GL m ℝ)⁻¹ * (k * l * n) := by group
        _ = _ := by rw [he]; group

/-! ### The normalizer of `𝔞` -/

include hstar hexp in
/-- Every `w ∈ N_G(𝔞)` is `k * a` with `k ∈ N_K(𝔞)` acting on `𝔞` like `w` and
`a ∈ P ∩ N_G(𝔞)`. -/
private theorem exists_mul_eq_of_mem_conjStabilizer {w : GL m ℝ} (hw : w ∈ G)
    (hwN : w ∈ 𝔞.conjStabilizer) : ∃ k : G.orthogonalNormalizer 𝔞,
      ∃ a ∈ G.minimalParabolic 𝔞 H₀, a ∈ 𝔞.conjStabilizer ∧ k * a = w ∧
        ∀ H : 𝔞, (G.orthogonalNormalizerToLinearEquiv 𝔞 k H : Matrix m m ℝ) * w = w * H := by
  obtain ⟨k, hk, X, hX, rfl⟩ :=
    (h𝔞.exists_mul_expUnit_eq_iff_mem_conjStabilizer hstar hexp hw).2 hwN
  refine ⟨⟨k, hk⟩, _, expUnit_mem_minimalParabolic hX, h𝔞.expUnit_mem_conjStabilizer hX, rfl,
    fun H ↦ ?_⟩
  have hc : Commute ((TauCeti.expUnit X : GL m ℝ) : Matrix m m ℝ) H := by
    rw [TauCeti.expUnit_coe]
    exact (h𝔞.commute X hX H H.property).exp_left
  rw [orthogonalNormalizerToLinearEquiv_apply, coe_orthogonalNormalizerRepresentation_apply,
    ← TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup (mem_orthogonalNormalizer.1 hk).2.1,
    Units.val_mul, mul_assoc, Units.inv_mul_cancel_left, mul_assoc, mul_assoc, hc.eq]

/-! ### The Tits system -/

/-- **The Weyl group is generated by the reflections in the walls of a chamber**: for a regular
`H₀`, a group of automorphisms of `𝔞` containing the reflection in every restricted root whose
kernel is a wall of the chamber of `H₀` contains `W(Σ)`. -/
theorem restrictedWeylGroup_le_of_isChamberWall
    (hstar : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra) {H₀ : 𝔞}
    (hH₀ : G.IsRegularElement 𝔞 H₀) {W : Subgroup (𝔞 ≃ₗ[ℝ] 𝔞)}
    (h : ∀ μ : G.restrictedRoots 𝔞, ∀ hμ : (μ : Dual ℝ 𝔞) ≠ 0,
      TauCeti.IsChamberWall (fun ν : G.restrictedRoots 𝔞 ↦ (ν : Dual ℝ 𝔞)) H₀ μ →
        reflection (LinearMap.BilinForm.apply_coroot
          (hB := (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic) hμ) ∈ W) :
    G.restrictedWeylGroup 𝔞 ≤ W := by
  have := h𝔞.finite_restrictedWeylGroup hstar
  have := (G.finite_restrictedRoots 𝔞).to_subtype
  have hne (μ : G.restrictedRoots 𝔞) := (mem_restrictedRoots_iff_exists.1 μ.property).1
  let s (μ : G.restrictedRoots 𝔞) : G.restrictedWeylGroup 𝔞 :=
    ⟨rootReflection (hne μ), rootReflection_mem μ.property (hne μ)⟩
  have htop := Representation.closure_image_isChamberWall_eq_top
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (G.restrictedWeylGroup 𝔞).subtype)
    (α := fun μ : G.restrictedRoots 𝔞 ↦ (μ : Dual ℝ 𝔞)) (x₀ := H₀) (s := s)
    (B := (TauCeti.reTraceForm ℝ m m).restrict 𝔞) (TauCeti.posDef_reTraceForm_restrict 𝔞)
    (fun μ ↦ ⟨_, LinearMap.BilinForm.apply_coroot
      (hB := (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic) (hne μ),
      fun _ ↦ LinearMap.BilinForm.apply_coroot_eq_zero_of_apply_eq_zero
        (TauCeti.isSymm_reTraceForm ℝ m m), by simp [s]⟩)
    (fun w x hx hwx ↦ Subtype.ext <| h𝔞.eq_one_of_forall_pos hstar
      ((isRegularElement_iff_forall_restrictedRoots_apply_ne_zero h𝔞.isSymm h𝔞.commute
        h𝔞.mem_linearLieAlgebra x).2 fun μ hμ ↦ hx ⟨μ, hμ⟩) w.property fun μ _ h0 ↦ by
          have hwx' : (w : 𝔞 ≃ₗ[ℝ] 𝔞) x = x := by simpa using hwx
          rwa [hwx'])
    fun μ ↦ h𝔞.apply_ne_zero hH₀ μ.property
  intro w hw
  have hle : closure (s '' {μ | TauCeti.IsChamberWall
      (fun ν : G.restrictedRoots 𝔞 ↦ (ν : Dual ℝ 𝔞)) H₀ μ}) ≤
        W.comap (G.restrictedWeylGroup 𝔞).subtype := by
    rw [closure_le]
    rintro _ ⟨μ, hμ, rfl⟩
    exact h μ (hne μ) hμ
  have h1 := mem_top (⟨w, hw⟩ : G.restrictedWeylGroup 𝔞)
  rw [← htop] at h1
  exact hle h1

omit h𝔞 in
/-- `w` acts on `𝔞` by the reflection in a restricted root whose kernel is a wall of the chamber of
`H₀`. -/
private def IsWallReflection (G : Subgroup (GL m ℝ)) (H₀ : 𝔞) (w : GL m ℝ) : Prop :=
  ∃ β : G.restrictedRoots 𝔞,
    TauCeti.IsChamberWall (fun ν : G.restrictedRoots 𝔞 ↦ (ν : Dual ℝ 𝔞)) H₀ β ∧
      ∀ H : 𝔞, (w : Matrix m m ℝ) * H * ((w⁻¹ : GL m ℝ) : Matrix m m ℝ) =
        ((H - (β : Dual ℝ 𝔞) H • (TauCeti.reTraceForm ℝ m m).coroot
          (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic (β : Dual ℝ 𝔞) : 𝔞) : Matrix m m ℝ)

omit h𝔞 in
/-- The point of a wall on no other hyperplane, in terms of the restricted roots. -/
private theorem exists_isWallPoint {H₀ : 𝔞} {β : G.restrictedRoots 𝔞}
    (hβ : TauCeti.IsChamberWall (fun ν : G.restrictedRoots 𝔞 ↦ (ν : Dual ℝ 𝔞)) H₀ β) :
    ∃ Y, IsWallPoint G H₀ Y β := by
  obtain ⟨Y, hY, hβY, hspan⟩ := TauCeti.isChamberWall_def.1 hβ
  exact ⟨Y, β.property, hβY, fun μ hμ ↦ TauCeti.mem_closedChamber.1 hY ⟨μ, hμ⟩,
    fun μ hμ h0 ↦ Submodule.mem_span_singleton.1 (hspan ⟨μ, hμ⟩ h0)⟩

include hstar hexp in
/-- The square of an element acting by the reflection in a wall lies in `P`. -/
private theorem IsWallReflection.mul_self_mem {w : GL m ℝ} (h : IsWallReflection G H₀ w)
    (hw : w ∈ G) : w * w ∈ G.minimalParabolic 𝔞 H₀ := by
  obtain ⟨β, -, hwβ⟩ := h
  have hβ0 := (mem_restrictedRoots_iff_exists.1 β.property).1
  have hc (H : 𝔞) : (w : Matrix m m ℝ) * H = (rootReflection hβ0 H : Matrix m m ℝ) * w := by
    rw [reflection_apply, ← hwβ H, Units.inv_mul_cancel_right]
  refine h𝔞.mem_minimalParabolic_of_forall_commute hstar hexp (mul_mem hw hw) fun H hH ↦ ?_
  have h1 := hc (rootReflection hβ0 ⟨H, hH⟩)
  rw [involutive_reflection (LinearMap.BilinForm.apply_coroot hβ0) ⟨H, hH⟩] at h1
  rw [commute_iff_eq, Units.val_mul, mul_assoc, hc ⟨H, hH⟩, ← mul_assoc, h1, mul_assoc]

include hG hstar hexp hcomp hH₀ in
/-- An element acting by the reflection in a wall does not conjugate `P` into itself. -/
private theorem IsWallReflection.exists_notMem {w : GL m ℝ} (h : IsWallReflection G H₀ w)
    (hw : w ∈ G) (hwN : w ∈ 𝔞.conjStabilizer) :
    ∃ b ∈ G.minimalParabolic 𝔞 H₀, w * b * w⁻¹ ∉ G.minimalParabolic 𝔞 H₀ := by
  by_contra! hle
  obtain ⟨β, -, hwβ⟩ := h
  have hβ0 := (mem_restrictedRoots_iff_exists.1 β.property).1
  have hwP := (h𝔞.linearComponentCondition_iff_smul_minimalParabolic_le hG hstar hexp hH₀).1 hcomp
    w hw fun g hg ↦ by simpa [mul_assoc] using hle _ (mem_conjAct_smul_iff.1 hg)
  have hwc := ((h𝔞.mem_minimalParabolic_inf_conjStabilizer_iff hstar hexp H₀.property).1
    ⟨hwP, hwN⟩).2
  -- `w` fixes the coroot `c` of `β`, and sends it to `-c`.
  set c := (TauCeti.reTraceForm ℝ m m).coroot (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic
    (β : Dual ℝ 𝔞)
  have hβc : (β : Dual ℝ 𝔞) c = 2 := LinearMap.BilinForm.apply_coroot hβ0
  have h1 := hwβ c
  rw [(hwc c c.property).eq, Units.mul_inv_cancel_right] at h1
  have h2 := congrArg (β : Dual ℝ 𝔞) (Subtype.ext h1)
  rw [map_sub, map_smul, hβc] at h2
  norm_num at h2

include hG hstar hexp hcomp hH₀ in
/-- The multiplication axiom for the elements of `N_G(𝔞)`. -/
private theorem IsWallReflection.mul_mul_mem {r w b : GL m ℝ} (h : IsWallReflection G H₀ r)
    (hr : r ∈ G) (hrN : r ∈ 𝔞.conjStabilizer) (hw : w ∈ G) (hwN : w ∈ 𝔞.conjStabilizer)
    (hb : b ∈ G.minimalParabolic 𝔞 H₀) :
    (∃ p ∈ G.minimalParabolic 𝔞 H₀, ∃ q ∈ G.minimalParabolic 𝔞 H₀, r * b * w = p * (r * w) * q) ∨
      ∃ p ∈ G.minimalParabolic 𝔞 H₀, ∃ q ∈ G.minimalParabolic 𝔞 H₀, r * b * w = p * w * q := by
  obtain ⟨β, hβ, hrβ⟩ := h
  obtain ⟨Y, hY⟩ := exists_isWallPoint hβ
  obtain ⟨k, a, ha, haN, rfl, hk⟩ :=
    h𝔞.exists_mul_eq_of_mem_conjStabilizer hstar hexp (H₀ := H₀) hr hrN
  obtain ⟨n, c, hc, -, rfl, -⟩ :=
    h𝔞.exists_mul_eq_of_mem_conjStabilizer hstar hexp (H₀ := H₀) hw hwN
  have hk' : G.orthogonalNormalizerToLinearEquiv 𝔞 k = rootReflection hY.ne_zero :=
    LinearEquiv.ext fun H ↦ Subtype.ext <| by
      rw [reflection_apply, ← hrβ H, ← hk H, Units.mul_inv_cancel_right]
  rcases h𝔞.mul_mul_mem_union hG hstar hexp hcomp hH₀ hY hk' n (mul_mem ha hb) with
    ⟨p, hp, q, hq, he⟩ | ⟨p, hp, q, hq, he⟩
  · refine .inl ⟨p, hp, ((n * c : GL m ℝ)⁻¹ * a * (n * c))⁻¹ * (c⁻¹ * q * c),
      mul_mem (inv_mem (h𝔞.inv_mul_mul_mem_of_mem_conjStabilizer hstar hexp ha haN hw hwN))
        (mul_mem (mul_mem (inv_mem hc) hq) hc), ?_⟩
    calc (k * a * b * (n * c) : GL m ℝ) = k * (a * b) * n * c := by group
      _ = _ := by rw [he]; group
  · refine .inr ⟨p, hp, c⁻¹ * q * c, mul_mem (mul_mem (inv_mem hc) hq) hc, ?_⟩
    calc (k * a * b * (n * c) : GL m ℝ) = k * (a * b) * n * c := by group
      _ = _ := by rw [he]; group

include hG hstar hexp hH₀ in
/-- `P` and the stabilizer of `𝔞` generate `G`, as subgroups of `G`. -/
private theorem closure_subgroupOf_eq_top :
    closure (((G.minimalParabolic 𝔞 H₀).subgroupOf G : Set G) ∪ 𝔞.conjStabilizer.subgroupOf G) =
      ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨k, hk, hgk⟩ :=
    h𝔞.exists_mem_doubleCoset_minimalParabolic hG hstar hexp hH₀ g.property
  obtain ⟨p, hp, q, hq, hg⟩ := DoubleCoset.mem_doubleCoset.1 hgk
  have hP := h𝔞.minimalParabolic_le H₀.property
  have hkN := orthogonalNormalizer_le_inf_conjStabilizer G 𝔞 hk
  have : g = ⟨p, hP hp⟩ * ⟨k, hkN.1⟩ * ⟨q, hP hq⟩ := Subtype.ext hg
  rw [this]
  exact mul_mem (mul_mem (subset_closure (.inl (mem_subgroupOf.2 hp)))
    (subset_closure (.inr (mem_subgroupOf.2 hkN.2)))) (subset_closure (.inl (mem_subgroupOf.2 hq)))

include hstar hexp in
/-- `P ∩ N_G(𝔞)` is normal in `N_G(𝔞)`, as subgroups of `G`. -/
private theorem normal_subgroupOf_subgroupOf :
    (((G.minimalParabolic 𝔞 H₀).subgroupOf G).subgroupOf
      (𝔞.conjStabilizer.subgroupOf G)).Normal := by
  refine ⟨fun a ha n ↦ ?_⟩
  simp only [mem_subgroupOf] at ha ⊢
  simpa using h𝔞.inv_mul_mul_mem_of_mem_conjStabilizer hstar hexp ha (mem_subgroupOf.1 a.property)
    (inv_mem (n : G).property) (inv_mem (mem_subgroupOf.1 n.property))

include hG hstar hexp hcomp hH₀ in
/-- The classes of the elements acting by the reflections in the walls generate
`N_G(𝔞) / (P ∩ N_G(𝔞))`. -/
private theorem closure_image_mk_eq_top :
    let _ := h𝔞.normal_subgroupOf_subgroupOf (H₀ := H₀) hstar hexp
    closure ((QuotientGroup.mk : _ → _ ⧸ ((G.minimalParabolic 𝔞 H₀).subgroupOf G).subgroupOf
      (𝔞.conjStabilizer.subgroupOf G)) '' {n | IsWallReflection G H₀ ((n : G) : GL m ℝ)}) = ⊤ := by
  have := h𝔞.normal_subgroupOf_subgroupOf (H₀ := H₀) hstar hexp
  have hstar' : ∀ X ∈ G.linearLieAlgebra, Xᵀ ∈ G.linearLieAlgebra := fun _ hX ↦
    mem_linearLieSubalgebra_iff.1
      (transpose_mem_linearLieSubalgebra_l2_opNorm hstar (mem_linearLieSubalgebra_iff.2 hX))
  intro _
  have hKN := orthogonalNormalizer_le_inf_conjStabilizer G 𝔞
  -- The classes of the elements of `N_K(𝔞)`.
  let φ : G.orthogonalNormalizer 𝔞 →* _ ⧸ ((G.minimalParabolic 𝔞 H₀).subgroupOf G).subgroupOf
      (𝔞.conjStabilizer.subgroupOf G) :=
    (QuotientGroup.mk' _).comp
      (((inclusion (hKN.trans inf_le_left)).codRestrict (𝔞.conjStabilizer.subgroupOf G))
        fun k ↦ mem_subgroupOf.2 (hKN k.property).2)
  set S := closure ((QuotientGroup.mk : _ → _ ⧸ ((G.minimalParabolic 𝔞 H₀).subgroupOf G).subgroupOf
    (𝔞.conjStabilizer.subgroupOf G)) '' {n | IsWallReflection G H₀ ((n : G) : GL m ℝ)})
  have hker {k : G.orthogonalNormalizer 𝔞} (hk : G.orthogonalNormalizerToLinearEquiv 𝔞 k = 1) :
      φ k = 1 :=
    (QuotientGroup.eq_one_iff _).2 (mem_subgroupOf.2 (mem_subgroupOf.2
      (orthogonalCentralizer_le_minimalParabolic G 𝔞 H₀
        (orthogonalNormalizerToLinearEquiv_eq_one_iff.1 hk))))
  have hW : G.restrictedWeylGroup 𝔞 ≤
      (S.comap φ).map (G.orthogonalNormalizerToLinearEquiv 𝔞) := by
    refine h𝔞.restrictedWeylGroup_le_of_isChamberWall hstar' hH₀ fun β hβ0 hβ ↦ ?_
    obtain ⟨-, X, hX, hX0⟩ := mem_restrictedRoots_iff_exists.1 β.property
    obtain ⟨hXG, hXβ⟩ := mem_restrictedRootSpace.1 hX
    obtain ⟨-, k, -, -, hk⟩ := h𝔞.exists_orthogonalNormalizerRepresentation_eq_reflection hβ0
      hXG (hstar' X hXG) hX0 hXβ
    refine mem_map.2 ⟨k, mem_comap.2 (subset_closure ⟨_, ⟨β, hβ, fun H ↦ ?_⟩, rfl⟩),
      LinearEquiv.toLinearMap_injective ((coe_orthogonalNormalizerToLinearEquiv k).trans hk)⟩
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hk H)
    rw [coe_orthogonalNormalizerRepresentation_apply,
      ← TauCeti.coe_inv_eq_transpose_of_mem_unitarySubgroup
        (mem_orthogonalNormalizer.1 k.property).2.1, LinearEquiv.coe_toLinearMap,
      reflection_apply] at h1
    exact h1
  refine eq_top_iff.2 fun c _ ↦ ?_
  induction c using QuotientGroup.induction_on with
  | H n =>
    obtain ⟨k, a, ha, -, hka, -⟩ := h𝔞.exists_mul_eq_of_mem_conjStabilizer hstar hexp (H₀ := H₀)
      (n : G).property (mem_subgroupOf.1 n.property)
    obtain ⟨k', hk', hkk'⟩ := mem_map.1 <| hW <|
      ((h𝔞.linearComponentCondition_iff_range_eq hG hstar hexp).1 hcomp).le ⟨k, rfl⟩
    have h1 : φ (k'⁻¹ * k) = 1 := hker (by rw [map_mul, map_inv, hkk', inv_mul_cancel])
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    have h2 : φ k = QuotientGroup.mk n := QuotientGroup.eq.2 <| by
      simpa [mem_subgroupOf, ← hka] using ha
    rw [← h2, ← h1]
    exact hk'

include hstar hexp in
/-- Acting by the reflection in a wall depends only on the class modulo `P ∩ N_G(𝔞)`. -/
private theorem mk_mem_image_iff (n : 𝔞.conjStabilizer.subgroupOf G) :
    (QuotientGroup.mk n : _ ⧸ ((G.minimalParabolic 𝔞 H₀).subgroupOf G).subgroupOf
      (𝔞.conjStabilizer.subgroupOf G)) ∈
        QuotientGroup.mk ''
          {n : 𝔞.conjStabilizer.subgroupOf G | IsWallReflection G H₀ ((n : G) : GL m ℝ)} ↔
      IsWallReflection G H₀ ((n : G) : GL m ℝ) := by
  refine ⟨?_, fun h ↦ ⟨n, h, rfl⟩⟩
  rintro ⟨r, ⟨β, hβ, hr⟩, hrn⟩
  refine ⟨β, hβ, fun H ↦ ?_⟩
  -- `a = r⁻¹ * n` lies in `P ∩ N_G(𝔞)`, so it commutes with `𝔞`.
  obtain ⟨a, rfl⟩ : ∃ a, n = r * a := ⟨r⁻¹ * n, by group⟩
  have ha := mem_subgroupOf.1 (mem_subgroupOf.1 (QuotientGroup.eq.1 hrn))
  rw [inv_mul_cancel_left] at ha
  have hc := ((h𝔞.mem_minimalParabolic_inf_conjStabilizer_iff hstar hexp H₀.property).1
    ⟨ha, mem_subgroupOf.1 a.property⟩).2 H H.property
  rw [← hr H]
  simp only [coe_mul, Units.val_mul, _root_.mul_inv_rev]
  rw [← mul_assoc, mul_assoc _ _ (H : Matrix m m ℝ), hc.eq, ← mul_assoc, Units.mul_inv_cancel_right]

/-- **The Tits system of a self-adjoint linear group**: let `G` be a closed transpose-stable
subgroup of `GL m ℝ` containing the line `t ↦ exp (t x)` through every symmetric `x` with
`exp x ∈ G` and satisfying the component condition, `𝔞` a maximal abelian subspace of the symmetric
part of its Lie algebra and `H₀ ∈ 𝔞` regular. Then `G` has a Tits system with
`B = G.minimalParabolic 𝔞 H₀` and with `N` the group of the `g ∈ G` such that `g * 𝔞 * g⁻¹ = 𝔞`. Its
simple reflections are the classes of the `g ∈ N` acting on `𝔞` by the reflection in a wall of the
chamber of `H₀` (`Subgroup.IsMaximalAbelianSymmetric.mk_mem_titsSystem_simple_iff`). -/
def titsSystem (hG : IsClosed (G : Set (GL m ℝ))) (hstar : ∀ g ∈ G, star g ∈ G)
    (hexp : ∀ x : Matrix m m ℝ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G)
    (hcomp : G.LinearComponentCondition 𝔞) {H₀ : 𝔞} (hH₀ : G.IsRegularElement 𝔞 H₀) :
    TauCeti.TitsSystem G where
  subgroupB := (G.minimalParabolic 𝔞 H₀).subgroupOf G
  subgroupN := 𝔞.conjStabilizer.subgroupOf G
  closure_subgroupB_union_subgroupN := h𝔞.closure_subgroupOf_eq_top hG hstar hexp hH₀
  intersection_normal := h𝔞.normal_subgroupOf_subgroupOf hstar hexp
  simple := QuotientGroup.mk '' {n | IsWallReflection G H₀ ((n : G) : GL m ℝ)}
  closure_simple := h𝔞.closure_image_mk_eq_top hG hstar hexp hcomp hH₀
  exists_simpleRep_mul_self_mem := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, rfl, mem_subgroupOf.2 (mem_subgroupOf.2
      (hr.mul_self_mem h𝔞 hstar hexp (r : G).property))⟩
  mul_doubleCoset_subset := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨r, rfl, fun w ↦ ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
    obtain ⟨b₃, hb₃, b₄, hb₄, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hy
    have hP := h𝔞.minimalParabolic_le H₀.property
    rcases hr.mul_mul_mem h𝔞 hG hstar hexp hcomp hH₀ (r : G).property (mem_subgroupOf.1 r.property)
      (w : G).property (mem_subgroupOf.1 w.property)
      (mul_mem (mem_subgroupOf.1 hb₂) (mem_subgroupOf.1 hb₃)) with
      ⟨p, hp, q, hq, he⟩ | ⟨p, hp, q, hq, he⟩
    · refine .inl (DoubleCoset.mem_doubleCoset.2 ⟨b₁ * ⟨p, hP hp⟩, mul_mem hb₁
        (mem_subgroupOf.2 hp), ⟨q, hP hq⟩ * b₄, mul_mem (mem_subgroupOf.2 hq) hb₄,
        Subtype.ext ?_⟩)
      calc ((b₁ : GL m ℝ) * r * b₂ * (b₃ * w * b₄) : GL m ℝ)
          = b₁ * (r * (b₂ * b₃) * w) * b₄ := by group
        _ = b₁ * p * (r * w) * (q * b₄) := by rw [he]; group
    · refine .inr (DoubleCoset.mem_doubleCoset.2 ⟨b₁ * ⟨p, hP hp⟩, mul_mem hb₁
        (mem_subgroupOf.2 hp), ⟨q, hP hq⟩ * b₄, mul_mem (mem_subgroupOf.2 hq) hb₄,
        Subtype.ext ?_⟩)
      calc ((b₁ : GL m ℝ) * r * b₂ * (b₃ * w * b₄) : GL m ℝ)
          = b₁ * (r * (b₂ * b₃) * w) * b₄ := by group
        _ = b₁ * p * w * (q * b₄) := by rw [he]; group
  exists_conj_not_mem := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨b, hb, hrb⟩ := hr.exists_notMem h𝔞 hG hstar hexp hcomp hH₀ (r : G).property
      (mem_subgroupOf.1 r.property)
    exact ⟨r, rfl, ⟨⟨b, h𝔞.minimalParabolic_le H₀.property hb⟩, mem_subgroupOf.2 hb⟩,
      fun h ↦ hrb (mem_subgroupOf.1 h)⟩

/-- The subgroup `B` of the Tits system is the minimal parabolic subgroup. -/
@[simp]
theorem titsSystem_subgroupB :
    (h𝔞.titsSystem hG hstar hexp hcomp hH₀).subgroupB = (G.minimalParabolic 𝔞 H₀).subgroupOf G :=
  (rfl)

/-- The subgroup `N` of the Tits system is the stabilizer of `𝔞` under conjugation. -/
@[simp]
theorem titsSystem_subgroupN :
    (h𝔞.titsSystem hG hstar hexp hcomp hH₀).subgroupN = 𝔞.conjStabilizer.subgroupOf G :=
  (rfl)

/-- The simple reflections of the Tits system are the classes of the elements acting on `𝔞` by the
reflection in a restricted root whose kernel is a wall of the chamber of `H₀`. -/
theorem mk_mem_titsSystem_simple_iff (n : (h𝔞.titsSystem hG hstar hexp hcomp hH₀).subgroupN) :
    QuotientGroup.mk n ∈ (h𝔞.titsSystem hG hstar hexp hcomp hH₀).simple ↔
      ∃ β : G.restrictedRoots 𝔞,
        TauCeti.IsChamberWall (fun ν : G.restrictedRoots 𝔞 ↦ (ν : Dual ℝ 𝔞)) H₀ β ∧
          ∀ H : 𝔞, (((n : G) : GL m ℝ) : Matrix m m ℝ) * H *
              ((((n : G) : GL m ℝ)⁻¹ : GL m ℝ) : Matrix m m ℝ) =
            ((H - (β : Dual ℝ 𝔞) H • (TauCeti.reTraceForm ℝ m m).coroot
              (TauCeti.posDef_reTraceForm_restrict 𝔞).anisotropic (β : Dual ℝ 𝔞) : 𝔞) :
                Matrix m m ℝ) :=
  h𝔞.mk_mem_image_iff hstar hexp n

end

end IsMaximalAbelianSymmetric

end Subgroup
