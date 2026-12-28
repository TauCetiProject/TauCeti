/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Positive
public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Basic
import TauCeti.Algebra.Lie.CartanInvolution.Reductive.InnerProduct
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Iwasawa
import TauCeti.Analysis.InnerProductSpace.Trace.Commutator
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The `𝔞`-stable complements of `𝔨 + 𝔞`

Let `θ` be a reductive Cartan involution of a finite-dimensional real Lie algebra `𝔤₀` with Cartan
decomposition `𝔤₀ = 𝔨 ⊕ 𝔭`, and `𝔞` a maximal abelian subspace of `𝔭`. For a regular element `H₀`
of `𝔞` the sum `𝔫₊` of the restricted root spaces positive at `H₀` is a Lie subalgebra normalized
by `𝔞` with `𝔤₀ = (𝔨 + 𝔞) ⊕ 𝔫₊`. This file proves the converse: every Lie subalgebra `𝔫`
normalized by `𝔞` with `𝔤₀ = (𝔨 + 𝔞) ⊕ 𝔫` is the `𝔫₊` of some regular element
(`LieEquiv.IsReductiveCartanInvolution.exists_eq_positiveRestrictedRootSubalgebra`).

## Proof

Fix an inner product `Q` on `𝔤₀` for which the adjoint of `ad x` is `-ad (θ x)`
(`LieEquiv.IsReductiveCartanInvolution.exists_posDef_forall_apply_lie`), and let `H₀ ∈ 𝔞`
represent the functional `H ↦ tr (ad H | 𝔫)` for `Q`. For a nonzero `x ∈ 𝔫 ∩ 𝔤_μ` put
`h = [x, -θ x]`, so that `h ∈ 𝔞`, `Q(h, H) = μ(H) Q(θ x, θ x)` for `H ∈ 𝔞`, and `ad h = [T, T*]` for
`T = ad x`. The trace of `[T, T*]` on the `T`-invariant subspace `𝔫` is positive, unless `𝔫` is
invariant under `T* = -ad (θ x)`, which would put `h` in `𝔞 ∩ 𝔫 = 0`. So
`μ(H₀) Q(θ x, θ x) = Q(h, H₀) = tr (ad h | 𝔫) > 0`. Hence `𝔫` lies in the sum of the restricted root
spaces positive at `H₀`. Both are complements of `𝔨 + 𝔞`, so they are equal; and a restricted root
vanishing at `H₀` would give elements of `𝔤₀` outside `𝔨 + 𝔞 + 𝔫`.

No nilpotence or root-system argument is used: that the roots of `𝔫` form a positive system is part
of the conclusion.

## Main results

* `LieEquiv.IsReductiveCartanInvolution.exists_eq_positiveRestrictedRootSubalgebra`: every
  `𝔞`-stable Lie subalgebra complementing `𝔨 + 𝔞` is the sum of the restricted root spaces positive
  at a regular element.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open Module LieAlgebra

namespace LieEquiv.IsReductiveCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}
  {𝔫 : LieSubalgebra ℝ L}

/-- `Q (⁅x, -θ x⁆, H) = μ(H) Q (θ x, θ x)` for `x` in the restricted root space of `μ`. -/
private theorem apply_lie_neg_apply (h𝔞 : θ.IsMaximalAbelianInP 𝔞) {Q : LinearMap.BilinForm ℝ L}
    (hadj : ∀ x y z, Q ⁅x, y⁆ z = Q y ⁅-θ x, z⁆) {μ : Dual ℝ 𝔞} {x : L}
    (hx : x ∈ 𝔞.restrictedRootSpace μ) (H : 𝔞) :
    Q ⁅x, -θ x⁆ H = μ H * Q (θ x) (θ x) := by
  have h1 := Submodule.mem_restrictedRootSpace.1
    (apply_mem_restrictedRootSpace_neg h𝔞.le_cartanP hx) H
  rw [hadj, ← lie_skew, lie_neg, neg_neg, h1]
  simp

variable [FiniteDimensional ℝ L]

/-- For a nonzero restricted root vector `x ∈ 𝔫`, the trace of `ad ⁅x, -θ x⁆` on `𝔫` is
positive. -/
private theorem trace_restrict_ad_lie_neg_apply_pos (hθ : θ.IsReductiveCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (h𝔫 : ∀ H ∈ 𝔞, ∀ x ∈ 𝔫, ⁅H, x⁆ ∈ 𝔫)
    (hd : Disjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞) 𝔫.toSubmodule)
    {Q : LinearMap.BilinForm ℝ L} (hQ : Q.IsSymm) (hpos : Q.toQuadraticMap.PosDef)
    (hadj : ∀ x y z, Q ⁅x, y⁆ z = Q y ⁅-θ x, z⁆) {μ : Dual ℝ 𝔞} {x : L} (hx𝔫 : x ∈ 𝔫)
    (hx : x ∈ 𝔞.restrictedRootSpace μ) (hx0 : x ≠ 0) (hh : ⁅x, -θ x⁆ ∈ 𝔞) :
    0 < LinearMap.trace ℝ _ ((ad ℝ L ⁅x, -θ x⁆).restrict (p := 𝔫.toSubmodule)
      (q := 𝔫.toSubmodule) (h𝔫 _ hh)) := by
  -- `ad ⁅x, -θ x⁆` is the commutator of `ad x` with its adjoint
  have had : ad ℝ L ⁅x, -θ x⁆ = ad ℝ L x ∘ₗ ad ℝ L (-θ x) - ad ℝ L (-θ x) ∘ₗ ad ℝ L x := by
    ext y
    simp only [ad_apply, LinearMap.sub_apply, LinearMap.comp_apply, lie_lie]
  simp only [had]
  refine LinearMap.BilinForm.trace_restrict_commutator_pos hQ hpos
    (T := ad ℝ L x) (S := ad ℝ L (-θ x)) (hadj x) (W := 𝔫.toSubmodule)
    (fun y hy ↦ 𝔫.lie_mem hx𝔫 hy) (fun y hy ↦ had ▸ h𝔫 _ hh y hy) fun hS ↦ ?_
  -- otherwise `⁅x, -θ x⁆ ∈ 𝔞 ∩ 𝔫 = 0`, so `μ = 0` and `x ∈ 𝔤_0 ∩ 𝔫 = 0`
  have hh𝔫 : ⁅x, -θ x⁆ ∈ 𝔫 := by
    rw [← lie_skew]
    exact neg_mem (hS x hx𝔫)
  have h0 : ⁅x, -θ x⁆ = 0 := Submodule.disjoint_def.1 (hd.mono_left le_sup_right) _ hh hh𝔫
  have hμ : μ = 0 := LinearMap.ext fun H ↦ by
    have h := apply_lie_neg_apply h𝔞 hadj hx H
    rw [h0, map_zero, LinearMap.zero_apply] at h
    exact (mul_eq_zero.1 h.symm).resolve_right
      (hpos _ fun h0 ↦ hx0 (θ.injective (h0.trans (map_zero θ).symm))).ne'
  exact hx0 (Submodule.disjoint_def.1 (h𝔞.disjoint_restrictedRootSpace_zero_of_disjoint
    two_ne_zero.isUnit hθ.involutive hd) x (hμ ▸ hx) hx𝔫)

/-- There is `H₀ ∈ 𝔞` such that `𝔫` lies in the sum of the restricted root spaces positive at
`H₀`. -/
private theorem exists_le_positiveRestrictedRootSpace (hθ : θ.IsReductiveCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (h𝔫 : ∀ H ∈ 𝔞, ∀ x ∈ 𝔫, ⁅H, x⁆ ∈ 𝔫)
    (hd : Disjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞) 𝔫.toSubmodule) :
    ∃ H₀ : 𝔞, 𝔫.toSubmodule ≤ 𝔞.positiveRestrictedRootSpace H₀ := by
  obtain ⟨Q, hQ, hpos, hadj⟩ := hθ.exists_posDef_forall_apply_lie
  -- `χ H` is the trace of `ad H` on `𝔫`
  let r : 𝔞 →ₗ[ℝ] End ℝ 𝔫.toSubmodule :=
    { toFun H := (ad ℝ L (H : L)).restrict (p := 𝔫.toSubmodule) (q := 𝔫.toSubmodule)
        (h𝔫 H H.property)
      map_add' H H' := LinearMap.ext fun x ↦ Subtype.ext (add_lie (H : L) (H' : L) (x : L))
      map_smul' c H := LinearMap.ext fun x ↦ Subtype.ext (smul_lie c (H : L) (x : L)) }
  let χ : Dual ℝ 𝔞 := LinearMap.trace ℝ _ ∘ₗ r
  have hχ_apply (H : 𝔞) : χ H = LinearMap.trace ℝ _ ((ad ℝ L (H : L)).restrict
      (p := 𝔫.toSubmodule) (q := 𝔫.toSubmodule) (h𝔫 H H.property)) := by
    simp only [χ, r, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  have hnd : (Q.restrict 𝔞).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_of_anisotropic _ fun H hH ↦
      Subtype.ext (hpos.anisotropic (H : L) hH)
  let H₀ : 𝔞 := (Q.restrict 𝔞).toDual hnd |>.symm χ
  have hH₀ (H : 𝔞) : Q H₀ H = χ H :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnd) χ H
  refine ⟨H₀, ?_⟩
  rw [← Submodule.iSup_inf_restrictedRootSpace_of_iSup_eq_top (hθ.iSup_restrictedRootSpace_eq_top
    h𝔞.le_cartanP fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy) 𝔫.toSubmodule h𝔫]
  refine iSup_le fun μ x ⟨hx𝔫, hx⟩ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  refine Submodule.restrictedRootSpace_le_positiveRestrictedRootSpace ?_ hx
  -- `μ(H₀) Q (θ x, θ x) = Q (⁅x, -θ x⁆, H₀) = χ ⁅x, -θ x⁆ > 0`
  have hh : ⁅x, -θ x⁆ ∈ 𝔞 := by
    rw [lie_neg, lie_skew]
    exact h𝔞.lie_apply_self_mem hθ.involutive hx
  have hχ : 0 < χ ⟨_, hh⟩ := by
    rw [hχ_apply]
    exact hθ.trace_restrict_ad_lie_neg_apply_pos h𝔞 h𝔫 hd hQ hpos hadj hx𝔫 hx hx0 hh
  rw [← hH₀, hQ.eq, apply_lie_neg_apply h𝔞 hadj hx] at hχ
  exact pos_of_mul_pos_left hχ (hpos.nonneg (θ x))

/-- **Every `𝔞`-stable complement of `𝔨 + 𝔞` is a sum of positive restricted root spaces.** Let `θ`
be a reductive Cartan involution with fixed subalgebra `𝔨`, let `𝔞` be a maximal abelian subspace of
its `-1`-eigenspace, and let `𝔫` be a Lie subalgebra with `[𝔞, 𝔫] ⊆ 𝔫` and `𝔤₀ = (𝔨 + 𝔞) ⊕ 𝔫`.
Then `𝔫` is the sum of the restricted root spaces of the restricted roots positive at some regular
element of `𝔞`. -/
theorem exists_eq_positiveRestrictedRootSubalgebra (hθ : θ.IsReductiveCartanInvolution)
    (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (h𝔫 : ∀ H ∈ 𝔞, ∀ x ∈ 𝔫, ⁅H, x⁆ ∈ 𝔫)
    (hc : IsCompl (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞) 𝔫.toSubmodule) :
    ∃ H₀ : 𝔞, (∀ μ ∈ 𝔞.restrictedRoots, μ H₀ ≠ 0) ∧ 𝔫 = 𝔞.positiveRestrictedRootSubalgebra H₀ := by
  have hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0 := fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy
  obtain ⟨H₀, hle⟩ := hθ.exists_le_positiveRestrictedRootSpace h𝔞 h𝔫 hc.disjoint
  have hd : Disjoint (θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ 𝔞)
      (𝔞.positiveRestrictedRootSpace H₀) :=
    (Submodule.disjoint_positiveRestrictedRootSpace hab).disjoint_sup_left_of_disjoint_sup_right
      (disjoint_fixedSubalgebra_sup_positiveRestrictedRootSpace h𝔞.le_cartanP hab H₀)
  have heq : 𝔫.toSubmodule = 𝔞.positiveRestrictedRootSpace H₀ :=
    eq_of_le_of_inf_le_of_sup_le hle (hd.symm.eq_bot.trans_le bot_le)
      (le_top.trans hc.symm.sup_eq_top.ge)
  refine ⟨H₀, fun μ ↦ apply_ne_zero_of_codisjoint_positiveRestrictedRootSpace h𝔞.le_cartanP hab
    (heq ▸ hc.codisjoint), ?_⟩
  rw [← LieSubalgebra.toSubmodule_inj, Submodule.toSubmodule_positiveRestrictedRootSubalgebra, heq]

end LieEquiv.IsReductiveCartanInvolution
