/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Parabolic.Basic
public import TauCeti.Algebra.Lie.Nilradical
import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Subalgebra
import TauCeti.Algebra.Lie.Killing.NilpotentIdeal

/-!
# The Langlands decomposition and the nilradical of a standard parabolic subalgebra

Let `𝔮_J = 𝔩_J ⊕ 𝔫_J` be the standard parabolic subalgebra of a set `J` of simple restricted roots
of a real Lie algebra `𝔤₀` with a Cartan involution `θ`
(`LieEquiv.IsCartanInvolution.standardParabolic`). This file proves the structure of its two
summands.

The Levi subalgebra `𝔩_J` is stable under `θ`, so it is reductive. With `𝔪` the centralizer of `𝔞`
in `𝔨` and `H'_α` the restricted coroots, put

`𝔪_J = 𝔪 ⊕ span {H'_α | α ∈ J} ⊕ ⨁_{μ ∈ Σ ∩ span J} 𝔤_μ`.

Then `𝔩_J = 𝔪_J ⊕ 𝔞_J`, and this sum is orthogonal for the Killing form `B` of `𝔤₀`: a simple root
`α` vanishes on `H ∈ 𝔞` exactly when `B(H'_α, H) = 0`, so `𝔞_J` is the orthogonal complement in `𝔞`
of the coroots of `J`. As `𝔞_J` is central in `𝔩_J`, `𝔪_J` is an ideal of `𝔩_J`.

The nilradical of `𝔮_J` in the sense of the theory of Lie algebras, the largest nilpotent ideal
`TauCeti.LieAlgebra.nilradical`, is `𝔫_J`. For the Killing form of `𝔤₀`, `𝔮_J` and `𝔫_J` are the
orthogonal complements of each other, and every nilpotent ideal of `𝔮_J` is orthogonal to `𝔮_J`
(`LieSubalgebra.killingForm_eq_zero_of_mem_isNilpotent_ideal`).

## Main definitions

* `LieEquiv.IsCartanInvolution.standardLeviCore`: the summand `𝔪_J` of `𝔩_J`;
  `LieEquiv.IsCartanInvolution.standardLeviCoreIdeal` is `𝔪_J` as an ideal of `𝔩_J`.

## Main results

* `LieEquiv.IsCartanInvolution.hasCentralRadical_standardLevi`: `𝔩_J` is reductive.
* `LieEquiv.IsCartanInvolution.standardLeviCore_sup_splitComponent`,
  `LieEquiv.IsCartanInvolution.disjoint_standardLeviCore_splitComponent`: `𝔩_J = 𝔪_J ⊕ 𝔞_J`.
* `LieEquiv.IsCartanInvolution.lie_mem_standardLeviCore`: `𝔪_J` is an ideal of `𝔩_J`.
* `LieEquiv.IsCartanInvolution.mem_standardParabolic_iff_forall_killingForm`,
  `LieEquiv.IsCartanInvolution.mem_standardNilradical_iff_forall_killingForm`: `𝔮_J` and `𝔫_J` are
  the orthogonal complements of each other for the Killing form.
* `LieEquiv.IsCartanInvolution.nilradical_standardParabolic`: `𝔫_J` is the nilradical of `𝔮_J`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open LieAlgebra Module Set

namespace LieEquiv.IsCartanInvolution

open Submodule

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}
  {hθ : θ.IsCartanInvolution} {h𝔞 : θ.IsMaximalAbelianInP 𝔞}
  (b : (hθ.restrictedRootPairing h𝔞).indivisible.Base) (J : Set b.support)

/-! ### Reductivity of the Levi subalgebra -/

/-- **The standard Levi subalgebra `𝔩_J` is reductive**: its radical is its centre. -/
theorem hasCentralRadical_standardLevi : HasCentralRadical ℝ (standardLevi b J) :=
  hθ.hasCentralRadical_of_forall_apply_mem fun _ ↦ apply_mem_standardLevi_iff.mpr

/-! ### The Langlands decomposition -/

/-- The summand `𝔪_J = 𝔪 ⊕ span {H'_α | α ∈ J} ⊕ ⨁_{μ ∈ Σ_J} 𝔤_μ` of the standard Levi subalgebra
`𝔩_J = 𝔪_J ⊕ 𝔞_J`, where `𝔪` is the centralizer of `𝔞` in `𝔨` and `H'_α` is the restricted coroot of
`α`. -/
noncomputable def standardLeviCore : Submodule ℝ L :=
  𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule ⊔
    span ℝ ((fun j : b.support ↦
      ((hθ.restrictedRootPairing h𝔞).indivisible.coroot j : L)) '' J) ⊔
    ⨆ μ ∈ 𝔞.restrictedRoots ∩ simpleRootSpan b J, 𝔞.restrictedRootSpace μ

theorem standardLeviCore_def : standardLeviCore b J =
    𝔞.restrictedRootSpace 0 ⊓ θ.toLieHom.fixedSubalgebra.toSubmodule ⊔
      span ℝ ((fun j : b.support ↦
        ((hθ.restrictedRootPairing h𝔞).indivisible.coroot j : L)) '' J) ⊔
      ⨆ μ ∈ 𝔞.restrictedRoots ∩ simpleRootSpan b J, 𝔞.restrictedRootSpace μ :=
  (rfl)

variable {b J}

/-- A simple root `α` vanishes on `H ∈ 𝔞` exactly when `H` is orthogonal to the coroot `H'_α`. -/
private theorem killingForm_coroot_eq_zero_iff {j : b.support} {H : 𝔞} :
    killingForm ℝ L ((hθ.restrictedRootPairing h𝔞).indivisible.coroot j : L) H = 0 ↔
      (hθ.restrictedRootPairing h𝔞).indivisible.root j H = 0 := by
  rw [RootPairing.indivisible_root, RootPairing.indivisible_coroot, restrictedRootPairing_root,
    restrictedRootPairing_coroot]
  exact hθ.killingForm_restrictedCoroot_eq_zero_iff h𝔞.le_cartanP (mem_restrictedRoots.mp
    (j : {i // (hθ.restrictedRootPairing h𝔞).IsIndivisible i}).val.property).1

/-- `𝔪_J` is orthogonal to `𝔞_J` for the Killing form. -/
private theorem killingForm_eq_zero_of_mem_standardLeviCore {x H : L}
    (hx : x ∈ standardLeviCore b J) (hH : H ∈ splitComponent b J) : killingForm ℝ L x H = 0 := by
  have hH𝔞 := splitComponent_le hH
  suffices standardLeviCore b J ≤ LinearMap.ker ((killingForm ℝ L).flip H) from this hx
  refine sup_le (sup_le (fun y hy ↦ ?_) (span_le.mpr ?_)) (iSup₂_le fun μ hμ y hy ↦ ?_)
  · exact killingForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP hy.2 (h𝔞.le_cartanP hH𝔞)
  · rintro _ ⟨j, hj, rfl⟩
    exact killingForm_coroot_eq_zero_iff (H := ⟨H, hH𝔞⟩).mpr
      (coe_mem_splitComponent_iff.mp hH j hj)
  · exact killingForm_eq_zero_of_mem_restrictedRootSpace hy (h𝔞.le_restrictedRootSpace_zero hH𝔞)
      (by simpa using (mem_restrictedRoots.mp hμ.1).1)

variable (b J) in
/-- **`𝔩_J = 𝔪_J + 𝔞_J`.** The sum is direct by
`LieEquiv.IsCartanInvolution.disjoint_standardLeviCore_splitComponent`. -/
theorem standardLeviCore_sup_splitComponent :
    standardLeviCore b J ⊔ splitComponent b J = (standardLevi b J).toSubmodule := by
  have := hθ.finiteDimensional
  set W : Submodule ℝ L := span ℝ ((fun j : b.support ↦
    ((hθ.restrictedRootPairing h𝔞).indivisible.coroot j : L)) '' J) with hW
  have hW𝔞 : W ≤ 𝔞 := span_le.mpr (by rintro _ ⟨j, -, rfl⟩; exact Subtype.property _)
  -- `𝔞` is the orthogonal sum of the span of the coroots of `J` and `𝔞_J`.
  have h𝔞W : 𝔞 = W ⊔ splitComponent b J := by
    refine le_antisymm (fun x hx ↦ ?_) (sup_le hW𝔞 splitComponent_le)
    have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
      (LieModule.traceForm_isSymm ℝ L L).isRefl
      (hθ.nondegenerate_killingForm_restrict (hW𝔞.trans h𝔞.le_cartanP))
    obtain ⟨w, hw, y, hy, rfl⟩ := mem_sup.mp (hc.sup_eq_top ▸ mem_top (x := x))
    refine add_mem_sup hw ?_
    have hy𝔞 : y ∈ 𝔞 := (add_mem_cancel_left (hW𝔞 hw)).mp hx
    exact (coe_mem_splitComponent_iff (X := ⟨y, hy𝔞⟩)).mpr fun j hj ↦
      killingForm_coroot_eq_zero_iff.mp (hy _ (subset_span ⟨j, hj, rfl⟩))
  rw [toSubmodule_standardLevi_eq_sup,
    h𝔞.restrictedRootSpace_zero_eq_sup two_ne_zero.isUnit hθ.involutive, standardLeviCore_def,
    ← hW]
  have hcomm (A C : Submodule ℝ L) :
      A ⊔ W ⊔ C ⊔ splitComponent b J = A ⊔ (W ⊔ splitComponent b J) ⊔ C := by ac_rfl
  rw [hcomm, ← h𝔞W]

variable (b J) in
/-- **`𝔪_J ∩ 𝔞_J = 0`.** -/
theorem disjoint_standardLeviCore_splitComponent :
    Disjoint (standardLeviCore b J) (splitComponent b J) := by
  refine disjoint_def.mpr fun x hx hx' ↦ ?_
  by_contra h0
  exact (hθ.killingForm_apply_self_pos_of_mem_cartanP (h𝔞.le_cartanP (splitComponent_le hx'))
    h0).ne' (killingForm_eq_zero_of_mem_standardLeviCore hx hx')

/-- `𝔪_J` is the orthogonal complement of `𝔞_J` in `𝔩_J` for the Killing form. -/
theorem mem_standardLeviCore_iff {x : L} : x ∈ standardLeviCore b J ↔
    x ∈ standardLevi b J ∧ ∀ H ∈ splitComponent b J, killingForm ℝ L x H = 0 := by
  refine ⟨fun hx ↦ ⟨?_, fun H ↦ killingForm_eq_zero_of_mem_standardLeviCore hx⟩, fun ⟨hx, h⟩ ↦ ?_⟩
  · exact (standardLeviCore_sup_splitComponent b J).le (mem_sup_left hx)
  rw [← LieSubalgebra.mem_toSubmodule, ← standardLeviCore_sup_splitComponent] at hx
  obtain ⟨m, hm, H, hH, rfl⟩ := mem_sup.mp hx
  have h0 := h H hH
  rw [map_add, LinearMap.add_apply, killingForm_eq_zero_of_mem_standardLeviCore hm hH,
    zero_add] at h0
  have hH0 : H = 0 := by
    by_contra hne
    exact (hθ.killingForm_apply_self_pos_of_mem_cartanP (h𝔞.le_cartanP (splitComponent_le hH))
      hne).ne' h0
  rwa [hH0, add_zero]

/-- **`𝔪_J` is an ideal of `𝔩_J`**: `[𝔩_J, 𝔪_J] ⊆ 𝔪_J`. In particular `𝔪_J` is a subalgebra. -/
theorem lie_mem_standardLeviCore {x y : L} (hx : x ∈ standardLevi b J)
    (hy : y ∈ standardLeviCore b J) : ⁅x, y⁆ ∈ standardLeviCore b J := by
  rw [mem_standardLeviCore_iff] at hy ⊢
  refine ⟨(standardLevi b J).lie_mem hx hy.1, fun H hH ↦ ?_⟩
  rw [LieModule.traceForm_apply_lie_apply, ← lie_skew, mem_standardLevi_iff.mp hy.1 H hH, neg_zero,
    map_zero]

variable (b J) in
/-- The summand `𝔪_J` as an ideal of the standard Levi subalgebra `𝔩_J`. -/
noncomputable def standardLeviCoreIdeal : LieIdeal ℝ (standardLevi b J) where
  toSubmodule := (standardLeviCore b J).comap (standardLevi b J).toSubmodule.subtype
  lie_mem {x _} hy := lie_mem_standardLeviCore x.property hy

@[simp]
theorem mem_standardLeviCoreIdeal {x : standardLevi b J} :
    x ∈ standardLeviCoreIdeal b J ↔ (x : L) ∈ standardLeviCore b J :=
  Iff.rfl

/-! ### The Killing form on the parabolic subalgebra and its nilradical -/

/-- `𝔮_J` and `𝔫_J` are orthogonal for the Killing form. -/
theorem killingForm_eq_zero_of_mem_standardNilradical {x y : L} (hx : x ∈ standardParabolic b J)
    (hy : y ∈ standardNilradical b J) : killingForm ℝ L x y = 0 := by
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  rw [← LieSubalgebra.mem_toSubmodule,
    toSubmodule_standardParabolic_eq_nonnegEigenspaces (fun j ↦ (hX j).1) fun j ↦ (hX j).2,
    nonnegEigenspaces_ad_eq_iSup_restrictedRootSpace (hθ.iSup_restrictedRootSpace_eq_top
      h𝔞.le_cartanP fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy)] at hx
  rw [standardNilradical_eq_positiveRestrictedRootSpace (fun j ↦ (hX j).1) fun j ↦ (hX j).2] at hy
  suffices ⨆ (μ : Dual ℝ 𝔞) (_ : 0 ≤ μ X), 𝔞.restrictedRootSpace μ ≤
      LinearMap.ker ((killingForm ℝ L).flip y) from this hx
  refine iSup₂_le fun μ hμ z hz ↦ ?_
  refine positiveRestrictedRootSpace_le_iff (N := LinearMap.ker (killingForm ℝ L z)).mpr
    (fun ν hν w hw ↦ killingForm_eq_zero_of_mem_restrictedRootSpace hz hw fun h ↦ ?_) hy
  have := LinearMap.congr_fun h X
  rw [LinearMap.add_apply, LinearMap.zero_apply] at this
  exact (add_pos_of_nonneg_of_pos hμ hν).ne' this

/-- **`𝔮_J` is the orthogonal complement of `𝔫_J`** for the Killing form. -/
theorem mem_standardParabolic_iff_forall_killingForm {x : L} :
    x ∈ standardParabolic b J ↔ ∀ n ∈ standardNilradical b J, killingForm ℝ L x n = 0 := by
  refine ⟨fun hx n ↦ killingForm_eq_zero_of_mem_standardNilradical hx, fun h ↦ ?_⟩
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  have hq := toSubmodule_standardParabolic_eq_nonnegEigenspaces (fun j ↦ (hX j).1) fun j ↦ (hX j).2
  have hn := standardNilradical_eq_positiveRestrictedRootSpace (fun j ↦ (hX j).1) fun j ↦ (hX j).2
  -- `𝔤₀ = 𝔮_J + θ 𝔫_J`.
  have htop : (standardParabolic b J).toSubmodule ⊔ 𝔞.positiveRestrictedRootSpace (-X) = ⊤ := by
    rw [hq, nonnegEigenspaces_ad_sup_positiveRestrictedRootSpace_neg_eq_top
      (hθ.iSup_restrictedRootSpace_eq_top h𝔞.le_cartanP fun _ hx _ hy ↦ h𝔞.lie_eq_zero hx hy)]
  obtain ⟨q, hqm, m, hm, rfl⟩ := mem_sup.mp (htop ▸ mem_top (x := x))
  have hθm : θ m ∈ standardNilradical b J := by
    rw [hn, ← neg_neg X, ← map_positiveRestrictedRootSpace h𝔞.le_cartanP]
    exact mem_map_of_mem hm
  have h0 := h _ hθm
  rw [map_add, LinearMap.add_apply, killingForm_eq_zero_of_mem_standardNilradical hqm hθm,
    zero_add] at h0
  have hm0 : m = 0 := by
    by_contra hne
    exact (hθ.killingForm_apply_apply_neg hne).ne h0
  rwa [hm0, add_zero]

/-- **`𝔫_J` is the orthogonal complement of `𝔮_J`** for the Killing form. -/
theorem mem_standardNilradical_iff_forall_killingForm {x : L} :
    x ∈ standardNilradical b J ↔ ∀ q ∈ standardParabolic b J, killingForm ℝ L x q = 0 := by
  refine ⟨fun hx q hq ↦ ?_, fun h ↦ ?_⟩
  · rw [LieModule.traceForm_comm]
    exact killingForm_eq_zero_of_mem_standardNilradical hq hx
  have hx : x ∈ standardParabolic b J := mem_standardParabolic_iff_forall_killingForm.mpr
    fun n hn ↦ h n (standardNilradical_le_standardParabolic hn)
  rw [← LieSubalgebra.mem_toSubmodule, ← standardLevi_sup_standardNilradical] at hx
  obtain ⟨l, hl, n, hn, rfl⟩ := mem_sup.mp hx
  have hθl := standardLevi_le_standardParabolic (apply_mem_standardLevi_iff.mpr hl)
  have h0 := h _ hθl
  rw [map_add, LinearMap.add_apply, LieModule.traceForm_comm ℝ L L n,
    killingForm_eq_zero_of_mem_standardNilradical hθl hn, add_zero] at h0
  have hl0 : l = 0 := by
    by_contra hne
    exact (hθ.killingForm_apply_apply_neg hne).ne h0
  rwa [hl0, zero_add]

/-- `𝔫_J` is a nilpotent Lie algebra. -/
instance isNilpotent_standardNilradicalIdeal :
    LieRing.IsNilpotent (standardNilradicalIdeal b J) := by
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  have hn := standardNilradical_eq_positiveRestrictedRootSpace (fun j ↦ (hX j).1) fun j ↦ (hX j).2
  have := hθ.lieRing_isNilpotent_positiveRestrictedRootSubalgebra X
  let f : standardNilradicalIdeal b J →ₗ⁅ℝ⁆ 𝔞.positiveRestrictedRootSubalgebra X :=
    { toFun x := ⟨x.val.val, mem_positiveRestrictedRootSubalgebra.mpr
        (hn.le (mem_standardNilradicalIdeal.mp x.property))⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := rfl }
  exact Function.Injective.lieAlgebra_isNilpotent (f := f) fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : 𝔞.positiveRestrictedRootSubalgebra X ↦ (z : L)) h))

variable (b J) in
/-- **`𝔫_J` is the nilradical of `𝔮_J`**, its largest nilpotent ideal. -/
@[simp]
theorem nilradical_standardParabolic :
    TauCeti.LieAlgebra.nilradical ℝ (standardParabolic b J) = standardNilradicalIdeal b J := by
  refine le_antisymm ((TauCeti.LieAlgebra.nilradical_le_iff _ _).mpr fun I hI x hx ↦ ?_)
    (LieIdeal.le_nilradical _ _ _ inferInstance)
  rw [mem_standardNilradicalIdeal, mem_standardNilradical_iff_forall_killingForm]
  exact fun q hq ↦ LieSubalgebra.killingForm_eq_zero_of_mem_isNilpotent_ideal (y := ⟨q, hq⟩)
    standardNilradical_le_standardParabolic
    (fun v ↦ mem_standardParabolic_iff_forall_killingForm.mpr) I hx

end LieEquiv.IsCartanInvolution
