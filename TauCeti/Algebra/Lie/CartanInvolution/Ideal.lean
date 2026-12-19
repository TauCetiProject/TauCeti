/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.Killing.CompactIdeal
public import TauCeti.Algebra.Lie.Submodule.DirectSum
public import Mathlib.Algebra.Lie.Prod
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Subalgebra.Automorphism

/-!
# Cartan involutions and the ideals

A Cartan involution `θ` of a real semisimple Lie algebra `𝔤₀` preserves every ideal: the Killing
form `B` vanishes between two ideals with trivial intersection, while `B(x, θ x) < 0` for `x ≠ 0`,
so a nonzero ideal meets its image under `θ`, and the ideals of `𝔤₀` form a Boolean algebra. The
restriction of `θ` to an ideal is a Cartan involution of the ideal, because the Killing form of an
ideal is the restriction of that of `𝔤₀`. Conversely, when `𝔤₀` is finite-dimensional,
Cartan involutions of the summands of an internal direct sum of ideals, in particular of the simple
ideals, assemble into a Cartan involution of `𝔤₀`. Finally `θ` is the identity on the compact
ideal `LieAlgebra.compactIdeal`, the sum of the simple ideals on which the Killing form is negative
definite, and the `-1`-eigenspace `𝔭` of `θ` lies in the noncompact ideal
`LieAlgebra.noncompactIdeal`, the sum of the other simple ideals.

Simple ideals are the atoms of the lattice of Lie ideals, as in Mathlib's
`LieAlgebra.IsSemisimple`. The general material used here lives elsewhere: the vanishing of the
Killing form between ideals with trivial intersection (`LieIdeal.killingForm_eq_zero_of_disjoint`)
in `TauCeti/Algebra/Lie/Killing/Basic.lean`, the compact and noncompact ideals, with their
stability under every automorphism (`LieEquiv.map_compactIdeal`, `LieEquiv.map_noncompactIdeal`),
in `TauCeti/Algebra/Lie/Killing/CompactIdeal.lean`, the assembly `LieEquiv.ofIsInternal` of
automorphisms of the summands of an internal direct sum of Lie ideals in
`TauCeti/Algebra/Lie/Submodule/DirectSum.lean`, and `LieAlgebra.IsSemisimple.isInternal_atoms` in
`TauCeti/Algebra/Lie/Submodule/Decomposition.lean`.

## Main results

* `LieEquiv.IsCartanInvolution.map_eq`: a Cartan involution preserves every ideal.
* `LieEquiv.IsCartanInvolution.restrictIdeal`,
  `LieEquiv.IsCartanInvolution.isCartanInvolution_restrictIdeal`: the restriction of a Cartan
  involution to an ideal is a Cartan involution of the ideal.
* `LieEquiv.isCartanInvolution_ofIsInternal`: Cartan involutions of the summands of an internal
  direct sum of ideals of a finite-dimensional Lie algebra assemble into a Cartan involution.
* `LieEquiv.IsCartanInvolution.forall_apply_eq_iff`: an ideal has negative definite Killing form
  exactly when a Cartan involution fixes it pointwise.
* `LieEquiv.IsCartanInvolution.apply_eq_of_mem_compactIdeal`: a Cartan involution is the identity
  on the compact ideal.
* `LieEquiv.IsCartanInvolution.cartanP_le_noncompactIdeal`: `𝔭` lies in the noncompact ideal.
* `LieEquiv.not_isCartanInvolution_prodComm`: the flip of `L × L` is not a Cartan involution for
  nontrivial `L`.

## References

* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §7.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §2.
-/

public section

open LieAlgebra LieModule

namespace LieEquiv

/-! ### Cartan involutions preserve the ideals -/

section Preserve

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L}

namespace IsCartanInvolution

/-- A nonzero Lie ideal meets its image under a Cartan involution. -/
theorem inf_map_ne_bot (hθ : θ.IsCartanInvolution) {I : LieIdeal K L} (hI : I ≠ ⊥) :
    I ⊓ I.map θ.toLieHom ≠ ⊥ := by
  intro h
  obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff I.toSubmodule).mp
    ((LieSubmodule.toSubmodule_eq_bot I).not.mpr hI)
  exact (hθ.killingForm_apply_apply_neg hx₀).ne
    (LieIdeal.killingForm_eq_zero_of_disjoint (disjoint_iff.mpr h) hx (LieIdeal.mem_map hx))

/-- A Cartan involution maps every Lie ideal onto itself. -/
theorem map_eq (hθ : θ.IsCartanInvolution) (I : LieIdeal K L) : I.map θ.toLieHom = I := by
  have := hθ.isSemisimple
  have hθθ (J : LieIdeal K L) : (J.map θ.toLieHom).map θ.toLieHom = J := by
    ext x
    rw [LieIdeal.mem_map_equiv, LieIdeal.mem_map_equiv, hθ.symm_apply, hθ.symm_apply,
      hθ.involutive]
  -- The ideals of the semisimple `L` form a Boolean algebra. The ideal `J = θ(I) ⊓ Iᶜ` has
  -- `θ(J) ≤ I`, so `J ⊓ θ(J) ≤ Iᶜ ⊓ I = ⊥`, and `J = ⊥` since a nonzero ideal meets its image.
  set J := I.map θ.toLieHom ⊓ Iᶜ
  have hJ : J ⊓ J.map θ.toLieHom = ⊥ := le_bot_iff.mp <|
    (inf_le_inf inf_le_right ((hθθ I).symm ▸ LieIdeal.map_mono inf_le_left)).trans
      (compl_inf_self I).le
  have hle : I.map θ.toLieHom ≤ I :=
    disjoint_compl_right_iff.mp (disjoint_iff.mpr (not_not.mp fun hne ↦ hθ.inf_map_ne_bot hne hJ))
  refine le_antisymm hle ?_
  conv_lhs => rw [← hθθ I]
  exact LieIdeal.map_mono hle

/-- A Cartan involution maps every Lie ideal into itself. -/
theorem apply_mem (hθ : θ.IsCartanInvolution) {I : LieIdeal K L} {x : L} (hx : x ∈ I) :
    θ x ∈ I :=
  hθ.map_eq I ▸ LieIdeal.mem_map hx

/-- The restriction of a Cartan involution `θ` to a Lie ideal `I`, which `θ` preserves
(`LieEquiv.IsCartanInvolution.apply_mem`). It is a Cartan involution of `I`
(`LieEquiv.IsCartanInvolution.isCartanInvolution_restrictIdeal`). -/
def restrictIdeal (hθ : θ.IsCartanInvolution) (I : LieIdeal K L) : I ≃ₗ⁅K⁆ I :=
  θ.ofSubalgebras I.toLieSubalgebra I.toLieSubalgebra <|
    LieSubalgebra.map_eq_self_of_involutive θ hθ.involutive fun _ ↦ hθ.apply_mem

@[simp]
theorem coe_restrictIdeal_apply (hθ : θ.IsCartanInvolution) (I : LieIdeal K L) (x : I) :
    (hθ.restrictIdeal I x : L) = θ x :=
  θ.ofSubalgebras_apply I.toLieSubalgebra I.toLieSubalgebra _ x

/-- The fixed subalgebra of the restriction of `θ` to `I` consists of the elements of `I` fixed
by `θ`. -/
theorem mem_fixedSubalgebra_restrictIdeal (hθ : θ.IsCartanInvolution) {I : LieIdeal K L}
    {x : I} :
    x ∈ (hθ.restrictIdeal I).toLieHom.fixedSubalgebra ↔ (x : L) ∈ θ.toLieHom.fixedSubalgebra := by
  simp [Subtype.ext_iff]

/-- The `-1`-eigenspace of the restriction of `θ` to `I` is `I ∩ 𝔭`. -/
theorem mem_cartanP_restrictIdeal (hθ : θ.IsCartanInvolution) {I : LieIdeal K L} {x : I} :
    x ∈ (hθ.restrictIdeal I).cartanP ↔ (x : L) ∈ θ.cartanP := by
  simp [mem_cartanP, Subtype.ext_iff]

/-- **The restriction of a Cartan involution to a Lie ideal is a Cartan involution** of the
ideal. -/
theorem isCartanInvolution_restrictIdeal (hθ : θ.IsCartanInvolution) (I : LieIdeal K L) :
    (hθ.restrictIdeal I).IsCartanInvolution := by
  have := hθ.finiteDimensional
  refine isCartanInvolution_iff.mpr ⟨fun x ↦ Subtype.ext ?_, fun x hx ↦ ?_⟩
  · simp [hθ.involutive (x : L)]
  · rw [← LieIdeal.killingForm_apply_apply_coe, coe_restrictIdeal_apply]
    exact hθ.killingForm_apply_apply_neg (by simpa using hx)

end IsCartanInvolution

end Preserve

/-! ### Assembling Cartan involutions of the summands of an internal direct sum -/

section IsCartanInvolutionOfIsInternal

variable {K L ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] [DecidableEq ι] {I : ι → LieIdeal K L}
  (h : DirectSum.IsInternal fun i ↦ (I i).toSubmodule) {θ : ∀ i, I i ≃ₗ⁅K⁆ I i}

/-- Cartan involutions of the summands of an internal direct sum of Lie ideals of a
finite-dimensional Lie algebra assemble into a Cartan involution. With
`LieAlgebra.IsSemisimple.isInternal_atoms` this applies to the simple ideals of a semisimple Lie
algebra. -/
theorem isCartanInvolution_ofIsInternal [FiniteDimensional K L]
    (hθ : ∀ i, (θ i).IsCartanInvolution) : (ofIsInternal h θ).IsCartanInvolution := by
  classical
  set f := ofIsInternal h θ
  refine isCartanInvolution_iff.mpr ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hθθ : (fun i ↦ (θ i).trans (θ i)) = fun _ ↦ LieEquiv.refl :=
      funext fun i ↦ LieEquiv.ext (hθ i).involutive
    rw [← LieEquiv.trans_apply, ofIsInternal_trans, hθθ, ofIsInternal_refl, LieEquiv.refl_apply]
  -- Write `x` as the sum of its components `d i ∈ I i`; the Killing form splits over them.
  set d := (DirectSum.lieModuleEquivOfIsInternal I h).symm x
  have hx' : ∑ i ∈ d.support, (d i : L) = x :=
    DirectSum.sum_support_lieModuleEquivOfIsInternal_symm h x
  have hsum : killingForm K L x (f x) =
      ∑ i ∈ d.support, killingForm K (I i) (d i) (θ i (d i)) := by
    rw [← hx', map_sum f, LieIdeal.killingForm_sum_sum (y := fun i ↦ f (d i))
      (fun i j hij ↦ h.lieSubmodule_disjoint hij) _ (fun i ↦ (d i).property)
      (fun i ↦ by rw [ofIsInternal_apply_coe]; exact (θ i _).property)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ofIsInternal_apply_coe, LieIdeal.killingForm_apply_apply_coe]
  rw [hsum]
  refine Finset.sum_neg (fun i hi ↦ (hθ i).killingForm_apply_apply_neg
    (DFinsupp.mem_support_iff.mp hi)) (Finset.nonempty_of_ne_empty fun hd0 ↦ ?_)
  exact hx (by rw [← hx', hd0, Finset.sum_empty])

end IsCartanInvolutionOfIsInternal

/-! ### The flip of `L × L` -/

/-- The swap of the factors of `L × L` is not a Cartan involution when `L` is nontrivial. -/
theorem not_isCartanInvolution_prodComm {K L : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [LieRing L] [LieAlgebra K L] [Nontrivial L] :
    ¬ (LieEquiv.prodComm (R := K) (L₁ := L) (L₂ := L)).IsCartanInvolution := by
  -- For `x ≠ 0` the flip sends `(x, 0)` into the ideal `0 × L`, which meets `L × 0` trivially and
  -- so is Killing orthogonal to it, whereas a Cartan involution has `B(v, θ v) < 0` for `v ≠ 0`.
  intro hθ
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hd : Disjoint (LieHom.snd K L L).ker (LieHom.fst K L L).ker :=
    disjoint_iff.mpr <| eq_bot_iff.mpr fun p hp ↦ by
      obtain ⟨h2, h1⟩ := (LieSubmodule.mem_inf _ _ _).mp hp
      exact (LieSubmodule.mem_bot _).mpr (Prod.ext (by simpa using h1) (by simpa using h2))
  exact (hθ.killingForm_apply_apply_neg (x := (x, 0)) (by simp [hx])).ne
    (LieIdeal.killingForm_eq_zero_of_disjoint hd (by simp) (by simp))

end LieEquiv

namespace LieEquiv.IsCartanInvolution

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L}

/-- A Lie ideal has negative definite Killing form exactly when a Cartan involution fixes it
pointwise. -/
theorem forall_apply_eq_iff (hθ : θ.IsCartanInvolution) (I : LieIdeal K L) :
    (∀ x ∈ I, θ x = x) ↔ ∀ x ∈ I, x ≠ 0 → killingForm K L x x < 0 := by
  refine ⟨fun h x hx hx₀ ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [h x hx] using hθ.killingForm_apply_apply_neg hx₀
  · -- `x - θ x` lies in `I ∩ 𝔭`, where the Killing form is both negative and positive definite.
    have hp : x - θ x ∈ θ.cartanP := sub_apply_mem_cartanP hθ.involutive x
    have hpI : x - θ x ∈ I := sub_mem hx (hθ.apply_mem hx)
    by_contra hne
    have hne' : x - θ x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact (h _ hpI hne').asymm (hθ.killingForm_apply_self_pos_of_mem_cartanP hp hne')

/-- A Cartan involution is the identity on the compact ideal. -/
theorem apply_eq_of_mem_compactIdeal (hθ : θ.IsCartanInvolution) {x : L}
    (hx : x ∈ compactIdeal K L) : θ x = x := by
  have hle : (compactIdeal K L).toSubmodule ≤ θ.toLieHom.fixedSubalgebra.toSubmodule := by
    rw [compactIdeal_def, LieSubmodule.sSup_toSubmodule, sSup_le_iff]
    rintro _ ⟨I, ⟨-, hIP⟩, rfl⟩ x hx
    exact (LieSubalgebra.mem_toSubmodule _).mpr <| LieHom.mem_fixedSubalgebra.mpr <|
      (hθ.forall_apply_eq_iff I).mpr hIP x hx
  exact LieHom.mem_fixedSubalgebra.mp ((LieSubalgebra.mem_toSubmodule _).mp (hle hx))

/-- The `-1`-eigenspace `𝔭` of a Cartan involution lies in the noncompact ideal. -/
theorem cartanP_le_noncompactIdeal (hθ : θ.IsCartanInvolution) :
    θ.cartanP ≤ (noncompactIdeal K L).toSubmodule := by
  have := hθ.isSemisimple
  intro x hx
  have hc := LieAlgebra.isCompl_compactIdeal_noncompactIdeal (K := K) (L := L)
  have htop : (compactIdeal K L).toSubmodule ⊔ (noncompactIdeal K L).toSubmodule = ⊤ := by
    rw [← LieSubmodule.sup_toSubmodule, hc.sup_eq_top, LieSubmodule.top_toSubmodule]
  obtain ⟨c, hcm, n, hn, rfl⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : x ∈ _)
  have hθn : θ n ∈ noncompactIdeal K L := by
    rw [← θ.map_noncompactIdeal]
    exact LieIdeal.mem_map hn
  -- `θ (c + n) = -(c + n)` and `θ c = c` give `2 c = -(n + θ n)`, in both ideals.
  have h2 : (2 : K) • c = -(n + θ n) := by
    have := mem_cartanP.mp hx
    rw [map_add, hθ.apply_eq_of_mem_compactIdeal hcm] at this
    linear_combination (norm := module) this
  have h2c : (2 : K) • c = 0 :=
    (LieSubmodule.mem_bot _).mp <| hc.disjoint.le_bot <| (LieSubmodule.mem_inf _ _ _).mpr
      ⟨SMulMemClass.smul_mem _ hcm, h2 ▸ neg_mem (add_mem hn hθn)⟩
  obtain rfl : c = 0 := (smul_eq_zero.mp h2c).resolve_left two_ne_zero
  simpa using hn

end LieEquiv.IsCartanInvolution
