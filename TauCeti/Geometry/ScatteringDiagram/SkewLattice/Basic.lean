/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.Algebra.Module.Submodule.Saturation
public import TauCeti.LinearAlgebra.Dual.FiniteIndex
public import TauCeti.LinearAlgebra.Submodule.Primitive
public import TauCeti.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.BilinearMap.IntLinear

/-!
# Skew lattice data for scattering diagrams

A skew lattice datum packages a finite free integral lattice `N` together with a saturated
unfrozen sublattice `N_uf`, a finite-index dual sublattice `N°`, and a rational skew-symmetric
bilinear form `{-, -} : N × N → ℚ` satisfying the two integrality conditions `{N_uf, N°} ⊆ ℤ`
and `{N, N_uf ∩ N°} ⊆ ℤ`.

The finite-index inclusion `N° ≤ N` induces an embedding of the linear dual `Hom(N, ℤ)`
into `M° := Hom(N°, ℤ)` (see `Submodule.dualRestrict_injective_of_finiteIndex`).
The rational pairing `N × M° → ℚ` (`SkewLatticeDatum.pair`) extends evaluation on `N°`.
The skew form determines the linear map `p₁* : N_uf → M°` given by `n ↦ {n, -}|_{N°}`
(`SkewLatticeDatum.skewMap`) and its negative, the directed normal `n ↦ {-, n}|_{N°}`
(`SkewLatticeDatum.directedNormal`). For `y ∈ N_uf ∩ N°` the form gives the integral functional
`{-, y} : N → ℤ` (`SkewLatticeDatum.integralFlip`).

Morphisms of skew lattice data (`SkewLatticeDatum.Hom`) are integral linear maps preserving
both sublattices and pulling back the skew form, and `SkewLatticeDatum.Equiv` packages
isomorphisms.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1 and Appendix B.
* T. Nakanishi, *Cluster algebras and scattering diagrams*, MSJ Memoirs 41, Mathematical
  Society of Japan, 2023, §§1–3.
-/

public section

noncomputable section

namespace TauCeti

/-- A skew lattice datum consists of a finite free lattice `N`, a saturated unfrozen sublattice
`N_uf`, a finite-index sublattice `N°`, and a rational skew-symmetric bilinear form `{-, -}` with
`{N_uf, N°} ⊆ ℤ` and `{N, N_uf ∩ N°} ⊆ ℤ`. -/
structure SkewLatticeDatum (N : Type*) [AddCommGroup N] [Module.Finite ℤ N]
    [Module.Free ℤ N] where
  /-- The saturated unfrozen sublattice `N_uf`. -/
  unfrozen : Submodule ℤ N
  /-- `N_uf` is saturated: `c • n ∈ N_uf` with `c ≠ 0` implies `n ∈ N_uf`. -/
  unfrozen_saturated : (Submodule.saturation (nonZeroDivisors ℤ)).IsClosed unfrozen
  /-- The finite-index dual sublattice `N°`. -/
  dualSublattice : Submodule ℤ N
  /-- `N°` has finite index in `N`. -/
  dualSublattice_finiteIndex : dualSublattice.toAddSubgroup.FiniteIndex
  /-- The rational skew-symmetric bilinear form `{-, -}`. -/
  form : N →ₗ[ℤ] N →ₗ[ℤ] ℚ
  /-- Skew-symmetry of `{-, -}`. -/
  form_skew : ∀ x y, form x y = -form y x
  /-- Integrality `{N_uf, N°} ⊆ ℤ`. -/
  form_unfrozen_dualSublattice_den_eq_one :
    ∀ {x y}, x ∈ unfrozen → y ∈ dualSublattice → (form x y).den = 1
  /-- Integrality `{N, N_uf ∩ N°} ⊆ ℤ`. -/
  form_unfrozen_inf_dualSublattice_den_eq_one :
    ∀ (x : N) {y}, y ∈ unfrozen ⊓ dualSublattice → (form x y).den = 1

attribute [instance] SkewLatticeDatum.dualSublattice_finiteIndex

namespace SkewLatticeDatum

section Basic

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]

/-- Two skew lattice data on `N` are equal if they have the same unfrozen sublattice,
dual sublattice, and skew form. -/
@[ext]
theorem ext {d₁ d₂ : SkewLatticeDatum N} (hu : d₁.unfrozen = d₂.unfrozen)
    (hd : d₁.dualSublattice = d₂.dualSublattice) (hf : d₁.form = d₂.form) : d₁ = d₂ := by
  cases d₁
  cases d₂
  cases hu
  cases hd
  cases hf
  rfl

variable (d : SkewLatticeDatum N)

/-- Skew-symmetry forces `{x, x} = 0`. -/
@[simp]
theorem form_self (x : N) : d.form x x = 0 := by
  have h := d.form_skew x x
  linarith

/-- Membership in the saturated unfrozen sublattice cancels nonzero integer multipliers. -/
theorem mem_unfrozen_of_zsmul_mem {c : ℤ} (hc : c ≠ 0) {n : N}
    (h : c • n ∈ d.unfrozen) : n ∈ d.unfrozen :=
  Submodule.isClosed_saturation_iff.mp d.unfrozen_saturated c
    (mem_nonZeroDivisors_of_ne_zero hc) n h

/-- Membership in the saturated unfrozen sublattice cancels nonzero natural multipliers. -/
theorem mem_unfrozen_of_nsmul_mem {c : ℕ} (hc : c ≠ 0) {n : N}
    (h : c • n ∈ d.unfrozen) : n ∈ d.unfrozen :=
  d.mem_unfrozen_of_zsmul_mem (Int.natCast_ne_zero.mpr hc) (by simpa using h)

/-- The quotient `N ⧸ N_uf` is torsion-free because `N_uf` is saturated. -/
instance isTorsionFree_quotient_unfrozen : Module.IsTorsionFree ℤ (N ⧸ d.unfrozen) :=
  Submodule.isTorsionFree_quotient_iff.mpr fun c x hc hcx ↦
    Submodule.isClosed_saturation_iff.mp d.unfrozen_saturated c
      (mem_nonZeroDivisors_of_ne_zero hc.ne_zero) x hcx

/-- The saturated unfrozen sublattice admits a complementary submodule in `N`. -/
theorem exists_isCompl_unfrozen : ∃ T : Submodule ℤ N, IsCompl d.unfrozen T :=
  d.unfrozen.exists_isCompl_iff_isTorsionFree_quotient.mpr d.isTorsionFree_quotient_unfrozen

/-- `{N°, N_uf} ⊆ ℤ` by skew-symmetry. -/
theorem form_dualSublattice_unfrozen_den_eq_one {x y : N} (hx : x ∈ d.dualSublattice)
    (hy : y ∈ d.unfrozen) : (d.form x y).den = 1 := by
  rw [d.form_skew, Rat.neg_den]
  exact d.form_unfrozen_dualSublattice_den_eq_one hy hx

/-- `{N_uf ∩ N°, N} ⊆ ℤ` by skew-symmetry. -/
theorem form_unfrozen_inf_dualSublattice_left_den_eq_one {x : N}
    (hx : x ∈ d.unfrozen ⊓ d.dualSublattice) (y : N) : (d.form x y).den = 1 := by
  rw [d.form_skew, Rat.neg_den]
  exact d.form_unfrozen_inf_dualSublattice_den_eq_one y hx

/-- If `k • y ∈ N°` and either `x` or `y` lies in `N_uf`, then `{x, y} * k` is an integer. -/
theorem form_mul_intCast_den_eq_one_of_zsmul_mem {x y : N} {k : ℤ}
    (hk : k • y ∈ d.dualSublattice) (h : x ∈ d.unfrozen ∨ y ∈ d.unfrozen) :
    (d.form x y * k).den = 1 := by
  rw [mul_comm, ← zsmul_eq_mul, ← map_zsmul]
  rcases h with hx | hy
  · exact d.form_unfrozen_dualSublattice_den_eq_one hx hk
  · exact d.form_unfrozen_inf_dualSublattice_den_eq_one x ⟨d.unfrozen.smul_mem k hy, hk⟩

/-- On `N_uf × N°`, the skew form equals the integer cast of its numerator. -/
theorem intCast_form_num_of_mem_unfrozen_of_mem_dualSublattice {x y : N}
    (hx : x ∈ d.unfrozen) (hy : y ∈ d.dualSublattice) : ((d.form x y).num : ℚ) = d.form x y :=
  Rat.intCast_num_of_den_eq_one (d.form_unfrozen_dualSublattice_den_eq_one hx hy)

/-- On `N × (N_uf ∩ N°)`, the skew form equals the integer cast of its numerator. -/
theorem intCast_form_num_of_mem_unfrozen_inf_dualSublattice (x : N) {y : N}
    (hy : y ∈ d.unfrozen ⊓ d.dualSublattice) : ((d.form x y).num : ℚ) = d.form x y :=
  Rat.intCast_num_of_den_eq_one (d.form_unfrozen_inf_dualSublattice_den_eq_one x hy)

/-- For `y ∈ N_uf ∩ N°`, the integral linear functional `{-, y} : N → ℤ`. -/
def integralFlip (y : ↥(d.unfrozen ⊓ d.dualSublattice)) : Module.Dual ℤ N :=
  (d.form.flip y.val).codRestrictOfInjective (Int.castAddHom ℚ).toIntLinearMap
    (Int.cast_injective (α := ℚ)) fun x ↦
      ⟨_, d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice x y.property⟩

/-- Casting `integralFlip y x` to `ℚ` recovers the skew form `{x, y}`. -/
@[simp]
theorem intCast_integralFlip_apply (y : ↥(d.unfrozen ⊓ d.dualSublattice)) (x : N) :
    (d.integralFlip y x : ℚ) = d.form x y :=
  LinearMap.codRestrictOfInjective_comp_apply (d.form.flip y.val)
    (Int.castAddHom ℚ).toIntLinearMap _ _ x

/-- The functional `{-, y}` annihilates `y`. -/
@[simp]
theorem integralFlip_apply_self (y : ↥(d.unfrozen ⊓ d.dualSublattice)) :
    d.integralFlip y y = 0 :=
  Int.cast_injective (α := ℚ) (by simp)

end Basic

section DualAndPairing

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  (d : SkewLatticeDatum N)

private theorem index_cast_ne_zero : (d.dualSublattice.toAddSubgroup.index : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr AddSubgroup.index_ne_zero

-- In `pair` and `pair_apply`, the submodule and its additive subgroup have definitionally
-- equal carriers. We use the subgroup inclusion for its finite-index instance, so the extension
-- accepts the additive homomorphism underlying a linear form on the submodule.
/-- The rational pairing `N × M° → ℚ` extending the integer pairing on `N° × M°`. -/
def pair : N →ₗ[ℤ] Module.Dual ℤ d.dualSublattice →ₗ[ℤ] ℚ :=
  let f := d.dualSublattice.toAddSubgroup.subtype
  have hf : Function.Injective f := Subtype.val_injective
  let ext := (f.rationalDualExtendEquiv ℚ hf).toLinearMap.toAddMonoidHom
  (ext.comp ((AddMonoidHom.compHom (Int.castAddHom ℚ)).comp
    LinearMap.toAddMonoidHom')).flip.toIntLinearMap₂

/-- Evaluate the rational pairing by extension along the dual sublattice inclusion. -/
theorem pair_apply (n : N) (φ : Module.Dual ℤ d.dualSublattice) :
    d.pair n φ =
      d.dualSublattice.toAddSubgroup.subtype.rationalDualExtendEquiv ℚ Subtype.val_injective
        ((Int.castAddHom ℚ).comp φ.toAddMonoidHom) n := by
  simp only [pair, AddMonoidHom.toIntLinearMap₂_apply, AddMonoidHom.flip_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.compHom_apply_apply, LinearMap.toAddMonoidHom'_apply,
    LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap]

/-- The pairing can be computed using any nonzero natural multiple of `n` that lies in `N°`. -/
theorem pair_eq_div_of_nsmul_mem {n : N} {k : ℕ} (hk : k ≠ 0) (hkn : k • n ∈ d.dualSublattice)
    (φ : Module.Dual ℤ d.dualSublattice) :
    d.pair n φ = (φ ⟨k • n, hkn⟩ : ℚ) / (k : ℚ) := by
  simpa only [pair_apply, AddMonoidHom.comp_apply, Int.coe_castAddHom,
    LinearMap.toAddMonoidHom_coe, smul_eq_mul, div_eq_inv_mul] using
    d.dualSublattice.toAddSubgroup.subtype.rationalDualExtendEquiv_apply_apply_of_map_eq_nsmul
      (S := ℚ) Subtype.val_injective ((Int.castAddHom ℚ).comp φ.toAddMonoidHom)
      (x := ⟨k • n, (Submodule.mem_toAddSubgroup d.dualSublattice).mpr hkn⟩) (y := n) hk
      (AddSubgroup.subtype_apply _)

/-- On `N° × M°`, `pair` agrees with the canonical integer evaluation. -/
@[simp]
theorem pair_of_mem {n : N} (hn : n ∈ d.dualSublattice)
    (φ : Module.Dual ℤ d.dualSublattice) : d.pair n φ = (φ ⟨n, hn⟩ : ℚ) := by
  have h := d.pair_eq_div_of_nsmul_mem one_ne_zero (by simpa using hn) φ
  simpa using h

/-- The pairing can be computed using any nonzero integer multiple of `n` that lies in `N°`. -/
theorem pair_eq_div_of_zsmul_mem {n : N} {k : ℤ} (hk : k ≠ 0) (hkn : k • n ∈ d.dualSublattice)
    (φ : Module.Dual ℤ d.dualSublattice) :
    d.pair n φ = (φ ⟨k • n, hkn⟩ : ℚ) / (k : ℚ) := by
  rw [← d.pair_of_mem hkn, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
    mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hk)]

/-- Pairing `n ∈ N` with a functional from `M = Hom(N, ℤ)` agrees with direct evaluation. -/
@[simp]
theorem pair_dualRestrict (n : N) (ψ : Module.Dual ℤ N) :
    d.pair n (d.dualSublattice.dualRestrict ψ) = (ψ n : ℚ) := by
  rw [pair_apply]
  -- The additive map of the restricted form is definitionally composition with the subgroup
  -- inclusion: both restrictions evaluate on the same subtype by forgetting the proof.
  exact DFunLike.congr_fun (AddMonoidHom.rationalDualExtendEquiv_comp (S := ℚ)
    d.dualSublattice.toAddSubgroup.subtype Subtype.val_injective
    ((Int.castAddHom ℚ).comp ψ.toAddMonoidHom)) n

/-- Any `ℚ`-valued bilinear pairing on `N × M°` that restricts to evaluation on `N° × M°`
equals `pair`. -/
theorem eq_pair_of_restrict {B : N →ₗ[ℤ] Module.Dual ℤ d.dualSublattice →ₗ[ℤ] ℚ}
    (hB : ∀ (y : d.dualSublattice) (φ : Module.Dual ℤ d.dualSublattice), B y.val φ = (φ y : ℚ)) :
    B = d.pair := by
  ext n φ
  have h1 : (d.dualSublattice.toAddSubgroup.index : ℚ) * B n φ =
      B (d.dualSublattice.toAddSubgroup.index • n) φ := by
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  have h2 : (d.dualSublattice.toAddSubgroup.index : ℚ) * d.pair n φ =
      d.pair (d.dualSublattice.toAddSubgroup.index • n) φ := by
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  apply mul_left_cancel₀ d.index_cast_ne_zero
  have hn := d.dualSublattice.toAddSubgroup.nsmul_index_mem n
  rw [h1, h2, hB ⟨_, hn⟩ φ, d.pair_of_mem hn φ]

/-- The pairing detects zero in `M°`. -/
theorem forall_pair_eq_zero_iff_right (φ : Module.Dual ℤ d.dualSublattice) :
    (∀ n : N, d.pair n φ = 0) ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h n ↦ by simp [h]⟩
  ext y
  have hy := h y.val
  rw [d.pair_of_mem y.property φ, Int.cast_eq_zero] at hy
  exact hy

/-- The pairing detects zero in `N`. -/
theorem forall_pair_eq_zero_iff_left (n : N) :
    (∀ φ : Module.Dual ℤ d.dualSublattice, d.pair n φ = 0) ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h φ ↦ by simp [h]⟩
  exact (Module.forall_dual_apply_eq_zero_iff ℤ n).mp fun ψ ↦ by
    simpa using h (d.dualSublattice.dualRestrict ψ)

/-- The map `p₁* : N_uf → M°` sending `n` to `{n, -}|_{N°}`. -/
def skewMap : d.unfrozen →ₗ[ℤ] Module.Dual ℤ d.dualSublattice :=
  ((d.form.domRestrict₁₂ d.unfrozen d.dualSublattice).codRestrict₂
    (Int.castAddHom ℚ).toIntLinearMap (Int.cast_injective (α := ℚ))) fun n y ↦
      ⟨_, d.intCast_form_num_of_mem_unfrozen_of_mem_dualSublattice n.property y.property⟩

/-- Evaluating `p₁*(n)` on `y ∈ N°` recovers `{n, y}` as an integer. -/
@[simp]
theorem intCast_skewMap_apply (n : d.unfrozen) (y : d.dualSublattice) :
    (d.skewMap n y : ℚ) = d.form n.val y.val := by
  unfold skewMap
  exact LinearMap.codRestrict₂_apply (d.form.domRestrict₁₂ d.unfrozen d.dualSublattice)
    (Int.castAddHom ℚ).toIntLinearMap _ _ n y

/-- For `x ∈ N` and `n ∈ N_uf`, `⟨x, p₁*(n)⟩ = {n, x}`. -/
@[simp]
theorem pair_skewMap (x : N) (n : d.unfrozen) :
    d.pair x (d.skewMap n) = d.form n.val x := by
  rw [d.pair_eq_div_of_nsmul_mem AddSubgroup.index_ne_zero
    (d.dualSublattice.toAddSubgroup.nsmul_index_mem x),
    d.intCast_skewMap_apply, map_nsmul, nsmul_eq_mul, mul_div_cancel_left₀ _ d.index_cast_ne_zero]

/-- `p₁*(n)` annihilates `n`. -/
theorem pair_self_skewMap (n : d.unfrozen) : d.pair n.val (d.skewMap n) = 0 := by
  simp

/-- The directed normal of `n ∈ N_uf`, namely `y ↦ {y, n}` (`-p₁*(n)`). -/
def directedNormal : d.unfrozen →ₗ[ℤ] Module.Dual ℤ d.dualSublattice :=
  -d.skewMap

/-- `directedNormal` is the negative of `skewMap`. -/
theorem directedNormal_def (n : d.unfrozen) : d.directedNormal n = -d.skewMap n := (rfl)

/-- Evaluating the directed normal of `n` on `y ∈ N°` gives `{y, n}`. -/
@[simp]
theorem intCast_directedNormal_apply (n : d.unfrozen) (y : d.dualSublattice) :
    (d.directedNormal n y : ℚ) = d.form y.val n.val := by
  rw [directedNormal_def, LinearMap.neg_apply, Int.cast_neg, d.intCast_skewMap_apply,
    d.form_skew, neg_neg]

/-- For `x ∈ N` and `n ∈ N_uf`, pairing `x` with the directed normal of `n` gives `{x, n}`. -/
@[simp]
theorem pair_directedNormal (x : N) (n : d.unfrozen) :
    d.pair x (d.directedNormal n) = d.form x n.val := by
  rw [directedNormal_def, map_neg, d.pair_skewMap, d.form_skew, neg_neg]

/-- The directed normal of `n` annihilates `n`. -/
theorem pair_self_directedNormal (n : d.unfrozen) :
    d.pair n.val (d.directedNormal n) = 0 := by
  simp

end DualAndPairing

section DirectedNormal

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N}

/-- Pairing with a directed normal expands the skew form along any finite basis of `N`. -/
theorem pair_directedNormal_eq_sum (d : SkewLatticeDatum N) {I : Type*} [Fintype I]
    (b : Module.Basis I ℤ N) (x : N) (n : d.unfrozen) :
    d.pair x (d.directedNormal n) = ∑ j, (b.repr n.val j : ℚ) * d.form x (b j) := by
  rw [d.pair_directedNormal]
  conv_lhs => rw [← b.sum_repr n.val]
  simp only [map_sum, map_zsmul, zsmul_eq_mul]

/-- In a rank-two basis `b`, the directed normal `-p₁^*(n)` pairs with `b 0` to give
`n_1 * {e_0, e_1}`. -/
theorem pair_basis_zero_directedNormal (b : Module.Basis (Fin 2) ℤ N) (n : d.unfrozen) :
    d.pair (b 0) (d.directedNormal n) = (b.repr n.val 1 : ℚ) * d.form (b 0) (b 1) := by
  simp only [d.pair_directedNormal_eq_sum b, Fin.sum_univ_two, d.form_self, mul_zero, zero_add]

/-- In a rank-two basis `b`, the directed normal `-p₁^*(n)` pairs with `b 1` to give
`-n_0 * {e_0, e_1}`. -/
theorem pair_basis_one_directedNormal (b : Module.Basis (Fin 2) ℤ N) (n : d.unfrozen) :
    d.pair (b 1) (d.directedNormal n) = -(b.repr n.val 0 : ℚ) * d.form (b 0) (b 1) := by
  rw [d.pair_directedNormal_eq_sum b, Fin.sum_univ_two, d.form_self, mul_zero, add_zero,
    d.form_skew (b 1) (b 0), mul_neg, neg_mul]

end DirectedNormal

section Morphisms

variable {N₁ N₂ N₃ : Type*}
  [AddCommGroup N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₁]
  [AddCommGroup N₂] [Module.Finite ℤ N₂] [Module.Free ℤ N₂]
  [AddCommGroup N₃] [Module.Finite ℤ N₃] [Module.Free ℤ N₃]

/-- A morphism of skew lattice data is an integral linear map carrying `N_uf` and `N°` into
their counterparts and preserving the rational skew form. -/
structure Hom (d₁ : SkewLatticeDatum N₁) (d₂ : SkewLatticeDatum N₂) where
  /-- The underlying `ℤ`-linear map between ambient lattices. -/
  toLinearMap : N₁ →ₗ[ℤ] N₂
  /-- The unfrozen sublattice maps into the target unfrozen sublattice. -/
  map_unfrozen : ∀ {x}, x ∈ d₁.unfrozen → toLinearMap x ∈ d₂.unfrozen
  /-- The dual sublattice maps into the target dual sublattice. -/
  map_dualSublattice : ∀ {x}, x ∈ d₁.dualSublattice → toLinearMap x ∈ d₂.dualSublattice
  /-- The rational skew form is preserved. -/
  map_form : ∀ x y, d₂.form (toLinearMap x) (toLinearMap y) = d₁.form x y

namespace Hom

variable {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂} {d₃ : SkewLatticeDatum N₃}

instance : FunLike (d₁.Hom d₂) N₁ N₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact LinearMap.coe_injective h

instance : LinearMapClass (d₁.Hom d₂) ℤ N₁ N₂ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Two morphisms are equal if they agree on all vectors. -/
@[ext]
theorem ext {f g : d₁.Hom d₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion to `FunLike` agrees with `toLinearMap`. -/
@[simp]
theorem toLinearMap_apply (f : d₁.Hom d₂) (x : N₁) : f.toLinearMap x = f x := (rfl)

/-- The skew form is preserved by a skew lattice morphism. -/
@[simp]
theorem form_apply_apply (f : d₁.Hom d₂) (x y : N₁) :
    d₂.form (f x) (f y) = d₁.form x y :=
  f.map_form x y

/-- The identity morphism of a skew lattice datum. -/
def id (d : SkewLatticeDatum N₁) : d.Hom d where
  toLinearMap := LinearMap.id
  map_unfrozen h := h
  map_dualSublattice h := h
  map_form _ _ := rfl

/-- Evaluation of the identity morphism. -/
@[simp]
theorem id_apply (d : SkewLatticeDatum N₁) (x : N₁) : Hom.id d x = x := (rfl)

/-- Composition of morphisms of skew lattice data. -/
def comp (g : d₂.Hom d₃) (f : d₁.Hom d₂) : d₁.Hom d₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_unfrozen h := g.map_unfrozen (f.map_unfrozen h)
  map_dualSublattice h := g.map_dualSublattice (f.map_dualSublattice h)
  map_form x y := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, g.map_form, f.map_form]

/-- Evaluation of a composite morphism. -/
@[simp]
theorem comp_apply (g : d₂.Hom d₃) (f : d₁.Hom d₂) (x : N₁) : g.comp f x = g (f x) := (rfl)

/-- Composing with the identity on the right leaves a morphism unchanged. -/
@[simp]
theorem comp_id (f : d₁.Hom d₂) : f.comp (Hom.id d₁) = f := ext fun _ ↦ rfl

/-- Composing with the identity on the left leaves a morphism unchanged. -/
@[simp]
theorem id_comp (f : d₁.Hom d₂) : (Hom.id d₂).comp f = f := ext fun _ ↦ rfl

/-- Composition of morphisms is associative. -/
theorem comp_assoc {N₄ : Type*} [AddCommGroup N₄] [Module.Finite ℤ N₄] [Module.Free ℤ N₄]
    {d₄ : SkewLatticeDatum N₄} (h : d₃.Hom d₄) (g : d₂.Hom d₃) (f : d₁.Hom d₂) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

/-- Restriction of a morphism to the unfrozen sublattices. -/
def restrictUnfrozen (f : d₁.Hom d₂) : d₁.unfrozen →ₗ[ℤ] d₂.unfrozen :=
  f.toLinearMap.restrict fun _ h ↦ f.map_unfrozen h

/-- Evaluation of `restrictUnfrozen`. -/
@[simp]
theorem restrictUnfrozen_apply (f : d₁.Hom d₂) (x : d₁.unfrozen) :
    (f.restrictUnfrozen x : N₂) = f x.val := (rfl)

/-- Restriction of a morphism to the dual sublattices. -/
def restrictDualSublattice (f : d₁.Hom d₂) : d₁.dualSublattice →ₗ[ℤ] d₂.dualSublattice :=
  f.toLinearMap.restrict fun _ h ↦ f.map_dualSublattice h

/-- Evaluation of `restrictDualSublattice`. -/
@[simp]
theorem restrictDualSublattice_apply (f : d₁.Hom d₂) (y : d₁.dualSublattice) :
    (f.restrictDualSublattice y : N₂) = f y.val := (rfl)

/-- Contravariant map `M₂° → M₁°` induced on dual lattices. -/
def dualMap (f : d₁.Hom d₂) :
    Module.Dual ℤ d₂.dualSublattice →ₗ[ℤ] Module.Dual ℤ d₁.dualSublattice :=
  f.restrictDualSublattice.dualMap

/-- Evaluation of `Hom.dualMap`. -/
@[simp]
theorem dualMap_apply (f : d₁.Hom d₂) (φ : Module.Dual ℤ d₂.dualSublattice)
    (y : d₁.dualSublattice) : f.dualMap φ y = φ (f.restrictDualSublattice y) := (rfl)

/-- The rational pairing is functorial under morphisms of skew lattice data. -/
theorem pair_dualMap (f : d₁.Hom d₂) (x : N₁) (φ : Module.Dual ℤ d₂.dualSublattice) :
    d₁.pair x (f.dualMap φ) = d₂.pair (f x) φ := by
  have hmem : d₁.dualSublattice.toAddSubgroup.index • f x ∈ d₂.dualSublattice := by
    rw [← map_nsmul]
    exact f.map_dualSublattice (d₁.dualSublattice.toAddSubgroup.nsmul_index_mem x)
  have hx := d₁.dualSublattice.toAddSubgroup.nsmul_index_mem x
  rw [d₁.pair_eq_div_of_nsmul_mem AddSubgroup.index_ne_zero hx,
    d₂.pair_eq_div_of_nsmul_mem AddSubgroup.index_ne_zero hmem]
  have hsub : f.restrictDualSublattice ⟨d₁.dualSublattice.toAddSubgroup.index • x,
      hx⟩ = ⟨d₁.dualSublattice.toAddSubgroup.index • f x, hmem⟩ := by
    ext1
    rw [restrictDualSublattice_apply, map_nsmul]
  rw [dualMap_apply, hsub]

/-- Morphisms intertwine `p₁*` contravariantly on `M°`. -/
theorem dualMap_skewMap (f : d₁.Hom d₂) (n : d₁.unfrozen) :
    f.dualMap (d₂.skewMap (f.restrictUnfrozen n)) = d₁.skewMap n := by
  ext y
  apply Int.cast_injective (α := ℚ)
  rw [dualMap_apply, d₂.intCast_skewMap_apply, d₁.intCast_skewMap_apply,
    restrictUnfrozen_apply, restrictDualSublattice_apply, form_apply_apply]

/-- Morphisms intertwine directed normals contravariantly on `M°`. -/
theorem dualMap_directedNormal (f : d₁.Hom d₂) (n : d₁.unfrozen) :
    f.dualMap (d₂.directedNormal (f.restrictUnfrozen n)) = d₁.directedNormal n := by
  rw [directedNormal_def, directedNormal_def, map_neg, f.dualMap_skewMap]

end Hom

/-- An isomorphism of skew lattice data is an integral linear equivalence preserving both
sublattices and the rational skew form. -/
structure Equiv (d₁ : SkewLatticeDatum N₁) (d₂ : SkewLatticeDatum N₂) where
  /-- The underlying `ℤ`-linear equivalence between ambient lattices. -/
  toLinearEquiv : N₁ ≃ₗ[ℤ] N₂
  /-- Preservation and reflection of the unfrozen sublattice. -/
  map_unfrozen_iff : ∀ x, toLinearEquiv x ∈ d₂.unfrozen ↔ x ∈ d₁.unfrozen
  /-- Preservation and reflection of the dual sublattice. -/
  map_dualSublattice_iff : ∀ x, toLinearEquiv x ∈ d₂.dualSublattice ↔ x ∈ d₁.dualSublattice
  /-- Preservation of the rational skew form. -/
  map_form : ∀ x y, d₂.form (toLinearEquiv x) (toLinearEquiv y) = d₁.form x y

namespace Equiv

variable {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂} {d₃ : SkewLatticeDatum N₃}

instance : EquivLike (d₁.Equiv d₂) N₁ N₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁
    cases e₂
    congr 1
    exact LinearEquiv.coe_injective h

instance : LinearEquivClass (d₁.Equiv d₂) ℤ N₁ N₂ where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

/-- Two equivalences are equal if they agree on all vectors. -/
@[ext]
theorem ext {e₁ e₂ : d₁.Equiv d₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion to `EquivLike` agrees with `toLinearEquiv`. -/
@[simp]
theorem toLinearEquiv_apply (e : d₁.Equiv d₂) (x : N₁) : e.toLinearEquiv x = e x := (rfl)

/-- A skew lattice equivalence preserves and reflects membership in the unfrozen sublattice. -/
@[simp]
theorem apply_mem_unfrozen_iff (e : d₁.Equiv d₂) (x : N₁) :
    e x ∈ d₂.unfrozen ↔ x ∈ d₁.unfrozen := by
  simpa only [toLinearEquiv_apply] using e.map_unfrozen_iff x

/-- A skew lattice equivalence preserves and reflects membership in the dual sublattice. -/
@[simp]
theorem apply_mem_dualSublattice_iff (e : d₁.Equiv d₂) (x : N₁) :
    e x ∈ d₂.dualSublattice ↔ x ∈ d₁.dualSublattice := by
  simpa only [toLinearEquiv_apply] using e.map_dualSublattice_iff x

/-- A skew lattice equivalence preserves the skew form. -/
@[simp]
theorem form_apply_apply (e : d₁.Equiv d₂) (x y : N₁) :
    d₂.form (e x) (e y) = d₁.form x y :=
  e.map_form x y

/-- Forget invertibility to obtain a `SkewLatticeDatum.Hom`. -/
def toHom (e : d₁.Equiv d₂) : d₁.Hom d₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_unfrozen h := (e.map_unfrozen_iff _).mpr h
  map_dualSublattice h := (e.map_dualSublattice_iff _).mpr h
  map_form := e.map_form

/-- Evaluation of `Equiv.toHom`. -/
@[simp]
theorem toHom_apply (e : d₁.Equiv d₂) (x : N₁) : e.toHom x = e x := (rfl)

/-- The identity equivalence. -/
def refl (d : SkewLatticeDatum N₁) : d.Equiv d where
  toLinearEquiv := LinearEquiv.refl ℤ N₁
  map_unfrozen_iff _ := Iff.rfl
  map_dualSublattice_iff _ := Iff.rfl
  map_form _ _ := rfl

/-- Evaluation of the identity equivalence. -/
@[simp]
theorem refl_apply (d : SkewLatticeDatum N₁) (x : N₁) : refl d x = x := (rfl)

/-- The inverse equivalence. -/
def symm (e : d₁.Equiv d₂) : d₂.Equiv d₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_unfrozen_iff y := by
    have h := e.map_unfrozen_iff (e.toLinearEquiv.symm y)
    simpa using h.symm
  map_dualSublattice_iff y := by
    have h := e.map_dualSublattice_iff (e.toLinearEquiv.symm y)
    simpa using h.symm
  map_form x y := by
    have h := e.map_form (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y)
    simpa using h.symm

/-- Composition of equivalences. -/
def trans (e₁ : d₁.Equiv d₂) (e₂ : d₂.Equiv d₃) : d₁.Equiv d₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_unfrozen_iff x := (e₂.map_unfrozen_iff _).trans (e₁.map_unfrozen_iff x)
  map_dualSublattice_iff x := (e₂.map_dualSublattice_iff _).trans (e₁.map_dualSublattice_iff x)
  map_form x y := (e₂.map_form _ _).trans (e₁.map_form x y)

/-- Evaluation of a composite equivalence. -/
@[simp]
theorem trans_apply (e₁ : d₁.Equiv d₂) (e₂ : d₂.Equiv d₃) (x : N₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := (rfl)

/-- Evaluating the inverse equivalence. -/
theorem symm_apply (e : d₁.Equiv d₂) (y : N₂) : e.symm y = e.toLinearEquiv.symm y := (rfl)

/-- The inverse equivalence cancels the forward equivalence. -/
@[simp]
theorem symm_apply_apply (e : d₁.Equiv d₂) (x : N₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- The forward equivalence cancels the inverse equivalence. -/
@[simp]
theorem apply_symm_apply (e : d₁.Equiv d₂) (y : N₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Taking the inverse twice recovers the original equivalence. -/
@[simp]
theorem symm_symm (e : d₁.Equiv d₂) : e.symm.symm = e := ext fun _ ↦ rfl

/-- The identity equivalence gives the identity morphism. -/
@[simp]
theorem toHom_refl (d : SkewLatticeDatum N₁) : (refl d).toHom = Hom.id d :=
  Hom.ext fun _ ↦ rfl

/-- Converting a composite equivalence to a morphism commutes with composition. -/
@[simp]
theorem toHom_trans (e₁ : d₁.Equiv d₂) (e₂ : d₂.Equiv d₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom :=
  Hom.ext fun _ ↦ rfl

/-- Composing `toHom` with `symm.toHom` on the right gives the identity morphism. -/
@[simp]
theorem toHom_comp_symm (e : d₁.Equiv d₂) : e.toHom.comp e.symm.toHom = Hom.id d₂ := by
  ext y
  simp

/-- Composing `symm.toHom` with `toHom` on the left gives the identity morphism. -/
@[simp]
theorem symm_comp_toHom (e : d₁.Equiv d₂) : e.symm.toHom.comp e.toHom = Hom.id d₁ := by
  ext x
  simp

end Equiv

end Morphisms

end SkewLatticeDatum

end TauCeti
