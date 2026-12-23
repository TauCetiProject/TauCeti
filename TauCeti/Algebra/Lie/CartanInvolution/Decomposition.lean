/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.Algebra.Lie.Subalgebra.Fixed.Basic
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.FixedSubmodule

/-!
# The Cartan decomposition of a Lie algebra automorphism

Let `θ` be an automorphism of a Lie algebra `L`. Its fixed vectors form the Lie subalgebra
`𝔨 = θ.toLieHom.fixedSubalgebra`, and its `-1`-eigenspace is the submodule `𝔭 = θ.cartanP`.
These satisfy `[𝔨, 𝔭] ⊆ 𝔭` and `[𝔭, 𝔭] ⊆ 𝔨`, and they are orthogonal for the Killing form
whenever scaling by `2` is regular on the base ring. When `θ` is involutive and `2` is a unit,
`L = 𝔨 ⊕ 𝔭`: this is the Cartan decomposition when `θ` is a Cartan involution.
Even without an assumption on scaling by `2`, an involutive `θ` with `𝔭 = 0` is the identity.

The *twisted Killing form* `B_θ(x, y) = -B(x, θ y)` is invariant under every intertwining
automorphism (in particular every automorphism commuting with `θ` and `θ` itself), and it is
symmetric when `θ` is involutive. The `B_θ`-adjoint of an automorphism `φ` is `θ⁻¹ φ⁻¹ θ`. For
every `x`, the `B_θ`-adjoint of `ad x` is `-ad (θ.symm x)`;
in particular, for `x ∈ 𝔨` the operator `ad x` is skew-adjoint for `B_θ`, and for `x ∈ 𝔭` it is
self-adjoint.

## Main definitions

* `LieEquiv.cartanP`: the `-1`-eigenspace `𝔭` of a Lie algebra automorphism.
* `LieEquiv.twistedKillingForm`: the bilinear form `B_θ(x, y) = -B(x, θ y)`.

## Main results

* `LieEquiv.disjoint_fixedSubalgebra_cartanP`: `𝔨 ∩ 𝔭 = 0` for any automorphism when `2` is a
  unit.
* `LieEquiv.add_apply_mem_fixedSubalgebra`, `LieEquiv.sub_apply_mem_cartanP`: for an involution,
  `x + θ x ∈ 𝔨` and `x - θ x ∈ 𝔭`.
* `LieEquiv.cartanP_refl`, `LieEquiv.map_cartanP`: the `-1`-eigenspace of the identity and
  transport along intertwining Lie equivalences.
* `LieEquiv.eq_refl_of_cartanP_eq_bot`: an involutive automorphism with zero `-1`-eigenspace
  is the identity.
* `LieEquiv.mem_cartanP_of_lie_apply_eq_neg`: when the centre of `L` is trivial, `Z ∈ 𝔭`
  as soon as `ad Z` anticommutes with an involution `θ`.
* `LieEquiv.isCompl_fixedSubalgebra_cartanP`: `L = 𝔨 ⊕ 𝔭` for an involution when `2` is a unit.
* `LieEquiv.lie_mem_cartanP`, `LieEquiv.lie_mem_fixedSubalgebra_of_mem_cartanP`: the bracket
  relations `[𝔨, 𝔭] ⊆ 𝔭` and `[𝔭, 𝔭] ⊆ 𝔨`.
* `LieEquiv.isLieAbelian_of_le_cartanP`: a Lie subalgebra of `𝔭` is abelian when `2` is a unit.
* `LieEquiv.apply_mem_cartanP_of_mem_centralizer`: automorphisms commuting with `θ` preserve `𝔭`.
* `LieEquiv.killingForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP`: `B(𝔨, 𝔭) = 0`.
* `LieEquiv.twistedKillingForm_map_map_of_intertwine`,
  `LieEquiv.twistedKillingForm_map_map_of_commute`: `B_θ` is preserved by intertwining equivalences
  and automorphisms commuting with `θ`.
* `LieEquiv.isSymm_twistedKillingForm`: `B_θ` is symmetric when `θ` is involutive.
* `LieEquiv.isAdjointPair_twistedKillingForm`: the `B_θ`-adjoint of an automorphism `φ` is
  `θ⁻¹ φ⁻¹ θ`.
* `LieEquiv.isAdjointPair_twistedKillingForm_ad`, `LieEquiv.twistedKillingForm_lie_apply`:
  the `B_θ`-adjoint of `ad x` is `-ad (θ.symm x)` (and `ad (-θ x)` when `θ` is involutive).
* `LieEquiv.ad_mem_skewAdjointSubmodule_twistedKillingForm`,
  `LieEquiv.ad_mem_selfAdjointSubmodule_twistedKillingForm`: `ad x` is `B_θ`-skew-adjoint for
  `x ∈ 𝔨` and `B_θ`-self-adjoint for `x ∈ 𝔭`.
* `LieEquiv.cartanP_conj`: the `-1`-eigenspace of `e ∘ θ ∘ e⁻¹` is the image under `e` of that
  of `θ`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §2.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter III, §7.
-/

public section

open LieAlgebra LieModule

namespace LieEquiv

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L'] (θ : L ≃ₗ⁅R⁆ L)

/-! ### The eigenspaces `𝔨` and `𝔭` -/

/-- The `-1`-eigenspace `𝔭 = {x | θ x = -x}` of a Lie algebra automorphism `θ`. When `θ` is a
Cartan involution, `L = 𝔨 ⊕ 𝔭` with `𝔨 = θ.toLieHom.fixedSubalgebra` is the Cartan
decomposition. -/
def cartanP : Submodule R L :=
  Module.End.eigenspace (θ.toLinearEquiv : Module.End R L) (-1)

variable {θ}

@[simp]
theorem mem_cartanP {x : L} : x ∈ θ.cartanP ↔ θ x = -x := by
  simp [cartanP]

variable (θ) in
/-- `𝔭` is the `-1`-eigenspace of `θ`, viewed as a linear endomorphism of `L`. -/
theorem cartanP_eq_eigenspace :
    θ.cartanP = Module.End.eigenspace (θ.toLinearEquiv : Module.End R L) (-1) :=
  (rfl)

/-- The `-1`-eigenspace of the identity automorphism is `⊥` when scaling by `2` is injective. -/
@[simp]
theorem cartanP_refl (h2 : IsSMulRegular L (2 : R)) :
    (LieEquiv.refl : L ≃ₗ⁅R⁆ L).cartanP = ⊥ := by
  ext x
  simp only [mem_cartanP, refl_apply, Submodule.mem_bot]
  exact ⟨fun hx ↦ h2.eq_zero_of_eq_neg hx, fun hx ↦ by simp [hx]⟩

/-- An intertwining Lie equivalence maps `θ.cartanP` onto `θ'.cartanP`. -/
theorem map_cartanP (e : L ≃ₗ⁅R⁆ L') {θ : L ≃ₗ⁅R⁆ L} {θ' : L' ≃ₗ⁅R⁆ L'}
    (h : ∀ x, θ' (e x) = e (θ x)) :
    θ.cartanP.map (e : L →ₗ[R] L') = θ'.cartanP := by
  rw [cartanP_eq_eigenspace, cartanP_eq_eigenspace,
    TauCeti.eigenspace_eq_comap_of_intertwine (e := e.toLinearEquiv)
      (f := (θ.toLinearEquiv : Module.End R L)) (g := (θ'.toLinearEquiv : Module.End R L'))
      (fun x ↦ (h x).symm) (-1)]
  exact Submodule.map_comap_eq_of_surjective e.toLinearEquiv.surjective _

variable (θ) in
/-- An automorphism and its inverse have the same `-1`-eigenspace. -/
@[simp]
theorem cartanP_symm : θ.symm.cartanP = θ.cartanP := by
  ext x
  rw [mem_cartanP, mem_cartanP, θ.symm_apply_eq, map_neg, ← neg_eq_iff_eq_neg, eq_comm]

variable (θ) in
/-- `𝔨 ∩ 𝔭 = 0` for any automorphism `θ`, when `2` is a unit. -/
theorem disjoint_fixedSubalgebra_cartanP (h2 : IsUnit (2 : R)) :
    Disjoint θ.toLieHom.fixedSubalgebra.toSubmodule θ.cartanP := by
  refine Submodule.disjoint_def.mpr fun x hk hp ↦ ?_
  have hk' : θ x = x := by simpa using hk
  rw [mem_cartanP, hk', eq_neg_iff_add_eq_zero, ← two_smul R] at hp
  exact h2.smul_eq_zero.mp hp

/-- For an involution, `x + θ x ∈ 𝔨`. -/
theorem add_apply_mem_fixedSubalgebra (hθ : Function.Involutive θ) (x : L) :
    x + θ x ∈ θ.toLieHom.fixedSubalgebra := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom, map_add, hθ x, add_comm]

/-- For an involution, `x - θ x ∈ 𝔭`. -/
theorem sub_apply_mem_cartanP (hθ : Function.Involutive θ) (x : L) : x - θ x ∈ θ.cartanP := by
  rw [mem_cartanP, map_sub, hθ x, neg_sub]

/-- An involutive Lie algebra automorphism `θ` with zero `-1`-eigenspace is the identity. -/
theorem eq_refl_of_cartanP_eq_bot (hθ : Function.Involutive θ) (h : θ.cartanP = ⊥) :
    θ = LieEquiv.refl := by
  ext x
  have hx : x - θ x ∈ θ.cartanP := sub_apply_mem_cartanP hθ x
  rw [h, Submodule.mem_bot, sub_eq_zero] at hx
  exact hx.symm

/-- If `ad Z` anticommutes with an involution `θ` of a Lie algebra with trivial centre, then
`Z ∈ 𝔭`, that is `θ Z = -Z`. -/
theorem mem_cartanP_of_lie_apply_eq_neg (hL : center R L = ⊥) (hθ : Function.Involutive θ) {Z : L}
    (h : ∀ x, ⁅Z, θ x⁆ = -θ ⁅Z, x⁆) : Z ∈ θ.cartanP := by
  rw [mem_cartanP, ← sub_eq_zero, sub_neg_eq_add]
  -- `ad (θ Z) = θ (ad Z) θ = -ad Z`, and `ad` is injective.
  refine LieDerivation.injective_ad_of_center_eq_bot hL (LieDerivation.ext fun x ↦ ?_)
  have hx : ⁅θ Z, x⁆ = θ ⁅Z, θ x⁆ := by rw [map_lie, hθ]
  have h0 : ⁅θ Z + Z, x⁆ = 0 := by rw [add_lie, hx, h, map_neg, hθ, neg_add_cancel]
  simpa using h0

variable (θ) in
/-- For an involution of a Lie algebra over a ring in which `2` is a unit, the fixed subalgebra
`𝔨` and the `-1`-eigenspace `𝔭` are complementary: `L = 𝔨 ⊕ 𝔭`. -/
theorem isCompl_fixedSubalgebra_cartanP (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ) :
    IsCompl θ.toLieHom.fixedSubalgebra.toSubmodule θ.cartanP := by
  have := TauCeti.isCompl_eigenspace_one_neg_one h2
    (T := (θ.toLinearEquiv : Module.End R L)) hθ
  rw [Module.End.eigenspace_one_eq_fixedSubmodule] at this
  rw [LieHom.fixedSubalgebra_toSubmodule]
  exact this

/-- `[𝔨, 𝔭] ⊆ 𝔭`. -/
theorem lie_mem_cartanP {x y : L} (hx : x ∈ θ.toLieHom.fixedSubalgebra) (hy : y ∈ θ.cartanP) :
    ⁅x, y⁆ ∈ θ.cartanP := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hx
  rw [mem_cartanP] at hy ⊢
  rw [map_lie, hx, hy, lie_neg]

/-- `[𝔭, 𝔭] ⊆ 𝔨`. -/
theorem lie_mem_fixedSubalgebra_of_mem_cartanP {x y : L} (hx : x ∈ θ.cartanP)
    (hy : y ∈ θ.cartanP) : ⁅x, y⁆ ∈ θ.toLieHom.fixedSubalgebra := by
  rw [mem_cartanP] at hx hy
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom, map_lie, hx, hy, neg_lie, lie_neg, neg_neg]

/-- A Lie subalgebra contained in `𝔭` is abelian when `2` is a unit: `[𝔭, 𝔭] ⊆ 𝔨` and
`𝔨 ∩ 𝔭 = 0`. -/
theorem isLieAbelian_of_le_cartanP (h2 : IsUnit (2 : R)) {𝔞 : LieSubalgebra R L}
    (h𝔞 : 𝔞.toSubmodule ≤ θ.cartanP) : IsLieAbelian 𝔞 := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  exact Submodule.disjoint_def.mp (θ.disjoint_fixedSubalgebra_cartanP h2) _
    (lie_mem_fixedSubalgebra_of_mem_cartanP (h𝔞 x.property) (h𝔞 y.property))
    (h𝔞 (⁅x, y⁆ : 𝔞).property)

/-- `𝔨` and `𝔭` are orthogonal for the Killing form, over a base ring without additive
torsion. -/
theorem killingForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP [IsAddTorsionFree R]
    {x y : L} (hx : x ∈ θ.toLieHom.fixedSubalgebra) (hy : y ∈ θ.cartanP) :
    killingForm R L x y = 0 := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hx
  rw [mem_cartanP] at hy
  refine self_eq_neg.mp ?_
  conv_lhs => rw [← killingForm_of_equiv_apply θ, hx, hy, map_neg]

/-! ### Automorphisms commuting with `θ` -/

section Centralizer

variable {k : L ≃ₗ⁅R⁆ L}

/-- The elements of the centralizer of `θ` commute with `θ` pointwise. -/
theorem apply_comm_of_mem_centralizer (hk : k ∈ Subgroup.centralizer {θ}) (x : L) :
    θ (k x) = k (θ x) := by
  simpa using (DFunLike.congr_fun (Subgroup.mem_centralizer_singleton_iff.mp hk).eq x).symm

/-- Conjugation by an automorphism commuting with `θ` fixes `θ`. -/
theorem conj_eq_of_mem_centralizer (hk : k ∈ Subgroup.centralizer {θ}) : k.conj θ = θ :=
  LieEquiv.ext fun x ↦ by
    rw [conj_apply, ← apply_comm_of_mem_centralizer hk, apply_symm_apply]

/-- The automorphisms commuting with `θ` preserve its `-1`-eigenspace `𝔭`. -/
theorem apply_mem_cartanP_of_mem_centralizer (hk : k ∈ Subgroup.centralizer {θ}) {x : L}
    (hx : x ∈ θ.cartanP) : k x ∈ θ.cartanP := by
  rw [mem_cartanP, apply_comm_of_mem_centralizer hk, mem_cartanP.mp hx, map_neg]

end Centralizer

/-! ### The twisted Killing form -/

variable (θ) in
/-- The twisted Killing form `B_θ(x, y) = -B(x, θ y)` of a Lie algebra automorphism `θ`, where
`B` is the Killing form. When `θ` is a Cartan involution it is an inner product. -/
noncomputable def twistedKillingForm : LinearMap.BilinForm R L :=
  -(killingForm R L).compl₂ (θ.toLinearEquiv : L →ₗ[R] L)

@[simp]
theorem twistedKillingForm_apply (x y : L) :
    θ.twistedKillingForm x y = -killingForm R L x (θ y) := by
  simp [twistedKillingForm]

/-- The twisted Killing form of the identity automorphism is minus the Killing form. -/
@[simp]
theorem twistedKillingForm_refl :
    (LieEquiv.refl : L ≃ₗ⁅R⁆ L).twistedKillingForm = -killingForm R L := by
  ext x y
  simp

/-- An intertwining Lie equivalence is an isometry between the corresponding twisted Killing
forms. -/
theorem twistedKillingForm_map_map_of_intertwine (e : L ≃ₗ⁅R⁆ L')
    {θ : L ≃ₗ⁅R⁆ L} {θ' : L' ≃ₗ⁅R⁆ L'} (h : ∀ x, θ' (e x) = e (θ x)) (x y : L) :
    θ'.twistedKillingForm (e x) (e y) = θ.twistedKillingForm x y := by
  simp only [twistedKillingForm_apply, h, killingForm_of_equiv_apply]

/-- The twisted Killing form is invariant under every automorphism commuting with `θ`. -/
theorem twistedKillingForm_map_map_of_commute {φ : L ≃ₗ⁅R⁆ L} (hφ : ∀ x, θ (φ x) = φ (θ x))
    (x y : L) :
    θ.twistedKillingForm (φ x) (φ y) = θ.twistedKillingForm x y :=
  twistedKillingForm_map_map_of_intertwine φ hφ x y

/-- `θ` is orthogonal for its twisted Killing form. -/
theorem twistedKillingForm_map_map (x y : L) :
    θ.twistedKillingForm (θ x) (θ y) = θ.twistedKillingForm x y :=
  twistedKillingForm_map_map_of_commute (fun _ ↦ rfl) x y

/-- On `𝔨` in the right argument, `B_θ(x, y) = -B(x, y)`. -/
theorem twistedKillingForm_apply_of_mem_fixedSubalgebra_right (θ : L ≃ₗ⁅R⁆ L) {x y : L}
    (hy : y ∈ θ.toLieHom.fixedSubalgebra) :
    θ.twistedKillingForm x y = -killingForm R L x y := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hy
  simp [hy]

/-- On `𝔭` in the right argument, `B_θ(x, y) = B(x, y)`. -/
theorem twistedKillingForm_apply_of_mem_cartanP_right (θ : L ≃ₗ⁅R⁆ L) {x y : L}
    (hy : y ∈ θ.cartanP) :
    θ.twistedKillingForm x y = killingForm R L x y := by
  rw [mem_cartanP] at hy
  simp [hy]

/-- The twisted Killing form of an involution is symmetric. -/
theorem isSymm_twistedKillingForm (hθ : Function.Involutive θ) : θ.twistedKillingForm.IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  rw [twistedKillingForm_apply, twistedKillingForm_apply,
    ← killingForm_of_equiv_apply θ y, hθ, traceForm_comm]

/-- For an automorphism `θ` of a Lie algebra, the adjoint of an automorphism `φ` with respect to the
twisted Killing form `B_θ(x, y) = -B(x, θ y)` is `θ⁻¹ φ⁻¹ θ`. -/
theorem isAdjointPair_twistedKillingForm (θ φ : L ≃ₗ⁅R⁆ L) :
    LinearMap.IsAdjointPair θ.twistedKillingForm θ.twistedKillingForm φ
      (θ.symm.conj φ.symm) := by
  intro x y
  rw [twistedKillingForm_apply, twistedKillingForm_apply, conj_apply, apply_symm_apply, symm_symm,
    ← killingForm_of_equiv_apply φ x, apply_symm_apply]

/-- For any Lie algebra automorphism `θ`, the `B_θ`-adjoint of `ad x` is `-ad (θ.symm x)`. -/
theorem isAdjointPair_twistedKillingForm_ad (θ : L ≃ₗ⁅R⁆ L) (x : L) :
    LinearMap.IsAdjointPair θ.twistedKillingForm θ.twistedKillingForm (ad R L x)
      (-ad R L (θ.symm x)) := by
  intro y z
  simp only [twistedKillingForm_apply, ad_apply, Pi.neg_apply, map_neg, neg_neg,
    LieEquiv.map_lie, apply_symm_apply, traceForm_apply_lie_apply']

/-- For an involution `θ`, the adjoint of `ad z` for the twisted Killing form is `ad (-θ z)`:
`B_θ(⁅z, x⁆, y) = B_θ(x, ⁅-θ z, y⁆)`. -/
theorem twistedKillingForm_lie_apply (hθ : Function.Involutive θ) (z x y : L) :
    θ.twistedKillingForm ⁅z, x⁆ y = θ.twistedKillingForm x ⁅-θ z, y⁆ := by
  simp only [twistedKillingForm_apply, map_lie, map_neg, hθ z, neg_lie,
    traceForm_apply_lie_apply', neg_neg]

/-- For `x ∈ 𝔨`, `ad x` is skew-adjoint for the twisted Killing form. -/
theorem ad_mem_skewAdjointSubmodule_twistedKillingForm {x : L}
    (hx : x ∈ θ.toLieHom.fixedSubalgebra) :
    ad R L x ∈ θ.twistedKillingForm.skewAdjointSubmodule := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hx
  rw [LinearMap.mem_skewAdjointSubmodule, LinearMap.IsSkewAdjoint]
  have hsymm : θ.symm x = x := θ.symm_apply_eq.mpr hx.symm
  simpa [hsymm] using θ.isAdjointPair_twistedKillingForm_ad x

/-- For `x ∈ 𝔭`, `ad x` is self-adjoint for the twisted Killing form. -/
theorem ad_mem_selfAdjointSubmodule_twistedKillingForm {x : L} (hx : x ∈ θ.cartanP) :
    ad R L x ∈ θ.twistedKillingForm.selfAdjointSubmodule := by
  rw [mem_cartanP] at hx
  rw [LinearMap.mem_selfAdjointSubmodule, LinearMap.IsSelfAdjoint]
  have hsymm : θ.symm x = -x := θ.symm_apply_eq.mpr (by rw [map_neg, hx, neg_neg])
  simpa [hsymm] using θ.isAdjointPair_twistedKillingForm_ad x

/-! ### Transport along an isomorphism -/

section Conj

variable {L' : Type*} [LieRing L'] [LieAlgebra R L']

variable {e : L ≃ₗ⁅R⁆ L'}

/-- The `-1`-eigenspace of `e ∘ θ ∘ e⁻¹` is the image under `e` of that of `θ`. -/
@[simp]
theorem cartanP_conj :
    (e.conj θ).cartanP = θ.cartanP.map (e.toLinearEquiv : L →ₗ[R] L') :=
  (map_cartanP e fun x ↦ by simp).symm

end Conj

end LieEquiv
