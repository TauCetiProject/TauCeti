/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Algebra.Lie.Subalgebra.Fixed.Basic
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Regular.SMul
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.Eigenspace.Involution
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.FixedSubmodule
import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import Mathlib.Tactic.Module

/-!
# The Cartan decomposition of a Lie algebra automorphism

Let `θ` be an automorphism of a Lie algebra `L`. Its fixed vectors form the Lie subalgebra
`𝔨 = θ.toLieHom.fixedSubalgebra`, and its `-1`-eigenspace is the submodule `𝔭 = θ.cartanP`.
These satisfy `[𝔨, 𝔭] ⊆ 𝔭` and `[𝔭, 𝔭] ⊆ 𝔨`, and they are orthogonal for the Killing form
whenever scaling by `2` is regular on the base ring. When `θ` is involutive and `2` is a unit,
`L = 𝔨 ⊕ 𝔭`: this is the Cartan decomposition when `θ` is a Cartan involution.
Even without an assumption on scaling by `2`, an involutive `θ` with `𝔭 = 0` is the identity.

For a bilinear form `B` on `L`, the *twisted form* is `B_θ(x, y) = -B(x, θ y)`
(`LieEquiv.twistedForm`). If `B` is symmetric, invariant under `θ` and invariant under `ad`, then
`B_θ` is symmetric for an involution `θ`, the operators `ad x` are skew-adjoint for `x ∈ 𝔨` and
self-adjoint for `x ∈ 𝔭`, and over an ordered field `B_θ` is positive definite as soon as `B` is
negative definite on `𝔨` and positive definite on `𝔭`.

For the Killing form `B` this is the *twisted Killing form*. It is invariant under every
intertwining automorphism (in particular every automorphism commuting with `θ` and `θ` itself), and
it is symmetric when `θ` is involutive. The `B_θ`-adjoint of an automorphism `φ` is `θ⁻¹ φ⁻¹ θ`.
For every `x`, the `B_θ`-adjoint of `ad x` is `-ad (θ.symm x)`; in particular, for `x ∈ 𝔨` the
operator `ad x` is skew-adjoint for `B_θ`, and for `x ∈ 𝔭` it is self-adjoint.

## Main definitions

* `LieEquiv.cartanP`: the `-1`-eigenspace `𝔭` of a Lie algebra automorphism.
* `LieEquiv.cartanPProjection`: the projection of `L` onto `𝔭` along `𝔨`, for an involution.
* `LieEquiv.twistedForm`: the bilinear form `B_θ(x, y) = -B(x, θ y)` of a bilinear form `B`.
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
* `LieEquiv.lie_mem_cartanP`, `LieEquiv.lie_mem_fixedSubalgebra_of_mem_cartanP`,
  `LieEquiv.lie_lie_mem_cartanP`: the bracket relations `[𝔨, 𝔭] ⊆ 𝔭`, `[𝔭, 𝔭] ⊆ 𝔨` and
  `[[𝔭, 𝔭], 𝔭] ⊆ 𝔭`.
* `LieEquiv.isLieAbelian_of_le_cartanP`: a Lie subalgebra of `𝔭` is abelian when `2` is a unit.
* `LieEquiv.apply_mem_cartanP_of_mem_centralizer`: automorphisms commuting with `θ` preserve `𝔭`.
* `LieEquiv.killingForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP`: `B(𝔨, 𝔭) = 0`.
* `LieEquiv.bilinForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP`: `B(𝔨, 𝔭) = 0` for every
  `θ`-invariant bilinear form `B`.
* `LieEquiv.two_smul_cartanPProjection`, `LieEquiv.cartanPProjection_eq_projection`: the projection
  onto `𝔭` along `𝔨` is `x ↦ (x - θ x) / 2`, and it is the projection of Mathlib for `L = 𝔭 ⊕ 𝔨`.
* `LieEquiv.bilinForm_cartanPProjection`: `B(π x, y) = B(x, y)` for `y ∈ 𝔭`, where `π` is the
  projection onto `𝔭` along `𝔨`.
* `LieEquiv.orthogonal_fixedSubalgebra_eq_cartanP`: `𝔭` is the orthogonal complement of `𝔨` for
  every `θ`-invariant bilinear form that is nondegenerate on `𝔨`.
* `LieEquiv.isSymm_twistedForm`, `LieEquiv.isAdjointPair_twistedForm_ad`,
  `LieEquiv.posDef_twistedForm`: symmetry, the adjoint of `ad x` and positive definiteness of the
  twisted form of `B`.
* `LieEquiv.twistedForm_map_map_of_intertwine`, `LieEquiv.twistedForm_map_map_of_commute`: the
  isometries of twisted forms given by isometries of `B` that intertwine or commute with `θ`.
* `LieEquiv.nondegenerate_twistedForm_iff`: `B_θ` is nondegenerate exactly when `B` is.
* `LieEquiv.nondegenerate_of_anisotropic_twistedForm`: `B` is nondegenerate if its twisted form is
  anisotropic.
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

variable (θ) in
/-- The projection of `L = 𝔨 ⊕ 𝔭` onto `𝔭` along `𝔨`, as an endomorphism of `L`, for an involution
`θ` of a Lie algebra over a ring in which `2` is a unit. It is the projection
`Module.End.eigenProjOfInvolutive` onto the `-1`-eigenspace of `θ`. -/
noncomputable def cartanPProjection (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ) :
    L →ₗ[R] L :=
  letI := h2.invertible
  (Module.End.eigenspace (θ.toLinearEquiv : Module.End R L) (-1)).subtype ∘ₗ
    Module.End.eigenProjOfInvolutive (g := (θ.toLinearEquiv : Module.End R L))
      (by simpa using hθ) (by simp)

section Projection

variable (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)

/-- The projection onto `𝔭` along `𝔨` is `x ↦ (x - θ x) / 2`. -/
theorem two_smul_cartanPProjection (x : L) :
    (2 : R) • θ.cartanPProjection h2 hθ x = x - θ x := by
  let := h2.invertible
  rw [cartanPProjection, LinearMap.comp_apply, Submodule.subtype_apply,
    Module.End.coe_eigenProjOfInvolutive_apply, smul_invOf_smul, neg_one_smul, ← sub_eq_add_neg]
  simp

/-- `LieEquiv.cartanPProjection` is `Submodule.projection` for the decomposition `L = 𝔭 ⊕ 𝔨`. -/
theorem cartanPProjection_eq_projection :
    θ.cartanPProjection h2 hθ =
      θ.cartanP.projection θ.toLieHom.fixedSubalgebra.toSubmodule
        (θ.isCompl_fixedSubalgebra_cartanP h2 hθ).symm := by
  have hc := (θ.isCompl_fixedSubalgebra_cartanP h2 hθ).symm
  refine LinearMap.ext fun x ↦ h2.smul_left_cancel.1 ?_
  have hp := mem_cartanP.1 (Submodule.projection_apply_mem hc x)
  have hk := LieHom.mem_fixedSubalgebra.1 (Submodule.sub_projection_mem hc x)
  simp only [coe_toLieHom, map_sub, hp] at hk
  rw [two_smul_cartanPProjection]
  linear_combination (norm := module) -hk

-- High priority, so that `simp` tries this before unfolding membership with `mem_cartanP`.
/-- The projection onto `𝔭` takes values in `𝔭`. -/
@[simp high]
theorem cartanPProjection_mem_cartanP (x : L) : θ.cartanPProjection h2 hθ x ∈ θ.cartanP := by
  rw [cartanPProjection_eq_projection]
  exact Submodule.projection_apply_mem _ x

/-- The projection onto `𝔭` along `𝔨` changes a vector by an element of `𝔨`. -/
theorem sub_cartanPProjection_mem_fixedSubalgebra (x : L) :
    x - θ.cartanPProjection h2 hθ x ∈ θ.toLieHom.fixedSubalgebra := by
  rw [cartanPProjection_eq_projection]
  exact Submodule.sub_projection_mem _ x

/-- The projection onto `𝔭` along `𝔨` is the identity on `𝔭`. -/
@[simp]
theorem cartanPProjection_apply_of_mem_cartanP {x : L} (hx : x ∈ θ.cartanP) :
    θ.cartanPProjection h2 hθ x = x := by
  rw [cartanPProjection_eq_projection]
  exact Submodule.projection_apply_of_mem_left _ hx

/-- The projection onto `𝔭` along `𝔨` fixes exactly the elements of `𝔭`. -/
@[simp]
theorem cartanPProjection_apply_eq_self_iff {x : L} :
    θ.cartanPProjection h2 hθ x = x ↔ x ∈ θ.cartanP := by
  rw [cartanPProjection_eq_projection]
  exact Submodule.projection_eq_self_iff _ x

/-- The projection onto `𝔭` along `𝔨` vanishes exactly on `𝔨`. -/
@[simp]
theorem cartanPProjection_apply_eq_zero_iff {x : L} :
    θ.cartanPProjection h2 hθ x = 0 ↔ x ∈ θ.toLieHom.fixedSubalgebra := by
  rw [cartanPProjection_eq_projection]
  exact Submodule.projection_apply_eq_zero_iff _

/-- The projection onto `𝔭` along `𝔨` vanishes on `𝔨`. -/
@[simp]
theorem cartanPProjection_apply_of_mem_fixedSubalgebra {x : L}
    (hx : x ∈ θ.toLieHom.fixedSubalgebra) : θ.cartanPProjection h2 hθ x = 0 :=
  (cartanPProjection_apply_eq_zero_iff h2 hθ).2 hx

end Projection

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

/-- `[[𝔭, 𝔭], 𝔭] ⊆ 𝔭`. -/
theorem lie_lie_mem_cartanP {x y z : L} (hx : x ∈ θ.cartanP) (hy : y ∈ θ.cartanP)
    (hz : z ∈ θ.cartanP) : ⁅⁅x, y⁆, z⁆ ∈ θ.cartanP :=
  lie_mem_cartanP (lie_mem_fixedSubalgebra_of_mem_cartanP hx hy) hz

/-- A Lie subalgebra contained in `𝔭` is abelian when `2` is a unit: `[𝔭, 𝔭] ⊆ 𝔨` and
`𝔨 ∩ 𝔭 = 0`. -/
theorem isLieAbelian_of_le_cartanP (h2 : IsUnit (2 : R)) {𝔞 : LieSubalgebra R L}
    (h𝔞 : 𝔞.toSubmodule ≤ θ.cartanP) : IsLieAbelian 𝔞 := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  exact Submodule.disjoint_def.mp (θ.disjoint_fixedSubalgebra_cartanP h2) _
    (lie_mem_fixedSubalgebra_of_mem_cartanP (h𝔞 x.property) (h𝔞 y.property))
    (h𝔞 (⁅x, y⁆ : 𝔞).property)

/-- `𝔨` and `𝔭` are orthogonal for every `θ`-invariant bilinear form, over a base ring in which
multiplication by `2` is injective. -/
theorem bilinForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP (h2 : IsSMulRegular R (2 : R))
    {B : LinearMap.BilinForm R L} (hBθ : ∀ x y, B (θ x) (θ y) = B x y)
    {x y : L} (hx : x ∈ θ.toLieHom.fixedSubalgebra) (hy : y ∈ θ.cartanP) : B x y = 0 := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hx
  rw [mem_cartanP] at hy
  refine h2.eq_zero_of_eq_neg ?_
  conv_lhs => rw [← hBθ, hx, hy, map_neg]

/-- For a `θ`-invariant bilinear form `B`, the projection `π` onto `𝔭` along `𝔨` satisfies
`B (π x, y) = B (x, y)` for `y ∈ 𝔭`. -/
theorem bilinForm_cartanPProjection (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)
    {B : LinearMap.BilinForm R L} (hBθ : ∀ x y, B (θ x) (θ y) = B x y) (x : L) {y : L}
    (hy : y ∈ θ.cartanP) : B (θ.cartanPProjection h2 hθ x) y = B x y := by
  rw [cartanPProjection_eq_projection]
  exact B.flip.apply_projection_of_le_orthogonalBilin _ (fun _ hk _ hp ↦
    bilinForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP (h2.isSMulRegular R) hBθ hk hp) hy x

variable (θ) in
/-- **`𝔭` is the orthogonal complement of `𝔨`** for an involution `θ` and a `θ`-invariant bilinear
form `B` whose restriction to `𝔨` has zero right kernel, for instance one that is negative definite
on `𝔨`, when `2` is a unit. -/
theorem orthogonal_fixedSubalgebra_eq_cartanP (h2 : IsUnit (2 : R)) (hθ : Function.Involutive θ)
    {B : LinearMap.BilinForm R L} (hBθ : ∀ x y, B (θ x) (θ y) = B x y)
    (hB : ∀ x ∈ θ.toLieHom.fixedSubalgebra,
      (∀ y ∈ θ.toLieHom.fixedSubalgebra, B y x = 0) → x = 0) :
    B.orthogonal θ.toLieHom.fixedSubalgebra.toSubmodule = θ.cartanP := by
  have hkp {k p : L} (hk : k ∈ θ.toLieHom.fixedSubalgebra) (hp : p ∈ θ.cartanP) : B k p = 0 :=
    bilinForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP (h2.isSMulRegular R) hBθ hk hp
  refine le_antisymm (fun x hx ↦ ?_) fun p hp ↦ B.mem_orthogonal_iff.2 fun k hk ↦ hkp hk hp
  obtain ⟨k, p, hk, hp, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1
    (θ.isCompl_fixedSubalgebra_cartanP h2 hθ).codisjoint x
  have hk0 : k = 0 := hB k hk fun y hy ↦ by
    have h : B y (k + p) = 0 := B.mem_orthogonal_iff.1 hx y hy
    rwa [map_add, hkp hy hp, add_zero] at h
  rwa [hk0, zero_add]

/-- `𝔨` and `𝔭` are orthogonal for the Killing form, over a base ring in which multiplication by
`2` is injective. -/
theorem killingForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP (h2 : IsSMulRegular R (2 : R))
    {x y : L} (hx : x ∈ θ.toLieHom.fixedSubalgebra) (hy : y ∈ θ.cartanP) :
    killingForm R L x y = 0 :=
  bilinForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP h2 (killingForm_of_equiv_apply θ) hx hy

/-! ### The twisted form of a bilinear form -/

section TwistedForm

variable {B : LinearMap.BilinForm R L}

variable (θ B) in
/-- The twisted form `B_θ(x, y) = -B(x, θ y)` of a bilinear form `B` on a Lie algebra and an
automorphism `θ`. -/
def twistedForm : LinearMap.BilinForm R L :=
  -B.compl₂ (θ.toLinearEquiv : L →ₗ[R] L)

@[simp]
theorem twistedForm_apply (x y : L) : θ.twistedForm B x y = -B x (θ y) := by
  simp [twistedForm]

/-- A Lie equivalence which intertwines `θ` and `θ'` and is an isometry from `B` to `B'` is an
isometry between the twisted forms. -/
theorem twistedForm_map_map_of_intertwine (e : L ≃ₗ⁅R⁆ L') {B' : LinearMap.BilinForm R L'}
    (hB : ∀ x y, B' (e x) (e y) = B x y) {θ : L ≃ₗ⁅R⁆ L} {θ' : L' ≃ₗ⁅R⁆ L'}
    (h : ∀ x, θ' (e x) = e (θ x)) (x y : L) :
    θ'.twistedForm B' (e x) (e y) = θ.twistedForm B x y := by
  simp only [twistedForm_apply, h, hB]

/-- The twisted form of `B` is invariant under every automorphism which preserves `B` and commutes
with `θ`. -/
theorem twistedForm_map_map_of_commute {φ : L ≃ₗ⁅R⁆ L} (hB : ∀ x y, B (φ x) (φ y) = B x y)
    (hφ : ∀ x, θ (φ x) = φ (θ x)) (x y : L) :
    θ.twistedForm B (φ x) (φ y) = θ.twistedForm B x y :=
  twistedForm_map_map_of_intertwine φ hB hφ x y

/-- `θ` is orthogonal for the twisted form of a `θ`-invariant form. -/
theorem twistedForm_map_map (hBθ : ∀ x y, B (θ x) (θ y) = B x y) (x y : L) :
    θ.twistedForm B (θ x) (θ y) = θ.twistedForm B x y :=
  twistedForm_map_map_of_commute hBθ (fun _ ↦ rfl) x y

/-- On `𝔨` in the right argument, `B_θ(x, y) = -B(x, y)`. -/
theorem twistedForm_apply_of_mem_fixedSubalgebra_right {x y : L}
    (hy : y ∈ θ.toLieHom.fixedSubalgebra) : θ.twistedForm B x y = -B x y := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hy
  rw [twistedForm_apply, hy]

/-- On `𝔭` in the right argument, `B_θ(x, y) = B(x, y)`. -/
theorem twistedForm_apply_of_mem_cartanP_right {x y : L} (hy : y ∈ θ.cartanP) :
    θ.twistedForm B x y = B x y := by
  rw [mem_cartanP] at hy
  rw [twistedForm_apply, hy, map_neg, neg_neg]

/-- The twisted form of an involution and a symmetric invariant form is symmetric. -/
theorem isSymm_twistedForm (hθ : Function.Involutive θ) (hB : B.IsSymm)
    (hBθ : ∀ x y, B (θ x) (θ y) = B x y) : (θ.twistedForm B).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  rw [twistedForm_apply, twistedForm_apply, ← hBθ y, hθ, hB.eq]

/-- For an `ad`-invariant form `B`, the `B_θ`-adjoint of `ad x` is `-ad (θ.symm x)`. -/
theorem isAdjointPair_twistedForm_ad (hB : B.lieInvariant L) (x : L) :
    LinearMap.IsAdjointPair (θ.twistedForm B) (θ.twistedForm B) (ad R L x)
      (-ad R L (θ.symm x)) := by
  intro y z
  simp only [twistedForm_apply, ad_apply, Pi.neg_apply, map_neg, neg_neg, LieEquiv.map_lie,
    apply_symm_apply, hB x]

/-- For an involution `θ` and an `ad`-invariant form `B`, the adjoint of `ad z` for the twisted form
is `ad (-θ z)`: `B_θ(⁅z, x⁆, y) = B_θ(x, ⁅-θ z, y⁆)`. -/
theorem twistedForm_lie_apply (hθ : Function.Involutive θ) (hB : B.lieInvariant L) (z x y : L) :
    θ.twistedForm B ⁅z, x⁆ y = θ.twistedForm B x ⁅-θ z, y⁆ := by
  simp only [twistedForm_apply, map_lie, map_neg, hθ z, neg_lie, hB z, neg_neg]

/-- For `x ∈ 𝔨`, `ad x` is skew-adjoint for the twisted form of an `ad`-invariant form. -/
theorem ad_mem_skewAdjointSubmodule_twistedForm (hB : B.lieInvariant L) {x : L}
    (hx : x ∈ θ.toLieHom.fixedSubalgebra) :
    ad R L x ∈ (θ.twistedForm B).skewAdjointSubmodule := by
  rw [LieHom.mem_fixedSubalgebra, coe_toLieHom] at hx
  rw [LinearMap.mem_skewAdjointSubmodule, LinearMap.IsSkewAdjoint]
  have hsymm : θ.symm x = x := θ.symm_apply_eq.mpr hx.symm
  simpa [hsymm] using isAdjointPair_twistedForm_ad (θ := θ) hB x

/-- For `x ∈ 𝔭`, `ad x` is self-adjoint for the twisted form of an `ad`-invariant form. -/
theorem ad_mem_selfAdjointSubmodule_twistedForm (hB : B.lieInvariant L) {x : L}
    (hx : x ∈ θ.cartanP) : ad R L x ∈ (θ.twistedForm B).selfAdjointSubmodule := by
  rw [mem_cartanP] at hx
  rw [LinearMap.mem_selfAdjointSubmodule, LinearMap.IsSelfAdjoint]
  have hsymm : θ.symm x = -x := θ.symm_apply_eq.mpr (by rw [map_neg, hx, neg_neg])
  simpa [hsymm] using isAdjointPair_twistedForm_ad (θ := θ) hB x

/-- **Positive definiteness of the twisted form.** Let `θ` be an involution of a Lie algebra over an
ordered field and `B` a `θ`-invariant bilinear form, negative definite on `𝔨` and positive definite
on `𝔭`. Then `B_θ` is positive definite. -/
theorem posDef_twistedForm {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [LieRing L] [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} {B : LinearMap.BilinForm K L}
    (hθ : Function.Involutive θ) (hBθ : ∀ x y, B (θ x) (θ y) = B x y)
    (hneg : ∀ x ∈ θ.toLieHom.fixedSubalgebra, x ≠ 0 → B x x < 0)
    (hpos : ∀ x ∈ θ.cartanP, x ≠ 0 → 0 < B x x) :
    (θ.twistedForm B).toQuadraticMap.PosDef := by
  intro x hx
  obtain ⟨k, p, hk, hp, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    (θ.isCompl_fixedSubalgebra_cartanP two_ne_zero.isUnit hθ).codisjoint x
  have hθk : θ k = k := LieHom.mem_fixedSubalgebra.1 hk
  have hθp : θ p = -p := mem_cartanP.1 hp
  -- `B (k + p, k - p) = B (k, k) - B (p, p)`, since `𝔨` and `𝔭` are orthogonal
  have hkp : B k p = 0 := bilinForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP
    (two_ne_zero.isUnit.isSMulRegular K) hBθ hk hp
  have hpk : B p k = 0 := bilinForm_eq_zero_of_mem_fixedSubalgebra_of_mem_cartanP (B := B.flip)
    (two_ne_zero.isUnit.isSMulRegular K) (fun x y ↦ hBθ y x) hk hp
  rw [LinearMap.BilinMap.toQuadraticMap_apply, twistedForm_apply, map_add θ, hθk, hθp]
  simp only [map_add, map_neg, LinearMap.add_apply, hkp, hpk]
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa using hpos p hp (by simpa using hx)
  · have h1 := hneg k hk hk0
    have h2 : 0 ≤ B p p := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · exact (hpos p hp hp0).le
    linarith

/-- The twisted form of `B` is nondegenerate exactly when `B` is. -/
@[simp]
theorem nondegenerate_twistedForm_iff : (θ.twistedForm B).Nondegenerate ↔ B.Nondegenerate := by
  have h : θ.twistedForm B = -(LinearEquiv.refl R L).arrowCongr
      (θ.toLinearEquiv.symm.arrowCongr (LinearEquiv.refl R R)) B := by
    ext x y
    simp [LinearEquiv.arrowCongr_apply]
  rw [h, TauCeti.BilinForm.nondegenerate_neg_iff, LinearMap.BilinForm.Nondegenerate,
    LinearMap.nondegenerate_congr_iff]

/-- A bilinear form whose twisted form is anisotropic, for instance positive definite, is
nondegenerate. -/
theorem nondegenerate_of_anisotropic_twistedForm
    (h : (θ.twistedForm B).toQuadraticMap.Anisotropic) : B.Nondegenerate :=
  nondegenerate_twistedForm_iff.1 (LinearMap.BilinForm.nondegenerate_of_anisotropic _ h)

end TwistedForm

/-! ### Automorphisms commuting with `θ` -/

/-- The automorphisms commuting with `θ` preserve its `-1`-eigenspace `𝔭`. -/
theorem apply_mem_cartanP_of_mem_centralizer {k : L ≃ₗ⁅R⁆ L}
    (hk : k ∈ Subgroup.centralizer {θ}) {x : L} (hx : x ∈ θ.cartanP) : k x ∈ θ.cartanP := by
  rw [mem_cartanP, apply_comm_of_mem_centralizer hk, mem_cartanP.mp hx, map_neg]

/-! ### The twisted Killing form -/

variable (θ) in
/-- The twisted Killing form `B_θ(x, y) = -B(x, θ y)` of a Lie algebra automorphism `θ`, where
`B` is the Killing form. When `θ` is a Cartan involution it is an inner product. -/
noncomputable def twistedKillingForm : LinearMap.BilinForm R L :=
  θ.twistedForm (killingForm R L)

variable (θ) in
/-- The twisted Killing form is the twisted form of the Killing form. -/
theorem twistedKillingForm_eq_twistedForm :
    θ.twistedKillingForm = θ.twistedForm (killingForm R L) :=
  (rfl)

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
    θ'.twistedKillingForm (e x) (e y) = θ.twistedKillingForm x y :=
  twistedForm_map_map_of_intertwine e (killingForm_of_equiv_apply e) h x y

/-- The twisted Killing form is invariant under every automorphism commuting with `θ`. -/
theorem twistedKillingForm_map_map_of_commute {φ : L ≃ₗ⁅R⁆ L} (hφ : ∀ x, θ (φ x) = φ (θ x))
    (x y : L) :
    θ.twistedKillingForm (φ x) (φ y) = θ.twistedKillingForm x y :=
  twistedForm_map_map_of_commute (killingForm_of_equiv_apply φ) hφ x y

/-- `θ` is orthogonal for its twisted Killing form. -/
theorem twistedKillingForm_map_map (x y : L) :
    θ.twistedKillingForm (θ x) (θ y) = θ.twistedKillingForm x y :=
  twistedForm_map_map (killingForm_of_equiv_apply θ) x y

/-- On `𝔨` in the right argument, `B_θ(x, y) = -B(x, y)`. -/
theorem twistedKillingForm_apply_of_mem_fixedSubalgebra_right (θ : L ≃ₗ⁅R⁆ L) {x y : L}
    (hy : y ∈ θ.toLieHom.fixedSubalgebra) :
    θ.twistedKillingForm x y = -killingForm R L x y :=
  twistedForm_apply_of_mem_fixedSubalgebra_right hy

/-- On `𝔭` in the right argument, `B_θ(x, y) = B(x, y)`. -/
theorem twistedKillingForm_apply_of_mem_cartanP_right (θ : L ≃ₗ⁅R⁆ L) {x y : L}
    (hy : y ∈ θ.cartanP) :
    θ.twistedKillingForm x y = killingForm R L x y :=
  twistedForm_apply_of_mem_cartanP_right hy

/-- The twisted Killing form of an involution is symmetric. -/
theorem isSymm_twistedKillingForm (hθ : Function.Involutive θ) : θ.twistedKillingForm.IsSymm :=
  isSymm_twistedForm hθ ⟨traceForm_comm R L L⟩ (killingForm_of_equiv_apply θ)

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
      (-ad R L (θ.symm x)) :=
  isAdjointPair_twistedForm_ad (traceForm_lieInvariant R L L) x

/-- For an involution `θ`, the adjoint of `ad z` for the twisted Killing form is `ad (-θ z)`:
`B_θ(⁅z, x⁆, y) = B_θ(x, ⁅-θ z, y⁆)`. -/
theorem twistedKillingForm_lie_apply (hθ : Function.Involutive θ) (z x y : L) :
    θ.twistedKillingForm ⁅z, x⁆ y = θ.twistedKillingForm x ⁅-θ z, y⁆ :=
  twistedForm_lie_apply hθ (traceForm_lieInvariant R L L) z x y

/-- For `x ∈ 𝔨`, `ad x` is skew-adjoint for the twisted Killing form. -/
theorem ad_mem_skewAdjointSubmodule_twistedKillingForm {x : L}
    (hx : x ∈ θ.toLieHom.fixedSubalgebra) :
    ad R L x ∈ θ.twistedKillingForm.skewAdjointSubmodule :=
  ad_mem_skewAdjointSubmodule_twistedForm (traceForm_lieInvariant R L L) hx

/-- For `x ∈ 𝔭`, `ad x` is self-adjoint for the twisted Killing form. -/
theorem ad_mem_selfAdjointSubmodule_twistedKillingForm {x : L} (hx : x ∈ θ.cartanP) :
    ad R L x ∈ θ.twistedKillingForm.selfAdjointSubmodule :=
  ad_mem_selfAdjointSubmodule_twistedForm (traceForm_lieInvariant R L L) hx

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
