/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Topology.Algebra.Group.CartanLift
public import TauCeti.Topology.Instances.Matrix.LocallyConvex
public import Mathlib.Analysis.Convex.Contractible
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.Group.Covering
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The Cartan decomposition of a covering group of a closed matrix group

Let `H` be a closed subgroup of `GL(n, 𝕜)`, for `𝕜 = ℝ` or `ℂ`, stable under the conjugate
transpose and with finitely many connected components, and let `π : G →* H` be a covering
homomorphism of topological groups. The global Cartan decomposition
`K_H × 𝔭_H ≃ₜ H`, `(k, X) ↦ k * exp X` (`Subgroup.cartanHomeomorphOfIsClosed`), with
`K_H = H ∩ U(n)` and `𝔭_H` the Hermitian part of the Lie algebra of `H`, lifts to `G`:

* the exponential `X ↦ exp X` of `𝔭_H` lifts through `π` to a continuous `X ↦ exp~ X` with
  `exp~ 0 = 1` (`Subgroup.coverExpOfIsClosed`), since `𝔭_H` is a real vector space;
* `(k, X) ↦ k * exp~ X` is a homeomorphism from `π⁻¹(K_H) × 𝔭_H` onto `G`
  (`Subgroup.coverCartanHomeomorphOfIsClosed`);
* the Cartan involution `h ↦ (hᴴ)⁻¹` of `H` lifts to the continuous involutive automorphism
  `k * exp~ X ↦ k * (exp~ X)⁻¹` of `G` (`Subgroup.coverCartanInvolutionOfIsClosed`), which fixes
  the whole preimage `π⁻¹(K_H)` pointwise, kernel included, and has exactly that preimage as its
  fixed points. It is the only continuous map `G → G` lifting `h ↦ (hᴴ)⁻¹` that fixes `π⁻¹(K_H)`
  pointwise;
* when `π` is surjective and `π⁻¹(K_H)` is compact, for instance for a finite cover, `π⁻¹(K_H)`
  is a maximal compact subgroup of `G`
  (`Subgroup.maximal_isCompact_comap_unitarySubgroup_subgroupOf_of_isClosed`).

These are the global Cartan decomposition and Cartan involution of a finite central cover `G` of
a closed transpose-stable matrix group `H`, the matrix-cover models of real reductive groups; the
general mechanism is `TauCeti.cartanLiftHomeomorph` and `TauCeti.cartanLiftInvolution`, and
`Matrix.GeneralLinearGroup.coverCartanHomeomorph` is the case `H = GL(n, 𝕜)`.

## Main definitions

* `Subgroup.subgroupOfCartanHomeomorphOfIsClosed`: the Cartan decomposition `K_H × 𝔭_H ≃ₜ H` of
  `H` with its compact factor `K_H` the subgroup `(unitarySubgroup (GL n 𝕜)).subgroupOf H` of `H`.
* `Subgroup.coverExpOfIsClosed`: the lift of `X ↦ exp X` along a covering homomorphism.
* `Subgroup.coverCartanHomeomorphOfIsClosed`: the lifted Cartan decomposition.
* `Subgroup.restrictStarInv`: the Cartan involution `h ↦ (hᴴ)⁻¹` of `H`.
* `Subgroup.coverCartanInvolutionOfIsClosed`: the lifted Cartan involution.

## Main results

* `Subgroup.coverCartanInvolutionOfIsClosed_of_mem_comap` and
  `Subgroup.coverCartanInvolutionOfIsClosed_eq_self_iff`: the lifted involution fixes exactly
  `π⁻¹(K_H)`, and `Subgroup.eq_coverCartanInvolutionOfIsClosed` is its uniqueness.
* `Subgroup.maximal_isCompact_comap_unitarySubgroup_subgroupOf_of_isClosed`: `π⁻¹(K_H)` is a
  maximal compact subgroup when it is compact and `π` is surjective.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (Theorem 6.31, the Cartan decomposition on the
  group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Subgroup

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {H : Subgroup (GL n 𝕜)}
  (hH : IsClosed (H : Set (GL n 𝕜))) (hstar : ∀ g ∈ H, star g ∈ H)
  (hfin : Finite (ConnectedComponents H))

/-! ### The Cartan decomposition of `H` with a subgroup of `H` as compact factor -/

/-- The unitary elements of `H`, a subgroup of `H`, are homeomorphic to the unitary part `K_H` of
`H`, a subgroup of the unitary group, keeping the underlying matrices. -/
private def unitarySubgroupOfHomeomorph :
    (unitarySubgroup (GL n 𝕜)).subgroupOf H ≃ₜ H.unitaryPart where
  toFun k := ⟨⟨(((k : H) : GL n 𝕜) : Matrix n n 𝕜),
      TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (mem_subgroupOf.1 k.property)⟩,
    mem_unitaryPart.2 (by
      convert ((k : H)).property using 1
      exact Units.ext rfl)⟩
  invFun u := ⟨⟨Unitary.toUnits (u : unitaryGroup n 𝕜), mem_unitaryPart.1 u.property⟩,
    mem_subgroupOf.2
      (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 (u : unitaryGroup n 𝕜).property)⟩
  left_inv _ := Subtype.ext (Subtype.ext (Units.ext rfl))
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := ((Units.continuous_val.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((Unitary.continuous_toUnits.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- `unitarySubgroupOfHomeomorph` keeps the underlying matrix. -/
@[simp]
private theorem coe_unitarySubgroupOfHomeomorph_apply
    (k : (unitarySubgroup (GL n 𝕜)).subgroupOf H) :
    ((unitarySubgroupOfHomeomorph k : unitaryGroup n 𝕜) : Matrix n n 𝕜) =
      (((k : H) : GL n 𝕜) : Matrix n n 𝕜) := by
  simp [unitarySubgroupOfHomeomorph]

variable (H) in
/-- **The Cartan decomposition of a closed matrix group, with compact factor a subgroup of `H`.**
For `H` closed, stable under the conjugate transpose and with finitely many connected components,
`(k, X) ↦ k * exp X` is a homeomorphism from the product of the unitary elements
`K_H = (unitarySubgroup (GL n 𝕜)).subgroupOf H` of `H` and the Hermitian part `𝔭_H` of the Lie
algebra of `H` onto `H`. It is `Subgroup.cartanHomeomorphOfIsClosed` with `K_H` viewed in `H`. -/
def subgroupOfCartanHomeomorphOfIsClosed :
    (unitarySubgroup (GL n 𝕜)).subgroupOf H × H.hermitianLieSubmodule ≃ₜ H :=
  (unitarySubgroupOfHomeomorph.prodCongr (Homeomorph.refl _)).trans
    (H.cartanHomeomorphOfIsClosed hH hstar hfin)

/-- The Cartan decomposition of `H` sends `(k, X)` to `k * exp X`. -/
@[simp]
theorem val_subgroupOfCartanHomeomorphOfIsClosed_apply
    (p : (unitarySubgroup (GL n 𝕜)).subgroupOf H × H.hermitianLieSubmodule) :
    ((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin p : GL n 𝕜) : Matrix n n 𝕜) =
      (((p.1 : H) : GL n 𝕜) : Matrix n n 𝕜) * NormedSpace.exp (p.2 : Matrix n n 𝕜) := by
  simp [subgroupOfCartanHomeomorphOfIsClosed]

/-- The Cartan decomposition of `H` is `k` times its value at `(1, X)`. -/
theorem subgroupOfCartanHomeomorphOfIsClosed_apply_eq_mul
    (p : (unitarySubgroup (GL n 𝕜)).subgroupOf H × H.hermitianLieSubmodule) :
    H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin p =
      p.1 * H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, p.2) := by
  refine Subtype.ext (Units.ext ?_)
  simp

variable (H) in
/-- The Cartan involution `h ↦ (hᴴ)⁻¹` of a subgroup `H` of `GL n 𝕜` stable under the conjugate
transpose. -/
def restrictStarInv : H →* H :=
  ((TauCeti.starInv (GL n 𝕜)).toMonoidHom.comp H.subtype).codRestrict H
    fun h ↦ by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, TauCeti.starInv_apply]
      exact H.inv_mem (hstar h h.property)

/-- The Cartan involution of `H` sends `h` to `(hᴴ)⁻¹`. -/
@[simp]
theorem coe_restrictStarInv_apply (h : H) :
    (H.restrictStarInv hstar h : GL n 𝕜) = (star (h : GL n 𝕜))⁻¹ :=
  TauCeti.starInv_apply _

/-- The Cartan involution of `H` sends `k * exp X` to `k * (exp X)⁻¹`. -/
theorem restrictStarInv_mul_subgroupOfCartanHomeomorphOfIsClosed
    (k : (unitarySubgroup (GL n 𝕜)).subgroupOf H) (X : H.hermitianLieSubmodule) :
    H.restrictStarInv hstar (k * H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X)) =
      k * (H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X))⁻¹ := by
  have hk : TauCeti.starInv (GL n 𝕜) ((k : H) : GL n 𝕜) = (k : H) :=
    (TauCeti.mem_unitarySubgroup_iff_starInv_eq _).1 (mem_subgroupOf.1 k.property)
  have he : star ((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X) : H) : GL n 𝕜) =
      (H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X) : H) := by
    refine Units.ext ?_
    simp only [Units.coe_star, val_subgroupOfCartanHomeomorphOfIsClosed_apply, OneMemClass.coe_one,
      Units.val_one, one_mul]
    exact (Matrix.IsHermitian.exp (mem_hermitianLieSubmodule.1 X.property).1).eq
  refine Subtype.ext ?_
  rw [coe_restrictStarInv_apply, ← TauCeti.starInv_apply, coe_mul, map_mul, hk,
    TauCeti.starInv_apply, he, coe_mul, coe_inv]

/-- The fixed points of the Cartan involution of `H` are its unitary elements. -/
theorem mem_unitarySubgroup_subgroupOf_of_restrictStarInv_eq {h : H}
    (hh : H.restrictStarInv hstar h = h) : h ∈ (unitarySubgroup (GL n 𝕜)).subgroupOf H :=
  mem_subgroupOf.2 ((TauCeti.mem_unitarySubgroup_iff_starInv_eq _).2 (congrArg Subtype.val hh))

/-! ### Lifting along a covering homomorphism -/

section Cover

variable {G : Type*} [Group G] [TopologicalSpace G] {π : G →* H}

private theorem exists_coverExpOfIsClosed (hcov : IsCoveringMap π) :
    ∃ ε : H.hermitianLieSubmodule → G, Continuous ε ∧ ε 0 = 1 ∧
      ∀ X, π (ε X) = H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X) :=
  hcov.exists_cartanLift <| Subtype.ext <| Units.ext <| by simp

/-- The lift `exp~` of the exponential `X ↦ exp X` of `𝔭_H` along a covering homomorphism
`π : G →* H`, normalized by `exp~ 0 = 1`. -/
def coverExpOfIsClosed (hcov : IsCoveringMap π) : H.hermitianLieSubmodule → G :=
  (exists_coverExpOfIsClosed hH hstar hfin hcov).choose

variable (hcov : IsCoveringMap π)

/-- The lifted exponential is continuous. -/
theorem continuous_coverExpOfIsClosed : Continuous (coverExpOfIsClosed hH hstar hfin hcov) :=
  (exists_coverExpOfIsClosed hH hstar hfin hcov).choose_spec.1

/-- The lifted exponential sends `0` to `1`. -/
@[simp]
theorem coverExpOfIsClosed_zero : coverExpOfIsClosed hH hstar hfin hcov 0 = 1 :=
  (exists_coverExpOfIsClosed hH hstar hfin hcov).choose_spec.2.1

/-- The lifted exponential lies over `exp X`. -/
@[simp]
theorem map_coverExpOfIsClosed (X : H.hermitianLieSubmodule) :
    π (coverExpOfIsClosed hH hstar hfin hcov X) =
      H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin (1, X) :=
  (exists_coverExpOfIsClosed hH hstar hfin hcov).choose_spec.2.2 X

/-- The lifted exponential lies over `exp X`, as matrices. -/
theorem val_map_coverExpOfIsClosed (X : H.hermitianLieSubmodule) :
    ((π (coverExpOfIsClosed hH hstar hfin hcov X) : GL n 𝕜) : Matrix n n 𝕜) =
      NormedSpace.exp (X : Matrix n n 𝕜) := by
  simp

/-- **Uniqueness of the lifted exponential.** A continuous lift `ε` of `X ↦ exp X` along `π` with
`ε 0 = 1` is `coverExpOfIsClosed`. -/
theorem eq_coverExpOfIsClosed {ε : H.hermitianLieSubmodule → G} (hεc : Continuous ε)
    (hε₀ : ε 0 = 1)
    (hε : ∀ X, ((π (ε X) : GL n 𝕜) : Matrix n n 𝕜) = NormedSpace.exp (X : Matrix n n 𝕜)) :
    ε = coverExpOfIsClosed hH hstar hfin hcov :=
  hcov.eq_of_comp_eq hεc (continuous_coverExpOfIsClosed hH hstar hfin hcov)
    (funext fun X ↦ Subtype.ext <| Units.ext <| by simp [hε]) 0
    (hε₀.trans (coverExpOfIsClosed_zero hH hstar hfin hcov).symm)

variable [IsTopologicalGroup G]

/-- **The Cartan decomposition of a covering group of a closed matrix group.** For a covering
homomorphism `π : G →* H`, the map `(k, X) ↦ k * exp~ X` is a homeomorphism from the product of
`π⁻¹(K_H)` and `𝔭_H` onto `G`. -/
def coverCartanHomeomorphOfIsClosed :
    ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π × H.hermitianLieSubmodule ≃ₜ G :=
  TauCeti.cartanLiftHomeomorph π (H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin)
    (coverExpOfIsClosed hH hstar hfin hcov)
    (subgroupOfCartanHomeomorphOfIsClosed_apply_eq_mul hH hstar hfin)
    (map_coverExpOfIsClosed hH hstar hfin hcov) hcov.continuous
    (continuous_coverExpOfIsClosed hH hstar hfin hcov)

/-- The lifted Cartan decomposition sends `(k, X)` to `k * exp~ X`. -/
@[simp]
theorem coverCartanHomeomorphOfIsClosed_apply
    (p : ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π × H.hermitianLieSubmodule) :
    coverCartanHomeomorphOfIsClosed hH hstar hfin hcov p =
      p.1 * coverExpOfIsClosed hH hstar hfin hcov p.2 :=
  TauCeti.cartanLiftHomeomorph_apply _ _ _ _ p

/-- The `𝔭_H`-coordinate of `g` in the lifted Cartan decomposition is that of `π g`. -/
@[simp]
theorem coverCartanHomeomorphOfIsClosed_symm_apply_snd (g : G) :
    ((coverCartanHomeomorphOfIsClosed hH hstar hfin hcov).symm g).2 =
      ((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin).symm (π g)).2 :=
  TauCeti.cartanLiftHomeomorph_symm_apply_snd _ _ _ _ g

/-- The `π⁻¹(K_H)`-coordinate of `g` in the lifted Cartan decomposition is `g * (exp~ X)⁻¹`, for
`X` the `𝔭_H`-coordinate of `π g`. -/
@[simp]
theorem coe_coverCartanHomeomorphOfIsClosed_symm_apply_fst (g : G) :
    (((coverCartanHomeomorphOfIsClosed hH hstar hfin hcov).symm g).1 : G) =
      g * (coverExpOfIsClosed hH hstar hfin hcov
        ((H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin).symm (π g)).2)⁻¹ :=
  TauCeti.coe_cartanLiftHomeomorph_symm_apply_fst _ _ _ _ g

/-- **The Cartan involution of a covering group of a closed matrix group**: the continuous
involutive automorphism `k * exp~ X ↦ k * (exp~ X)⁻¹`, lifting `h ↦ (hᴴ)⁻¹` and fixing `π⁻¹(K_H)`
pointwise. -/
def coverCartanInvolutionOfIsClosed : G ≃* G :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution π (H.subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin)
    (coverExpOfIsClosed hH hstar hfin hcov)
    (subgroupOfCartanHomeomorphOfIsClosed_apply_eq_mul hH hstar hfin)
    (map_coverExpOfIsClosed hH hstar hfin hcov) hcov.continuous
    (continuous_coverExpOfIsClosed hH hstar hfin hcov) (coverExpOfIsClosed_zero hH hstar hfin hcov)
    (H.restrictStarInv hstar)
    (restrictStarInv_mul_subgroupOfCartanHomeomorphOfIsClosed hH hstar hfin)

/-- The lifted Cartan involution sends `k * exp~ X` to `k * (exp~ X)⁻¹`, for `k` over `K_H`. -/
@[simp]
theorem coverCartanInvolutionOfIsClosed_mul_coverExpOfIsClosed
    (k : ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π) (X : H.hermitianLieSubmodule) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov
        (k * coverExpOfIsClosed hH hstar hfin hcov X) =
      k * (coverExpOfIsClosed hH hstar hfin hcov X)⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_mul_cartanLift _ _ _ _ _ _ _ k X

/-- The lifted Cartan involution sends `exp~ X` to `(exp~ X)⁻¹`. -/
@[simp]
theorem coverCartanInvolutionOfIsClosed_coverExpOfIsClosed (X : H.hermitianLieSubmodule) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov (coverExpOfIsClosed hH hstar hfin hcov X) =
      (coverExpOfIsClosed hH hstar hfin hcov X)⁻¹ :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_cartanLift _ _ _ _ _ _ _ X

/-- The lifted Cartan involution is its own inverse. -/
@[simp]
theorem coverCartanInvolutionOfIsClosed_symm :
    (coverCartanInvolutionOfIsClosed hH hstar hfin hcov).symm =
      coverCartanInvolutionOfIsClosed hH hstar hfin hcov :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_symm _ _ _ _ _ _ _

/-- The lifted Cartan involution lifts `h ↦ (hᴴ)⁻¹`. -/
@[simp]
theorem map_coverCartanInvolutionOfIsClosed (g : G) :
    π (coverCartanInvolutionOfIsClosed hH hstar hfin hcov g) =
      H.restrictStarInv hstar (π g) :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.map_cartanLiftInvolution _ _ _ _ _ _ _ g

/-- The lifted Cartan involution fixes `π⁻¹(K_H)` pointwise, including the kernel of `π`. -/
theorem coverCartanInvolutionOfIsClosed_of_mem_comap {k : G}
    (hk : k ∈ ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov k = k :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_of_mem_comap _ _ _ _ _ _ _ hk

/-- The lifted Cartan involution is continuous. -/
theorem continuous_coverCartanInvolutionOfIsClosed :
    Continuous (coverCartanInvolutionOfIsClosed hH hstar hfin hcov) :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.continuous_cartanLiftInvolution _ _ _ _ _ _ _

/-- The lifted Cartan involution is involutive. -/
@[simp]
theorem coverCartanInvolutionOfIsClosed_coverCartanInvolutionOfIsClosed (g : G) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov
        (coverCartanInvolutionOfIsClosed hH hstar hfin hcov g) = g :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_cartanLiftInvolution _ _ _ _ _ _ _ g

/-- The fixed points of the lifted Cartan involution are exactly `π⁻¹(K_H)`. -/
theorem coverCartanInvolutionOfIsClosed_eq_self_iff (g : G) :
    coverCartanInvolutionOfIsClosed hH hstar hfin hcov g = g ↔
      g ∈ ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.cartanLiftInvolution_eq_self_iff _ _ _ _ _ _ _
    (fun _ hh ↦ mem_unitarySubgroup_subgroupOf_of_restrictStarInv_eq hstar hh) g

/-- **Uniqueness of the lifted Cartan involution.** A continuous map `G → G` lifting
`h ↦ (hᴴ)⁻¹` that fixes `π⁻¹(K_H)` pointwise is `coverCartanInvolutionOfIsClosed`. -/
theorem eq_coverCartanInvolutionOfIsClosed {θ : G → G} (hθc : Continuous θ)
    (hθπ : ∀ g, π (θ g) = H.restrictStarInv hstar (π g))
    (hθK : ∀ k ∈ ((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π, θ k = k) :
    θ = coverCartanInvolutionOfIsClosed hH hstar hfin hcov :=
  haveI := π.discreteTopology_ker_of_isLocalHomeomorph hcov.isLocalHomeomorph
  TauCeti.eq_cartanLiftInvolution _ _ _ _ _ _ _ hθc hθπ hθK

omit [IsTopologicalGroup G] in
include hH hstar hfin hcov in
/-- **The preimage of `K_H` is a maximal compact subgroup** of a covering group `G` of `H`, when
`π` is surjective and the preimage is compact, for instance for a finite cover. -/
theorem maximal_isCompact_comap_unitarySubgroup_subgroupOf_of_isClosed
    (hsurj : Function.Surjective π)
    (hK : IsCompact ((((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π : Subgroup G) : Set G)) :
    Maximal (fun K : Subgroup G ↦ IsCompact (K : Set G))
      (((unitarySubgroup (GL n 𝕜)).subgroupOf H).comap π) :=
  maximal_isCompact_comap hcov.continuous hsurj
    (maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed hH hstar hfin) hK

end Cover

end Subgroup
