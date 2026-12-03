/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Cover
import TauCeti.GroupTheory.Coset.Fiber
public import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Proper

/-!
# Finite central covers of closed transpose-stable matrix groups

A **global matrix-cover model** (`TauCeti.FiniteCartanMatrixModel G`) of a topological group `G`
consists of a closed subgroup `H ≤ GL(N, ℝ)`, stable under the transpose and with finitely many
connected components, and a covering homomorphism `π : G →* H` which is surjective, with finite
kernel contained in the centre of `G`: a finite central covering of `H`.

The Cartan decomposition and Cartan involution of `H` lift to such a `G`
(`Subgroup.coverCartanHomeomorphOfIsClosed`, `Subgroup.coverCartanInvolutionOfIsClosed`). This file
records them on the model:

* `TauCeti.FiniteCartanMatrixModel.cartanInvolution`: the Cartan automorphism `θ` of `G`, the lift
  of `h ↦ (hᵀ)⁻¹` that fixes the whole preimage `K = π⁻¹(H ∩ O(N))` pointwise, kernel included; it
  is continuous and involutive, its fixed points are exactly `K`
  (`TauCeti.FiniteCartanMatrixModel.cartanInvolution_eq_self_iff`), and it is the only continuous
  lift of `h ↦ (hᵀ)⁻¹` fixing `K` pointwise
  (`TauCeti.FiniteCartanMatrixModel.eq_cartanInvolution`);
* `TauCeti.FiniteCartanMatrixModel.coverExp`: the lift `exp~` of the exponential of `𝔭_H` along
  `π`, the only continuous one with `exp~ 0 = 1` (`TauCeti.FiniteCartanMatrixModel.eq_coverExp`),
  so that `exp~ (-X) = (exp~ X)⁻¹` (`TauCeti.FiniteCartanMatrixModel.coverExp_neg`) and
  `exp~ ((s + t) X) = exp~ (s X) * exp~ (t X)`
  (`TauCeti.FiniteCartanMatrixModel.coverExp_add_smul`);
* `TauCeti.FiniteCartanMatrixModel.cartanHomeomorph`: the global Cartan decomposition
  `K × 𝔭_H ≃ₜ G`, `(k, X) ↦ k * exp~ X`, on which the Cartan automorphism is
  `k * exp~ X ↦ k * (exp~ X)⁻¹` (`TauCeti.FiniteCartanMatrixModel.cartanInvolution_mul_coverExp`);
  left multiplication by `K` acts on the first coordinate only
  (`TauCeti.FiniteCartanMatrixModel.cartanHomeomorph_symm_mul`);
* `π` is proper, since its fibres are cosets of the finite kernel
  (`TauCeti.FiniteCartanMatrixModel.isProperMap`), so `K` is compact
  (`TauCeti.FiniteCartanMatrixModel.isCompact_compactSubgroup`), and it is a maximal compact
  subgroup of `G` (`TauCeti.FiniteCartanMatrixModel.maximal_isCompact_compactSubgroup`).

A merely compatible lift of `h ↦ (hᵀ)⁻¹` need not fix the kernel of `π` (on `SL₂(ℝ)`, the double
cover of `SO₀(2, 1)`, the map `g ↦ -(gᵀ)⁻¹` also lifts it but is not a homomorphism), so the model
uses the lift fixing all of `K`. A topological group isomorphic to a closed transpose-stable `H` is
a model of it, with `π` the isomorphism (`TauCeti.FiniteCartanMatrixModel.ofContinuousMulEquiv`);
in particular `H` is its own model, with `π` the identity
(`TauCeti.FiniteCartanMatrixModel.ofSubgroup`), and its `K` is then `O(N) ∩ H`
(`TauCeti.FiniteCartanMatrixModel.map_subtype_compactSubgroup_ofSubgroup`). There, any
factorization `g = k * exp Y` with `k` orthogonal and `Y ∈ 𝔭_H` gives the Cartan coordinates of `g`
(`TauCeti.FiniteCartanMatrixModel.ofSubgroup_cartanHomeomorph_symm_eq`), and the Cartan
automorphism is `h ↦ (hᵀ)⁻¹` itself (`TauCeti.FiniteCartanMatrixModel.ofSubgroup_cartanInvolution`).

## Main definitions

* `TauCeti.FiniteCartanMatrixModel`: a finite central covering of a closed transpose-stable
  subgroup of `GL(N, ℝ)` with finitely many components.
* `TauCeti.FiniteCartanMatrixModel.compactSubgroup`: the preimage `K` of `H ∩ O(N)`.
* `TauCeti.FiniteCartanMatrixModel.coverExp`: the lifted exponential `exp~ : 𝔭_H → G`.
* `TauCeti.FiniteCartanMatrixModel.cartanInvolution`: the Cartan automorphism of `G`.
* `TauCeti.FiniteCartanMatrixModel.cartanHomeomorph`: the Cartan decomposition `K × 𝔭_H ≃ₜ G`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 2 (Theorem 6.31, the Cartan decomposition on the
  group level).
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace TauCeti

/-- **A global matrix-cover model** of a topological group `G`: a closed subgroup
`H ≤ GL(N, ℝ)`, stable under the transpose and with finitely many connected components, and a
surjective covering homomorphism `π : G →* H` with finite kernel contained in the centre of `G`.
-/
structure FiniteCartanMatrixModel (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The size of the matrices. -/
  N : ℕ
  /-- The closed transpose-stable matrix group covered by `G`. -/
  H : Subgroup (GL (Fin N) ℝ)
  isClosed : IsClosed (H : Set (GL (Fin N) ℝ))
  star_mem : ∀ g ∈ H, star g ∈ H
  finite_connectedComponents : Finite (ConnectedComponents H)
  /-- The covering homomorphism. -/
  π : G →* H
  isCoveringMap : IsCoveringMap π
  surjective : Function.Surjective π
  finite_ker : Finite π.ker
  ker_le_center : π.ker ≤ Subgroup.center G

namespace FiniteCartanMatrixModel

variable {G : Type*} [Group G] [TopologicalSpace G] (M : FiniteCartanMatrixModel G)

/-- The compact subgroup `K = π⁻¹(H ∩ O(N))` of `G`. -/
def compactSubgroup : Subgroup G :=
  ((unitarySubgroup (GL (Fin M.N) ℝ)).subgroupOf M.H).comap M.π

/-- `g ∈ K` exactly when `π g` is orthogonal. -/
@[simp]
theorem mem_compactSubgroup_iff {g : G} :
    g ∈ M.compactSubgroup ↔ ((M.π g : GL (Fin M.N) ℝ)) ∈ unitarySubgroup (GL (Fin M.N) ℝ) :=
  Iff.rfl

/-- The covering homomorphism is continuous. -/
theorem continuous_π : Continuous M.π :=
  M.isCoveringMap.continuous

/-- The covering homomorphism of a model is a proper map: its fibres are finite, since the kernel
is (`MonoidHom.finite_fiber`). -/
theorem isProperMap : IsProperMap M.π :=
  have := M.finite_ker
  M.isCoveringMap.isProperMap M.π.finite_fiber

/-- `K = π⁻¹(H ∩ O(N))` is compact. -/
theorem isCompact_compactSubgroup : IsCompact (M.compactSubgroup : Set G) :=
  M.isProperMap.isCompact_preimage
    (Subgroup.maximal_isCompact_unitarySubgroup_subgroupOf_of_isClosed M.isClosed M.star_mem
      M.finite_connectedComponents).prop

/-- **`K` is a maximal compact subgroup** of `G`. -/
theorem maximal_isCompact_compactSubgroup :
    Maximal (fun K : Subgroup G ↦ IsCompact (K : Set G)) M.compactSubgroup :=
  Subgroup.maximal_isCompact_comap_unitarySubgroup_subgroupOf_of_isClosed M.isClosed M.star_mem
    M.finite_connectedComponents M.continuous_π M.surjective M.isCompact_compactSubgroup

/-- The lift `exp~ : 𝔭_H → G` of the exponential `X ↦ exp X` of `𝔭_H` along `π`, normalized by
`exp~ 0 = 1`. -/
def coverExp : M.H.hermitianLieSubmodule → G :=
  Subgroup.coverExpOfIsClosed M.isClosed M.star_mem M.finite_connectedComponents M.isCoveringMap

/-- The lifted exponential is continuous. -/
theorem continuous_coverExp : Continuous M.coverExp :=
  Subgroup.continuous_coverExpOfIsClosed _ _ _ _

/-- The lifted exponential sends `0` to `1`. -/
@[simp]
theorem coverExp_zero : M.coverExp 0 = 1 :=
  Subgroup.coverExpOfIsClosed_zero _ _ _ _

/-- The lifted exponential lies over `exp X`. -/
@[simp]
theorem map_coverExp (X : M.H.hermitianLieSubmodule) :
    M.π (M.coverExp X) =
      M.H.subgroupOfCartanHomeomorphOfIsClosed M.isClosed M.star_mem M.finite_connectedComponents
        (1, X) :=
  Subgroup.map_coverExpOfIsClosed _ _ _ _ X

/-- The lifted exponential lies over `exp X`, as matrices. -/
theorem val_map_coverExp (X : M.H.hermitianLieSubmodule) :
    ((M.π (M.coverExp X) : GL (Fin M.N) ℝ) : Matrix (Fin M.N) (Fin M.N) ℝ) =
      NormedSpace.exp (X : Matrix (Fin M.N) (Fin M.N) ℝ) :=
  Subgroup.val_map_coverExpOfIsClosed _ _ _ _ X

/-- **Uniqueness of the lifted exponential**: a continuous lift `ε` of `X ↦ exp X` along `π` with
`ε 0 = 1` is `coverExp`. -/
theorem eq_coverExp {ε : M.H.hermitianLieSubmodule → G} (hεc : Continuous ε) (hε₀ : ε 0 = 1)
    (hε : ∀ X, ((M.π (ε X) : GL (Fin M.N) ℝ) : Matrix (Fin M.N) (Fin M.N) ℝ) =
      NormedSpace.exp (X : Matrix (Fin M.N) (Fin M.N) ℝ)) :
    ε = M.coverExp :=
  Subgroup.eq_coverExpOfIsClosed _ _ _ _ hεc hε₀ hε

/-- **The lifted exponential is a one-parameter subgroup on each line**:
`exp~ ((s + t) X) = exp~ (s X) * exp~ (t X)`. -/
theorem coverExp_add_smul [ContinuousMul G] (s t : ℝ) (X : M.H.hermitianLieSubmodule) :
    M.coverExp ((s + t) • X) = M.coverExp (s • X) * M.coverExp (t • X) := by
  -- for `s + t ≠ 0`, `Y ↦ exp~ (a Y) * exp~ (b Y)` with `a + b = 1` is another continuous lift of
  -- the exponential with value `1` at `0`
  have hc (c : ℝ) : Continuous fun Y : M.H.hermitianLieSubmodule ↦ M.coverExp (c • Y) :=
    M.continuous_coverExp.comp (continuous_const_smul _)
  have key {s t : ℝ} (hst : s + t ≠ 0) :
      M.coverExp ((s + t) • X) = M.coverExp (s • X) * M.coverExp (t • X) := by
    have h := M.eq_coverExp
      (ε := fun Y ↦ M.coverExp ((s / (s + t)) • Y) * M.coverExp ((t / (s + t)) • Y))
      ((hc _).mul (hc _)) (by simp) fun Y ↦ by
        rw [map_mul, Subgroup.coe_mul, Units.val_mul, val_map_coverExp, val_map_coverExp,
          SetLike.val_smul, SetLike.val_smul,
          ← Matrix.exp_add_of_commute _ _ ((Commute.refl _).smul_left _ |>.smul_right _),
          ← add_smul, ← add_div, div_self hst, one_smul]
    have hX := congrFun h ((s + t) • X)
    simp only [smul_smul, div_mul_cancel₀ _ hst] at hX
    exact hX.symm
  rcases eq_or_ne (s + t) 0 with hst | hst
  · -- `t = -s`: cancel `exp~ (s X)` in `exp~ (s X) = exp~ (2 s X) * exp~ (-s X)`, where
    -- `exp~ (2 s X) = exp~ (s X) * exp~ (s X)`
    obtain rfl := eq_neg_of_add_eq_zero_right hst
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    have h₁ : M.coverExp (s • X) = M.coverExp ((2 * s) • X) * M.coverExp ((-s) • X) := by
      have h := key (s := 2 * s) (t := -s) (by rwa [two_mul, add_neg_cancel_right])
      rwa [two_mul, add_neg_cancel_right, ← two_mul] at h
    have h₂ : M.coverExp ((2 * s) • X) = M.coverExp (s • X) * M.coverExp (s • X) := by
      rw [two_mul]
      exact key (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hs)
    rw [h₂, mul_assoc] at h₁
    rw [add_neg_cancel, zero_smul, coverExp_zero]
    exact (mul_eq_left.1 h₁.symm).symm
  · exact key hst

variable [IsTopologicalGroup G]

/-- **The Cartan decomposition of a model**: `(k, X) ↦ k * exp~ X` is a homeomorphism from
`K × 𝔭_H` onto `G`, where `exp~` is the lift of the exponential of `𝔭_H` through `π`. -/
def cartanHomeomorph : M.compactSubgroup × M.H.hermitianLieSubmodule ≃ₜ G :=
  Subgroup.coverCartanHomeomorphOfIsClosed M.isClosed M.star_mem M.finite_connectedComponents
    M.isCoveringMap

/-- The Cartan decomposition sends `(k, X)` to `k * exp~ X`. -/
@[simp]
theorem cartanHomeomorph_apply (p : M.compactSubgroup × M.H.hermitianLieSubmodule) :
    M.cartanHomeomorph p = p.1 * M.coverExp p.2 :=
  Subgroup.coverCartanHomeomorphOfIsClosed_apply _ _ _ _ p

/-- The `𝔭_H`-coordinate of `g` in the Cartan decomposition is that of `π g`. -/
@[simp]
theorem cartanHomeomorph_symm_apply_snd (g : G) :
    (M.cartanHomeomorph.symm g).2 =
      ((M.H.subgroupOfCartanHomeomorphOfIsClosed M.isClosed M.star_mem
        M.finite_connectedComponents).symm (M.π g)).2 :=
  Subgroup.coverCartanHomeomorphOfIsClosed_symm_apply_snd _ _ _ _ g

/-- The `K`-coordinate of `g` in the Cartan decomposition is `g * (exp~ X)⁻¹`, for `X` the
`𝔭_H`-coordinate of `π g`. -/
@[simp]
theorem coe_cartanHomeomorph_symm_apply_fst (g : G) :
    ((M.cartanHomeomorph.symm g).1 : G) =
      g * (M.coverExp ((M.H.subgroupOfCartanHomeomorphOfIsClosed M.isClosed M.star_mem
        M.finite_connectedComponents).symm (M.π g)).2)⁻¹ :=
  Subgroup.coe_coverCartanHomeomorphOfIsClosed_symm_apply_fst _ _ _ _ g

/-- The lifted exponential sends `-X` to the inverse of `exp~ X`. -/
@[simp]
theorem coverExp_neg (X : M.H.hermitianLieSubmodule) : M.coverExp (-X) = (M.coverExp X)⁻¹ := by
  -- `X ↦ (exp~ (-X))⁻¹` is another continuous lift of the exponential with value `1` at `0`
  have h := M.eq_coverExp (ε := fun X ↦ (M.coverExp (-X))⁻¹)
    (M.continuous_coverExp.comp continuous_neg).inv (by simp) fun X ↦ by
      rw [map_inv, Subgroup.coe_inv, Matrix.coe_units_inv, val_map_coverExp, NegMemClass.coe_neg,
        ← Matrix.exp_neg, neg_neg]
  have hX : (M.coverExp (-X))⁻¹ = M.coverExp X := congrFun h X
  rw [← hX, inv_inv]

/-- The Cartan coordinates of `k ∈ K` are `(k, 0)`. -/
@[simp]
theorem cartanHomeomorph_symm_coe (k : M.compactSubgroup) :
    M.cartanHomeomorph.symm k = (k, 0) := by
  rw [Homeomorph.symm_apply_eq, cartanHomeomorph_apply, coverExp_zero, mul_one]

/-- The Cartan coordinates of `exp~ X` are `(1, X)`. -/
@[simp]
theorem cartanHomeomorph_symm_coverExp (X : M.H.hermitianLieSubmodule) :
    M.cartanHomeomorph.symm (M.coverExp X) = (1, X) := by
  rw [Homeomorph.symm_apply_eq, cartanHomeomorph_apply, OneMemClass.coe_one, one_mul]

/-- Left multiplication by `k ∈ K` multiplies the `K`-coordinate in the Cartan decomposition by `k`
and keeps the `𝔭_H`-coordinate. -/
@[simp]
theorem cartanHomeomorph_symm_mul (k : M.compactSubgroup) (g : G) :
    M.cartanHomeomorph.symm (k * g) =
      (k * (M.cartanHomeomorph.symm g).1, (M.cartanHomeomorph.symm g).2) := by
  rw [Homeomorph.symm_apply_eq, cartanHomeomorph_apply, Subgroup.coe_mul, mul_assoc,
    ← cartanHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- **The Cartan automorphism of a model**: the continuous involutive automorphism of `G` lifting
`h ↦ (hᵀ)⁻¹` and fixing `K` pointwise. -/
def cartanInvolution : G ≃* G :=
  Subgroup.coverCartanInvolutionOfIsClosed M.isClosed M.star_mem M.finite_connectedComponents
    M.isCoveringMap

/-- The Cartan automorphism lifts `h ↦ (hᵀ)⁻¹`. -/
@[simp]
theorem map_cartanInvolution (g : G) :
    M.π (M.cartanInvolution g) = M.H.restrictStarInv M.star_mem (M.π g) :=
  Subgroup.map_coverCartanInvolutionOfIsClosed _ _ _ _ g

/-- The Cartan automorphism fixes `K` pointwise, including the kernel of `π`. -/
theorem cartanInvolution_of_mem {k : G} (hk : k ∈ M.compactSubgroup) :
    M.cartanInvolution k = k :=
  Subgroup.coverCartanInvolutionOfIsClosed_of_mem_comap _ _ _ _ hk

/-- The fixed points of the Cartan automorphism are exactly `K`. -/
theorem cartanInvolution_eq_self_iff (g : G) :
    M.cartanInvolution g = g ↔ g ∈ M.compactSubgroup :=
  Subgroup.coverCartanInvolutionOfIsClosed_eq_self_iff _ _ _ _ g

/-- The Cartan automorphism is involutive. -/
@[simp]
theorem cartanInvolution_cartanInvolution (g : G) :
    M.cartanInvolution (M.cartanInvolution g) = g :=
  Subgroup.coverCartanInvolutionOfIsClosed_coverCartanInvolutionOfIsClosed _ _ _ _ g

/-- The Cartan automorphism is its own inverse. -/
@[simp]
theorem cartanInvolution_symm : M.cartanInvolution.symm = M.cartanInvolution :=
  Subgroup.coverCartanInvolutionOfIsClosed_symm _ _ _ _

/-- The Cartan automorphism is continuous. -/
theorem continuous_cartanInvolution : Continuous M.cartanInvolution :=
  Subgroup.continuous_coverCartanInvolutionOfIsClosed _ _ _ _

/-- The Cartan automorphism sends `k * exp~ X` to `k * (exp~ X)⁻¹`, for `k ∈ K`. -/
@[simp]
theorem cartanInvolution_mul_coverExp (k : M.compactSubgroup) (X : M.H.hermitianLieSubmodule) :
    M.cartanInvolution (k * M.coverExp X) = k * (M.coverExp X)⁻¹ :=
  Subgroup.coverCartanInvolutionOfIsClosed_mul_coverExpOfIsClosed _ _ _ _ k X

/-- The Cartan automorphism sends `exp~ X` to `(exp~ X)⁻¹`. -/
@[simp]
theorem cartanInvolution_coverExp (X : M.H.hermitianLieSubmodule) :
    M.cartanInvolution (M.coverExp X) = (M.coverExp X)⁻¹ :=
  Subgroup.coverCartanInvolutionOfIsClosed_coverExpOfIsClosed _ _ _ _ X

/-- **Uniqueness of the Cartan automorphism**: a continuous map `G → G` lifting `h ↦ (hᵀ)⁻¹` and
fixing `K` pointwise is `cartanInvolution`. -/
theorem eq_cartanInvolution {θ : G → G} (hθc : Continuous θ)
    (hθπ : ∀ g, M.π (θ g) = M.H.restrictStarInv M.star_mem (M.π g))
    (hθK : ∀ k ∈ M.compactSubgroup, θ k = k) :
    θ = M.cartanInvolution :=
  Subgroup.eq_coverCartanInvolutionOfIsClosed _ _ _ _ hθc hθπ hθK

end FiniteCartanMatrixModel

/-- **A topological group isomorphic to a closed transpose-stable matrix group is a model of it**,
with `π` the isomorphism. It is exposed and reducible so that the dependent field `N` reduces, also
for instance search and coercions on models built from it, and so that `ofContinuousMulEquiv_H`
can be stated. -/
@[expose, reducible, simps]
def FiniteCartanMatrixModel.ofContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    {N : ℕ} {H : Subgroup (GL (Fin N) ℝ)} (e : G ≃ₜ* H)
    (hH : IsClosed (H : Set (GL (Fin N) ℝ))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) : FiniteCartanMatrixModel G where
  N := N
  H := H
  isClosed := hH
  star_mem := hstar
  finite_connectedComponents := hfin
  π := e.toMulEquiv.toMonoidHom
  isCoveringMap := e.toHomeomorph.isCoveringMap
  surjective := e.surjective
  finite_ker := by
    rw [MonoidHom.ker_eq_bot_iff _ |>.mpr e.injective]
    infer_instance
  ker_le_center := by
    rw [MonoidHom.ker_eq_bot_iff _ |>.mpr e.injective]
    exact bot_le

/-- **A closed transpose-stable matrix group is its own model**, with `π` the identity. The body
is exposed so that the dependent field `N` reduces, which lets `ofSubgroup_H` be stated. -/
@[expose, simps!]
def FiniteCartanMatrixModel.ofSubgroup {N : ℕ} (H : Subgroup (GL (Fin N) ℝ))
    (hH : IsClosed (H : Set (GL (Fin N) ℝ))) (hstar : ∀ g ∈ H, star g ∈ H)
    (hfin : Finite (ConnectedComponents H)) : FiniteCartanMatrixModel H :=
  ofContinuousMulEquiv (.refl H) hH hstar hfin

/-- In the ambient general linear group, the compact subgroup `K` of the model `ofSubgroup H`
is `O(N) ∩ H`. -/
theorem FiniteCartanMatrixModel.map_subtype_compactSubgroup_ofSubgroup {N : ℕ}
    (H : Subgroup (GL (Fin N) ℝ)) (hH : IsClosed (H : Set (GL (Fin N) ℝ)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    (ofSubgroup H hH hstar hfin).compactSubgroup.map H.subtype =
      unitarySubgroup (GL (Fin N) ℝ) ⊓ H := by
  rw [← Subgroup.subgroupOf_map_subtype]
  refine congrArg (Subgroup.map H.subtype) (Subgroup.ext fun g ↦ ?_)
  rw [mem_compactSubgroup_iff, Subgroup.mem_subgroupOf]
  -- `π` is the identity of `H` and the size field reduces to `N` (`ofSubgroup` is exposed), but
  -- the matrix type depends on that field, so `ofSubgroup_π` cannot be rewritten here: the two
  -- sides agree by unfolding
  exact Iff.rfl

/-- **The Cartan coordinates in the model `ofSubgroup H`.** If `g = k * exp Y` with `k ∈ H`
orthogonal and `Y ∈ 𝔭_H`, then `(k, Y)` are the coordinates of `g` in the Cartan decomposition
`K × 𝔭_H ≃ₜ H`. -/
theorem FiniteCartanMatrixModel.ofSubgroup_cartanHomeomorph_symm_eq {N : ℕ}
    {H : Subgroup (GL (Fin N) ℝ)} (hH : IsClosed (H : Set (GL (Fin N) ℝ)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) {g : H}
    {k : GL (Fin N) ℝ} (hkH : k ∈ H) (hk : k ∈ unitarySubgroup (GL (Fin N) ℝ))
    {Y : Matrix (Fin N) (Fin N) ℝ} (hY : Y ∈ H.hermitianLieSubmodule)
    (hg : ((g : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = k * NormedSpace.exp Y) :
    (ofSubgroup H hH hstar hfin).cartanHomeomorph.symm g =
      (⟨⟨k, hkH⟩, (mem_compactSubgroup_iff _).2 hk⟩, ⟨Y, hY⟩) := by
  -- the covering map is the identity, so the lifted exponential `exp~ Y` is the matrix `exp Y`
  have hexp : ((((ofSubgroup H hH hstar hfin).coverExp ⟨Y, hY⟩ : H) : GL (Fin N) ℝ) :
      Matrix (Fin N) (Fin N) ℝ) = NormedSpace.exp Y :=
    (ofSubgroup H hH hstar hfin).val_map_coverExp ⟨Y, hY⟩
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext (Units.ext ?_)
  rw [hg, cartanHomeomorph_apply, Subgroup.coe_mul, Units.val_mul, hexp]

/-- **The Cartan automorphism of the model `ofSubgroup H`** is `h ↦ (hᵀ)⁻¹` on `H` itself. -/
@[simp]
theorem FiniteCartanMatrixModel.ofSubgroup_cartanInvolution {N : ℕ}
    {H : Subgroup (GL (Fin N) ℝ)} (hH : IsClosed (H : Set (GL (Fin N) ℝ)))
    (hstar : ∀ g ∈ H, star g ∈ H) (hfin : Finite (ConnectedComponents H)) :
    (ofSubgroup H hH hstar hfin).cartanInvolution = H.restrictStarInv hstar :=
  -- the covering map is the identity, so `map_cartanInvolution` is the claim
  MulEquiv.ext fun g ↦ (ofSubgroup H hH hstar hfin).map_cartanInvolution g

end TauCeti
