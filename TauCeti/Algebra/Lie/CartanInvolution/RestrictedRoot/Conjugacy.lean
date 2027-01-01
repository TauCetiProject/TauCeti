/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.AdjointGroup
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Regular
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Topology.Algebra.Module.Finite

/-!
# Conjugacy of maximal abelian subspaces of `𝔭`

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, with `-1`-eigenspace `𝔭` and fixed
subalgebra `𝔨`, and let `𝔞` be a maximal abelian subspace of `𝔭`. Let `K_θ` be the group of the
elements of the adjoint group `Int(𝔤₀)` that commute with `θ` (`LieEquiv.adjointFixedSubgroup`).
Every element `Y` of `𝔭` is carried into `𝔞` by an element of `K_θ`, so `𝔭` is the union of the
images of `𝔞` under `K_θ`. Consequently any two maximal abelian subspaces of `𝔭` are carried onto
each other by an element of `K_θ`, and they have the same dimension: for a fixed Cartan involution,
`finrank ℝ 𝔞` does not depend on the choice of `𝔞`. This is the independence of the real rank from
`𝔞`; its independence from `θ` is `LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank`, by the
conjugacy of Cartan involutions (`LieEquiv.IsCartanInvolution.exists_mem_adjointGroup_conj_eq`).
Together, the two conjugacy theorems say that the pairs of a Cartan involution `θ` and a maximal
abelian subspace of its `𝔭` form a single orbit of `Int(𝔤₀)`.

The proof is the nearest-point argument on a compact orbit. The group `K_θ` is compact
(`LieEquiv.IsCartanInvolution.isCompact_adjointFixedSubgroup`), and it contains `exp (s ad X)` for
`X ∈ 𝔨` and `s ∈ ℝ`. For `H ∈ 𝔭`, let `u ∈ K_θ` maximize `B_θ(H, u Y)`, where
`B_θ(x, y) = -B(x, θ y)`. Then `s ↦ B_θ(H, exp (s ad X) (u Y))` is maximal at `s = 0`, so
`B([X, u Y], H) = 0` for every `X ∈ 𝔨`. So `u Y` commutes with `H`
(`LieEquiv.IsCartanInvolution.lie_eq_zero_of_killingForm_lie_lie_eq_zero`: taking
`X = [u Y, H] ∈ 𝔨` gives `B(X, X) = 0`, and the Killing form is negative definite on `𝔨`). For `H`
regular in `𝔞`, whose centralizer in `𝔭` is `𝔞`, this puts `u Y` in `𝔞`. If `Y` and `H` commute with
some `Z`, the same argument applies to the stabilizer of `Z` in `K_θ`, because this `X` commutes
with `Z`.

## Main results

* `LieEquiv.IsCartanInvolution.exists_mem_adjointFixedSubgroup_apply_eq_self_and_lie_eq_zero`: for
  `Y, H ∈ 𝔭` commuting with `Z`, some `k ∈ K_θ` fixing `Z` makes `k Y` commute with `H`.
* `LieEquiv.IsCartanInvolution.exists_mem_adjointFixedSubgroup_lie_eq_zero`: for `Y, H ∈ 𝔭`, some
  `k ∈ K_θ` makes `k Y` commute with `H`.
* `LieEquiv.IsMaximalAbelianInP.exists_mem_adjointFixedSubgroup_apply_mem`: every element of `𝔭` is
  carried into a maximal abelian subspace `𝔞` by an element of `K_θ`;
  `LieEquiv.IsMaximalAbelianInP.biUnion_image_eq_cartanP` states this as `𝔭 = ⋃ k(𝔞)`.
* `LieEquiv.IsMaximalAbelianInP.exists_mem_adjointFixedSubgroup_map_eq`: two maximal abelian
  subspaces of `𝔭` are carried onto each other by an element of `K_θ`.
* `LieEquiv.IsMaximalAbelianInP.exists_mem_adjointGroup_conj_eq_and_map_eq`: for two Cartan
  involutions and maximal abelian subspaces of their `𝔭`, an element of `Int(𝔤₀)` carries one pair
  onto the other.
* `LieEquiv.IsMaximalAbelianInP.finrank_eq`: two maximal abelian subspaces of `𝔭` have the same
  dimension.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, Theorem 6.51, whose proof
  is the argument followed here.
* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter V, §6.
* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §9, Theorem 9 and the Lemma after it.
-/

public section

open LieAlgebra Module

namespace LieEquiv.IsCartanInvolution

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L}

/-- **Moving an element of `𝔭` to commute with another, inside a stabilizer.** For a Cartan
involution `θ`, let `Y` and `H` be elements of `𝔭` that both commute with `Z`. Some `k ∈ K_θ` fixing
`Z` makes `k Y` commute with `H`. -/
theorem exists_mem_adjointFixedSubgroup_apply_eq_self_and_lie_eq_zero (hθ : θ.IsCartanInvolution)
    {Y H Z : L} (hY : Y ∈ θ.cartanP) (hH : H ∈ θ.cartanP) (hYZ : ⁅Y, Z⁆ = 0) (hHZ : ⁅H, Z⁆ = 0) :
    ∃ k ∈ θ.adjointFixedSubgroup, k Z = Z ∧ ⁅k Y, H⁆ = 0 := by
  -- `k ↦ B_θ(H, k Y)` is continuous, so it has a maximizer `u` on the compact stabilizer of `Z`.
  let _ : TopologicalSpace L := moduleTopology ℝ L
  have : IsModuleTopology ℝ L := ⟨rfl⟩
  have : T2Space L := TauCeti.t2Space_moduleTopology_of_projective (A := ℝ)
  have happly (x : L) : Continuous fun k : L ≃ₗ⁅ℝ⁆ L ↦ k x :=
    TauCeti.continuous_lieEquiv_apply.comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous fun k : L ≃ₗ⁅ℝ⁆ L ↦ θ.twistedKillingForm H (k Y) :=
    (IsModuleTopology.continuous_of_linearMap (θ.twistedKillingForm H)).comp (happly Y)
  obtain ⟨u, ⟨hu, (huZ : u Z = Z)⟩, hmax⟩ := (hθ.isCompact_adjointFixedSubgroup.inter_right
    (isClosed_eq (happly Z) (continuous_const (y := Z)))).exists_isMaxOn
      ⟨1, one_mem _, one_apply_eq_self Z⟩ hcont.continuousOn
  have huY := apply_mem_cartanP_of_mem_centralizer (adjointFixedSubgroup_le_centralizer hu) hY
  refine ⟨u, hu, huZ, hθ.lie_eq_zero_of_killingForm_lie_lie_eq_zero huY hH ?_⟩
  -- `X = [u Y, H] ∈ 𝔨` commutes with `Z`, so `exp (s ad X)` fixes `Z`.
  set X := ⁅u Y, H⁆
  have hX : X ∈ θ.toLieHom.fixedSubalgebra := lie_mem_fixedSubalgebra_of_mem_cartanP huY hH
  have huYZ : ⁅u Y, Z⁆ = 0 := by
    have h := congrArg u hYZ
    rwa [map_lie, huZ, map_zero] at h
  have hXZ : ⁅X, Z⁆ = 0 := by rw [lie_lie, hHZ, huYZ, lie_zero, lie_zero, sub_zero]
  -- `u` is critical along `exp (s ad X)`: `B_θ(H, [X, u Y]) = B([X, u Y], H)` vanishes.
  have hderiv := (LieDerivation.ad ℝ L X).hasDerivAt_normedExp_smul_apply
    (θ.twistedKillingForm H) (u Y) 0
  have h0 := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun s ↦ ?_) hderiv
  · simp only [zero_smul, LieDerivation.normedExp_zero, refl_apply,
      LieDerivation.ad_apply_apply] at h0
    rwa [hθ.isSymm_twistedKillingForm.eq, twistedKillingForm_apply_of_mem_cartanP_right θ hH] at h0
  · have hs := mul_mem (normedExp_ad_mem_adjointFixedSubgroup (SMulMemClass.smul_mem s hX)) hu
    have hsZ : ((LieDerivation.ad ℝ L (s • X)).normedExp * u) Z = Z := by
      simpa [huZ] using LieDerivation.normedExp_apply_of_apply_eq_zero
        (LieDerivation.ad ℝ L (s • X)) (x := Z) (by simp [hXZ])
    simpa using isMaxOn_iff.mp hmax _ ⟨hs, hsZ⟩

/-- **Moving an element of `𝔭` to commute with another.** For a Cartan involution `θ` and
elements `Y` and `H` of `𝔭`, some `k ∈ K_θ` makes `k Y` commute with `H`. -/
theorem exists_mem_adjointFixedSubgroup_lie_eq_zero (hθ : θ.IsCartanInvolution) {Y H : L}
    (hY : Y ∈ θ.cartanP) (hH : H ∈ θ.cartanP) :
    ∃ k ∈ θ.adjointFixedSubgroup, ⁅k Y, H⁆ = 0 := by
  obtain ⟨k, hk, -, hkY⟩ := hθ.exists_mem_adjointFixedSubgroup_apply_eq_self_and_lie_eq_zero hY hH
    (lie_zero Y) (lie_zero H)
  exact ⟨k, hk, hkY⟩

end LieEquiv.IsCartanInvolution

namespace LieEquiv.IsMaximalAbelianInP

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ θ' : L ≃ₗ⁅ℝ⁆ L} {𝔞 𝔞' : Submodule ℝ L}

section FiniteDimensional

variable [FiniteDimensional ℝ L]

/-- **`𝔭` is the union of the conjugates of `𝔞`.** For a Cartan involution `θ` and a maximal
abelian subspace `𝔞` of `𝔭`, every element `Y` of `𝔭` is carried into `𝔞` by an element of
`K_θ`. -/
theorem exists_mem_adjointFixedSubgroup_apply_mem (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hθ : θ.IsCartanInvolution) {Y : L} (hY : Y ∈ θ.cartanP) :
    ∃ k ∈ θ.adjointFixedSubgroup, k Y ∈ 𝔞 := by
  -- Move `Y` to commute with a regular `H ∈ 𝔞`, whose centralizer in `𝔭` is `𝔞`.
  obtain ⟨H, hH𝔞, hH⟩ := hθ.isReductiveCartanInvolution.exists_ker_ad_inf_cartanP_eq h𝔞
  obtain ⟨k, hk, hkY⟩ :=
    hθ.exists_mem_adjointFixedSubgroup_lie_eq_zero hY (h𝔞.le_cartanP hH𝔞)
  refine ⟨k, hk, hH ▸ Submodule.mem_inf.mpr
    ⟨?_, apply_mem_cartanP_of_mem_centralizer (adjointFixedSubgroup_le_centralizer hk) hY⟩⟩
  rw [LinearMap.mem_ker, ad_apply, ← lie_skew, hkY, neg_zero]

/-- **`𝔭 = ⋃ k(𝔞)`**, the union over `k ∈ K_θ`, for a Cartan involution `θ` and a maximal abelian
subspace `𝔞` of `𝔭`. -/
theorem biUnion_image_eq_cartanP (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution) :
    ⋃ k ∈ θ.adjointFixedSubgroup, k '' (𝔞 : Set L) = θ.cartanP := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun k hk ↦ ?_) fun Y hY ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact apply_mem_cartanP_of_mem_centralizer (adjointFixedSubgroup_le_centralizer hk)
      (h𝔞.le_cartanP hx)
  · obtain ⟨k, hk, hkY⟩ := h𝔞.exists_mem_adjointFixedSubgroup_apply_mem hθ hY
    exact Set.mem_iUnion₂.mpr ⟨k⁻¹, inv_mem hk, k Y, hkY, by simp⟩

/-- **Conjugacy of maximal abelian subspaces of `𝔭`.** For a Cartan involution `θ`, any two
maximal abelian subspaces `𝔞` and `𝔞'` of `𝔭` are carried onto each other by an element of
`K_θ`. -/
theorem exists_mem_adjointFixedSubgroup_map_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hθ : θ.IsCartanInvolution) (h𝔞' : θ.IsMaximalAbelianInP 𝔞') :
    ∃ k ∈ θ.adjointFixedSubgroup, 𝔞.map (k.toLinearEquiv : L →ₗ[ℝ] L) = 𝔞' := by
  -- An automorphism moving a regular element of `𝔞` into `𝔞'` carries `𝔞` onto `𝔞'`.
  obtain ⟨H, hH𝔞, hH⟩ := hθ.isReductiveCartanInvolution.exists_ker_ad_inf_cartanP_eq h𝔞
  obtain ⟨k, hk, hkH⟩ :=
    h𝔞'.exists_mem_adjointFixedSubgroup_apply_mem hθ (h𝔞.le_cartanP hH𝔞)
  exact ⟨k, hk, h𝔞.map_eq_of_apply_mem hH.le k
    (by rwa [conj_eq_of_mem_centralizer (adjointFixedSubgroup_le_centralizer hk)]) hkH⟩

/-- **Conjugacy of Cartan involutions with a maximal abelian subspace.** Let `𝔞` and `𝔞'` be maximal
abelian subspaces of the `-1`-eigenspaces of Cartan involutions `θ` and `θ'`. Some element `φ` of
the adjoint group carries `θ` to `θ'` and `𝔞` onto `𝔞'`. -/
theorem exists_mem_adjointGroup_conj_eq_and_map_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞)
    (hθ : θ.IsCartanInvolution) (h𝔞' : θ'.IsMaximalAbelianInP 𝔞') (hθ' : θ'.IsCartanInvolution) :
    ∃ φ ∈ adjointGroup ℝ L, φ.conj θ = θ' ∧ 𝔞.map (φ.toLinearEquiv : L →ₗ[ℝ] L) = 𝔞' := by
  obtain ⟨φ, hφ, rfl⟩ := hθ.exists_mem_adjointGroup_conj_eq hθ'
  obtain ⟨k, hk, hk𝔞⟩ := (h𝔞.map φ).exists_mem_adjointFixedSubgroup_map_eq hθ' h𝔞'
  refine ⟨k * φ, mul_mem (adjointFixedSubgroup_le hk) hφ, ?_, ?_⟩
  · rw [mul_conj, conj_eq_of_mem_centralizer (adjointFixedSubgroup_le_centralizer hk)]
  · have h : ((k * φ).toLinearEquiv : L →ₗ[ℝ] L) =
        (k.toLinearEquiv : L →ₗ[ℝ] L) ∘ₗ (φ.toLinearEquiv : L →ₗ[ℝ] L) :=
      LinearMap.ext fun x ↦ by simp
    rw [h, Submodule.map_comp, hk𝔞]

end FiniteDimensional

/-- **Maximal abelian subspaces of `𝔭` have the same dimension.** For a Cartan involution `θ`,
any two maximal abelian subspaces of `𝔭` have the same dimension. -/
theorem finrank_eq (h𝔞 : θ.IsMaximalAbelianInP 𝔞) (hθ : θ.IsCartanInvolution)
    (h𝔞' : θ.IsMaximalAbelianInP 𝔞') : Module.finrank ℝ 𝔞 = Module.finrank ℝ 𝔞' := by
  have := hθ.finiteDimensional
  obtain ⟨k, -, hk⟩ := h𝔞.exists_mem_adjointFixedSubgroup_map_eq hθ h𝔞'
  rw [← hk, LinearEquiv.finrank_map_eq]

end LieEquiv.IsMaximalAbelianInP
