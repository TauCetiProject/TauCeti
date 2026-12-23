/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Parabolic.Basic
public import TauCeti.Geometry.Lie.Adjoint.Normalizer
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Parabolic.Normalizer

/-!
# The normalizers of the standard parabolic subalgebras

Let `G` be a real Lie group, `θ` a Cartan involution of its Lie algebra `𝔤`, `𝔞` a maximal abelian
subspace of the `-1`-eigenspace of `θ` and `b` a base of the indivisible restricted roots. For a set
`J` of simple roots, `N_G(𝔮_J) = {g ∈ G | Ad_g 𝔮_J = 𝔮_J}` is the normalizer
`TauCeti.Lie.adjointNormalizer` in `G` of the standard parabolic subalgebra `𝔮_J`. Since `𝔮_J` is
self-normalizing, `N_G(𝔮_J)` is a closed subgroup with Lie algebra `𝔮_J`, is its own normalizer, and
determines `J`. It contains the centralizer in `G` of the split component `𝔞_J`.

`G` is not assumed connected, and no hypothesis is made on its centre. In this generality
`N_G(𝔮_J) ⊆ N_G(𝔮_{J'})` implies `J ⊆ J'`, but the converse is not claimed: an element of `G`
outside the identity component may act on the simple roots through a symmetry of the Dynkin
diagram, and then it normalizes `𝔮_∅` but not every `𝔮_J`.

## Main results

* `LieEquiv.IsCartanInvolution.lieSubalgebraOfSubgroup_adjointNormalizer_standardParabolic`: the
  Lie algebra of `N_G(𝔮_J)` is `𝔮_J`.
* `LieEquiv.IsCartanInvolution.normalizer_adjointNormalizer_standardParabolic`: `N_G(𝔮_J)` is
  its own normalizer in `G`.
* `LieEquiv.IsCartanInvolution.adjointNormalizer_standardParabolic_injective`: `J ↦ N_G(𝔮_J)` is
  injective.
* `LieEquiv.IsCartanInvolution.mem_adjointNormalizer_standardParabolic_of_forall_Ad_eq`: `N_G(𝔮_J)`
  contains the centralizer of `𝔞_J` in `G`.

That `N_G(𝔮_J)` is closed is `TauCeti.Lie.isClosed_adjointNormalizer`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open LieAlgebra Module TauCeti.Lie
open scoped ContDiff Manifold

namespace LieEquiv.IsCartanInvolution

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]
  {θ : LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I G}
  {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
  {hθ : θ.IsCartanInvolution} {h𝔞 : θ.IsMaximalAbelianInP 𝔞}
  (b : (hθ.restrictedRootPairing h𝔞).indivisible.Base) (J : Set b.support)

/-- **`N_G(𝔮_J)` contains the centralizer in `G` of the split component `𝔞_J`**, the group whose Lie
algebra is the standard Levi subalgebra `𝔩_J`. In particular it contains the centralizer of `𝔞`. -/
theorem mem_adjointNormalizer_standardParabolic_of_forall_Ad_eq {g : G}
    (hg : ∀ X ∈ splitComponent b J, Ad (I := I) g X = X) :
    g ∈ adjointNormalizer (standardParabolic b J).toSubmodule := by
  obtain ⟨X, hX⟩ := exists_forall_root_apply_nonneg_and_eq_zero_iff b J
  have hgX := hg X (coe_mem_splitComponent_iff.mpr fun j hj ↦ (hX j).2.mpr hj)
  rw [mem_adjointNormalizer_iff_forall_mem,
    toSubmodule_standardParabolic_eq_nonnegEigenspaces (fun j ↦ (hX j).1) fun j ↦ (hX j).2]
  -- `Ad_g` fixes `X`, so it preserves each eigenspace of `ad X`.
  refine End.nonnegEigenspaces_le_iff
    (p := Submodule.comap (Ad (I := I) g).toLinearEquiv.toLinearMap _)
    |>.mpr fun c hc Y hY ↦ End.eigenspace_le_nonnegEigenspaces _ hc ?_
  rw [End.mem_eigenspace_iff, ad_apply] at hY ⊢
  exact (congrArg (⁅·, Ad (I := I) g Y⁆) hgX.symm).trans <|
    ((Ad (I := I) g).map_lie _ _).symm.trans <| (congrArg _ hY).trans (map_smul _ _ _)

/-- **The Lie algebra of `N_G(𝔮_J)` is `𝔮_J`.** -/
theorem lieSubalgebraOfSubgroup_adjointNormalizer_standardParabolic [T2Space G] :
    lieSubalgebraOfSubgroup (I := I)
      (adjointNormalizer (standardParabolic b J).toSubmodule) = standardParabolic b J := by
  simp

/-- **`N_G(𝔮_J)` is its own normalizer in `G`.** -/
@[simp]
theorem normalizer_adjointNormalizer_standardParabolic :
    Subgroup.normalizer (adjointNormalizer (standardParabolic b J).toSubmodule : Set G) =
      adjointNormalizer (standardParabolic b J).toSubmodule :=
  normalizer_adjointNormalizer (normalizer_standardParabolic b J)

variable {b J} in
/-- If `N_G(𝔮_J) ⊆ N_G(𝔮_{J'})` then `J ⊆ J'`. -/
theorem subset_of_adjointNormalizer_standardParabolic_le {J' : Set b.support}
    (h : adjointNormalizer (standardParabolic b J).toSubmodule ≤
      adjointNormalizer (standardParabolic b J').toSubmodule) : J ⊆ J' := by
  have _ : T2Space G := I.t2Space_of_lieGroup ∞
  rw [← standardParabolic_le_standardParabolic_iff,
    ← lieSubalgebraOfSubgroup_adjointNormalizer_standardParabolic b J,
    ← lieSubalgebraOfSubgroup_adjointNormalizer_standardParabolic b J']
  exact lieSubalgebraOfSubgroup_mono h

/-- **`J ↦ N_G(𝔮_J)` is injective.** -/
theorem adjointNormalizer_standardParabolic_injective :
    Function.Injective fun J : Set b.support ↦
      adjointNormalizer (standardParabolic b J).toSubmodule :=
  fun _ _ h ↦ (subset_of_adjointNormalizer_standardParabolic_le h.le).antisymm
    (subset_of_adjointNormalizer_standardParabolic_le h.ge)

end LieEquiv.IsCartanInvolution
