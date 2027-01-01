/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Geometry.Lie.Adjoint.CartanInvolution
public import TauCeti.Geometry.Lie.RealReductive.Basic
import Mathlib.Algebra.Lie.Semisimple.Basic
import TauCeti.Algebra.Lie.CartanInvolution.Isotropy
import TauCeti.Analysis.InnerProductSpace.Spectral.Relative
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra

/-!
# The isotropy representation of `K` on `𝔭`

Let `θ` be a Cartan involution of a real Lie group `G`, with fixed subgroup `K` and
`𝔭 = ker (dθ + 1)`. The adjoint action of `K` preserves `𝔭`; through `dπ_1 : 𝔭 ≃ T_o(G ⧸ K)` it is
the isotropy representation of `K` at the base point of `G ⧸ K`. If the Lie algebra of `G` is
simple, the only `Ad(K)`-stable subspaces of `𝔭` are `0` and `𝔭`; when moreover `𝔭 ≠ 0`
(noncompact type), this says that the isotropy representation is irreducible. An `Ad(K)`-stable
subspace is `ad 𝔨`-stable, because `𝔨` is the Lie algebra of `K`, and
`LieEquiv.IsCartanInvolution.eq_bot_or_eq_cartanP_of_forall_lie_mem` applies to it. No
connectedness of `K` is needed.

By Schur's lemma for invariant forms
(`LinearMap.BilinForm.exists_eq_smul_of_forall_mapsTo`), every `Ad(K)`-invariant symmetric bilinear
form on `𝔭` is then a multiple of the Killing form `B`, which is an `Ad(K)`-invariant inner product
on `𝔭`. Through `𝔭 ≃ T_o(G ⧸ K)`, this says that the `G`-invariant Riemannian metrics on `G ⧸ K`
are the positive multiples of the Killing metric
(`TauCeti.Lie.CartanInvolution.exists_pos_inner_eq_mul_killingMetric_inner`).

## Main results

* `TauCeti.Lie.CartanInvolution.eq_bot_or_eq_cartanP_of_forall_Ad_mem`: for a simple Lie algebra,
  the only `Ad(K)`-stable subspaces of `𝔭` are `0` and `𝔭`.
* `TauCeti.Lie.CartanInvolution.exists_eq_smul_killingForm_restrict`: for a simple Lie algebra,
  every `Ad(K)`-invariant symmetric bilinear form on `𝔭` is a multiple of the Killing form.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter VIII, §5.
-/

public section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie.CartanInvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [LieAlgebra.IsSimple ℝ (LeftInvariantDerivation I G)]

/-- **The `Ad(K)`-stable subspaces of `𝔭` for a simple group.** For a Cartan involution of a real
Lie group with simple Lie algebra, the only subspaces of `𝔭` stable under `Ad k` for every `k` in
the fixed subgroup `K` are `0` and `𝔭`. When `𝔭 ≠ 0` (noncompact type), this is the
irreducibility of the isotropy representation. -/
theorem eq_bot_or_eq_cartanP_of_forall_Ad_mem (D : CartanInvolution I G)
    {V : Submodule ℝ (LeftInvariantDerivation I G)} (hV : V ≤ D.differential.cartanP)
    (hVK : ∀ k ∈ D.fixedSubgroup, ∀ X ∈ V, Ad (I := I) k X ∈ V) :
    V = ⊥ ∨ V = D.differential.cartanP :=
  have := I.t2Space_of_lieGroup (G := G) ∞
  D.isCartanInvolution_differential.eq_bot_or_eq_cartanP_of_forall_lie_mem hV fun _ hZ _ hY ↦
    lie_mem_of_forall_Ad_lieExp_smul_mem fun s ↦
      hVK _ (D.lieExp_mem_fixedSubgroup (D.differential.toLieHom.fixedSubalgebra.smul_mem s hZ)) _
        hY

/-- **The invariant forms of the isotropy representation of a simple group.** For a Cartan
involution of a real Lie group with simple Lie algebra, every symmetric bilinear form on `𝔭`
invariant under `Ad k` for every `k` in the fixed subgroup `K` is a multiple of the Killing form. -/
theorem exists_eq_smul_killingForm_restrict (D : CartanInvolution I G)
    {β : LinearMap.BilinForm ℝ D.differential.cartanP} (hβ : β.IsSymm)
    (hAd : ∀ k (hk : k ∈ D.fixedSubgroup) (X Y : D.differential.cartanP),
      β ⟨Ad (I := I) k X,
          ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv (D.mem_fixedSubgroup.mp hk) X.property⟩
        ⟨Ad (I := I) k Y,
          ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv (D.mem_fixedSubgroup.mp hk) Y.property⟩ =
        β X Y) :
    ∃ c : ℝ, β = c • (killingForm ℝ (LeftInvariantDerivation I G)).restrict
      D.differential.cartanP := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have := finiteDimensional_leftInvariantDerivation (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  set 𝔭 := D.differential.cartanP
  have hθ := D.isCartanInvolution_differential
  have hinj := Submodule.map_injective_of_injective 𝔭.injective_subtype
  -- the isotropy representation `Ad(K)` on `𝔭`
  let T (k : D.fixedSubgroup) : Module.End ℝ 𝔭 :=
    (Ad (I := I) (k : G)).toLinearMap.restrict fun _ hX ↦
      ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv (D.mem_fixedSubgroup.mp k.property) hX
  have hT (k : D.fixedSubgroup) (X : 𝔭) :
      T k X = ⟨Ad (I := I) (k : G) X,
        ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv (D.mem_fixedSubgroup.mp k.property)
          X.property⟩ :=
    (rfl)
  refine LinearMap.BilinForm.exists_eq_smul_of_forall_mapsTo (S := Set.range T)
    ((LinearMap.BilinForm.isSymm_iff.2 (LieModule.traceForm_isSymm ℝ _ _)).restrict 𝔭)
    (fun X hX ↦ hθ.killingForm_restrict_pos le_rfl X hX) hβ ?_ ?_ fun U hU ↦ ?_
  · rintro _ ⟨k, rfl⟩ X Y
    simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, hT,
      LieAlgebra.killingForm_of_equiv_apply]
  · rintro _ ⟨k, rfl⟩ X Y
    rw [hT, hT, hAd k k.property]
  -- an invariant subspace of `𝔭` is `0` or `𝔭`
  have hle : U.map 𝔭.subtype ≤ 𝔭 := Submodule.map_subtype_le 𝔭 U
  rcases D.eq_bot_or_eq_cartanP_of_forall_Ad_mem hle fun k hk _ ⟨X, hXU, hX⟩ ↦
      ⟨T ⟨k, hk⟩ X, hU _ ⟨⟨k, hk⟩, rfl⟩ hXU, by
        rw [← hX, hT, Submodule.subtype_apply, Submodule.subtype_apply]⟩ with h | h
  · exact .inl (hinj (h.trans (Submodule.map_bot _).symm))
  · exact .inr (hinj (h.trans (Submodule.map_subtype_top 𝔭).symm))

end TauCeti.Lie.CartanInvolution
