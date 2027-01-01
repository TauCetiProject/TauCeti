/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.Geometry.Lie.RealReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.InverseAdjoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion.InverseTranspose
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.PointTopology.RealComponents

/-!
# The real points of a group with a Cartan involution are real reductive

Let `G = Spec H` be an affine group of finite type over `ℝ`, and let `θ` be an automorphism of `G`.
There are two notions of Cartan involution. The algebraic one, `TauCeti.IsCartanInvolution θ`, asks
that `θ` is an involution with compact twisted real points. The one of Lie theory,
`TauCeti.Lie.CartanInvolution`, is for the Lie group `G(ℝ)`. It asks for an isomorphism, up to a
finite central kernel, of `G(ℝ)` with a closed self-adjoint matrix group such that the involution
is inverse transpose on matrices.

If `G` is connected and `θ` is a Cartan involution in the algebraic sense, then `θ` is a Cartan
involution of the Lie group `G(ℝ)`, for every Lie group structure on this topological group. So
`G(ℝ)` is a real reductive group, and the group `G(ℝ)^θ` is a maximal compact subgroup. The proof
uses that `θ` is inverse transpose in suitable matrix coordinates on `G`
(`TauCeti.isCartanInvolution_iff_exists_closedImmersion`).

The group `G(ℝ)` need not be connected, and `G(ℝ)^θ` meets all its components. The condition that
`G` is connected cannot be dropped from the statements that `θ` is a Cartan involution of `G(ℝ)` and
that `G(ℝ)^θ` is a maximal compact subgroup. For the involution `θ(t, s) = (s * t⁻¹, s)` of
`𝔾ₘ × μ₂`, which has compact twisted real points, the group `G(ℝ)^θ = {(±1, 1)}` is not maximal
among the compact subgroups of `G(ℝ)`, as it is contained in `{±1} × {±1}`.

## Main results

* `TauCeti.GeneralLinear.ClosedImmersion.exists_finiteCartanMatrixModel`: matrix coordinates in
  which `θ` is inverse transpose give a matrix model of `G(ℝ)` with Cartan automorphism `θ`.
* `TauCeti.IsCartanInvolution.maximal_isCompact_fixedSubgroup`: `G(ℝ)^θ` is a maximal compact
  subgroup of `G(ℝ)`.
* `TauCeti.IsCartanInvolution.exists_lieCartanInvolution`: an algebraic Cartan involution is a
  Cartan involution of the Lie group `G(ℝ)`.
* `TauCeti.IsCartanInvolution.isRealReductive`: `G(ℝ)` is a real reductive Lie group.

## References

* J. S. Milne, *Introduction to Shimura varieties*, notes, version of 16 September 2017, §1,
  definition (9) and Theorem 1.16, p. 15.
* A. Borel, J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. 48 (1973), §1.
-/

public section

open CategoryTheory Matrix WithConv
open scoped ContDiff MatrixGroups

namespace TauCeti

universe v

variable {H : CommHopfAlgCat.{v} ℝ} {θ : H ≅ H}

/-- **Matrix models from matrix coordinates.** If `θ` is inverse transpose in some matrix
coordinates on `G`, then `G(ℝ)` has a matrix model whose Cartan automorphism is `θ`. Here `G` need
not be connected. -/
theorem GeneralLinear.ClosedImmersion.exists_finiteCartanMatrixModel (e : ClosedImmersion ℝ H)
    (he : ∀ x, e.coord ((inverseTransposeCoordinateIso ℝ e.dim).hom.hom x) =
      θ.hom.hom (e.coord x)) :
    ∃ M : FiniteCartanMatrixModel (WithConv (H →ₐ[ℝ] ℝ)),
      ∀ x, M.cartanInvolution x = BialgHom.mapDomain θ.hom.hom x := by
  have := e.finiteType
  have hemb := e.isClosedEmbedding_onPoints ℝ
  have hθ (x : WithConv (H →ₐ[ℝ] ℝ)) :
      e.onPoints ℝ (BialgHom.mapDomain θ.hom.hom x) = (star (e.onPoints ℝ x))⁻¹ := by
    rw [e.onPoints_mapDomain_eq_inverseTranspose he,
      GeneralLinearGroup.inverseTranspose_eq_star_inv, star_inv]
  let f : WithConv (H →ₐ[ℝ] ℝ) →ₜ* GL (Fin e.dim) ℝ := ⟨e.onPoints ℝ, hemb.continuous⟩
  let E : WithConv (H →ₐ[ℝ] ℝ) ≃ₜ* (e.onPoints ℝ).range :=
    f.equivRangeOfIsEmbedding hemb.isEmbedding
  have hstar : ∀ g ∈ (e.onPoints ℝ).range, star g ∈ (e.onPoints ℝ).range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨BialgHom.mapDomain θ.hom.hom x⁻¹, by rw [hθ, map_inv, star_inv, inv_inv]⟩
  have hfin : Finite (ConnectedComponents (e.onPoints ℝ).range) :=
    E.continuous.finite_connectedComponents_of_surjective E.surjective
  let M : FiniteCartanMatrixModel (WithConv (H →ₐ[ℝ] ℝ)) :=
    .ofContinuousMulEquiv E hemb.isClosed_range hstar hfin
  -- The matrix group of the model `M` is the range of `e.onPoints ℝ`, and its projection `M.π` is
  -- `E`, by definition. The group occurs in the type of `M.π`, so the equation for `M.π` below is
  -- applied to `E` up to this unfolding and not rewritten with.
  refine ⟨M, fun x ↦ E.injective ((M.map_cartanInvolution x).trans (Subtype.ext ?_))⟩
  have hE (y : WithConv (H →ₐ[ℝ] ℝ)) : (E y : GL (Fin e.dim) ℝ) = e.onPoints ℝ y :=
    congrArg Subtype.val (f.equivRangeOfIsEmbedding_apply hemb.isEmbedding y)
  refine (Subgroup.coe_restrictStarInv_apply _ _).trans (Eq.trans ?_ (hE _).symm)
  rw [hθ]
  exact congrArg (fun g ↦ (star g)⁻¹) (hE x)

variable [Algebra.FiniteType ℝ H] [ConnectedSpace (PrimeSpectrum H)]

/-- A Cartan involution `θ` of a connected group `G` is the Cartan automorphism of a matrix model of
`G(ℝ)`. -/
theorem IsCartanInvolution.exists_finiteCartanMatrixModel (hθ : IsCartanInvolution θ) :
    ∃ M : FiniteCartanMatrixModel (WithConv (H →ₐ[ℝ] ℝ)),
      ∀ x, M.cartanInvolution x = BialgHom.mapDomain θ.hom.hom x := by
  obtain ⟨e, he⟩ := isCartanInvolution_iff_exists_closedImmersion.1 hθ
  exact e.exists_finiteCartanMatrixModel he

/-- **The real points fixed by a Cartan involution form a maximal compact subgroup** of `G(ℝ)`, for
a connected affine group `G` of finite type over `ℝ`. -/
theorem IsCartanInvolution.maximal_isCompact_fixedSubgroup (hθ : IsCartanInvolution θ) :
    Maximal (fun K : Subgroup (WithConv (H →ₐ[ℝ] ℝ)) ↦ IsCompact (K : Set (WithConv (H →ₐ[ℝ] ℝ))))
      (fixedSubgroup (BialgHom.mapDomain (A := ℝ) θ.hom.hom)) := by
  obtain ⟨M, hM⟩ := hθ.exists_finiteCartanMatrixModel
  convert M.maximal_isCompact_compactSubgroup using 1
  ext x
  rw [mem_fixedSubgroup, ← hM, FiniteCartanMatrixModel.cartanInvolution_eq_self_iff]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E M) [ChartedSpace M (WithConv (H →ₐ[ℝ] ℝ))]
  [LieGroup I ∞ (WithConv (H →ₐ[ℝ] ℝ))]

/-- **An algebraic Cartan involution is a Cartan involution of the Lie group of real points**, for
every Lie group structure on the topological group `G(ℝ)`. -/
theorem IsCartanInvolution.exists_lieCartanInvolution (hθ : IsCartanInvolution θ) :
    ∃ D : Lie.CartanInvolution I (WithConv (H →ₐ[ℝ] ℝ)),
      ∀ x, D.θ x = BialgHom.mapDomain θ.hom.hom x := by
  obtain ⟨M, hM⟩ := hθ.exists_finiteCartanMatrixModel
  exact ⟨.ofModel I M, fun x ↦ (Lie.CartanInvolution.ofModel_θ_apply M x).trans (hM x)⟩

/-- **The real points of a connected group with a Cartan involution are a real reductive group.** -/
theorem IsCartanInvolution.isRealReductive (hθ : IsCartanInvolution θ) :
    Lie.IsRealReductive I (WithConv (H →ₐ[ℝ] ℝ)) :=
  let ⟨D, _⟩ := hθ.exists_lieCartanInvolution I
  Lie.isRealReductive_iff_nonempty_cartanInvolution.2 ⟨D⟩

end TauCeti
