/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.Center
public import TauCeti.Geometry.Convex.Cone.ClosedChamber

/-!
# Lines in the closed chambers of a root-plane decomposition

Let `L = t + E₁ + ⋯ + E_r` be a root-plane decomposition
(`TauCeti.IsRootPlaneDecomposition B t α E J`) of a real Lie algebra, with nonzero planes, and let
`X ∈ t` be an element at which no root vanishes. Its closed chamber
`C_X = {p ∈ t | α_i(p) α_i(X) ≥ 0 for every i}` (`TauCeti.closedChamber α X`) is the closed Weyl
chamber containing `X`. This file determines the lines through `0` that it contains.

* **The lines in the chamber are the central directions.** The lineality space of `C_X`, the
  largest subspace it contains, is the common kernel of the roots
  (`TauCeti.lineal_closedChamber`), which is the part `𝔷 ∩ t` of the centre in `t`
  (`TauCeti.IsRootPlaneDecomposition.dualCoannihilator_span_range`). So `C_X` is pointed exactly
  when `L` has trivial centre (`TauCeti.IsRootPlaneDecomposition.salient_closedChamber_iff`): for a
  compact Lie algebra with nonzero centre, such as `𝔲(n)`, a chamber taken in all of `t` contains
  the whole central line through each of its points.
* **The chamber of the semisimple part is pointed.** For a reflexive invariant form with
  anisotropic diagonal, the roots restricted to the semisimple part `t_ss = t ∩ [L, L]` span its
  dual (`TauCeti.IsRootPlaneDecomposition.span_range_domRestrict_eq_top`), so the closed chamber
  of the restricted roots contains no line
  (`TauCeti.IsRootPlaneDecomposition.salient_closedChamber_domRestrict`).

The centre is therefore carried as an unrestricted Euclidean factor beside the pointed chamber of
`t_ss`: the closed chamber is the product of the two
(`TauCeti.closedChamberProdHomeomorph`).

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, § 2 (Weyl chambers).
-/

public section

open Module (Dual)
open LieAlgebra

namespace TauCeti.IsRootPlaneDecomposition

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] {B : LinearMap.BilinForm ℝ L}
  {t : Submodule ℝ L} {α : ι → Dual ℝ t} {E : ι → Submodule ℝ L} {J : ∀ i, Module.End ℝ (E i)}

/-- **The lines in a closed Weyl chamber are the central directions.** In a root-plane
decomposition with nonzero planes, the lineality space of the closed chamber of an element `X ∈ t`
at which no root vanishes, the largest subspace the chamber contains, is the part of the centre in
`t`. -/
theorem lineal_closedChamber [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hE : ∀ i, E i ≠ ⊥) {X : t} (hX : ∀ i, α i X ≠ 0) :
    (closedChamber α X).lineal = (center ℝ L).toSubmodule.comap t.subtype := by
  rw [TauCeti.lineal_closedChamber hX, hD.dualCoannihilator_span_range hE]

/-- **A closed Weyl chamber is pointed exactly when the centre is trivial.** In a root-plane
decomposition with nonzero planes, the closed chamber of an element `X ∈ t` at which no root
vanishes contains no line through `0` exactly when `L` has trivial centre. -/
theorem salient_closedChamber_iff [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hE : ∀ i, E i ≠ ⊥) {X : t} (hX : ∀ i, α i X ≠ 0) :
    (closedChamber α X : ConvexCone ℝ t).Salient ↔ center ℝ L = ⊥ := by
  rw [TauCeti.salient_closedChamber_iff hX, hD.dualCoannihilator_span_range hE]
  -- The centre lies in `t`, so it is trivial exactly when its part in `t` is.
  have hle := hD.center_le fun i h0 ↦ hX i (by rw [h0, LinearMap.zero_apply])
  refine ⟨fun h ↦ (LieSubmodule.eq_bot_iff _).mpr fun z hz ↦ ?_, fun h ↦ ?_⟩
  · have hz' : (⟨z, hle hz⟩ : t) ∈ (center ℝ L).toSubmodule.comap t.subtype :=
      Submodule.mem_comap.mpr hz
    rw [h, Submodule.mem_bot] at hz'
    exact congrArg Subtype.val hz'
  · rw [h, LieSubmodule.bot_toSubmodule, Submodule.comap_bot, Submodule.ker_subtype]

/-- **The closed chamber of the semisimple part is pointed.** For a reflexive invariant form with
anisotropic diagonal on a finite-dimensional real Lie algebra and a root-plane decomposition, the
closed chamber of the roots restricted to the semisimple part `t ∩ [L, L]` of `t`, at an element
`X` of it where no root vanishes, contains no line through `0`. -/
theorem salient_closedChamber_domRestrict [Finite ι] [FiniteDimensional ℝ L]
    (hD : IsRootPlaneDecomposition B t α E J) (hrefl : B.IsRefl)
    (hani : B.toQuadraticMap.Anisotropic) (hinv : B.lieInvariant L)
    {X : (derivedSeries ℝ L 1).toSubmodule.comap t.subtype} (hX : ∀ i, α i X ≠ 0) :
    (closedChamber (fun i ↦ (α i).domRestrict ((derivedSeries ℝ L 1).toSubmodule.comap t.subtype))
      X : ConvexCone ℝ ((derivedSeries ℝ L 1).toSubmodule.comap t.subtype)).Salient :=
  (TauCeti.salient_closedChamber_iff_span_eq_top
    (α := fun i ↦ (α i).domRestrict ((derivedSeries ℝ L 1).toSubmodule.comap t.subtype)) hX).mpr
    (hD.span_range_domRestrict_eq_top hrefl hani hinv)

end TauCeti.IsRootPlaneDecomposition
