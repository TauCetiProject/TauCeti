/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Subalgebra
public import TauCeti.Geometry.Lie.RealReductive.Iwasawa.Basic
public import TauCeti.Geometry.Lie.Tangent.LieEquiv

/-!
# The complexified nilpotent part of an Iwasawa decomposition

Let `𝔤 = 𝔨 ⊕ 𝔞 ⊕ 𝔫` be the Iwasawa decomposition of the Lie algebra of a real reductive group `G`.
The Lie algebra acting on a `(𝔤, K)`-module is `ℂ ⊗ Lie G`, where `Lie G` is the tangent space at
the identity, while `𝔫` consists of left-invariant derivations. This file carries `𝔫` to `Lie G` and
complexifies it.

## Main definitions

* `TauCeti.Lie.IwasawaData.𝔫ℂ`: the complexification of `𝔫`, in `ℂ ⊗ Lie G`.

## Main results

* `TauCeti.Lie.IwasawaData.mem_𝔫ℂ_iff`: its elements are those of the extension of scalars of the
  image of `𝔫` in `Lie G`.
* `TauCeti.Lie.IwasawaData.tmul_mem_𝔫ℂ`: it contains `c ⊗ Y` for `c ∈ ℂ` and `Y ∈ 𝔫`.

## References

* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapter 4.
-/

public section

open scoped ContDiff Manifold TensorProduct

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.Lie.IwasawaData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  (D : IwasawaData I G)

/-- The complexification of the Lie algebra `𝔫` of Iwasawa data, as a Lie subalgebra of
`ℂ ⊗ Lie G`, where `Lie G` is the tangent space at the identity. -/
noncomputable def 𝔫ℂ : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
  (D.𝔫.map (leftInvariantDerivationLieEquivGroupLieAlgebra
    BoundarylessManifold.isInteriorPoint).toLieHom).baseChange ℂ

/-- `𝔫ℂ` is the extension of scalars to `ℂ` of the image of `𝔫` in the tangent space at the
identity. -/
theorem 𝔫ℂ_eq_baseChange : D.𝔫ℂ = (D.𝔫.map (leftInvariantDerivationLieEquivGroupLieAlgebra
    BoundarylessManifold.isInteriorPoint).toLieHom).baseChange ℂ := by
  rw [𝔫ℂ]

/-- Membership in `𝔫ℂ` is membership in the extension of scalars of a real subspace, the image of
`𝔫` in the tangent space at the identity. -/
theorem mem_𝔫ℂ_iff {z : ℂ ⊗[ℝ] GroupLieAlgebra I G} :
    z ∈ D.𝔫ℂ ↔ z ∈ (D.𝔫.map (leftInvariantDerivationLieEquivGroupLieAlgebra
      BoundarylessManifold.isInteriorPoint).toLieHom).toSubmodule.baseChange ℂ := by
  rw [𝔫ℂ_eq_baseChange, LieSubalgebra.mem_baseChange_iff]

/-- The complexification of `𝔫` contains `c ⊗ Y` for every `Y ∈ 𝔫`, carried to the tangent space at
the identity. -/
theorem tmul_mem_𝔫ℂ (c : ℂ) {Y : LeftInvariantDerivation I G} (hY : Y ∈ D.𝔫) :
    c ⊗ₜ leftInvariantDerivationLieEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint Y ∈
      D.𝔫ℂ :=
  D.mem_𝔫ℂ_iff.2 <| Submodule.tmul_mem_baseChange_of_mem c <|
    (LieSubalgebra.mem_map _ _ _).2 ⟨Y, hY, rfl⟩

instance finiteDimensional_𝔫ℂ : FiniteDimensional ℂ D.𝔫ℂ :=
  -- `GroupLieAlgebra I G` is by definition the model space `E`.
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  inferInstanceAs (FiniteDimensional ℂ D.𝔫ℂ.toSubmodule)

end TauCeti.Lie.IwasawaData
