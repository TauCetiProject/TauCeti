/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.ModTwo.Degree
public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
public import TauCeti.Geometry.Manifold.RegularValue.Covering

/-!
# The mod 2 degree of a smooth map is the parity of the number of preimages

Let `f : M → N` be a `C¹` map between closed manifolds of the same dimension `n`, with `N`
connected, neither of them assumed orientable. With coefficients in `ZMod 2`, or more generally in
a Dedekind-finite ring `K` whose only unit is `1`, both manifolds have unique fundamental classes
`μ` and `ν` (`TauCeti.existsUnique_isFundamentalClass_of_subsingleton_units`), and
`f_* μ = deg₂(f) • ν` for the mod `2` degree `deg₂(f)`. For every regular value `y` of `f`,

`f_* μ = #f⁻¹(y) • ν`

(`TauCeti.IsRegularValue.singularHomologyMap_eq_ncard_smul`): the mod `2` degree is the parity of
the number of preimages of a regular value. So `f_* μ` vanishes in `Hₙ(N; ℤ/2)` exactly when that
number is even (`TauCeti.IsRegularValue.singularHomologyMap_eq_zero_iff_even_ncard`), and it has
the same parity at all regular values
(`TauCeti.IsRegularValue.natCast_ncard_preimage_eq`). This is the homological form of Milnor's
mod `2` degree.

At a regular point the derivative of `f` is invertible, so by the inverse function theorem `f` is a
local homeomorphism there, and the fibre over a regular value of a map from a compact manifold is
finite. The count is then `TauCeti.singularHomologyMap_eq_ncard_smul`. Local homology needs charts
in the model vector space; the manifolds are read in it through `TauCeti.BoundarylessModel`, so the
models `I` and `J` may be any boundaryless models with corners.

For oriented manifolds, the integral version counts preimages with the signs of the Jacobians
(`TauCeti.Manifold.Orientation.exists_singularHomologyMap_eq_degreeAtRegularValue_smul`); the mod
`2` count needs no orientation. For the double cover `S¹ → S¹`, `z ↦ z²`, every point has two
preimages, so `f_*[S¹] = 0` in `H₁(S¹; ℤ/2)`, while the integral degree is `2`.

## Main results

* `TauCeti.IsRegularValue.singularHomologyMap_eq_ncard_smul`: `f_* μ = #f⁻¹(y) • ν` at a regular
  value `y`.
* `TauCeti.IsRegularValue.natCast_ncard_preimage_eq`: two regular values have the same number of
  preimages in `K`, so over `ZMod 2` the same parity.
* `TauCeti.IsRegularValue.singularHomologyMap_eq_zero_iff_even_ncard`: over `ZMod 2`, `f_* μ = 0`
  exactly when a regular value has an even number of preimages.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §4 (the degree mod 2).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Proposition 2.30, and Section 3.3, Theorem 3.26.
-/

public section

noncomputable section

open Module Set
open scoped Manifold

universe w

namespace TauCeti

section SubsingletonUnits

variable {E F M N : Type w} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J 1 N] [ConnectedSpace N]
  {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

variable (K : Type w) [Ring K] [IsDedekindFiniteMonoid K] [Subsingleton Kˣ]

include hE hF in
/-- **The mod 2 degree counts the preimages of a regular value.** Let `f : M → N` be a `C¹` map
between closed manifolds of the same dimension `n`, with `N` connected, and let `μ` and `ν` be
fundamental classes of `M` and `N` with coefficients in a ring `K` whose only unit is `1`, such as
`ZMod 2`. Then `f_* μ = #f⁻¹(y) • ν` for every regular value `y` of `f`. No orientation of `M` or
`N` is needed. -/
theorem IsRegularValue.singularHomologyMap_eq_ncard_smul {f : C(M, N)} (hf : ContMDiff I J 1 f)
    {y : N} (hy : IsRegularValue I J f y)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hν : IsFundamentalClass ν) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) n).obj
        (ModuleCat.of K K)).map (TopCat.ofHom f)).hom μ = ((f ⁻¹' {y}).ncard : K) • ν := by
  -- Local homology is read in charts with values in the model vector spaces.
  let : ChartedSpace E M := inferInstanceAs (ChartedSpace E (BoundarylessModel I M))
  let : ChartedSpace F N := inferInstanceAs (ChartedSpace F (BoundarylessModel J N))
  exact TauCeti.singularHomologyMap_eq_ncard_smul K hE hF
    (hy.finite_preimage_of_isProperMap (hE.trans hF.symm) f.continuous.isProperMap)
    (hy.isLocalHomeomorphOn_preimage (hE.trans hF.symm) hf le_rfl) hμ hν

include hE hF in
/-- **The parity of the number of preimages does not depend on the regular value.** For a `C¹`
map `f : M → N` between closed manifolds of the same dimension, with `N` connected, two regular
values have the same number of preimages in a ring `K` whose only unit is `1`, provided `M` and `N`
have fundamental classes with coefficients in `K`, as compact manifolds do. Over `ZMod 2` this is
the invariance of the mod `2` degree. -/
theorem IsRegularValue.natCast_ncard_preimage_eq {f : C(M, N)} (hf : ContMDiff I J 1 f)
    {y y' : N} (hy : IsRegularValue I J f y) (hy' : IsRegularValue I J f y')
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of K K) n : ModuleCat.{w} K)}
    (hν : IsFundamentalClass ν) :
    ((f ⁻¹' {y}).ncard : K) = (f ⁻¹' {y'}).ncard := by
  let : ChartedSpace E M := inferInstanceAs (ChartedSpace E (BoundarylessModel I M))
  let : ChartedSpace F N := inferInstanceAs (ChartedSpace F (BoundarylessModel J N))
  have hdim := hE.trans hF.symm
  exact natCast_ncard_preimage_eq_of_isLocalHomeomorphOn K hE hF
    (hy.finite_preimage_of_isProperMap hdim f.continuous.isProperMap)
    (hy.isLocalHomeomorphOn_preimage hdim hf le_rfl)
    (hy'.finite_preimage_of_isProperMap hdim f.continuous.isProperMap)
    (hy'.isLocalHomeomorphOn_preimage hdim hf le_rfl) hμ hν

end SubsingletonUnits

section ZModTwo

variable {E F M N : Type} {H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace H' N] [IsManifold J 1 N] [ConnectedSpace N]
  {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)

include hE hF in
/-- **Milnor's mod 2 degree.** For a `C¹` map `f : M → N` between closed manifolds of the same
dimension, with `N` connected, and the mod `2` fundamental classes `μ` and `ν`, `f_* μ` vanishes in
`Hₙ(N; ℤ/2)` exactly when a regular value `y` of `f` has an even number of preimages. -/
theorem IsRegularValue.singularHomologyMap_eq_zero_iff_even_ncard {f : C(M, N)}
    (hf : ContMDiff I J 1 f) {y : N} (hy : IsRegularValue I J f y)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))}
    (hμ : IsFundamentalClass μ)
    {ν : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of (ZMod 2) (ZMod 2)) n :
      ModuleCat.{0} (ZMod 2))}
    (hν : IsFundamentalClass ν) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom f)).hom μ = 0 ↔
      Even (f ⁻¹' {y}).ncard := by
  let : ChartedSpace E M := inferInstanceAs (ChartedSpace E (BoundarylessModel I M))
  let : ChartedSpace F N := inferInstanceAs (ChartedSpace F (BoundarylessModel J N))
  exact TauCeti.singularHomologyMap_eq_zero_iff_even_ncard hE hF
    (hy.finite_preimage_of_isProperMap (hE.trans hF.symm) f.continuous.isProperMap)
    (hy.isLocalHomeomorphOn_preimage (hE.trans hF.symm) hf le_rfl) hμ hν

end ZModTwo

end TauCeti
