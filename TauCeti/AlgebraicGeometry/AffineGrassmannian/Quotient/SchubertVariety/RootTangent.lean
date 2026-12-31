/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.FinkelbergMirkovic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.SchubertVariety.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.Basic
public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.TestWeight
public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.CurveExponents
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.TwoWeylCocharacter
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.RootTangent
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RootCurve
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.SchubertVariety.Order
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.Weight
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Root tangent vectors of affine Schubert varieties

Let `G = Spec H` be a connected affine group of finite type over a field `k`, let `T` be a split
maximal torus with root datum `P` and root groups `x_i`. Let `μ` be a mod-`p` abelian coweight, let
`lam ≤ μ` be a dominant coweight, and let a family of minuscule test weights be given. Let `S_μ` be
the affine Schubert variety of `μ`, the closure `TauCeti.HopfAlgebra.positiveLoopOrbitClosure` of
the orbit of `t^μ` in the loop Grassmannian. For a tangent vector `ξ` in the root space `𝔤_{α_i}`
and a Laurent series `f` over a `k`-algebra `R`, the loop `(1 + ε f ξ) t^lam` over `R[ε]` defines a
deformation of the point `t^lam`. This file determines the deformations of this form that lie in
`S_μ`: for `ξ ≠ 0` the exponents of `f` must be at least `⟨α_i, lam⟩ - k_{α_i}`, where `k_{α_i}` is
the largest `n` for which `lam - n α_i^∨` lies in the saturated set of `μ`. The Finkelberg–Mirković
bound of `μ`, a closed subfunctor which contains `S_μ` and is defined by conditions on dual Weyl
modules, has the same root tangent vectors, and so has every subfunctor between the two. Only the
lower bound below holds without the assumption that `μ` is mod-`p` abelian and without test weights.

* *Lower bound.* For every coweight `μ`, the tangent vectors with these exponents are derivatives
  of the formal curves `s ↦ t^lam x_i(s t^(-⟨α_i, lam⟩) f)`, up to a scalar, which lie in `S_μ`.
  This part holds over every commutative ring for which the cotangent space of `G` at the identity
  is projective.
* *Upper bound.* `S_μ` lies in the Finkelberg–Mirković bound
  (`positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound_of_rootLE`), and the
  condition for the module `∇(ω)` of a minuscule weight `ω` can be differentiated
  (`mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound`). The best of the
  resulting bounds, over a family of minuscule test weights `ω_j` and the weights `x` in their Weyl
  orbits with `⟨x, α_i^∨⟩ = -1`, is `⟨α_i, lam⟩ - k_{α_i}`, because `μ` is mod-`p` abelian
  (`Base.ModPAbelianLabelling.IsMinusculeTestFamily.rootTangentBound_eq_saturatedStringLength`).

There is no condition on the characteristic of `k`. The test weights are characters of `T`. If the
derived group of `G` is simply connected, then all fundamental weights lift to such characters. This
file takes the family of test weights as a hypothesis.

The submodule of the vectors tangent to `S_μ` at `t^lam` is the sum of its parts of weight `1` and
`α_i` for the action of `T`. Under the assumptions above (`μ` mod-`p` abelian with a family of
minuscule test weights, `lam ≤ μ` dominant) this file determines the parts of weight `α_i`, and they
are spanned by derivatives of formal curves in `S_μ`. So `S_μ` is then spanned by curves at `t^lam`
as soon as the part of weight `1`, the Cartan part, is. The Cartan part is not treated here.

## Main results

All names are in the namespace `TauCeti.SplitMaximalTorus.RootGroups`. All results except the first
assume that `μ` is mod-`p` abelian with a family of minuscule test weights, and that `lam ≤ μ` is
dominant.

* `tangentScalarExtensionEquiv_tmul_mem_loopGrassmannianCurveTangents_positiveLoopOrbitClosure`: the
  lower bound, by formal curves.
* `loopGrassmannianDeformation_mem_iff_mem_lattice`: the root tangent equality for every subfunctor
  between the affine Schubert variety and the Finkelberg–Mirković bound.
* `loopGrassmannianDeformation_mem_positiveLoopOrbitClosure_iff_mem_lattice` and
  `loopGrassmannianDeformation_mem_finkelbergMirkovicBound_iff_mem_lattice`: the two extreme cases.
* `loopGrassmannianDeformation_single_mem_iff`: the exponents of the root tangent vectors of such a
  subfunctor are those of the affine root curves.
* `loopGrassmannianTangentVectors_inf_tangentTensor` and
  `loopGrassmannianCurveTangentSpan_inf_tangentTensor`: the parts of weight `α_i` of the tangent
  vectors and of the span of the derivatives of curves are equal to
  `t^(⟨α_i, lam⟩ - k_{α_i}) k⟦t⟧ ⊗ 𝔤_{α_i}`.
* `loopGrassmannianCurveTangentSpan_sup_inf_tangentTensor_one`: the tangent vectors are the sum of
  the span of the derivatives of curves and of the Cartan part.
* `loopGrassmannianDeformation_single_mem_positiveLoopOrbitClosure_iff`,
  `loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor`,
  `loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure_inf_tangentTensor` and
  `loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure_sup_inf_tangentTensor_one`: the last
  four results for the affine Schubert variety.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, Theorem 4.2.3, Proposition 4.2.10 and
  Proposition 4.2.13.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt Derivation RootPairing TauCeti.Bialgebra
  TauCeti.Cocharacter TauCeti.DiagonalizableGroup TauCeti.FunctorOfPoints TauCeti.HopfAlgebra
  TauCeti.LaurentSeries
open scoped DualNumber LaurentSeries PowerSeries TensorProduct

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

/-! ### The tangent vectors of the affine root curves -/

section Curve

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Module.Projective k (CotangentSpace k H)] {r : ℕ} {ι : Type v} [Finite ι] {Y : Type w}
  [AddCommGroup Y] {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {b : P.Base} {μ y : Y} {i : ι} {ξ : Module.Dual k (CotangentSpace k H)}

include D

/-- **An affine Schubert variety has the tangent vectors of the affine root curves.** Let `y` lie in
the saturated set of the coweight `μ`, with string length `k_{α_i}` in the direction `α_i`, and let
`ξ` lie in the root space of `α_i`. If all exponents of the Laurent series `f` over `R` are at least
`⟨α_i, y⟩ - k_{α_i}`, then the deformation `(1 + ε f ξ) t^y` of `t^y` lies in the closure of the
orbit of `t^μ`. -/
theorem loopGrassmannianDeformation_mem_positiveLoopOrbitClosure_of_mem_lattice
    (hy : y ∈ P.flip.saturatedSet b.flip μ)
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) {R : Type u} [CommRing R]
    [Algebra k R] {f : R⸨X⸩}
    (hf : f ∈ lattice k R
      (P.toLinearMap (P.root i) y - P.flip.saturatedStringLength b.flip μ y i)) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P y)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
        (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ))).obj (op (op (.of k R[ε]))) :=
  D.loopGrassmannianDeformation_mem_of_mem_lattice (isClosedSubfunctor_positiveLoopOrbitClosure _)
    (fun _ hν h ↦ (positiveLoopOrbit_le_positiveLoopOrbitClosure _).trans
      (D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_rootLE hν h)) hy hξ hf

/-- **These tangent vectors are derivatives of formal curves.** Let `y` lie in the saturated set of
the coweight `μ`, with string length `k_{α_i}` in the direction `α_i`, and let `ξ` lie in the root
space of `α_i`. If all exponents of the Laurent series `f` over `k` are at least
`⟨α_i, y⟩ - k_{α_i}`, then the tangent vector `f ξ` at `t^y` is the derivative of a formal curve in
the closure of the orbit of `t^μ`. -/
theorem tangentScalarExtensionEquiv_tmul_mem_loopGrassmannianCurveTangents_positiveLoopOrbitClosure
    (hy : y ∈ P.flip.saturatedSet b.flip μ)
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) {f : k⸨X⸩}
    (hf : f ∈ lattice k k
      (P.toLinearMap (P.root i) y - P.flip.saturatedStringLength b.flip μ y i)) :
    tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ) ∈
      loopGrassmannianCurveTangents (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)))
        (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) := by
  obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective ⟨ξ, hξ⟩
  obtain rfl : (D.rootSpaceEquiv i c : Module.Dual k (CotangentSpace k H)) = ξ :=
    congrArg Subtype.val hc
  -- The curve is the class of `t^y x_i(s g)` for `g = t^(-⟨α_i, y⟩) c f`, with parameter `s`.
  let g : k⸨X⸩ := HahnSeries.single (-P.toLinearMap (P.root i) y) 1 * c • f
  let a : k⟦X⟧⸨X⸩ := HahnSeries.C PowerSeries.X * HahnSeries.mapAlgHom (Algebra.ofId k k⟦X⟧) g
  refine mem_loopGrassmannianCurveTangents_iff.mpr ⟨loopGrassmannianClass
    (loopPoint k⟦X⟧ (T.cocharacter P y) * D.rootPoints i (.ofAdd a)), ?_, ?_⟩
  · refine D.loopGrassmannianClass_loopPoint_mul_rootPoints_mem (fun _ hν h ↦
      (positiveLoopOrbit_le_positiveLoopOrbitClosure _).trans
        (D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_rootLE hν h)) hy le_rfl
      (isClosedSubfunctor_positiveLoopOrbitClosure _) (mem_lattice_iff.mpr fun n hn ↦ ?_)
    have hn := mem_lattice_iff.mp hf (n + P.toLinearMap (P.root i) y) (by omega)
    simp [a, g, HahnSeries.coeff_single_mul, hn]
  · rw [D.loopGrassmannianDeformation_tmul_rootSpaceEquiv y,
      loopGrassmannianMapValue_loopGrassmannianClass, map_mul, mapValue_loopPoint,
      mapValue_rootPoints]
    have hC (c : k) : PowerSeries.aevalOfPowEqZero (ε : k[ε]) DualNumber.eps_pow_two
        (PowerSeries.C c) = inl c := by
      rw [← PowerSeries.algebraMap_eq, AlgHom.commutes, algebraMap_eq_inl]
    congr 4
    ext n <;> simp [a, g, hC, HahnSeries.coeff_single_mul, HahnSeries.coeff_dualNumberEquiv_symm]

end Curve

/-! ### Root tangent equality

In this section `L` is a labelling of the simple roots by mod-`p` abelian types and `ω` is a family
of minuscule test weights for `L` among the characters of `T` (`hω`). The coweight `μ` is mod-`p`
abelian (`hμ`), and `lam` is a dominant coweight with `lam ≤ μ` (`hlam`, `hle`).

The results are proved first for a subfunctor `Z` between the affine Schubert variety and the
Finkelberg–Mirković bound of `μ`, and then stated for the affine Schubert variety, where no
cocharacter `ψ` is needed. -/

section Equality

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
  {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)
  {b : P.Base} {κ : Type*} {L : b.ModPAbelianLabelling κ}
  {ω : b.support → ULift.{u} (Fin r) →₀ ℤ} (hω : L.IsMinusculeTestFamily ω) {μ lam : Y}
  (hμ : μ ∈ L.modPAbelianCoweights) (hlam : lam ∈ dominantChamber P.flip b.flip)
  (hle : P.flip.rootLE b.flip lam μ) {i : ι} {ξ : Module.Dual k (CotangentSpace k H)}
  (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) (hξ₀ : ξ ≠ 0)
  {R : Type u} [CommRing R] [Algebra k R] {f : R⸨X⸩}

include D hω hμ hlam hle

section Bound

variable [Finite ι] [P.IsReduced] {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
  (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ)

include hψ

section Between

variable {Z : Subfunctor (loopGrassmannian k H).obj}
  (hZ : positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) ≤ Z)
  (hZμ : Z ≤ finkelbergMirkovicBound b T.coordinateMap.hom ψ μ)

include hZ hZμ

include hξ hξ₀ in
/-- **Root tangent equality at `t^lam`.** Let `μ` be a mod-`p` abelian coweight for `L`, let `ω` be
a family of minuscule test weights for `L`, and let `lam ≤ μ` be dominant. Let `ψ` be positive on
the simple roots, and let `Z` be a subfunctor of the loop Grassmannian which contains the affine
Schubert variety of `μ` and lies in the Finkelberg–Mirković bound of `μ`. Let `ξ ≠ 0` lie in the
root space of `α_i`. The deformation `(1 + ε f ξ) t^lam` of `t^lam` lies in `Z` exactly when all
exponents of the Laurent series `f` over `R` are at least `⟨α_i, lam⟩ - k_{α_i}`, where `k_{α_i}` is
the largest `n` for which `lam - n α_i^∨` lies in the saturated set of `μ`. The condition does not
depend on `Z`. -/
theorem loopGrassmannianDeformation_mem_iff_mem_lattice :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
        (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈ Z.obj (op (op (.of k R[ε]))) ↔
      f ∈ lattice k R (P.toLinearMap (P.root i) lam -
        P.flip.saturatedStringLength b.flip μ lam i) := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hZ _ <|
    D.loopGrassmannianDeformation_mem_positiveLoopOrbitClosure_of_mem_lattice
      ((mem_saturatedSet_iff_rootLE_of_mem_dominantChamber hlam).mpr hle) hξ hf⟩
  -- Use a test weight with the least gap, which is `k_{α_i}`.
  obtain ⟨j, hj, x, hx, hxi, hgap⟩ :=
    Base.ModPAbelianLabelling.mem_testGaps.mp (hω.isLeast_rootTangentBound μ lam i).1
  rw [← hω.rootTangentBound_eq_saturatedStringLength hμ hlam hle, ← hgap]
  exact D.mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound hψ
    (hω.mem_dominantChamber hj) (hω.isMinuscule hj) hx hxi hξ hξ₀ (hZμ _ h)

include hξ hξ₀ in
/-- **The root weights of the tangent vectors at `t^lam` are those of the affine root curves.** Let
`μ` be a mod-`p` abelian coweight for `L`, let `ω` be a family of minuscule test weights for `L`,
and let `lam ≤ μ` be dominant. Let `ψ` be positive on the simple roots, and let the subfunctor `Z`
contain the affine Schubert variety of `μ` and lie in the Finkelberg–Mirković bound of `μ`. Let
`ξ ≠ 0` lie in the root space of `α_i`, let `c ≠ 0`, and let `n < ⟨α_i, lam⟩`, so that `c tⁿ ξ`
gives a nonzero tangent vector of the loop Grassmannian at `t^lam`. It is tangent to `Z` exactly
when `(i, n)` belongs to the exponent set of the affine root curves. -/
theorem loopGrassmannianDeformation_single_mem_iff {c : R} (hc : c ≠ 0) {n : ℤ}
    (hn : n < P.toLinearMap (P.root i) lam) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
        (tangentScalarExtensionEquiv ((HahnSeries.single n c : R⸨X⸩) ⊗ₜ[k] ξ)) ∈
          Z.obj (op (op (.of k R[ε]))) ↔
      (i, n) ∈ P.flip.affineRootCurveExponents b.flip μ lam := by
  rw [D.loopGrassmannianDeformation_mem_iff_mem_lattice hω hμ hlam hle hξ hξ₀ hψ hZ hZμ,
    single_mem_lattice_iff, or_iff_right hc, mem_affineRootCurveExponents_iff_exists]
  have hi : P.flip.coroot' i lam = P.toLinearMap (P.root i) lam := by simp [root']
  rw [hi]
  refine ⟨fun h ↦ ⟨(P.toLinearMap (P.root i) lam - n).toNat, by omega, by omega, by omega⟩, ?_⟩
  rintro ⟨j, -, hj, rfl⟩
  omega

variable (i) in
/-- **The root part of the tangent vectors.** Let `μ` be a mod-`p` abelian coweight for `L`, let `ω`
be a family of minuscule test weights for `L`, and let `lam ≤ μ` be dominant. Let `ψ` be positive on
the simple roots, and let the closed subfunctor `Z` contain the affine Schubert variety of `μ` and
lie in the Finkelberg–Mirković bound of `μ`. The vectors in `k⸨t⸩ ⊗ 𝔤_{α_i}` which are tangent to
`Z` at `t^lam` form the submodule `t^(⟨α_i, lam⟩ - k_{α_i}) k⟦t⟧ ⊗ 𝔤_{α_i}`. -/
theorem loopGrassmannianTangentVectors_inf_tangentTensor (hZc : IsClosedSubfunctor Z)
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈
      Z.obj (op (op (.of k k)))) :
    loopGrassmannianTangentVectors hZc hz ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) =
      tangentTensor (lattice k k (P.toLinearMap (P.root i) lam -
        P.flip.saturatedStringLength b.flip μ lam i))
          (adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf (tangentTensor_le_iff.mpr fun f hf ξ hξ ↦ ?_)
    (tangentTensor_mono le_top le_rfl))
  · -- The vector `x` is `f ξ` for a generator `ξ` of the root space.
    have hξ₀ : (D.rootSpaceEquiv i 1 : Module.Dual k (CotangentSpace k H)) ≠ 0 := by simp
    obtain ⟨f, -, rfl⟩ := mem_tangentTensor_span_singleton.mp
      (D.adjointWeightSpace_root_eq_span i ▸ hx.2)
    exact tangentScalarExtensionEquiv_tmul_mem_tangentTensor
      ((D.loopGrassmannianDeformation_mem_iff_mem_lattice hω hμ hlam hle
        (D.rootSpaceEquiv i 1).property hξ₀ hψ hZ hZμ).mp
          (mem_loopGrassmannianTangentVectors_iff.mp hx.1)) (D.rootSpaceEquiv i 1).property
  · obtain rfl | hξ₀ := eq_or_ne ξ 0
    · simp
    · exact mem_loopGrassmannianTangentVectors_iff.mpr
        ((D.loopGrassmannianDeformation_mem_iff_mem_lattice hω hμ hlam hle hξ hξ₀ hψ hZ hZμ).mpr hf)

variable (i) in
/-- **The root part of the tangent vectors is spanned by curves.** Let `μ` be a mod-`p` abelian
coweight for `L`, let `ω` be a family of minuscule test weights for `L`, and let `lam ≤ μ` be
dominant. Let `ψ` be positive on the simple roots, and let the subfunctor `Z` contain the affine
Schubert variety of `μ` and lie in the Finkelberg–Mirković bound of `μ`. The part in
`k⸨t⸩ ⊗ 𝔤_{α_i}` of the span of the derivatives of formal curves in `Z` through `t^lam` is
`t^(⟨α_i, lam⟩ - k_{α_i}) k⟦t⟧ ⊗ 𝔤_{α_i}`. If `Z` is closed, this is the root part of the tangent
vectors, by `loopGrassmannianTangentVectors_inf_tangentTensor`. -/
theorem loopGrassmannianCurveTangentSpan_inf_tangentTensor :
    loopGrassmannianCurveTangentSpan Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) =
      tangentTensor (lattice k k (P.toLinearMap (P.root i) lam -
        P.flip.saturatedStringLength b.flip μ lam i))
          (adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) := by
  have hy : lam ∈ P.flip.saturatedSet b.flip μ :=
    (mem_saturatedSet_iff_rootLE_of_mem_dominantChamber hlam).mpr hle
  have hz := hZμ _ <| hZ _ <| D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_of_rootLE hlam hle
    _ (loopGrassmannianClass_mem_positiveLoopOrbitClosure _)
  have hF := isClosedSubfunctor_finkelbergMirkovicBound b T.coordinateMap.hom ψ μ
  refine le_antisymm ?_ (le_inf (tangentTensor_le_iff.mpr fun f hf ξ hξ ↦
    loopGrassmannianCurveTangentSpan_mono hZ _ <| subset_loopGrassmannianCurveTangentSpan
      (D.tangentScalarExtensionEquiv_tmul_mem_loopGrassmannianCurveTangents_positiveLoopOrbitClosure
        hy hξ hf))
    (tangentTensor_mono le_top le_rfl))
  -- The derivatives of curves in `Z` are tangent to the Finkelberg–Mirković bound, which is closed.
  rw [← D.loopGrassmannianTangentVectors_inf_tangentTensor hω hμ hlam hle i hψ (hZ.trans hZμ) le_rfl
    hF hz]
  exact inf_le_inf_right _ ((loopGrassmannianCurveTangentSpan_mono hZμ _).trans
    (loopGrassmannianCurveTangentSpan_le_loopGrassmannianTangentVectors hF hz))

/-- **The tangent vectors are spanned by curves up to the Cartan part.** Let `μ` be a mod-`p`
abelian coweight for `L`, let `ω` be a family of minuscule test weights for `L`, and let `lam ≤ μ`
be dominant. Let `ψ` be positive on the simple roots, and let the closed subfunctor `Z` contain the
affine Schubert variety of `μ` and lie in the Finkelberg–Mirković bound of `μ`. The vectors tangent
to `Z` at `t^lam` are the sums of a vector in the span of the derivatives of formal curves in `Z`
and a tangent vector in `k⸨t⸩ ⊗ 𝔤_1`, where `𝔤_1` is the weight space of the trivial character, the
Lie algebra of `T`. The subfunctor `Z` need not be stable under `T`. -/
theorem loopGrassmannianCurveTangentSpan_sup_inf_tangentTensor_one (hZc : IsClosedSubfunctor Z)
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈
      Z.obj (op (op (.of k k)))) :
    loopGrassmannianCurveTangentSpan Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ⊔
      loopGrassmannianTangentVectors hZc hz ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      loopGrassmannianTangentVectors hZc hz := by
  have hF := isClosedSubfunctor_finkelbergMirkovicBound b T.coordinateMap.hom ψ μ
  rw [inf_comm, ← sup_inf_assoc_of_le _
    (loopGrassmannianCurveTangentSpan_le_loopGrassmannianTangentVectors hZc hz), inf_eq_right]
  -- Decompose the tangent vectors of the Finkelberg–Mirković bound, which is stable under `T`.
  refine (loopGrassmannianTangentVectors_mono hF hZμ).trans ?_
  rw [← iSup_loopGrassmannianTangentVectors_inf_tangentTensor hF (hZμ _ hz)
    (isConstantLoopStable_finkelbergMirkovicBound b T.coordinateMap.hom ψ μ T.coordinateMap.hom)
    fun p ↦ by
      rw [loopGrassmannianMapValue_loopGrassmannianClass, mapValue_loopPoint, T.cocharacter_def,
        smul_loopGrassmannianClass_loopPoint]]
  refine iSup_le fun α ↦ ?_
  obtain rfl | hα := eq_or_ne α 1
  · exact inf_le_right.trans le_sup_right
  by_cases hα' : adjointWeightSpace T.coordinateMap.hom α = ⊥
  · rw [hα']
    exact (inf_le_right.trans (tangentTensor_le_iff.mpr fun b _ ξ hξ ↦ by
      simp [(Submodule.mem_bot k).mp hξ])).trans bot_le
  obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root
    (mem_nontrivialAdjointWeights.mpr ⟨hα, hα'⟩)
  rw [D.loopGrassmannianTangentVectors_inf_tangentTensor hω hμ hlam hle i hψ (hZ.trans hZμ) le_rfl,
    ← D.loopGrassmannianCurveTangentSpan_inf_tangentTensor hω hμ hlam hle i hψ hZ hZμ]
  exact inf_le_left.trans le_sup_left

end Between

include hξ hξ₀ in
/-- **The root tangent vectors of the Finkelberg–Mirković bound at `t^lam`.** Let `μ` be a mod-`p`
abelian coweight for `L`, let `ω` be a family of minuscule test weights for `L`, and let `lam ≤ μ`
be dominant. Let `ψ` be positive on the simple roots, and let `ξ ≠ 0` lie in the root space of
`α_i`. The deformation `(1 + ε f ξ) t^lam` of `t^lam` satisfies the Finkelberg–Mirković bound of `μ`
exactly when all exponents of the Laurent series `f` over `R` are at least
`⟨α_i, lam⟩ - k_{α_i}`. This is the condition for the affine Schubert variety of `μ`. -/
theorem loopGrassmannianDeformation_mem_finkelbergMirkovicBound_iff_mem_lattice :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
        (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
          (finkelbergMirkovicBound b T.coordinateMap.hom ψ μ).obj (op (op (.of k R[ε]))) ↔
      f ∈ lattice k R (P.toLinearMap (P.root i) lam -
        P.flip.saturatedStringLength b.flip μ lam i) :=
  D.loopGrassmannianDeformation_mem_iff_mem_lattice hω hμ hlam hle hξ hξ₀ hψ
    (D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound_of_rootLE hψ
      (Base.ModPAbelianLabelling.mem_dominantChamber_of_mem_modPAbelianCoweights hμ)
      (P.flip.rootLE_refl b.flip μ)) le_rfl

end Bound

section Schubert

omit hω hlam hle in
/-- The affine Schubert variety of `μ` lies in the Finkelberg–Mirković bound of `μ` for some
cocharacter `ψ` which is positive on the simple roots, namely `2ρ^∨`. -/
private theorem exists_positiveLoopOrbitClosure_le_finkelbergMirkovicBound :
    ∃ (_ : Finite ι) (_ : P.IsReduced)
      (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      (∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) ∧
        positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)) ≤
          finkelbergMirkovicBound b T.coordinateMap.hom ψ μ := by
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have := b.isReduced
  have hψ (i : ι) (hi : i ∈ b.support) :
      0 < pairing (.ofAdd (P.root i)) (P.twoWeylCocharacter b) :=
    P.pairing_ofAdd_root_twoWeylCocharacter_pos b
      ((mem_posRoots _ _ _).mpr (b.isPos_of_mem_support hi))
  exact ⟨‹_›, ‹_›, _, hψ,
    D.positiveLoopOrbitClosure_loopPoint_cocharacter_le_finkelbergMirkovicBound_of_rootLE hψ
      (Base.ModPAbelianLabelling.mem_dominantChamber_of_mem_modPAbelianCoweights hμ)
      (P.flip.rootLE_refl b.flip μ)⟩

include hξ hξ₀ in
/-- **The root tangent vectors of the affine Schubert variety at `t^lam`.** Let `μ` be a mod-`p`
abelian coweight for `L`, let `ω` be a family of minuscule test weights for `L`, and let `lam ≤ μ`
be dominant. Let `ξ ≠ 0` lie in the root space of `α_i`. The deformation `(1 + ε f ξ) t^lam` of
`t^lam` lies in the affine Schubert variety of `μ` exactly when all exponents of the Laurent series
`f` over `R` are at least `⟨α_i, lam⟩ - k_{α_i}`, where `k_{α_i}` is the largest `n` for which
`lam - n α_i^∨` lies in the saturated set of `μ`. -/
theorem loopGrassmannianDeformation_mem_positiveLoopOrbitClosure_iff_mem_lattice :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
        (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
          (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ))).obj (op (op (.of k R[ε]))) ↔
      f ∈ lattice k R (P.toLinearMap (P.root i) lam -
        P.flip.saturatedStringLength b.flip μ lam i) := by
  obtain ⟨_, _, ψ, hψ, h⟩ := D.exists_positiveLoopOrbitClosure_le_finkelbergMirkovicBound hμ
  exact D.loopGrassmannianDeformation_mem_iff_mem_lattice hω hμ hlam hle hξ hξ₀ hψ le_rfl h

include hξ hξ₀ in
/-- **The root weights of the tangent space of the affine Schubert variety at `t^lam` are those of
the affine root curves.** Let `μ` be a mod-`p` abelian coweight for `L`, let `ω` be a family of
minuscule test weights for `L`, and let `lam ≤ μ` be dominant. Let `ξ ≠ 0` lie in the root space of
`α_i`, let `c ≠ 0`, and let `n < ⟨α_i, lam⟩`, so that `c tⁿ ξ` gives a nonzero tangent vector of the
loop Grassmannian at `t^lam`. It is tangent to the affine Schubert variety of `μ` exactly when
`(i, n)` belongs to the exponent set of the affine root curves. -/
theorem loopGrassmannianDeformation_single_mem_positiveLoopOrbitClosure_iff {c : R} (hc : c ≠ 0)
    {n : ℤ} (hn : n < P.toLinearMap (P.root i) lam) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
        (tangentScalarExtensionEquiv ((HahnSeries.single n c : R⸨X⸩) ⊗ₜ[k] ξ)) ∈
          (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ))).obj (op (op (.of k R[ε]))) ↔
      (i, n) ∈ P.flip.affineRootCurveExponents b.flip μ lam := by
  obtain ⟨_, _, ψ, hψ, h⟩ := D.exists_positiveLoopOrbitClosure_le_finkelbergMirkovicBound hμ
  exact D.loopGrassmannianDeformation_single_mem_iff hω hμ hlam hle hξ hξ₀ hψ le_rfl h hc hn

variable (i) in
/-- **The root part of the tangent vectors of the affine Schubert variety.** Let `μ` be a mod-`p`
abelian coweight for `L`, let `ω` be a family of minuscule test weights for `L`, and let `lam ≤ μ`
be dominant. The vectors in `k⸨t⸩ ⊗ 𝔤_{α_i}` which are tangent to the affine Schubert variety of `μ`
at `t^lam` form the submodule `t^(⟨α_i, lam⟩ - k_{α_i}) k⟦t⟧ ⊗ 𝔤_{α_i}`. -/
theorem loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈
      (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ))).obj (op (op (.of k k)))) :
    loopGrassmannianTangentVectors (isClosedSubfunctor_positiveLoopOrbitClosure _) hz ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) =
      tangentTensor (lattice k k (P.toLinearMap (P.root i) lam -
        P.flip.saturatedStringLength b.flip μ lam i))
          (adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) := by
  obtain ⟨_, _, ψ, hψ, h⟩ := D.exists_positiveLoopOrbitClosure_le_finkelbergMirkovicBound hμ
  exact D.loopGrassmannianTangentVectors_inf_tangentTensor hω hμ hlam hle i hψ le_rfl h _ hz

variable (i) in
/-- **The root part of the tangent vectors of the affine Schubert variety is spanned by curves.**
Let `μ` be a mod-`p` abelian coweight for `L`, let `ω` be a family of minuscule test weights for
`L`, and let `lam ≤ μ` be dominant. The part in `k⸨t⸩ ⊗ 𝔤_{α_i}` of the span of the derivatives of
formal curves in the affine Schubert variety of `μ` through `t^lam` is
`t^(⟨α_i, lam⟩ - k_{α_i}) k⟦t⟧ ⊗ 𝔤_{α_i}`. This is the root part of the tangent vectors, by
`loopGrassmannianTangentVectors_positiveLoopOrbitClosure_inf_tangentTensor`. -/
theorem loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure_inf_tangentTensor :
    loopGrassmannianCurveTangentSpan (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)))
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) =
      tangentTensor (lattice k k (P.toLinearMap (P.root i) lam -
        P.flip.saturatedStringLength b.flip μ lam i))
          (adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) := by
  obtain ⟨_, _, ψ, hψ, h⟩ := D.exists_positiveLoopOrbitClosure_le_finkelbergMirkovicBound hμ
  exact D.loopGrassmannianCurveTangentSpan_inf_tangentTensor hω hμ hlam hle i hψ le_rfl h

/-- **The affine Schubert variety is spanned by curves up to the Cartan part.** Let `μ` be a mod-`p`
abelian coweight for `L`, let `ω` be a family of minuscule test weights for `L`, and let `lam ≤ μ`
be dominant. The vectors tangent to the affine Schubert variety of `μ` at `t^lam` are the sums of a
vector in the span of the derivatives of formal curves and a tangent vector in `k⸨t⸩ ⊗ 𝔤_1`, where
`𝔤_1` is the weight space of the trivial character, the Lie algebra of `T`. -/
theorem loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure_sup_inf_tangentTensor_one
    (hz : loopGrassmannianClass (loopPoint k (T.cocharacter P lam)) ∈
      (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ))).obj (op (op (.of k k)))) :
    loopGrassmannianCurveTangentSpan (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)))
        (loopGrassmannianClass (loopPoint k (T.cocharacter P lam))) ⊔
      loopGrassmannianTangentVectors (isClosedSubfunctor_positiveLoopOrbitClosure _) hz ⊓
        tangentTensor ⊤ (adjointWeightSpace T.coordinateMap.hom 1) =
      loopGrassmannianTangentVectors (isClosedSubfunctor_positiveLoopOrbitClosure _) hz := by
  obtain ⟨_, _, ψ, hψ, h⟩ := D.exists_positiveLoopOrbitClosure_le_finkelbergMirkovicBound hμ
  exact D.loopGrassmannianCurveTangentSpan_sup_inf_tangentTensor_one hω hμ hlam hle hψ le_rfl h _ hz

end Schubert

end Equality

end TauCeti.SplitMaximalTorus.RootGroups
