/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.FinkelbergMirkovic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RootCurve
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Basic
public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.TestWeight
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Representation
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Root tangent vectors at `t^lam` in the Finkelberg–Mirković bound

Let `G = Spec H` be a split reductive group over a field `k`, let `T` be a split maximal torus with
root datum `P` and root groups `x_i`, and let `lam ≤ μ` be dominant coweights. For a tangent vector
`ξ` in the root space of `α_i` and a Laurent series `f` over a `k`-algebra `R`, the loop `(1 + ε f
ξ) t^lam` over `R[ε]` defines a deformation of the point `t^lam` of the loop Grassmannian. It is
trivial exactly when all exponents of `f` are at least `⟨α_i, lam⟩`. This file determines which of
these deformations lie in a closed subfunctor `Z` between the orbits of `t^ν` for dominant `ν ≤ μ`
and the Finkelberg–Mirković bound of `μ`. The answer is the same for all such `Z`: the exponents of
`f` must be at least `⟨α_i, lam⟩ - k_{α_i}`, where `k_{α_i}` is the largest `n` for which `lam - n
α_i^∨` lies in the saturated set of `μ`. In particular the bound itself has no other root tangent
vectors than the tangent vectors of the affine root curves.

* *Lower bound.* The deformation is `t^lam x_i(ε t^(-⟨α_i, lam⟩) f)`, up to a scalar. A closed
  subfunctor which contains the orbits contains the classes of `t^lam x_i(a)` for all series `a`
  with exponents at least `-k_{α_i}`
  (`TauCeti.SplitMaximalTorus.RootGroups.loopGrassmannianClass_loopPoint_mul_rootPoints_mem`).
* *Upper bound.* A bound on a representation `V` can be differentiated. If `ξ v ≠ 0` for a vector
  `v` of weight `x`, then the bound `t^b` for the inverse loops on `V` implies that the exponents of
  `f` are at least `b + ⟨x + α_i, lam⟩`. This is applied to the modules `V = ∇(ω_j)` of minuscule
  test weights `ω_j` and to weights `x` in the Weyl orbit of `ω_j` with `⟨x, α_i^∨⟩ = -1`. For these
  `ξ` does not kill the vectors of weight `x`. The best of the resulting bounds is `⟨α_i, lam⟩ -
  j_{α_i}` for the least gap `j_{α_i}` of the test weights. It is equal to `k_{α_i}` for mod-`p`
  abelian `μ`
  (`Base.ModPAbelianLabelling.IsMinusculeTestFamily.rootTangentBound_eq_saturatedStringLength`).

There is no condition on the characteristic of `k`. The group enters through its root groups. The
theorems need test weights that are characters of `T`, which is the case if the derived group of `G`
is simply connected, and the representations `∇(ω_j)` must not be zero. Both are hypotheses. The
closure of the orbit of `t^μ`, the Schubert variety of `μ`, is not constructed here.

## Main results

In the namespace `TauCeti.HopfAlgebra`:

* `smul_mem_lattice_of_loopGrassmannianDeformation_mem_representationBound` and
  `mem_lattice_of_loopGrassmannianDeformation_mem_representationBound`: differentiating a bound on a
  representation.

In the namespace `TauCeti.SplitMaximalTorus.RootGroups`:

* `loopGrassmannianDeformation_mem_of_mem_lattice`: the lower bound.
* `mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound`: the upper bound from one
  minuscule weight.
* `loopGrassmannianDeformation_mem_iff_mem_lattice`: the root tangent equality.
* `loopGrassmannianDeformation_single_mem_iff_mem_affineRootCurveExponents`: the exponents of the
  root tangent vectors are those of the affine root curves.
* `loopGrassmannianDeformation_mem_finkelbergMirkovicBound_iff_mem_lattice`: the root tangent
  vectors of the Finkelberg–Mirković bound.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, Theorem 4.2.3, Proposition 4.2.10 and
  Proposition 4.2.13.
-/

public section

open CategoryTheory Opposite WithConv TrivSqZeroExt Derivation RootPairing TauCeti.Cocharacter
  TauCeti.Comodule TauCeti.DiagonalizableGroup TauCeti.FunctorOfPoints TauCeti.LaurentSeries
open scoped DualNumber LaurentSeries PowerSeries TensorProduct

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti

universe u v w

/-! ### Deformations in a representation bound -/

namespace HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)]
  {V : Type w} [AddCommGroup V] [Module k V] [Comodule k H V]
  {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ} {α : X}
  {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)}
  {R : Type u} [CommRing R] [Algebra k R]

/-- The inverse of the loop `(1 + ε f ξ) t^ψ`, for `ξ` of weight `α`, is
`(1 - ε t^(-⟨α, ψ⟩) f ξ) t^(-ψ)`. -/
private theorem inv_derivationMulEquivLoopTangentKer_mul_loopPoint
    (hξ : ξ ∈ adjointWeightSpace π α) (f : R⸨X⸩) :
    ((derivationMulEquivLoopTangentKer k H R
        (.ofAdd (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)))).val *
          loopPoint R[ε] (π.cocharacter ψ))⁻¹ =
      (derivationMulEquivLoopTangentKer k H R (.ofAdd (tangentScalarExtensionEquiv
        ((-f * HahnSeries.single (-pairing α ψ) 1) ⊗ₜ[k] ξ)))).val *
          loopPoint R[ε] (π.cocharacter ψ⁻¹) := by
  have hψ : (loopPoint R[ε] (π.cocharacter ψ))⁻¹ = loopPoint R[ε] (π.cocharacter ψ⁻¹) := by
    simpa only [BialgHom.cocharacterLoopHom_apply] using
      (map_inv (BialgHom.cocharacterLoopHom R[ε] π) ψ).symm
  have hrev (g h : WithConv (H →ₐ[k] R[ε]⸨X⸩)) : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h
  rw [hrev, hψ, ← Subgroup.coe_inv, ← map_inv, ← ofAdd_neg, ← mapValue_loopPoint (inlAlgHom k R R),
    mapValue_mapAlgHom_inlAlgHom_mul_derivationMulEquivLoopTangentKer, ← map_neg,
    ← TensorProduct.neg_tmul, adDerivation_loopPoint_tmul_of_mem_adjointWeightSpace π _ _ hξ,
    pairing_inv_right]

/-- **Differentiating a representation bound.** Let `V` be a representation of `G`, let
`ξ ∈ 𝔤_α` be a tangent vector of weight `α` for `D(X) → G`, and let `v ∈ V` have weight `x`. If the
deformation `(1 + ε f ξ) t^ψ` of `t^ψ` satisfies the bounds `a` and `b` on `V`, then `φ(ξ v) f ∈
t^(b + ⟨αx, ψ⟩) R⟦t⟧` for every linear functional `φ` on `V`. This is the condition on the matrix
coefficient of `φ` and `v` for the inverse loop. -/
theorem smul_mem_lattice_of_loopGrassmannianDeformation_mem_representationBound
    {a b : ℤ} (hξ : ξ ∈ adjointWeightSpace π α) {x : X} {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom x) (φ : Module.Dual k V) {f : R⸨X⸩}
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (π.cocharacter ψ)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
        (representationBound k H V a b).obj (op (op (.of k R[ε])))) :
    φ (differential (cotangentLinearEquiv ξ) v) • f ∈ lattice k R (b + pairing (α * x) ψ) := by
  rw [loopGrassmannianDeformation_loopGrassmannianClass, mapValue_loopPoint] at h
  have h := mem_representationBoundedLoops_iff.mp (mem_representationBound_iff.mp h _
    (AlgHom.id k _) _ (loopGrassmannianMapValue_id _)).2 φ v
  rw [inv_derivationMulEquivLoopTangentKer_mul_loopPoint hξ,
    mul_loopPoint_apply_matrixCoefficient_of_mem_weightSpace hv, mem_lattice_iff] at h
  refine mem_lattice_iff.mpr fun n hn ↦ ?_
  -- Take the infinitesimal part of a coefficient.
  have hn := congrArg TrivSqZeroExt.snd (h (n - pairing (α * x) ψ) (by omega))
  rw [HahnSeries.coeff_single_mul, one_mul, coeff_derivationMulEquivLoopTangentKer_apply_ofConv,
    snd_add, snd_inl, snd_inr, zero_add, snd_zero, toAdd_ofAdd,
    algEquivSelf_tangentScalarExtensionEquiv_tmul_apply] at hn
  have hd : ξ (Bialgebra.cotangentMap k H (matrixCoefficient φ v)) =
      φ (differential (cotangentLinearEquiv ξ) v) := by
    have := algEquivSelf_tangentScalarExtensionEquiv_tmul_apply (B := k) 1 ξ (matrixCoefficient φ v)
    rw [tangentScalarExtensionEquiv_one_tmul_self, Derivation.apply_matrixCoefficient,
      one_mul] at this
    exact this.symm
  rw [hd, mul_right_comm, mul_comm (-f * _), HahnSeries.coeff_single_mul, one_mul, neg_mul,
    HahnSeries.coeff_neg, neg_eq_zero, mul_comm, ← Algebra.smul_def] at hn
  rw [← hn]
  congr 1
  rw [pairing_mul_left, pairing_inv_right]
  ring

/-- **A representation bound on the exponents of root tangent vectors.** Let `k` be a field, `V` a
representation of `G`, and `ξ ∈ 𝔤_α` a tangent vector of weight `α` for `D(X) → G`. Suppose that
`ξ v ≠ 0` for a vector `v` of weight `x`. If the deformation `(1 + ε f ξ) t^ψ` of `t^ψ` satisfies
the bounds `a` and `b` on `V`, then `f ∈ t^(b + ⟨αx, ψ⟩) R⟦t⟧`. -/
theorem mem_lattice_of_loopGrassmannianDeformation_mem_representationBound {k : Type u} [Field k]
    {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]
    [Module.Finite k (Bialgebra.CotangentSpace k H)] {V : Type w} [AddCommGroup V] [Module k V]
    [Comodule k H V] {π : H →ₐc[k] MonoidAlgebra k X} {R : Type u} [CommRing R] [Algebra k R]
    {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)} {a b : ℤ}
    (hξ : ξ ∈ adjointWeightSpace π α) {x : X} {v : V} (hv : v ∈ weightSpace V π.toCoalgHom x)
    (hξv : differential (cotangentLinearEquiv ξ) v ≠ 0) {f : R⸨X⸩}
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (π.cocharacter ψ)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
        (representationBound k H V a b).obj (op (op (.of k R[ε])))) :
    f ∈ lattice k R (b + pairing (α * x) ψ) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hξv
  exact (Submodule.smul_mem_iff _ hφ).mp
    (smul_mem_lattice_of_loopGrassmannianDeformation_mem_representationBound hξ hv φ h)

end HopfAlgebra

/-! ### Root tangent vectors of closed subfunctors -/

namespace SplitMaximalTorus.RootGroups

open _root_.TauCeti.HopfAlgebra

section Lower

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ} {ι : Type v} {Y : Type w}
  [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

include D in
/-- **Closed subfunctors which contain the orbits below `μ` have the tangent vectors of the affine
root curves.** Let `Z` be a closed subfunctor of the loop Grassmannian which contains the orbit of
`t^ν` for all dominant coweights `ν ≤ μ`. Let `y` lie in the saturated set of `μ`, with string
length `k_{α_i}` in the direction `α_i`, and let `ξ` lie in the root space of `α_i`. If all
exponents of the Laurent series `f` over `R` are at least `⟨α_i, y⟩ - k_{α_i}`, then the deformation
`(1 + ε f ξ) t^y` of `t^y` lies in `Z`. -/
theorem loopGrassmannianDeformation_mem_of_mem_lattice {b : P.Base} {μ y : Y} {i : ι}
    {Z : Subfunctor (loopGrassmannian k H).obj} (hZc : IsClosedSubfunctor Z)
    (hZ : ∀ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ →
      positiveLoopOrbit (loopPoint k (T.cocharacter P ν)) ≤ Z)
    (hy : y ∈ P.flip.saturatedSet b.flip μ) {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) {R : Type u} [CommRing R]
    [Algebra k R] {f : R⸨X⸩}
    (hf : f ∈ lattice k R
      (P.toLinearMap (P.root i) y - P.flip.saturatedStringLength b.flip μ y i)) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P y)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈ Z.obj (op (op (.of k R[ε]))) := by
  obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective ⟨ξ, hξ⟩
  obtain rfl : (D.rootSpaceEquiv i c : Module.Dual k (Bialgebra.CotangentSpace k H)) = ξ :=
    congrArg Subtype.val hc
  -- The deformation is the class of `t^y x_i(g)` for `g = ε t^(-⟨α_i, y⟩) c f`.
  let g : R[ε]⸨X⸩ := HahnSeries.single (-P.toLinearMap (P.root i) y) 1 *
    (HahnSeries.dualNumberEquiv k).symm (inr (c • f))
  have hg : HahnSeries.single (P.toLinearMap (P.root i) y) 1 * g =
      (HahnSeries.dualNumberEquiv k).symm (inr (c • f)) := by
    rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  rw [loopGrassmannianDeformation_loopGrassmannianClass, mapValue_loopPoint,
    D.tangentScalarExtensionEquiv_tmul_rootSpaceEquiv, ← D.rootPoints_dualNumberEquiv_symm_inr i,
    ← hg, ← D.loopPoint_mul_rootPoints]
  refine D.loopGrassmannianClass_loopPoint_mul_rootPoints_mem hZ hy le_rfl hZc
    (mem_lattice_iff.mpr fun n hn ↦ ?_)
  have hn := mem_lattice_iff.mp hf (n + P.toLinearMap (P.root i) y) (by omega)
  rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_dualNumberEquiv_symm, sub_neg_eq_add,
    fst_inr, snd_inr, HahnSeries.coeff_zero, HahnSeries.coeff_smul, hn, smul_zero, inl_zero,
    inr_zero, add_zero, mul_zero]

end Lower

/-! ### Root tangent equality

In this section `G` is smooth and connected over a field, `P` is finite and reduced, and `ψ` is a
cocharacter of the torus which is positive on the simple roots (`hψ`). -/

section Upper

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {r : ℕ} {ι : Type v} [Finite ι]
  {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} [P.IsReduced] (D : T.RootGroups P) {b : P.Base}
  {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
  (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) {μ lam : Y} {i : ι}
  {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)} {R : Type u} [CommRing R] [Algebra k R]
  {f : R⸨X⸩}

include D

omit [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [P.IsReduced] in
/-- The simple reflections are induced by elements of the Weyl group of `T` in `G`. -/
private theorem exists_mem_weylGroup_forall_ofAdd : ∀ i ∈ b.support,
    ∃ σ ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective,
      ∀ x : ULift.{u} (Fin r) →₀ ℤ, σ (.ofAdd x) = .ofAdd (P.reflection i x) :=
  -- By definition, `P.Aut` acts on the characters through its action on the weight lattice.
  fun i _ ↦ ⟨_, D.reflection_mem_weylGroup i, fun _ ↦ rfl⟩

omit [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [P.IsReduced] in
/-- The nontrivial adjoint weights are roots. -/
private theorem exists_eq_ofAdd_root :
    ∀ α ∈ nontrivialAdjointWeights T.coordinateMap.hom, ∃ i, α = .ofAdd (P.root i) :=
  fun _ hα ↦ (D.nontrivialAdjointWeights_subset_range_root hα).imp fun _ ↦ Eq.symm

include hψ

/-- **A minuscule weight bounds the root tangent vectors of the Finkelberg–Mirković bound.** Let `ν`
be a minuscule dominant weight that extends to a character `χ` of the opposite Borel subgroup
`P(-ψ)` with `∇(ν) ≠ 0`, let `x` be a weight in the Weyl orbit of `ν` with `⟨x, α_i^∨⟩ = -1`, and
let `ξ ≠ 0` lie in the root space of `α_i`. If the deformation `(1 + ε f ξ) t^lam` of `t^lam`
satisfies the Finkelberg–Mirković bound of `μ`, then all exponents of `f` are at least `⟨α_i, lam⟩ -
(⟨ν, μ⟩ - ⟨x, lam⟩)`. The coweights `lam` and `μ` are arbitrary. -/
theorem mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound
    {ν x : ULift.{u} (Fin r) →₀ ℤ} (hν : ν ∈ dominantChamber P b) (hmin : P.IsMinuscule ν)
    {χ : GroupLike k
      (H ⧸ (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ⁻¹)).toIdeal)}
    (hχ : Bialgebra.Quotient.liftBialgHom _ T.coordinateMap.hom
      (T.coordinateMap.hom.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹) χ.val =
        MonoidAlgebra.single (.ofAdd ν) 1)
    (hne : T.coordinateMap.hom.oppositeParabolicInduced ψ χ ≠ ⊥)
    (hx : x ∈ MulAction.orbit P.weylGroup ν) (hxi : P.coroot' i x = -1)
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) (hξ₀ : ξ ≠ 0)
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
        (finkelbergMirkovicBound b T.coordinateMap.hom ψ μ).obj (op (op (.of k R[ε])))) :
    f ∈ lattice k R (P.toLinearMap (P.root i) lam -
      (P.toLinearMap ν μ - P.toLinearMap x lam)) := by
  have hW := D.exists_mem_weylGroup_forall_ofAdd (b := b)
  -- Take a vector `v` of weight `x` in `∇(ν)`. Since `∇(ν)` has only minuscule weights, `ξ v ≠ 0`.
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp
    (BialgHom.weightSpace_oppositeParabolicInduced_ne_bot_of_mem_orbit (P := P) T.surjective hW hχ
      hne hx)
  have hξv := D.differential_ne_zero_of_mem_adjointWeightSpace (fun y hy ↦ isMinuscule_iff.mp
    (BialgHom.isMinuscule_of_weightSpace_oppositeParabolicInduced_ne_bot (P := P)
      D.exists_eq_ofAdd_root hψ T.surjective hW hχ hmin hy) i) hv hv₀ hxi hξ hξ₀
  rw [T.cocharacter_def] at h
  convert mem_lattice_of_loopGrassmannianDeformation_mem_representationBound
    (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) hξ hv hξv
    (mem_finkelbergMirkovicBound_iff.mp h ν hν χ hχ) using 2
  have hp := P.toLinearMap.pairing_coweightCocharacter (.ofAdd (P.root i + x)) lam
  rw [toAdd_ofAdd, map_add P.toLinearMap, LinearMap.add_apply] at hp
  refine Eq.trans ?_ (congrArg (-P.toLinearMap ν μ + ·) hp.symm)
  ring

/-! The remaining theorems use the following data. `L` is a labelling of the simple roots by mod-`p`
abelian types, and `ω` is a family of minuscule test weights for `L`, each of which extends to a
character of the opposite Borel subgroup `P(-ψ)` with `∇(ω_j) ≠ 0` (`hχ`). The coweight `μ` is
mod-`p` abelian (`hμ`), and `lam` is a dominant coweight with `lam ≤ μ` (`hlam`, `hle`). -/

variable {κ : Type*} {L : b.ModPAbelianLabelling κ} {ω : b.support → ULift.{u} (Fin r) →₀ ℤ}
  (hω : L.IsMinusculeTestFamily ω)
  (hχ : ∀ j ∈ L.testNodes, ∃ χ : GroupLike k
    (H ⧸ (parabolicDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ⁻¹)).toIdeal),
      Bialgebra.Quotient.liftBialgHom _ T.coordinateMap.hom
        (T.coordinateMap.hom.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹) χ.val =
          MonoidAlgebra.single (.ofAdd (ω j)) 1 ∧
      T.coordinateMap.hom.oppositeParabolicInduced ψ χ ≠ ⊥)
  (hμ : μ ∈ L.modPAbelianCoweights) (hlam : lam ∈ dominantChamber P.flip b.flip)
  (hle : P.flip.rootLE b.flip lam μ)

include hω hχ hμ hlam hle

section Closed

variable {Z : Subfunctor (loopGrassmannian k H).obj} (hZc : IsClosedSubfunctor Z)
  (hZ : ∀ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ →
    positiveLoopOrbit (loopPoint k (T.cocharacter P ν)) ≤ Z)
  (hZμ : Z ≤ finkelbergMirkovicBound b T.coordinateMap.hom ψ μ)

include hZc hZ hZμ

/-- **Root tangent equality at `t^lam`.** Let `Z` be a closed subfunctor of the loop Grassmannian
which contains the orbit of `t^ν` for all dominant `ν ≤ μ` and is contained in the
Finkelberg–Mirković bound of `μ`. Let `ξ ≠ 0` lie in the root space of `α_i`. The deformation `(1 +
ε f ξ) t^lam` of `t^lam` lies in `Z` exactly when all exponents of the Laurent series `f` over `R`
are at least `⟨α_i, lam⟩ - k_{α_i}`, where `k_{α_i}` is the largest `n` for which `lam - n α_i^∨`
lies in the saturated set of `μ`. The condition does not depend on `Z`. -/
theorem loopGrassmannianDeformation_mem_iff_mem_lattice
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) (hξ₀ : ξ ≠ 0) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
        (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈ Z.obj (op (op (.of k R[ε]))) ↔
      f ∈ lattice k R (P.toLinearMap (P.root i) lam -
        P.flip.saturatedStringLength b.flip μ lam i) := by
  have := b.flip.isReduced
  refine ⟨fun h ↦ ?_, D.loopGrassmannianDeformation_mem_of_mem_lattice hZc hZ
    ((mem_saturatedSet_iff_rootLE fun i hi ↦ Int.eq_ofNat_of_zero_le
      ((mem_dominantChamber _ _ _).mp hlam i hi)).mpr hle) hξ⟩
  -- Use a test weight with the least gap, which is `k_{α_i}`.
  obtain ⟨j, hj, x, hx, hxi, hgap⟩ :=
    Base.ModPAbelianLabelling.mem_testGaps.mp (hω.isLeast_rootTangentBound μ lam i).1
  obtain ⟨χ, hχ, hne⟩ := hχ j hj
  rw [← hω.rootTangentBound_eq_saturatedStringLength hμ hlam hle, ← hgap]
  exact D.mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound hψ
    (hω.mem_dominantChamber hj) (hω.isMinuscule hj) hχ hne hx hxi hξ hξ₀ (hZμ _ h)

/-- **The root weights of the tangent space at `t^lam` are those of the affine root curves.** Let
`Z` be a closed subfunctor of the loop Grassmannian which contains the orbit of `t^ν` for all
dominant `ν ≤ μ` and is contained in the Finkelberg–Mirković bound of `μ`. Let `ξ ≠ 0` lie in the
root space of `α_i`, let `c ≠ 0`, and let `n < ⟨α_i, lam⟩`, so that `c tⁿ ξ` gives a nonzero tangent
vector of the loop Grassmannian at `t^lam`. It is tangent to `Z` exactly when `(i, n)` belongs to
the exponent set of the affine root curves. -/
theorem loopGrassmannianDeformation_single_mem_iff_mem_affineRootCurveExponents
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) (hξ₀ : ξ ≠ 0) {c : R}
    (hc : c ≠ 0) {n : ℤ} (hn : n < P.toLinearMap (P.root i) lam) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
        (tangentScalarExtensionEquiv ((HahnSeries.single n c : R⸨X⸩) ⊗ₜ[k] ξ)) ∈
          Z.obj (op (op (.of k R[ε]))) ↔
      (i, n) ∈ P.flip.affineRootCurveExponents b.flip μ lam := by
  rw [D.loopGrassmannianDeformation_mem_iff_mem_lattice hψ hω hχ hμ hlam hle hZc hZ hZμ hξ hξ₀,
    single_mem_lattice_iff, or_iff_right hc, mem_affineRootCurveExponents_iff_exists]
  have hi : P.flip.coroot' i lam = P.toLinearMap (P.root i) lam := by simp [root']
  rw [hi]
  refine ⟨fun h ↦ ⟨(P.toLinearMap (P.root i) lam - n).toNat, by omega, by omega, by omega⟩, ?_⟩
  rintro ⟨j, -, hj, rfl⟩
  omega

end Closed

/-- **The root tangent vectors of the Finkelberg–Mirković bound at `t^lam`.** Let `ξ ≠ 0` lie in the
root space of `α_i`. The deformation `(1 + ε f ξ) t^lam` of `t^lam` satisfies the
Finkelberg–Mirković bound of `μ` exactly when all exponents of the Laurent series `f` over `R` are
at least `⟨α_i, lam⟩ - k_{α_i}`, where `k_{α_i}` is the largest `n` for which `lam - n α_i^∨` lies
in the saturated set of `μ`. -/
theorem loopGrassmannianDeformation_mem_finkelbergMirkovicBound_iff_mem_lattice
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) (hξ₀ : ξ ≠ 0) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
        (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
          (finkelbergMirkovicBound b T.coordinateMap.hom ψ μ).obj (op (op (.of k R[ε]))) ↔
      f ∈ lattice k R (P.toLinearMap (P.root i) lam -
        P.flip.saturatedStringLength b.flip μ lam i) :=
  D.loopGrassmannianDeformation_mem_iff_mem_lattice hψ hω hχ hμ hlam hle
    (isClosedSubfunctor_finkelbergMirkovicBound _ _ _ _)
    (fun ν hν hνμ ↦ by
      rw [T.cocharacter_def, ← coweightCocharacter_eq_toLinearMap]
      exact positiveLoopOrbit_loopPoint_le_finkelbergMirkovicBound_of_rootLE (P := P)
        D.exists_eq_ofAdd_root hψ D.exists_mem_weylGroup_forall_ofAdd hν hνμ) le_rfl hξ hξ₀

end Upper

end SplitMaximalTorus.RootGroups

end TauCeti
