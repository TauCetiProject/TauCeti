/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.RepresentationBound.FinkelbergMirkovic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Basic
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Tangent
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.HighestWeight
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Representation
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl

/-!
# Root tangent vectors in a representation bound

Let `G = Spec H` be an affine group over `k`, let `T` be a split maximal torus with root datum `P`
and root groups `x_i`, and let `lam` be a coweight. For a tangent vector `ξ` in the root space of
`α_i` and a Laurent series `f` over a `k`-algebra `R`, the loop `(1 + ε f ξ) t^lam` over `R[ε]`
defines a deformation of the point `t^lam` of the loop Grassmannian. It is trivial if all exponents
of `f` are at least `⟨α_i, lam⟩`.

A bound on a representation `V` can be differentiated. If `ξ v ≠ 0` for a vector `v` of weight `x`,
then the bound `t^d` for the inverse loops on `V` implies that the exponents of `f` are at least
`d + ⟨α_i + x, lam⟩`. If `|⟨y, α_i^∨⟩| ≤ 1` for all weights `y` of `V`, this applies to all weights
`x` of `V` with `⟨x, α_i^∨⟩ = -1`. There is no condition on the characteristic of the field `k`.

The condition on the weights of `V` holds for the module `∇(ν)` of a minuscule dominant weight `ν`.
This module is not zero because `ν` is dominant, so the weights in the Weyl orbit of `ν` occur. As
`∇(ν)` appears in the Finkelberg–Mirković bound of a coweight `μ`, this bounds the root tangent
vectors of the Finkelberg–Mirković bound at `t^lam`: for `x` in the orbit of `ν` with
`⟨x, α_i^∨⟩ = -1` the exponents of `f` are at least `⟨α_i, lam⟩ - (⟨ν, μ⟩ - ⟨x, lam⟩)`. In the other
direction, closed subfunctors which contain orbits have the tangent vectors of the affine root
curves (`TauCeti.SplitMaximalTorus.RootGroups.loopGrassmannianDeformation_mem_of_mem_lattice`).

## Main results

In the namespace `TauCeti.HopfAlgebra`:

* `smul_mem_lattice_of_loopGrassmannianDeformation_mem_representationBound` and
  `mem_lattice_of_loopGrassmannianDeformation_mem_representationBound`: differentiating a bound on a
  representation.

In the namespace `TauCeti.SplitMaximalTorus.RootGroups`:

* `mem_lattice_of_loopGrassmannianDeformation_mem_representationBound`: the bound on root tangent
  vectors from a representation with short root strings.
* `mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound`: the bound on root
  tangent vectors of the Finkelberg–Mirković bound from a minuscule dominant weight.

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
  have hneg : ((derivationMulEquivLoopTangentKer k H R
      (.ofAdd (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)))).val)⁻¹ =
        (derivationMulEquivLoopTangentKer k H R
          (.ofAdd (tangentScalarExtensionEquiv ((-f) ⊗ₜ[k] ξ)))).val := by
    simp only [TensorProduct.neg_tmul, map_neg, ofAdd_neg, map_inv, Subgroup.coe_inv]
  -- Move the constant loop `t^(-ψ)` to the right, by the adjoint action on `ξ`.
  rw [hrev, hψ, hneg, ← mapValue_loopPoint (inlAlgHom k R R),
    mapValue_mapAlgHom_inlAlgHom_mul_derivationMulEquivLoopTangentKer,
    adDerivation_loopPoint_tmul_of_mem_adjointWeightSpace π _ _ hξ, pairing_inv_right]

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
  -- The value of `ξ` at the matrix coefficient is `φ(ξ v)`.
  have hd : ξ (Bialgebra.cotangentMap k H (matrixCoefficient φ v)) =
      φ (differential (cotangentLinearEquiv ξ) v) := by
    have := algEquivSelf_tangentScalarExtensionEquiv_tmul_apply (B := k) 1 ξ (matrixCoefficient φ v)
    rw [tangentScalarExtensionEquiv_one_tmul_self, Derivation.apply_matrixCoefficient] at this
    simpa using this.symm
  -- The infinitesimal part of the inverse loop has the coefficients of `-φ(ξ v) t^(-⟨α, ψ⟩) f`.
  have hsnd (n : ℤ) : (((derivationMulEquivLoopTangentKer k H R (.ofAdd
      (tangentScalarExtensionEquiv ((-f * HahnSeries.single (-pairing α ψ) 1) ⊗ₜ[k] ξ)))).val.ofConv
        (matrixCoefficient φ v)).coeff n).snd =
      -(φ (differential (cotangentLinearEquiv ξ) v) • f).coeff (n + pairing α ψ) := by
    have hf (c : k) : -f * HahnSeries.single (-pairing α ψ) 1 * algebraMap k R⸨X⸩ c =
        HahnSeries.single (-pairing α ψ) 1 * -(c • f) := by
      rw [Algebra.smul_def]
      ring
    rw [coeff_derivationMulEquivLoopTangentKer_apply_ofConv, toAdd_ofAdd,
      algEquivSelf_tangentScalarExtensionEquiv_tmul_apply, hd, hf, HahnSeries.coeff_single_mul]
    simp
  refine mem_lattice_iff.mpr fun n hn ↦ ?_
  have hn := congrArg TrivSqZeroExt.snd (h (n - pairing (α * x) ψ) (by omega))
  have hidx : n - pairing (α * x) ψ - pairing x ψ⁻¹ + pairing α ψ = n := by
    rw [pairing_mul_left, pairing_inv_right]
    ring
  rwa [HahnSeries.coeff_single_mul, one_mul, hsnd, hidx, snd_zero, neg_eq_zero] at hn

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

/-! ### Root tangent vectors in a representation bound -/

namespace SplitMaximalTorus.RootGroups

open _root_.TauCeti.HopfAlgebra

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

include D in
/-- **A representation with short root strings bounds the root tangent vectors.** Let `V` be a
representation of `G` over a field such that `|⟨y, α_i^∨⟩| ≤ 1` for all weights `y` of `V`, and let
`x` be a weight of `V` with `⟨x, α_i^∨⟩ = -1`. Let `ξ ≠ 0` lie in the root space of `α_i`. If the
deformation `(1 + ε f ξ) t^lam` of `t^lam` satisfies the bounds `c` and `d` on `V`, then all
exponents of `f` are at least `d + ⟨α_i + x, lam⟩`. The coweight `lam` is arbitrary. -/
theorem mem_lattice_of_loopGrassmannianDeformation_mem_representationBound {V : Type*}
    [AddCommGroup V] [Module k V] [Comodule k H V] {i : ι}
    (hV : ∀ y : ULift.{u} (Fin r) →₀ ℤ,
      weightSpace V T.coordinateMap.hom.toCoalgHom (.ofAdd y) ≠ ⊥ → |P.coroot' i y| ≤ 1)
    {x : ULift.{u} (Fin r) →₀ ℤ}
    (hx : weightSpace V T.coordinateMap.hom.toCoalgHom (.ofAdd x) ≠ ⊥) (hxi : P.coroot' i x = -1)
    {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) (hξ₀ : ξ ≠ 0)
    {R : Type u} [CommRing R] [Algebra k R] {f : R⸨X⸩} {lam : Y} {c d : ℤ}
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
        (representationBound k H V c d).obj (op (op (.of k R[ε])))) :
    f ∈ lattice k R (d + P.toLinearMap (P.root i + x) lam) := by
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hx
  have hξv := D.differential_ne_zero_of_mem_adjointWeightSpace hV hv hv₀ hxi hξ hξ₀
  rw [T.cocharacter_def] at h
  have hf := HopfAlgebra.mem_lattice_of_loopGrassmannianDeformation_mem_representationBound
    (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) hξ hv hξv h
  have hp := P.toLinearMap.pairing_coweightCocharacter (.ofAdd (P.root i + x)) lam
  rw [toAdd_ofAdd] at hp
  rwa [← hp, ofAdd_add]

include D in
/-- **A minuscule weight bounds the root tangent vectors of the Finkelberg–Mirković bound.** Let `G`
be connected over a field and let `ψ` be positive on the simple roots. Let `ν` be a minuscule
dominant weight, let `x` be a weight in the Weyl orbit of `ν` with `⟨x, α_i^∨⟩ = -1`, and let
`ξ ≠ 0` lie in the root space of `α_i`. If the deformation `(1 + ε f ξ) t^lam` of `t^lam` satisfies
the Finkelberg–Mirković bound of `μ`, then all exponents of `f` are at least
`⟨α_i, lam⟩ - (⟨ν, μ⟩ - ⟨x, lam⟩)`. The coweights `lam` and `μ` are arbitrary. -/
theorem mem_lattice_of_loopGrassmannianDeformation_mem_finkelbergMirkovicBound
    [ConnectedSpace (PrimeSpectrum H)] [Finite ι] [P.IsReduced] {b : P.Base}
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) {ν x : ULift.{u} (Fin r) →₀ ℤ}
    (hν : ν ∈ dominantChamber P b) (hmin : P.IsMinuscule ν)
    (hx : x ∈ MulAction.orbit P.weylGroup ν) {i : ι} (hxi : P.coroot' i x = -1)
    {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) (hξ₀ : ξ ≠ 0)
    {R : Type u} [CommRing R] [Algebra k R] {f : R⸨X⸩} {lam μ : Y}
    (h : loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P lam)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈
        (finkelbergMirkovicBound b T.coordinateMap.hom ψ μ).obj (op (op (.of k R[ε])))) :
    f ∈ lattice k R (P.toLinearMap (P.root i) lam -
      (P.toLinearMap ν μ - P.toLinearMap x lam)) := by
  have := D.algebraSmooth
  have hW (i : ι) (_ : i ∈ b.support) := D.exists_mem_weylGroup_forall_apply_ofAdd_eq i
  -- The module `∇(ν)` is not zero, and all its weights are minuscule.
  obtain ⟨χ, hχ, -⟩ := D.existsUnique_groupLike_liftBialgHom_eq_single (ψ := ψ⁻¹)
    (fun i ↦ by simpa using P.pairing_ofAdd_root_ne_zero_of_forall_mem_support hψ i) (.ofAdd ν)
  have hf := D.mem_lattice_of_loopGrassmannianDeformation_mem_representationBound
    (fun y hy ↦ isMinuscule_iff.mp
      (BialgHom.isMinuscule_of_weightSpace_oppositeParabolicInduced_ne_bot (P := P)
        (fun _ hα ↦ (D.nontrivialAdjointWeights_subset_range_root hα).imp fun _ ↦ Eq.symm) hψ
        T.surjective hW hχ hmin hy) i)
    (BialgHom.weightSpace_oppositeParabolicInduced_ne_bot_of_mem_orbit (P := P) T.surjective hW hχ
      ((D.oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber hψ hχ).mpr hν) hx)
    hxi hξ hξ₀ (mem_finkelbergMirkovicBound_iff.mp h ν hν χ hχ)
  convert hf using 2
  rw [map_add, LinearMap.add_apply]
  ring

end SplitMaximalTorus.RootGroups

end TauCeti
