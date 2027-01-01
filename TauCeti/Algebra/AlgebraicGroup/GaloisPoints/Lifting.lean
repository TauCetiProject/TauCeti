/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Smooth
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.InvariantCosets
import TauCeti.RingTheory.Smooth.SeparablePoint

/-!
# Lifting rational points along a quotient map of affine groups

Let `f : G → G'` be a faithfully flat homomorphism of affine groups over a field `k`, with kernel
`N`. A rational point `x` of `G'` need not lift to a rational point of `G`. This file proves the two
steps of the usual argument that measures the obstruction in the Galois cohomology of `N`.

* If `N` is smooth, then `f` is smooth, and the fibre of `f` over `x` is a nonempty smooth scheme
  over `k`. It has a point over a finite Galois extension `L` of `k`, so `x` lifts to a point `y` of
  `G(L)`.
* If `y` in `G(L)` lifts `x`, then `γ ↦ y⁻¹ * γ(y)` is a `1`-cocycle of `Gal(L/k)` in `N(L)`. If it
  is the coboundary `γ ↦ b⁻¹ * γ(b)`, then `y * b⁻¹` is a rational point of `G` that lifts `x`.

Therefore `G(k) → G'(k)` is surjective if `N` is smooth and, for every finite Galois extension `L`
of `k`, every `1`-cocycle of `Gal(L/k)` in `N(L)` is a coboundary. The condition on cocycles alone
is not enough. For example, let `f` be the Frobenius `x ↦ x ^ p` of `𝔾ₐ` over an imperfect field of
characteristic `p`. Its kernel is not smooth and has only the trivial point over every field, so the
condition on cocycles holds, but `f` is not surjective on rational points.

The homomorphism `f` is given by a morphism `H ⟶ K` of coordinate Hopf algebras in the opposite
direction.

## Main results

* `CommHopfAlgCat.Hom.exists_isGalois_mapDomain_eq_mapValue`: if the kernel is smooth, rational
  points lift over a finite Galois extension.
* `CommHopfAlgCat.Hom.exists_mapDomain_eq_of_subsingleton_nonabelianH1`: a rational point that
  lifts over a Galois extension `L`, finite or infinite, lifts over the base if the continuous `H¹`
  of the `L`-points of the kernel is trivial.
* `CommHopfAlgCat.Hom.exists_mapDomain_eq_of_forall_exists_eq_inv_mul_mapValue`: the same if all
  `1`-cocycles in the `L`-points of the kernel are coboundaries.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter I, §5.4 and Chapter III, §1.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §3.k.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u v w

/-- **Rational points lift over a finite Galois extension.** Let `f : G → G'` be a faithfully flat
homomorphism of affine groups over a field `k` with smooth kernel. Every rational point `x` of `G'`
lifts to a point of `G` with values in a finite Galois extension of `k`. -/
theorem _root_.CommHopfAlgCat.Hom.exists_isGalois_mapDomain_eq_mapValue {k : Type u} [Field k]
    {H K : _root_.CommHopfAlgCat.{v} k} (f : H ⟶ K)
    (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    [Algebra.Smooth k (K ⧸ (kernelHopfIdeal f).toIdeal)] (x : WithConv (H →ₐ[k] k)) :
    ∃ (L : Type (max u v)) (_ : Field L) (_ : Algebra k L), FiniteDimensional k L ∧
      IsGalois k L ∧ ∃ y : WithConv (K →ₐ[k] L),
        BialgHom.mapDomain f.hom y = AlgHom.mapValue (Algebra.ofId k L) x := by
  have hs : f.hom.toAlgHom.toRingHom.Smooth :=
    (_root_.CommHopfAlgCat.smooth_iff_algebraSmooth_quotient_kernelHopfIdeal f hf).2 inferInstance
  -- The coordinate ring of the fibre over `x` is `k ⊗[H] K`, with `H` acting on `k` through `x`.
  algebraize [f.hom.toAlgHom.toRingHom, x.ofConv.toRingHom]
  obtain ⟨L, _, _, hfin, hgal, ⟨φ⟩⟩ :=
    Algebra.Smooth.exists_isGalois_nonempty_algHom k (k ⊗[H] K)
  let y : K →ₐ[k] L := (φ.restrictScalars k).comp
    ((Algebra.TensorProduct.includeRight : K →ₐ[H] k ⊗[H] K).restrictScalars k)
  refine ⟨L, inferInstance, inferInstance, hfin, hgal, toConv y, ?_⟩
  ext h
  have h₁ : (1 : k) ⊗ₜ[H] f.hom h = algebraMap k (k ⊗[H] K) (x.ofConv h) :=
    ((Algebra.TensorProduct.includeRight : K →ₐ[H] k ⊗[H] K).commutes h).trans
      (IsScalarTower.algebraMap_apply H k (k ⊗[H] K) h)
  simpa [y] using (congrArg φ h₁).trans (φ.commutes _)

/-- **Descent of a lift, for continuous cohomology.** Let `f : G → G'` be a homomorphism of affine
groups over `R`, and let `L` be an extension of `R` such that `R` is the ring of invariants of
`Gal(L/R)`, for instance a Galois extension of fields, finite or infinite. Give `Gal(L/R)` a
topology for which it acts continuously on the discrete group `G(L)`, and suppose that the
continuous `H¹(Gal(L/R), N(L))` of the kernel `N` of `f` is trivial. If a rational point `x` of `G'`
lifts to a point `y` of `G(L)`, it lifts to a rational point of `G`. The cocycle is
`γ ↦ y⁻¹ * γ(y)`. -/
theorem _root_.CommHopfAlgCat.Hom.exists_mapDomain_eq_of_subsingleton_nonabelianH1
    {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) {L : Type w}
    [CommRing L] [Algebra R L] [FaithfulSMul R L] [Algebra.IsInvariant R L Gal(L/R)]
    [TopologicalSpace Gal(L/R)] [ContinuousSMul Gal(L/R) (GaloisPoints R K L)]
    [Subsingleton (NonabelianH1 Gal(L/R)
      (GaloisPoints R (CommHopfAlgCat.quotient K (kernelHopfIdeal f)) L))]
    {x : WithConv (H →ₐ[R] R)} {y : WithConv (K →ₐ[R] L)}
    (hy : BialgHom.mapDomain f.hom y = AlgHom.mapValue (Algebra.ofId R L) x) :
    ∃ z : WithConv (K →ₐ[R] R), BialgHom.mapDomain f.hom z = x := by
  let q := (_root_.CommHopfAlgCat.mkQuotient K (kernelHopfIdeal f)).hom
  have hq : ⇑(BialgHom.mapDomain (A := L) q) = quotientPointsHom K (kernelHopfIdeal f) (.of R L) :=
    (coe_quotientPointsHom K _ (.of R L)).symm
  have hi : Function.Injective (GaloisPoints.map L q) :=
    GaloisPoints.map_injective_iff.2 <| BialgHom.mapDomain_injective_of_surjective _
      (_root_.CommHopfAlgCat.mkQuotient_surjective K (kernelHopfIdeal f))
  -- The points `y⁻¹ * γ(y)` are killed by `f`, so they lie in the kernel.
  have hc (γ : Gal(L/R)) : (GaloisPoints.equiv R K L y)⁻¹ * γ • GaloisPoints.equiv R K L y ∈
      Set.range (GaloisPoints.map L q) := by
    obtain ⟨c, hc⟩ := (mapPointsFunctor_app_eq_one_iff f (.of R L)
      (y⁻¹ * AlgHom.mapValue (γ : L →ₐ[R] L) y)).1 <| by
        rw [← BialgHom.mapDomain_apply]
        simp only [map_mul, map_inv, BialgHom.mapDomain_mapValue_apply, hy,
          AlgHom.mapValue_mapValue_ofId, inv_mul_cancel]
    exact ⟨GaloisPoints.equiv _ _ L c, by
      rw [GaloisPoints.map_equiv, hq, hc, map_mul, map_inv, GaloisPoints.smul_equiv]⟩
  -- The connecting class of `y` is trivial, so `y` can be changed to a fixed point.
  obtain ⟨b, hb⟩ := (NonabelianH1.mk_connecting_eq_one_iff (fun γ ↦ GaloisPoints.map_smul q γ)
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      continuous_of_discreteTopology hi fun _ _ ↦ isOpen_discrete _).isEmbedding hc).1
    (Subsingleton.elim _ _)
  obtain ⟨b, rfl⟩ := (GaloisPoints.equiv _ _ L).surjective b
  have hb₁ : GaloisPoints.map L f.hom (GaloisPoints.map L q (GaloisPoints.equiv _ _ L b)) = 1 := by
    rw [GaloisPoints.map_equiv, GaloisPoints.map_equiv, hq,
      mapDomain_quotientPointsHom_eq_one f le_rfl (.of R L) b, map_one]
  have hy₁ : GaloisPoints.map L f.hom (GaloisPoints.equiv R K L y) =
      GaloisPoints.ofRational R H L x := by
    rw [GaloisPoints.map_equiv, hy, GaloisPoints.ofRational_apply]
  refine ⟨(GaloisPoints.fixedPointsEquiv R K L).symm ⟨_, hb⟩,
    GaloisPoints.ofRational_injective R H L ?_⟩
  rw [← GaloisPoints.map_ofRational, GaloisPoints.ofRational_fixedPointsEquiv_symm]
  simp only [map_mul, hy₁, hb₁, mul_one]

/-- **Descent of a lift.** Let `f : G → G'` be a homomorphism of affine groups over `R`, and let `L`
be an extension of `R` such that `R` is the ring of invariants of `Gal(L/R)`, for instance a Galois
extension of fields. Suppose that every `1`-cocycle of `Gal(L/R)` in the `L`-points of the kernel of
`f`, continuous or not, is a coboundary. If a rational point `x` of `G'` lifts to a point `y` of
`G(L)`, it lifts to a rational point of `G`. -/
theorem _root_.CommHopfAlgCat.Hom.exists_mapDomain_eq_of_forall_exists_eq_inv_mul_mapValue
    {R : Type u} [CommRing R] {H K : _root_.CommHopfAlgCat.{v} R} (f : H ⟶ K) {L : Type w}
    [CommRing L] [Algebra R L] [FaithfulSMul R L] [Algebra.IsInvariant R L Gal(L/R)]
    (hH : ∀ c : Gal(L/R) → WithConv (CommHopfAlgCat.quotient K (kernelHopfIdeal f) →ₐ[R] L),
      (∀ γ δ, c (γ * δ) = c γ * AlgHom.mapValue (γ : L →ₐ[R] L) (c δ)) →
        ∃ b, ∀ γ, c γ = b⁻¹ * AlgHom.mapValue (γ : L →ₐ[R] L) b)
    {x : WithConv (H →ₐ[R] R)} {y : WithConv (K →ₐ[R] L)}
    (hy : BialgHom.mapDomain f.hom y = AlgHom.mapValue (Algebra.ofId R L) x) :
    ∃ z : WithConv (K →ₐ[R] R), BialgHom.mapDomain f.hom z = x := by
  -- For the discrete topology on `Gal(L/R)` every cocycle is continuous.
  let : TopologicalSpace Gal(L/R) := ⊥
  have : DiscreteTopology Gal(L/R) := ⟨rfl⟩
  have : ContinuousSMul Gal(L/R) (GaloisPoints R K L) := ⟨continuous_of_discreteTopology⟩
  have := GaloisPoints.subsingleton_nonabelianH1_of_forall_exists_eq_inv_mul_mapValue
    fun c _ ↦ hH c
  exact f.exists_mapDomain_eq_of_subsingleton_nonabelianH1 hy

end TauCeti.CommHopfAlgCat
