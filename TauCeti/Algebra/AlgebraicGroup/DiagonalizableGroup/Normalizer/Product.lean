/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.IteratedTensorProduct

/-!
# Adjoint weights and Weyl groups in a finite product

Let an affine group `G = Spec A` over a commutative ring `R` be the product of affine groups
`G i = Spec (H i)`, for `i` in a finite type. Let `D(X) → G` be a homomorphism from a diagonalizable
group, with coordinate map `π : A → R[X]`. Assume that its projection to every factor is the
composite of a homomorphism `D(Y i) → G i`, with coordinate map `ρ i`, and the homomorphism
`D(X) → D(Y i)` given by `q i : Y i →* X`. The main example is a maximal torus of `G`, which is a
product of maximal tori of the factors. This file compares the adjoint weights and the Weyl group of
`D(X)` in `G` with those of `D(Y i)` in `G i`.

The product decomposition is given by the coordinate maps `p i : H i → A` of the projections, which
need not be the standard ones. So the results apply to groups that become products only after an
extension of the base ring, such as Weil restrictions.

## Main results

* `TauCeti.CommHopfAlgCat.bijective_dualCotangentMap_pi`: the Lie algebra of a product is the
  product of the Lie algebras.
* `TauCeti.CommHopfAlgCat.mem_nontrivialAdjointWeights_iff_exists_factor`: the nontrivial adjoint
  weights of a product are those of the factors.
* `TauCeti.CommHopfAlgCat.mem_weylGroup_of_forall_factor`: elements of the Weyl groups of the
  factors give an element of the Weyl group of the product.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.
-/

public section

open CategoryTheory TauCeti WithConv
open CommHopfAlgCat (iteratedTensorProduct includeFactor iteratedTensorProductDesc
  iteratedTensorProductPointsMulEquiv)

namespace TauCeti.CommHopfAlgCat

universe u v

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] {H : ι → _root_.CommHopfAlgCat.{u} R}
  {G : _root_.CommHopfAlgCat.{u} R} (p : ∀ i, H i ⟶ G) [IsIso (iteratedTensorProductDesc R H p)]
  {X : Type*} {Y : ι → Type*} [CommGroup X] [∀ i, CommGroup (Y i)]
  {π : G →ₐc[R] MonoidAlgebra R X} {ρ : ∀ i, H i →ₐc[R] MonoidAlgebra R (Y i)}
  {q : ∀ i, Y i →* X}

/-- Algebra maps out of the coordinate algebra of a product are determined by their restrictions to
the factors. -/
private theorem algHom_ext_factor {A : Type*} [CommRing A] [Algebra R A] {f g : G →ₐ[R] A}
    (h : ∀ i, f.comp (p i).hom.toAlgHom = g.comp (p i).hom.toAlgHom) : f = g := by
  let d := iteratedTensorProductDesc R H p
  have hd : Function.Surjective d.hom.toAlgHom :=
    (_root_.CommHopfAlgCat.isoEquivBialgEquiv (asIso d)).surjective
  refine (AlgHom.cancel_right hd).mp
    (_root_.CommHopfAlgCat.iteratedTensorProduct_algHom_ext fun i x ↦ ?_)
  have hx : d.hom ((includeFactor R H i).hom x) = (p i).hom x :=
    _root_.CommHopfAlgCat.includeFactor_iteratedTensorProductDesc_apply R H p i x
  simpa [hx] using AlgHom.congr_fun (h i) x

/-- The Lie algebra of a product is the product of the Lie algebras of the factors, through the
differentials of the projections. -/
theorem bijective_dualCotangentMap_pi :
    Function.Bijective fun (v : Module.Dual R (Bialgebra.CotangentSpace R G)) (i : ι) ↦
      Derivation.dualCotangentMap (p i).hom v := by
  let d := iteratedTensorProductDesc R H p
  let e : iteratedTensorProduct R H ≃ₐc[R] G := _root_.CommHopfAlgCat.isoEquivBialgEquiv (asIso d)
  let c (A : Type u) [CommRing A] [HopfAlgebra R A] :=
    Derivation.cotangentLinearEquiv (R := R) (A := A) (B := R)
  convert ((c _).trans ((_root_.CommHopfAlgCat.derivationPiLieEquiv R H R).toLinearEquiv.trans
    (LinearEquiv.piCongrRight fun i ↦ (c (H i)).symm))).bijective.comp
      e.dualCotangentMap_bijective using 1
  funext v i
  have hp : (p i).hom = e.toBialgHom.comp (includeFactor R H i).hom :=
    congr(($(_root_.CommHopfAlgCat.includeFactor_iteratedTensorProductDesc R H p i)).hom).symm
  refine (LinearEquiv.symm_apply_eq _).mpr ?_ |>.symm
  rw [hp, Derivation.dualCotangentMap_comp, LinearMap.comp_apply,
    Derivation.cotangentLinearEquiv_dualCotangentMap]
  exact _root_.CommHopfAlgCat.derivationPiLieEquiv_apply R H R _ i

section AdjointWeight

variable [Module.Finite R (Bialgebra.CotangentSpace R G)]
  [Module.Projective R (Bialgebra.CotangentSpace R G)]
  [∀ i, Module.Finite R (Bialgebra.CotangentSpace R (H i))]
  [∀ i, Module.Projective R (Bialgebra.CotangentSpace R (H i))]

/-- **The nontrivial adjoint weights of a product are those of the factors.** -/
theorem mem_nontrivialAdjointWeights_iff_exists_factor
    (h : ∀ i, π.comp (p i).hom = (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i))
    (hq : ∀ i, Function.Injective (q i)) {χ : X} :
    χ ∈ Derivation.nontrivialAdjointWeights π ↔
      ∃ i, ∃ α ∈ Derivation.nontrivialAdjointWeights (ρ i), q i α = χ := by
  have hb := bijective_dualCotangentMap_pi p
  simp only [Derivation.mem_nontrivialAdjointWeights]
  constructor
  · rintro ⟨hχ, hv⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hv
    obtain ⟨i, hi⟩ : ∃ i, Derivation.dualCotangentMap (p i).hom v ≠ 0 := by
      by_contra! hc
      exact hv0 (hb.injective (funext fun i ↦ by simpa using hc i))
    have hw := (p i).hom.dualCotangentMap_mem_adjointWeightSpace π χ hv
    rw [h, Derivation.adjointWeightSpace_mapDomainBialgHom_comp] at hw
    obtain ⟨m, hm, hm0⟩ : ∃ m ∈ q i ⁻¹' {χ}, Derivation.adjointWeightSpace (ρ i) m ≠ ⊥ := by
      by_contra! hc
      have h0 : ⨆ m ∈ q i ⁻¹' {χ}, Derivation.adjointWeightSpace (ρ i) m = ⊥ :=
        iSup₂_eq_bot.mpr hc
      exact hi (by rwa [h0, Submodule.mem_bot] at hw)
    exact ⟨i, m, ⟨fun h1 ↦ hχ (by rw [← hm, h1, map_one]), hm0⟩, hm⟩
  · rintro ⟨i, α, ⟨hα, hv⟩, rfl⟩
    refine ⟨(map_ne_one_iff _ (hq i)).mpr hα, fun h0 ↦ ?_⟩
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hv
    classical
    obtain ⟨v, hv⟩ := hb.surjective (Pi.single i y)
    have hv' : Derivation.dualCotangentMap (p i).hom v = y := by simpa using congrFun hv i
    have hy' : y ∈ Derivation.adjointWeightSpace (π.comp (p i).hom) (q i α) := by
      rw [h, Derivation.adjointWeightSpace_mapDomainBialgHom_comp]
      exact Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem rfl hy)
    have hz := (p i).hom.projection_dualCotangentMap π (q i α) v
    rw [hv', Submodule.projection_apply_of_mem_left _ hy'] at hz
    refine hy0 (hz.trans ?_)
    have h1 := Submodule.projection_apply_mem (π.isCompl_adjointWeightSpace (q i α)) v
    exact (congrArg _ ((Submodule.mem_bot R).mp (h0.le h1))).trans (map_zero _)

end AdjointWeight

section WeylGroup

variable [ConnectedSpace (PrimeSpectrum R)]

/-- **The Weyl group of a product contains the products of the Weyl groups of the factors.** -/
theorem mem_weylGroup_of_forall_factor (hπ : Function.Surjective π)
    (hρ : ∀ i, Function.Surjective (ρ i))
    (h : ∀ i, π.comp (p i).hom = (MonoidAlgebra.mapDomainBialgHom R (q i)).comp (ρ i))
    {w : MulAut X} {v : ∀ i, MulAut (Y i)} (hv : ∀ i, v i ∈ BialgHom.weylGroup (ρ i) (hρ i))
    (hw : ∀ i y, w (q i y) = q i (v i y)) : w ∈ BialgHom.weylGroup π hπ := by
  simp only [BialgHom.mem_weylGroup_iff] at hv ⊢
  choose n hn using hv
  let d := iteratedTensorProductDesc R H p
  let g : WithConv (G →ₐ[R] R) := BialgHom.mapDomain (inv d).hom
    ((iteratedTensorProductPointsMulEquiv R (.of R R) H).symm n)
  have hg (i : ι) : BialgHom.mapDomain (p i).hom g = n i := by
    have hd : p i ≫ inv d = includeFactor R H i := by
      rw [IsIso.comp_inv_eq]
      exact (_root_.CommHopfAlgCat.includeFactor_iteratedTensorProductDesc R H p i).symm
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp, hd]
    exact (_root_.CommHopfAlgCat.iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain
      R (.of R R) H _ i).symm.trans (congrFun (MulEquiv.apply_symm_apply _ n) i)
  refine ⟨g, algHom_ext_factor p fun i ↦ ?_⟩
  have h' : π.toAlgHom.comp (p i).hom.toAlgHom =
      (MonoidAlgebra.mapDomainBialgHom R (q i)).toAlgHom.comp (ρ i).toAlgHom := by
    rw [← BialgHom.comp_toAlgHom, h, BialgHom.comp_toAlgHom]
  have hwq : (MonoidAlgebra.domCongr R R w).toAlgHom.comp
      (MonoidAlgebra.mapDomainBialgHom R (q i)).toAlgHom =
        (MonoidAlgebra.mapDomainBialgHom R (q i)).toAlgHom.comp
          (MonoidAlgebra.domCongr R R (v i)).toAlgHom := by
    ext y
    simp [hw]
  rw [AlgHom.comp_assoc, ← BialgHom.comp_pointConjugationAlgHom_mapDomain, map_inv, hg,
    ← AlgHom.comp_assoc, h', AlgHom.comp_assoc, hn, ← AlgHom.comp_assoc, ← hwq, AlgHom.comp_assoc,
    AlgHom.comp_assoc, h']

end WeylGroup

end TauCeti.CommHopfAlgCat
