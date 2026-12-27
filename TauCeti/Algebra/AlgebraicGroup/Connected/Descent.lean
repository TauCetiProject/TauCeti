/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Contraction
public import Mathlib.RingTheory.FiniteStability
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.Coalgebra.GroupLike.ScalarAut
import TauCeti.AlgebraicGeometry.AugmentationPoint.ConnectedComponent

/-!
# The identity component under field extension, automorphisms and connected groups

For an affine group `G` of finite type over a field `k`, the identity component is cut out by the
Hopf ideal `TauCeti.HopfAlgebra.identityComponentHopfIdeal`. This file proves that the formation
of the identity component commutes with every extension `K / k` of the base field, with no
smoothness or perfectness hypothesis: the counit is a rational point of the connected spectrum of
`G°`, so `G°` is geometrically connected
(`TauCeti.geometricallyConnectedCommHopfAlgProperty.of_connectedSpace`), and `(G°)_K` is then the
connected component of the identity of `G_K`.

It also proves two facts about the identity component of a base change:

* over a base ring `k` and a field `L` over `k`, the action of `Aut(L / k)` on the scalar factor
  of `L ⊗[k] O(G)` preserves the ideal of the identity component of `G_L`;
* a homomorphism `M → G_K` from a geometrically connected affine group over an extension `K / k`
  kills every function on `G` vanishing on the identity component.

As an application, the smallest closed `k`-subgroup of `G` through whose base change to `K` a
family of homomorphisms from geometrically connected groups factors is geometrically connected,
provided this subgroup is of finite type.

## Main declarations

* `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal`: the identity component
  commutes with extension of the base field.
* `TauCeti.CommHopfAlgCat.map_mem_identityComponentHopfIdeal_baseChange_iff`: the identity
  component of a base-changed affine group is stable under `Aut(L / k)` acting on the scalar
  factor.
* `TauCeti.CommHopfAlgCat.apply_one_tmul_eq_zero_of_mem_identityComponentHopfIdeal`: a
  homomorphism from a geometrically connected group over an extension field kills the functions
  vanishing on the identity component.
* `geometricallyConnectedCommHopfAlgProperty_quotient_contractHopfIdeal_commonKernelHopfIdeal`:
  the smallest closed subgroup through whose base change a family of homomorphisms from
  geometrically connected groups factors is geometrically connected, when it is of finite type.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.34 (the identity component and its
  compatibility with field extension) and Proposition 2.37.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.CommHopfAlgCat

universe u u' v w

section GaloisStable

variable {k : Type u} {L : Type w} [CommRing k] [Field L] [Algebra k L]
variable {A : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k A]

/-- **The identity component of a base change is Galois stable.** Let `A` be the coordinate Hopf
algebra of an affine group of finite type over `k`, and `L` a field over `k`. An
automorphism `σ` of `L / k`, acting on the scalar factor of `L ⊗[k] A`, preserves the Hopf ideal
cutting out the identity component of the base change, and so does its inverse. -/
theorem map_mem_identityComponentHopfIdeal_baseChange_iff (σ : L ≃ₐ[k] L) {x : L ⊗[k] A} :
    TensorProduct.map σ.toLinearMap LinearMap.id x ∈
        HopfAlgebra.identityComponentHopfIdeal (k := L) (H := baseChange (K := L) A) ↔
      x ∈ HopfAlgebra.identityComponentHopfIdeal (k := L) (H := baseChange (K := L) A) := by
  let _ : IsNoetherianRing (baseChange (K := L) A) := Algebra.FiniteType.isNoetherianRing L _
  let τ : (L ⊗[k] A) ≃+* (L ⊗[k] A) := (ScalarAut.toAlgAut (A := (A : Type v)) σ).toRingEquiv
  -- `ScalarAut.toAlgAut σ` is defined as the congruence that `ScalarAut.smul_def` names.
  have hτ (y : L ⊗[k] A) : τ y = σ • y := (ScalarAut.smul_def σ y).symm
  have hτmap : τ x = TensorProduct.map σ.toLinearMap LinearMap.id x :=
    ScalarAut.toAlgAut_apply σ x
  have hz : PrimeSpectrum.comap (τ : (L ⊗[k] A) →+* (L ⊗[k] A))
      (Bialgebra.augmentationPoint L (baseChange (K := L) A)) =
        Bialgebra.augmentationPoint L (baseChange (K := L) A) :=
    AlgHom.comap_kernelPoint_of_apply_eq _ _ _ (σ : L →+* L) σ.injective fun y ↦ by
      simpa only [Bialgebra.counitAlgHom_apply, RingHom.coe_coe, hτ] using ScalarAut.counit_smul σ y
  rw [HopfAlgebra.mem_identityComponentHopfIdeal, HopfAlgebra.mem_identityComponentHopfIdeal,
    ← hτmap]
  exact PrimeSpectrum.apply_mem_connectedComponentIdeal_iff_of_comap_eq_self τ _ hz

end GaloisStable

section FieldExtension

variable {k : Type u} {K : Type u'} [Field k] [Field K] [Algebra k K]
variable {A : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k A]

/-- **The identity component commutes with extension of the base field.** Let `A` be the
coordinate Hopf algebra of an affine group `G` of finite type over a field `k`, and `K / k` a
field extension. The base change to `K` of the Hopf ideal of the identity component of `G` is the
Hopf ideal of the identity component of `G_K`: that is, `(G°)_K = (G_K)°`. No smoothness or
perfectness hypothesis is needed, and `K / k` may be inseparable. -/
theorem baseChangeHopfIdeal_identityComponentHopfIdeal :
    baseChangeHopfIdeal (K := K) (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := A)) =
      HopfAlgebra.identityComponentHopfIdeal (k := K) (H := baseChange (K := K) A) := by
  let _ : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let _ : IsNoetherianRing (baseChange (K := K) A) := Algebra.FiniteType.isNoetherianRing K _
  let I : HopfIdeal k A := HopfAlgebra.identityComponentHopfIdeal
  refine le_antisymm (HopfIdeal.toIdeal_le_toIdeal.mp ?_) fun x hx ↦ ?_
  · -- `A` maps to the connected quotient of `K ⊗[k] A` by the component ideal, compatibly with
    -- the counits, so this map kills the component ideal of `A`.
    rw [baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap,
      HopfAlgebra.identityComponentHopfIdeal_toIdeal,
      HopfAlgebra.identityComponentHopfIdeal_toIdeal]
    let C := PrimeSpectrum.connectedComponentIdeal
      (Bialgebra.augmentationPoint K (baseChange (K := K) A))
    let g := AlgHom.kernelPointConnectedComponentAlgHom
      (Bialgebra.counitAlgHom K (baseChange (K := K) A))
    let φ : A →+* (K ⊗[k] A) ⧸ C := (Ideal.Quotient.mk C).comp
      (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom
    have : ConnectedSpace (PrimeSpectrum ((K ⊗[k] A) ⧸ C)) :=
      PrimeSpectrum.connectedSpace_quotient_connectedComponentIdeal _
    have hz : PrimeSpectrum.comap φ (AlgHom.kernelPoint g) = Bialgebra.augmentationPoint k A :=
      AlgHom.comap_kernelPoint_of_apply_eq _ g φ (algebraMap k K) (algebraMap k K).injective
        fun y ↦ (AlgHom.kernelPointConnectedComponentAlgHom_mk _ _).trans (by
          simp [Bialgebra.counitAlgHom_apply, Algebra.algebraMap_eq_smul_one])
    intro y hy
    have h := PrimeSpectrum.connectedComponentIdeal_comap_le_ker φ (AlgHom.kernelPoint g)
    rw [hz] at h
    rw [Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp (h hy))
  · -- The identity component has connected spectrum and the counit as a rational point, so it is
    -- geometrically connected: the quotient morphism onto its base change kills the ideal of the
    -- identity component of the base change.
    have : ConnectedSpace (PrimeSpectrum (quotient A I)) := by
      -- Expose the quotient carrier of the bundled Hopf algebra.
      change ConnectedSpace (PrimeSpectrum
        (A ⧸ (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := A)).toIdeal))
      rw [HopfAlgebra.identityComponentHopfIdeal_toIdeal]
      exact PrimeSpectrum.connectedSpace_quotient_connectedComponentIdeal _
    have : ConnectedSpace (PrimeSpectrum (baseChange (K := K) (quotient A I))) :=
      ((geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k (quotient A I)).baseChange
        k K _).connectedSpace
    exact (mem_baseChangeHopfIdeal_iff I x).mpr (RingHom.mem_ker.mp
      (HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker
        (baseChangeMap (K := K) (mkQuotient A I)).hom (HopfIdeal.mem_toIdeal.mpr hx)))

/-- **A connected group maps into the identity component.** Let `A` be the coordinate Hopf algebra
of an affine group `G` of finite type over a field `k`, and `K / k` a field extension. Let
`g : M → G_K` be a homomorphism from a geometrically connected affine group `M` over `K` with
coordinate Hopf algebra `T`. A function `x` on `G` vanishing on the identity component of `G` is
killed by `g`. -/
theorem apply_one_tmul_eq_zero_of_mem_identityComponentHopfIdeal
    {T : _root_.CommHopfAlgCat.{max u' v} K} (hT : geometricallyConnectedCommHopfAlgProperty K T)
    (g : baseChange (K := K) A ⟶ T) {x : A}
    (hx : x ∈ HopfAlgebra.identityComponentHopfIdeal (k := k) (H := A)) :
    g.hom ((1 : K) ⊗ₜ[k] x) = 0 := by
  have : ConnectedSpace (PrimeSpectrum T) := hT.connectedSpace
  have h : (1 : K) ⊗ₜ[k] x ∈
      HopfAlgebra.identityComponentHopfIdeal (k := K) (H := baseChange (K := K) A) :=
    baseChangeHopfIdeal_identityComponentHopfIdeal (K := K) (A := A) ▸
      one_tmul_mem_baseChangeHopfIdeal hx
  exact RingHom.mem_ker.mp
    (HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker g.hom (HopfIdeal.mem_toIdeal.mpr h))

end FieldExtension

/-- **Groups generated by connected groups are connected.** Let `K / k` be a field extension,
`G` an affine group over `k` with coordinate Hopf algebra `H`, and `f i : M_i → G_K` a family of
homomorphisms from geometrically connected affine groups over `K`. The smallest closed
`k`-subgroup of `G` through whose base change to `K` every `f i` factors, cut out by
`contractHopfIdeal (commonKernelHopfIdeal f)`, is geometrically connected when it is of finite
type. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_contractHopfIdeal_commonKernelHopfIdeal
    {k : Type u} {K : Type u'} [Field k] [Field K] [Algebra k K]
    {H : _root_.CommHopfAlgCat.{v} k} {ι : Type*} {T : ι → _root_.CommHopfAlgCat.{max u' v} K}
    (f : ∀ i, baseChange (K := K) H ⟶ T i)
    (hT : ∀ i, geometricallyConnectedCommHopfAlgProperty K (T i))
    [Algebra.FiniteType k (quotient H (contractHopfIdeal (commonKernelHopfIdeal f)))] :
    geometricallyConnectedCommHopfAlgProperty k
      (quotient H (contractHopfIdeal (commonKernelHopfIdeal f))) := by
  set J := contractHopfIdeal (commonKernelHopfIdeal f)
  let I : HopfIdeal k (quotient H J) := HopfAlgebra.identityComponentHopfIdeal
  have hf (i : ι) :
      (baseChangeHopfIdeal (K := K) J).toIdeal ≤ RingHom.ker (f i).hom.toAlgHom.toRingHom :=
    (le_contractHopfIdeal_commonKernelHopfIdeal_iff f J).mp le_rfl i
  have hI'J : I.comapOfSurjective (mkQuotient H J).hom (mkQuotient_surjective H J) ≤ J := by
    refine (le_contractHopfIdeal_commonKernelHopfIdeal_iff f _).mpr fun i ↦ ?_
    rw [baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
    intro y hy
    have hcomp := congrArg (fun g ↦ g.hom ((1 : K) ⊗ₜ[k] y))
      (baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient J (f i) (hf i))
    simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hcomp
    rw [baseChangeMap_apply_tmul] at hcomp
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simpa only [AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeRight_apply,
      RingHom.coe_coe, BialgHom.coe_toAlgHom, ← hcomp] using
      apply_one_tmul_eq_zero_of_mem_identityComponentHopfIdeal (hT i)
      (baseChangeLiftQuotient J (f i) (hf i)) (HopfIdeal.mem_comapOfSurjective.mp hy)
  have : ConnectedSpace (PrimeSpectrum (quotient H J)) :=
    HopfAlgebra.identityComponentHopfIdeal_eq_bot_iff_connectedSpace.mp
      (eq_bot_of_comapOfSurjective_le I hI'J)
  exact geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k _

end TauCeti.CommHopfAlgCat
