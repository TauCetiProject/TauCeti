/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Injective
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
import TauCeti.Algebra.Coalgebra.Comodule.Induced.Section
import TauCeti.Algebra.Coalgebra.Comodule.LeftRegular

/-!
# Geometric reductivity of subgroups with an affine quotient

Let `f : O(G) → O(H)` be the restriction of functions along a homomorphism `H → G` of affine groups
over a field, for example the inclusion of a closed subgroup. If `G` is geometrically reductive,
then `H` need not be: the additive group is a subgroup of `SL₂`. This file proves that `H` is
geometrically reductive if there is a _total integral_, that is, a morphism of `H`-comodules
`γ : O(H) → O(G)` with `γ 1 = 1`. Such a `γ` exists if `O(G)` is an injective `H`-comodule. For a
closed subgroup of an algebraic group, Cline, Parshall and Scott prove that this is equivalent to
`G/H` being affine. In particular `γ` exists for each normal closed subgroup, reduced or not.

For the proof, let `φ` be a nonzero invariant functional on a finite-dimensional representation `V`
of `H`, and let `φ v = 1`. The total integral gives the element `m = ∑ v₀ ⊗ γ v₁` of the induced
representation of `G`, and the function on `G` that `φ` makes of `m` is the constant `1`. So
geometric reductivity of `G` gives an invariant polynomial function on the dual of the induced
representation, with a nonzero value at the composite of `φ` with evaluation at the identity.
Evaluation is a morphism of representations of `H`, and it sends this invariant to the required
invariant of `Sym V`.

## Main results

* `BialgHom.isGeometricallyReductive_of_leftColinear`: the criterion for bialgebras, with a map `γ`
  that commutes with the left coactions.
* `BialgHom.isGeometricallyReductive_of_comoduleHom`: the criterion for Hopf algebras, with a total
  integral.
* `BialgHom.isGeometricallyReductive_of_injective_corestrict`: `H` is geometrically reductive if
  `G` is and `O(G)` is an injective `H`-comodule.
* `TauCeti.HopfIdeal.isGeometricallyReductive_quotient_of_faithfullyFlat`: a closed subgroup `H` is
  geometrically reductive if `G` is and `G` is an `H`-torsor over the spectrum of the
  `H`-invariant functions.
* `TauCeti.HopfIdeal.IsNormal.isGeometricallyReductive_quotient`: a normal closed subgroup of a
  geometrically reductive group is geometrically reductive.

## References

* E. Cline, B. Parshall, L. Scott, *Induced modules and affine quotients*, Math. Ann. **230**
  (1977), 1–14.
* Y. Doi, *Algebras with total integrals*, Comm. Algebra **13** (1985), 2137–2159.
* H. Borsari, W. Ferrer Santos, *Geometrically reductive Hopf algebras*, J. Algebra **152** (1992),
  65–77.
-/

public section

open CategoryTheory
open scoped TensorProduct
open TauCeti TauCeti.Bialgebra TauCeti.ComoduleAlgebra TauCeti.Comodule

universe u v w x

attribute [local instance] ComoduleAlgebra.symmetricAlgebra

namespace BialgHom

variable {k : Type u} [Field k]

section Bialgebra

variable {H : Type v} [CommSemiring H] [Bialgebra k H] {K : Type w} [CommSemiring K]
  [Bialgebra k K]

/-- Let `f : H → K` be a morphism of commutative bialgebras over a field, and let `H` be
geometrically reductive. If a linear map `γ : K → H` commutes with the left coactions of `K` and
satisfies `γ 1 = 1`, then `K` is geometrically reductive. No antipode is needed. -/
theorem isGeometricallyReductive_of_leftColinear (f : H →ₐc[k] K)
    (hH : IsGeometricallyReductive k H) (γ : K →ₗ[k] H)
    (hγ : (f.toCoalgHom : H →ₗ[k] K).rTensor H ∘ₗ Coalgebra.comul ∘ₗ γ =
      γ.lTensor K ∘ₗ Coalgebra.comul)
    (h1 : γ 1 = 1) : IsGeometricallyReductive k K := by
  let : Ring H := Algebra.semiringToRing k
  refine .of_forall_exists_lift_ne_zero fun V _ _ _ _ φ h0 hφ ↦ ?_
  obtain ⟨v, hv⟩ := LinearMap.surjective h0 1
  let M := induced f.toCoalgHom V
  let m : M := ⟨γ.lTensor V (coact v), lTensor_coact_mem_induced hγ v⟩
  let _ : Comodule k K M := Corestrict f.toCoalgHom
  let e : Comodule.Hom k K M V := inducedEval f.toCoalgHom
  let ψ : Module.Dual k M := φ ∘ₗ e.toLinearMap
  -- The functional `φ` sends the `V`-valued function `m` on `G` to the constant `γ 1 = 1`.
  have hm : ψ.rTensor H (coact (R := k) (C := H) m) = (1 : k) ⊗ₜ[k] 1 := by
    rw [LinearMap.rTensor_comp_apply, rTensor_inducedEval_coact, ← LinearMap.lTensor_rTensor_comm,
      hφ, hv, LinearMap.lTensor_tmul, h1]
  have hψ : ψ m = 1 := by
    have h := congr((Coalgebra.counit (R := k) (A := H)).lTensor k $hm)
    rw [LinearMap.lTensor_rTensor_comm, lTensor_counit_coact, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, Bialgebra.counit_one] at h
    simpa using congr(TensorProduct.rid k k $h)
  obtain ⟨d, hd, F, hF, hFd, hF1⟩ := hH.exists_lift_eq_apply_pow (hm.trans (by rw [hψ]))
  refine ⟨d, hd, SymmetricAlgebra.map k e.toLinearMap F,
    e.map_mem_coinvariants_symmetricAlgebra ?_,
    SymmetricAlgebra.map_mem_homogeneousSubmodule _ hFd, ?_⟩
  · rw [f.symmetricAlgebra_corestrict]
    exact f.coinvariants_le_coinvariants_corestrict hF
  · rw [← AlgHom.comp_apply, SymmetricAlgebra.lift_comp_map, hF1, hψ, one_pow]
    exact one_ne_zero

end Bialgebra

section HopfAlgebra

/-- **Geometric reductivity descends along a total integral.** Let `f : H → K` be a morphism of
commutative Hopf algebras over a field, and let `H` be geometrically reductive. If there is a
morphism `γ : K → H` of right `K`-comodules with `γ 1 = 1`, then `K` is geometrically reductive. -/
theorem isGeometricallyReductive_of_comoduleHom {H : Type v} [CommSemiring H]
    [HopfAlgebra k H] {K : Type w} [CommSemiring K] [HopfAlgebra k K] (f : H →ₐc[k] K)
    (hH : IsGeometricallyReductive k H)
    (γ : letI : Comodule k K H := Corestrict f.toCoalgHom; Comodule.Hom k K K H) (h1 : γ 1 = 1) :
    IsGeometricallyReductive k K := by
  let _ : Comodule k K H := Corestrict f.toCoalgHom
  refine f.isGeometricallyReductive_of_leftColinear hH
    (HopfAlgebra.antipode k ∘ₗ γ.toLinearMap ∘ₗ HopfAlgebra.antipode k) ?_ (by simp [h1])
  -- The antipode exchanges the left and the right coaction of `K`.
  have hcoactH (z : H ⊗[k] H) : (f.toCoalgHom : H →ₗ[k] K).rTensor H
      (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
        (TensorProduct.comm k H H z)) =
      TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
        (TensorProduct.comm k H K (TensorProduct.map .id f.toCoalgHom.toLinearMap z)) := by
    induction z with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a b => simp
  have hcoactK (z : K ⊗[k] K) : TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
      (TensorProduct.comm k H K (TensorProduct.map γ.toLinearMap .id
        (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
          (TensorProduct.comm k K K z)))) =
      (HopfAlgebra.antipode k ∘ₗ γ.toLinearMap ∘ₗ HopfAlgebra.antipode k).lTensor K z := by
    induction z with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul a b => simp
  ext x
  have hx := γ.map_coact_apply (HopfAlgebra.antipode k x)
  rw [Comodule.corestrict_coact_apply, instSelf_coact, instSelf_coact,
    HopfAlgebra.antipode_comul_antidistrib_apply] at hx
  simp only [LinearMap.comp_apply, HopfAlgebra.antipode_comul_antidistrib_apply]
  rw [hcoactH, Comodule.Hom.coe_toLinearMap, ← hx, hcoactK]

/-- **Geometric reductivity passes to subgroups over which the group is injective.** Let
`f : H → K` be a morphism of commutative Hopf algebras over a field. If `H` is geometrically
reductive, and injective as a comodule over `K`, then `K` is geometrically reductive. -/
theorem isGeometricallyReductive_of_injective_corestrict {H K : Type v} [CommSemiring H]
    [HopfAlgebra k H] [CommSemiring K] [HopfAlgebra k K] (f : H →ₐc[k] K)
    (hH : IsGeometricallyReductive k H)
    [Injective ((ComoduleCat.corestrict.{u, v, v, v} f.toCoalgHom).obj (.of k H H))] :
    IsGeometricallyReductive k K := by
  have hone : letI : Comodule k K H := Comodule.Corestrict f.toCoalgHom
      coact (R := k) (C := K) (1 : H) = 1 ⊗ₜ[k] 1 := by
    rw [Comodule.corestrict_coact_apply, coact_one, Algebra.TensorProduct.one_def]
    simp
  obtain ⟨γ, h1⟩ := ComoduleCat.exists_hom_apply_one_eq_of_injective.{u, v, v}
    ((ComoduleCat.corestrict.{u, v, v, v} f.toCoalgHom).obj (.of k H H)) (x := (1 : H)) hone
  exact f.isGeometricallyReductive_of_comoduleHom hH γ h1

end HopfAlgebra

end BialgHom

namespace TauCeti.HopfIdeal

/-- **Subgroups with an affine quotient.** Let `N` be the closed subgroup cut out by `I` in a
geometrically reductive affine group `G = Spec H`. If `H` is faithfully flat over the algebra `B` of
functions invariant under right translation by `N`, and the canonical map
`H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective, then `N` is geometrically reductive. -/
theorem isGeometricallyReductive_quotient_of_faithfullyFlat {k : Type u} [Field k] {H : Type v}
    [CommRing H] [HopfAlgebra k H] (I : HopfIdeal k H)
    (hflat : I.coinvariants.val.toRingHom.FaithfullyFlat)
    (hcan : Function.Injective I.canonicalMap) (hH : IsGeometricallyReductive k H) :
    IsGeometricallyReductive k (H ⧸ I.toIdeal) :=
  have := I.injective_corestrict_of_isRelativeHopfModule hflat hcan H
  BialgHom.isGeometricallyReductive_of_injective_corestrict
    (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal) hH

/-- **A normal closed subgroup of a geometrically reductive group is geometrically reductive.** The
group and the subgroup need not be reduced or of finite type. -/
theorem IsNormal.isGeometricallyReductive_quotient {k : Type u} [Field k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] {I : HopfIdeal k H} (hI : I.IsNormal)
    (hH : IsGeometricallyReductive k H) :
    IsGeometricallyReductive k (H ⧸ I.toIdeal) :=
  have := hI.injective_corestrict_self
  BialgHom.isGeometricallyReductive_of_injective_corestrict
    (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal) hH

end TauCeti.HopfIdeal
