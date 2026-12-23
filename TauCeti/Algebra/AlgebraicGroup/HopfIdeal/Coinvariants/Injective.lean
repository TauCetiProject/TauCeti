/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Quotient
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Galois
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Corestrict
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Injective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# The coordinate ring is injective over a normal subgroup

Let `G = Spec H` be an affine group over a commutative semisimple ring `k`, for example a field,
let `N` be the closed subgroup cut out by a Hopf ideal `I`, and let `B = H^{co H/I}` be the algebra
of functions on `G` invariant under right translation by `N`. Suppose that `G → Spec B` is an
`N`-torsor in the following sense: `H` is faithfully flat over `B`, and the canonical map

```text
H ⊗[B] H → H ⊗[k] (H ⧸ I),    a ⊗ b ↦ (a ⊗ 1) (id ⊗ π)(Δ b)
```

is injective, hence bijective. Then `H` is an injective comodule over `H ⧸ I`, and restriction of
representations from `G` to `N` preserves injective objects. Both conditions hold for every normal
closed subgroup `N` of an affine group over a field, of finite type or not, reduced or not.

The canonical map is the Galois map of the action of `N` on `G` by right translation
(`TauCeti.HopfIdeal.galoisMap_corestrict_eq_canonicalMap`), so the first statement is a case of
`TauCeti.IsRelativeHopfModule.injective_of_bijective_galoisMap`. For the second, an injective
representation `V` of `G` is a direct summand of `H ⊗ V`, which is a relative Hopf module over `H`.

## Main results

* `TauCeti.HopfIdeal.injective_corestrict_of_isRelativeHopfModule`: if `G → Spec B` is an
  `N`-torsor, every relative Hopf module over `H` is injective over `H ⧸ I`.
* `TauCeti.HopfIdeal.preservesInjectiveObjects_corestrict`: if `G → Spec B` is an `N`-torsor,
  restriction from `G` to `N` preserves injective objects.
* `TauCeti.HopfIdeal.IsNormal.injective_corestrict_self`: `H` is injective over `H ⧸ I` for a
  normal Hopf ideal `I`.
* `TauCeti.HopfIdeal.IsNormal.preservesInjectiveObjects_corestrict`: restriction to a normal closed
  subgroup preserves injective objects.

## References

* E. Cline, B. Parshall, L. Scott, *Induced modules and affine quotients*, Math. Ann. **230**
  (1977), 1–14, Proposition 2.1 and Theorem 4.3.
* M. Takeuchi, *Relative Hopf modules — equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471, Theorem 1.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w

section Torsor

variable {k : Type u} [CommRing k] [IsSemisimpleRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  (I : HopfIdeal k H)

/-- **Relative Hopf modules are injective over a subgroup with an affine quotient.** Let `k` be
a commutative semisimple ring, for example a field, and let `N` be the closed subgroup of
`G = Spec H` cut out by `I`. If `H` is faithfully flat over the algebra `B` of functions invariant
under right translation by `N`, and if the canonical map `H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective,
then every relative Hopf module over `H` is injective as a
comodule over `H ⧸ I`. -/
theorem injective_corestrict_of_isRelativeHopfModule
    (hflat : I.coinvariants.val.toRingHom.FaithfullyFlat)
    (hcan : Function.Injective I.canonicalMap)
    (M : Type w) [AddCommMonoid M] [Module k M] [Module H M] [IsScalarTower k H M] [Comodule k H M]
    [IsRelativeHopfModule k H H M] :
    Injective ((ComoduleCat.corestrict.{u, v, v, w}
      (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal).toCoalgHom).obj (.of k H M)) := by
  let π := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let := ComoduleAlgebra.Corestrict (A := H) π
  let : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict π.toCoalgHom
  have : IsRelativeHopfModule k (H ⧸ I.toIdeal) H M := .corestrict H M π
  have : Module.FaithfullyFlat I.coinvariants H := RingHom.faithfullyFlat_algebraMap_iff.1 hflat
  have hbij : Function.Bijective (ComoduleAlgebra.galoisMap I.coinvariants
      I.algebraMap_mem_coinvariants_corestrict) :=
    (congrArg (fun g : H ⊗[I.coinvariants] H →ₐ[H] H ⊗[k] (H ⧸ I.toIdeal) ↦ Function.Bijective g)
      I.galoisMap_corestrict_eq_canonicalMap).mpr ⟨hcan, I.canonicalMap_surjective⟩
  rw [ComoduleCat.corestrict_obj]
  exact IsRelativeHopfModule.injective_of_bijective_galoisMap (N := M) hbij

-- The diagonal coaction on a tensor product is not a global instance; see `Comodule.tensor`.
attribute [local instance] Comodule.tensor in
/-- **An injective representation is a direct summand of `H ⊗ V`.** An injective comodule `V` over
`H` is a retract of `H ⊗ V` with the diagonal coaction, through the morphism `v ↦ 1 ⊗ v`. -/
private noncomputable def retractTensor (V : ComoduleCat.{u, v, max v w} k H) [Injective V] :
    Retract V (.of k H (H ⊗[k] V)) :=
  let η : Comodule.Hom k H V (H ⊗[k] V) :=
    { toLinearMap := TensorProduct.mk k H V 1
      map_coact := LinearMap.ext fun v ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
          Comodule.tensor_coact, Comodule.tensorCoact_tmul, ComoduleAlgebra.coact_one,
          Algebra.TensorProduct.one_def]
        induction Comodule.coact (R := k) (C := H) v with
        | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
        | tmul v h => simp }
  let ι : V ⟶ .of k H (H ⊗[k] V) := ComoduleCat.ofHom (R := k) (C := H) η
  have : Mono ι := by
    have : FaithfulSMul k H :=
      (faithfulSMul_iff_algebraMap_injective k H).2 (Bialgebra.algebraMap_injective H)
    have : Module.Projective k V := Module.projective_of_isSemisimpleRing k V
    exact ConcreteCategory.mono_of_injective ι (Module.Flat.tensorProduct_mk_injective k V H)
  { i := ι, r := Injective.factorThru (𝟙 V) ι, retract := Injective.comp_factorThru _ _ }

-- The diagonal coaction on a tensor product is not a global instance; see `Comodule.tensor`.
attribute [local instance] Comodule.tensor in
/-- **Restriction to a subgroup with an affine quotient preserves injectives.** Let `k` be a
commutative semisimple ring, for example a field, and let `N` be the closed subgroup of `G = Spec H`
cut out by `I`. If `H` is faithfully flat over the algebra `B` of functions invariant under right
translation by `N`, and if the canonical map `H ⊗[B] H → H ⊗[k] (H ⧸ I)` is injective, then
restriction of representations from `G` to `N`
preserves injective objects. -/
theorem preservesInjectiveObjects_corestrict
    (hflat : I.coinvariants.val.toRingHom.FaithfullyFlat)
    (hcan : Function.Injective I.canonicalMap) :
    (ComoduleCat.corestrict.{u, v, v, max v w}
      (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal).toCoalgHom).PreservesInjectiveObjects where
  injective_obj {V} _ := by
    have : IsRelativeHopfModule k H H (H ⊗[k] V) := IsRelativeHopfModule.tensor k H H H V
    have := I.injective_corestrict_of_isRelativeHopfModule hflat hcan (H ⊗[k] V)
    exact ((retractTensor.{u, v, w} V).map _).injective

end Torsor

section Normal

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {I : HopfIdeal k H}

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

/-- **The coordinate ring is injective over a normal subgroup.** Let `H` be a commutative Hopf
algebra over a field and let `I` be a normal Hopf ideal. Then `H` is an injective comodule over
`H ⧸ I`. No finiteness or reducedness is assumed. -/
theorem IsNormal.injective_corestrict_self (hI : I.IsNormal) :
    Injective ((ComoduleCat.corestrict.{u, u, u, u}
      (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal).toCoalgHom).obj (.of k H H)) :=
  I.injective_corestrict_of_isRelativeHopfModule
    (hI.isHopfSubalgebra_coinvariants (H := .of k H)).faithfullyFlat_val
    (hI.canonicalMap_bijective (H := .of k H)).1 H

/-- **Restriction to a normal subgroup preserves injectives.** Let `H` be a commutative Hopf algebra
over a field and let `I` be a normal Hopf ideal. Then corestriction of comodules along `H → H ⧸ I`
preserves injective objects. No finiteness or reducedness is assumed. -/
theorem IsNormal.preservesInjectiveObjects_corestrict (hI : I.IsNormal) :
    (ComoduleCat.corestrict.{u, u, u, max u w}
      (Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal).toCoalgHom).PreservesInjectiveObjects :=
  HopfIdeal.preservesInjectiveObjects_corestrict.{u, u, w} I
    (hI.isHopfSubalgebra_coinvariants (H := .of k H)).faithfullyFlat_val
    (hI.canonicalMap_bijective (H := .of k H)).1

end Normal

end TauCeti.HopfIdeal
