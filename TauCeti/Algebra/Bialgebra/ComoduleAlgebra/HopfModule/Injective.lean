/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule
public import TauCeti.Algebra.Coalgebra.Comodule.Abelian
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Exact
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.LinearHom
import TauCeti.Algebra.Coalgebra.Comodule.Finite.InjectiveCriterion
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Relative Hopf modules on a torsor are injective comodules

Let `H` be a commutative Hopf algebra over a commutative semisimple ring `k`, for example a
field, and let `A` be a commutative `H`-comodule
algebra that is faithfully flat over an algebra `B` acting by coinvariants, with a bijective Galois
map. Geometrically, `X = Spec A` is a torsor over `Spec B` for the affine group scheme `G = Spec H`.
This file proves that every relative Hopf module over `A`, in particular `A` itself, is an injective
`H`-comodule.

It is enough to extend a morphism `V → N` to `W`, where `V → W` is an injective morphism of
finitely generated comodules (`TauCeti.ComoduleCat.injective_iff_forall_finite`). The restriction
`Hom_k(W, N) → Hom_k(V, N)` is a surjective morphism of relative Hopf modules, so it is surjective
on coinvariants, and the coinvariants are the comodule morphisms.

## Main results

* `TauCeti.IsRelativeHopfModule.exists_hom_comp_eq`: over a commutative semiring, comodule
  morphisms into a relative Hopf module on a torsor extend along a morphism to a finite projective
  comodule that has a linear retraction.
* `TauCeti.IsRelativeHopfModule.injective_of_bijective_galoisMap`: over a commutative semisimple
  ring, a relative Hopf module on a torsor is an injective comodule.

## References

* E. Cline, B. Parshall, L. Scott, *Induced modules and affine quotients*, Math. Ann. **230**
  (1977), 1–14.
* M. Takeuchi, *Relative Hopf modules — equivalences and freeness criteria*, J. Algebra **60**
  (1979), 452–471.
* H.-J. Schneider, *Principal homogeneous spaces for arbitrary Hopf algebras*, Israel J. Math.
  **72** (1990), 167–195.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

section Extension

variable {R H A B N V W : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [CommRing B] [Algebra R B] [Algebra B A] [IsScalarTower R B A] [Module.FaithfullyFlat B A]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N] [Comodule R H N]
  [IsRelativeHopfModule R H A N]
  [AddCommMonoid V] [Module R V] [Comodule R H V]
  [AddCommMonoid W] [Module R W] [Comodule R H W] [Module.Finite R W] [Module.Projective R W]
  {hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A}

-- The coaction on linear maps is not a global instance; see `Comodule.linearHom`.
attribute [local instance] Comodule.linearHom in
/-- **Extension of morphisms into a relative Hopf module.** Let `A` be faithfully flat over `B` with
a bijective Galois map, and let `N` be a relative Hopf module over `A`. Let `i : V → W` be a
morphism of comodules with a linear retraction `r`, which need not respect the coactions, and let
`W` be finite and projective over `R`. Then every comodule morphism `V → N` extends along `i` to a
comodule morphism `W → N`. No finiteness hypothesis on `V` is needed, because it follows from the
retraction. -/
theorem exists_hom_comp_eq (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB))
    (i : Comodule.Hom R H V W) {r : W →ₗ[R] V} (hr : r ∘ₗ i.toLinearMap = .id)
    (f : Comodule.Hom R H V N) : ∃ g : Comodule.Hom R H W N, g.comp i = f := by
  let : Module B N := Module.compHom N (algebraMap B A)
  have : IsScalarTower B A N := .of_compHom B A N
  have : IsScalarTower R B N := .to₁₂₄ R B A N
  have : Module.Finite R V := .of_surjective r (LinearMap.surjective_of_comp_eq_id _ _ hr)
  have : Module.Projective R V := .of_split i.toLinearMap r hr
  have := linearHom R H A N V
  have := linearHom R H A N W
  -- Restriction along `i` is a surjective morphism of relative Hopf modules.
  let F : (W →ₗ[R] N) →ₗ[A] (V →ₗ[R] N) := LinearMap.lcomp A N i.toLinearMap
  have hFi : F.restrictScalars R = (i.linearHomPrecomp (N := N)).toLinearMap := by
    ext1 q
    rw [Comodule.Hom.linearHomPrecomp_toLinearMap, LinearMap.restrictScalars_apply,
      LinearMap.lcomp_apply', LinearMap.lcomp_apply']
  have hF (q : W →ₗ[R] N) : Comodule.coact (R := R) (C := H) (F q) =
      (F.restrictScalars R).rTensor H (Comodule.coact q) := by
    rw [LinearMap.rTensor_def, hFi, Comodule.Hom.map_coact_apply, ← Comodule.Hom.coe_toLinearMap,
      ← hFi, LinearMap.restrictScalars_apply]
  have hFsurj : Function.Surjective F := fun q ↦ ⟨q ∘ₗ r, by
    rw [LinearMap.lcomp_apply', LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩
  have hf : f.toLinearMap ∈ coinvariants B (V →ₗ[R] N) hB :=
    (mem_coinvariants_linearHom_iff hB).2 f.map_coact
  rw [← map_coinvariants_of_surjective hβ F hF hFsurj] at hf
  obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.1 hf
  refine ⟨⟨g, (mem_coinvariants_linearHom_iff hB).1 hg⟩, Comodule.Hom.toLinearMap_injective ?_⟩
  rw [Comodule.Hom.comp_toLinearMap, ← hgf, LinearMap.restrictScalars_apply, LinearMap.lcomp_apply']

end Extension

universe u v w

variable {k : Type u} {H : Type v} {A B : Type*} {N : Type w} [CommRing k]
  [IsSemisimpleRing k] [CommSemiring H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [ComoduleAlgebra k H A] [CommRing B] [Algebra k B] [Algebra B A]
  [IsScalarTower k B A] [Module.FaithfullyFlat B A]
  {hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants k H A}
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
  [IsRelativeHopfModule k H A N]

/-- **Extension along injective morphisms.** Let `A` be faithfully flat over `B` with a bijective
Galois map, and let `N` be a relative Hopf module over `A`. Over a commutative semisimple ring,
every comodule morphism `V → N` extends along every injective morphism `V → W` to a finitely
generated comodule `W`. -/
private theorem exists_hom_comp_eq_of_injective {V W : Type*}
    [AddCommMonoid V] [Module k V] [Comodule k H V]
    [AddCommMonoid W] [Module k W] [Comodule k H W] [Module.Finite k W]
    (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB))
    (i : Comodule.Hom k H V W) (hi : Function.Injective i) (f : Comodule.Hom k H V N) :
    ∃ g : Comodule.Hom k H W N, g.comp i = f := by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  have : Module.Projective k W := Module.projective_of_isSemisimpleRing k W
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property i.toLinearMap hi .id
  exact exists_hom_comp_eq hβ i hr f

/-- **Relative Hopf modules on a torsor are injective comodules.** Let `k` be a commutative
semisimple ring, for example a field, and let `A` be an `H`-comodule algebra that is faithfully flat
over `B` with a bijective Galois map. Then every relative Hopf module over `A` is an injective
`H`-comodule. For `N = A` this says that `A` is an injective `H`-comodule. -/
theorem injective_of_bijective_galoisMap
    (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB)) :
    Injective (ComoduleCat.of.{u, v, w} k H N) := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup k
  have : Module.Projective k H := Module.projective_of_isSemisimpleRing k H
  exact (ComoduleCat.injective_iff_forall_finite _).2 fun _ _ _ _ i hi f ↦
    exists_hom_comp_eq_of_injective hβ i hi f

end TauCeti.IsRelativeHopfModule
