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

/-!
# Relative Hopf modules on a torsor are injective comodules

Let `H` be a commutative Hopf algebra over a field `k`, and let `A` be a commutative `H`-comodule
algebra that is faithfully flat over an algebra `B` acting by coinvariants, with a bijective Galois
map. Geometrically, `X = Spec A` is a torsor over `Spec B` for the affine group scheme `G = Spec H`.
This file proves that every relative Hopf module over `A`, in particular `A` itself, is an injective
`H`-comodule.

It is enough to extend a morphism `V → N` to `W`, where `V → W` is an injective morphism of
finite-dimensional comodules (`TauCeti.ComoduleCat.injective_iff_forall_finite`). The restriction
`Hom_k(W, N) → Hom_k(V, N)` is a surjective morphism of relative Hopf modules, so it is surjective
on coinvariants, and the coinvariants are the comodule morphisms.

## Main results

* `TauCeti.IsRelativeHopfModule.exists_hom_comp_eq`: over a commutative ring, comodule morphisms
  into a relative Hopf module on a torsor extend along a morphism of finite projective comodules
  with a linear retraction.
* `TauCeti.IsRelativeHopfModule.injective_of_bijective_galoisMap`: over a field, a relative Hopf
  module on a torsor is an injective comodule.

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
  [AddCommMonoid V] [Module R V] [Comodule R H V] [Module.Finite R V] [Module.Projective R V]
  [AddCommMonoid W] [Module R W] [Comodule R H W] [Module.Finite R W] [Module.Projective R W]
  {hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R H A}

-- The coaction on linear maps is not a global instance; see `Comodule.linearHom`.
attribute [local instance] Comodule.linearHom in
/-- **Extension of morphisms into a relative Hopf module.** Let `A` be faithfully flat over `B` with
a bijective Galois map, and let `N` be a relative Hopf module over `A`. Let `i : V → W` be a
morphism of finite projective comodules with a linear retraction `r`, which need not respect the
coactions. Then every comodule morphism `V → N` extends along `i` to a comodule morphism `W → N`. -/
theorem exists_hom_comp_eq (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB))
    (i : Comodule.Hom R H V W) {r : W →ₗ[R] V} (hr : r ∘ₗ i.toLinearMap = .id)
    (f : Comodule.Hom R H V N) : ∃ g : Comodule.Hom R H W N, g.comp i = f := by
  let : Module B N := Module.compHom N (algebraMap B A)
  have : IsScalarTower B A N := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R B N := ⟨fun s b n ↦ by
    rw [← algebraMap_smul A (s • b) n, ← algebraMap_smul A b n, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply R B A, ← Algebra.smul_def, smul_assoc]⟩
  have := linearHom R H A N V
  have := linearHom R H A N W
  -- Restriction along `i` is a surjective morphism of relative Hopf modules.
  let F : (W →ₗ[R] N) →ₗ[A] (V →ₗ[R] N) :=
    { toFun q := q ∘ₗ i.toLinearMap
      map_add' p q := LinearMap.add_comp _ q p
      map_smul' a q := LinearMap.ext fun v ↦ by simp }
  have hFi : F.restrictScalars R = (i.linearHomPrecomp (N := N)).toLinearMap := by
    rw [Comodule.Hom.linearHomPrecomp_toLinearMap]
    exact LinearMap.ext fun q ↦ (LinearMap.lcomp_apply' ..).symm
  have hF (q : W →ₗ[R] N) : Comodule.coact (R := R) (C := H) (F q) =
      (F.restrictScalars R).rTensor H (Comodule.coact q) := by
    rw [LinearMap.rTensor_def, hFi, Comodule.Hom.map_coact_apply, ← Comodule.Hom.coe_toLinearMap,
      ← hFi, LinearMap.restrictScalars_apply]
  have hFsurj : Function.Surjective F := fun q ↦ ⟨q ∘ₗ r, by
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩
  have hf : f.toLinearMap ∈ coinvariants B (V →ₗ[R] N) hB :=
    (mem_coinvariants_linearHom_iff hB).2 f.map_coact
  rw [← map_coinvariants_of_surjective hβ F hF hFsurj] at hf
  obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.1 hf
  refine ⟨⟨g, (mem_coinvariants_linearHom_iff hB).1 hg⟩, Comodule.Hom.toLinearMap_injective ?_⟩
  rw [Comodule.Hom.comp_toLinearMap, ← hgf]
  simp only [F, LinearMap.restrictScalars_apply, LinearMap.coe_mk, AddHom.coe_mk]

end Extension

universe u v w

variable {k : Type u} {H : Type v} {A B : Type*} {N : Type w} [Field k] [CommSemiring H]
  [HopfAlgebra k H] [CommRing A] [Algebra k A] [ComoduleAlgebra k H A] [CommRing B] [Algebra k B]
  [Algebra B A] [IsScalarTower k B A] [Module.FaithfullyFlat B A]
  {hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants k H A}
  [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N] [Comodule k H N]
  [IsRelativeHopfModule k H A N]

/-- Over a field, an injective morphism of finite-dimensional comodules has a linear retraction. -/
private theorem exists_hom_comp_eq_of_injective {V W : Type*}
    [AddCommMonoid V] [Module k V] [Comodule k H V] [Module.Finite k V]
    [AddCommMonoid W] [Module k W] [Comodule k H W] [Module.Finite k W]
    (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB))
    (i : Comodule.Hom k H V W) (hi : Function.Injective i) (f : Comodule.Hom k H V N) :
    ∃ g : Comodule.Hom k H W N, g.comp i = f := by
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup k
  obtain ⟨r, hr⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  exact exists_hom_comp_eq hβ i hr f

/-- **Relative Hopf modules on a torsor are injective comodules.** Let `k` be a field, and let `A`
be an `H`-comodule algebra that is faithfully flat over `B` with a bijective Galois map. Then every
relative Hopf module over `A` is an injective `H`-comodule. For `N = A` this says that `A` is an
injective `H`-comodule. -/
theorem injective_of_bijective_galoisMap
    (hβ : Function.Bijective (ComoduleAlgebra.galoisMap B hB)) :
    Injective (ComoduleCat.of.{u, v, w} k H N) :=
  (ComoduleCat.injective_iff_forall_finite _).2 fun _ _ _ _ i hi f ↦
    exists_hom_comp_eq_of_injective hβ i hi f

end TauCeti.IsRelativeHopfModule
