/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.Algebra.Category.ModuleCat.Tower.ArtinRees
import TauCeti.AlgebraicGeometry.Modules.Pullback.KernelSections
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Monomorphisms of coherent formal modules on `spf I` and exactness of flat base change

Let `I` be an ideal of a commutative ring `R`. A morphism `f : M ⟶ N` of coherent formal modules
on `spf I` is a family of maps `fₙ` between finitely presented modules on the levels
`Spec (R ⧸ I ^ (n + 1))`. Being a monomorphism is not a levelwise condition: multiplication by `t`
on `k⟦t⟧` is a monomorphism whose reductions modulo `t ^ (n + 1)` are not injective. Over a
noetherian ring it is instead the condition that the levelwise kernels are uniformly pro-zero: there
is `c` such that every section of `M_{n+c}` killed by `f_{n+c}` restricts to zero on the `n`-th
level (`exists_transitionOfLE_eq_zero_of_mono`). Conversely, for any ring, a morphism whose
levelwise kernels are pro-zero in this sense is a monomorphism
(`mono_of_forall_exists_transitionOfLE_eq_zero`, beside the tower of global sections). The first
statement is the Artin–Rees lemma for the finite modules over the `I`-adic completion `R̂` that
correspond to `M` and `N` (Stacks, Lemma 30.23.1), after transport along the isomorphism
`spf (I R̂) ≅ spf I`.

Pro-zero kernels are preserved by flat base change. If `S` is a flat `R`-algebra, then pulling
back along the morphism `spf (I S) ⟶ spf I`, given by the flat maps
`R ⧸ I ^ (n + 1) → S ⧸ (I S) ^ (n + 1)`, takes the sections of the levels of a coherent formal
module to their base change to `S`, and the kernel of the base change of `fₙ` is the base change of
the kernel of `fₙ`. Hence, over a noetherian ring, this pullback preserves monomorphisms
(`mono_pullback_spfMap_map`); it preserves epimorphisms and cokernels for every ring, these being
computed levelwise. The coordinate ring `S` of an affine open subscheme of `Spec R` is flat over
`R`, so this is the algebraic form of the statement that restricting coherent formal modules on the
formal completion of an affine noetherian scheme to an affine open subscheme preserves
monomorphisms.

As this pullback also preserves cokernels, it is exact when `S` is noetherian as well: it preserves
finite limits, in particular kernels, between the abelian categories of coherent formal modules on
`spf I` and `spf (I S)` (`preservesFiniteLimits_pullback_spfMap`). Through the identification of
the formal completion of an affine scheme with such a system, under which the morphism of formal
completions induced by `Spec S ⟶ Spec R` is `spfMap` (`formalCompletion.spfMap_specIso_inv`), the
same holds for restriction along a flat morphism `f : Y ⟶ X` of affine locally noetherian schemes:
pullback along `Y/V(f⁻¹ I) ⟶ X/V(I)` preserves finite limits
(`formalCompletion.preservesFiniteLimits_pullback_map`). For the inclusion of an affine open
subscheme, this compatibility of kernels with restriction to smaller affine opens is what gluing
the kernels of coherent formal modules on affine formal completions along an affine open cover of a
noetherian scheme requires (Stacks, Lemma 30.23.2).

## Main results

* `CoherentFormalModule.exists_transitionOfLE_eq_zero_of_mono`: over a noetherian ring, the
  levelwise kernels of a monomorphism are uniformly pro-zero.
* `CoherentFormalModule.mono_iff_forall_exists_transitionOfLE_eq_zero`: over a noetherian ring, a
  morphism is a monomorphism if and only if its levelwise kernels are pro-zero.
* `CoherentFormalModule.forall_exists_transitionOfLE_eq_zero_pullback_spfMap`: over any ring,
  flat base change preserves pro-zero levelwise kernels.
* `CoherentFormalModule.mono_pullback_spfMap_map`: over a noetherian ring, pullback along
  `spf (I S) ⟶ spf I` for a flat `R`-algebra `S` preserves monomorphisms.
* `CoherentFormalModule.preservesFiniteLimits_pullback_spfMap`: for a flat noetherian algebra `S`
  over a noetherian ring, pullback along `spf (I S) ⟶ spf I` preserves finite limits.
* `AlgebraicGeometry.Scheme.formalCompletion.preservesFiniteLimits_pullback_map`: for a flat
  morphism `f : Y ⟶ X` of affine locally noetherian schemes, pullback along the induced morphism
  `Y/V(f⁻¹ I) ⟶ X/V(I)` of formal completions preserves finite limits.

## References

* [Stacks Project, Section 30.23](https://stacks.math.columbia.edu/tag/087W).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

open Scheme.Modules

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R}

/-! ### Monomorphisms and pro-zero kernels -/

/-- The levelwise kernels of a morphism of coherent formal modules on `spf I` over a noetherian
ring are uniformly pro-zero after transport to the `I`-adic completion, where they are those of a
morphism of finite adic systems with injective limit. -/
private lemma exists_transitionOfLE_eq_zero_of_mono_aux [IsNoetherianRing R]
    {M N : CoherentFormalModule (spf I)} (f : M ⟶ N) [Mono f] :
    let g := spfMap (algebraMap R (AdicCompletion I R)) (Ideal.le_comap_map (I := I))
    ∃ c, ∀ n (x : ((sectionsTower (I.map (algebraMap R (AdicCompletion I R)))).obj
        ((pullback g).obj M)).obj (op (n + c))),
      ((sectionsTower _).map ((pullback g).map f)).app (op (n + c)) x = 0 →
        ((sectionsTower _).obj ((pullback g).obj M)).transitionOfLE (n.le_add_right c) x = 0 := by
  intro g
  have fg : I.FG := IsNoetherian.noetherian I
  have : IsIso g := isIso_spfMap_algebraMap I fg
  have := AdicCompletion.isAdicComplete_self I fg
  let Â := AdicRing.completion I fg
  -- The pullback of `f` along the isomorphism `g` is a monomorphism of coherent formal modules on
  -- `Spf Â`, so a monomorphism of finite `Â`-modules, the limits of the towers of sections.
  let f' : (pullback g).obj M ⟶ (pullback g).obj N := (pullback g).map f
  have : Mono f' := Functor.map_mono (pullback g) f
  have hinj : Function.Injective (ModuleTower.limMap ((sectionsTower Â.ideal).map f')) := by
    -- `spf (I R̂)` is `Spf Â` by definition; restate the instance for that type.
    have : Mono (C := CoherentFormalModule (Spf Â)) f' := ‹Mono f'›
    have : Mono ((spfEquivFGModuleCat Â).functor.map f') := Functor.map_mono _ _
    -- The equivalence takes the inverse limit of the tower of sections
    -- (`spfEquivFGModuleCat_functor`), and finite modules sit inside all modules as a full
    -- subcategory, so the underlying morphism of modules is the limit itself.
    have h : (forget₂ (FGModuleCat Â.carrier) (ModuleCat Â.carrier)).map
        ((spfEquivFGModuleCat Â).functor.map f') =
          (ModuleTower.limFunctor _).map ((sectionsTower Â.ideal).map f') := rfl
    have h' := Functor.map_mono (forget₂ (FGModuleCat Â.carrier) (ModuleCat Â.carrier))
      ((spfEquivFGModuleCat Â).functor.map f')
    rw [h] at h'
    exact (ModuleCat.mono_iff_injective _).mp h'
  obtain ⟨hM, _⟩ := (ModuleTower.isFiniteAdicSystem_iff _ _).1
    (isFiniteAdicSystem_sectionsTower_obj Â.ideal ((pullback g).obj M))
  obtain ⟨hN, _⟩ := (ModuleTower.isFiniteAdicSystem_iff _ _).1
    (isFiniteAdicSystem_sectionsTower_obj Â.ideal ((pullback g).obj N))
  exact hM.exists_transitionOfLE_eq_zero_of_injective_limMap hN _ hinj

/-- **The kernels of a monomorphism of coherent formal modules on `spf I` are uniformly pro-zero**
over a noetherian ring `R`: there is `c` such that for every `n`, every global section of
`M (n + c)` killed by `f` restricts to zero on the `n`-th level. This is the Artin–Rees lemma for
the finite modules over the `I`-adic completion of `R` corresponding to `M` and `N`. -/
theorem exists_transitionOfLE_eq_zero_of_mono [IsNoetherianRing R]
    {M N : CoherentFormalModule (spf I)} (f : M ⟶ N) [Mono f] :
    ∃ c, ∀ n x, ((sectionsTower I).map f).app (op (n + c)) x = 0 →
      ((sectionsTower I).obj M).transitionOfLE (n.le_add_right c) x = 0 := by
  let g := spfMap (algebraMap R (AdicCompletion I R)) (Ideal.le_comap_map (I := I))
  have : IsIso g := isIso_spfMap_algebraMap I (IsNoetherian.noetherian I)
  obtain ⟨c, hc⟩ := exists_transitionOfLE_eq_zero_of_mono_aux f
  refine ⟨c, fun n x hx ↦ pullbackSections_injective g M n ?_⟩
  -- Pull `x` back to the completion, where its transition vanishes.
  refine Eq.trans ?_ (map_zero _).symm
  rw [← transitionOfLE_pullbackSections]
  refine hc n _ ?_
  rw [map_pullbackSections, hx]
  exact (Scheme.Hom.pullbackSections _ _ _).map_zero

/-- **Monomorphisms of coherent formal modules on `spf I` are the morphisms with pro-zero kernels**
over a noetherian ring `R`: `f` is a monomorphism if and only if for every `n` there is `m ≥ n` such
that every global section of `M m` killed by `f` restricts to zero on the `n`-th level. -/
theorem mono_iff_forall_exists_transitionOfLE_eq_zero [IsNoetherianRing R]
    {M N : CoherentFormalModule (spf I)} (f : M ⟶ N) :
    Mono f ↔ ∀ n, ∃ m, ∃ h : n ≤ m, ∀ x, ((sectionsTower I).map f).app (op m) x = 0 →
      ((sectionsTower I).obj M).transitionOfLE h x = 0 := by
  refine ⟨fun _ n ↦ ?_, mono_of_forall_exists_transitionOfLE_eq_zero I f⟩
  obtain ⟨c, hc⟩ := exists_transitionOfLE_eq_zero_of_mono f
  exact ⟨n + c, n.le_add_right c, hc n⟩

/-! ### Flat base change -/

section Flat

variable [Algebra R S]

/-- **Pro-zero kernels are preserved by flat base change.** If `S` is a flat `R`-algebra and the
levelwise kernels of a morphism of coherent formal modules on `spf I` are pro-zero, so are those of
its pullback to `spf (I S)`. -/
theorem forall_exists_transitionOfLE_eq_zero_pullback_spfMap [Module.Flat R S]
    {M N : CoherentFormalModule (spf I)} (f : M ⟶ N)
    (hf : ∀ n, ∃ m, ∃ h : n ≤ m, ∀ x, ((sectionsTower I).map f).app (op m) x = 0 →
      ((sectionsTower I).obj M).transitionOfLE h x = 0) :
    ∀ n, ∃ m, ∃ h : n ≤ m, ∀ y,
      ((sectionsTower _).map
        ((pullback (spfMap (algebraMap R S) Ideal.le_comap_map)).map f)).app (op m) y = 0 →
      ((sectionsTower _).obj ((pullback
        (spfMap (algebraMap R S) Ideal.le_comap_map)).obj M)).transitionOfLE h y = 0 := by
  let g := spfMap (algebraMap R S) (Ideal.le_comap_map (I := I))
  intro n
  obtain ⟨m, h, hm⟩ := hf n
  refine ⟨m, h, fun y hy ↦ ?_⟩
  -- `y` is a combination of pullbacks of sections of `M m` killed by `f`.
  rw [sectionsTower_map_app, pullback_map_app] at hy
  have hspan := CommRingCat.Hom.mem_span_pullbackSections_of_flat_of_eq
    (CommRingCat.ofHom (Ideal.quotientMap _ (algebraMap R S) _))
    -- `R ⧸ I ^ (m + 1) → S ⧸ (I S) ^ (m + 1)` is the base change of the flat map `R → S`.
    (RingHom.Flat.isStableUnderBaseChange.quotientMap_of_eq_map (algebraMap R S)
      (Ideal.map_pow _ _ _).symm ((Ideal.pow_right_mono Ideal.le_comap_map (m + 1)).trans
        (Ideal.le_comap_pow _ (m + 1))) (RingHom.flat_algebraMap_iff.mpr inferInstance))
    (spfMap_app _ _ m).symm
    (hM := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (M.obj m))
    (hN := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation (N.obj m)) (f.app m) y hy
  clear hy
  let T := ((sectionsTower _).obj ((pullback g).obj M)).transitionOfLE h
  induction hspan using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := hz
    exact (transitionOfLE_pullbackSections g M h x).trans
      ((congrArg _ (hm x hx)).trans (Scheme.Hom.pullbackSections _ _ _).map_zero)
  | zero => exact T.map_zero
  | add z z' _ _ hz hz' => exact (T.map_add z z').trans (by rw [hz, hz', add_zero])
  | smul b z _ hz =>
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact (T.map_smul s z).trans (by rw [hz, smul_zero])

/-- **Flat base change preserves monomorphisms of coherent formal modules on `spf I`.** For a
noetherian ring `R`, an ideal `I` of `R` and a flat `R`-algebra `S`, pullback along the morphism
`spf (I S) ⟶ spf I` induced by `R → S` preserves monomorphisms, although the levels of a
monomorphism need not be injective. For the inclusion of an affine open `Spec S ⊆ Spec R`, this is
the compatibility of monomorphisms of coherent formal modules with restriction to `Spec S`. -/
theorem mono_pullback_spfMap_map [IsNoetherianRing R] [Module.Flat R S]
    {M N : CoherentFormalModule (spf I)} (f : M ⟶ N) [Mono f] :
    Mono ((pullback (spfMap (algebraMap R S) (Ideal.le_comap_map (I := I)))).map f) := by
  exact mono_of_forall_exists_transitionOfLE_eq_zero _ _
    (forall_exists_transitionOfLE_eq_zero_pullback_spfMap f
      ((mono_iff_forall_exists_transitionOfLE_eq_zero f).mp ‹_›))

instance [IsNoetherianRing R] [Module.Flat R S] :
    (pullback (spfMap (algebraMap R S) (Ideal.le_comap_map (I := I)))).PreservesMonomorphisms where
  preserves f _ := mono_pullback_spfMap_map f

/-- **Flat base change of coherent formal modules is exact.** For a flat algebra `S` over a
noetherian ring `R`, with `S` noetherian, and an ideal `I` of `R`, pullback along
`spf (I S) ⟶ spf I` preserves finite limits, in particular kernels, of coherent formal modules. -/
instance preservesFiniteLimits_pullback_spfMap [IsNoetherianRing R] [IsNoetherianRing S]
    [Module.Flat R S] :
    Limits.PreservesFiniteLimits
      (pullback (spfMap (algebraMap R S) (Ideal.le_comap_map (I := I)))) :=
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels
    (pullback (spfMap (algebraMap R S) (Ideal.le_comap_map (I := I))))
  Functor.preservesFiniteLimits_of_preservesHomology _

end Flat

end

end TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule

/-! ### Restriction to flat affine noetherian schemes -/

namespace AlgebraicGeometry.Scheme.formalCompletion

open TauCeti.AlgebraicGeometry.AdicThickeningSystem IdealSheafData

/-- The case `X = Spec R`, `Y = Spec S` of `preservesFiniteLimits_pullback_map`, through the
identification `specIso` of the formal completions with `spf J` and `spf (J S)`. -/
private lemma preservesFiniteLimits_pullback_map_Spec_map {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    (J : Ideal R) :
    Limits.PreservesFiniteLimits (CoherentFormalModule.pullback
      (map (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (comap_ofIdealTop_map_ΓSpecIso_inv (CommRingCat.ofHom (algebraMap R S)) J).le)) := by
  have h := spfMap_specIso_inv (algebraMap R S) J
  rw [Iso.eq_inv_comp] at h
  rw [← h]
  exact Limits.preservesFiniteLimits_of_natIso
    (Functor.isoWhiskerRight (CoherentFormalModule.pullbackComp _ _) _ ≪≫
      CoherentFormalModule.pullbackComp _ _)

/-- **Restricting coherent formal modules along a flat morphism of affine noetherian schemes is
exact.** For a flat morphism `f : Y ⟶ X` of affine locally noetherian schemes and an ideal sheaf
`I` on `X`, pullback along the induced morphism `Y/V(f⁻¹ I) ⟶ X/V(I)` of formal completions
preserves finite limits, in particular kernels, of coherent formal modules. For the inclusion of an
affine open subscheme `Y ⊆ X`, this says that kernels of coherent formal modules on `X/V(I)`
restrict to kernels on `Y/V(I|_Y)`, the compatibility along which kernels on the affine opens of a
noetherian scheme glue (Stacks, Lemma 30.23.2). -/
instance preservesFiniteLimits_pullback_map {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : Y ⟶ X) [Flat f] (I : X.IdealSheafData) :
    Limits.PreservesFiniteLimits (CoherentFormalModule.pullback (map f (le_refl (I.comap f)))) := by
  have : IsNoetherianRing Γ(X, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  have : IsNoetherianRing Γ(Y, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top Y⟩
  let := f.appTop.hom.toAlgebra
  have : Module.Flat Γ(X, ⊤) Γ(Y, ⊤) := f.flat_appTop
  -- Under `X.isoSpec`, `I` is cut out by an ideal `J` of `Γ(X, ⊤)`, and `f⁻¹ I` under `Y.isoSpec`
  -- by its extension to `Γ(Y, ⊤)`; `map f` factors through `map (Spec.map f.appTop)`.
  obtain ⟨J, hJ⟩ := exists_ofIdealTop_eq (I.comap X.isoSpec.inv)
  have hX : I.comap X.isoSpec.symm.hom = ofIdealTop (J.map (ΓSpecIso Γ(X, ⊤)).inv.hom) :=
    hJ.symm
  have hY : (ofIdealTop ((J.map (algebraMap Γ(X, ⊤) Γ(Y, ⊤))).map
      (ΓSpecIso Γ(Y, ⊤)).inv.hom)).comap Y.isoSpec.hom = I.comap f := by
    rw [RingHom.algebraMap_toAlgebra, ← comap_ofIdealTop_map_ΓSpecIso_inv f.appTop J, hJ,
      ← comap_comp, ← comap_comp, Category.assoc, Scheme.isoSpec_inv_naturality,
      Iso.hom_inv_id_assoc]
  have hf : map f (le_refl (I.comap f)) = (mapIso Y.isoSpec hY).hom ≫
      map (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) Γ(Y, ⊤))))
        (comap_ofIdealTop_map_ΓSpecIso_inv (CommRingCat.ofHom (algebraMap Γ(X, ⊤) Γ(Y, ⊤))) J).le ≫
          (mapIso X.isoSpec.symm hX).hom := by
    rw [mapIso_hom, mapIso_hom, map_comp, map_comp]
    congr 1
    rw [Iso.symm_hom, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom,
      Scheme.isoSpec_inv_naturality, Iso.hom_inv_id_assoc]
  have := preservesFiniteLimits_pullback_map_Spec_map (R := Γ(X, ⊤)) (S := Γ(Y, ⊤)) J
  rw [hf]
  exact Limits.preservesFiniteLimits_of_natIso
    (Functor.isoWhiskerRight (CoherentFormalModule.pullbackComp _ _) _ ≪≫
      CoherentFormalModule.pullbackComp _ _)

end AlgebraicGeometry.Scheme.formalCompletion
