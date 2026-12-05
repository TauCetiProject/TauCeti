/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Limits
import TauCeti.Algebra.Category.ModuleCat.Tower.ArtinRees
import TauCeti.AlgebraicGeometry.Modules.Pullback.KernelSections
import TauCeti.RingTheory.RingHom.Quotient

/-!
# Monomorphisms of coherent formal modules on `spf I` and flat base change

Let `I` be an ideal of a commutative ring `R`. A morphism `f : M ⟶ N` of coherent formal modules
on `spf I` is a family of maps `fₙ` between finitely presented modules on the levels
`Spec (R ⧸ I ^ (n + 1))`. Being a monomorphism is not a levelwise condition: multiplication by `t`
on `k⟦t⟧` is a monomorphism whose reductions modulo `t ^ (n + 1)` are not injective. Over a
noetherian ring it is instead the condition that the levelwise kernels are uniformly pro-zero: there
is `c` such that every section of `M_{n+c}` killed by `f_{n+c}` restricts to zero on the `n`-th
level (`exists_transitionOfLE_eq_zero_of_mono`). Conversely, for any ring, a morphism whose
levelwise kernels are pro-zero in this sense is a monomorphism
(`mono_of_forall_exists_transitionOfLE_eq_zero`). The first statement is the Artin–Rees lemma
for the finite modules over the `I`-adic completion `R̂` that correspond to `M` and `N` (Stacks,
Lemma 30.23.1), after transport along the isomorphism `spf (I R̂) ≅ spf I`.

Pro-zero kernels are preserved by flat base change. If `S` is a flat `R`-algebra, then pulling
back along the morphism `spf (I S) ⟶ spf I`, given by the flat maps
`R ⧸ I ^ (n + 1) → S ⧸ (I S) ^ (n + 1)`, takes the sections of the levels of a coherent formal
module to their base change to `S`, and the kernel of the base change of `fₙ` is the base change of
the kernel of `fₙ`. Hence, over a noetherian ring, this pullback preserves monomorphisms
(`mono_pullback_spfMap_map`); it preserves epimorphisms and cokernels for every ring, these being
computed levelwise. The coordinate ring `S` of an affine open subscheme of `Spec R` is flat over
`R`, so this is the algebraic form of the statement that restricting coherent formal modules on the
formal completion of an affine noetherian scheme to an affine open subscheme preserves
monomorphisms. That compatibility of kernels with restriction to smaller affine opens is what
gluing the kernels of coherent formal modules on affine formal completions along an affine open
cover of a noetherian scheme requires (Stacks, Lemma 30.23.2).

## Main results

* `CoherentFormalModule.mono_of_forall_exists_transitionOfLE_eq_zero`: a morphism of coherent
  formal modules on `spf I` with pro-zero levelwise kernels of global sections is a monomorphism.
* `CoherentFormalModule.exists_transitionOfLE_eq_zero_of_mono`: over a noetherian ring, the
  levelwise kernels of a monomorphism are uniformly pro-zero.
* `CoherentFormalModule.mono_pullback_spfMap_map`: over a noetherian ring, pullback along
  `spf (I S) ⟶ spf I` for a flat `R`-algebra `S` preserves monomorphisms.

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

/-! ### Pulling back global sections along morphisms of adic thickening systems -/

/-- Around a commutative square `ι ≫ g₁ = g₀ ≫ ι'`, a global section of `N` pulled back along `g₁`
and `ι` and then carried by `e` through the comparison `ι^* g₁^* ≅ g₀^* ι'^*` is the pullback
along `g₀` of its image under `e` after pullback along `ι'`. -/
private lemma pullbackSections_square {X₀ X₁ Y₀ Y₁ : Scheme.{u}} {ι : X₀ ⟶ X₁} {ι' : Y₀ ⟶ Y₁}
    {g₀ : X₀ ⟶ Y₀} {g₁ : X₁ ⟶ Y₁} (w : ι ≫ g₁ = g₀ ≫ ι') {N : Y₁.Modules} {N₀ : Y₀.Modules}
    (e : (Scheme.Modules.pullback ι').obj N ⟶ N₀) (x : Γ(N, ⊤)) :
    ((pullbackCompIsoOfCommSq ⟨w⟩).hom.app N ≫ (Scheme.Modules.pullback g₀).map e).app ⊤
      (ι.pullbackSections _ ⊤ (g₁.pullbackSections N ⊤ x)) =
      g₀.pullbackSections _ ⊤ (e.app ⊤ (ι'.pullbackSections N ⊤ x)) := by
  rw [← Scheme.Hom.pullbackSectionsLE_top g₁, ← Scheme.Hom.pullbackSectionsLE_top ι,
    ← Scheme.Hom.pullbackSectionsLE_top ι', ← Scheme.Hom.pullbackSectionsLE_top g₀]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE (V' := ⊤) (hV' := ι'.preimage_top.ge)
      (hO' := g₀.preimage_top.ge), Scheme.Hom.pullbackSectionsLE_naturality]

/-- The reduction isomorphisms of the pullback of a coherent formal module along `g` carry the
pullback of a global section of the `(n + 1)`-st level to the pullback of its reduction. -/
private lemma transitionIso_pullbackSections {𝔛 𝔜 : AdicThickeningSystem.{u}} (g : 𝔛 ⟶ 𝔜)
    (M : CoherentFormalModule 𝔜) (n : ℕ) (x : Γ(M.obj (n + 1), ⊤)) :
    (((pullback g).obj M).transitionIso n).hom.app ⊤
      (((pullbackPushforwardAdjunction (𝔛.ι n)).unit.app (((pullback g).obj M).obj (n + 1))).app ⊤
        ((g.app (n + 1)).pullbackSections _ ⊤ x)) =
      (g.app n).pullbackSections _ ⊤ ((M.transitionIso n).hom.app ⊤
        (((pullbackPushforwardAdjunction (𝔜.ι n)).unit.app (M.obj (n + 1))).app ⊤ x)) := by
  have h := pullbackSections_square (g.naturality n) (M.transitionIso n).hom x
  erw [Scheme.Hom.pullbackSections_apply (𝔛.ι n), Scheme.Hom.pullbackSections_apply (𝔜.ι n)] at h
  exact h

variable {R S : Type u} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

/-- Pulling back global sections along a morphism `g : spf J ⟶ spf I` commutes with the
transitions of the towers of global sections. -/
private lemma transition_pullbackSections (g : spf J ⟶ spf I) (M : CoherentFormalModule (spf I))
    (n : ℕ) (x : ((sectionsTower I).obj M).obj (op (n + 1))) :
    ((sectionsTower J).obj ((pullback g).obj M)).transition n
      ((g.app (n + 1)).pullbackSections (M.obj (n + 1)) ⊤ x) =
      (g.app n).pullbackSections (M.obj n) ⊤ (((sectionsTower I).obj M).transition n x) := by
  refine (sectionsTower_obj_transition_apply J _ n _).trans (Eq.trans ?_
    (congrArg _ (sectionsTower_obj_transition_apply I M n x).symm))
  -- The global sections functor evaluates at `⊤`. The levels of `spf` are affine schemes only
  -- after unfolding, so these evaluations are matched with `erw`.
  erw [moduleSpecΓFunctor_map_apply,
    moduleSpecΓFunctor_map_apply ((pullbackPushforwardAdjunction ((spf J).ι n)).unit.app _),
    moduleSpecΓFunctor_map_apply (M.transitionIso n).hom,
    moduleSpecΓFunctor_map_apply ((pullbackPushforwardAdjunction ((spf I).ι n)).unit.app _)]
  exact transitionIso_pullbackSections g M n x

/-- Pulling back global sections along `g : spf J ⟶ spf I` commutes with the composite
transitions of the towers of global sections. -/
private lemma transitionOfLE_pullbackSections (g : spf J ⟶ spf I)
    (M : CoherentFormalModule (spf I)) {n m : ℕ} (h : n ≤ m)
    (x : ((sectionsTower I).obj M).obj (op m)) :
    ((sectionsTower J).obj ((pullback g).obj M)).transitionOfLE h
      ((g.app m).pullbackSections (M.obj m) ⊤ x) =
      (g.app n).pullbackSections (M.obj n) ⊤ (((sectionsTower I).obj M).transitionOfLE h x) := by
  induction m, h using Nat.le_induction with
  | base => rw [ModuleTower.transitionOfLE_refl, ModuleTower.transitionOfLE_refl]; rfl
  | succ m h ih =>
    exact ((ModuleTower.transitionOfLE_transition _ h _).symm.trans
      (congrArg _ (transition_pullbackSections g M m x))).trans
        ((ih _).trans (congrArg _ (ModuleTower.transitionOfLE_transition _ h x)))

/-- Pulling back global sections along `g : spf J ⟶ spf I` is natural in the coherent formal
module. -/
private lemma map_pullbackSections (g : spf J ⟶ spf I) {M N : CoherentFormalModule (spf I)}
    (f : M ⟶ N) (n : ℕ) (x : ((sectionsTower I).obj M).obj (op n)) :
    ((sectionsTower J).map ((pullback g).map f)).app (op n)
      ((g.app n).pullbackSections (M.obj n) ⊤ x) =
      (g.app n).pullbackSections (N.obj n) ⊤ (((sectionsTower I).map f).app (op n) x) := by
  rw [sectionsTower_map_app, sectionsTower_map_app]
  erw [moduleSpecΓFunctor_map_apply, moduleSpecΓFunctor_map_apply (f.app n)]
  exact Scheme.Hom.pullbackSections_naturality (g.app n) (M.obj n) ⊤ (f.app n) x

/-- Pulling back global sections along an isomorphism `g : spf J ⟶ spf I` is injective. -/
private lemma pullbackSections_injective (g : spf J ⟶ spf I) [IsIso g]
    (M : CoherentFormalModule (spf I)) (n : ℕ) :
    Function.Injective ((g.app n).pullbackSections (M.obj n) ⊤) := by
  have : IsIso (g.app n) := (AdicThickeningSystem.isIso_iff_forall_isIso_app g).mp inferInstance n
  exact (Scheme.Hom.bijective_pullbackSections_of_le_opensRange _ _ _
    (by simp [Scheme.Hom.opensRange_of_isIso])).1

/-! ### Monomorphisms and pro-zero kernels -/

/-- **A morphism of coherent formal modules on `spf I` with pro-zero kernels is a monomorphism.**
If for every `n` there is `m ≥ n` such that every global section of `M m` killed by `f` restricts to
zero on the `n`-th level, then `f` is a monomorphism, although its levels need not be. -/
theorem mono_of_forall_exists_transitionOfLE_eq_zero {M N : CoherentFormalModule (spf I)}
    (f : M ⟶ N) (hf : ∀ n, ∃ m, ∃ h : n ≤ m, ∀ x, ((sectionsTower I).map f).app (op m) x = 0 →
      ((sectionsTower I).obj M).transitionOfLE h x = 0) : Mono f := by
  refine mono_of_injective_limMap I f ((injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_)
  ext n : 1
  obtain ⟨m, h, hm⟩ := hf n
  have hym : ((sectionsTower I).map f).app (op m) (((sectionsTower I).obj M).limπ m y) = 0 := by
    simpa using congr(((sectionsTower I).obj N).limπ m $hy)
  rw [← ModuleTower.transitionOfLE_comp_limπ _ h, LinearMap.comp_apply, hm _ hym, map_zero]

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

/-! ### Flat base change -/

section Flat

variable [Algebra R S]

/-- The maps `R ⧸ I ^ (n + 1) → S ⧸ (I S) ^ (n + 1)` are flat when `S` is flat over `R`. -/
private lemma flat_quotientMap_pow [Module.Flat R S] (n : ℕ) :
    (Ideal.quotientMap ((I.map (algebraMap R S)) ^ (n + 1)) (algebraMap R S)
      ((Ideal.pow_right_mono (Ideal.le_comap_map (I := I)) (n + 1)).trans
        (Ideal.le_comap_pow _ (n + 1)))).Flat := by
  have h := RingHom.Flat.isStableUnderBaseChange.quotientMap (algebraMap R S) (I ^ (n + 1))
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have key : ∀ (K : Ideal S), K = (I ^ (n + 1)).map (algebraMap R S) →
      ∀ h' : I ^ (n + 1) ≤ K.comap (algebraMap R S),
      (Ideal.quotientMap K (algebraMap R S) h').Flat := by
    rintro _ rfl _
    exact h
  exact key _ (Ideal.map_pow _ _ _).symm _

/-- `CommRingCat.Hom.mem_span_pullbackSections_of_flat` for a morphism of schemes equal to
`Spec φ`, such as a level of `spfMap`. -/
private lemma mem_span_pullbackSections_of_flat_of_eq {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : φ.hom.Flat) {g : Spec B ⟶ Spec A} (hg : Spec.map φ = g) {M N : (Spec A).Modules}
    [hM : M.IsQuasicoherent] [hN : N.IsQuasicoherent] (f : M ⟶ N)
    (y : moduleSpecΓFunctor.obj ((Scheme.Modules.pullback g).obj M))
    (hy : moduleSpecΓFunctor.map ((Scheme.Modules.pullback g).map f) y = 0) :
    y ∈ Submodule.span B
      (Set.range (α := moduleSpecΓFunctor.obj ((Scheme.Modules.pullback g).obj M))
        fun x : LinearMap.ker (moduleSpecΓFunctor.map f).hom ↦ g.pullbackSections M ⊤ x.val) := by
  subst hg
  exact φ.mem_span_pullbackSections_of_flat hφ f y hy

/-- **Pro-zero kernels are preserved by flat base change.** If `S` is a flat `R`-algebra and the
levelwise kernels of a morphism of coherent formal modules on `spf I` are pro-zero, so are those of
its pullback to `spf (I S)`. -/
private lemma forall_exists_transitionOfLE_eq_zero_pullback [Module.Flat R S]
    {M N : CoherentFormalModule (spf I)} (f : M ⟶ N)
    (hf : ∀ n, ∃ m, ∃ h : n ≤ m, ∀ x, ((sectionsTower I).map f).app (op m) x = 0 →
      ((sectionsTower I).obj M).transitionOfLE h x = 0) :
    let g := spfMap (algebraMap R S) (Ideal.le_comap_map (I := I))
    ∀ n, ∃ m, ∃ h : n ≤ m, ∀ y, ((sectionsTower _).map ((pullback g).map f)).app (op m) y = 0 →
      ((sectionsTower _).obj ((pullback g).obj M)).transitionOfLE h y = 0 := by
  intro g n
  obtain ⟨m, h, hm⟩ := hf n
  refine ⟨m, h, fun y hy ↦ ?_⟩
  -- `y` is a combination of pullbacks of sections of `M m` killed by `f`.
  rw [sectionsTower_map_app, pullback_map_app] at hy
  have hspan := mem_span_pullbackSections_of_flat_of_eq
    (CommRingCat.ofHom (Ideal.quotientMap _ (algebraMap R S) _)) (flat_quotientMap_pow m)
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
  obtain ⟨c, hc⟩ := exists_transitionOfLE_eq_zero_of_mono f
  exact mono_of_forall_exists_transitionOfLE_eq_zero _
    (forall_exists_transitionOfLE_eq_zero_pullback f fun n ↦ ⟨n + c, n.le_add_right c, hc n⟩)

instance [IsNoetherianRing R] [Module.Flat R S] :
    (pullback (spfMap (algebraMap R S) (Ideal.le_comap_map (I := I)))).PreservesMonomorphisms where
  preserves f _ := mono_pullback_spfMap_map f

end Flat

end

end TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule
