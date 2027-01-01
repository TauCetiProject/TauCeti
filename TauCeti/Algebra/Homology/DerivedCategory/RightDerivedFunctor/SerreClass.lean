/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.LongExactSequence
public import TauCeti.Algebra.Homology.ShortComplex.SerreClass
public import TauCeti.CategoryTheory.Abelian.SerreClass.BoundedTorsion
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.SpectralSequence
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Homology.SpectralSequence.FiniteConvergence

/-!
# Right derived functors modulo Serre classes

Let `F : C ⥤ D` be an additive functor between abelian categories, where `C` has enough
injectives, and let `P` and `Q` be Serre classes in `C` and `D`. If every right derived functor
`RⁿF` sends the objects of `P` into `Q`, then every `RⁿF` sends isomorphisms modulo `P` to
isomorphisms modulo `Q` (`CategoryTheory.Functor.isoModSerre_rightDerived_map`). Equivalently,
`RⁿF` followed by any functor out of `D` inverting the isomorphisms modulo `Q`, such as a
localization of `D` at `Q`, inverts the isomorphisms modulo `P`
(`CategoryTheory.Functor.isoModSerre_isInvertedBy_rightDerived_comp`), so it descends to the
Serre quotients: Mathlib's `CategoryTheory.Localization.lift` gives a functor `C/P ⥤ D/Q`
which commutes with `RⁿF` and the localization functors up to the isomorphism
`CategoryTheory.Localization.fac`.

The proof factors a morphism through its image, into an epimorphism whose kernel lies in `P`
and a monomorphism whose cokernel lies in `P`, and reads off the kernel and cokernel of the
induced maps from the long exact sequences of right derived functors
(`CategoryTheory.Functor.rightDerived_exact₁` and its companions). In degree `0` the kernel for
the monomorphism vanishes because `R⁰F` preserves monomorphisms
(`CategoryTheory.Functor.preservesMonomorphisms_rightDerived_zero`).

More precisely, `RⁿF` sends a morphism `φ` to an isomorphism modulo `Q` for all `n` if every `RⁿF`
sends the kernel and the cokernel of `φ` into `Q`
(`CategoryTheory.Functor.isoModSerre_rightDerived_map_of_kernel_cokernel`). For objects with finite
filtrations this can be checked on the factors
(`TauCeti.ExactStructure.hasFiniteFlag_le_of_isClosedUnderExtensions`), because the objects that
`RⁿF` sends into `Q` are closed under extensions.

The hypothesis holds for the Serre classes of objects of bounded torsion, which every additive
functor, and hence every right derived functor, preserves
(`CategoryTheory.ObjectProperty.isBoundedTorsion_le_inverseImage`). Thus right derived functors
send isomorphisms up to bounded torsion to isomorphisms up to bounded torsion
(`CategoryTheory.Functor.isoModSerre_isBoundedTorsion_rightDerived_map`) and descend to the
isogeny categories of Chatzistamatiou–Rülling, the Serre quotients at bounded torsion. For
instance, when the sheaves of abelian groups on a site have enough injectives, the higher direct
images `Rⁱf_*` along a morphism of sites (`CategoryTheory.Functor.sheafHigherDirectImage`) are
right derived functors, so the image of `Rⁱf_* 𝓕` in the isogeny category depends only on the
image of `𝓕` there: the functor induced on the isogeny categories by
`CategoryTheory.Localization.lift` sends `q 𝓕` to an object isomorphic to `q (Rⁱf_* 𝓕)`, where
`q` denotes the localization functors (`CategoryTheory.Localization.fac`). This induced functor is
defined degree by degree; it is not yet a derived functor on the isogeny categories.

The hypothesis that every `RⁿF` sends `P` into `Q` can be checked by dimension shifting: for `P`
closed under cokernels, it holds if `R⁰F` sends `P` into `Q` and every object of `P` embeds into an
object `Y` of `P` with every `Rⁿ⁺¹F(Y)` in `Q`, for instance with `Y` acyclic
(`CategoryTheory.Functor.le_inverseImage_rightDerived_of_exists_mono`). It then extends to
complexes: for `L` bounded below with cohomology in `P`, the complex `RF(L)` has cohomology in `Q`,
by the hypercohomology spectral sequence `RᵖF(Hᵠ(L)) ⇒ H^{p+q}(RF(L))`
(`CategoryTheory.Functor.homologyIn_rightDerivedFunctor_obj`).

## Main results

* `CategoryTheory.Functor.isoModSerre_rightDerived_map`: if `P` is a Serre class and each
  `RⁿF` maps `P` into `Q`, then each `RⁿF` maps isomorphisms modulo `P` to isomorphisms modulo `Q`.
* `CategoryTheory.Functor.isoModSerre_rightDerived_map_of_kernel_cokernel`: the version for one
  morphism, with hypotheses on its kernel and cokernel.
* `CategoryTheory.Functor.prop_rightDerived_obj_of_hasFiniteFlag_cokernel`: a condition on the
  objects `V_ν` passes to subobjects `L_ν` whose cokernels are filtered by the `L_ν'`.
* `CategoryTheory.Functor.isoModSerre_rightDerived_map_of_hasFiniteFlag`: for such families, a
  morphism whose kernel and cokernel are filtered by the `L_ν` becomes an isomorphism modulo `Q`.
* `CategoryTheory.Functor.isoModSerre_isInvertedBy_rightDerived_comp`: if `P` is a Serre class and
  each `RⁿF` maps `P` into `Q`, then `RⁿF ⋙ L` inverts the isomorphisms modulo `P` for any functor
  `L` inverting the isomorphisms modulo `Q`, such as a localization of `D` at `Q`.
* `CategoryTheory.Functor.isoModSerre_isBoundedTorsion_rightDerived_map`: right derived functors
  preserve isomorphisms up to bounded torsion.
* `CategoryTheory.Functor.le_inverseImage_rightDerived_of_exists_mono`: a condition for every
  `RⁿF` to send `P` into `Q`, by dimension shifting.
* `CategoryTheory.Functor.homologyIn_rightDerivedFunctor_obj`: if every `RⁿF` sends `P` into `Q`,
  then `RF` sends bounded below complexes with cohomology in `P` to complexes with cohomology
  in `Q`.

## References

* A. Chatzistamatiou and K. Rülling, *Hodge–Witt cohomology and Witt-rational singularities*,
  Doc. Math. 17 (2012), §3.7, Proposition 3.7.7.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294.
-/

public section

open CategoryTheory Limits ObjectProperty DerivedCategory Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] {Q : ObjectProperty D} [Q.IsSerreClass]

/-- The objects that `RⁿF` sends into a Serre class are closed under extensions. -/
instance (n : ℕ) : (Q.inverseImage (F.rightDerived n)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [prop_inverseImage_iff] at h₁ h₃ ⊢
    exact Q.prop_X₂_of_exact (F.rightDerived_exact₂ hS n) h₁ h₃

/-- Let `(L_ν)` and `(V_ν)` be two families of objects, and let `L_ν ⟶ V_ν` be monomorphisms whose
cokernels have finite flags with factors among the `L_ν'`. If every `RⁿF` sends every `V_ν` into a
Serre class `Q`, then every `RⁿF` sends every `L_ν` into `Q`. -/
theorem prop_rightDerived_obj_of_hasFiniteFlag_cokernel {N : Type*} {L V : N → C}
    (f : ∀ ν, L ν ⟶ V ν) [∀ ν, Mono (f ν)]
    (hf : ∀ ν, (TauCeti.ExactStructure.abelian C).hasFiniteFlag
      (ObjectProperty.ofObj L).isoClosure (Limits.cokernel (f ν)))
    (hV : ∀ ν n, Q ((F.rightDerived n).obj (V ν))) (ν : N) (n : ℕ) :
    Q ((F.rightDerived n).obj (L ν)) := by
  induction n generalizing ν with
  | zero => exact Q.prop_of_mono ((F.rightDerived 0).map (f ν)) (hV ν 0)
  | succ n ih =>
    have hc : Q ((F.rightDerived n).obj (Limits.cokernel (f ν))) := by
      refine (Q.prop_inverseImage_iff (F.rightDerived n) _).mp
        (TauCeti.ExactStructure.hasFiniteFlag_le_of_isClosedUnderExtensions ?_ _ (hf ν))
      rw [isoClosure_le_iff, ofObj_le_iff]
      exact fun ν' ↦ (Q.prop_inverseImage_iff (F.rightDerived n) _).mpr (ih ν')
    have hS := TauCeti.cokernelSequence_shortExact (f ν)
    exact Q.prop_X₂_of_exact (F.rightDerived_exact₁ hS n (n + 1) rfl) hc (hV ν (n + 1))

/-- **Dimension shifting modulo a Serre class.** Let `P` be a class of objects closed under
cokernels which `R⁰F` sends into a Serre class `Q`. If every object of `P` embeds into an object
`Y` of `P` such that every `Rⁿ⁺¹F(Y)` is in `Q`, then every `RⁿF` sends `P` into `Q`. -/
theorem le_inverseImage_rightDerived_of_exists_mono {P : ObjectProperty C}
    [P.IsClosedUnderCokernels] (h₀ : P ≤ Q.inverseImage (F.rightDerived 0))
    (h : ∀ X, P X → ∃ (Y : C) (f : X ⟶ Y), Mono f ∧ P Y ∧ ∀ n, Q ((F.rightDerived (n + 1)).obj Y))
    (n : ℕ) : P ≤ Q.inverseImage (F.rightDerived n) := by
  choose Y f _ hY hYn using fun X : {X // P X} ↦ h X.val X.property
  -- The cokernel of `f X` is again a member of the family, so it has a flag with one step.
  refine fun X hX ↦ F.prop_rightDerived_obj_of_hasFiniteFlag_cokernel (L := Subtype.val) f
    (fun X ↦ .of_label _ Subtype.val ⟨_, P.prop_cokernel (f X) X.property (hY X)⟩)
    (fun X n ↦ ?_) ⟨X, hX⟩ n
  cases n with
  | zero => exact h₀ _ (hY X)
  | succ n => exact hYn X n

/-- The case of an epimorphism `g`: the kernel and cokernel of `RⁿF(g)` are a quotient of
`RⁿF(ker g)` and a subobject of `Rⁿ⁺¹F(ker g)`. -/
private lemma isoModSerre_rightDerived_map_of_epi {X Y : C} (g : X ⟶ Y) [Epi g]
    (hg : ∀ n, Q ((F.rightDerived n).obj (Limits.kernel g))) (n : ℕ) :
    Q.isoModSerre ((F.rightDerived n).map g) := by
  have hS := TauCeti.kernelSequence_shortExact g
  exact ⟨Q.monoModSerre_g_of_exact (F.rightDerived_exact₂ hS n) (hg n),
    Q.epiModSerre_f_of_exact (F.rightDerived_exact₃ hS n (n + 1) rfl) (hg (n + 1))⟩

/-- The case of a monomorphism `f`: the cokernel of `RⁿF(f)` is a subobject of `RⁿF(coker f)`, and
its kernel is a quotient of `Rⁿ⁻¹F(coker f)`, or zero when `n = 0`. -/
private lemma isoModSerre_rightDerived_map_of_mono {X Y : C} (f : X ⟶ Y) [Mono f]
    (hf : ∀ n, Q ((F.rightDerived n).obj (Limits.cokernel f))) (n : ℕ) :
    Q.isoModSerre ((F.rightDerived n).map f) := by
  have hS := TauCeti.cokernelSequence_shortExact f
  refine ⟨?_, Q.epiModSerre_f_of_exact (F.rightDerived_exact₂ hS n) (hf n)⟩
  cases n with
  | zero => exact Q.monoModSerre_of_mono _
  | succ n => exact Q.monoModSerre_g_of_exact (F.rightDerived_exact₁ hS n (n + 1) rfl) (hf n)

/-- **Right derived functors of one morphism modulo a Serre class.** If every `RⁿF` sends the kernel
and the cokernel of `φ` into a Serre class `Q`, then every `RⁿF` sends `φ` to an isomorphism modulo
`Q`. -/
theorem isoModSerre_rightDerived_map_of_kernel_cokernel {X Y : C} {φ : X ⟶ Y}
    (hk : ∀ n, Q ((F.rightDerived n).obj (Limits.kernel φ)))
    (hc : ∀ n, Q ((F.rightDerived n).obj (Limits.cokernel φ))) (n : ℕ) :
    Q.isoModSerre ((F.rightDerived n).map φ) := by
  rw [← image.fac φ, Functor.map_comp]
  exact Q.isoModSerre.comp_mem _ _
    (F.isoModSerre_rightDerived_map_of_epi _
      (fun m ↦ Q.prop_of_iso ((F.rightDerived m).mapIso (kernelFactorThruImage φ)).symm (hk m)) n)
    (F.isoModSerre_rightDerived_map_of_mono _
      (fun m ↦ Q.prop_of_iso ((F.rightDerived m).mapIso (cokernelImageι φ)).symm (hc m)) n)

/-- Let `L_ν ⟶ V_ν` be monomorphisms whose cokernels have finite flags with factors among the
`L_ν'`, and let `φ` be a morphism whose kernel and cokernel have such flags. If every `RⁿF` sends
every `V_ν` into a Serre class `Q`, then every `RⁿF` sends `φ` to an isomorphism modulo `Q`.

In the proof of the strong linkage principle, `F` is the induction from a minimal parabolic to the
group, `φ` is the map between the two rank-one cohomology modules of the weights `s · μ` and `μ`,
and `ν` runs over the weights that are dominant for the parabolic, strongly linked to `μ` by
reflections in its simple root, and different from `μ`. For these `ν`, `V_ν` is the module induced
from the Borel and `L_ν` is its simple submodule. -/
theorem isoModSerre_rightDerived_map_of_hasFiniteFlag {N : Type*} {L V : N → C}
    (f : ∀ ν, L ν ⟶ V ν) [∀ ν, Mono (f ν)]
    (hf : ∀ ν, (TauCeti.ExactStructure.abelian C).hasFiniteFlag
      (ObjectProperty.ofObj L).isoClosure (Limits.cokernel (f ν)))
    (hV : ∀ ν n, Q ((F.rightDerived n).obj (V ν))) {X Y : C} {φ : X ⟶ Y}
    (hk : (TauCeti.ExactStructure.abelian C).hasFiniteFlag
      (ObjectProperty.ofObj L).isoClosure (Limits.kernel φ))
    (hc : (TauCeti.ExactStructure.abelian C).hasFiniteFlag
      (ObjectProperty.ofObj L).isoClosure (Limits.cokernel φ)) (n : ℕ) :
    Q.isoModSerre ((F.rightDerived n).map φ) := by
  have h (m : ℕ) : (TauCeti.ExactStructure.abelian C).hasFiniteFlag
      (ObjectProperty.ofObj L).isoClosure ≤ Q.inverseImage (F.rightDerived m) := by
    refine TauCeti.ExactStructure.hasFiniteFlag_le_of_isClosedUnderExtensions ?_
    rw [isoClosure_le_iff, ofObj_le_iff]
    exact fun ν ↦ (Q.prop_inverseImage_iff (F.rightDerived m) _).mpr
      (F.prop_rightDerived_obj_of_hasFiniteFlag_cokernel f hf hV ν m)
  exact F.isoModSerre_rightDerived_map_of_kernel_cokernel
    (fun m ↦ (Q.prop_inverseImage_iff (F.rightDerived m) _).mp (h m _ hk))
    (fun m ↦ (Q.prop_inverseImage_iff (F.rightDerived m) _).mp (h m _ hc)) n

section

variable {P : ObjectProperty C} [P.IsSerreClass]
  (hPQ : ∀ n, P ≤ Q.inverseImage (F.rightDerived n))
include hPQ

/-- **Right derived functors modulo Serre classes.** Let `F` be an additive functor between abelian
categories, the source having enough injectives, and let `P`, `Q` be Serre classes such that
every right derived functor `RⁿF` sends the objects of `P` into `Q`. Then every `RⁿF` sends
isomorphisms modulo `P` to isomorphisms modulo `Q`. -/
theorem isoModSerre_rightDerived_map {X Y : C} {φ : X ⟶ Y} (hφ : P.isoModSerre φ) (n : ℕ) :
    Q.isoModSerre ((F.rightDerived n).map φ) :=
  F.isoModSerre_rightDerived_map_of_kernel_cokernel (fun m ↦ hPQ m _ hφ.1)
    (fun m ↦ hPQ m _ hφ.2) n

/-- **Right derived functors descend to Serre quotients.** If every right derived functor `RⁿF`
sends the objects of `P` into `Q`, then `RⁿF` followed by any functor `L` inverting the
isomorphisms modulo `Q`, for instance a localization of `D` at them
(`CategoryTheory.Localization.inverts`), inverts the isomorphisms modulo `P`. Hence it factors,
through `CategoryTheory.Localization.lift`, over any localization of `C` at the isomorphisms modulo
`P`. -/
theorem isoModSerre_isInvertedBy_rightDerived_comp {D' : Type*} [Category* D'] (L : D ⥤ D')
    (hL : Q.isoModSerre.IsInvertedBy L) (n : ℕ) :
    P.isoModSerre.IsInvertedBy (F.rightDerived n ⋙ L) :=
  fun _ _ _ hφ ↦ hL _ (F.isoModSerre_rightDerived_map hPQ hφ n)

end

/-- **Right derived functors up to bounded torsion.** Every right derived functor of an additive
functor sends a morphism whose kernel and cokernel are killed by nonzero integers to a morphism
with the same property. -/
theorem isoModSerre_isBoundedTorsion_rightDerived_map {X Y : C} {φ : X ⟶ Y}
    (hφ : (isBoundedTorsion C).isoModSerre φ) (n : ℕ) :
    (isBoundedTorsion D).isoModSerre ((F.rightDerived n).map φ) :=
  F.isoModSerre_rightDerived_map (fun n ↦ isBoundedTorsion_le_inverseImage (F.rightDerived n)) hφ n

section Complex

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
  [TauCeti.HasKInjectiveResolutions C] (F : C ⥤ D) [F.Additive]
  {Q : ObjectProperty D} [Q.IsSerreClass]

/-- **Right derived functors of bounded below complexes modulo a Serre class.** If every `RⁿF` sends
the objects of `P` into a Serre class `Q`, then `RF` sends a bounded below complex with cohomology
in `P` to a complex with cohomology in `Q`. -/
theorem homologyIn_rightDerivedFunctor_obj {P : ObjectProperty C}
    (hF : ∀ n, P ≤ Q.inverseImage (F.rightDerived n)) {L : DerivedCategory C} (a : ℤ) [L.IsGE a]
    (hL : homologyIn P L) : homologyIn Q (F.rightDerivedFunctor.obj L) := by
  -- In the hypercohomology spectral sequence `RᵖF(Hᵠ(L)) ⇒ H^{p+q}(RF(L))` every total degree has
  -- finitely many nonzero terms, all in `Q`.
  refine (homologyIn_iff _).2 fun n ↦ ?_
  refine Q.prop_of_iso (F.rightHyperderivedSpectralObjectAbutmentIso L n) ?_
  refine (F.rightHyperderivedSpectralSequenceStrongConvergence L a).toConvergence
    |>.prop_abutment_of_bounded_support_cohomological
      (Set.mem_univ n) (r := 2) le_rfl Q (a := 0) (b := a) ?_ ?_
  · rintro ⟨p, q⟩ - hpq
    by_cases hp : p < 0
    · exact TStructure.t
        |>.isZero_mapHomologicalFunctor_spectralObject_spectralSequence_page_two_X_of_add_le
          _ F.isZero_homologyFunctor_zero_rightDerivedFunctor_obj_of_isGE L (by lia) q
    · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hp)
      exact ((F.rightDerived p).map_isZero (L.isZero_of_isGE a q (hpq.resolve_left hp))).of_iso
        (F.rightHyperderivedSpectralSequenceSecondPageXIso L p q)
  · rintro ⟨p, q⟩ - hp -
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    exact Q.prop_of_iso (F.rightHyperderivedSpectralSequenceSecondPageXIso L p q).symm
      (hF p _ ((homologyIn_iff L).1 hL q))

end Complex

end CategoryTheory.Functor
