/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Acyclic
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple.AmpleLocus
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.Limit.Noetherian
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Uniform Serre vanishing on the fibres of a proper flat family

Let `f : X ⟶ S` be proper, flat and locally of finite presentation over a quasi-compact scheme, `E`
a finite locally free sheaf on `X` and `P` a line bundle on `X` ample relatively to `f`. Serre
vanishing on a fibre `X_s` gives `H^q(X_s, (E ⊗ P^m)_s) = 0` for all `q > 0` and all large `m`. This
file proves that the bound on `m` can be chosen independently of the point `s`. No Noetherian
hypothesis is made on `S`.

If `S` is affine and Noetherian and `P` is ample, then `H^q(X, E ⊗ P^m) = 0` for all `q > 0` and all
large `m`, and by flatness this vanishing passes to all fibres. In general it is enough to find a
bound on a neighbourhood of each point `s` of an affine scheme `S`. The family, `E` and `P` are
pulled back together from a family over an affine Noetherian scheme, and there the line bundle is
ample over a neighbourhood of the image of `s`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.eventually_forall_subsingleton_cohomology_fiber_tensor_objTensorPow`:
  uniform Serre vanishing on the fibres.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The cohomology of `E ⊗ P^m` on the fibre over `s` vanishes in all positive degrees. -/
private abbrev FiberVanishing {X S : Scheme.{u}} (f : X ⟶ S) (E : FiniteLocallyFreeSheaf X)
    (P : InvertibleSheaf X) (m : ℕ) (s : S) : Prop :=
  ∀ q > 0, Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj
    (E ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj (P.objTensorPow m)).obj) q)

/-- The vanishing on the fibres is compatible with base change, for sheaves `E'` and `P'` which are
isomorphic to the pullbacks of `E` and `P`. -/
private theorem fiberVanishing_iff_of_isPullback {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {h : X' ⟶ X} (H : IsPullback h f' f g)
    [QuasiCompact f] [QuasiSeparated f] {E : FiniteLocallyFreeSheaf X} {P : InvertibleSheaf X}
    {E' : FiniteLocallyFreeSheaf X'} {P' : InvertibleSheaf X'}
    (hE : Nonempty ((FiniteLocallyFreeSheaf.pullback h).obj E ≅ E'))
    (hP : LineBundleClass.pullback h (.mk P) = .mk P') (m : ℕ) (s : S') :
    FiberVanishing f' E' P' m s ↔ FiberVanishing f E P m (g s) := by
  obtain ⟨e⟩ := hE
  obtain ⟨e'⟩ := LineBundleClass.mk_eq_mk_iff.1
    (show LineBundleClass.mk ((InvertibleSheaf.pullback h).obj (P.objTensorPow m)) =
      LineBundleClass.mk (P'.objTensorPow m) by
        simp only [← LineBundleClass.pullback_mk, LineBundleClass.mk_objTensorPow,
          LineBundleClass.pullback_pow, hP])
  have φ := (ObjectProperty.ι _).mapIso
    ((Functor.Monoidal.μIso (FiniteLocallyFreeSheaf.pullback h) _ _).symm ≪≫
      (e ⊗ᵢ (InvertibleSheaf.pullbackToFiniteLocallyFreeIso h (P.objTensorPow m) ≪≫
        (InvertibleSheaf.toFiniteLocallyFree X').mapIso (ObjectProperty.isoMk _ e'))))
  simp only [ObjectProperty.ι_obj, FiniteLocallyFreeSheaf.pullback_obj_obj] at φ
  exact forall₂_congr fun q _ ↦ (subsingleton_cohomology_congr
    ((Scheme.Modules.pullback (f'.fiberι s)).mapIso φ) q).symm.trans
      (H.subsingleton_cohomology_fiber_baseChange_iff _ q s)

/-- Uniform vanishing for an ample line bundle over an affine Noetherian base. -/
private theorem eventually_forall_fiberVanishing_of_isAmple {X S : Scheme.{u}}
    [IsAffine S] [IsNoetherian S] (f : X ⟶ S) [IsProper f] [Flat f] (E : FiniteLocallyFreeSheaf X)
    {P : InvertibleSheaf X} (hP : (LineBundleClass.mk P).IsAmple) :
    ∀ᶠ m in Filter.atTop, ∀ s : S, FiberVanishing f E P m s := by
  have : IsNoetherianRing Γ(S, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top S⟩
  filter_upwards [P.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple hP
    (R := Γ(S, ⊤)) (f ≫ S.isoSpec.hom) E.obj] with m hm s q hq
  let F := E ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj (P.objTensorPow m)
  refine f.subsingleton_cohomology_fiber_of_isAffineOpen F.obj (isAffineOpen_top S)
    (fun x _ ↦ F.obj.flat_stalk_over_target f x) q (fun j hj ↦ ?_) (Opens.mem_top s)
  -- The underlying module of a tensor product in the full subcategories is by definition the tensor
  -- product of the underlying modules.
  have : Subsingleton (Cohomology F.obj j) := hm j (hq.trans_le hj)
  exact (cohomologyOnTopIso F.obj j).addCommGroupIsoToAddEquiv.toEquiv.subsingleton

/-- Over an affine base, each point has a neighbourhood over which the vanishing is uniform. -/
private theorem exists_eventually_forall_fiberVanishing {X S : Scheme.{u}}
    [IsAffine S] (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (E : FiniteLocallyFreeSheaf X) {P : InvertibleSheaf X}
    (hP : (LineBundleClass.mk P).IsRelativelyAmple f) (s : S) :
    ∃ W : S.Opens, s ∈ W ∧ ∀ᶠ m in Filter.atTop, ∀ s ∈ W, FiberVanishing f E P m s := by
  obtain ⟨S₀, _, _, X₀, f₀, _, _, E₀, a, b, H, hE₀⟩ :=
    f.exists_isPullback_over_noetherian_of_finiteLocallyFreeSheaf E
  have : IsAffineHom b := isAffineHom_of_isAffine b
  -- The class of `P` comes from the base change `f₁` of `f₀` to a scheme `T` of finite type.
  obtain ⟨T, _, _, u, h, c, H₁, hh, -, hc⟩ :=
    exists_isPullback_lineBundleClass_pullback_finiteType H (.mk P)
  obtain ⟨P₁, rfl⟩ := LineBundleClass.mk_surjective c
  have : IsAffine T.left := isAffine_of_isAffineHom T.hom
  have : IsNoetherian T.left := isNoetherian_of_finiteType T.hom
  let f₁ := pullback.fst T.hom f₀
  let E₁ := (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom f₀)).obj E₀
  have hE₁ : Nonempty ((FiniteLocallyFreeSheaf.pullback h).obj E₁ ≅ E) :=
    hE₀.map ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq hh).app E₀ ≪≫ ·)
  have : LocallyOfFinitePresentation f₁ := inferInstance
  -- Over a neighbourhood `V` of the image of `s`, the model of `P` is ample.
  obtain ⟨V, hV, hsV, hVP⟩ := f₁.exists_isAffineOpen_isAmple_pullback_ι_of_isAmple_pullback_fiberι
    ((LineBundleClass.isAmple_pullback_fiberι_iff_of_isPullback H₁ _ s).1
      (hc ▸ hP.isAmple_pullback_fiberι s))
  have : IsAffine V.toScheme := hV
  have : IsNoetherian V.toScheme := { }
  rw [LineBundleClass.pullback_mk] at hVP
  refine ⟨u ⁻¹ᵁ V, hsV, ?_⟩
  filter_upwards [(f₁ ∣_ V).eventually_forall_fiberVanishing_of_isAmple
    ((FiniteLocallyFreeSheaf.pullback (f₁ ⁻¹ᵁ V).ι).obj E₁) hVP] with m hm t ht
  refine (fiberVanishing_iff_of_isPullback H₁ hE₁ hc m t).2 ?_
  exact (fiberVanishing_iff_of_isPullback (isPullback_morphismRestrict f₁ V).flip
    ⟨Iso.refl _⟩ (LineBundleClass.pullback_mk _ _) m ⟨u t, ht⟩).1 (hm _)

/-- **Uniform Serre vanishing on the fibres.** Let `f : X ⟶ S` be proper, flat and locally of finite
presentation over a quasi-compact scheme, `E` a finite locally free sheaf on `X` and `P` a line
bundle ample relatively to `f`. For all large `m`, `H^q(X_s, (E ⊗ P^m)_s) = 0` for every point `s`
of `S` and every `q > 0`. -/
theorem eventually_forall_subsingleton_cohomology_fiber_tensor_objTensorPow {X S : Scheme.{u}}
    [CompactSpace S] (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (E : FiniteLocallyFreeSheaf X) {P : InvertibleSheaf X}
    (hP : (LineBundleClass.mk P).IsRelativelyAmple f) :
    ∀ᶠ m in Filter.atTop, ∀ s : S, ∀ q > 0, Subsingleton (Cohomology
      ((Scheme.Modules.pullback (f.fiberι s)).obj
        (E ⊗ (InvertibleSheaf.toFiniteLocallyFree X).obj (P.objTensorPow m)).obj) q) := by
  have key (s : S) : ∃ W : S.Opens, s ∈ W ∧ ∀ᶠ m in Filter.atTop, ∀ s ∈ W,
      FiberVanishing f E P m s := by
    obtain ⟨A, hA, hsA, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top s)
    have : IsAffine A.toScheme := hA
    have HA := (isPullback_morphismRestrict f A).flip
    have hPA := hP.morphismRestrict A
    rw [LineBundleClass.pullback_mk] at hPA
    obtain ⟨W, hsW, hW⟩ := (f ∣_ A).exists_eventually_forall_fiberVanishing
      ((FiniteLocallyFreeSheaf.pullback (f ⁻¹ᵁ A).ι).obj E) hPA ⟨s, hsA⟩
    refine ⟨A.ι ''ᵁ W, ⟨_, hsW, rfl⟩, hW.mono ?_⟩
    rintro m hm _ ⟨t, ht, rfl⟩
    exact (fiberVanishing_iff_of_isPullback HA ⟨Iso.refl _⟩
      (LineBundleClass.pullback_mk _ _) m t).1 (hm t ht)
  choose W hsW hW using key
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun s ↦ (W s : Set S))
    (fun s ↦ (W s).isOpen) fun s _ ↦ Set.mem_iUnion.2 ⟨s, hsW s⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun s _ ↦ hW s] with m hm s
  obtain ⟨i, hi, hs⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ s))
  exact hm i hi s hs

end AlgebraicGeometry.Scheme.Hom
