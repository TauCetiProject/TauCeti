/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Grp
public import TauCeti.AlgebraicGeometry.FiniteEtale.Exactness
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.FiniteEtale.MorphismProperty
import TauCeti.AlgebraicGeometry.FiniteEtale.ZariskiLocal
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Normal
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Normal
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Restricting finite étale schemes over a normal base to a dense open

Let `X` be a normal integral scheme and `U` a nonempty open subscheme. Restriction of finite étale
schemes over `X` to `U` is fully faithful: every morphism over `U` between the restrictions of two
finite étale schemes over `X` extends uniquely to a morphism over `X`. Since restriction is
monoidal, the same holds for homomorphisms of finite étale group schemes.

Faithfulness holds over any base, because `U` is dense
(`TauCeti.FiniteEtaleScheme.faithful_pullback`). Fullness is Zariski local on `X`
(`TauCeti.FiniteEtaleScheme.full_pullback_ι_of_openCover`). On an affine chart `S`, which is
integral, the preimage of `U` contains the basic open `D(g)` of a nonzero, hence nonzerodivisor,
function `g`. The affine statement needs no irreducibility, only normality of `S` and a
nonzerodivisor `g`, and its proof has three steps.

* A criterion over an affine base `S`
  (`TauCeti.AlgebraicGeometry.overPullback_map_bijective_of_isIntegrallyClosedIn`). Let
  `j : T ⟶ S` be a morphism and `Y` a scheme over `S` such that `Γ(Y, 𝒪)` is integrally closed in
  `Γ(Y ×_S T, 𝒪)`. Then every morphism `Y ×_S T ⟶ Y' ×_S T` over `T` into a scheme `Y'` integral
  over `S`, for instance a finite étale one, is the base change of a unique morphism `Y ⟶ Y'`.
* Integral closedness over a basic open. A finite étale `S`-scheme `Y` is normal, the image `s`
  of `g` in `Γ(Y, 𝒪)` is a nonzerodivisor since `Y` is flat over `S`, and `Y ×_S D(g)` is the
  basic open of `s` in `Y`, with functions `Γ(Y, 𝒪)_s`. A normal ring is integrally closed in
  each of its localizations at nonzerodivisors
  (`TauCeti.AlgebraicGeometry.Spec.isIntegrallyClosedIn_of_presheaf_map_leTop_bijective`).
* From `D(g)` to an open `W ⊇ D(g)`: base change from `W` to `D(g)` is faithful, since `D(g)` is
  dense, so fullness of restriction to `D(g)` gives fullness of restriction to `W`.

Normality cannot be dropped: on a nodal plane cubic, the connected finite étale double cover
glued crosswise from two copies of the normalization has no section over the curve, but two
sections over the complement of the node. Irreducibility cannot be dropped either: if `X` is the
disjoint union of two copies of `Spec k` and `U` is one of them, the two sections of the trivial
double cover of `X` that agree over `U` have the same restriction to `U`. Finiteness cannot be
dropped: for `U ≠ X`, the étale open immersion `U ⟶ X` has a section over `U` but none over `X`.

## Main results

* `TauCeti.FiniteEtaleScheme.full_pullback_basicOpen_ι`: over a normal affine scheme,
  restriction to the basic open of a nonzerodivisor is full.
* `TauCeti.FiniteEtaleScheme.fullyFaithfulPullbackιOfBasicOpenLE`: over a normal affine scheme,
  restriction to an open containing the basic open of a nonzerodivisor is fully faithful.
* `TauCeti.FiniteEtaleScheme.fullyFaithfulPullbackιOfIsNormalScheme`: over a normal integral
  scheme, restriction to a nonempty open is fully faithful.
* `TauCeti.FiniteEtaleScheme.fullyFaithfulMapGrpPullbackιOfIsNormalScheme`: the same for finite
  étale group schemes and their homomorphisms.

## References

* [The Stacks Project, Lemma 0BQI](https://stacks.math.columbia.edu/tag/0BQI) and
  [Lemma 0BN6](https://stacks.math.columbia.edu/tag/0BN6): over a normal integral scheme, the
  fundamental group of a nonempty open maps onto that of the whole scheme, which is equivalent
  to full faithfulness of restriction of finite étale covers. The proof here is algebraic and
  does not use fundamental groups.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (IsNormalScheme isNormalScheme_iff_forall_stalk
  isNormalScheme_iff_forall_affineOpens isNormalScheme_Spec_iff_forall_localization)
open scoped nonZeroDivisors

universe u

namespace TauCeti.FiniteEtaleScheme

section Affine

variable {S : Scheme.{u}} [IsAffine S]

/-- On an affine scheme, the basic open of a nonzerodivisor is dense. -/
private theorem dense_basicOpen_of_mem_nonZeroDivisors {g : Γ(S, ⊤)} (hg : g ∈ Γ(S, ⊤)⁰) :
    Dense (S.basicOpen g : Set S) := by
  have hS := isAffineOpen_top S
  rw [← hS.fromSpec_image_basicOpen]
  exact DenseRange.dense_image (f := hS.fromSpec) (by simp [DenseRange])
    hS.fromSpec.continuous (PrimeSpectrum.dense_basicOpen_of_mem_nonZeroDivisors hg)

/-- Over a normal affine scheme `S`, the functions of a finite étale scheme `Y` are integrally
closed in the functions of its restriction to the basic open of a nonzerodivisor `g` of
`Γ(S, 𝒪)`. -/
private theorem isIntegrallyClosedIn_appTop_pullback_fst_basicOpen [IsNormalScheme S]
    {g : Γ(S, ⊤)} (hg : g ∈ Γ(S, ⊤)⁰) (Y : FiniteEtaleScheme S) :
    letI := (Limits.pullback.fst Y.obj.hom (S.basicOpen g).ι).appTop.hom.toAlgebra
    IsIntegrallyClosedIn Γ(Y.obj.left, ⊤)
      Γ(Limits.pullback Y.obj.hom (S.basicOpen g).ι, ⊤) := by
  set e := Limits.pullback.fst Y.obj.hom (S.basicOpen g).ι
  have : IsAffine Y.obj.left := isAffine_of_isAffineHom Y.obj.hom
  set s : Γ(Y.obj.left, ⊤) := Y.obj.hom.appTop g
  -- `Y` is normal, being étale over a normal scheme.
  have hY : IsNormalScheme Y.obj.left := isNormalScheme_iff_forall_stalk.mpr fun y ↦
    (Y.obj.hom.isDomain_and_isIntegrallyClosed_stalk_iff_of_etale y).mp
      ⟨inferInstance, inferInstance⟩
  have hB : IsNormalScheme (Spec Γ(Y.obj.left, ⊤)) :=
    isNormalScheme_iff_forall_affineOpens.mp hY ⟨⊤, isAffineOpen_top _⟩
  -- The image `s` of `g` is a nonzerodivisor, as `Y` is flat over `S`.
  have hs : s ∈ Γ(Y.obj.left, ⊤)⁰ := by
    have := Y.obj.hom.flat_appTop
    algebraize [Y.obj.hom.appTop.hom]
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(Y.obj.left, ⊤)) hg
    refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ hreg ?_
    change g • x = g • 0
    rw [smul_zero, Algebra.smul_def, mul_comm]
    exact hx
  -- `Y ×_S D(g)` is the basic open of `s` in `Y`, so its functions are `Γ(Y, 𝒪)_s`.
  have hrange : ⊤ ⊓ e.opensRange = Y.obj.left.basicOpen s := by
    rw [top_inf_eq, Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι,
      Scheme.preimage_basicOpen_top]
  let := e.appTop.hom.toAlgebra
  have : IsLocalization.Away s Γ(Limits.pullback Y.obj.hom (S.basicOpen g).ι, ⊤) :=
    e.isLocalization_app_of_inf_opensRange_eq isCompact_univ isQuasiSeparated_univ hrange
  exact TauCeti.AlgebraicGeometry.Spec.isIntegrallyClosedIn_of_presheaf_map_leTop_bijective
    (Submonoid.powers_le.mpr hs) ⊤
    (fun p _ ↦ ((isNormalScheme_Spec_iff_forall_localization _).mp hB p.asIdeal).2)
    (by
      rw [show (⊤ : (Spec (.of Γ(Y.obj.left, ⊤))).Opens).leTop = 𝟙 ⊤ from rfl, op_id,
        CategoryTheory.Functor.map_id]
      exact Function.bijective_id)

/-- Over a normal affine scheme `S`, restriction of finite étale schemes to the basic open of a
nonzerodivisor of `Γ(S, 𝒪)` is full. -/
theorem full_pullback_basicOpen_ι [IsNormalScheme S] {g : Γ(S, ⊤)} (hg : g ∈ Γ(S, ⊤)⁰) :
    (pullback (S.basicOpen g).ι).Full where
  map_surjective {Y Y'} φ := by
    obtain ⟨k, hk⟩ := (TauCeti.AlgebraicGeometry.overPullback_map_bijective_of_isIntegrallyClosedIn
      _ (Y' := Y'.obj) (isIntegrallyClosedIn_appTop_pullback_fst_basicOpen hg Y)).2 φ.hom
    exact ⟨ObjectProperty.homMk k, ObjectProperty.hom_ext _ hk⟩

/-- Over a normal affine scheme `S`, restriction of finite étale schemes to an open `W` is fully
faithful if `W` contains the basic open of a nonzerodivisor of `Γ(S, 𝒪)`. -/
noncomputable def fullyFaithfulPullbackιOfBasicOpenLE [IsNormalScheme S] (W : S.Opens)
    {g : Γ(S, ⊤)} (hg : g ∈ Γ(S, ⊤)⁰) (hW : S.basicOpen g ≤ W) :
    (pullback W.ι).FullyFaithful :=
  have ⟨_, _⟩ : (pullback W.ι).Full ∧ (pullback W.ι).Faithful := by
    have hdense := dense_basicOpen_of_mem_nonZeroDivisors hg
    have := Opens.isDominant_ι (hdense.mono hW)
    have := Opens.isDominant_homOfLE hdense hW
    have := full_pullback_basicOpen_ι hg
    -- Restriction to `D(g)` factors through restriction to `W`, and the second step is faithful.
    exact ⟨Functor.Full.of_comp_faithful_iso (G := pullback (S.homOfLE hW))
      ((pullbackComp _ W.ι).symm ≪≫ eqToIso (by rw [Scheme.homOfLE_ι])), inferInstance⟩
  .ofFullyFaithful _

end Affine

variable {X : Scheme.{u}}

/-- **Finite étale schemes over a normal base.** Over a normal integral scheme `X`, restriction
of finite étale schemes to a nonempty open subscheme `U` is fully faithful: every morphism over
`U` between restrictions extends uniquely to a morphism over `X`. -/
noncomputable def fullyFaithfulPullbackιOfIsNormalScheme [IsIntegral X] [IsNormalScheme X]
    (U : X.Opens) (hU : (U : Set X).Nonempty) : (pullback U.ι).FullyFaithful :=
  have hdense : Dense (U : Set X) := U.isOpen.dense hU
  have ⟨_, _⟩ : (pullback U.ι).Full ∧ (pullback U.ι).Faithful := by
    have := Opens.isDominant_ι hdense
    let 𝒰 := X.affineOpenCover
    -- On each affine chart, the preimage of `U` contains the basic open of a nonzerodivisor:
    -- of a nonzero function if the chart is nonempty, and of `1` otherwise.
    have key (i : 𝒰.I₀) : ∃ g : Γ(Spec (𝒰.X i), ⊤), g ∈ Γ(Spec (𝒰.X i), ⊤)⁰ ∧
        (Spec (𝒰.X i)).basicOpen g ≤ 𝒰.f i ⁻¹ᵁ U := by
      by_cases hne : Nonempty (Spec (𝒰.X i))
      · have := isIntegral_of_isOpenImmersion (𝒰.f i)
        obtain ⟨x⟩ := hne
        obtain ⟨_, ⟨y, rfl⟩, hy⟩ := nonempty_preirreducible_inter
          (𝒰.f i).isOpenEmbedding.isOpen_range U.isOpen ⟨_, x, rfl⟩ hU
        obtain ⟨g, hgW, hyg⟩ := (isAffineOpen_top (Spec (𝒰.X i))).exists_basicOpen_le
          (V := 𝒰.f i ⁻¹ᵁ U) ⟨y, hy⟩ trivial
        refine ⟨g, mem_nonZeroDivisors_of_ne_zero ?_, hgW⟩
        rintro rfl
        rw [Scheme.basicOpen_zero] at hyg
        exact hyg
      · refine ⟨1, one_mem _, fun x _ ↦ (hne ⟨x⟩).elim⟩
    choose g hg hgU using key
    refine ⟨full_pullback_ι_of_openCover U hdense 𝒰.openCover fun i ↦ ?_, inferInstance⟩
    have : IsNormalScheme (Spec (𝒰.X i)) := IsNormalScheme.openCover 𝒰.openCover i
    exact (fullyFaithfulPullbackιOfBasicOpenLE _ (hg i) (hgU i)).full
  .ofFullyFaithful _

/-- **Finite étale group schemes over a normal base.** Over a normal integral scheme `X`,
restriction of finite étale group schemes to a nonempty open subscheme `U` is fully faithful:
every homomorphism over `U` between restrictions extends uniquely to a homomorphism over `X`. -/
noncomputable def fullyFaithfulMapGrpPullbackιOfIsNormalScheme [IsIntegral X] [IsNormalScheme X]
    (U : X.Opens) (hU : (U : Set X).Nonempty) : (pullback U.ι).mapGrp.FullyFaithful :=
  (fullyFaithfulPullbackιOfIsNormalScheme U hU).mapGrp

end TauCeti.FiniteEtaleScheme
