/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Endomorphism
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Fixed
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.FlatBaseChange
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.PseudoCoherent.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FilteredColimit
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Frobenius.FixedPoints
import TauCeti.RingTheory.PartialFrobenius.Fixed
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Descent of sheaves of modules along the partial Frobenius

Let `K` be a finite field with `q` elements, `X` a scheme over `K`, `Ω` a `K`-algebra and
`g : P = X ×_K Spec Ω ⟶ X` the projection. The partial Frobenius `φ = id × Frob_Ω` of `P` satisfies
`φ ≫ g = g`, so the pullback `g^* E` of a sheaf of modules on `X` has a canonical isomorphism
`φ^* g^* E ≅ g^* E`. This file proves that a coherent sheaf `M` on `P` with an isomorphism
`ψ : φ^* M ≅ M` comes from `X` in this way, if `X` is proper and `Ω` is a separably closed field,
and that the morphisms `E ⟶ E'` are the morphisms `g^* E ⟶ g^* E'` compatible with the
partial Frobenius, if `E'` is quasi-coherent. The second statement holds for every `X` and every `Ω`
with connected spectrum.

The isomorphism `ψ` induces an endomorphism of `g_* M`, which sends a section `s` to `ψ (φ^* s)`
(`AlgebraicGeometry.Scheme.Modules.pushforwardEnd`). On sections over an affine open it is
semilinear over `c ↦ c ^ q`. The sheaf on `X` is the subsheaf of fixed sections. To see that it is
large enough, Lang's lemma for vector spaces of infinite dimension
(`LinearMap.IsLocallyFinite.isBaseChange_fixedPoints_of_linearIndependent`) is applied to the
sections of `M` over `g⁻¹ U`, for `U` an affine open of `X`. The endomorphism preserves linear
independence, since `φ` is a flat base change and `ψ` is an isomorphism. Lang's lemma also needs
every section `s` to lie in a finite-dimensional stable subspace. Such a subspace is constructed as
follows. The section `s` comes from a section `t` of a coherent submodule `J` of `g_* M`. The values
at `g^* t` of the morphisms `g^* J ⟶ M` form a stable subspace which contains `s`, and the space of
these morphisms has finite dimension since `P` is proper over `Ω`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pushforwardEnd_pullbackCompIsoOfEq_app_eq_self_iff`: the
  sections of `g^* E` fixed by the partial Frobenius are the sections of `E`, if `E` is
  quasi-coherent and the spectrum of `Ω` is connected.
* `AlgebraicGeometry.Scheme.Modules.exists_pullback_map_eq_of_partialFrobenius`: morphisms
  `g^* E ⟶ g^* E'` compatible with the partial Frobenius come from `X`, if `E'` is quasi-coherent
  and the spectrum of `Ω` is connected.
* `AlgebraicGeometry.Scheme.Modules.exists_pullback_iso_of_partialFrobenius`: coherent sheaves with
  a Frobenius isomorphism come from `X`, if `X` is proper and `Ω` is separably closed.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [CharP K p] {a : ℕ}
  (ha : Nat.card K = p ^ a) {P X : Scheme.{u}} [X.Over (Spec (.of K))] {g : P ⟶ X}

section Semilinear

variable {Ω : Type u} [CommRing Ω] [Algebra K Ω] [P.Over (Spec (.of Ω))]
  (H : IsPullback g (P ↘ Spec (.of Ω)) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))
  {M : P.Modules} (ψ : (pullback (partialFrobenius H ha)).obj M ⟶ M)

/-- The endomorphism of the sections of `M` over `g⁻¹ U` induced by `ψ`, as a map semilinear over
the `q`-power map of `Ω`. -/
private noncomputable def sectionsEnd {σ : Ω →+* Ω} (hσ : ∀ c, σ c = c ^ Nat.card K)
    (U : X.Opens) :
    letI := sectionsBaseModule Ω M (g ⁻¹ᵁ U)
    Γ(M, g ⁻¹ᵁ U) →ₛₗ[σ] Γ(M, g ⁻¹ᵁ U) :=
  letI := sectionsBaseModule Ω M (g ⁻¹ᵁ U)
  { toFun := (pushforwardEnd (partialFrobenius_fst H ha) ψ).app U
    map_add' := map_add _
    map_smul' c s := by
      have e : g ⁻¹ᵁ U ≤ partialFrobenius H ha ⁻¹ᵁ g ⁻¹ᵁ U := by
        rw [← Hom.comp_preimage, partialFrobenius_fst]
      refine (pushforwardEnd_app_apply _ ψ U e _).trans (Eq.trans ?_
        (congrArg _ (pushforwardEnd_app_apply _ ψ U e s).symm))
      -- `c` acts on sections as a function on `P`, which the partial Frobenius raises to the
      -- power `q`.
      refine (congrArg _ (map_smulₛₗ (Hom.pullbackSectionsLE _ M _ _ e) _ s)).trans ?_
      rw [Hom.app_smul]
      refine congrArg (· • _) ?_
      exact (partialFrobenius_appLE_baseRingToStructurePresheaf H ha e c).trans
        congr((P.baseRingToStructurePresheaf Ω).app _ $((hσ c).symm)) }

private theorem sectionsEnd_apply {σ : Ω →+* Ω} (hσ : ∀ c, σ c = c ^ Nat.card K) (U : X.Opens)
    (s : Γ(M, g ⁻¹ᵁ U)) :
    sectionsEnd ha H ψ hσ U s = (pushforwardEnd (partialFrobenius_fst H ha) ψ).app U s :=
  rfl

/-- The case of an affine open of `pushforwardEnd_pullbackCompIsoOfEq_app_eq_self_iff`. -/
private theorem pushforwardEnd_pullbackCompIsoOfEq_app_eq_self_iff_of_isAffineOpen
    [PreconnectedSpace (PrimeSpectrum Ω)] (E : X.Modules)
    [E.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (s : Γ((pullback g).obj E, g ⁻¹ᵁ U)) :
    (pushforwardEnd (partialFrobenius_fst H ha)
        ((pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E)).app U s = s ↔
      s ∈ Set.range (g.pullbackSections E U) := by
  let : Algebra K Γ(X, U) := X.algebraOfOver K U
  let : Algebra Ω Γ(P, g ⁻¹ᵁ U) := P.algebraOfOver Ω (g ⁻¹ᵁ U)
  let : Module K Γ(E, U) := sectionsBaseModule K E U
  let : Module Ω Γ((pullback g).obj E, g ⁻¹ᵁ U) := sectionsBaseModule Ω _ _
  let : Module K Γ((pullback g).obj E, g ⁻¹ᵁ U) := Module.compHom _ (algebraMap K Ω)
  have : IsScalarTower K Γ(X, U) Γ(E, U) := isScalarTower_sectionsBaseModule K E U
  have : IsScalarTower Ω Γ(P, g ⁻¹ᵁ U) Γ((pullback g).obj E, g ⁻¹ᵁ U) :=
    isScalarTower_sectionsBaseModule Ω _ _
  have : IsScalarTower K Ω Γ((pullback g).obj E, g ⁻¹ᵁ U) := .of_algebraMap_smul fun _ _ ↦ rfl
  have e : g ⁻¹ᵁ U ≤ partialFrobenius H ha ⁻¹ᵁ g ⁻¹ᵁ U := by
    rw [← Hom.comp_preimage, partialFrobenius_fst]
  have : Finite K := TauCeti.finite_of_natCard_eq_pow (Fact.out : p.Prime).ne_zero ha
  obtain ⟨σ, hσ⟩ := TauCeti.FiniteField.exists_ringHom_forall_apply_eq_pow_natCard K Ω
  have h := TauCeti.PartialFrobenius.apply_eq_self_iff_mem_range_of_isBaseChange
    (g.isBaseChange_pullbackSections E U H hU) hσ (sectionsEnd ha H _ hσ U) (fun t ↦ by
      have ht := pullbackCompIsoOfEq_hom_app_pullbackSectionsLE (partialFrobenius_fst H ha) E U
        (g ⁻¹ᵁ U) le_rfl (g ⁻¹ᵁ U) e t
      rw [g.pullbackSectionsLE_self] at ht
      rw [Hom.pullbackSectionsBaseLinear_apply]
      exact (pushforwardEnd_app_apply _ _ U e _).trans ht) s
  rwa [funext (g.pullbackSectionsBaseLinear_apply E U H.toCommSq), sectionsEnd_apply] at h

/-- For a sheaf of modules `E` on `X`, the complex `E ⟶ g_* g^* E ⟶ g_* g^* E` whose second map is
the partial Frobenius minus the identity. -/
private noncomputable abbrev shortComplex (E : X.Modules) : ShortComplex X.Modules :=
  .mk ((pullbackPushforwardAdjunction g).homEquiv _ _ (𝟙 ((pullback g).obj E)))
    (pushforwardEnd (partialFrobenius_fst H ha)
      ((pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E) - 𝟙 _) (by
    rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero,
      homEquiv_comp_pushforwardEnd_eq_self_iff, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id])

private theorem shortComplex_f_app_apply (E : X.Modules) (U : X.Opens) (t : Γ(E, U)) :
    (shortComplex ha H E).f.app U t = g.pullbackSections E U t := by
  refine (pullbackPushforwardAdjunction_homEquiv_app_apply g _ U t).trans ?_
  rw [Hom.id_app, ConcreteCategory.id_apply]

private theorem mono_shortComplex_f [Nontrivial Ω] (E : X.Modules) :
    Mono (shortComplex ha H E).f := by
  have : Flat g := MorphismProperty.of_isPullback H.flip inferInstance
  have : Surjective g := MorphismProperty.of_isPullback H.flip inferInstance
  -- The first map is the unit of the adjunction, and pullback along `g` is faithful.
  dsimp only [shortComplex]
  rw [Adjunction.homEquiv_id]
  infer_instance

/-- For `E` quasi-coherent and `Ω` with connected spectrum, the complex
`E ⟶ g_* g^* E ⟶ g_* g^* E` is exact: the partial Frobenius fixes only `E`. -/
private theorem exact_shortComplex [PreconnectedSpace (PrimeSpectrum Ω)] (E : X.Modules)
    [E.IsQuasicoherent] : (shortComplex ha H E).Exact := by
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have := isQuasicoherent_pushforward ((pullback g).obj E) g
  refine exact_of_forall_exact_app (V := fun U : X.affineOpens ↦ U.val)
    (fun U ↦ U.property) (iSup_affineOpens_eq_top X) fun U s ↦ ?_
  have h := pushforwardEnd_pullbackCompIsoOfEq_app_eq_self_iff_of_isAffineOpen ha H E U.property s
  rw [← Hom.sub_id_app_apply_eq_zero_iff] at h
  rwa [← funext fun t ↦ shortComplex_f_app_apply ha H E U.val t] at h

/-- **Fixed sections of the partial Frobenius.** Let `P = X ×_K Spec Ω` for a finite field `K` and a
`K`-algebra `Ω` with connected spectrum, and let `E` be a quasi-coherent sheaf on `X`. For every
open `U` of `X`, the sections of `g^* E` over `g⁻¹ U` that are fixed by the partial Frobenius are
the pullbacks of the sections of `E` over `U`. -/
theorem pushforwardEnd_pullbackCompIsoOfEq_app_eq_self_iff [PreconnectedSpace (PrimeSpectrum Ω)]
    (E : X.Modules) [E.IsQuasicoherent] (U : X.Opens) (s : Γ((pullback g).obj E, g ⁻¹ᵁ U)) :
    (pushforwardEnd (partialFrobenius_fst H ha)
        ((pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E)).app U s = s ↔
      s ∈ Set.range (g.pullbackSections E U) := by
  cases subsingleton_or_nontrivial Ω with
  | inl _ =>
    have : IsEmpty (Spec (.of Ω)) := inferInstanceAs (IsEmpty (PrimeSpectrum Ω))
    have : IsEmpty (g ⁻¹ᵁ U) := ⟨fun x ↦ IsEmpty.false ((P ↘ Spec (.of Ω)) x.val)⟩
    exact iff_of_true (Subsingleton.elim (α := Γ((pullback g).obj E, g ⁻¹ᵁ U)) _ _)
      ⟨0, Subsingleton.elim (α := Γ((pullback g).obj E, g ⁻¹ᵁ U)) _ _⟩
  | inr _ =>
  have := mono_shortComplex_f ha H E
  have h := exact_app_of_mono (exact_shortComplex ha H E) U s
  rw [funext (shortComplex_f_app_apply ha H E U)] at h
  exact (Hom.sub_id_app_apply_eq_zero_iff (pushforwardEnd (partialFrobenius_fst H ha) _)
    U s).symm.trans h

include ha in
/-- **Full faithfulness.** Let `P = X ×_K Spec Ω` for a finite field `K` and a `K`-algebra `Ω` with
connected spectrum, and let `E` and `E'` be sheaves of modules on `X` with `E'` quasi-coherent. A
morphism `g^* E ⟶ g^* E'` compatible with the partial Frobenius is the pullback of a morphism
`E ⟶ E'`. The morphism is unique, since `g` is flat and surjective
(`AlgebraicGeometry.Scheme.Modules.faithful_pullback_of_flat`). -/
theorem exists_pullback_map_eq_of_partialFrobenius [PreconnectedSpace (PrimeSpectrum Ω)]
    {E E' : X.Modules} [E'.IsQuasicoherent] (β : (pullback g).obj E ⟶ (pullback g).obj E')
    (hβ : (pullback (partialFrobenius H ha)).map β ≫
        ((pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E') =
      ((pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E) ≫ β) :
    ∃ f : E ⟶ E', (pullback g).map f = β := by
  cases subsingleton_or_nontrivial Ω with
  | inl _ =>
    have : IsEmpty (Spec (.of Ω)) := inferInstanceAs (IsEmpty (PrimeSpectrum Ω))
    have : IsEmpty P := Function.isEmpty (P ↘ Spec (.of Ω))
    exact ⟨0, (isZero_of_isEmpty _).eq_of_src _ _⟩
  | inr _ =>
  have hS := exact_shortComplex ha H E'
  have : Mono (shortComplex ha H E').f := mono_shortComplex_f ha H E'
  have hβ' := (homEquiv_comp_pushforwardEnd_eq_self_iff (partialFrobenius_fst H ha) _ β).mpr hβ
  refine ⟨hS.lift ((pullbackPushforwardAdjunction g).homEquiv _ _ β)
    ((Preadditive.comp_sub _ _ _).trans (by rw [hβ', Category.comp_id, sub_self])), ?_⟩
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  rw [← Category.comp_id ((pullback g).map _), Adjunction.homEquiv_naturality_left]
  exact hS.lift_f _ _

end Semilinear

section IsSepClosed

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [P.Over (Spec (.of Ω))]
  (H : IsPullback g (P ↘ Spec (.of Ω)) (X ↘ Spec (.of K))
    (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))
  {M : P.Modules} (ψ : (pullback (partialFrobenius H ha)).obj M ⟶ M)

omit [IsSepClosed Ω] in
/-- If `X` is proper and `M` is coherent, the Frobenius endomorphism of the sections of `M` over
`g⁻¹ U` is locally finite. -/
private theorem isLocallyFinite_sectionsEnd [IsProper (X ↘ Spec (.of K))]
    [M.IsFinitePresentation] {σ : Ω →+* Ω} (hσ : ∀ c, σ c = c ^ Nat.card K)
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := sectionsBaseModule Ω M (g ⁻¹ᵁ U)
    (sectionsEnd ha H ψ hσ U).IsLocallyFinite := by
  have : IsProper (P ↘ Spec (.of Ω)) := MorphismProperty.of_isPullback H ‹_›
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsNoetherian X :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have hφ := partialFrobenius_fst H ha
  have := isQuasicoherent_pushforward M g
  let : Module Ω Γ(M, g ⁻¹ᵁ U) := sectionsBaseModule Ω M (g ⁻¹ᵁ U)
  rw [LinearMap.isLocallyFinite_iff]
  intro s
  -- The section `s` lies in a coherent submodule `J` of the direct image.
  obtain ⟨J, _, _, j, _, t, ht⟩ := exists_isFiniteType_mono_app_eq ((pushforward g).obj M)
    (ι := Unit) (fun _ ↦ hU) fun _ ↦ s
  have : J.IsFinitePresentation :=
    (isPseudoCoherent_iff_isFinitePresentation J).mp ((isPseudoCoherent_iff_isFiniteType J).mpr ‹_›)
  have : ((pullback g).obj J).IsFinitePresentation := isFinitePresentation_pullback g J
  have := moduleFinite_hom_of_isProper Ω ((pullback g).obj J) M
  -- Evaluation of morphisms `g^* J ⟶ M` at the pullback of a section of `J`.
  let ev : ((pullback g).obj J ⟶ M) →ₗ[Ω] Γ(M, g ⁻¹ᵁ U) :=
    { __ := evalAtSectionAddHom _ (g ⁻¹ᵁ U) (g.pullbackSections J U (t ()))
      map_smul' c β := by
        simp only [ZeroHom.toFun_eq_coe, AddMonoidHom.toZeroHom_coe, evalAtSectionAddHom_apply]
        rw [smul_eq_comp_globalSectionsSmul, Hom.comp_app, ConcreteCategory.comp_apply,
          globalSectionsSmul_app_apply]
        -- By the definition of `sectionsBaseModule`, `c` acts on sections of `M` as the function
        -- `(P.baseRingToStructurePresheaf Ω).app _ c`.
        exact congrArg (· • _) (ConcreteCategory.congr_hom
          (baseRingToStructurePresheaf_app Ω P (op (g ⁻¹ᵁ U))) c).symm }
  have hev β : ev β = β.app (g ⁻¹ᵁ U) (g.pullbackSections J U (t ())) :=
    evalAtSectionAddHom_apply ..
  refine ⟨LinearMap.range ev, Module.Finite.iff_fg.mp inferInstance, ?_,
    ((pullbackPushforwardAdjunction g).homEquiv J M).symm j, ?_⟩
  · rintro _ ⟨β, rfl⟩
    have e : g ⁻¹ᵁ U ≤ partialFrobenius H ha ⁻¹ᵁ g ⁻¹ᵁ U := by
      rw [← Hom.comp_preimage, partialFrobenius_fst]
    rw [hev]
    exact ⟨(pullbackCompIsoOfEq hφ).inv.app J ≫ (pullback _).map β ≫ ψ, (hev _).trans <|
      (pullbackCompIsoOfEq_inv_app_comp_map_comp_app_pullbackSections hφ ψ β U e (t ())).trans
        (pushforwardEnd_app_apply hφ ψ U e _).symm⟩
  · have h := pullbackPushforwardAdjunction_homEquiv_app_apply g
      (((pullbackPushforwardAdjunction g).homEquiv J M).symm j) U (t ())
    rw [Equiv.apply_symm_apply] at h
    exact (hev _).trans (h.symm.trans (ht ()))

omit [IsSepClosed Ω] in
/-- If `ψ` is an isomorphism, the Frobenius endomorphism of the sections of `M` over `g⁻¹ U`
preserves linear independence: the partial Frobenius is a flat base change, along the `q`-power map
of `Ω`. -/
private theorem linearIndependent_sectionsEnd_comp [M.IsQuasicoherent] [IsIso ψ] {σ : Ω →+* Ω}
    (hσ : ∀ c, σ c = c ^ Nat.card K) {U : X.Opens} (hU : IsAffineOpen U) {ι : Type*}
    {v : ι → Γ(M, g ⁻¹ᵁ U)} :
    letI := sectionsBaseModule Ω M (g ⁻¹ᵁ U)
    LinearIndependent Ω v → LinearIndependent Ω (sectionsEnd ha H ψ hσ U ∘ v) := by
  intro hv
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hU' := hU.preimage g
  let (N : P.Modules) (W : P.Opens) : Module Ω Γ(N, W) := sectionsBaseModule Ω N W
  let : Algebra Ω Γ(P, g ⁻¹ᵁ U) := P.algebraOfOver Ω (g ⁻¹ᵁ U)
  let : Algebra Ω Γ(P, partialFrobenius H ha ⁻¹ᵁ g ⁻¹ᵁ U) := P.algebraOfOver Ω _
  have (N : P.Modules) (W : P.Opens) := isScalarTower_sectionsBaseModule Ω N W
  -- The partial Frobenius is the base change of `σ`.
  have hσ' : Spec.map (CommRingCat.ofHom σ) =
      qPowerFrobenius K (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) a ha := by
    obtain rfl : σ = _root_.iterateFrobenius Ω p a := RingHom.ext fun c ↦ by
      rw [hσ, ha, _root_.iterateFrobenius_def]
    rw [qPowerFrobenius_eq_iterated]
    exact Spec_map_iterateFrobenius Ω a
  have hφ := isPullback_partialFrobenius H ha
  rw [← hσ'] at hφ
  have hv' : LinearIndependent Ω
      ((partialFrobenius H ha).pullbackSections M (g ⁻¹ᵁ U) ∘ v) := by
    let := σ.toAlgebra
    exact (partialFrobenius H ha).linearIndependent_pullbackSections_of_isCompact M hφ
      hU'.isCompact hv
  -- Restriction from `φ⁻¹ g⁻¹ U` to `g⁻¹ U` is bijective, since these opens are equal, and `ψ` is
  -- bijective on sections.
  have e : g ⁻¹ᵁ U ≤ partialFrobenius H ha ⁻¹ᵁ g ⁻¹ᵁ U := by
    rw [← Hom.comp_preimage, partialFrobenius_fst]
  have he : partialFrobenius H ha ⁻¹ᵁ g ⁻¹ᵁ U ≤ g ⁻¹ᵁ U := by
    rw [← Hom.comp_preimage, partialFrobenius_fst]
  have : IsIso (homOfLE e) := ⟨homOfLE he, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let r := ((sectionsBasePresheafFunctor Ω).obj ((pullback (partialFrobenius H ha)).obj M)).map
    (homOfLE e).op ≫ ((sectionsBasePresheafFunctor Ω).map ψ).app (op (g ⁻¹ᵁ U))
  have hr : Function.Injective r := (ConcreteCategory.bijective_of_isIso r).injective
  have hr_apply (x : Γ((pullback (partialFrobenius H ha)).obj M, _)) : r.hom x = ψ.app (g ⁻¹ᵁ U)
      (((pullback (partialFrobenius H ha)).obj M).presheaf.map (homOfLE e).op x) :=
    (ConcreteCategory.comp_apply (((sectionsBasePresheafFunctor Ω).obj _).map (homOfLE e).op)
      (((sectionsBasePresheafFunctor Ω).map ψ).app (op (g ⁻¹ᵁ U))) x).trans
      ((sectionsBasePresheafFunctor_map_app_hom_apply Ω ψ _ _).trans
        (congrArg _ (sectionsBasePresheafFunctor_obj_map_hom_apply Ω _ _ x)))
  have hr' : ⇑(sectionsEnd ha H ψ hσ U) =
      r.hom ∘ (partialFrobenius H ha).pullbackSections M (g ⁻¹ᵁ U) := funext fun s ↦
    ((sectionsEnd_apply ha H ψ hσ U s).trans (pushforwardEnd_app_apply _ ψ U e s)).trans
      ((congrArg _ (Hom.pullbackSectionsLE_apply _ M _ _ e s)).trans (hr_apply _).symm)
  rw [hr']
  exact hv'.map' r.hom (LinearMap.ker_eq_bot.mpr hr)

/-- Let `α : g^* E ⟶ M` be a morphism whose transpose `E ⟶ g_* M` identifies the sections of `E`
over an affine open `U` with the sections of `M` over `g⁻¹ U` fixed by the Frobenius. If `X` is
proper, `M` is coherent and `ψ` is an isomorphism, then `α` is bijective on the sections over
`g⁻¹ U`. -/
private theorem bijective_app_of_forall_mem_range_iff [IsProper (X ↘ Spec (.of K))]
    [M.IsFinitePresentation] [IsIso ψ] {E : X.Modules} [E.IsQuasicoherent]
    (α : (pullback g).obj E ⟶ M) {U : X.Opens} (hU : IsAffineOpen U)
    (hinj : Function.Injective (((pullbackPushforwardAdjunction g).homEquiv E M α).app U))
    (hfix : ∀ s, (pushforwardEnd (partialFrobenius_fst H ha) ψ).app U s = s ↔
      s ∈ Set.range (((pullbackPushforwardAdjunction g).homEquiv E M α).app U)) :
    Function.Bijective (α.app (g ⁻¹ᵁ U)) := by
  have : Finite K := TauCeti.finite_of_natCard_eq_pow (Fact.out : p.Prime).ne_zero ha
  obtain ⟨σ, hσ⟩ := TauCeti.FiniteField.exists_ringHom_forall_apply_eq_pow_natCard K Ω
  let : Algebra K Γ(X, U) := X.algebraOfOver K U
  let : Algebra Ω Γ(P, g ⁻¹ᵁ U) := P.algebraOfOver Ω (g ⁻¹ᵁ U)
  let : Module K Γ(E, U) := sectionsBaseModule K E U
  let (N : P.Modules) : Module Ω Γ(N, g ⁻¹ᵁ U) := sectionsBaseModule Ω N _
  let (N : P.Modules) : Module K Γ(N, g ⁻¹ᵁ U) := Module.compHom _ (algebraMap K Ω)
  have : IsScalarTower K Γ(X, U) Γ(E, U) := isScalarTower_sectionsBaseModule K E U
  have (N : P.Modules) : IsScalarTower Ω Γ(P, g ⁻¹ᵁ U) Γ(N, g ⁻¹ᵁ U) :=
    isScalarTower_sectionsBaseModule Ω N _
  have (N : P.Modules) : IsScalarTower K Ω Γ(N, g ⁻¹ᵁ U) := .of_algebraMap_smul fun _ _ ↦ rfl
  -- `α` on the sections over `g⁻¹ U` is linear over `Ω`. The transpose of `α` on the sections over
  -- `U` is its composite with the pullback of sections, so it is linear over `K`.
  let α' := (α.appₗ (g ⁻¹ᵁ U)).restrictScalars Ω
  let i := (α'.restrictScalars K).comp (g.pullbackSectionsBaseLinear E U H.toCommSq)
  have hα' : ⇑α' = α.app (g ⁻¹ᵁ U) := α.coe_appₗ _
  have hi : ⇑i = ((pullbackPushforwardAdjunction g).homEquiv E M α).app U := funext fun t ↦
    (congr($hα' (g.pullbackSectionsBaseLinear E U H.toCommSq t)).trans
      congr(α.app _ $(g.pullbackSectionsBaseLinear_apply E U H.toCommSq t))).trans
      (pullbackPushforwardAdjunction_homEquiv_app_apply g α U t).symm
  rw [← hi] at hinj hfix
  -- By Lang's lemma the sections over `g⁻¹ U` are the base change of the fixed sections.
  have hb : IsBaseChange Ω i :=
    ((isLocallyFinite_sectionsEnd ha H ψ hσ hU).isBaseChange_fixedPoints_of_linearIndependent hσ
      (fun _ _ ↦ linearIndependent_sectionsEnd_comp ha H ψ hσ hU) (W := LinearMap.range i) fun s ↦
        (hfix s).symm).comp_equiv (LinearEquiv.ofInjective i hinj)
  rw [← hα']
  exact (IsBaseChange.bijective_iff_of_comp_eq (g.isBaseChange_pullbackSections E U H hU)
    α' fun _ ↦ rfl).mpr hb

/-- **Descent of coherent sheaves with a Frobenius isomorphism.** Let `X` be a proper scheme over a
finite field `K`, let `Ω` be a separably closed extension of `K`, and let `M` be a coherent
sheaf on `P = X ×_K Spec Ω` with an isomorphism `ψ : φ^* M ≅ M`, for `φ` the partial Frobenius
`id × Frob_Ω`. Then `(M, ψ)` is the pullback `g^* E` of a quasi-coherent sheaf `E` on `X`, with its
canonical isomorphism `φ^* g^* E ≅ g^* E`. -/
theorem exists_pullback_iso_of_partialFrobenius [IsProper (X ↘ Spec (.of K))]
    [M.IsFinitePresentation] [IsIso ψ] :
    ∃ (E : X.Modules) (_ : E.IsQuasicoherent) (α : (pullback g).obj E ≅ M),
      (pullback (partialFrobenius H ha)).map α.hom ≫ ψ =
        ((pullbackCompIsoOfEq (partialFrobenius_fst H ha)).hom.app E) ≫ α.hom := by
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have := isQuasicoherent_pushforward M g
  have hφ := partialFrobenius_fst H ha
  let S : ShortComplex X.Modules := .mk _ _ (kernel.condition (pushforwardEnd hφ ψ - 𝟙 _))
  have hS : S.Exact := ShortComplex.exact_kernel _
  have hE : S.X₁.IsQuasicoherent := isQuasicoherent_kernel _
  let α : (pullback g).obj S.X₁ ⟶ M := ((pullbackPushforwardAdjunction g).homEquiv _ _).symm S.f
  have hα : (pullbackPushforwardAdjunction g).homEquiv _ _ α = S.f := Equiv.apply_symm_apply _ _
  have : IsIso α := by
    refine Hom.isIso_of_bijective_app α (U := fun U : X.affineOpens ↦ g ⁻¹ᵁ U.val)
      (fun U ↦ U.property.preimage g) (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top X))
      fun ⟨U, hU⟩ ↦ bijective_app_of_forall_mem_range_iff ha H ψ α hU ?_ fun s ↦ ?_
    · rw [hα]
      exact Hom.app_injective_of_mono (kernel.ι _) U
    · rw [hα, ← Hom.sub_id_app_apply_eq_zero_iff]
      exact exact_app_of_isAffineOpen hS U hU s
  refine ⟨S.X₁, hE, asIso α, ?_⟩
  rw [asIso_hom, ← homEquiv_comp_pushforwardEnd_eq_self_iff, hα]
  exact sub_eq_zero.mp ((Preadditive.comp_sub _ _ _).symm.trans S.zero) |>.trans
    (Category.comp_id _)

end IsSepClosed

end AlgebraicGeometry.Scheme.Modules
