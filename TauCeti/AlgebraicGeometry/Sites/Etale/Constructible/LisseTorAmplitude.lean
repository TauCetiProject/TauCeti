/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.TorAmplitude
public import TauCeti.AlgebraicGeometry.Sites.Etale.Constructible.FiniteTorAmplitude
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Flat.CategoryTheory
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.TopCohomology
import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Stalk
import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.EtaleNeighborhood
import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.Extensions
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-!
# Lisse complexes with stalks of finite Tor amplitude

Let `Λ` be a Noetherian ring and `X` a quasi-compact scheme. A bounded lisse complex of étale
sheaves of `Λ`-modules on `X` whose geometric stalks all have finite Tor amplitude, for instance one
whose geometric stalks are perfect complexes, is in `Dᵇ_ctf(X, Λ)`
(`AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor_iff_forall_etaleStalk_of_isLisse` and
`AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor_of_isLisse_of_isPerfect`). It is enough to
consider a family of geometric points whose images cover `X`. The point is that the bound on the Tor
amplitude of the stalks is not assumed to be uniform.

For a bounded lisse complex `K` with cohomology in degrees `≤ c`, where `c ≤ b`, having a geometric
stalk of Tor amplitude in `[a, b]` is an open condition on the points of `X`. This is proved by
induction on `c`. If `c = a` and the stalk at `s` has Tor amplitude in `[a, b]`, then near `s` the
complex is a constant sheaf placed in degree `a`, whose Tor amplitude is that of its stalk. If
`c > a`, then near `s` a surjection from a constant sheaf on a finite free module onto the constant
sheaf `Hᶜ(K)` lifts to a morphism `Λⁿ[-c] ⟶ K`, and the induction hypothesis applies to its cone.
Quasi-compactness of `X` then bounds the Tor amplitude of all stalks at once.

## Main results

* `AlgebraicGeometry.Scheme.finiteTorAmplitude_iff_forall_etaleStalk_of_isLisse`: for bounded lisse
  complexes on a quasi-compact scheme, finite Tor amplitude is tested on geometric stalks.
  `AlgebraicGeometry.Scheme.finiteTorAmplitude_iff_forall_etaleStalk_of_isLisse_of_iUnion_eq_univ`
  is the version for a covering family of geometric points.
* `AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor_iff_forall_etaleStalk_of_isLisse` and
  `AlgebraicGeometry.Scheme.boundedConstructibleFiniteTor_of_isLisse_of_isPerfect`: membership of
  bounded lisse complexes in `Dᵇ_ctf(X, Λ)`.

## References

* The Stacks Project, Tag 03TQ and Tag 03TT.
-/

public section

noncomputable section

universe w₁ w₂ w₃ u

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory HomologicalComplex Topology
  TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {Λ : Type u} [CommRing Λ]

/-- Let `p : F ⟶ G` be an epimorphism of étale sheaves, and `σ` an epimorphism to `G` from the
constant sheaf on a finite free module `P`. On an étale neighbourhood of a given geometric point, a
morphism from the constant sheaf on `P` to `F` has an epimorphic composite with `p`. -/
private lemma exists_epi_comp_smallEtalePullback_map
    {F G : Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)} (p : F ⟶ G) [Epi p]
    {P : ModuleCat.{u} Λ} [Module.Free Λ P] [Module.Finite Λ P]
    (σ : (constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).obj P ⟶ G) [Epi σ]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    ∃ (U : Scheme.{u}) (f : U ⟶ X) (_ : Etale f) (t : Spec (.of Ω) ⟶ U)
      (g : (constantSheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)).obj P ⟶
        (f.smallEtalePullback (ModuleCat.{u} Λ)).obj F),
      t ≫ f = s ∧ Epi (g ≫ (f.smallEtalePullback (ModuleCat.{u} Λ)).map p) := by
  obtain ⟨R, hR, hlift⟩ := Sheaf.exists_mem_comp_smallEtalePullback_map_eq p σ
  obtain ⟨W, f, hf, t, ht⟩ := exists_comp_left_eq_of_mem_smallEtaleTopology hR s
  obtain ⟨g, hg⟩ := hlift f hf
  refine ⟨W.left, W.hom, W.prop, t, g, ?_, ?_⟩
  · -- The structure morphism of `W` is `f.left`, as `f` is a morphism to the terminal object `𝟙 X`.
    have hW : W.hom = f.left := (MorphismProperty.Over.w f).symm.trans (Category.comp_id _)
    rw [hW, ht]
  exact (congr_arg (fun φ ↦ Epi φ) hg).mpr (epi_comp _ _)

section Locus

variable [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)]

/-- The points of `X` over which `K` has a geometric stalk of Tor amplitude in `[a, b]`. -/
private def torLocus (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))
    (a b : ℤ) : Set X :=
  {x | ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (s : Spec (.of Ω) ⟶ X), s default = x ∧
    torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ s).mapDerivedCategory.obj K)}

private lemma torLocus_mem_nhds_of_etale (f : Y ⟶ X) [Etale f]
    {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} {a b : ℤ} {y : Y}
    (h : torLocus ((f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) a b ∈ 𝓝 y) :
    torLocus K a b ∈ 𝓝 (f y) := by
  refine Filter.mem_of_superset (f.isOpenMap.image_mem_nhds h) ?_
  rintro _ ⟨_, ⟨Ω, _, _, s, rfl, hs⟩, rfl⟩
  exact ⟨Ω, _, _, s ≫ f, Hom.comp_apply _ _ _,
    (torAmplitude _ a b).prop_of_iso ((f.derivedPullbackCompEtaleStalkIso Λ s).app K) hs⟩

omit [HasDerivedCategory.{w₂} (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ))] in
private lemma torLocus_subset
    {K L : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} {a b : ℤ}
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ s).mapDerivedCategory.obj K) →
        torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ s).mapDerivedCategory.obj L)) :
    torLocus K a b ⊆ torLocus L a b := by
  rintro x ⟨Ω, _, _, s, hx, hs⟩
  exact ⟨Ω, _, _, s, hx, h s hs⟩

end Locus

variable [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)]

/-- The base case of `torLocus_mem_nhds_of_isLE`: the complex has cohomology in degrees `≤ a`. -/
private lemma torLocus_mem_nhds_of_isLE_left
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
    {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} (hK : X.isLisse Λ K)
    {a₀ a b : ℤ} [K.IsGE a₀] [K.IsLE a] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X)
    (hs : torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ s).mapDerivedCategory.obj K)) :
    torLocus K a b ∈ 𝓝 (s default) := by
  -- Near `s`, the cohomology sheaves in degrees `a₀ ≤ n ≤ a` are constant.
  obtain ⟨U, f, _, t, rfl, hconst⟩ := Sheaf.exists_smallEtalePullback_iso_constantSheaf
    (Finset.Icc a₀ a) (fun n ↦ (homologyFunctor _ n).obj K) (fun n _ ↦ isLisse_iff.1 hK n) s
  let : HasDerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) := .standard _
  let F := f.smallEtalePullback (ModuleCat.{u} Λ)
  let K' := F.mapDerivedCategory.obj K
  have hs' : torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ t).mapDerivedCategory.obj K') :=
    (torAmplitude _ a b).prop_of_iso ((f.derivedPullbackCompEtaleStalkIso Λ t).app K).symm hs
  have hconst (n : ℤ) (hn : n ∈ Finset.Icc a₀ a) : ∃ M : ModuleCat.{u} Λ, Nonempty
      ((homologyFunctor _ n).obj K' ≅ (constantSheaf (smallEtaleTopology U) _).obj M) :=
    let ⟨M, _, ⟨e⟩⟩ := hconst n hn
    ⟨M, ⟨(F.mapDerivedCategoryCompHomologyFunctorIso n).app K ≪≫ e⟩⟩
  have hLE : K'.IsLE a := F.mapDerivedCategory.isLE_obj TStructure.t TStructure.t K a
  -- The stalk at `t` has no cohomology in degrees `< a`, so neither has the complex.
  have hGE : K'.IsGE a := (isGE_iff _ _).2 fun i hi ↦ by
    by_cases hi' : a₀ ≤ i
    · obtain ⟨M, ⟨e⟩⟩ := hconst i (Finset.mem_Icc.2 ⟨hi', hi.le⟩)
      have := (isGE_and_isLE_of_torAmplitude hs').1
      have hM : IsZero M := (((etaleStalk Λ t).mapDerivedCategory.obj K').isZero_of_isGE a i
        hi).of_iso (((pointSmallEtale t).sheafFiberConstantSheafIso M).symm ≪≫
          (etaleStalk Λ t).mapIso e.symm ≪≫
            ((etaleStalk Λ t).mapDerivedCategoryCompHomologyFunctorIso i).symm.app K')
      exact ((constantSheaf _ _).map_isZero hM).of_iso e
    · exact F.isZero_homologyFunctor_obj_mapDerivedCategory_obj (K.isZero_of_isGE a₀ i (by lia))
  -- So the complex is a constant sheaf in degree `a`, with the Tor amplitude of its stalk.
  suffices h : torAmplitude _ a b K' by
    rw [Hom.comp_apply]
    refine torLocus_mem_nhds_of_etale f (Filter.mem_of_superset Filter.univ_mem fun x _ ↦ ?_)
    exact ⟨_, _, _, (GeometricPoint.ofPoint x).hom, GeometricPoint.ofPoint_hom_apply _ _,
      torAmplitude_iff_forall_etaleStalk.1 h _ _⟩
  by_cases ha : a₀ ≤ a
  · obtain ⟨M, ⟨e⟩⟩ := hconst a (Finset.mem_Icc.2 ⟨ha, le_rfl⟩)
    let e₁ : K' ≅ (singleFunctor _ a).obj ((constantSheaf _ _).obj M) :=
      isoSingleFunctorHomology K' a ≪≫ (singleFunctor _ a).mapIso e
    have : Nonempty U := ⟨t default⟩
    exact (torAmplitude _ a b).prop_of_iso e₁.symm ((torAmplitude_constantSheaf_iff M a).2
      ((torAmplitude _ a b).prop_of_iso ((etaleStalk Λ t).mapDerivedCategory.mapIso e₁ ≪≫
        derivedEtaleStalkConstantSheafIso t M a) hs'))
  · refine torAmplitude_of_isZero
      ((isZero_iff_forall_isZero_homologyFunctor_obj _).2 fun i ↦ ?_) a b
    exact F.isZero_homologyFunctor_obj_mapDerivedCategory_obj ((lt_or_ge i a₀).elim
      (K.isZero_of_isGE a₀ i ·) fun h ↦ K.isZero_of_isLE a i (by lia))

omit [HasDerivedCategory.{w₃} (ModuleCat.{u} Λ)] in
/-- Let `K` be a complex with cohomology in degrees `≤ c` whose cohomology sheaf in degree `c` is
the constant sheaf on a finitely generated module. On an étale neighbourhood of a given geometric
point, there is a morphism to `K` from the constant sheaf on a finite free module, placed in degree
`c`, whose cone has cohomology in degrees `≤ c - 1`. -/
private lemma exists_distTriang_smallEtalePullback
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) (c : ℤ) [K.IsLE c]
    (M : ModuleCat.{u} Λ) [Module.Finite Λ M]
    (e : (homologyFunctor _ c).obj K ≅ (constantSheaf (smallEtaleTopology X) _).obj M)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    ∃ (U : Scheme.{u}) (f : U ⟶ X) (_ : Etale f) (t : Spec (.of Ω) ⟶ U)
      (_ : HasDerivedCategory.{u + 1} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))) (n : ℕ),
      t ≫ f = s ∧
        ∃ T ∈ distTriang (DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))),
          Nonempty (T.obj₁ ≅ (singleFunctor _ c).obj
            ((constantSheaf (smallEtaleTopology U) _).obj (.of Λ (Fin n → Λ)))) ∧
          Nonempty (T.obj₂ ≅ (f.smallEtalePullback (ModuleCat.{u} Λ)).mapDerivedCategory.obj K) ∧
          T.obj₃.IsLE (c - 1) := by
  obtain ⟨L, _, ⟨eL⟩⟩ := K.exists_iso_Q_obj_of_isLE c
  have : IsIso (L.homologyι c) := L.isIso_homologyι c (c + 1) (by simp)
    ((L.isZero_of_isStrictlyLE c (c + 1) (by lia)).eq_of_tgt _ _)
  let e' : L.opcycles c ≅ (constantSheaf (smallEtaleTopology X) _).obj M :=
    (asIso (L.homologyι c)).symm ≪≫ ((homologyFunctorFactors _ c).app L).symm ≪≫
      (homologyFunctor _ c).mapIso eL.symm ≪≫ e
  -- Lift a surjection from a finite free constant sheaf onto the cohomology sheaf to the complex.
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  let P := ModuleCat.of Λ (Fin n → Λ)
  have : Epi (ModuleCat.ofHom (X := P) π) := (ModuleCat.epi_iff_surjective _).2 hπ
  have : (constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).IsLeftAdjoint :=
    (constantSheafAdj _ _ (Etale.mkIdTerminal X)).isLeftAdjoint
  let q := (constantSheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)).map
    (ModuleCat.ofHom (X := P) π) ≫ e'.inv
  have : Epi q := epi_comp _ _
  obtain ⟨U, f, hf, t, g, ht, hg⟩ := exists_epi_comp_smallEtalePullback_map (L.pOpcycles c) q s
  let : HasDerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) := .standard _
  let F := f.smallEtalePullback (ModuleCat.{u} Λ)
  let L' : CochainComplex _ ℤ := (F.mapHomologicalComplex (.up ℤ)).obj L
  have : Epi (g ≫ L'.pOpcycles c) := by
    have h : L'.pOpcycles c ≫ ((L.sc c).mapOpcyclesIso F).hom = F.map (L.pOpcycles c) :=
      ((L.sc c).rightHomologyData.map F).pOpcycles_comp_opcyclesIso_hom
    rw [← h, ← Category.assoc] at hg
    exact (epi_comp_iff_of_isIso _ _).1 hg
  have : L'.IsStrictlyLE c := inferInstance
  obtain ⟨T, hT, h₁, ⟨e₂⟩, h₃⟩ := exists_distTriang_of_epi_comp_pOpcycles L' c g
  exact ⟨U, f, hf, t, inferInstance, n, ht, T, hT, h₁, ⟨e₂ ≪≫
    (F.mapDerivedCategoryFactors.app L).symm ≪≫ F.mapDerivedCategory.mapIso eL.symm⟩, h₃⟩

/-- The stalks of the constant sheaf on a finite free module placed in degree `c` have Tor amplitude
in every interval containing `c`. -/
private lemma torAmplitude_etaleStalk_of_iso
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
    {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} {P : ModuleCat.{u} Λ}
    [Module.Flat Λ P] {a b c : ℤ} (ha : a ≤ c) (hb : c ≤ b)
    (e : K ≅ (singleFunctor _ c).obj ((constantSheaf (smallEtaleTopology X) _).obj P))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ s).mapDerivedCategory.obj K) :=
  have := (Module.Flat.iff_preservesFiniteLimits_tensorLeft P).1 inferInstance
  (torAmplitude _ _ _).prop_of_iso ((etaleStalk Λ s).mapDerivedCategory.mapIso e ≪≫
    derivedEtaleStalkConstantSheafIso s P c).symm
      (torAmplitude_mono ha hb _ (torAmplitude_singleFunctor_obj_of_flat P c))

/-- The inductive step of `torLocus_mem_nhds_of_isLE`, when the top cohomology sheaf is constant: if
the claim holds for complexes with cohomology in degrees `≤ c - 1`, it holds for `K`. -/
private lemma torLocus_mem_nhds_of_iso_constantSheaf [IsNoetherianRing Λ]
    [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
    {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} {a b c : ℤ}
    (ha : a < c) (hb : c ≤ b)
    (ih : ∀ {U : Scheme.{u}}
      [HasDerivedCategory.{u + 1} (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))]
      {L : DerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ))} (_ : U.isLisse Λ L)
      (_ : TStructure.t.bounded L) (_ : L.IsLE (c - 1)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (t : Spec (.of Ω) ⟶ U)
      (_ : torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ t).mapDerivedCategory.obj L)),
      torLocus L a b ∈ 𝓝 (t default))
    (hK : X.isLisse Λ K) (hKb : TStructure.t.bounded K) [K.IsLE c] (M : ModuleCat.{u} Λ)
    [Module.Finite Λ M]
    (e : (homologyFunctor _ c).obj K ≅ (constantSheaf (smallEtaleTopology X) _).obj M)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (hs : torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ s).mapDerivedCategory.obj K)) :
    torLocus K a b ∈ 𝓝 (s default) := by
  obtain ⟨U, f, _, t, _, n, rfl, T, hT, ⟨e₁⟩, ⟨e₂⟩, h₃⟩ :=
    exists_distTriang_smallEtalePullback K c M e s
  have hT' {Ω : Type u} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ U) :=
    (etaleStalk Λ t).mapDerivedCategory.map_distinguished T hT
  -- The cone of the morphism satisfies the hypotheses of the claim.
  have hT₁ : U.isLisse Λ T.obj₁ := (U.isLisse Λ).prop_of_iso e₁.symm
    ((isLisse_singleFunctor_obj_iff _ c).2 (Sheaf.isFiniteLisse_constantSheaf _))
  have hT₁b : TStructure.t.bounded T.obj₁ := TStructure.t.bounded.prop_of_iso e₁.symm
    ⟨⟨c, inferInstance⟩, ⟨c, inferInstance⟩⟩
  have hT₃ := (U.isLisse Λ).ext_of_isTriangulatedClosed₃ T hT hT₁
    ((U.isLisse Λ).prop_of_iso e₂.symm (isLisse_smallEtalePullback f hK))
  have hT₃b := TStructure.t.bounded.ext_of_isTriangulatedClosed₃ T hT hT₁b
    (TStructure.t.bounded.prop_of_iso e₂.symm (Functor.bounded_mapDerivedCategory _ K hKb))
  have hs₂ : torAmplitude (ModuleCat.{u} Λ) a b
      ((etaleStalk Λ t).mapDerivedCategory.obj T.obj₂) :=
    (torAmplitude _ a b).prop_of_iso (((f.derivedPullbackCompEtaleStalkIso Λ t).app K).symm ≪≫
      ((etaleStalk Λ t).mapDerivedCategory.mapIso e₂).symm) hs
  rw [Hom.comp_apply]
  -- Where the stalk of the cone has Tor amplitude in `[a, b]`, so has that of `K`.
  refine torLocus_mem_nhds_of_etale f (Filter.mem_of_superset (ih hT₃ hT₃b h₃ t
    (torAmplitude_obj₃_of_distTriang (hT' t)
      (torAmplitude_etaleStalk_of_iso (by lia) (by lia) e₁ t) hs₂)) (torLocus_subset fun t h ↦ ?_))
  exact (torAmplitude _ a b).prop_of_iso ((etaleStalk Λ t).mapDerivedCategory.mapIso e₂)
    (torAmplitude_obj₂_of_distTriang (hT' t)
      (torAmplitude_etaleStalk_of_iso ha.le hb e₁ t) h)

/-- Let `Λ` be Noetherian, and `K` a bounded lisse complex with cohomology in degrees `≤ a + m`,
where `a + m ≤ b`. If the stalk of `K` at a geometric point `s` has Tor amplitude in `[a, b]`, then
the points of `X` with a geometric stalk of Tor amplitude in `[a, b]` form a neighbourhood of the
image of `s`. -/
private theorem torLocus_mem_nhds_of_isLE [IsNoetherianRing Λ] {a b : ℤ} (m : ℕ) (hb : a + m ≤ b) :
    ∀ {X : Scheme.{u}}
      [HasDerivedCategory.{u + 1} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
      {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))} (_ : X.isLisse Λ K)
      (_ : TStructure.t.bounded K) (_ : K.IsLE (a + m)) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ X)
      (_ : torAmplitude (ModuleCat.{u} Λ) a b ((etaleStalk Λ s).mapDerivedCategory.obj K)),
      torLocus K a b ∈ 𝓝 (s default) := by
  induction m with
  | zero =>
    intro X _ K hK hKb hLE Ω _ _ s hs
    obtain ⟨⟨a₀, h₀⟩, -⟩ := hKb
    have : K.IsGE a₀ := h₀
    have : K.IsLE a := by simpa using hLE
    exact torLocus_mem_nhds_of_isLE_left hK (a₀ := a₀) s hs
  | succ m ih =>
    intro X _ K hK hKb hLE Ω _ _ s hs
    -- Pass to an étale neighbourhood on which the top cohomology sheaf is constant.
    obtain ⟨U, f, _, t, rfl, h⟩ := Sheaf.exists_smallEtalePullback_iso_constantSheaf
      {a + ↑(m + 1)} (fun n ↦ (homologyFunctor _ n).obj K) (fun n _ ↦ isLisse_iff.1 hK n) s
    obtain ⟨M, _, ⟨e⟩⟩ := h _ (Finset.mem_singleton_self _)
    let : HasDerivedCategory (Sheaf (smallEtaleTopology U) (ModuleCat.{u} Λ)) := .standard _
    let F := f.smallEtalePullback (ModuleCat.{u} Λ)
    have : (F.mapDerivedCategory.obj K).IsLE (a + ↑(m + 1)) :=
      F.mapDerivedCategory.isLE_obj TStructure.t TStructure.t K _
    rw [Hom.comp_apply]
    refine torLocus_mem_nhds_of_etale f (torLocus_mem_nhds_of_iso_constantSheaf (by lia) hb
      (fun hL hLb hLE ↦ ih (by lia) hL hLb (by convert hLE using 1; lia))
      (isLisse_smallEtalePullback f hK) (Functor.bounded_mapDerivedCategory _ K hKb) M
      ((F.mapDerivedCategoryCompHomologyFunctorIso _).app K ≪≫ e) t ?_)
    exact (torAmplitude _ a b).prop_of_iso ((f.derivedPullbackCompEtaleStalkIso Λ t).app K).symm hs

variable [HasDerivedCategory.{w₁} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]
  {K : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))}

/-- A bounded lisse complex with a geometric stalk of finite Tor amplitude has geometric stalks of
uniformly bounded Tor amplitude over a neighbourhood. The étale morphism `f`, which can be the
identity, allows for a change of the universe of the localization. -/
private lemma exists_torLocus_mem_nhds [IsNoetherianRing Λ] (f : Y ⟶ X) [Etale f]
    (hK : X.isLisse Λ K) (hb : TStructure.t.bounded K) {a b : ℤ} {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Y)
    (hs : torAmplitude (ModuleCat.{u} Λ) a b
      ((etaleStalk Λ (t ≫ f)).mapDerivedCategory.obj K)) :
    ∃ b', torLocus K a b' ∈ 𝓝 ((t ≫ f) default) := by
  obtain ⟨c, hc⟩ := hb.2
  have : K.IsLE c := hc
  let : HasDerivedCategory (Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) := .standard _
  let F := f.smallEtalePullback (ModuleCat.{u} Λ)
  have : (F.mapDerivedCategory.obj K).IsLE c :=
    F.mapDerivedCategory.isLE_obj TStructure.t TStructure.t K c
  refine ⟨max b (a + (c - a).toNat), ?_⟩
  rw [Hom.comp_apply]
  exact torLocus_mem_nhds_of_etale f (torLocus_mem_nhds_of_isLE (Λ := Λ) (c - a).toNat
    (le_max_right b _) (isLisse_smallEtalePullback f hK)
    (Functor.bounded_mapDerivedCategory F K hb)
    (TStructure.t.isLE_of_le _ c _ (by lia)) t
    (torAmplitude_mono le_rfl (le_max_left _ _) _ ((torAmplitude _ a b).prop_of_iso
      ((f.derivedPullbackCompEtaleStalkIso Λ t).app K).symm hs)))

section Family

variable {ι : Type*} {Ω : ι → Type u} [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
  (s : ∀ i, Spec (.of (Ω i)) ⟶ X) (hs : ⋃ i, Set.range (s i) = .univ)

include hs

/-- **Finite Tor amplitude of a bounded lisse complex is tested on the stalks at a covering
family**: on a quasi-compact scheme and over a Noetherian ring, a bounded lisse complex has finite
Tor amplitude if and only if its stalks at a family of geometric points whose images cover `X` do.
The intervals for the stalks need not be uniform. -/
theorem finiteTorAmplitude_iff_forall_etaleStalk_of_isLisse_of_iUnion_eq_univ
    [CompactSpace X] [IsNoetherianRing Λ] (hK : X.isLisse Λ K) (hb : TStructure.t.bounded K) :
    finiteTorAmplitude _ K ↔ ∀ i,
      finiteTorAmplitude (ModuleCat.{u} Λ) ((etaleStalk Λ (s i)).mapDerivedCategory.obj K) := by
  refine ⟨fun h i ↦ finiteTorAmplitude_etaleStalk h (s i), fun h ↦ ?_⟩
  have hloc (x : X) : ∃ a b, torLocus K a b ∈ 𝓝 x := by
    obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 (hs ▸ Set.mem_univ x)
    obtain rfl : y = default := Subsingleton.elim _ _
    obtain ⟨a, b, hi⟩ := finiteTorAmplitude_iff.1 (h i)
    obtain ⟨b', h'⟩ := exists_torLocus_mem_nhds (𝟙 X) hK hb (s i) (by simpa using hi)
    exact ⟨a, b', by rwa [Category.comp_id] at h'⟩
  choose a b hab using hloc
  obtain ⟨S, hS⟩ := CompactSpace.elim_nhds_subcover _ hab
  obtain ⟨a', ha⟩ := (S.finite_toSet.image a).bddBelow
  obtain ⟨b', hb'⟩ := (S.finite_toSet.image b).bddAbove
  have hx (x : X) : x ∈ torLocus K a' b' := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hS.ge (Set.mem_univ x))
    obtain ⟨Ω, _, _, s, hs, h⟩ := hxy
    exact ⟨Ω, _, _, s, hs, torAmplitude_mono (ha ⟨y, hy, rfl⟩) (hb' ⟨y, hy, rfl⟩) _ h⟩
  choose Ω _ _ s hs h using hx
  exact finiteTorAmplitude_iff.2 ⟨a', b',
    (torAmplitude_iff_forall_etaleStalk_of_iUnion_range_eq_univ s
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, default, hs x⟩)).2 h⟩

/-- On a quasi-compact scheme and over a Noetherian ring, a bounded lisse complex is in
`Dᵇ_ctf(X, Λ)` if and only if its stalks at a family of geometric points whose images cover `X` have
finite Tor amplitude. -/
theorem boundedConstructibleFiniteTor_iff_forall_etaleStalk_of_isLisse_of_iUnion_eq_univ
    [CompactSpace X] [IsNoetherianRing Λ] (hK : X.isLisse Λ K) (hb : TStructure.t.bounded K) :
    X.boundedConstructibleFiniteTor Λ K ↔ ∀ i,
      finiteTorAmplitude (ModuleCat.{u} Λ) ((etaleStalk Λ (s i)).mapDerivedCategory.obj K) :=
  (boundedConstructibleFiniteTor_iff.trans
    (and_iff_right (boundedConstructible_of_isLisse hK hb))).trans
      (finiteTorAmplitude_iff_forall_etaleStalk_of_isLisse_of_iUnion_eq_univ s hs hK hb)

/-- **Lisse complexes with perfect stalks.** On a quasi-compact scheme and over a Noetherian ring, a
bounded lisse complex whose stalks at a family of geometric points whose images cover `X` are
perfect complexes is in `Dᵇ_ctf(X, Λ)`. -/
theorem boundedConstructibleFiniteTor_of_isLisse_of_isPerfect
    [CompactSpace X] [IsNoetherianRing Λ] (hK : X.isLisse Λ K) (hb : TStructure.t.bounded K)
    (h : ∀ i, TauCeti.DerivedDeRham.IsPerfect Λ ((etaleStalk Λ (s i)).mapDerivedCategory.obj K)) :
    X.boundedConstructibleFiniteTor Λ K :=
  (boundedConstructibleFiniteTor_iff_forall_etaleStalk_of_isLisse_of_iUnion_eq_univ s hs hK
    hb).2 fun i ↦ (h i).finiteTorAmplitude

end Family

/-- **Finite Tor amplitude of a bounded lisse complex is tested on stalks**: on a quasi-compact
scheme and over a Noetherian ring, a bounded lisse complex has finite Tor amplitude if and only if
all its geometric stalks do. The intervals for the stalks need not be uniform. -/
theorem finiteTorAmplitude_iff_forall_etaleStalk_of_isLisse [CompactSpace X] [IsNoetherianRing Λ]
    (hK : X.isLisse Λ K) (hb : TStructure.t.bounded K) :
    finiteTorAmplitude _ K ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      finiteTorAmplitude (ModuleCat.{u} Λ) ((etaleStalk Λ s).mapDerivedCategory.obj K) :=
  ⟨fun h _ _ _ s ↦ finiteTorAmplitude_etaleStalk h s, fun h ↦
    (finiteTorAmplitude_iff_forall_etaleStalk_of_isLisse_of_iUnion_eq_univ
      (fun x ↦ (GeometricPoint.ofPoint x).hom)
      (Set.eq_univ_of_forall fun x ↦
        Set.mem_iUnion.2 ⟨x, default, GeometricPoint.ofPoint_hom_apply x _⟩) hK hb).2
          fun _ ↦ h _ _⟩

/-- On a quasi-compact scheme and over a Noetherian ring, a bounded lisse complex is in
`Dᵇ_ctf(X, Λ)` if and only if all its geometric stalks have finite Tor amplitude. -/
theorem boundedConstructibleFiniteTor_iff_forall_etaleStalk_of_isLisse [CompactSpace X]
    [IsNoetherianRing Λ] (hK : X.isLisse Λ K) (hb : TStructure.t.bounded K) :
    X.boundedConstructibleFiniteTor Λ K ↔
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
        finiteTorAmplitude (ModuleCat.{u} Λ) ((etaleStalk Λ s).mapDerivedCategory.obj K) :=
  (boundedConstructibleFiniteTor_iff.trans
    (and_iff_right (boundedConstructible_of_isLisse hK hb))).trans
      (finiteTorAmplitude_iff_forall_etaleStalk_of_isLisse hK hb)

end AlgebraicGeometry.Scheme
