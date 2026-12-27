/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import TauCeti.AlgebraicGeometry.Limits.Affine.OpensDiagram
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Descent
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Finite locally free sheaves on a limit come from a finite stage

Let `D : I ⥤ Scheme` be a cofiltered diagram with affine transition morphisms and limit cone `c`,
and let `D.obj i` be a quasi-compact stage. A finitely presented module on `D.obj i` whose pullback
to the limit is finite locally free becomes finite locally free on a stage over `i`, and a finite
locally free sheaf on `D.obj i` whose pullback to the limit has constant rank `n` gets constant rank
`n` on a stage over `i`. Together with the descent of finitely presented modules
(`CategoryTheory.Limits.IsLimit.exists_pullback_obj_iso_of_isFinitePresentation`), every finite
locally free sheaf on the limit is the pullback of one on a stage, of the same rank if the rank is
constant, when `D.obj i` is moreover quasi-separated. Morphisms between such sheaves and their
equalities are descended for quasi-coherent modules in
`TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Descent`.

Local freeness is not detected on the stage `i` itself: over `k[ε]/(ε²)` the module `k` is not free,
but it becomes free on pullback to `Spec k`. So the proof does not use the free locus on `D.obj i`.
It takes a finite affine open cover of a stage over whose preimages in the limit the pullback is
free, and descends the trivializations. This cover exists when the stages are quasi-separated; the
general case reduces to the preimages of the affine opens of `D.obj i`, since the statement is
local.

## Main results

All are in the namespace `CategoryTheory.Limits.IsLimit`.

* `exists_isFiniteLocallyFree_pullback`: a finitely presented module which is finite locally free on
  the limit is so at a stage.
* `exists_forall_rank_pullback_eq`: a finite locally free sheaf which has constant rank `n` on the
  limit has constant rank `n` at a stage.
* `exists_pullback_obj_iso_of_finiteLocallyFree`: finite locally free sheaves come from a stage.
* `exists_pullback_obj_iso_of_forall_rank_eq`: the same in constant rank `n`.

## References

* The Stacks Project, Lemma 32.10.2, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR), and
  Lemma 32.10.3, [Tag 0B8W](https://stacks.math.columbia.edu/tag/0B8W).
* A. Grothendieck, *EGA IV₃*, Proposition 8.5.5.
-/

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

namespace CategoryTheory.Limits.IsLimit

open TauCeti.AlgebraicGeometry

universe u

local notation "PB" => Scheme.Modules.pullback

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D} (hc : IsLimit c)

include hc in
/-- The chart step of `exists_isFiniteLocallyFree_pullback`: a finitely presented module on a stage
which is finite free over the preimage in the limit of a quasi-compact open `V` is finite locally
free over the preimage of `V` in a later stage. -/
private theorem exists_isFiniteLocallyFree_restrict {i : I} [QuasiSeparatedSpace (D.obj i)]
    (M : (D.obj i).Modules) [M.IsFinitePresentation] {V : (D.obj i).Opens}
    (hV : IsCompact (V : Set (D.obj i))) {J : Type u} [Finite J]
    (e : (PB ((c.π.app i ⁻¹ᵁ V).ι ≫ c.π.app i)).obj M ≅ SheafOfModules.free J) :
    ∃ (j : I) (f : j ⟶ i),
      Scheme.Modules.isFiniteLocallyFree _ ((PB ((D.map f ⁻¹ᵁ V).ι ≫ D.map f)).obj M) := by
  -- Descend the isomorphism over the restricted diagram `opensDiagram D i V`, from its stage `t`.
  let t : Over i := Over.mk (𝟙 i)
  have : CompactSpace ((opensDiagram D i V).obj t) :=
    isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ V.isOpen hV)
  have : QuasiSeparatedSpace (D.obj t.left) := ‹_›
  have : QuasiSeparatedSpace ((opensDiagram D i V).obj t) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (D.map t.hom ⁻¹ᵁ V).isOpen).mp
      (.of_quasiSeparatedSpace _)
  let p : (opensDiagram D i V).obj t ⟶ D.obj i := (D.map t.hom ⁻¹ᵁ V).ι ≫ D.map t.hom
  let M₀ := (PB p).obj M
  let F₀ : ((opensDiagram D i V).obj t).Modules := SheafOfModules.free J
  obtain ⟨j, f, ⟨φ⟩⟩ :=
    (isLimitOpensCone D c hc i V).exists_nonempty_pullback_iso_of_isFinitePresentation
      (M := M₀) (N := F₀) ((Scheme.Modules.pullbackComp _ p).app M ≪≫
      (Scheme.Modules.pullbackCongr (opensCone_π_app_ι_map V t)).app M ≪≫ e ≪≫
      (SheafOfModules.pullbackObjFreeIso
        ((opensCone D c i V).π.app t).toRingCatSheafHom J).symm)
  refine ⟨j.left, j.hom, ?_⟩
  rw [← opensDiagram_map_ι_map V f]
  exact (Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff M _ _).2
    ((Scheme.Modules.isFiniteLocallyFree _).prop_of_iso φ.symm
      (Scheme.Modules.isFiniteLocallyFree_pullback _
        (Scheme.Modules.isFiniteLocallyFree_free _ J)))

include hc in
/-- Every finite locally free sheaf on the limit is finite free on the preimages of the members of a
finite affine open cover of some stage. -/
private theorem exists_isOpenCover_trivialization [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] {E : c.pt.Modules}
    (hE : Scheme.Modules.isFiniteLocallyFree c.pt E) :
    ∃ (i : I) (s : Type u) (_ : Finite s) (V : s → (D.obj i).Opens), IsOpenCover V ∧
      (∀ a, IsAffineOpen (V a)) ∧ ∀ a, ∃ (J : Type u) (_ : Finite J),
        Nonempty ((PB (c.π.app i ⁻¹ᵁ V a).ι).obj E ≅ SheafOfModules.free J) := by
  let T := {U : c.pt.Opens // IsAffineOpen U ∧ ∃ (J : Type u) (_ : Finite J),
    Nonempty ((PB U.ι).obj E ≅ SheafOfModules.free J)}
  have hT : IsOpenCover fun U : T ↦ U.val := by
    refine IsOpenCover.mk (top_unique fun x _ ↦ ?_)
    obtain ⟨U, hxU, J, hJ, ⟨e⟩⟩ := E.isFiniteLocallyFree_iff_forall_exists_iso_free.mp hE x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ :=
      c.pt.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    refine Opens.mem_iSup.mpr ⟨⟨W, hW, J, hJ, ⟨?_⟩⟩, hxW⟩
    exact (Scheme.Modules.pullbackCongr (c.pt.homOfLE_ι hWU).symm).app E ≪≫
      ((Scheme.Modules.pullbackComp _ _).app E).symm ≪≫
      (PB (c.pt.homOfLE hWU)).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app E).symm ≪≫ e) ≪≫
      SheafOfModules.pullbackObjFreeIso (c.pt.homOfLE hWU).toRingCatSheafHom J
  obtain ⟨i, s, V, hV, hVT⟩ :=
    Scheme.exists_isOpenCover_and_isAffine D c hc (fun U : T ↦ U.val) hT fun U ↦ U.property.1
  exact ⟨i, s, inferInstance, V, hV, fun a ↦ (hVT a).1, fun a ↦ (hVT a).2 ▸ a.val.property.2⟩

/-- Finite local freeness of the pullback of `M` is stable under further pullback. -/
private lemma isFiniteLocallyFree_pullback_comp {X Z W : Scheme.{u}} (M : X.Modules) (h : W ⟶ Z)
    (g : Z ⟶ X) (hg : Scheme.Modules.isFiniteLocallyFree Z ((PB g).obj M)) :
    Scheme.Modules.isFiniteLocallyFree W ((PB (h ≫ g)).obj M) :=
  (Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff _ _ _).2
    (Scheme.Modules.isFiniteLocallyFree_pullback _ hg)

/-- Finite local freeness of the pullback of `M` is local on the source. -/
private lemma isFiniteLocallyFree_pullback_of_forall_exists {X Z : Scheme.{u}} (M : X.Modules)
    (g : Z ⟶ X) (h : ∀ z, ∃ U : Z.Opens, z ∈ U ∧
      Scheme.Modules.isFiniteLocallyFree _ ((PB (U.ι ≫ g)).obj M)) :
    Scheme.Modules.isFiniteLocallyFree Z ((PB g).obj M) :=
  Scheme.Modules.isFiniteLocallyFree_of_forall_exists_open _ fun z ↦
    have ⟨U, hzU, hU⟩ := h z
    ⟨U, hzU, (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback _).app _).symm
      ((Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff _ _ _).1 hU)⟩

include hc in
/-- The quasi-separated case of `exists_isFiniteLocallyFree_pullback`, in which finite affine open
covers of the limit come from a stage. The module lives on a scheme `X` below the stage, which is
the form in which the theorem is applied to diagrams of open subschemes. -/
private theorem exists_isFiniteLocallyFree_pullback_of_quasiSeparatedSpace {i : I}
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)] {X : Scheme.{u}} (p : D.obj i ⟶ X)
    (N : X.Modules) [N.IsFinitePresentation]
    (hN : Scheme.Modules.isFiniteLocallyFree c.pt ((PB (c.π.app i ≫ p)).obj N)) :
    ∃ (j : I) (f : j ⟶ i),
      Scheme.Modules.isFiniteLocallyFree (D.obj j) ((PB (D.map f ≫ p)).obj N) := by
  simp only [Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff] at hN ⊢
  let M := (PB p).obj N
  -- Restrict to the stages over `i`, which are quasi-compact and quasi-separated as `D.obj i` is.
  let hc' := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  have (k : Over i) : CompactSpace ((Over.forget i ⋙ D).obj k) :=
    QuasiCompact.compactSpace_of_compactSpace (D.map k.hom)
  have hqs (k : Over i) : QuasiSeparatedSpace ((Over.forget i ⋙ D).obj k) :=
    quasiSeparatedSpace_of_quasiSeparated (D.map k.hom)
  have {k l : Over i} (f : k ⟶ l) : IsAffineHom ((Over.forget i ⋙ D).map f) :=
    inferInstanceAs (IsAffineHom (D.map f.left))
  obtain ⟨k, s, _, V, hV, hVaff, hfree⟩ := hc'.exists_isOpenCover_trivialization hN
  have : QuasiSeparatedSpace (D.obj k.left) := hqs k
  -- Over each member of the cover, `M` becomes finite locally free at a later stage.
  obtain ⟨j, f, hf⟩ := exists_map_of_isOpenCover (fun _ g ↦ Scheme.Modules.isFiniteLocallyFree _
    ((PB g).obj ((PB (D.map k.hom)).obj M))) (fun _ _ ↦ isFiniteLocallyFree_pullback_comp _)
    (fun _ ↦ isFiniteLocallyFree_pullback_of_forall_exists _) hV fun a ↦ by
      obtain ⟨J, _, ⟨e⟩⟩ := hfree a
      refine hc.exists_isFiniteLocallyFree_restrict _ (hVaff a).isCompact (J := J) ?_
      exact ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
        (PB (c.π.app k.left ⁻¹ᵁ V a).ι).mapIso ((Scheme.Modules.pullbackComp _ _).app M ≪≫
          (Scheme.Modules.pullbackCongr (c.w k.hom)).app M) ≪≫ e
  refine ⟨j, f ≫ k.hom, ?_⟩
  rwa [D.map_comp, Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff]

include hc in
/-- **Local freeness descends to a finite stage of a limit.** For a cofiltered diagram `D` of
schemes with affine transition morphisms and a limit cone `c`, let `M` be a finitely presented
module on a quasi-compact stage `D.obj i`. If the pullback of `M` to the limit is finite locally
free, then so is its pullback along `D.map f` for some `f : j ⟶ i`. -/
theorem exists_isFiniteLocallyFree_pullback {i : I} [CompactSpace (D.obj i)]
    (M : (D.obj i).Modules) [M.IsFinitePresentation]
    (hM : Scheme.Modules.isFiniteLocallyFree c.pt ((PB (c.π.app i)).obj M)) :
    ∃ (j : I) (f : j ⟶ i), Scheme.Modules.isFiniteLocallyFree (D.obj j) ((PB (D.map f)).obj M) := by
  -- Finite local freeness is local, so it is enough to treat the preimages of an affine open.
  refine exists_map_of_forall_isAffineOpen
    (fun _ g ↦ Scheme.Modules.isFiniteLocallyFree _ ((PB g).obj M))
    (fun _ _ ↦ isFiniteLocallyFree_pullback_comp M)
    (fun _ ↦ isFiniteLocallyFree_pullback_of_forall_exists M) hM fun V hV hπ ↦ ?_
  have : IsAffine ((opensDiagram D i V).obj (Over.mk (𝟙 i))) := hV.preimage (D.map (𝟙 i))
  exact (isLimitOpensCone D c hc i V).exists_isFiniteLocallyFree_pullback_of_quasiSeparatedSpace
    _ M hπ

include hc in
/-- **Constancy of the rank descends to a finite stage of a limit.** For a cofiltered diagram `D` of
schemes with affine transition morphisms and a limit cone `c`, a finite locally free sheaf on a
quasi-compact stage `D.obj i` whose pullback to the limit has rank `n` everywhere has a pullback of
rank `n` everywhere along `D.map f` for some `f : j ⟶ i`. -/
theorem exists_forall_rank_pullback_eq {i : I} [CompactSpace (D.obj i)]
    (E : FiniteLocallyFreeSheaf (D.obj i)) {n : ℕ}
    (hE : ∀ x, ((FiniteLocallyFreeSheaf.pullback (c.π.app i)).obj E).rank x = n) :
    ∃ (j : I) (f : j ⟶ i), ∀ x, ((FiniteLocallyFreeSheaf.pullback (D.map f)).obj E).rank x = n := by
  simp only [FiniteLocallyFreeSheaf.rank_pullback_apply] at hE ⊢
  obtain ⟨j, f, hf⟩ := hc.exists_forall_mem_map_preimage (fun _ : Unit ↦ 𝟙 i)
    (fun _ ↦ (E.rankLocus n).toOpens)
    (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨⟨⟩, E.mem_rankLocus.mpr (hE x)⟩)
  refine ⟨j, f, fun x ↦ ?_⟩
  obtain ⟨-, g, rfl, hx⟩ := hf x
  rw [Category.comp_id]
  exact E.mem_rankLocus.mp hx

include hc in
/-- **Finite locally free sheaves on a limit come from a stage.** For a cofiltered diagram `D` of
schemes with affine transition morphisms, a limit cone `c` and a quasi-compact quasi-separated stage
`D.obj i`, every finite locally free sheaf on the limit is isomorphic to the pullback of a finite
locally free sheaf on a stage `D.obj j` over `D.obj i`. -/
@[stacks 0B8W "(1)"]
theorem exists_pullback_obj_iso_of_finiteLocallyFree (i : I) [CompactSpace (D.obj i)]
    [QuasiSeparatedSpace (D.obj i)] (E : FiniteLocallyFreeSheaf c.pt) :
    ∃ (j : I) (_ : j ⟶ i) (M : FiniteLocallyFreeSheaf (D.obj j)),
      Nonempty ((FiniteLocallyFreeSheaf.pullback (c.π.app j)).obj M ≅ E) := by
  obtain ⟨j, f, M, _, ⟨e⟩⟩ := hc.exists_pullback_obj_iso_of_isFinitePresentation i E.obj
  have : CompactSpace (D.obj j) := QuasiCompact.compactSpace_of_compactSpace (D.map f)
  obtain ⟨k, g, hg⟩ := hc.exists_isFiniteLocallyFree_pullback M
    ((Scheme.Modules.isFiniteLocallyFree c.pt).prop_of_iso e.symm E.property)
  exact ⟨k, g ≫ f, ⟨_, hg⟩, ⟨ObjectProperty.isoMk _
    ((FiniteLocallyFreeSheaf.pullbackCompιIso _).app _ ≪≫ (Scheme.Modules.pullbackComp _ _).app M ≪≫
      (Scheme.Modules.pullbackCongr (c.w g)).app M ≪≫ e)⟩⟩

include hc in
/-- **Vector bundles of rank `n` on a limit come from a stage.** In the situation of
`exists_pullback_obj_iso_of_finiteLocallyFree`, a finite locally free sheaf on the limit of rank `n`
everywhere is the pullback of a finite locally free sheaf of rank `n` everywhere on a stage. -/
theorem exists_pullback_obj_iso_of_forall_rank_eq (i : I) [CompactSpace (D.obj i)]
    [QuasiSeparatedSpace (D.obj i)] {n : ℕ} (E : FiniteLocallyFreeSheaf c.pt)
    (hE : ∀ x, E.rank x = n) :
    ∃ (j : I) (_ : j ⟶ i) (M : FiniteLocallyFreeSheaf (D.obj j)), (∀ x, M.rank x = n) ∧
      Nonempty ((FiniteLocallyFreeSheaf.pullback (c.π.app j)).obj M ≅ E) := by
  obtain ⟨j, f, M, ⟨e⟩⟩ := hc.exists_pullback_obj_iso_of_finiteLocallyFree i E
  have : CompactSpace (D.obj j) := QuasiCompact.compactSpace_of_compactSpace (D.map f)
  obtain ⟨k, g, hg⟩ := hc.exists_forall_rank_pullback_eq M (n := n) fun x ↦ by
    rw [FiniteLocallyFreeSheaf.rank_eq_of_iso ((ObjectProperty.ι _).mapIso e), hE]
  exact ⟨k, g ≫ f, _, hg, ⟨(FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (c.w g)).app M ≪≫ e⟩⟩

end CategoryTheory.Limits.IsLimit
