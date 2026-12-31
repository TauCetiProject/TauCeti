/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Hom.OnCover
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
import TauCeti.AlgebraicGeometry.Limits.Affine.OpensDiagram
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.FinitePresentation
import TauCeti.CategoryTheory.Functor.Basic

/-!
# Finitely presented modules on a limit come from a finite stage

Let `D : I ⥤ Scheme` be a cofiltered diagram with affine transition morphisms and limit cone `c`,
and let `D.obj i` be a quasi-compact quasi-separated stage. This file shows that finitely presented
modules on the limit, the morphisms between them, and the equalities and isomorphisms among these
all come from a stage `D.obj j` with a morphism `j ⟶ i`. For two morphisms to agree at a stage, and
for a given morphism to become an isomorphism at a stage, it is enough that `D.obj i` is
quasi-compact.

Morphisms and their equalities are descended over a fixed base in
`TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Limit.Hom.OnCover`; here they are applied to
the stages over `D.obj i`, which are affine over it. For the modules themselves no cover or gluing
is needed. The projection `c.pt ⟶ D.obj i` is affine, so a finitely presented module `E` on the
limit is the cokernel of a morphism between the pullbacks of two finitely presented modules on
`D.obj i`
(`AlgebraicGeometry.Scheme.Modules.exists_isFinitePresentation_epi_pullback`, applied to `E` and to
the kernel of the resulting epimorphism). That morphism descends to a stage, and since pullback is
right exact, `E` is the pullback of its cokernel there.

## Main results

All are in the namespace `CategoryTheory.Limits.IsLimit`.

* `exists_pullback_map_eq_of_isFinitePresentation`: morphisms come from a stage.
* `exists_pullback_map_eq_pullback_map_of_isFiniteType`: morphisms which agree on the limit agree at
  a stage.
* `exists_isIso_pullback_map`: a morphism which is an isomorphism on the limit is one at a stage.
* `exists_pullback_mapIso_eq_of_isFinitePresentation`: isomorphisms come from a stage.
* `exists_pullback_obj_iso_of_isFinitePresentation`: finitely presented modules come from a stage.

## References

* The Stacks Project, Lemma 32.10.2, [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR).
* A. Grothendieck, *EGA IV₃*, Théorème 8.5.2.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace CategoryTheory.Limits.IsLimit

local notation "PB" => Scheme.Modules.pullback

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D} (hc : IsLimit c)

include hc in
/-- **Morphisms on a limit come from a stage.** For a cofiltered diagram `D` of schemes with affine
transition morphisms and a limit cone `c`, let `M` be a finitely presented and `N` a quasi-coherent
module on a quasi-compact quasi-separated stage `D.obj i`. Every morphism between their pullbacks to
the limit is the pullback of a morphism at some stage `D.obj j`, along some `f : j ⟶ i`. The
equality uses the canonical comparison of the pullback to the limit in one or in two steps. -/
@[stacks 01ZR "(2)"]
theorem exists_pullback_map_eq_of_isFinitePresentation {i : I}
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)] (M N : (D.obj i).Modules)
    [M.IsFinitePresentation] [hN : N.IsQuasicoherent]
    (a : (PB (c.π.app i)).obj M ⟶ (PB (c.π.app i)).obj N) :
    ∃ (j : I) (f : j ⟶ i) (b : (PB (D.map f)).obj M ⟶ (PB (D.map f)).obj N),
      let e := Scheme.Modules.pullbackComp (c.π.app j) (D.map f) ≪≫
        Scheme.Modules.pullbackCongr (c.w f)
      e.inv.app M ≫ (PB (c.π.app j)).map b ≫ e.hom.app N = a := by
  have hM : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  let hc' := hc.mapConeForgetSliceCone i
  let M' : QuasicoherentSheaf (D.obj i) := ⟨M, hM⟩
  have : M'.obj.IsFinitePresentation := ‹_›
  obtain ⟨j, -, y, hy⟩ := (D.sliceDiagram i).exists_presheafHom_lift_of_limit_over_qcqs
    (c.sliceCone i) hc' (Opposite.op (Over.mk (𝟙 i))) M' ⟨N, hN⟩ (ObjectProperty.homMk a)
  have h := (qcohPseudofunctor.presheafHom_map_hom _ _ ((c.sliceCone i).π.app
    (Opposite.op j)) y).symm.trans (congrArg (·.hom) hy)
  simp only [Functor.sliceDiagram_obj_hom, Cone.sliceCone_π_app_left] at h
  -- `h` is the claim, with `M`, `N` and `a` written as components of bundled objects.
  exact ⟨j.unop.left, j.unop.hom, y.hom, h⟩

include hc in
/-- **Equal morphisms on a limit are equal at a stage.** Two morphisms `a b : M ⟶ N` of
quasi-coherent modules on a quasi-compact stage `D.obj i`, with `M` of finite type, whose pullbacks
to the limit agree already have equal pullbacks along `D.map f` for some `f : j ⟶ i`. -/
@[stacks 01ZR "injectivity on morphisms"]
theorem exists_pullback_map_eq_pullback_map_of_isFiniteType {i : I}
    [CompactSpace (D.obj i)] {M N : (D.obj i).Modules}
    [hM : M.IsQuasicoherent] [M.IsFiniteType] [hN : N.IsQuasicoherent] {a b : M ⟶ N}
    (h : (PB (c.π.app i)).map a = (PB (c.π.app i)).map b) :
    ∃ (j : I) (f : j ⟶ i), (PB (D.map f)).map a = (PB (D.map f)).map b := by
  let hc' := hc.mapConeForgetSliceCone i
  let M' : QuasicoherentSheaf (D.obj i) := ⟨M, hM⟩
  let N' : QuasicoherentSheaf (D.obj i) := ⟨N, hN⟩
  have : M'.obj.IsFiniteType := ‹_›
  let t : (Over i)ᵒᵖ := Opposite.op (Over.mk (𝟙 i))
  let a' : M' ⟶ N' := ObjectProperty.homMk a
  let b' : M' ⟶ N' := ObjectProperty.homMk b
  let P := qcohPseudofunctor.presheafHom M' N'
  let x (T : Over (D.obj i)) (φ : M' ⟶ N') : P.obj (Opposite.op T) :=
    (qcohPseudofunctor.map T.hom.op.toLoc).toFunctor.map φ
  have hx (T : Over (D.obj i)) (φ : M' ⟶ N') : (x T φ).hom = (PB T.hom).map φ.hom :=
    qcohPseudofunctor_map_toFunctor_map_hom T.hom.op.toLoc φ
  -- The restrictions of the elements given by `a` and `b` are the pullbacks of `a` and `b`.
  have key {T W : Over (D.obj i)} (g : W ⟶ T) (φ : M' ⟶ N') : P.map g.op (x T φ) = x W φ :=
    Pseudofunctor.pullHom_map (F := qcohPseudofunctor) φ T.hom g.left W.hom (Over.w g)
  have h' : x (c.sliceCone i).pt a' = x (c.sliceCone i).pt b' := by
    apply ObjectProperty.hom_ext
    rw [hx, hx, Cone.sliceCone_pt_hom]
    -- The morphisms underlying `a'` and `b'` are `a` and `b`.
    exact h
  obtain ⟨j, f, hf⟩ := (D.sliceDiagram i).exists_presheafHom_eq_of_limit_over_compact
    (c.sliceCone i) hc' t M' N' (x := x _ a') (y := x _ b')
      ((key _ _).trans (h'.trans (key _ _).symm))
  have hf' : x ((D.sliceDiagram i).obj (Opposite.op j)) a' = x _ b' :=
    (key _ _).symm.trans (hf.trans (key _ _))
  replace hf' := congrArg (·.hom) hf'
  simp only [hx, Functor.sliceDiagram_obj_hom] at hf'
  -- As above, `hf'` is the claim, with `a` and `b` underlying `a'` and `b'`.
  exact ⟨j.unop.left, j.unop.hom, hf'⟩

include hc in
/-- The quasi-separated case of `exists_isIso_pullback_map`, in which the inverse on the limit
descends to a morphism at a stage. -/
private theorem exists_isIso_pullback_map_of_quasiSeparatedSpace {i : I}
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)] {M N : (D.obj i).Modules}
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsFinitePresentation] (u : M ⟶ N)
    [hu : IsIso ((PB (c.π.app i)).map u)] :
    ∃ (j : I) (f : j ⟶ i), IsIso ((PB (D.map f)).map u) := by
  have hN : N.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation N
  -- Lift the inverse to a map `v` at a stage `j`.
  obtain ⟨j, f, v, hv⟩ := hc.exists_pullback_map_eq_of_isFinitePresentation N M
    (inv ((PB (c.π.app i)).map u))
  let e := Scheme.Modules.pullbackComp (c.π.app j) (D.map f) ≪≫ Scheme.Modules.pullbackCongr (c.w f)
  let w := (PB (D.map f)).map u
  have hw : (PB (c.π.app j)).map w = e.hom.app M ≫ (PB (c.π.app i)).map u ≫ e.inv.app N := by
    rw [← e.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id, Functor.comp_map]
  replace hv : (PB (c.π.app j)).map v =
      e.hom.app N ≫ inv ((PB (c.π.app i)).map u) ≫ e.inv.app M := by
    rw [← hv]
    simp [e]
  have : CompactSpace (D.obj j) := QuasiCompact.compactSpace_of_compactSpace (D.map f)
  -- At a common later stage `l`, the maps `v` and `w` are inverse to each other.
  obtain ⟨k₁, g₁, h₁⟩ := hc.exists_pullback_map_eq_pullback_map_of_isFiniteType
    (a := w ≫ v) (b := 𝟙 _) (by
      simp only [Functor.map_comp, hw, hv, Functor.map_id, Category.assoc,
        Iso.inv_hom_id_app_assoc, IsIso.hom_inv_id_assoc,
        Iso.hom_inv_id_app, Functor.comp_obj])
  obtain ⟨k₂, g₂, h₂⟩ := hc.exists_pullback_map_eq_pullback_map_of_isFiniteType
    (a := v ≫ w) (b := 𝟙 _) (by
      simp only [Functor.map_comp, hw, hv, Functor.map_id, Category.assoc,
        Iso.inv_hom_id_app_assoc, IsIso.inv_hom_id_assoc,
        Iso.hom_inv_id_app, Functor.comp_obj])
  obtain ⟨l, t₁, t₂, ht⟩ := IsCofiltered.cospan g₁ g₂
  have hiso : IsIso ((PB (D.map (t₁ ≫ g₁))).map w) := by
    refine ⟨(PB (D.map (t₁ ≫ g₁))).map v, ?_, ?_⟩
    · rw [← Functor.map_comp, ← Functor.map_id, D.map_comp, ← Functor.map_eq_map_iff_of_iso
        (Scheme.Modules.pullbackComp _ _), Functor.comp_map, Functor.comp_map, h₁]
    · rw [ht, ← Functor.map_comp, ← Functor.map_id, D.map_comp, ← Functor.map_eq_map_iff_of_iso
        (Scheme.Modules.pullbackComp _ _), Functor.comp_map, Functor.comp_map, h₂]
  refine ⟨l, (t₁ ≫ g₁) ≫ f, ?_⟩
  rw [D.map_comp]
  exact (NatIso.isIso_map_iff (Scheme.Modules.pullbackComp _ _) u).mp hiso

include hc in
/-- **Isomorphisms on a limit are isomorphisms at a stage.** Let `u : M ⟶ N` be a morphism on a
quasi-compact stage `D.obj i` from a quasi-coherent module of finite type to a finitely presented
module. If the pullback of `u` to the limit is an isomorphism, then so is its pullback along
`D.map f` for some `f : j ⟶ i`. -/
theorem exists_isIso_pullback_map {i : I} [CompactSpace (D.obj i)] {M N : (D.obj i).Modules}
    [M.IsQuasicoherent] [M.IsFiniteType] [N.IsFinitePresentation] (u : M ⟶ N)
    [hu : IsIso ((PB (c.π.app i)).map u)] :
    ∃ (j : I) (f : j ⟶ i), IsIso ((PB (D.map f)).map u) := by
  -- Being an isomorphism is local, so it is enough to treat the preimages of an affine open.
  refine exists_map_of_forall_isAffineOpen (fun _ g ↦ IsIso ((PB g).map u))
    (fun _ _ h g _ ↦ ?_) (fun Z g hg ↦ ?_) hu fun V hV hπ ↦ ?_
  · rw [← NatIso.isIso_map_iff (Scheme.Modules.pullbackComp h g), Functor.comp_map]
    infer_instance
  · choose U hU hUg using hg
    refine (Scheme.Modules.isIso_iff_of_isOpenCover (U := U)
      (.mk (top_unique fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hU z⟩)) _).mpr fun z ↦ ?_
    rw [← Functor.comp_map, NatIso.isIso_map_iff (Scheme.Modules.pullbackComp _ g)]
    exact hUg z
  · -- The stage of `opensDiagram D i V` at `t` is the preimage of `V`, by `opensDiagram_obj`.
    let t : Over i := Over.mk (𝟙 i)
    let p : (opensDiagram D i V).obj t ⟶ D.obj i := (D.map t.hom ⁻¹ᵁ V).ι ≫ D.map t.hom
    let u' : (PB p).obj M ⟶ (PB p).obj N := (PB p).map u
    have : IsAffine ((opensDiagram D i V).obj t) := hV.preimage (D.map t.hom)
    have : IsIso ((PB ((opensCone D c i V).π.app t)).map u') := by
      rw [← Functor.comp_map, NatIso.isIso_map_iff (Scheme.Modules.pullbackComp _ p),
        opensCone_π_app_ι_map V t]
      exact hπ
    obtain ⟨j, f, hf⟩ :=
      (isLimitOpensCone D c hc i V).exists_isIso_pullback_map_of_quasiSeparatedSpace u'
    rw [← Functor.comp_map, NatIso.isIso_map_iff (Scheme.Modules.pullbackComp _ p),
      opensDiagram_map_ι_map V f] at hf
    exact ⟨j.left, j.hom, hf⟩

include hc in
/-- **Isomorphisms on a limit come from a stage.** Every isomorphism between the pullbacks to the
limit of two finitely presented modules on a quasi-compact quasi-separated stage `D.obj i` is the
pullback of an isomorphism at some stage `D.obj j`, along some `f : j ⟶ i`. The equality uses the
canonical comparison of the pullback to the limit in one or in two steps. -/
theorem exists_pullback_mapIso_eq_of_isFinitePresentation {i : I}
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)] {M N : (D.obj i).Modules}
    [M.IsFinitePresentation] [N.IsFinitePresentation]
    (a : (PB (c.π.app i)).obj M ≅ (PB (c.π.app i)).obj N) :
    ∃ (j : I) (f : j ⟶ i) (b : (PB (D.map f)).obj M ≅ (PB (D.map f)).obj N),
      let e := Scheme.Modules.pullbackComp (c.π.app j) (D.map f) ≪≫
        Scheme.Modules.pullbackCongr (c.w f)
      e.symm.app M ≪≫ (PB (c.π.app j)).mapIso b ≪≫ e.app N = a := by
  have hM : M.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M
  have hN : N.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation N
  obtain ⟨j, f, u, hu⟩ := hc.exists_pullback_map_eq_of_isFinitePresentation M N a.hom
  have : CompactSpace (D.obj j) := QuasiCompact.compactSpace_of_compactSpace (D.map f)
  have : QuasiSeparatedSpace (D.obj j) := quasiSeparatedSpace_of_quasiSeparated (D.map f)
  dsimp only at hu
  have : IsIso ((PB (c.π.app j)).map u) := by
    have hu' := hu
    rw [← IsIso.eq_inv_comp, ← IsIso.eq_comp_inv] at hu'
    rw [hu']
    infer_instance
  -- The morphism `u` becomes an isomorphism at a later stage `k`.
  obtain ⟨k, g, hg⟩ := hc.exists_isIso_pullback_map u
  let q := Scheme.Modules.pullbackComp (D.map g) (D.map f) ≪≫
    Scheme.Modules.pullbackCongr (D.map_comp g f).symm
  refine ⟨k, g ≫ f, q.symm.app M ≪≫ asIso ((PB (D.map g)).map u) ≪≫ q.app N, Iso.ext ?_⟩
  -- Pulling `u` back to the limit through the stage `k` agrees with pulling it back directly.
  refine Eq.trans ?_ hu
  simpa [q, Scheme.Modules.pullbackCongr, eqToHom_app] using
    Scheme.Modules.pullbackComp_conjugate_comp (D.map f) (D.map (g ≫ f)) (c.π.app i) (D.map g)
      (c.π.app k) (c.π.app j) (D.map_comp g f).symm (c.w _) (c.w g) (c.w f) u

include hc in
/-- **Finitely presented modules on a limit come from a stage.** For a cofiltered diagram `D` of
schemes with affine transition morphisms, a limit cone `c` and a quasi-compact quasi-separated stage
`D.obj i`, every finitely presented module on the limit is isomorphic to the pullback of a finitely
presented module on a stage `D.obj j` over `D.obj i`. -/
@[stacks 01ZR "(1)"]
theorem exists_pullback_obj_iso_of_isFinitePresentation (i : I) [CompactSpace (D.obj i)]
    [QuasiSeparatedSpace (D.obj i)] (E : c.pt.Modules) [E.IsFinitePresentation] :
    ∃ (j : I) (_ : j ⟶ i) (M : (D.obj j).Modules) (_ : M.IsFinitePresentation),
      Nonempty ((PB (c.π.app j)).obj M ≅ E) := by
  have : E.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation E
  have : IsAffineHom (c.π.app i) := isAffineHom_π_app D c hc i
  -- Present `E` by pullbacks of finitely presented modules `G₁` and `G₀` on the stage `i`.
  obtain ⟨G₀, _, q, _⟩ := E.exists_isFinitePresentation_epi_pullback (c.π.app i)
  have : G₀.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation G₀
  have : (kernel q).IsFiniteType := Scheme.Modules.isFiniteType_kernel_of_epi q
  have : (kernel q).IsQuasicoherent := inferInstance
  obtain ⟨G₁, _, r, _⟩ := (kernel q).exists_isFinitePresentation_epi_pullback (c.π.app i)
  -- The relation map descends to a stage `j`, and `E` is the pullback of its cokernel.
  obtain ⟨j, f, b, hb⟩ :=
    hc.exists_pullback_map_eq_of_isFinitePresentation G₁ G₀ (r ≫ kernel.ι q)
  let e := Scheme.Modules.pullbackComp (c.π.app j) (D.map f) ≪≫ Scheme.Modules.pullbackCongr (c.w f)
  refine ⟨j, f, cokernel b, inferInstance, ⟨PreservesCokernel.iso _ b ≪≫
    cokernel.mapIso _ (r ≫ kernel.ι q) (e.app G₁) (e.app G₀) ?_ ≪≫ cokernelEpiComp (kernel.ι q) r ≪≫
    (cokernelIsCokernel (kernel.ι q)).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel _ (limit.isLimit _))⟩⟩
  rw [← hb]
  simp [e]

end CategoryTheory.Limits.IsLimit
