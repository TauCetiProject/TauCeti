/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Flat descent of closed subgroup schemes

Let `g : G' ⟶ G` be a morphism of group schemes lying over `f : S' ⟶ S`, compatible with
multiplication, such that the square formed by `g`, `f` and the structure morphisms is a pullback
square. The inverse image along `g` of a closed subgroup scheme `V(D)` of `G` is a closed subgroup
scheme of `G'` (`TauCeti.GroupScheme.exists_grpObj_isMonHom_comap`). Conversely, if every base
change of `f` is scheme-theoretically dominant, then `V(D)` is a subgroup scheme as soon as its
inverse image in `G'` is (`TauCeti.GroupScheme.exists_grpObj_isMonHom_comap_iff`). This applies to
flat surjective `f`, which is universally scheme-theoretically dominant
(`AlgebraicGeometry.IsSchemeTheoreticallyDominant.universally_of_flat_of_surjective`).

No finiteness or flatness hypothesis is placed on `V(D)`, and `f` need not be quasi-compact. The
result is not an instance of effective descent either: the closed subscheme `V(D)` is already given
on `G`, and the theorem only reflects its being a subgroup scheme from `G'` to `G`, without
constructing a descended subscheme from data on `G'`.

Each of the three conditions of the closed-subgroup criterion for `V(D.comap g)`
(`TauCeti.GroupScheme.exists_grpObj_isMonHom_comap_iff_le`) says that `D` vanishes on a morphism
`p ≫ φ`, where `φ` is the corresponding morphism for `V(D)` and `p` is `f` or a base change of
`f`. When `p` is scheme-theoretically dominant, `p ≫ φ` and `φ` have the same kernel
(`AlgebraicGeometry.Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant`).

Being a subgroup scheme is also local on the base for the Zariski topology: if `G ⟶ S` is
quasi-separated and `V(D) ⟶ S` is quasi-compact, then `V(D)` is a subgroup scheme of `G` as soon as
its inverse image in the base change of `G` to each member of an open cover of `S` is one
(`TauCeti.GroupScheme.exists_grpObj_isMonHom_iff_of_openCover`). Here the three morphisms of the
criterion are quasi-compact, so their kernels can be computed on the members of the open cover of
their sources pulled back from `S` (`AlgebraicGeometry.Scheme.Hom.le_ker_of_forall_isPullback`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable {S S' : Scheme.{u}} {f : S' ⟶ S} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G']
  {g : G'.left ⟶ G.left}

/-- **Subgroup schemes descend along universally scheme-theoretically dominant morphisms.** Let
`g : G' ⟶ G` be a morphism of group schemes lying over `f : S' ⟶ S`, all of whose base changes are
scheme-theoretically dominant, forming a pullback square with the structure morphisms and
compatible with multiplication, and let `V(D) ⊆ G` be a closed subscheme. Then `V(D)` is a subgroup
scheme of `G` exactly when its inverse image in `G'` is a subgroup scheme of `G'`. The base-change
direction (`.mpr`) is `TauCeti.GroupScheme.exists_grpObj_isMonHom_comap`, which needs no
hypothesis on `f`. -/
theorem exists_grpObj_isMonHom_comap_iff
    (hf : MorphismProperty.universally @IsSchemeTheoreticallyDominant f)
    (hg : IsPullback g G'.hom G.hom f)
    (hμ : μ[G'].left ≫ g = pullback.map _ _ _ _ g g f hg.w.symm hg.w.symm ≫ μ[G].left)
    (D : G.left.IdealSheafData) :
    (∃ _ : GrpObj (Over.mk ((D.comap g).subschemeι ≫ G'.hom)),
      IsMonHom (Over.homMk (D.comap g).subschemeι :
        Over.mk ((D.comap g).subschemeι ≫ G'.hom) ⟶ G')) ↔
      ∃ _ : GrpObj (Over.mk (D.subschemeι ≫ G.hom)),
        IsMonHom (Over.homMk D.subschemeι : Over.mk (D.subschemeι ≫ G.hom) ⟶ G) := by
  rw [exists_grpObj_isMonHom_comap_iff_le hg.w hμ, exists_grpObj_isMonHom_iff_le]
  -- `ρ : V(D.comap g) ⟶ V(D)` is the base change of `V(D)` along `f`, and so is its fibre square
  -- over `f`, so both are scheme-theoretically dominant.
  have hD := D.isPullback_subschemeMap_comap G.hom hg
  have : IsSchemeTheoreticallyDominant f := MorphismProperty.universally_le _ _ hf
  have : IsSchemeTheoreticallyDominant
      (Scheme.IdealSheafData.subschemeMap (D.comap g) D g (D.le_map_comap g)) := hf _ _ _ hD
  have : IsSchemeTheoreticallyDominant (pullback.map _ _ _ _ _ _ f
      (D.comap_subschemeι_comp_comp hg.w) (D.comap_subschemeι_comp_comp hg.w)) :=
    hf _ _ _ (hD.flip.pullback_map hD.flip).flip
  simp only [Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant]

open MonoidalCategory in
/-- **Subgroup schemes are local on the base.** Let `G` be a group scheme over `S` with
quasi-separated structure morphism, `V(D) ⊆ G` a closed subscheme quasi-compact over `S`, and `𝒰`
an open cover of `S`. Then `V(D)` is a subgroup scheme of `G` exactly when, for each member `U` of
`𝒰`, its inverse image in the base change `G ×_S U` is a subgroup scheme of `G ×_S U`. -/
theorem exists_grpObj_isMonHom_iff_of_openCover [QuasiSeparated G.hom]
    (D : G.left.IdealSheafData) [QuasiCompact (D.subschemeι ≫ G.hom)] (𝒰 : S.OpenCover) :
    (∃ _ : GrpObj (Over.mk (D.subschemeι ≫ G.hom)),
      IsMonHom (Over.homMk D.subschemeι : Over.mk (D.subschemeι ≫ G.hom) ⟶ G)) ↔
      ∀ j, ∃ _ : GrpObj (Over.mk ((D.comap (pullback.fst G.hom (𝒰.f j))).subschemeι ≫
          pullback.snd G.hom (𝒰.f j))),
        IsMonHom (Over.homMk (D.comap (pullback.fst G.hom (𝒰.f j))).subschemeι :
          Over.mk ((D.comap (pullback.fst G.hom (𝒰.f j))).subschemeι ≫
            pullback.snd G.hom (𝒰.f j)) ⟶ ((Over.pullback (𝒰.f j)).mapGrp.obj (Grp.mk G)).X) := by
  refine ⟨fun h j ↦ exists_grpObj_isMonHom_comap
    (G' := ((Over.pullback (𝒰.f j)).mapGrp.obj (Grp.mk G)).X) pullback.condition
    (pullback_mul_left_fst (G := G) _) D h, fun h ↦ ?_⟩
  -- Each of the three conditions of the criterion for `V(D)` holds on the part of the source of
  -- the corresponding morphism over each member of `𝒰`, which is the source of the corresponding
  -- morphism for the inverse image of `V(D)` in `G ×_S U`.
  have hj := fun j ↦ (exists_grpObj_isMonHom_comap_iff_le
    (G' := ((Over.pullback (𝒰.f j)).mapGrp.obj (Grp.mk G)).X) pullback.condition
    (pullback_mul_left_fst (G := G) _) D).mp (h j)
  have hD := fun j ↦ D.isPullback_subschemeMap_comap G.hom
    (IsPullback.of_hasPullback G.hom (𝒰.f j))
  rw [exists_grpObj_isMonHom_iff_le]
  refine ⟨?_, ?_, ?_⟩
  · have : QuasiCompact η[G].left := by
      have : QuasiCompact (𝟙_ (Over S)).hom := by
        rw [Over.tensorUnit_hom]
        exact inferInstanceAs (QuasiCompact (𝟙 _))
      exact quasiCompact_left_of_quasiCompact_hom η[G]
    exact Scheme.Hom.le_ker_of_forall_isPullback _ D (𝟙 S) 𝒰 fun j ↦
      ⟨_, 𝒰.f j, 𝟙 _, IsPullback.of_id_snd, (hj j).1⟩
  · have : QuasiCompact (pullback.map (D.subschemeι ≫ G.hom) (D.subschemeι ≫ G.hom) G.hom G.hom
        D.subschemeι D.subschemeι (𝟙 S) (by simp) (by simp) ≫ μ[G].left) := by
      have : QuasiCompact ((pullback.map (D.subschemeι ≫ G.hom) (D.subschemeι ≫ G.hom) G.hom
          G.hom D.subschemeι D.subschemeι (𝟙 S) (by simp) (by simp) ≫ μ[G].left) ≫ G.hom) := by
        rw [Category.assoc, Over.w μ[G]]
        simp only [Over.tensorObj_hom, pullback.lift_fst_assoc, Category.assoc]
        infer_instance
      exact QuasiCompact.of_comp _ G.hom
    exact Scheme.Hom.le_ker_of_forall_isPullback _ D (pullback.fst _ _ ≫ D.subschemeι ≫ G.hom) 𝒰
      fun j ↦ ⟨_, _, _, ((hD j).flip.pullback_map (hD j).flip).flip, (hj j).2.1⟩
  · have : QuasiCompact (D.subschemeι ≫ ι[G].left) := by
      have : QuasiCompact ((D.subschemeι ≫ ι[G].left) ≫ G.hom) := by
        rw [Category.assoc, Over.w ι[G]]
        infer_instance
      exact QuasiCompact.of_comp _ G.hom
    exact Scheme.Hom.le_ker_of_forall_isPullback _ D (D.subschemeι ≫ G.hom) 𝒰 fun j ↦
      ⟨_, _, _, hD j, (hj j).2.2⟩

end TauCeti.GroupScheme
