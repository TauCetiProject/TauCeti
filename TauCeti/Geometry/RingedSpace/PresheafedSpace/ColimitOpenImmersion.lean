/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.HasColimits

/-!
# Open immersions between colimits of presheafed spaces

Let `G` and `H` be diagrams of presheafed spaces of shape `J` with values in a concrete category `C`
whose forgetful functor reflects isomorphisms, and let `a : G ⟶ H` be a natural transformation whose
components are open immersions. Assume that `J` is nonempty, and let `p j : G j ⟶ P` and
`q j : H j ⟶ Q` be compatible morphisms such that the sections of `P` and `Q` are the compatible
families of sections of the diagrams (`PresheafedSpace.IsSectionwiseLimit`). If the `p j` are
surjective and the `q j` are open embeddings on points, for instance if all of them are
homeomorphisms, then a compatible morphism `P ⟶ Q` is an open immersion
(`PresheafedSpace.IsSectionwiseLimit.isOpenImmersion`).

By `CategoryTheory.Limits.IsColimit.isSectionwiseLimit`, this applies to the legs of colimit cocones
if `C` has limits of shape `Jᵒᵖ` and its forgetful functor preserves them.

## Main results

* `AlgebraicGeometry.PresheafedSpace.IsSectionwiseLimit.isOpenImmersion`: under the hypotheses
  above, a morphism `P ⟶ Q` compatible with `a` is an open immersion.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.6.2.
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology

universe w w' r t v u

namespace AlgebraicGeometry.PresheafedSpace

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type r}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{r} C FC]
  {J : Type w} [Category.{w'} J] {G H : J ⥤ PresheafedSpace.{v, u, t} C}
  {P Q : PresheafedSpace.{v, u, t} C}

/-- In a commutative square `p ≫ f = a ≫ q` with `p` surjective and `q` an open embedding on
points and `a` an open immersion, `f` is an open embedding on points. -/
private theorem isOpenEmbedding_base_of_comp_eq {X Y : PresheafedSpace.{v, u, t} C} {p : X ⟶ P}
    {f : P ⟶ Q} {a : X ⟶ Y} {q : Y ⟶ Q} (h : p ≫ f = a ≫ q) (hp : Function.Surjective p.base)
    (hq : IsOpenEmbedding q.base) [IsOpenImmersion a] : IsOpenEmbedding f.base := by
  have hpf : IsOpenEmbedding (f.base ∘ p.base) :=
    (funext fun x ↦ congr(Hom.base $h x) : f.base ∘ p.base = q.base ∘ a.base) ▸
      hq.comp (IsOpenImmersion.base_open (f := a))
  exact .of_continuous_injective_isOpenMap f.base.hom.continuous (hpf.injective.of_comp_right hp)
    (.of_comp p.base.hom.continuous hp hpf.isOpenMap)

/-- Let `p j : G j ⟶ P` and `q j : H j ⟶ Q` be sectionwise limits over a nonempty index category,
with `p j` surjective and `q j` an open embedding on points for all `j`. Suppose that the forgetful
functor of `C` reflects isomorphisms and that the components of `a : G ⟶ H` are open immersions.
Then every `f : P ⟶ Q` with `p j ≫ f = a j ≫ q j` for all `j` is an open immersion. -/
theorem IsSectionwiseLimit.isOpenImmersion [(CategoryTheory.forget C).ReflectsIsomorphisms]
    [Nonempty J] {p : ∀ j, G.obj j ⟶ P} {q : ∀ j, H.obj j ⟶ Q}
    (hp : IsSectionwiseLimit p) (hq : IsSectionwiseLimit q)
    (hpb : ∀ j, Function.Surjective (p j).base) (hqb : ∀ j, IsOpenEmbedding (q j).base)
    (a : G ⟶ H) [∀ j, IsOpenImmersion (a.app j)] (f : P ⟶ Q)
    (hf : ∀ j, p j ≫ f = a.app j ≫ q j) : IsOpenImmersion f := by
  -- One step: both halves of the bijectivity on sections use the same opens and the formula `key`.
  have hbase (j : J) (x : G.obj j) : f.base ((p j).base x) = (q j).base ((a.app j).base x) :=
    congr(Hom.base $(hf j) x)
  have hopen : IsOpenEmbedding f.base :=
    ‹Nonempty J›.elim fun j ↦ isOpenEmbedding_base_of_comp_eq (hf j) (hpb j) (hqb j)
  refine ⟨hopen, fun V ↦ ?_⟩
  let U : Opens Q := hopen.functor.obj V
  let Uj (j : J) := (Opens.map (q j).base).obj U
  have hbij (j : J) : Function.Bijective ((a.app j).c.app (op (Uj j))) := by
    have := IsOpenImmersion.isIso_of_subset (a.app j) (Uj j) (by
      rintro x ⟨v, -, hv⟩
      obtain ⟨y, rfl⟩ := hpb j v
      exact ⟨y, (hqb j).injective ((hbase j y).symm.trans hv)⟩)
    exact ConcreteCategory.bijective_of_isIso _
  have hle (j : J) := map_base_obj_le_map_base_obj_of_comp_eq (hf j) U
  have hge (j : J) := map_base_obj_le_map_base_obj_of_comp_eq (hf j).symm U
  have key (j : J) (s : ToType (Q.presheaf.obj (op U))) {W : Opens (G.obj j)}
      (h₁ : W ≤ (Opens.map (p j).base).obj ((Opens.map f.base).obj U))
      (h₂ : W ≤ (Opens.map (a.app j).base).obj (Uj j)) :
      (p j).appLE _ W h₁ (f.c.app (op U) s) = (a.app j).appLE _ W h₂ ((q j).c.app (op U) s) := by
    simpa only [ConcreteCategory.comp_apply, Hom.appLE_eq_app] using
      ConcreteCategory.congr_hom (appLE_comp_appLE_eq_of_comp_eq (hf j) le_rfl h₁ le_rfl h₂) s
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun s t hst ↦ ?_, fun y ↦ ?_⟩
  · refine hq.ext fun j ↦ (hbij j).1 ?_
    rw [← Hom.appLE_eq_app (a.app j), ← key j s (hge j) le_rfl, ← key j t (hge j) le_rfl]
    exact congrArg _ hst
  · choose t ht using fun j ↦ (hbij j).2 ((p j).appLE _ _ (hge j) y)
    obtain ⟨s, hs⟩ := hq.exists_eq t fun {i j} g h ↦ (hbij i).1 <| by
      have hW : (Opens.map (a.app i).base).obj (Uj i) ≤
          (Opens.map (G.map g).base).obj ((Opens.map (a.app j).base).obj (Uj j)) :=
        le_trans (fun _ hx ↦ h hx)
          (map_base_obj_le_map_base_obj_of_comp_eq (a.naturality g).symm (Uj j))
      calc (a.app i).c.app (op (Uj i)) ((H.map g).appLE _ _ h (t j))
        _ = (G.map g).appLE _ _ hW ((a.app j).c.app (op (Uj j)) (t j)) := by
          simpa only [ConcreteCategory.comp_apply, Hom.appLE_eq_app] using
            ConcreteCategory.congr_hom
              (appLE_comp_appLE_eq_of_comp_eq (a.naturality g).symm h le_rfl le_rfl hW) (t j)
        _ = (p i).appLE _ _ (hge i) y := by
          rw [ht, ← ConcreteCategory.comp_apply, appLE_comp_appLE_of_comp_eq (hp.w g)]
        _ = (a.app i).c.app (op (Uj i)) (t i) := (ht i).symm
    refine ⟨s, hp.ext fun j ↦ ?_⟩
    calc (p j).c.app (op ((Opens.map f.base).obj U)) (f.c.app (op U) s)
      _ = (a.app j).appLE _ _ (hle j) (t j) := by
        rw [← Hom.appLE_eq_app (p j), key j s le_rfl (hle j), hs j]
      _ = (G.obj j).presheaf.map (homOfLE (hle j)).op ((p j).appLE _ _ (hge j) y) := by
        rw [Hom.appLE_def, ConcreteCategory.comp_apply, ht]
      _ = (p j).c.app (op ((Opens.map f.base).obj U)) y := by
        rw [← ConcreteCategory.comp_apply, Hom.appLE_map, Hom.appLE_eq_app]

end AlgebraicGeometry.PresheafedSpace
