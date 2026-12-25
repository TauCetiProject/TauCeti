/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.BassK1
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Action.Basic

/-!
# The action of split `K₀` on Bass's `K₁`

Let a monoidal additive category `C` act on an additive category `D`, additively in each variable.
An object `c` of `C` sends an automorphism `a` of `d` to the automorphism `c ⊙ₗ a` of `c ⊙ₗ d`, and
this makes Bass's `K₁` of `D` a module over the ring `K₀(C)`:

```text
[c] • [d, a] = [c ⊙ₗ d, c ⊙ₗ a].
```

The associator and the unitor of the action give associativity and the unit law. For `C` acting on
itself by the tensor product this is the `K₀(C)`-module structure of `K₁(C)`.

## Main definitions

* `TauCeti.BassK1.actionHom C D`: the ring homomorphism from `SplitK0 C` to the additive
  endomorphisms of `BassK1 D`.
* `TauCeti.BassK1.instModule`: the resulting `SplitK0 C`-module structure on `BassK1 D`
  (`TauCeti.BassK1.smul_def`).

## Main results

* `TauCeti.BassK1.of_smul_of`: `[c] • [d, a] = [c ⊙ₗ d, c ⊙ₗ a]`.
* `TauCeti.BassK1.map_smul_eq_smul_map`: a functor `F : D ⥤ D'` with
  `F (c ⊙ₗ d) ≅ φ(c) ⊙ₗ F d` naturally in `d` induces a semilinear map on Bass's `K₁`.
* `TauCeti.BassK1.map_smul_map_eq_smul_map`: more generally, functors `E : D₀ ⥤ D`, `F : D ⥤ D'`
  and `G : D₀ ⥤ D'` with `F (c ⊙ₗ E d) ≅ φ(c) ⊙ₗ G d` satisfy `F (r • E x) = φ r • G x`.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter III, §1,
  1.6.1 (p. 185), for the action of `K₀(R)` on `K₁(R)`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TauCeti

namespace BassK1

universe w w' v v' v₀ v₁ v₁' u u' u₀ u₁ u₁'

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C]
  (D : Type u₁) [Category.{v₁} D] [Preadditive D] [HasBinaryBiproducts D] [MonoidalLeftAction C D]
  [∀ c : C, (actionLeft D c).Additive] [∀ d : D, (actionRight C d).Additive]

/-- The action of split `K₀` of `C` on Bass's `K₁` of `D`, as a ring homomorphism into the
additive endomorphisms: the class of `c` acts by the functor `d ↦ c ⊙ₗ d`. -/
def actionHom : SplitK0.{w} C →+* AddMonoid.End (BassK1 D) :=
  SplitK0.liftRingHom
    { obj := fun c ↦ map (actionLeft D c)
      map_iso := fun _ _ e ↦ map_congr _ ((curriedAction C D).mapIso e)
      map_biprod := fun c c' ↦ hom_ext fun a ↦ by
        rw [map_of, of_mapIso_obj_biprod, ← map_of, ← map_of]
        -- Addition of endomorphisms is pointwise.
        exact (add_apply (map (actionLeft D c)) (map (actionLeft D c')) (of a)).symm }
    ((map_congr _ (actionUnitNatIso C D)).trans map_id)
    fun c c' ↦ (map_congr _ (actionLeftTensorIso D c c')).trans (map_comp _ _)

/-- Bass's `K₁` of a category `D` on which `C` acts additively is a module over split `K₀` of
`C`. -/
instance instModule : Module (SplitK0.{w} C) (BassK1 D) :=
  Module.compHom _ (actionHom C D)

/-- `TauCeti.BassK1.actionHom` sends the class of an object `c` to the map induced by
`d ↦ c ⊙ₗ d`. -/
@[simp]
theorem actionHom_of (c : C) : actionHom C D (SplitK0.of.{w} c) = map (actionLeft D c) :=
  SplitK0.liftRingHom_of _ _ _ c

variable {C D}

/-- Split `K₀` acts on Bass's `K₁` through `TauCeti.BassK1.actionHom`. -/
theorem smul_def (r : SplitK0.{w} C) (x : BassK1 D) : r • x = actionHom C D r x :=
  (rfl)

/-- The class of an object `c` acts on Bass's `K₁` by the map induced by `d ↦ c ⊙ₗ d`. -/
theorem of_smul (c : C) (x : BassK1 D) : SplitK0.of.{w} c • x = map (actionLeft D c) x :=
  (smul_def _ x).trans (DFunLike.congr_fun (actionHom_of C D c) x)

/-- The class of `c` sends the class of an automorphism `a` of `d` to the class of the
automorphism `c ⊙ₗ a` of `c ⊙ₗ d`. -/
@[simp]
theorem of_smul_of (c : C) {d : D} (a : d ≅ d) :
    SplitK0.of.{w} c • of a = of ((actionLeft D c).mapIso a) := by
  rw [of_smul, map_of]

section Semilinear

variable {C' : Type u'} [Category.{v'} C'] [Preadditive C']
    [MonoidalCategory C'] [MonoidalPreadditive C'] [HasBinaryBiproducts C']
    [EssentiallySmall.{w'} C'] {D' : Type u₁'} [Category.{v₁'} D'] [Preadditive D']
    [HasBinaryBiproducts D'] [MonoidalLeftAction C' D'] [∀ c : C', (actionLeft D' c).Additive]
    [∀ d : D', (actionRight C' d).Additive] (φ : SplitK0.{w} C →+ SplitK0.{w'} C')

/-- **The projection formula for equivariant functors.** Let `C` act on `D` and `C'` on `D'`, let
`φ : K₀(C) → K₀(C')` be additive and let `E : D₀ ⥤ D`, `F : D ⥤ D'` and `G : D₀ ⥤ D'` be additive.
If for every object `c` of `C` there is an object `c'` of `C'` with `φ [c] = [c']` and
`F (c ⊙ₗ E d) ≅ c' ⊙ₗ G d` naturally in `d`, then `F (r • E x) = φ r • G x` on Bass's `K₁`. -/
theorem map_smul_map_eq_smul_map {D₀ : Type u₀} [Category.{v₀} D₀] [Preadditive D₀]
    [HasBinaryBiproducts D₀] (E : D₀ ⥤ D) [E.Additive] (F : D ⥤ D') [F.Additive]
    (G : D₀ ⥤ D') [G.Additive]
    (h : ∀ c : C, ∃ c' : C', φ (SplitK0.of c) = SplitK0.of c' ∧
      Nonempty (E ⋙ actionLeft D c ⋙ F ≅ G ⋙ actionLeft D' c'))
    (r : SplitK0.{w} C) (x : BassK1 D₀) : map F (r • map E x) = φ r • map G x := by
  induction r using SplitK0.induction_on with
  | zero => simp
  | of c =>
    obtain ⟨c', hc, ⟨e⟩⟩ := h c
    rw [hc, of_smul, of_smul, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply, ← map_comp, ← map_comp, ← map_comp, map_congr _ e]
  | add r s hr hs => rw [add_smul, map_add, hr, hs, map_add, add_smul]
  | neg r hr => rw [neg_smul, map_neg, hr, map_neg, neg_smul]

/-- **Semilinearity of the map induced by an equivariant functor.** Let `C` act on `D` and `C'` on
`D'`, let `φ : K₀(C) → K₀(C')` be additive and let `F : D ⥤ D'` be additive. If for every object `c`
of `C` there is an object `c'` of `C'` with `φ [c] = [c']` and `F (c ⊙ₗ d) ≅ c' ⊙ₗ F d` naturally in
`d`, then `F (r • x) = φ r • F x` on Bass's `K₁`. -/
theorem map_smul_eq_smul_map (F : D ⥤ D') [F.Additive]
    (h : ∀ c : C, ∃ c' : C', φ (SplitK0.of c) = SplitK0.of c' ∧
      Nonempty (actionLeft D c ⋙ F ≅ F ⋙ actionLeft D' c'))
    (r : SplitK0.{w} C) (x : BassK1 D) : map F (r • x) = φ r • map F x := by
  simpa only [map_id, AddMonoidHom.id_apply] using
    map_smul_map_eq_smul_map φ (𝟭 D) F F (fun c ↦ (h c).imp fun _ hc ↦
      ⟨hc.1, hc.2.map (Functor.leftUnitor _ ≪≫ ·)⟩) r x

end Semilinear

end BassK1

end TauCeti
