/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Refinement
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
public import TauCeti.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Stalk

import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Composition
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Pullback and restriction of modules on schemes

This file gives the component equations for the pullback pseudofunctor
`AlgebraicGeometry.Scheme.Modules.pseudofunctor`. Pullback preserves the structure sheaf
compatibly with identities and composition. The tensor comparison respects composition and
symmetry. See `Pullback/Identity.lean` for the identity case. The comparisons for equal maps
and commutative squares are monoidal.

For `f : X ⟶ Y` and opens `V ⊆ Y`, `W ⊆ f⁻¹ V`, the restriction of `f^* M` to `W` is the pullback
of `M|_V` along `f.resLE V W e`. Thus one can check isomorphisms on an open cover and pull
local generators and presentations back to the preimage cover. Pullback preserves
quasi-coherence, finite type, finite presentation and local freeness.

Pullback along an isomorphism agrees with direct image along the inverse. Pullback preserves
free modules.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.pseudofunctor_associativity_app`,
  `AlgebraicGeometry.Scheme.Modules.pseudofunctor_left_unitality_app` and
  `AlgebraicGeometry.Scheme.Modules.pseudofunctor_right_unitality_app`: the coherence conditions
  of the pullback pseudofunctor, on components;
* `AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq`: the comparison `t^* r^* ≅ l^* b^*`
  of composite pullbacks around a commutative square, compatible with pasting squares
  (`AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq_vert_comp_hom_app`,
  `AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq_horiz_comp_hom_app`) and coherent
  around a cube (`AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq_cube_comm`), and
  `AlgebraicGeometry.Scheme.Modules.pullbackCompIsoId`: `f^* g^* ≅ 𝟭` for a section `f` of `g`,
  with `AlgebraicGeometry.Scheme.Modules.pullbackCompIsoId_inv_app_comp_pullback_map_eq`
  computing the pullback of a morphism along a composite section in two steps;
* `AlgebraicGeometry.Scheme.Hom.pullbackIsoPushforwardInv`: along an isomorphism of schemes,
  pullback is direct image along the inverse, and
  `AlgebraicGeometry.Scheme.Modules.isEquivalence_pullback` shows it is an equivalence;
* `AlgebraicGeometry.Scheme.Modules.unit_comp_pushforward_map_pullbackComp_inv_app`: the unit of
  `(f ≫ g)^* ⊣ (f ≫ g)_*` through the units of `g` and `f`, and
  `AlgebraicGeometry.Scheme.Modules.unit_comp_pushforwardCongr_hom_app_pushforwardId_hom_app` the
  unit along a morphism equal to the identity;
* `pullbackPushforwardAdjunction_homEquiv_symm_homEquiv_symm_of_comm`: transposing along `r` and
  then along `t` across a commutative square `t ≫ r = l ≫ b`;
* `AlgebraicGeometry.Scheme.Modules.pushforwardToPullback`: for a section `s` of `p`, the morphism
  `p_* ⟶ s^*`, with `AlgebraicGeometry.Scheme.Modules.unit_comp_pushforwardToPullback_app`
  computing it on the unit of `p^* ⊣ p_*`;
* `pullbackObjUnitIso` identifies the pulled-back structure sheaf with the structure sheaf.
  It respects identity, composition, equality and, by `pullbackCompIsoOfCommSq_hom_app_unit_comp`,
  the comparison of a commutative square. Its lemma `pullbackObjUnitIso_inv_conj_comp`
  computes pullback of a function factored through a pulled-back module.
* `pushforwardLaxMonoidal` and `pullbackOplaxMonoidal` have structure maps
  `pushforward_ε`, `pullback_η` and `pullback_δ`. The latter is invertible by `isIso_pullback_δ`.
* `Scheme.Hom.tensorPushforwardHom` is the natural map `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)`.
  Its transpose is computed by `Scheme.Hom.homEquiv_symm_tensorPushforwardHom`.
* `pullbackBraided` gives strong symmetric monoidal pullback with unit `pullback_ε`.
* `isMonoidal_pushforwardComp_hom`, `pullback_comp_δ` and `isMonoidal_pullbackComp_hom`
  describe compatibility with composition.
* `TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ`: the tensor compatibility of
  `AlgebraicGeometry.Scheme.Modules.pullbackComp` with the composition isomorphism on the left,
  without its inverse, and `AlgebraicGeometry.Scheme.Modules.inv_δ_comp_pullbackComp_hom_app`, its
  form for invertible tensor comparisons;
* `AlgebraicGeometry.Scheme.Modules.restrictPullbackIso` identifies the restriction of `f^* M` to
  an open `W ⊆ f⁻¹ V` with the pullback of `M|_V` along `f.resLE V W e`, naturally in `M`;
* `AlgebraicGeometry.Scheme.Modules.isZero_pullback_of_isZero_restrict`: a module vanishing on an
  open pulls back to zero along morphisms with image in that open;
* `AlgebraicGeometry.Scheme.Modules.isIso_iff_of_isOpenCover`: a morphism of modules is an
  isomorphism exactly when its pullbacks to the members of an open cover are, and
  `AlgebraicGeometry.Scheme.Modules.isIso_iff_of_isOpenCover_opensRange` the same for open
  immersions whose images cover the scheme;
* `AlgebraicGeometry.Scheme.Modules.pullbackOver`: pullback read on the slice sites over `V` and
  `f⁻¹ V`, with `pullbackOverUnitIso` and `pullbackOverObjIso` comparing it with the structure
  sheaves and with the pullback of `𝒪_Y`-modules;
* `AlgebraicGeometry.Scheme.Modules.restrictOpensRangeIsoFree`: a trivialization of the
  pullback along an open immersion gives one on its open image;
* `AlgebraicGeometry.Scheme.Modules.ιFree_pullbackObjFreeIso_inv`: through Mathlib's
  `f^* 𝒪_Y^I ≅ 𝒪_X^I`, the pullback of a basis section is the basis section; multiplied by a
  global function `r`, it is the basis section multiplied by the pullback of `r`
  (`pullback_map_globalSectionsSmul_comp_ιFree_comp_pullbackObjFreeIso_hom`);
* `SheafOfModules.LocalGeneratorsData.pullback` and `SheafOfModules.QuasicoherentData.pullback`:
  local generators and quasi-coherent data carried along `f`;
* `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback`,
  `AlgebraicGeometry.Scheme.Modules.isFiniteType_pullback`,
  `AlgebraicGeometry.Scheme.Modules.isFinitePresentation_pullback` and
  `AlgebraicGeometry.Scheme.Modules.isLocallyFree_pullback`: pullback preserves quasi-coherent,
  finite type, finitely presented and locally free modules.

## References

* The Stacks Project, *Sheaves of Modules*, sections *Quasi-coherent modules*, *Modules of finite
  type*, *Modules of finite presentation* and *Locally free sheaves*.
* The canonical projection morphism is adapted from
  [QPainleve's projection formula](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/VectorBundle/ProjectionFormula.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

universe w u

noncomputable section

variable {X Y : Scheme.{u}}

/-- Mathlib's site-level pushforward along a morphism of schemes is a right adjoint. Mathlib's
statements about pullbacks of sheaves of modules ask for this by instance, while the adjunction is
recorded for `Scheme.Modules.pushforward`, which instance search does not unfold. -/
instance isRightAdjoint_sheafOfModulesPushforward (f : X ⟶ Y) :
    (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  inferInstanceAs (pushforward f).IsRightAdjoint

section Coherence

variable {Z W : Scheme.{u}}

/-- The associativity condition of the pullback pseudofunctor, on the component at a module. -/
@[reassoc]
lemma pseudofunctor_associativity_app (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (M : W.Modules) :
    (pullbackComp f (g ≫ h)).inv.app M ≫ (pullback f).map ((pullbackComp g h).inv.app M) ≫
      (pullbackComp f g).hom.app ((pullback h).obj M) ≫ (pullbackComp (f ≫ g) h).hom.app M =
      eqToHom (by simp) := by
  simpa using NatTrans.congr_app (pseudofunctor_associativity f g h) M

/-- The left unitality condition of the pullback pseudofunctor, on the component at a module. -/
@[reassoc]
lemma pseudofunctor_left_unitality_app (f : X ⟶ Y) (M : Y.Modules) :
    (pullbackComp f (𝟙 Y)).inv.app M ≫ (pullback f).map ((pullbackId Y).hom.app M) =
      eqToHom (by simp) := by
  simpa using NatTrans.congr_app (pseudofunctor_left_unitality f) M

/-- The composition comparison for `a ≫ 𝟙 B` identifies the pullback identity comparison. -/
@[reassoc]
lemma pullbackComp_id_hom {A B : Scheme.{u}} (a : A ⟶ B) (M : B.Modules) :
    (pullbackComp a (𝟙 B)).hom.app M ≫
      (pullbackCongr (Category.comp_id a)).hom.app M =
    (pullback a).map ((pullbackId B).hom.app M) := by
  apply (cancel_epi ((pullbackComp a (𝟙 B)).inv.app M)).1
  simpa only [Iso.inv_hom_id_app_assoc, pullbackCongr, eqToIso.hom, eqToHom_app]
    using (pseudofunctor_left_unitality_app a M).symm

/-- The right unitality condition of the pullback pseudofunctor, on the component at a module. -/
@[reassoc]
lemma pseudofunctor_right_unitality_app (f : X ⟶ Y) (M : Y.Modules) :
    (pullbackComp (𝟙 X) f).inv.app M ≫ (pullbackId X).hom.app ((pullback f).obj M) =
      eqToHom (by simp) := by
  simpa using NatTrans.congr_app (pseudofunctor_right_unitality f) M

/-- The two ways of identifying `f^* g^* h^* M` with `(f ≫ g ≫ h)^* M` agree. -/
@[reassoc]
lemma pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ W) (M : W.Modules) :
    (pullback f).map ((pullbackComp g h).hom.app M) ≫ (pullbackComp f (g ≫ h)).hom.app M =
      (pullbackComp f g).hom.app ((pullback h).obj M) ≫ (pullbackComp (f ≫ g) h).hom.app M ≫
        eqToHom (by simp) := by
  rw [← cancel_epi ((pullbackComp f (g ≫ h)).inv.app M ≫
    (pullback f).map ((pullbackComp g h).inv.app M))]
  simp only [Category.assoc, pseudofunctor_associativity_app_assoc, eqToHom_trans, eqToHom_refl]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app]

/-- Associativity of pullback, rearranged to pass from `(f ≫ g)^* h^* M` to `f^* (g ≫ h)^* M`. -/
@[reassoc]
lemma pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ W) (M : W.Modules) :
    (pullbackComp f g).inv.app ((pullback h).obj M) ≫
        (pullback f).map ((pullbackComp g h).hom.app M) =
      (pullbackComp (f ≫ g) h).hom.app M ≫ eqToHom (by simp) ≫
        (pullbackComp f (g ≫ h)).inv.app M := by
  rw [← cancel_epi ((pullbackComp f g).hom.app ((pullback h).obj M)),
    ← cancel_mono ((pullbackComp f (g ≫ h)).hom.app M)]
  simp [pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app]

/-- Associativity of pullback, rearranged to pass from `(f ≫ g ≫ h)^* M` to `f^* g^* h^* M`
through `(f ≫ g)^* h^* M`. -/
@[reassoc]
lemma pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ W) (M : W.Modules) :
    (pullbackComp f (g ≫ h)).inv.app M ≫ (pullback f).map ((pullbackComp g h).inv.app M) =
      eqToHom (by simp) ≫ (pullbackComp (f ≫ g) h).inv.app M ≫
        (pullbackComp f g).inv.app ((pullback h).obj M) := by
  rw [← cancel_mono ((pullbackComp f g).hom.app ((pullback h).obj M) ≫
    (pullbackComp (f ≫ g) h).hom.app M)]
  simp [pseudofunctor_associativity_app]

/-- Associativity of pullback along a factorization `f ≫ g = k`: the two composites
`f^* (g ≫ h)^* M ⟶ k^* h^* M`, through `(k ≫ h)^* M` or through `f^* g^* h^* M`, agree. The
morphism `k` is a free variable so that the equation `f ≫ g = k` can be substituted. -/
@[reassoc]
lemma pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app (f : X ⟶ Y)
    (g : Y ⟶ Z) (h : Z ⟶ W) {k : X ⟶ Z} (w : f ≫ g = k) (M : W.Modules) :
    (pullbackComp f (g ≫ h)).hom.app M ≫
        (pullbackCongr (by rw [← w, Category.assoc] : f ≫ g ≫ h = k ≫ h)).hom.app M ≫
          (pullbackComp k h).inv.app M =
      (pullback f).map ((pullbackComp g h).inv.app M) ≫
        (pullbackComp f g).hom.app ((pullback h).obj M) ≫
          (pullbackCongr w).hom.app ((pullback h).obj M) := by
  subst w
  rw [← cancel_epi ((pullback f).map ((pullbackComp g h).hom.app M)),
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [pullbackCongr]

/-- The composition isomorphism of pullback is compatible with replacing the first morphism by an
equal one. -/
@[reassoc]
lemma pullbackCongr_hom_app_comp_pullbackComp_hom_app {a b : X ⟶ Y} (p : a = b) (f : Y ⟶ Z)
    (M : Z.Modules) :
    (pullbackCongr p).hom.app ((pullback f).obj M) ≫ (pullbackComp b f).hom.app M =
      (pullbackComp a f).hom.app M ≫ eqToHom (by rw [p]) := by
  subst p
  simp [pullbackCongr]

/-- The composition isomorphism of pullback is compatible with replacing the second morphism by
an equal one. -/
@[reassoc]
lemma pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app (f : X ⟶ Y) {a b : Y ⟶ Z}
    (p : a = b) (M : Z.Modules) :
    (pullbackComp f a).inv.app M ≫ (pullback f).map ((pullbackCongr p).hom.app M) =
      eqToHom (by rw [p]) ≫ (pullbackComp f b).inv.app M := by
  subst p
  simp [pullbackCongr]

/-- The composition isomorphism of pullback is compatible with replacing the second morphism by
an equal one, in the direction from `f^* a^* M` to `(f ≫ b)^* M`. -/
@[reassoc]
lemma pullback_map_pullbackCongr_hom_app_comp_pullbackComp_hom_app (f : X ⟶ Y) {a b : Y ⟶ Z}
    (p : a = b) (M : Z.Modules) :
    (pullback f).map ((pullbackCongr p).hom.app M) ≫ (pullbackComp f b).hom.app M =
      (pullbackComp f a).hom.app M ≫ eqToHom (by rw [p]) := by
  subst p
  simp [pullbackCongr]

/-- The comparison `t^* r^* ≅ l^* b^*` of composite pullbacks around a commutative square
`t ≫ r = l ≫ b` of schemes, through `(t ≫ r)^* = (l ≫ b)^*`. -/
def pullbackCompIsoOfCommSq {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) : pullback r ⋙ pullback t ≅ pullback b ⋙ pullback l :=
  pullbackComp t r ≪≫ pullbackCongr sq.w ≪≫ (pullbackComp l b).symm

@[simp]
lemma pullbackCompIsoOfCommSq_hom_app {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (M : Z.Modules) :
    (pullbackCompIsoOfCommSq sq).hom.app M =
      (pullbackComp t r).hom.app M ≫ (pullbackCongr sq.w).hom.app M ≫
        (pullbackComp l b).inv.app M :=
  (rfl)

@[simp]
lemma pullbackCompIsoOfCommSq_inv_app {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (M : Z.Modules) :
    (pullbackCompIsoOfCommSq sq).inv.app M =
      (pullbackComp l b).hom.app M ≫ (pullbackCongr sq.w).inv.app M ≫
        (pullbackComp t r).inv.app M :=
  (rfl)

/-- **Pasting the comparisons of composite pullbacks.** For commutative squares
`t ≫ r = l ≫ b` and `b ≫ r' = l' ≫ b'`, the comparison `t^* (r ≫ r')^* ≅ (l ≫ l')^* b'^*` of
the vertically pasted square is, through the composition isomorphisms of pullback, the comparison
`t^* r^* ≅ l^* b^*` of the first square followed by the pullback along `l` of that of the second
square. -/
@[reassoc]
lemma pullbackCompIsoOfCommSq_vert_comp_hom_app {Z' W' : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W}
    {r : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ W'} {r' : Z ⟶ Z'} {b' : W' ⟶ Z'} (sq : CommSq t l r b)
    (sq' : CommSq b l' r' b') (M : Z'.Modules) :
    (pullback t).map ((pullbackComp r r').hom.app M) ≫
        (pullbackCompIsoOfCommSq (sq.vert_comp sq')).hom.app M =
      (pullbackCompIsoOfCommSq sq).hom.app ((pullback r').obj M) ≫
        (pullback l).map ((pullbackCompIsoOfCommSq sq').hom.app M) ≫
          (pullbackComp l l').hom.app ((pullback b').obj M) := by
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  -- Both sides start with `(pullbackComp t r).hom`; the associativity of the pullback
  -- pseudofunctor then moves the remaining composition isomorphisms together, leaving `eqToHom`s.
  rw [pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc, cancel_epi,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc, Iso.inv_hom_id_app,
    Category.comp_id, pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [pullbackCongr]

/-- The comparisons `pullbackCompIsoOfCommSq` are compatible with stacking squares. Given
commutative squares `a₁ ≫ t₁ = s₁ ≫ f` and `a₀ ≫ t₀ = s₀ ≫ f`, factorizations `ι' ≫ s₁ = s₀` and
`ι ≫ t₁ = t₀`, and a square `ι' ≫ a₁ = a₀ ≫ ι` joining them, the two composite isomorphisms
`ι'^* a₁^* t₁^* M ≅ s₀^* f^* M`, through the upper square or through the joining and lower squares,
agree. -/
lemma pullback_map_pullbackCompIsoOfCommSq_hom_app_comp_pullbackComp_hom_app
    {X₀ X₁ Y₀ Y₁ : Scheme.{u}} (f : X ⟶ Y) {ι' : X₀ ⟶ X₁} {s₁ : X₁ ⟶ X} {s₀ : X₀ ⟶ X}
    (hs : ι' ≫ s₁ = s₀) {ι : Y₀ ⟶ Y₁} {t₁ : Y₁ ⟶ Y} {t₀ : Y₀ ⟶ Y} (ht : ι ≫ t₁ = t₀)
    {a₁ : X₁ ⟶ Y₁} {a₀ : X₀ ⟶ Y₀} (ha : CommSq ι' a₀ a₁ ι) (h₁ : CommSq a₁ s₁ t₁ f)
    (h₀ : CommSq a₀ s₀ t₀ f) (M : Y.Modules) :
    (pullback ι').map ((pullbackCompIsoOfCommSq h₁).hom.app M) ≫
        (pullbackComp ι' s₁).hom.app ((pullback f).obj M) ≫
          (pullbackCongr hs).hom.app ((pullback f).obj M) =
      (pullbackCompIsoOfCommSq ha).hom.app ((pullback t₁).obj M) ≫
        (pullback a₀).map ((pullbackComp ι t₁).hom.app M ≫ (pullbackCongr ht).hom.app M) ≫
          (pullbackCompIsoOfCommSq h₀).hom.app M := by
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  -- Route the left side through `(ι' ≫ s₁ ≫ f)^* M`, so that both sides end in `(s₀ ≫ f)^*`.
  rw [← pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app]
  subst hs ht
  -- Both sides are now composites of composition isomorphisms, up to `eqToHom`.
  simp [pullback_map_pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc,
    pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc,
    pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [pullbackCongr]

/-- Flipping the square inverts the pullback comparison. -/
lemma pullbackCompIsoOfCommSq_inv_app_eq_flip {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ W} {d : W ⟶ Z} (h : CommSq a c b d) (M : Z.Modules) :
    (pullbackCompIsoOfCommSq h).inv.app M = (pullbackCompIsoOfCommSq h.flip).hom.app M := by
  simp only [pullbackCompIsoOfCommSq_inv_app, pullbackCompIsoOfCommSq_hom_app, pullbackCongr,
    eqToIso.inv, eqToIso.hom]

/-- The comparison for horizontally pasted squares is the composite of the two face comparisons,
with the pullbacks along the top and bottom composites identified by `pullbackComp`. -/
@[reassoc]
lemma pullbackCompIsoOfCommSq_horiz_comp_hom_app
    {A B C D E F : Scheme.{u}} {f : A ⟶ B} {f' : B ⟶ C} {g : A ⟶ D} {h : B ⟶ E}
    {h' : C ⟶ F} {i : D ⟶ E} {i' : E ⟶ F}
    (sq₁ : CommSq f g h i) (sq₂ : CommSq f' h h' i') (M : F.Modules) :
    (pullbackCompIsoOfCommSq (sq₁.horiz_comp sq₂)).hom.app M ≫
        (pullback g).map ((pullbackComp i i').inv.app M) =
      (pullbackComp f f').inv.app ((pullback h').obj M) ≫
        (pullback f).map ((pullbackCompIsoOfCommSq sq₂).hom.app M) ≫
          (pullbackCompIsoOfCommSq sq₁).hom.app ((pullback i').obj M) := by
  -- Collapse the three pullbacks along the bottom route on both sides.
  apply (cancel_mono ((pullbackComp g i).hom.app ((pullback i').obj M) ≫
    (pullbackComp (g ≫ i) i').hom.app M)).1
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  simp only [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [pullbackCongr_hom_app_comp_pullbackComp_hom_app, Iso.inv_hom_id_app_assoc]
  simp only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans]

/-- Pasting two pullback comparisons horizontally and then composing the bottom pullbacks
agrees with composing the top pullbacks first and applying the pasted comparison. -/
@[reassoc]
lemma pullbackComp_hom_app_comp_pullbackCompIsoOfCommSq_horiz_comp_hom_app
    {A B C D E F : Scheme.{u}} {f : A ⟶ B} {f' : B ⟶ C} {g : A ⟶ D} {h : B ⟶ E}
    {h' : C ⟶ F} {i : D ⟶ E} {i' : E ⟶ F}
    (sq₁ : CommSq f g h i) (sq₂ : CommSq f' h h' i') (M : F.Modules) :
    (pullbackComp f f').hom.app ((pullback h').obj M) ≫
      (pullbackCompIsoOfCommSq (sq₁.horiz_comp sq₂)).hom.app M =
    (pullback f).map ((pullbackCompIsoOfCommSq sq₂).hom.app M) ≫
      (pullbackCompIsoOfCommSq sq₁).hom.app ((pullback i').obj M) ≫
      (pullback g).map ((pullbackComp i i').hom.app M) := by
  symm
  rw [← cancel_epi ((pullbackComp f f').inv.app _), Iso.inv_hom_id_app_assoc,
    ← pullbackCompIsoOfCommSq_horiz_comp_hom_app_assoc sq₁ sq₂ M,
    ← (pullback g).map_comp, Iso.inv_hom_id_app, (pullback g).map_id, Category.comp_id]

/-- The comparison for vertically pasted squares is the composite of the two face comparisons,
with the pullbacks along the left and right composites identified by `pullbackComp`; a
rearrangement of `pullbackCompIsoOfCommSq_vert_comp_hom_app` used for the cube. -/
@[reassoc]
private lemma pullbackCompIsoOfCommSq_vert_comp_hom_app_comp_pullbackComp_inv_app
    {A B C D E F : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C} {g' : C ⟶ D} {h : B ⟶ E}
    {h' : E ⟶ F} {i : C ⟶ E} {i' : D ⟶ F}
    (sq₁ : CommSq f g h i) (sq₂ : CommSq i g' h' i') (M : F.Modules) :
    (pullbackCompIsoOfCommSq (sq₁.vert_comp sq₂)).hom.app M ≫
        (pullbackComp g g').inv.app ((pullback i').obj M) =
      (pullback f).map ((pullbackComp h h').inv.app M) ≫
        (pullbackCompIsoOfCommSq sq₁).hom.app ((pullback h').obj M) ≫
          (pullback g).map ((pullbackCompIsoOfCommSq sq₂).hom.app M) := by
  rw [← cancel_epi ((pullback f).map ((pullbackComp h h').hom.app M)),
    pullbackCompIsoOfCommSq_vert_comp_hom_app_assoc sq₁ sq₂ M]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  simp

/-- The two composites of face comparisons in a commutative cube of schemes agree on every
module over its base. -/
@[reassoc]
lemma pullbackCompIsoOfCommSq_cube_comm {S X U V W U' V' W' : Scheme.{u}}
    {i : X ⟶ S} {f : U ⟶ S} {g : V ⟶ S} {a : W ⟶ U} {b : W ⟶ V}
    {f' : U' ⟶ X} {g' : V' ⟶ X} {a' : W' ⟶ U'} {b' : W' ⟶ V'}
    {p : U' ⟶ U} {q : V' ⟶ V} {r : W' ⟶ W}
    (h : CommSq a b f g) (h' : CommSq a' b' f' g')
    (hU : CommSq p f' f i) (hV : CommSq q g' g i)
    (hA : CommSq r a' a p) (hB : CommSq r b' b q) (M : S.Modules) :
    (pullbackCompIsoOfCommSq h').hom.app ((pullback i).obj M) ≫
      (pullback b').map ((pullbackCompIsoOfCommSq hV).inv.app M) =
    (pullback a').map ((pullbackCompIsoOfCommSq hU).inv.app M) ≫
      (pullbackCompIsoOfCommSq hA).inv.app ((pullback f).obj M) ≫
        (pullback r).map ((pullbackCompIsoOfCommSq h).hom.app M) ≫
          (pullbackCompIsoOfCommSq hB).hom.app ((pullback g).obj M) := by
  -- After pasting the two pairs of side faces, both routes transport along the same diagonal.
  have hdiag : (pullbackCompIsoOfCommSq (hA.vert_comp hU)).hom.app M ≫
        (pullbackComp a' f').inv.app ((pullback i).obj M) ≫
        (pullbackCompIsoOfCommSq h').hom.app ((pullback i).obj M) =
      (pullback r).map ((pullbackCongr h.w).hom.app M) ≫
        (pullbackCompIsoOfCommSq (hB.vert_comp hV)).hom.app M ≫
        (pullbackComp b' g').inv.app ((pullback i).obj M) := by
    apply (cancel_epi ((pullbackComp r (a ≫ f)).inv.app M)).1
    apply (cancel_mono ((pullbackComp b' g').hom.app ((pullback i).obj M) ≫
      (pullbackComp (b' ≫ g') i).hom.app M)).1
    simp only [pullbackCompIsoOfCommSq_hom_app, Category.assoc]
    rw [pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc]
    simp only [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [pullbackCongr_hom_app_comp_pullbackComp_hom_app, Iso.inv_hom_id_app_assoc]
    simp only [pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans]
  have hbase : (pullback r).map ((pullbackComp a f).inv.app M) ≫
        (pullback r).map ((pullbackCompIsoOfCommSq h).hom.app M) =
      (pullback r).map ((pullbackCongr h.w).hom.app M) ≫
        (pullback r).map ((pullbackComp b g).inv.app M) := by
    simp only [← Functor.map_comp, pullbackCompIsoOfCommSq_hom_app, Iso.inv_hom_id_app_assoc]
  let A := (pullbackCompIsoOfCommSq hA).app ((pullback f).obj M)
  let F := (pullback a').mapIso ((pullbackCompIsoOfCommSq hU).app M)
  let G := (pullback b').mapIso ((pullbackCompIsoOfCommSq hV).app M)
  -- Cancel the side isomorphisms and apply the two vertical pasting laws.
  apply (cancel_epi ((pullback r).map ((pullbackComp a f).inv.app M) ≫ A.hom ≫ F.hom)).1
  apply (cancel_mono G.hom).1
  simp only [Category.assoc]
  -- Use the bundled face isomorphisms so the inverse pairs cancel directly.
  change _ ≫ A.hom ≫ F.hom ≫ _ ≫ G.inv ≫ G.hom =
    _ ≫ A.hom ≫ F.hom ≫ F.inv ≫ A.inv ≫ _ ≫ _ ≫ G.hom
  simp only [Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  dsimp only [A, F, G, Functor.mapIso_hom, Iso.app_hom]
  rw [reassoc_of% hbase,
    ← pullbackCompIsoOfCommSq_vert_comp_hom_app_comp_pullbackComp_inv_app_assoc hA hU M,
    ← pullbackCompIsoOfCommSq_vert_comp_hom_app_comp_pullbackComp_inv_app hB hV M]
  exact hdiag

/-- For a section `f` of `g`, i.e. `f ≫ g = 𝟙 X`, pulling back along `g` and then along `f` is
the identity: `f^* g^* ≅ (f ≫ g)^* = (𝟙 X)^* ≅ 𝟭`. Along an isomorphism `g`, with `f = inv g`,
this identifies `(inv g)^* g^*` with the identity. -/
def pullbackCompIsoId {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) :
    pullback g ⋙ pullback f ≅ 𝟭 X.Modules :=
  pullbackComp f g ≪≫ pullbackCongr h ≪≫ pullbackId X

@[simp]
lemma pullbackCompIsoId_hom_app {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) (M : X.Modules) :
    (pullbackCompIsoId h).hom.app M =
      (pullbackComp f g).hom.app M ≫ (pullbackCongr h).hom.app M ≫ (pullbackId X).hom.app M :=
  (rfl)

@[simp]
lemma pullbackCompIsoId_inv_app {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) (M : X.Modules) :
    (pullbackCompIsoId h).inv.app M =
      (pullbackId X).inv.app M ≫ (pullbackCongr h).inv.app M ≫ (pullbackComp f g).inv.app M :=
  (rfl)

/-- For a section `a` of `t`, the identification of `a^* t^* f^* M` with `f^* M` agrees
with the comparison induced by `a ≫ t ≫ f = f`. -/
@[reassoc]
lemma pullbackComp_inv_app_comp_pullbackCompIsoId_hom_app
    {a : X ⟶ Y} {t : Y ⟶ X} (ha : a ≫ t = 𝟙 X) (f : X ⟶ Z) (M : Z.Modules) :
    (pullbackComp a (t ≫ f)).inv.app M ≫
        (pullback a).map ((pullbackComp t f).inv.app M) ≫
          (pullbackCompIsoId ha).hom.app ((pullback f).obj M) =
      (pullbackCongr ((reassoc_of% ha) f)).hom.app M := by
  have h := pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app a t f ha M
  simp only [pullbackCompIsoId_hom_app]
  rw [← reassoc_of% h, Iso.inv_hom_id_app_assoc, pseudofunctor_right_unitality_app]
  simp [pullbackCongr]

/-- For a section `a` of `t`, the inverse identification of the iterated pullback of `M`
is the composite of the inverse pullback comparisons for `a ≫ t ≫ f = f`. -/
@[reassoc]
lemma pullbackCongr_inv_app_comp_pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
    {a : X ⟶ Y} {t : Y ⟶ X} {f : X ⟶ Z}
    (ha : a ≫ t = 𝟙 X) (M : Z.Modules) :
    (pullbackCongr ((reassoc_of% ha) f)).inv.app M ≫ (pullbackComp a (t ≫ f)).inv.app M ≫
      (pullback a).map ((pullbackComp t f).inv.app M) =
      (pullbackCompIsoId ha).inv.app ((pullback f).obj M) := by
  rw [← cancel_mono ((pullbackCompIsoId ha).hom.app ((pullback f).obj M)),
    Category.assoc, Category.assoc,
    pullbackComp_inv_app_comp_pullbackCompIsoId_hom_app ha f M]
  simp only [Iso.inv_hom_id_app, Functor.id_obj]

/-- Composing the pullback comparison of a square with a section of its left map agrees with
the pullback composition comparison along the composite section and the right map. -/
theorem pullbackCompIsoOfCommSq_section_hom_app {W X Y Z : Scheme.{u}}
    {i : W ⟶ X} {j : W ⟶ Y} {k : X ⟶ Y} {p : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (hj : j = i ≫ k) (w : CommSq k p r b) (hi : i ≫ p = 𝟙 W)
    (h : j ≫ r = b) (M : Z.Modules) :
    (pullbackCongr hj).hom.app ((pullback r).obj M) ≫
        (pullbackComp i k).inv.app ((pullback r).obj M) ≫
        (pullback i).map ((pullbackCompIsoOfCommSq w).hom.app M) ≫
        (pullbackCompIsoId hi).hom.app ((pullback b).obj M) =
      (pullbackComp j r).hom.app M ≫ (pullbackCongr h).hom.app M := by
  have hunit (a : W ⟶ W) (ha : a = 𝟙 W) :
      (pullbackComp a b).inv.app M ≫
        (pullbackCongr ha).hom.app ((pullback b).obj M) ≫
          (pullbackId W).hom.app ((pullback b).obj M) = eqToHom (by rw [ha]; simp) := by
    subst a
    have hcongr : (pullbackCongr (rfl : (𝟙 W : W ⟶ W) = 𝟙 W)).hom.app
        ((pullback b).obj M) = 𝟙 _ :=
      (eqToHom_app (congrArg pullback (rfl : (𝟙 W : W ⟶ W) = 𝟙 W)) _).trans (eqToHom_refl _ _)
    rw [hcongr]
    exact (congrArg ((pullbackComp (𝟙 W) b).inv.app M ≫ ·)
      (Category.id_comp ((pullbackId W).hom.app ((pullback b).obj M)))).trans
      (pseudofunctor_right_unitality_app b M)
  simp only [pullbackCompIsoOfCommSq_hom_app, pullbackCompIsoId_hom_app, Functor.map_comp,
    Category.assoc, pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    Iso.inv_hom_id_app_assoc, hunit (i ≫ p) hi,
    pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc]
  simp only [eqToHom_trans]
  exact congrArg ((pullbackComp j r).hom.app M ≫ ·) (eqToHom_app (congrArg pullback h) M).symm

/-- For equal sections `s = s'` of `p`, the identifications `M ≅ s^* p^* M` and `M ≅ s'^* p^* M`
agree through `s^* = s'^*`. -/
@[reassoc]
lemma pullbackCompIsoId_inv_app_pullbackCongr_hom_app {s s' : X ⟶ Y} {p : Y ⟶ X} (h : s = s')
    (hs : s ≫ p = 𝟙 X) (hs' : s' ≫ p = 𝟙 X) (M : X.Modules) :
    (pullbackCompIsoId hs).inv.app M ≫ (pullbackCongr h).hom.app ((pullback p).obj M) =
      (pullbackCompIsoId hs').inv.app M := by
  subst h
  simp [pullbackCongr]

/-- **Pulling a morphism back along a composite section.** Let `m : P ⟶ Q` be a morphism over `T`,
with structure morphisms `p : Q ⟶ T` and `p' = m ≫ p`, and let `r` be a section of `p'`, so that
`r ≫ m` is a section of `p`. Suppose that the pullback along `m` of `u : p^* M ⟶ O`, followed by
`ψ`, is `p'^* φ` followed by an isomorphism `u'`, for a morphism `φ : M ⟶ N`. Then pulling `u`
back along `r ≫ m` and following it by `r^* (ψ ≫ u'⁻¹)` gives `φ`, through the identifications
`M ≅ (r ≫ m)^* p^* M` and `r^* p'^* N ≅ N`. -/
lemma pullbackCompIsoId_inv_app_comp_pullback_map_eq {T P Q : Scheme.{u}} {r : T ⟶ P}
    {m : P ⟶ Q} {p : Q ⟶ T} {p' : P ⟶ T} (hm : m ≫ p = p') (hr : r ≫ p' = 𝟙 T)
    (hs : (r ≫ m) ≫ p = 𝟙 T) {M N : T.Modules} {O : Q.Modules} {O' : P.Modules} (φ : M ⟶ N)
    (u : (pullback p).obj M ⟶ O) (ψ : (pullback m).obj O ⟶ O') (u' : (pullback p').obj N ⟶ O')
    [IsIso u']
    (hM : (pullbackComp m p).inv.app M ≫ (pullback m).map u ≫ ψ =
      (pullbackCongr hm).hom.app M ≫ (pullback p').map φ ≫ u') :
    (pullbackCompIsoId hs).inv.app M ≫ (pullback (r ≫ m)).map u ≫
        (pullbackComp r m).inv.app O ≫ (pullback r).map (ψ ≫ inv u') ≫
          (pullbackCompIsoId hr).hom.app N = φ := by
  have h2 : (pullback m).map u ≫ ψ =
      (pullbackComp m p).hom.app M ≫ (pullbackCongr hm).hom.app M ≫ (pullback p').map φ ≫ u' := by
    rw [← hM, Iso.hom_inv_id_app_assoc]
  have h1 := (pullbackComp r m).inv.naturality u
  have h3 := (pullbackCompIsoId hr).hom.naturality φ
  dsimp only [Functor.comp_map, Functor.id_map] at h1 h3
  rw [reassoc_of% h1, ← Functor.map_comp_assoc, reassoc_of% h2, IsIso.hom_inv_id,
    Category.comp_id, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h3]
  subst hm
  simp [pullbackCongr, pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc]

/-- Under the pullback–pushforward adjunctions, the pullback composition isomorphism
corresponds to the inverse of the pushforward composition isomorphism. -/
lemma conjugateEquiv_pullbackComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (pullbackPushforwardAdjunction (f ≫ g))
      ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
      (pullbackComp f g).hom = (pushforwardComp f g).inv := by
  apply (cancel_mono (pushforwardComp f g).hom).mp
  have h := conjugateEquiv_comm (pullbackPushforwardAdjunction (f ≫ g))
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackComp f g).inv_hom_id
  rw [conjugateEquiv_pullbackComp_inv] at h
  exact h.trans (pushforwardComp f g).inv_hom_id.symm

/-- The inverse transport between pullbacks along equal morphisms corresponds under the
adjunctions to the forward transport between their pushforwards. -/
lemma conjugateEquiv_pullbackCongr_inv {f g : X ⟶ Y} (h : f = g) :
    conjugateEquiv (pullbackPushforwardAdjunction f) (pullbackPushforwardAdjunction g)
      (pullbackCongr h).inv = (pushforwardCongr h).hom := by
  subst g
  rw [pullbackCongr, eqToIso_refl, Iso.refl_inv, conjugateEquiv_id]
  apply NatTrans.ext
  funext M
  apply Scheme.Modules.hom_ext
  intro U
  simp

end Coherence

section IsIso

/-- Along an isomorphism of schemes `g`, pullback is direct image along the inverse, both being
left adjoint to direct image along `g`. -/
def _root_.AlgebraicGeometry.Scheme.Hom.pullbackIsoPushforwardInv (g : X ⟶ Y) [IsIso g] :
    pullback g ≅ pushforward (inv g) :=
  (pullbackPushforwardAdjunction g).leftAdjointUniq
    (CategoryTheory.Equivalence.mk (pushforward (inv g)) (pushforward g)
      ((pushforwardId Y).symm ≪≫ pushforwardCongr (IsIso.inv_hom_id g).symm ≪≫
        (pushforwardComp (inv g) g).symm)
      (pushforwardComp g (inv g) ≪≫ pushforwardCongr (IsIso.hom_inv_id g) ≪≫
        pushforwardId X)).toAdjunction

/-- Along an isomorphism of schemes `g`, pullback of modules is an equivalence of categories, being
restriction along the open immersion `g` (`restrictEquivalence`). -/
instance isEquivalence_pullback (g : X ⟶ Y) [IsIso g] : (pullback g).IsEquivalence := by
  have := (restrictEquivalence (asIso g)).isEquivalence_functor
  rw [restrictEquivalence_functor] at this
  have := Functor.isEquivalence_of_iso (restrictFunctorIsoPullback (asIso g).hom)
  rwa [asIso_hom] at this

end IsIso

section Unit

variable {Z : Scheme.{u}}

/-- Pullback along a morphism of schemes preserves the structure sheaf: `f^* 𝒪_Y ≅ 𝒪_X`, the
isomorphism being Mathlib's comparison `SheafOfModules.pullbackObjUnitToUnit`. -/
def pullbackObjUnitIso (f : X ⟶ Y) : (pullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  TauCeti.SheafOfModules.pullbackObjUnitIso f.toRingCatSheafHom

/-- The hom of `pullbackObjUnitIso` is Mathlib's structure sheaf comparison map. -/
@[simp]
lemma pullbackObjUnitIso_hom (f : X ⟶ Y) :
    (pullbackObjUnitIso f).hom = SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom := by
  rfl

/-- The transpose of `f^* 𝒪_Y ≅ 𝒪_X` is the map `𝒪_Y ⟶ f_* 𝒪_X` given by `f` on sections. -/
lemma pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom (f : X ⟶ Y) :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackObjUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  Equiv.apply_symm_apply _ _

/-- The map `𝒪_Z ⟶ (f ≫ g)_* 𝒪_X` given by `f ≫ g` on sections is the composite of the maps given
by `g` and by `f`. -/
lemma unitToPushforwardObjUnit_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
        (pushforward g).map (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
          (pushforwardComp f g).hom.app _ =
      SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom := by
  -- On each open, `pushforwardComp` is the identity map and the map associated to
  -- `(f ≫ g).toRingCatSheafHom` is the composite of the two maps on sections.
  ext U
  rfl

/-- The canonical restriction–pullback comparison on the structure sheaf agrees with the
canonical identification of its restriction with the structure sheaf of the open subscheme. -/
theorem restrictFunctorIsoPullback_unit {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctorIsoPullback j).hom.app
        (𝟙_ Y.Modules) ≫ (Scheme.Modules.pullbackObjUnitIso j).hom =
      (Scheme.Modules.restrictUnitIso j).hom := by
  apply ((Scheme.Modules.restrictAdjunction j).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    Scheme.Modules.restrictFunctorIsoPullback, Adjunction.unit_leftAdjointUniq_hom_app,
    ← Adjunction.homEquiv_unit,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
  rw [Adjunction.homEquiv_unit]
  ext U s
  -- Both transposes act on structure-sheaf sections by the open immersion's ring map.
  change j.app U s = (j.appIso (j ⁻¹ᵁ U)).hom
    (Y.presheaf.map (homOfLE (Set.image_preimage_subset j U.carrier)).op s)
  rw [← j.app_appIso_inv U]
  exact (Iso.inv_hom_id_apply (j.appIso (j ⁻¹ᵁ U)) (j.app U s)).symm

/-- Along an open immersion `j`, transposing `x : M ⟶ j_* N` along `j^* ⊣ j_*` and reading the
result on the restriction `M|_X ≅ j^* M` is transposing `x` along the restriction adjunction. -/
lemma restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] {M : Y.Modules} {N : X.Modules} (x : M ⟶ (pushforward j).obj N) :
    (restrictFunctorIsoPullback j).hom.app M ≫
        ((pullbackPushforwardAdjunction j).homEquiv _ _).symm x =
      ((restrictAdjunction j).homEquiv _ _).symm x := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, restrictFunctorIsoPullback,
    ← Adjunction.leftAdjointUniq_hom_app_counit (restrictAdjunction j)
      (pullbackPushforwardAdjunction j), NatTrans.naturality_assoc]

/-- Along an open immersion `j`, transposing `x : M ⟶ j_* N` along the restriction adjunction and
reading the result on `j^* M ≅ M|_X` is transposing `x` along `j^* ⊣ j_*`. -/
lemma restrictFunctorIsoPullback_inv_app_comp_homEquiv_symm {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] {M : Y.Modules} {N : X.Modules} (x : M ⟶ (pushforward j).obj N) :
    (restrictFunctorIsoPullback j).inv.app M ≫ ((restrictAdjunction j).homEquiv _ _).symm x =
      ((pullbackPushforwardAdjunction j).homEquiv _ _).symm x := by
  rw [← restrictFunctorIsoPullback_hom_app_comp_homEquiv_symm, Iso.inv_hom_id_app_assoc]

/-- Along the identity, `𝟙^* 𝒪_X ≅ 𝒪_X` is the identity isomorphism of pullback. -/
lemma pullbackObjUnitIso_id (X : Scheme.{u}) :
    (pullbackObjUnitIso (𝟙 X)).hom = (pullbackId X).hom.app _ := by
  apply ((pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom, Adjunction.homEquiv_unit,
    ← unit_conjugateEquiv Adjunction.id, conjugateEquiv_pullbackId_hom]
  -- On each open, `pushforwardId` and `(𝟙 X).toRingCatSheafHom` act as identities.
  ext U
  rfl

/-- Transposing a composite through two successive pullbacks gives the composite of the
successive adjunction transposes, followed by the pushforward composition isomorphism. -/
lemma pullbackPushforwardAdjunction_homEquiv_comp {g : Y ⟶ Z} {f : X ⟶ Y}
    {A : Z.Modules} {B : Y.Modules} {C D : X.Modules}
    (a : (pullback g).obj A ⟶ B) (b : (pullback f).obj B ⟶ C) (c : C ⟶ D) :
    (pullbackPushforwardAdjunction (f ≫ g)).homEquiv A D
      ((pullbackComp f g).inv.app A ≫ (pullback f).map a ≫ b ≫ c) =
      ((pullbackPushforwardAdjunction g).homEquiv A B a ≫
        (pushforward g).map ((pullbackPushforwardAdjunction f).homEquiv B C b ≫
          (pushforward f).map c)) ≫ (pushforwardComp f g).hom.app D := by
  rw [← Adjunction.homEquiv_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f)),
    conjugateEquiv_pullbackComp_inv]
  simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right]

/-- The isomorphism `(f ≫ g)^* 𝒪_Z ≅ 𝒪_X` is the composite of `f^* (g^* 𝒪_Z ≅ 𝒪_Y)` and
`f^* 𝒪_Y ≅ 𝒪_X`, through the composition isomorphism of pullback. -/
@[reassoc]
lemma pullbackObjUnitIso_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullbackComp f g).inv.app _ ≫ (pullback f).map (pullbackObjUnitIso g).hom ≫
      (pullbackObjUnitIso f).hom = (pullbackObjUnitIso (f ≫ g)).hom := by
  apply ((pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [← Adjunction.homEquiv_conjugateEquiv ((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)), conjugateEquiv_pullbackComp_inv,
    Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
  -- `rw` cannot rewrite `homEquiv_naturality_right` here: its instance of
  -- `SheafOfModules.unitToPushforwardObjUnit` mentions `X.ringCatSheaf` at a type that is not
  -- unfolded at instance transparency, so the step is applied as a term.
  refine (congrArg (· ≫ (pushforwardComp f g).hom.app _)
    ((pullbackPushforwardAdjunction g).homEquiv_naturality_right _ _)).trans ?_
  rw [pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
  exact (Category.assoc _ _ _).trans (unitToPushforwardObjUnit_comp f g)

/-- The composite `𝒪_X ≅ f^* 𝒪_Y ≅ f^* g^* 𝒪_Z ≅ (f ≫ g)^* 𝒪_Z` is the inverse of the
identification `(f ≫ g)^* 𝒪_Z ≅ 𝒪_X`. This is `pullbackObjUnitIso_comp` read through inverses. -/
@[reassoc]
lemma pullbackObjUnitIso_inv_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullbackObjUnitIso f).inv ≫ (pullback f).map (pullbackObjUnitIso g).inv ≫
        (pullbackComp f g).hom.app _ =
      (pullbackObjUnitIso (f ≫ g)).inv := by
  refine (Iso.inv_ext ?_).symm
  rw [← pullbackObjUnitIso_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_map_assoc, Iso.inv_hom_id_app]

/-- The pullback comparison for a reflexive equality is the identity isomorphism. -/
@[simp]
lemma pullbackCongr_refl (f : X ⟶ Y) : pullbackCongr (rfl : f = f) = Iso.refl _ :=
  (rfl)

/-- The canonical identification of a pulled-back structure sheaf is unchanged when the
scheme morphism is replaced by an equal morphism. -/
lemma pullbackObjUnitIso_congr {f g : X ⟶ Y} (hf : f = g) :
    (pullbackCongr hf).hom.app (𝟙_ Y.Modules) ≫ (pullbackObjUnitIso g).hom =
      (pullbackObjUnitIso f).hom := by
  subst g
  simp only [pullbackCongr_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]

/-- The inverse identification of a pulled-back structure sheaf is compatible with the
comparison of iterated pullback along `f`, `g` with pullback along `h = f ≫ g`. -/
@[reassoc]
lemma pullbackObjUnitIso_inv_comp_congr (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (w : f ≫ g = h) :
    (pullbackObjUnitIso f).inv ≫ (pullback f).map (pullbackObjUnitIso g).inv ≫
        (pullbackComp f g ≪≫ pullbackCongr w).hom.app (𝟙_ Z.Modules) =
      (pullbackObjUnitIso h).inv := by
  subst w
  simpa [pullbackCongr] using pullbackObjUnitIso_inv_comp f g

/-- The composition comparison on the unit followed by transport along `a ≫ b = q` and the
unit comparison for `q` agrees with the two successive unit comparisons. -/
lemma pullbackComp_pullbackCongr_unit_comp_pullbackObjUnitIso_self
    {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (q : A ⟶ C) (h : a ≫ b = q) :
    (Scheme.Modules.pullbackComp a b).hom.app (𝟙_ C.Modules) ≫
        (Scheme.Modules.pullbackCongr h).hom.app (𝟙_ C.Modules) ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom =
      (Scheme.Modules.pullback a).map (Scheme.Modules.pullbackObjUnitIso b).hom ≫
        (Scheme.Modules.pullbackObjUnitIso a).hom := by
  rw [Scheme.Modules.pullbackObjUnitIso_congr, ← Scheme.Modules.pullbackObjUnitIso_comp a b,
    Iso.hom_inv_id_app_assoc]

/-- Comparing pullbacks of the unit along two factorizations of `q` preserves their
trivializations. -/
lemma pullbackComp_pullbackCongr_unit_comp_pullbackObjUnitIso {W A B Z : Scheme.{u}} (q : W ⟶ Z)
    (r : A ⟶ Z) (s : B ⟶ Z) (a : W ⟶ A) (b : W ⟶ B)
    (ha : a ≫ r = q) (hb : b ≫ s = q) :
    ((Scheme.Modules.pullbackComp a r).hom.app (𝟙_ Z.Modules) ≫
        (Scheme.Modules.pullbackCongr ha).hom.app (𝟙_ Z.Modules)) ≫
      ((Scheme.Modules.pullbackCongr hb).inv.app (𝟙_ Z.Modules) ≫
        (Scheme.Modules.pullbackComp b s).inv.app (𝟙_ Z.Modules)) ≫
      (Scheme.Modules.pullback b).map (Scheme.Modules.pullbackObjUnitIso s).hom ≫
      (Scheme.Modules.pullbackObjUnitIso b).hom =
    (Scheme.Modules.pullback a).map (Scheme.Modules.pullbackObjUnitIso r).hom ≫
      (Scheme.Modules.pullbackObjUnitIso a).hom := by
  simp only [Category.assoc]
  rw [Scheme.Modules.pullbackObjUnitIso_comp b s,
    ← Scheme.Modules.pullbackObjUnitIso_congr hb, Iso.inv_hom_id_app_assoc,
    pullbackComp_pullbackCongr_unit_comp_pullbackObjUnitIso_self a r q ha]

/-- The comparison `a^* p^* 𝒪_Y ≅ b^* q^* 𝒪_Y` of a commutative square corresponds to the identity
of the structure sheaf. -/
lemma pullbackCompIsoOfCommSq_hom_app_unit_comp {A B T Y : Scheme.{u}} {a : T ⟶ A}
    {b : T ⟶ B} {p : A ⟶ Y} {q : B ⟶ Y} (h : CommSq a b p q) :
    (pullbackCompIsoOfCommSq h).hom.app (𝟙_ Y.Modules) ≫
        (pullback b).map (pullbackObjUnitIso q).hom =
      (pullback a).map (pullbackObjUnitIso p).hom ≫
        (pullbackObjUnitIso a).hom ≫ (pullbackObjUnitIso b).inv := by
  have h' := pullbackComp_pullbackCongr_unit_comp_pullbackObjUnitIso _ p q a b h.w rfl
  rw [← Category.assoc, Iso.eq_comp_inv, ← h', pullbackCompIsoOfCommSq_hom_app]
  simp only [pullbackCongr_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp, Category.assoc]

/-- Pulling back along `f : X ⟶ Y` a function `a ≫ b` on `Y`, factored through `g^* M`, is the
composite of the pulled-back factors, after the identifications `f^* 𝒪_Y ≅ 𝒪_X` and
`f^* g^* M ≅ h^* M` for `h = f ≫ g`. -/
@[reassoc]
lemma pullbackObjUnitIso_inv_conj_comp (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (w : f ≫ g = h)
    (M : Z.Modules) (a : 𝟙_ Y.Modules ⟶ (pullback g).obj M)
    (b : (pullback g).obj M ⟶ 𝟙_ Y.Modules) :
    (pullbackObjUnitIso f).inv ≫ (pullback f).map (a ≫ b ≫ (pullbackObjUnitIso g).inv) ≫
        (pullbackComp f g).hom.app _ ≫ (pullbackCongr w).hom.app _ =
      ((pullbackObjUnitIso f).inv ≫ (pullback f).map a ≫ (pullbackComp f g).hom.app M ≫
          (pullbackCongr w).hom.app M) ≫
        ((pullbackCongr w).inv.app M ≫ (pullbackComp f g).inv.app M ≫ (pullback f).map b ≫
            (pullbackObjUnitIso f).hom) ≫
          (pullbackObjUnitIso h).inv := by
  subst w
  rw [← pullbackObjUnitIso_inv_comp]
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_assoc]

/-- The unit of `(f ≫ g)^* ⊣ (f ≫ g)_*`, read through `(f ≫ g)^* ≅ f^* g^*`, is the unit of
`g^* ⊣ g_*` followed by `g_*` of the unit of `f^* ⊣ f_*` and `g_* f_* = (f ≫ g)_*`. -/
@[reassoc]
lemma unit_comp_pushforward_map_pullbackComp_inv_app (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
        (pushforward (f ≫ g)).map ((pullbackComp f g).inv.app M) =
      (pullbackPushforwardAdjunction g).unit.app M ≫
        (pushforward g).map ((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)) ≫
          (pushforwardComp f g).hom.app _ := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv M
  rw [conjugateEquiv_pullbackComp_inv] at h
  rw [← h, Adjunction.comp_unit_app, Category.assoc]
  rfl

/-- Transposing `x : M ⟶ f_* N`, read in `f'_* N` for `f = f'`, along `f'^* ⊣ f'_*` is transposing
`x` along `f^* ⊣ f_*`, read on `f'^* M = f^* M`. -/
lemma pullbackPushforwardAdjunction_homEquiv_symm_comp_pushforwardCongr_hom_app {f f' : X ⟶ Y}
    (e : f = f') {M : Y.Modules} {N : X.Modules} (x : M ⟶ (pushforward f).obj N) :
    ((pullbackPushforwardAdjunction f').homEquiv _ _).symm (x ≫ (pushforwardCongr e).hom.app N) =
      (pullbackCongr e).inv.app M ≫ ((pullbackPushforwardAdjunction f).homEquiv _ _).symm x := by
  subst e
  simp [pullbackCongr]

/-- Transposes along `f^* ⊣ f_*` of equal morphisms with equal data are equal. -/
theorem pullbackPushforwardAdjunction_homEquiv_symm_heq {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {M : Y.Modules} {M' : Y'.Modules} {N : X.Modules} {N' : X'.Modules}
    {x : M ⟶ (pushforward f).obj N} {x' : M' ⟶ (pushforward f').obj N'}
    (hX : X = X') (hY : Y = Y') (hf : f ≍ f') (hM : M ≍ M') (hN : N ≍ N') (hx : x ≍ x') :
    ((pullbackPushforwardAdjunction f).homEquiv M N).symm x ≍
      ((pullbackPushforwardAdjunction f').homEquiv M' N').symm x' := by
  subst hX hY
  cases hf; cases hM; cases hN; cases hx
  rfl

/-- A transpose along `f^* ⊣ f_*` is an isomorphism if a transpose of an equal morphism with equal
data is. This transports invertibility between different categories of modules, which the equality
of transposes alone does not do. -/
theorem isIso_pullbackPushforwardAdjunction_homEquiv_symm_congr {X Y X' Y' : Scheme.{u}}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {M : Y.Modules} {M' : Y'.Modules} {N : X.Modules} {N' : X'.Modules}
    {x : M ⟶ (pushforward f).obj N} {x' : M' ⟶ (pushforward f').obj N'}
    (h : IsIso (((pullbackPushforwardAdjunction f).homEquiv M N).symm x))
    (hX : X = X') (hY : Y = Y') (hf : f ≍ f') (hM : M ≍ M') (hN : N ≍ N') (hx : x ≍ x') :
    IsIso (((pullbackPushforwardAdjunction f').homEquiv M' N').symm x') := by
  subst hX hY
  cases hf; cases hM; cases hN; cases hx
  exact h

variable {W : Scheme.{u}} in
/-- **Transposing across a commutative square.** Let `t ≫ r = l ≫ b`. A morphism
`M ⟶ r_* t_* N` assembled from `x : M ⟶ b_* M'` and `y : M' ⟶ l_* N` through
`b_* l_* = (l ≫ b)_* = (t ≫ r)_* = r_* t_*` transposes, along `r` and then along `t`, to the
transpose of `x` pulled back along `l`, followed by the transpose of `y`, read through
`t^* r^* ≅ (t ≫ r)^* = (l ≫ b)^* ≅ l^* b^*`. -/
lemma pullbackPushforwardAdjunction_homEquiv_symm_homEquiv_symm_of_comm {t : W ⟶ X} {r : X ⟶ Z}
    {l : W ⟶ Y} {b : Y ⟶ Z} (sq : t ≫ r = l ≫ b) {M : Z.Modules} {M' : Y.Modules}
    {N : W.Modules} (x : M ⟶ (pushforward b).obj M') (y : M' ⟶ (pushforward l).obj N) :
    ((pullbackPushforwardAdjunction t).homEquiv _ _).symm
        (((pullbackPushforwardAdjunction r).homEquiv _ _).symm
          (x ≫ (pushforward b).map y ≫ (pushforwardComp l b).hom.app N ≫
            (pushforwardCongr sq.symm).hom.app N ≫ (pushforwardComp t r).inv.app N)) =
      (pullbackComp t r).hom.app M ≫ (pullbackCongr sq.symm).inv.app M ≫
        (pullbackComp l b).inv.app M ≫
          (pullback l).map (((pullbackPushforwardAdjunction b).homEquiv _ _).symm x) ≫
            ((pullbackPushforwardAdjunction l).homEquiv _ _).symm y := by
  -- Transposing along `g` and then along `f` is transposing along `f ≫ g`.
  have hcomp {A B : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ Z) {N' : A.Modules}
      (γ : M ⟶ (pushforward g).obj ((pushforward f).obj N')) :
      ((pullbackPushforwardAdjunction f).homEquiv _ _).symm
          (((pullbackPushforwardAdjunction g).homEquiv _ _).symm γ) =
        (pullbackComp f g).hom.app M ≫
          ((pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).symm
            (γ ≫ (pushforwardComp f g).hom.app N') := by
    rw [← Iso.app_hom, ← Iso.inv_comp_eq, Iso.app_inv, Equiv.eq_symm_apply,
      TauCeti.AlgebraicGeometry.homEquiv_pullbackComp, Adjunction.comp_homEquiv,
      Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hcomp]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc,
    pullbackPushforwardAdjunction_homEquiv_symm_comp_pushforwardCongr_hom_app,
    ← Iso.inv_hom_id_app_assoc (pullbackComp l b) M
      (((pullbackPushforwardAdjunction (l ≫ b)).homEquiv _ _).symm _),
    ← hcomp, Adjunction.homEquiv_naturality_right_symm,
    Adjunction.homEquiv_naturality_left_symm]

variable {W : Scheme.{u}} in
/-- Let `t ≫ r = l ≫ b`. If `c : M ⟶ r_* t_* N` is assembled from `x : M ⟶ b_* M'` and
`y : M' ⟶ l_* N` through `b_* l_* = (l ≫ b)_* = (t ≫ r)_* = r_* t_*`, and the transposes of `x` and
`y` are isomorphisms, then so is the transpose of `c` along `r` and then along `t`. -/
lemma isIso_homEquiv_symm_homEquiv_symm_of_comm {t : W ⟶ X} {r : X ⟶ Z}
    {l : W ⟶ Y} {b : Y ⟶ Z} (sq : t ≫ r = l ≫ b) {M : Z.Modules} {M' : Y.Modules}
    {N : W.Modules} {c : M ⟶ (pushforward r).obj ((pushforward t).obj N)}
    {x : M ⟶ (pushforward b).obj M'} {y : M' ⟶ (pushforward l).obj N}
    (hc : c = x ≫ (pushforward b).map y ≫ (pushforwardComp l b).hom.app N ≫
        (pushforwardCongr sq.symm).hom.app N ≫ (pushforwardComp t r).inv.app N)
    (hx : IsIso (((pullbackPushforwardAdjunction b).homEquiv _ _).symm x))
    (hy : IsIso (((pullbackPushforwardAdjunction l).homEquiv _ _).symm y)) :
    IsIso (((pullbackPushforwardAdjunction t).homEquiv _ _).symm
        (((pullbackPushforwardAdjunction r).homEquiv _ _).symm c)) := by
  subst hc
  rw [pullbackPushforwardAdjunction_homEquiv_symm_homEquiv_symm_of_comm sq]
  infer_instance

/-- Over an open on which a scheme morphism is an isomorphism, its pullback unit is
an isomorphism on sections. -/
theorem isIso_unit_app_app_of_isIso_morphismRestrict (π : X ⟶ Y) (M : Y.Modules)
    {U V : Y.Opens} [IsIso (π ∣_ U)] (hVU : V ≤ U) :
    IsIso (((pullbackPushforwardAdjunction π).unit.app M).app V) := by
  let a := (π ⁻¹ᵁ U).ι
  have hV : V ≤ (a ≫ π).opensRange := by
    rw [π.opensRange_preimage_ι_comp U]
    exact hVU
  have hq := isIso_unit_app_app_of_le_opensRange (a ≫ π) M hV
  have ha : π ⁻¹ᵁ V ≤ a.opensRange := by simpa [a] using π.preimage_mono hVU
  have hι := isIso_unit_app_app_of_le_opensRange a ((pullback π).obj M) ha
  have hPullback := Hom.isIso_iff_isIso_app.mp ((pullbackComp a π).app M).isIso_inv
    ((a ≫ π) ⁻¹ᵁ V)
  have hPushforward := Hom.isIso_iff_isIso_app.mp
    ((pushforwardComp a π).app ((pullback a).obj ((pullback π).obj M))).isIso_hom V
  have hc := congrArg (fun f ↦ f.app V)
    (unit_comp_pushforward_map_pullbackComp_inv_app a π M)
  simp only [Hom.comp_app, pushforward_map_app] at hc
  let unit := ((pullbackPushforwardAdjunction π).unit.app M).app V
  let comparison :=
    ((pushforward π).map ((pullbackPushforwardAdjunction a).unit.app ((pullback π).obj M)) ≫
      (pushforwardComp a π).hom.app _).app V
  have : IsIso (unit ≫ comparison) :=
    (congrArg (fun f ↦ IsIso f) hc).mp (IsIso.comp_isIso' hq hPullback)
  have : IsIso comparison := IsIso.comp_isIso' hι hPushforward
  exact IsIso.of_isIso_comp_right unit comparison

/-- The unit of the pullback-pushforward adjunction of a morphism `e` equal to the identity is the
identification `M ≅ (𝟙 X)^* M = e^* M`, read through `e_* = (𝟙 X)_* = 𝟭`. -/
lemma unit_comp_pushforwardCongr_hom_app_pushforwardId_hom_app {e : X ⟶ X} (he : e = 𝟙 X)
    (M : X.Modules) :
    (pullbackPushforwardAdjunction e).unit.app M ≫ (pushforwardCongr he).hom.app _ ≫
        (pushforwardId X).hom.app _ =
      (pullbackId X).inv.app M ≫ (pullbackCongr he.symm).hom.app M := by
  subst he
  have h := CategoryTheory.unit_conjugateEquiv Adjunction.id
    (pullbackPushforwardAdjunction (𝟙 X)) (pullbackId X).hom M
  rw [conjugateEquiv_pullbackId_hom, Adjunction.id_unit, NatTrans.id_app, Category.id_comp] at h
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  have hi := (pushforwardId X).hom.naturality ((pullbackId X).hom.app M)
  have hc := (pushforwardCongr (rfl : 𝟙 X = 𝟙 X)).hom.naturality ((pullbackId X).hom.app M)
  dsimp only [Functor.id_map] at hi hc
  rw [← cancel_mono ((pullbackId X).hom.app M), Iso.inv_hom_id_app, Category.assoc,
    Category.assoc, ← hi, ← reassoc_of% hc, ← reassoc_of% h]
  refine hom_ext _ _ fun U ↦ ?_
  simp only [Hom.comp_app, pushforwardId_inv_app_app, pushforwardCongr_hom_app_app,
    pushforwardId_hom_app_app]
  exact (Category.id_comp _).trans ((Category.comp_id _).trans (M.presheaf.map_id _))

/-- For a section `s` of `p` (`s ≫ p = 𝟙 X`), the morphism `p_* T ⟶ s^* T` obtained by applying
`p_*` to the unit `T ⟶ s_* s^* T` and identifying `p_* s_* = (s ≫ p)_* = 𝟭`. -/
def pushforwardToPullback {p : Y ⟶ X} {s : X ⟶ Y} (hs : s ≫ p = 𝟙 X) :
    pushforward p ⟶ pullback s where
  app T := (pushforward p).map ((pullbackPushforwardAdjunction s).unit.app T) ≫
    (pushforwardComp s p).hom.app _ ≫ (pushforwardCongr hs).hom.app _ ≫
      (pushforwardId X).hom.app _
  naturality T T' φ := by
    have hu := (pullbackPushforwardAdjunction s).unit.naturality φ
    have hc := (pushforwardComp s p).hom.naturality ((pullback s).map φ)
    have hc' := (pushforwardCongr hs).hom.naturality ((pullback s).map φ)
    have hi := (pushforwardId X).hom.naturality ((pullback s).map φ)
    dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj]
      at hu hc hc' hi ⊢
    simp only [Category.assoc]
    rw [← (pushforward p).map_comp_assoc, hu, Functor.map_comp_assoc, reassoc_of% hc,
      reassoc_of% hc', hi]

/-- The components of `pushforwardToPullback`. -/
lemma pushforwardToPullback_app {p : Y ⟶ X} {s : X ⟶ Y} (hs : s ≫ p = 𝟙 X) (T : Y.Modules) :
    (pushforwardToPullback hs).app T =
      (pushforward p).map ((pullbackPushforwardAdjunction s).unit.app T) ≫
        (pushforwardComp s p).hom.app _ ≫ (pushforwardCongr hs).hom.app _ ≫
          (pushforwardId X).hom.app _ :=
  (rfl)

/-- If `s` is a section of `p` (`s ≫ p = 𝟙 X`), the unit `M ⟶ p_* p^* M` followed by
`pushforwardToPullback : p_* p^* M ⟶ s^* p^* M` is the identification
`M ≅ (𝟙 X)^* M = (s ≫ p)^* M ≅ s^* p^* M`. -/
@[reassoc]
lemma unit_comp_pushforwardToPullback_app {p : Y ⟶ X} {s : X ⟶ Y} (hs : s ≫ p = 𝟙 X)
    (M : X.Modules) :
    (pullbackPushforwardAdjunction p).unit.app M ≫ (pushforwardToPullback hs).app _ =
      (pullbackId X).inv.app M ≫ (pullbackCongr hs.symm).hom.app M ≫
        (pullbackComp s p).inv.app M := by
  have hc := (pushforwardCongr hs).hom.naturality ((pullbackComp s p).inv.app M)
  have hi := (pushforwardId X).hom.naturality ((pullbackComp s p).inv.app M)
  have hu := unit_comp_pushforward_map_pullbackComp_inv_app s p M
  dsimp only [Functor.id_map, Functor.comp_obj] at hi hc hu
  rw [pushforwardToPullback_app, ← reassoc_of% hu, reassoc_of% hc, hi,
    reassoc_of% unit_comp_pushforwardCongr_hom_app_pushforwardId_hom_app hs M]

end Unit

section Monoidal

variable (f : X ⟶ Y)

/-- Pushforward of modules along a morphism of schemes is lax monoidal
(`SheafOfModules.pushforwardLaxMonoidal`): its tensor map `f_* M ⊗ f_* N ⟶ f_* (M ⊗ N)`
is induced by `m ⊗ n ↦ m ⊗ n` on sections, and its unit map `𝒪_Y ⟶ f_* 𝒪_X` is given by `f` on
sections (`pushforward_ε`). -/
instance pushforwardLaxMonoidal : (pushforward f).LaxMonoidal :=
  SheafOfModules.pushforwardLaxMonoidal f.toRingCatSheafHom

/-- Pushforward of modules along a scheme morphism respects the symmetry of tensor products. -/
instance pushforwardLaxBraided : (pushforward f).LaxBraided :=
  SheafOfModules.pushforwardLaxBraided f.toRingCatSheafHom

/-- The unit map `𝒪_Y ⟶ f_* 𝒪_X` of the pushforward of modules is given by `f` on sections. -/
@[simp]
lemma pushforward_ε :
    Functor.LaxMonoidal.ε (pushforward f) =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
  SheafOfModules.pushforward_ε f.toRingCatSheafHom

/-- Pullback of module sheaves along any scheme morphism is strong symmetric monoidal,
with comparisons inverse to the canonical oplax comparisons. -/
instance pullbackBraided : (pullback f).Braided :=
  SheafOfModules.pullbackBraided f.toRingCatSheafHom

/-- Pullback of modules along a morphism of schemes is oplax monoidal, as the left adjoint of the
lax monoidal pushforward: it carries comparison maps `f^* (M ⊗ N) ⟶ f^* M ⊗ f^* N`, and its unit
map is `pullbackObjUnitIso f` (`pullback_η`). The comparison maps are the mates of the tensor
map of pushforward (`pullback_δ`). This projection is reducible so that the monoidal functor
laws rewrite directly with these comparisons. -/
@[reducible]
instance pullbackOplaxMonoidal : (pullback f).OplaxMonoidal :=
  (pullbackBraided f).toMonoidal.toOplaxMonoidal

/-- The pullback--pushforward adjunction of modules along a morphism of schemes is compatible with
the oplax monoidal structure of pullback and the lax monoidal structure of pushforward. -/
instance isMonoidal_pullbackPushforwardAdjunction :
    (pullbackPushforwardAdjunction f).IsMonoidal :=
  SheafOfModules.isMonoidal_pullbackPushforwardAdjunction f.toRingCatSheafHom

/-- The unit map `f^* 𝒪_Y ⟶ 𝒪_X` of the pullback of modules is the isomorphism
`pullbackObjUnitIso f`. -/
@[simp]
lemma pullback_η : Functor.OplaxMonoidal.η (pullback f) = (pullbackObjUnitIso f).hom := by
  refine (SheafOfModules.pullback_η f.toRingCatSheafHom).trans ?_
  exact ((pullbackPushforwardAdjunction f).homEquiv _ _).symm_apply_eq.mpr
    (pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom f).symm

/-- The tensor map `f^* (M ⊗ N) ⟶ f^* M ⊗ f^* N` of the pullback of modules is the mate, under the
pullback--pushforward adjunction, of the composite of the units `M ⟶ f_* f^* M` and
`N ⟶ f_* f^* N` with the tensor map `f_* f^* M ⊗ f_* f^* N ⟶ f_* (f^* M ⊗ f^* N)` of
pushforward. -/
lemma pullback_δ (M N : Y.Modules) :
    Functor.OplaxMonoidal.δ (pullback f) M N =
      ((pullbackPushforwardAdjunction f).homEquiv _ _).symm
        (((pullbackPushforwardAdjunction f).unit.app M ⊗ₘ
            (pullbackPushforwardAdjunction f).unit.app N) ≫
          Functor.LaxMonoidal.μ (pushforward f) _ _) :=
  SheafOfModules.pullback_δ f.toRingCatSheafHom M N

/-- Pullback of arbitrary module sheaves along a scheme morphism preserves tensor products. -/
instance isIso_pullback_δ (M N : Y.Modules) :
    IsIso (Functor.OplaxMonoidal.δ (pullback f) M N) :=
  SheafOfModules.isIso_pullback_δ f.toRingCatSheafHom M N

/-- The canonical tensor comparison of module pullback respects symmetry, without any
flatness, finiteness or quasi-coherence hypothesis. -/
@[reassoc]
lemma pullback_map_braiding_hom_comp_δ (M N : Y.Modules) :
    (pullback f).map (β_ M N).hom ≫ Functor.OplaxMonoidal.δ (pullback f) N M =
      Functor.OplaxMonoidal.δ (pullback f) M N ≫
        (β_ ((pullback f).obj M) ((pullback f).obj N)).hom :=
  SheafOfModules.pullback_map_braiding_hom_comp_δ f.toRingCatSheafHom M N

instance : IsIso (Functor.OplaxMonoidal.η (pullback f)) := by
  rw [pullback_η]
  infer_instance

/-- The unit comparison `𝒪_X ⟶ f^* 𝒪_Y` of strong monoidal pullback is the inverse of
`pullbackObjUnitIso f`. -/
@[simp]
lemma pullback_ε : Functor.LaxMonoidal.ε (pullback f) = (pullbackObjUnitIso f).inv :=
  SheafOfModules.pullback_ε f.toRingCatSheafHom

/-- The canonical projection morphism `M ⊗ f_* N ⟶ f_* (f^* M ⊗ N)`: the adjunction unit
`M ⟶ f_* f^* M` tensored with `f_* N`, followed by the tensor comparison of `f_*`. -/
def _root_.AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom (M : Y.Modules) (N : X.Modules) :
    M ⊗ (pushforward f).obj N ⟶ (pushforward f).obj ((pullback f).obj M ⊗ N) :=
  (pullbackPushforwardAdjunction f).unit.app M ▷ (pushforward f).obj N ≫
    Functor.LaxMonoidal.μ (pushforward f) ((pullback f).obj M) N

/-- The canonical projection morphism is the adjunction unit followed by the tensor comparison of
direct image. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom_def (M : Y.Modules)
    (N : X.Modules) :
    f.tensorPushforwardHom M N =
      (pullbackPushforwardAdjunction f).unit.app M ▷ (pushforward f).obj N ≫
        Functor.LaxMonoidal.μ (pushforward f) ((pullback f).obj M) N := (rfl)

/-- The transpose of the projection morphism is the pullback tensor comparison followed
by the counit on the second factor. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.homEquiv_symm_tensorPushforwardHom (M : Y.Modules)
    (N : X.Modules) :
    ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (f.tensorPushforwardHom M N) =
      Functor.OplaxMonoidal.δ (pullback f) M ((pushforward f).obj N) ≫
        (pullback f).obj M ◁ (pullbackPushforwardAdjunction f).counit.app N := by
  let adj := pullbackPushforwardAdjunction f
  apply (adj.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  have h := adj.homEquiv_δ_comp_tensorHom_comp (𝟙 ((pullback f).obj M))
    (adj.counit.app N) (𝟙 ((pullback f).obj M ⊗ N))
  dsimp only [Functor.id_obj] at h
  have hc : adj.homEquiv ((pushforward f).obj N) N (adj.counit.app N) = 𝟙 _ := by
    rw [← adj.homEquiv_symm_id, Equiv.apply_symm_apply]
  rw [(pushforward f).map_id, Category.comp_id] at h
  simpa only [Scheme.Hom.tensorPushforwardHom_def, id_tensorHom, Category.comp_id,
    adj.homEquiv_id, hc, tensorHom_id] using h.symm

/-- The projection morphism is natural in the factor on the target scheme. -/
@[reassoc]
theorem _root_.AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom_naturality_left
    {M M' : Y.Modules} (a : M ⟶ M') (N : X.Modules) :
    a ▷ (pushforward f).obj N ≫ f.tensorPushforwardHom M' N =
      f.tensorPushforwardHom M N ≫ (pushforward f).map ((pullback f).map a ▷ N) := by
  rw [Scheme.Hom.tensorPushforwardHom_def, Scheme.Hom.tensorPushforwardHom_def, Category.assoc,
    ← comp_whiskerRight_assoc, ← (pullbackPushforwardAdjunction f).unit_naturality a,
    comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left]

/-- The projection morphism is natural in the factor on the source scheme. -/
@[reassoc]
theorem _root_.AlgebraicGeometry.Scheme.Hom.tensorPushforwardHom_naturality_right
    (M : Y.Modules) {N N' : X.Modules} (b : N ⟶ N') :
    M ◁ (pushforward f).map b ≫ f.tensorPushforwardHom M N' =
      f.tensorPushforwardHom M N ≫ (pushforward f).map ((pullback f).obj M ◁ b) := by
  rw [Scheme.Hom.tensorPushforwardHom_def, Scheme.Hom.tensorPushforwardHom_def, Category.assoc,
    whisker_exchange_assoc]
  dsimp only [Functor.comp_obj]
  rw [Functor.LaxMonoidal.μ_natural_right]

variable {Z : Scheme.{u}} (g : Y ⟶ Z)

/-- The identification `pushforward f ⋙ pushforward g ≅ pushforward (f ≫ g)` is an isomorphism of
lax monoidal functors (`SheafOfModules.isMonoidal_pushforwardComp_hom`). -/
instance isMonoidal_pushforwardComp_hom : NatTrans.IsMonoidal (pushforwardComp f g).hom :=
  SheafOfModules.isMonoidal_pushforwardComp_hom g.toRingCatSheafHom f.toRingCatSheafHom

/-- The identification `pushforward f ≅ pushforward f'` for equal morphisms `f = f'` is an
isomorphism of lax monoidal functors. -/
instance isMonoidal_pushforwardCongr_hom {f' : X ⟶ Y} (h : f = f') :
    NatTrans.IsMonoidal (pushforwardCongr h).hom := by
  subst h
  have : pushforwardCongr (rfl : f = f) = Iso.refl _ := by
    ext M U : 4
    simp
  rw [this]
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))

/-- The tensor map `(f ≫ g)^* (M ⊗ N) ⟶ (f ≫ g)^* M ⊗ (f ≫ g)^* N` of the pullback along a
composite is, through the composition isomorphism `pullbackComp f g`, the composite
`f^* g^* (M ⊗ N) ⟶ f^* (g^* M ⊗ g^* N) ⟶ f^* g^* M ⊗ f^* g^* N` of the tensor maps of the two
pullbacks. With `pullbackObjUnitIso_comp` for the unit maps, this says that `pullbackComp f g` is
an isomorphism of oplax monoidal functors. -/
lemma pullback_comp_δ (M N : Z.Modules) :
    Functor.OplaxMonoidal.δ (pullback (f ≫ g)) M N =
      (pullbackComp f g).inv.app (M ⊗ N) ≫
        (pullback f).map (Functor.OplaxMonoidal.δ (pullback g) M N) ≫
        Functor.OplaxMonoidal.δ (pullback f) _ _ ≫
        ((pullbackComp f g).hom.app M ⊗ₘ (pullbackComp f g).hom.app N) :=
  SheafOfModules.pullback_comp_δ g.toRingCatSheafHom f.toRingCatSheafHom M N

/-- The canonical composition isomorphism of module pullback is monoidal. -/
instance isMonoidal_pullbackComp_hom : NatTrans.IsMonoidal (pullbackComp f g).hom :=
  TauCeti.SheafOfModules.isMonoidal_pullbackComp_hom g.toRingCatSheafHom f.toRingCatSheafHom

instance isMonoidal_pullbackCongr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (p : f = g) :
    NatTrans.IsMonoidal (pullbackCongr p).hom := by
  subst g
  rw [pullbackCongr_refl]
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))

instance isMonoidal_pullbackCompIsoOfCommSq_hom
    {W X' Y' Z' : Scheme.{u}} {t : X' ⟶ Y'} {l : X' ⟶ W} {r : Y' ⟶ Z'} {b : W ⟶ Z'}
    (sq : CommSq t l r b) :
    NatTrans.IsMonoidal (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom := by
  have h : (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom =
      (Scheme.Modules.pullbackComp t r).hom ≫
        (Scheme.Modules.pullbackCongr sq.w).hom ≫
        (Scheme.Modules.pullbackComp l b).inv :=
    NatTrans.ext (funext fun M ↦ Scheme.Modules.pullbackCompIsoOfCommSq_hom_app sq M)
  rw [h]
  infer_instance

/-- The composition isomorphism followed by the tensor comparison for a composite pullback
agrees with the successive tensor comparisons followed by the composition isomorphisms on
both factors. This form does not involve the inverse composition isomorphism. -/
@[reassoc]
lemma _root_.TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ (M N : Z.Modules) :
    (pullbackComp f g).hom.app (M ⊗ N) ≫
        Functor.OplaxMonoidal.δ (pullback (f ≫ g)) M N =
      (pullback f).map (Functor.OplaxMonoidal.δ (pullback g) M N) ≫
        Functor.OplaxMonoidal.δ (pullback f) _ _ ≫
        ((pullbackComp f g).hom.app M ⊗ₘ (pullbackComp f g).hom.app N) := by
  rw [pullback_comp_δ, Iso.hom_inv_id_app_assoc]

/-- The inverse tensor comparisons of `f^*` and `g^*` composed with the composition isomorphism
give the inverse tensor comparison of
`(f ≫ g)^*`. This is `TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ` read through
inverses. -/
@[reassoc]
lemma inv_δ_comp_pullbackComp_hom_app (M N : Z.Modules) :
    inv (Functor.OplaxMonoidal.δ (pullback f) ((pullback g).obj M) ((pullback g).obj N)) ≫
        (pullback f).map (inv (Functor.OplaxMonoidal.δ (pullback g) M N)) ≫
          (pullbackComp f g).hom.app (M ⊗ N) =
      ((pullbackComp f g).hom.app M ⊗ₘ (pullbackComp f g).hom.app N) ≫
        inv (Functor.OplaxMonoidal.δ (pullback (f ≫ g)) M N) := by
  rw [IsIso.eq_comp_inv, Category.assoc, Category.assoc,
    TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ, ← Functor.map_comp_assoc,
    IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, IsIso.inv_hom_id_assoc]

/-- The identification of the pullbacks along equal morphisms is compatible with their tensor
comparisons `f^* (M ⊗ N) ⟶ f^* M ⊗ f^* N`. -/
@[reassoc]
lemma pullbackCongr_hom_app_comp_δ {f' : X ⟶ Y} (hf : f = f') (M N : Y.Modules) :
    (pullbackCongr hf).hom.app (M ⊗ N) ≫ Functor.OplaxMonoidal.δ (pullback f') M N =
      Functor.OplaxMonoidal.δ (pullback f) M N ≫
        ((pullbackCongr hf).hom.app M ⊗ₘ (pullbackCongr hf).hom.app N) := by
  subst hf
  simp [pullbackCongr]

end Monoidal

section Over

variable (f : X ⟶ Y)

/-- Pullback commutes with restriction to opens, naturally in the module: for opens `V ⊆ Y` and
`W ⊆ f⁻¹ V`, the restriction of `f^* M` to `W` is the pullback of `M|_V` along
`f.resLE V W e : W ⟶ V`. -/
def restrictPullbackIso (V : Y.Opens) (W : X.Opens) (e : W ≤ f ⁻¹ᵁ V) :
    pullback f ⋙ restrictFunctor W.ι ≅ restrictFunctor V.ι ⋙ pullback (f.resLE V W e) :=
  Functor.isoWhiskerLeft (pullback f) (restrictFunctorIsoPullback W.ι) ≪≫
    pullbackComp W.ι f ≪≫ pullbackCongr (f.resLE_comp_ι e).symm ≪≫
    (pullbackComp (f.resLE V W e) V.ι).symm ≪≫
    Functor.isoWhiskerRight (restrictFunctorIsoPullback V.ι).symm (pullback (f.resLE V W e))

/-- The components of `restrictPullbackIso`: both restrictions are identified with pullbacks along
the open immersions, and `W.ι ≫ f = f.resLE V W e ≫ V.ι`. -/
lemma restrictPullbackIso_hom_app (V : Y.Opens) (W : X.Opens) (e : W ≤ f ⁻¹ᵁ V) (M : Y.Modules) :
    (restrictPullbackIso f V W e).hom.app M =
      (restrictFunctorIsoPullback W.ι).hom.app ((pullback f).obj M) ≫
        (pullbackComp W.ι f).hom.app M ≫ (pullbackCongr (f.resLE_comp_ι e).symm).hom.app M ≫
        (pullbackComp (f.resLE V W e) V.ι).inv.app M ≫
        (pullback (f.resLE V W e)).map ((restrictFunctorIsoPullback V.ι).inv.app M) :=
  (rfl)

/-- **Pullback of a module vanishing on an open.** If `M|_W` is zero for an open `W` of `Y`, the
pullback of `M` along any morphism `g : X ⟶ Y` with image in `W` is zero: `g` factors through the
inclusion of `W`, and pullback preserves zero objects. -/
theorem isZero_pullback_of_isZero_restrict (M : Y.Modules) {W : Y.Opens}
    (h : IsZero (M.restrict W.ι)) (g : X ⟶ Y) (hg : Set.range g ⊆ W) :
    IsZero ((pullback g).obj M) := by
  have e : IsOpenImmersion.lift W.ι g (by simpa using hg) ≫ W.ι = g :=
    IsOpenImmersion.lift_fac _ _ _
  exact ((pullback (IsOpenImmersion.lift W.ι g _)).map_isZero
    (h.of_iso ((restrictFunctorIsoPullback W.ι).app M).symm)).of_iso
      ((pullbackCongr e).symm.app M ≪≫ ((pullbackComp _ _).app M).symm)

variable (V : Y.Opens)

/-- Pullback along `f` read on slice sites: sheaves of modules over the slice of `Y` at an open
`V` are identified with `𝒪_V`-modules, pulled back along `f ∣_ V : f⁻¹ V ⟶ V`, and read as
sheaves of modules over the slice of `X` at `f⁻¹ V`. -/
-- This composite is a left adjoint, hence preserves colimits. The unit and object isomorphisms
-- below identify its effect on the structure sheaf and on restrictions of modules.
def pullbackOver : SheafOfModules (Y.ringCatSheaf.over V) ⥤
    SheafOfModules (X.ringCatSheaf.over (f ⁻¹ᵁ V)) :=
  (overEquiv V).functor ⋙ pullback (f ∣_ V) ⋙ (overEquiv (f ⁻¹ᵁ V)).inverse

instance : (pullbackOver f V).IsLeftAdjoint := by
  unfold pullbackOver
  infer_instance

/-- Pullback read on slice sites preserves the structure sheaf. -/
def pullbackOverUnitIso :
    SheafOfModules.unit _ ≅ (pullbackOver f V).obj (SheafOfModules.unit _) :=
  (overEquiv (f ⁻¹ᵁ V)).unitIso.app _ ≪≫
    (overEquiv (f ⁻¹ᵁ V)).inverse.mapIso (pullbackObjUnitIso (f ∣_ V)).symm

/-- Pullback read on slice sites computes the restriction of the pullback: it sends `M.over V`
to `(f^* M).over (f⁻¹ V)`. -/
-- The middle composite is the component of `restrictPullbackIso f V (f ⁻¹ᵁ V) le_rfl` at `M`,
-- spelled out along `f ∣_ V` rather than transported along `Scheme.Hom.resLE_eq_morphismRestrict`:
-- with that transport, elaborating the finiteness instance for `QuasicoherentData.pullback` below
-- exceeds the maximum recursion depth.
def pullbackOverObjIso (M : Y.Modules) :
    (pullbackOver f V).obj (M.over V) ≅ ((pullback f).obj M).over (f ⁻¹ᵁ V) :=
  ((overEquiv (f ⁻¹ᵁ V)).inverse.mapIso
      ((overFunctorEquiv (f ⁻¹ᵁ V)).app _ ≪≫
        ((restrictFunctorIsoPullback (f ⁻¹ᵁ V).ι).app _ ≪≫ (pullbackComp (f ⁻¹ᵁ V).ι f).app M ≪≫
          (pullbackCongr (morphismRestrict_ι f V).symm).app M ≪≫
          ((pullbackComp (f ∣_ V) V.ι).app M).symm ≪≫
          (pullback (f ∣_ V)).mapIso ((restrictFunctorIsoPullback V.ι).app M).symm) ≪≫
        (pullback (f ∣_ V)).mapIso ((overFunctorEquiv V).app M).symm)).symm ≪≫
    ((overEquiv (f ⁻¹ᵁ V)).unitIso.app _).symm

/-- A morphism of modules is an isomorphism exactly when its pullbacks to the members of an open
cover are isomorphisms. -/
theorem isIso_iff_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) {A B : X.Modules} (φ : A ⟶ B) :
    IsIso φ ↔ ∀ i, IsIso ((pullback (U i).ι).map φ) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  refine SheafOfModules.isIso_of_coversTop ((_root_.Opens.coversTop_iff _ U).mpr hU) fun i ↦ ?_
  -- Pullback along `(U i).ι` is restriction to `U i`, which is restriction to the slice at `U i`
  -- followed by an equivalence of categories.
  have : IsIso ((restrictFunctor (U i).ι).map φ) :=
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback (U i).ι) φ).mpr (h i)
  have : IsIso ((overEquiv (U i)).functor.map (φ.over (U i))) :=
    (NatIso.isIso_map_iff (overFunctorEquiv (U i)) φ).mpr this
  exact isIso_of_reflects_iso (φ.over (U i)) (overEquiv (U i)).functor

/-- A morphism of modules is an isomorphism exactly when its pullbacks along a family of open
immersions whose images cover the scheme are isomorphisms. -/
theorem isIso_iff_of_isOpenCover_opensRange {ι : Type*} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    [∀ i, IsOpenImmersion (f i)] (hf : TopologicalSpace.IsOpenCover fun i ↦ (f i).opensRange)
    {A B : X.Modules} (φ : A ⟶ B) : IsIso φ ↔ ∀ i, IsIso ((pullback (f i)).map φ) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ (isIso_iff_of_isOpenCover hf φ).mpr fun i ↦ ?_⟩
  -- The inclusion of the image of `f i` is `f i` precomposed with an isomorphism.
  have : IsIso ((pullback (f i) ⋙ pullback (f i).isoOpensRange.inv).map φ) := by
    rw [Functor.comp_map]
    infer_instance
  exact (NatIso.isIso_map_iff (pullbackComp _ _ ≪≫
    pullbackCongr (f i).isoOpensRange_inv_comp) φ).mp this

/-- Monomorphisms of module sheaves can be checked after pullback to an open cover. -/
theorem mono_iff_of_isOpenCover {ι : Type*} {U : ι → X.Opens}
    (hU : TopologicalSpace.IsOpenCover U) {A B : X.Modules} (φ : A ⟶ B) :
    Mono φ ↔ ∀ i, Mono ((pullback (U i).ι).map φ) := by
  let F (i : ι) := pullback (U i).ι
  have hF : JointlyReflectIsomorphisms F :=
    ⟨fun f _ ↦ (isIso_iff_of_isOpenCover hU f).mpr fun i ↦ inferInstance⟩
  exact hF.jointlyReflectMonomorphisms.mono_iff φ

end Over

section Free

/-- A trivialization of the pullback of `M` along an open immersion `f` gives a trivialization of
the restriction of `M` to the open image of `f`. -/
def restrictOpensRangeIsoFree (M : Y.Modules) (f : X ⟶ Y) [IsOpenImmersion f] {I : Type u}
    (e : (pullback f).obj M ≅ SheafOfModules.free I) :
    M.restrict f.opensRange.ι ≅ SheafOfModules.free I :=
  (restrictFunctorOpensRangeIsoPullback f).app M ≪≫
    (pullback f.isoOpensRange.inv).mapIso e ≪≫
    SheafOfModules.pullbackObjFreeIso f.isoOpensRange.inv.toRingCatSheafHom I

section PullbackFree

variable (f : X ⟶ Y) {I : Type u}

/-- Through `f^* 𝒪_Y^I ≅ 𝒪_X^I`, the basis section `ιFree i` of `𝒪_X^I` is the pullback along `f`
of the basis section `ιFree i` of `𝒪_Y^I`. -/
@[reassoc]
lemma ιFree_pullbackObjFreeIso_inv (i : I) :
    SheafOfModules.ιFree i ≫ (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).inv =
      (pullbackObjUnitIso f).inv ≫ (pullback f).map (SheafOfModules.ιFree i) :=
  -- Composites with Mathlib's `ιFree` and `pullbackObjFreeIso` are not reducibly composites in
  -- `X.Modules`, so `rw [Category.assoc]` finds no match and they are rewritten by `Eq.trans`.
  (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans ((congrArg ((pullbackObjUnitIso f).inv ≫ ·)
    (SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ i)).trans
      (by rw [← pullbackObjUnitIso_hom]; exact Iso.inv_hom_id_assoc _ _))).symm

/-- Through `f^* 𝒪_Y^I ≅ 𝒪_X^I`, pulling back along `f` the basis section `ιFree i` of `𝒪_Y^I`
multiplied by a global function `r` gives the basis section `ιFree i` of `𝒪_X^I` multiplied by
the pullback of `r`. -/
@[reassoc]
lemma pullback_map_globalSectionsSmul_comp_ιFree_comp_pullbackObjFreeIso_hom (r : Γ(Y, ⊤))
    (i : I) :
    (pullback f).map (globalSectionsSmul (𝟙_ Y.Modules) r ≫ SheafOfModules.ιFree i) ≫
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom =
      (pullbackObjUnitIso f).hom ≫ globalSectionsSmul (𝟙_ X.Modules) (f.appTop r) ≫
        SheafOfModules.ιFree i := by
  -- Composites with Mathlib's `pullbackObjFreeIso` are not reducibly composites in `X.Modules`,
  -- so the first two steps are rewritten by `Eq.trans` rather than `rw`.
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·)
    (SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ i)).trans ?_
  rw [pullback_map_globalSectionsSmul, ← pullbackObjUnitIso_hom]
  exact globalSectionsSmul_naturality_assoc _ _ _

end PullbackFree

end Free

/-- Local generators of an `𝒪_Y`-module `M` on a cover `V i` of `Y`, carried along `f` to local
generators of `f^* M` on the cover `f⁻¹ (V i)` of `X`. -/
@[expose, simps I X generators]
def _root_.SheafOfModules.LocalGeneratorsData.pullback {M : Y.Modules}
    (q : SheafOfModules.LocalGeneratorsData.{w} (R := Y.ringCatSheaf) M) (f : X ⟶ Y) :
    SheafOfModules.LocalGeneratorsData.{w} (R := X.ringCatSheaf) ((pullback f).obj M) where
  I := q.I
  X i := f ⁻¹ᵁ q.X i
  coversTop := by
    have hq := (Opens.coversTop_iff _ _).mp q.coversTop
    rw [Opens.coversTop_iff, IsOpenCover, ← Scheme.Hom.preimage_iSup, hq.iSup_eq_top,
      Scheme.Hom.preimage_top]
  generators i :=
    (q.generators i).mapIso (pullbackOver f (q.X i)) (pullbackOverUnitIso f _)
      (pullbackOverObjIso f _ M)

/-- Carrying local generators along a morphism of schemes preserves finiteness. -/
instance {M : Y.Modules} (q : SheafOfModules.LocalGeneratorsData.{w} (R := Y.ringCatSheaf) M)
    [q.IsFiniteType] (f : X ⟶ Y) : (q.pullback f).IsFiniteType where
  isFiniteType i :=
    let _ := SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType (p := q) i
    SheafOfModules.GeneratingSections.isFiniteType_mapIso (q.generators i)
      (pullbackOver f (q.X i)) (pullbackOverUnitIso f _) (pullbackOverObjIso f _ M)

/-- Carrying locally free data along a morphism of schemes gives locally free data. -/
instance {M : Y.Modules} (q : SheafOfModules.LocalGeneratorsData.{w} (R := Y.ringCatSheaf) M)
    [q.IsLocallyFreeData] (f : X ⟶ Y) : (q.pullback f).IsLocallyFreeData where
  isIso i :=
    have := SheafOfModules.LocalGeneratorsData.IsLocallyFreeData.isIso (q := q) i
    SheafOfModules.GeneratingSections.isIso_mapIso_π (q.generators i)
      (pullbackOver f (q.X i)) (pullbackOverUnitIso f _) (pullbackOverObjIso f _ M)

/-- Quasi-coherent data of an `𝒪_Y`-module `M` on a cover `V i` of `Y`, carried along `f` to
quasi-coherent data of `f^* M` on the cover `f⁻¹ (V i)` of `X`. -/
-- As in Mathlib's `SheafOfModules.QuasicoherentData.pushforward`, presentations are transported
-- by `SheafOfModules.Presentation.map` along a colimit-preserving functor.
@[expose, simps I X presentation]
def _root_.SheafOfModules.QuasicoherentData.pullback {M : Y.Modules}
    (q : SheafOfModules.QuasicoherentData.{w} (R := Y.ringCatSheaf) M) (f : X ⟶ Y) :
    SheafOfModules.QuasicoherentData.{w} (R := X.ringCatSheaf) ((pullback f).obj M) where
  I := q.I
  X i := f ⁻¹ᵁ q.X i
  coversTop := (q.localGeneratorsData.pullback f).coversTop
  presentation i :=
    ((q.presentation i).map (pullbackOver f (q.X i)) (pullbackOverUnitIso f _)).ofIsIso
      (pullbackOverObjIso f _ M).hom

/-- Carrying finite quasi-coherent data along a morphism of schemes gives finite quasi-coherent
data. -/
instance {M : Y.Modules} (q : SheafOfModules.QuasicoherentData.{w} (R := Y.ringCatSheaf) M)
    [q.IsFinitePresentation] (f : X ⟶ Y) : (q.pullback f).IsFinitePresentation where
  isFinite_presentation i :=
    have := SheafOfModules.QuasicoherentData.IsFinitePresentation.isFinite_presentation (q := q) i
    SheafOfModules.instIsFiniteOfIsIso (pullbackOverObjIso f _ M).hom _

/-- The pullback of a quasi-coherent module along a morphism of schemes is quasi-coherent. -/
instance isQuasicoherent_pullback (f : X ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent] :
    ((pullback f).obj M).IsQuasicoherent :=
  ((SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := M)).some.pullback
    f).isQuasicoherent

/-- The pullback of a module of finite type along a morphism of schemes is of finite type. -/
instance isFiniteType_pullback (f : X ⟶ Y) (M : Y.Modules) [M.IsFiniteType] :
    ((pullback f).obj M).IsFiniteType := by
  obtain ⟨q, _⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData (M := M)
  exact SheafOfModules.IsFiniteType.mk (R := X.ringCatSheaf) ⟨q.pullback f, inferInstance⟩

/-- The pullback of a finitely presented module along a morphism of schemes is finitely
presented. -/
instance isFinitePresentation_pullback (f : X ⟶ Y) (M : Y.Modules) [M.IsFinitePresentation] :
    ((pullback f).obj M).IsFinitePresentation := by
  obtain ⟨q, _⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData M
  exact SheafOfModules.IsFinitePresentation.mk (R := X.ringCatSheaf) ⟨q.pullback f, inferInstance⟩

/-- The pullback of a locally free module along a morphism of schemes is locally free. -/
instance isLocallyFree_pullback (f : X ⟶ Y) (M : Y.Modules) [M.IsLocallyFree] :
    ((pullback f).obj M).IsLocallyFree := by
  obtain ⟨q, _⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData (M := M)
  exact (q.pullback f).isLocallyFree

end

end AlgebraicGeometry.Scheme.Modules
