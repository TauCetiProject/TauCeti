/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Comp
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Zero
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-!
# The map on higher direct images given by a kernel

Consider a commutative square of schemes

```
P --g'--> X
|         |
f'        f
v         v
Z --g---> Y
```

A morphism `u : g'^* M ⟶ A` of modules on `P`, for a module `M` on `X`, defines a morphism

`R^q f_* M ⟶ g_* R^q f'_* A`,

the *transform* of `u` (`CategoryTheory.CommSq.higherDirectImageTransform`). It is adjoint to
the base change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M` followed by `R^q f'_* u`.
The square need not be cartesian. The construction uses `higherDirectImageBaseChange`
and its adjoint `higherDirectImageBaseChangeTranspose` from `BaseChange.Basic`.

## Main results

* `CategoryTheory.CommSq.higherDirectImageTransform_zero_comp_map_higherDirectImageZeroIso_hom`
  identifies the degree-zero transform with the ordinary pushforward of the adjoint.
* `CategoryTheory.CommSq.map_comp_higherDirectImageTransform` and
  `CategoryTheory.CommSq.higherDirectImageTransform_comp_map`: the transform is natural in `M`
  and in `A`. It is additive in `u`
  (`CategoryTheory.CommSq.higherDirectImageTransform_sum`).
* `CategoryTheory.CommSq.higherDirectImageTransform_comp`: the transforms of two pasted squares
  compose after pushing the second transform forward along `g` and identifying the iterated
  pullbacks and pushforwards with those along the composites.
* `CategoryTheory.CommSq.pullback_map_higherDirectImageTransform_comp`: the transform commutes
  with the comparison maps of any commutative cube. This combines
  `CommSq.higherDirectImageBaseChange_cube` with the adjunction formula
  `CommSq.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map`.
* `CategoryTheory.CommSq.isIso_pullback_map_higherDirectImageTransform_iff_of_isIso`:
  if the source comparison and the composite of the two target comparisons are invertible,
  the pullback of the transform is an isomorphism if and only if the transform of the pullback
  is one.
* `CategoryTheory.CommSq.isIso_higherDirectImageTransform_iff_of_flat_of_jointlySurjective`:
  for quasi-coherent `M` and `A` and quasi-compact quasi-separated `f`, `f'` and `g`, the transform
  is an isomorphism if and only if its base changes are isomorphisms on a jointly surjective
  family of flat morphisms to `Y`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe v u

open TauCeti.AlgebraicGeometry

namespace CategoryTheory.CommSq

variable {X Y Z P : Scheme.{u}} {f : X ⟶ Y} {g : Z ⟶ Y} {f' : P ⟶ Z} {g' : P ⟶ X}

section Transform

variable (w : CommSq g' f' f g) (q : ℕ) {M M' : X.Modules} {A A' : P.Modules}

/-- The morphism `R^q f_* M ⟶ g_* R^q f'_* A` defined by a morphism `u : g'^* M ⟶ A` on the corner
of a commutative square `g' ≫ f = f' ≫ g`. It is adjoint to the base change map
`g^* R^q f_* M ⟶ R^q f'_* g'^* M` followed by `R^q f'_* u`. -/
def higherDirectImageTransform (u : (pullback g').obj M ⟶ A) :
    (f.higherDirectImage q).obj M ⟶ (pushforward g).obj ((f'.higherDirectImage q).obj A) :=
  (pullbackPushforwardAdjunction g).homEquiv _ _
    ((higherDirectImageBaseChange w.w q).app M ≫ (f'.higherDirectImage q).map u)

/-- The transform of `u` is adjoint to the base change map followed by `R^q f'_* u`. -/
@[simp]
lemma homEquiv_symm_higherDirectImageTransform (u : (pullback g').obj M ⟶ A) :
    ((pullbackPushforwardAdjunction g).homEquiv _ _).symm (higherDirectImageTransform w q u) =
      (higherDirectImageBaseChange w.w q).app M ≫ (f'.higherDirectImage q).map u := by
  rw [higherDirectImageTransform, Equiv.symm_apply_apply]

/-- The transform of `u` is the unit of `g^* ⊣ g_*`, followed by the direct image of the base change
map and of `R^q f'_* u`. -/
lemma higherDirectImageTransform_eq_unit_comp (u : (pullback g').obj M ⟶ A) :
    higherDirectImageTransform w q u =
      (pullbackPushforwardAdjunction g).unit.app ((f.higherDirectImage q).obj M) ≫
        (pushforward g).map ((higherDirectImageBaseChange w.w q).app M ≫
          (f'.higherDirectImage q).map u) := by
  rw [higherDirectImageTransform, Adjunction.homEquiv_unit]

/-- The transform of `u` is the transposed base change map followed by the direct image of
`R^q f'_* u`. -/
lemma higherDirectImageTransform_eq_transpose_comp (u : (pullback g').obj M ⟶ A) :
    higherDirectImageTransform w q u =
      (higherDirectImageBaseChangeTranspose w.w q).app M ≫
        (pushforward g).map ((f'.higherDirectImage q).map u) := by
  rw [higherDirectImageTransform, Adjunction.homEquiv_naturality_right]
  exact congrArg (· ≫ _) (homEquiv_higherDirectImageBaseChange_app w.w q M)

/-- The identity on the pulled back module gives the transpose of base change. -/
@[simp]
lemma higherDirectImageTransform_id (M : X.Modules) :
    higherDirectImageTransform w q (𝟙 ((pullback g').obj M)) =
      (higherDirectImageBaseChangeTranspose w.w q).app M := by
  simp [higherDirectImageTransform_eq_transpose_comp]

/-- The transform is natural in the module on `X`. -/
@[reassoc]
lemma map_comp_higherDirectImageTransform (φ : M ⟶ M') (u : (pullback g').obj M' ⟶ A) :
    (f.higherDirectImage q).map φ ≫ higherDirectImageTransform w q u =
      higherDirectImageTransform w q ((pullback g').map φ ≫ u) := by
  have h := (higherDirectImageBaseChange w.w q).naturality φ
  dsimp only [Functor.comp_map] at h
  rw [higherDirectImageTransform, ← Adjunction.homEquiv_naturality_left, reassoc_of% h,
    ← Functor.map_comp, higherDirectImageTransform]

/-- The transform is natural in the module on the corner. -/
@[reassoc]
lemma higherDirectImageTransform_comp_map (u : (pullback g').obj M ⟶ A) (ψ : A ⟶ A') :
    higherDirectImageTransform w q u ≫ (pushforward g).map ((f'.higherDirectImage q).map ψ) =
      higherDirectImageTransform w q (u ≫ ψ) := by
  rw [higherDirectImageTransform, ← Adjunction.homEquiv_naturality_right, Category.assoc,
    ← Functor.map_comp, higherDirectImageTransform]

/-- The transform is additive in the morphism on the corner. -/
@[simp]
lemma higherDirectImageTransform_add (u v : (pullback g').obj M ⟶ A) :
    higherDirectImageTransform w q (u + v) =
      higherDirectImageTransform w q u + higherDirectImageTransform w q v := by
  let := (pushforward f').additive_of_preserves_binary_products
  simp only [higherDirectImageTransform, Functor.map_add, Preadditive.comp_add,
    Adjunction.homAddEquiv_add]

/-- The transform, as an additive map in the morphism on the corner. -/
private def higherDirectImageTransformAddHom :
    ((pullback g').obj M ⟶ A) →+
      ((f.higherDirectImage q).obj M ⟶ (pushforward g).obj ((f'.higherDirectImage q).obj A)) :=
  AddMonoidHom.mk' (higherDirectImageTransform w q) (higherDirectImageTransform_add w q)

/-- The transform of the zero morphism is zero. For the transform in degree zero see
`higherDirectImageTransform_zero_comp_map_higherDirectImageZeroIso_hom`. -/
@[simp]
lemma higherDirectImageTransform_zero :
    higherDirectImageTransform w q (0 : (pullback g').obj M ⟶ A) = 0 :=
  map_zero (higherDirectImageTransformAddHom w q)

/-- The transform of the negative is the negative of the transform. -/
@[simp]
lemma higherDirectImageTransform_neg (u : (pullback g').obj M ⟶ A) :
    higherDirectImageTransform w q (-u) = -higherDirectImageTransform w q u :=
  map_neg (higherDirectImageTransformAddHom w q) u

/-- The transform of a finite sum is the sum of the transforms. -/
@[simp]
lemma higherDirectImageTransform_sum {ι : Type*} (s : Finset ι)
    (u : ι → ((pullback g').obj M ⟶ A)) :
    higherDirectImageTransform w q (∑ i ∈ s, u i) =
      ∑ i ∈ s, higherDirectImageTransform w q (u i) :=
  map_sum (higherDirectImageTransformAddHom w q) u s

/-- The transform of an integral multiple is the multiple of the transform. -/
@[simp]
lemma higherDirectImageTransform_zsmul (n : ℤ) (u : (pullback g').obj M ⟶ A) :
    higherDirectImageTransform w q (n • u) = n • higherDirectImageTransform w q u :=
  map_zsmul (higherDirectImageTransformAddHom w q) n u

/-- **Transforms compose.** For two squares pasted along `f' : P ⟶ Z`, the transform of
`u : g'^* M ⟶ A` followed by the pushforward along `g` of the transform of
`t : k'^* A ⟶ B`, then by `pushforwardComp k g`, is the transform along the pasted square of
`k'^* u ≫ t` precomposed with the inverse of `pullbackComp k' g'`. -/
@[reassoc]
theorem higherDirectImageTransform_comp {Z' P' : Scheme.{u}} {k : Z' ⟶ Z} {k' : P' ⟶ P}
    {f'' : P' ⟶ Z'} (v : CommSq k' f'' f' k) {B : P'.Modules} (u : (pullback g').obj M ⟶ A)
    (t : (pullback k').obj A ⟶ B) :
    higherDirectImageTransform w q u ≫ (pushforward g).map (higherDirectImageTransform v q t) ≫
        (pushforwardComp k g).hom.app _ =
      higherDirectImageTransform (v.horiz_comp w) q
        ((pullbackComp k' g').inv.app M ≫ (pullback k').map u ≫ t) := by
  have h := (higherDirectImageBaseChangeTranspose v.w q).naturality u
  have h' := (pushforwardComp k g).hom.naturality ((f''.higherDirectImage q).map
    ((pullback k').map u ≫ t))
  simp only [Functor.comp_map, Functor.comp_obj] at h h'
  simp only [higherDirectImageTransform_eq_transpose_comp, Category.assoc,
    CommSq.higherDirectImageBaseChangeTranspose_horiz_comp w v]
  rw [← Functor.map_comp_assoc, reassoc_of% h]
  simp only [Functor.map_comp, Category.assoc] at h' ⊢
  have hi := (pushforwardComp k g).hom.naturality ((f''.higherDirectImage q).map
    ((pullbackComp k' g').inv.app M))
  simp only [Functor.comp_map, Functor.comp_obj] at hi
  rw [h', ← reassoc_of% hi]
  simp only [← Functor.map_comp_assoc]
  simp

end Transform

/-- In degree zero the transform of `u : g'^* M ⟶ A` is obtained by applying `f_*` to its
adjoint `M ⟶ g'_* A` and identifying `f_* g'_*` with `g_* f'_*` using the square. -/
@[reassoc]
theorem higherDirectImageTransform_zero_comp_map_higherDirectImageZeroIso_hom
    (w : CommSq g' f' f g) {M : X.Modules} {A : P.Modules}
    (u : (pullback g').obj M ⟶ A) :
    higherDirectImageTransform w 0 u ≫ (pushforward g).map (f'.higherDirectImageZeroIso.hom.app A) =
      f.higherDirectImageZeroIso.hom.app M ≫
        (pushforward f).map ((pullbackPushforwardAdjunction g').homEquiv _ _ u) ≫
        ((pushforwardComp g' f).hom ≫ (pushforwardCongr w.w).hom ≫
          (pushforwardComp f' g).inv).app A := by
  rw [higherDirectImageTransform_eq_transpose_comp, Category.assoc, ← Functor.map_comp]
  rw [f'.higherDirectImageZeroIso.hom.naturality, Functor.map_comp]
  rw [w.higherDirectImageBaseChangeTranspose_zero_app_comp_map_higherDirectImageZeroIso_hom_assoc]
  rw [Adjunction.homEquiv_unit, unit_comp_pushforward_map_pushforwardBaseChange_app]
  let τ := (pushforwardComp g' f).hom ≫ (pushforwardCongr w.w).hom ≫
    (pushforwardComp f' g).inv
  have hn := τ.naturality u
  dsimp only [Functor.comp_map] at hn
  rw [Adjunction.homEquiv_unit, Functor.map_comp]
  rw [Category.assoc, Category.assoc, ← hn]

/-! ### Base change -/

section BaseChange

variable {X₁ Y₁ Z₁ P₁ : Scheme.{u}} {a : X₁ ⟶ X} {h : Y₁ ⟶ Y} {c : Z₁ ⟶ Z} {b : P₁ ⟶ P}
  {f₁ : X₁ ⟶ Y₁} {g₁ : Z₁ ⟶ Y₁} {f₁' : P₁ ⟶ Z₁} {g₁' : P₁ ⟶ X₁}

/-- In any commutative cube, pulling back the transform of `u` along `h : Y₁ ⟶ Y` and then applying
the comparisons for `g` and `f'` agrees with applying the comparison for `f` and then transforming
the pullback of `u` along `b`, with its source identified by `wa`. The faces need not be cartesian
and the comparison maps need not be invertible. -/
@[reassoc]
theorem pullback_map_higherDirectImageTransform_comp (w : CommSq g' f' f g)
    (w₁ : CommSq g₁' f₁' f₁ g₁) (wX : CommSq a f₁ f h) (wZ : CommSq g₁ c h g)
    (wP : CommSq b f₁' f' c) (wa : CommSq g₁' b a g') (q : ℕ) {M : X.Modules} {A : P.Modules}
    (u : (pullback g').obj M ⟶ A) :
    (pullback h).map (higherDirectImageTransform w q u) ≫
        (pushforwardBaseChange wZ.flip).app ((f'.higherDirectImage q).obj A) ≫
          (pushforward g₁).map ((higherDirectImageBaseChange wP.w q).app A) =
      (higherDirectImageBaseChange wX.w q).app M ≫
        higherDirectImageTransform w₁ q
          ((pullbackCompIsoOfCommSq wa).hom.app M ≫ (pullback b).map u) := by
  have h₁ := (higherDirectImageBaseChange wP.w q).naturality u
  dsimp only [Functor.comp_map] at h₁
  unfold higherDirectImageTransform
  refine Eq.trans ?_ ((pullbackPushforwardAdjunction g₁).homEquiv_naturality_left
    ((higherDirectImageBaseChange wX.w q).app M) _)
  rw [← Category.assoc,
    ← wZ.homEquiv_pullbackCompIsoOfCommSq_hom_app_comp_pullback_map,
    ← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, h₁]
  rw [← higherDirectImageBaseChange_cube_assoc w w₁ wX wZ wP wa q M]

/-- In a commutative cube, suppose the comparison for `f` on `M` is invertible. Suppose also
that the comparison for `g` on `R^q f'_* A` followed by the pushforward along `g₁` of the comparison
for `f'` on `A` is invertible.
Then the pullback of the transform is an isomorphism if and only if the transform of the pullback
is one. -/
theorem isIso_pullback_map_higherDirectImageTransform_iff_of_isIso (w : CommSq g' f' f g)
    (w₁ : CommSq g₁' f₁' f₁ g₁) (wX : CommSq a f₁ f h) (wZ : CommSq g₁ c h g)
    (wP : CommSq b f₁' f' c) (wa : CommSq g₁' b a g') (q : ℕ) {M : X.Modules} {A : P.Modules}
    (u : (pullback g').obj M ⟶ A)
    [IsIso ((higherDirectImageBaseChange wX.w q).app M)]
    [IsIso ((pushforwardBaseChange wZ.flip).app ((f'.higherDirectImage q).obj A) ≫
      (pushforward g₁).map ((higherDirectImageBaseChange wP.w q).app A))] :
    IsIso ((pullback h).map (higherDirectImageTransform w q u)) ↔
      IsIso (higherDirectImageTransform w₁ q
        ((pullbackCompIsoOfCommSq wa).hom.app M ≫ (pullback b).map u)) := by
  rw [← isIso_comp_right_iff _ ((pushforwardBaseChange wZ.flip).app _ ≫
      (pushforward g₁).map ((higherDirectImageBaseChange wP.w q).app A)),
    ← isIso_comp_left_iff ((higherDirectImageBaseChange wX.w q).app M)
      (higherDirectImageTransform w₁ q _)]
  rw [pullback_map_higherDirectImageTransform_comp w w₁ wX wZ wP wa q u]

variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
  [QuasiCompact g] [QuasiSeparated g]

/-- For quasi-coherent `M` and `A` and quasi-compact quasi-separated `f`, `f'` and `g`, after a flat
base change `h : Y₁ ⟶ Y` the pullback of the transform is an isomorphism if and only if the
transform of the pullback is one. -/
theorem isIso_pullback_map_higherDirectImageTransform_iff [Flat h] (w : CommSq g' f' f g)
    (w₁ : CommSq g₁' f₁' f₁ g₁) (HX : IsPullback a f₁ f h) (HZ : IsPullback c g₁ g h)
    (HP : IsPullback b f₁' f' c) (wa : CommSq g₁' b a g') (q : ℕ) {M : X.Modules} {A : P.Modules}
    [M.IsQuasicoherent] [A.IsQuasicoherent] (u : (pullback g').obj M ⟶ A) :
    IsIso ((pullback h).map (higherDirectImageTransform w q u)) ↔
      IsIso (higherDirectImageTransform w₁ q
        ((pullbackCompIsoOfCommSq wa).hom.app M ≫ (pullback b).map u)) := by
  have : Flat c := MorphismProperty.of_isPullback HZ.flip inferInstance
  have := HX.isIso_higherDirectImageBaseChange_app q M
  have := HP.isIso_higherDirectImageBaseChange_app q A
  have := isIso_pushforwardBaseChange_app HZ ((f'.higherDirectImage q).obj A)
  exact isIso_pullback_map_higherDirectImageTransform_iff_of_isIso w w₁ HX.toCommSq
    HZ.toCommSq.flip HP.toCommSq wa q u

/-- For quasi-coherent `M` and `A` and quasi-compact quasi-separated `f`, `f'` and `g`, the
transform is an isomorphism if and only if its base changes are isomorphisms on a jointly
surjective family of flat morphisms `hᵢ : Y₁ᵢ ⟶ Y`. -/
theorem isIso_higherDirectImageTransform_iff_of_flat_of_jointlySurjective
    (w : CommSq g' f' f g)
    {ι : Type v} {X₁ Y₁ Z₁ P₁ : ι → Scheme.{u}}
    {a : ∀ i, X₁ i ⟶ X} {h : ∀ i, Y₁ i ⟶ Y} {c : ∀ i, Z₁ i ⟶ Z} {b : ∀ i, P₁ i ⟶ P}
    {f₁ : ∀ i, X₁ i ⟶ Y₁ i} {g₁ : ∀ i, Z₁ i ⟶ Y₁ i} {f₁' : ∀ i, P₁ i ⟶ Z₁ i}
    {g₁' : ∀ i, P₁ i ⟶ X₁ i} [∀ i, Flat (h i)] (hh : ∀ y, ∃ i, y ∈ Set.range (h i))
    (w₁ : ∀ i, CommSq (g₁' i) (f₁' i) (f₁ i) (g₁ i))
    (HX : ∀ i, IsPullback (a i) (f₁ i) f (h i)) (HZ : ∀ i, IsPullback (c i) (g₁ i) g (h i))
    (HP : ∀ i, IsPullback (b i) (f₁' i) f' (c i)) (wa : ∀ i, CommSq (g₁' i) (b i) (a i) g') (q : ℕ)
    {M : X.Modules} {A : P.Modules} [M.IsQuasicoherent] [A.IsQuasicoherent]
    (u : (pullback g').obj M ⟶ A) :
    IsIso (higherDirectImageTransform w q u) ↔ ∀ i, IsIso (higherDirectImageTransform (w₁ i) q
      ((pullbackCompIsoOfCommSq (wa i)).hom.app M ≫ (pullback (b i)).map u)) := by
  rw [(jointlyFaithful_pullback_of_flat h hh).jointlyReflectsIsomorphisms.isIso_iff]
  exact forall_congr' fun i ↦ isIso_pullback_map_higherDirectImageTransform_iff w (w₁ i)
    (HX i) (HZ i) (HP i) (wa i) q u

end BaseChange

end CategoryTheory.CommSq
