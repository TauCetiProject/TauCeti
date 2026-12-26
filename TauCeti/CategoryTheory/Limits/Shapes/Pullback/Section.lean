/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair

/-!
# Base change of the second factor of a pullback, and sections

Fix `π : Y ⟶ S`. A morphism `k : T' ⟶ T` with `k ≫ a = a'` induces the base-change morphism

```
pullback.mapSnd π a a' k hk : pullback π a' ⟶ pullback π a
```

which is the identity on the first factor `Y` and `k` on the second. A lift `s : T ⟶ Y` of
`a : T ⟶ S` through `π` induces a section `pullbackSection π a s hs : T ⟶ pullback π a` of the
second projection `pullback.snd π a`, with first projection `s`.

When `s = a ≫ σ` for a section `σ` of `π`, `pullbackSection π a s hs` is the section underlying
`CategoryTheory.SplitEpi.pullback`.

## Main definitions

* `CategoryTheory.Limits.pullback.mapSnd`: the morphism `pullback π a' ⟶ pullback π a` induced
  by a morphism `k : T' ⟶ T` over `S`.
* `CategoryTheory.Limits.pullbackSection`: the section of `pullback.snd π a` induced by a lift of
  `a` through `π`.

## Main results

* `CategoryTheory.Limits.pullback.mapSnd_id` and `CategoryTheory.Limits.pullback.mapSnd_comp`:
  `pullback.mapSnd` preserves identities and composition.
* `CategoryTheory.Limits.pullback.isKernelPair_mapSnd`: base change of the second factor along
  a kernel pair of `p : T ⟶ S` is a kernel pair of `pullback.fst π p : Y ×_S T ⟶ Y`.
* `CategoryTheory.IsKernelPair.of_isPullback`: the kernel pair of a base change is the base change
  of the kernel pair, for arbitrary pullback squares.
* `CategoryTheory.Limits.pullbackSection_comp_mapSnd`: `pullbackSection` is natural across
  `pullback.mapSnd`.
* `CategoryTheory.IsPullback.comp_slice_eq_comp_slice`: in a product `X ×_S B` with sections `x₀`
  and `b₀` of the factors, the slices through `b₀` and through `x₀` meet at `(x₀, b₀)`.

## Provenance

`pullback.mapSnd`, `pullbackSection` and their lemmas generalise declarations of AINTLIB
(`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit `c3415f32a313e19ace43e05479aeaa0d56ca287a`,
file `projects/ModularCurves/ModularCurves/Picard/RelativePic.lean`:
`AlgebraicGeometry.Scheme.Modules.baseChangeMap`, `baseChangeMap_id`, `baseChangeMap_comp`,
`baseChangeZero`, `baseChangeZero_snd`, and `baseChangeZero_baseChangeMap`. There the category is
that of schemes and the section is induced by a section of `π`; here the category is arbitrary
and the section is induced by any lift of `a` through `π`.
-/

public section

namespace CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] {Y S T T' T'' : C}

/-- Base change of the second factor along `k : T' ⟶ T` with `k ≫ a = a'`: the morphism
`pullback π a' ⟶ pullback π a` that is the identity on the first factor `Y` and `k` on the second,
namely `pullback.map` with identities on `Y` and `S`. -/
noncomputable def pullback.mapSnd (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T)
    (hk : k ≫ a = a') [HasPullback π a] [HasPullback π a'] : pullback π a' ⟶ pullback π a :=
  pullback.map π a' π a (𝟙 Y) k (𝟙 S) (by simp) (by simp [hk])

/-- Changing the second factor is the general pullback map with identities on the first factor
and on the base. -/
theorem pullback.mapSnd_def (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T)
    (hk : k ≫ a = a') [HasPullback π a] [HasPullback π a'] :
    pullback.mapSnd π a a' k hk =
      pullback.map π a' π a (𝟙 Y) k (𝟙 S) (by simp) (by simp [hk]) :=
  (rfl)

/-- Base change of the second factor is the identity on the first factor `Y`: it commutes with
the first projections. -/
@[reassoc (attr := simp)]
theorem pullback.mapSnd_fst (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T) (hk : k ≫ a = a')
    [HasPullback π a] [HasPullback π a'] :
    pullback.mapSnd π a a' k hk ≫ pullback.fst π a = pullback.fst π a' := by
  simp [pullback.mapSnd]

/-- Base change of the second factor along `k` is `k` on second factors: followed by the second
projection of `pullback π a`, it is the second projection of `pullback π a'` followed by `k`. -/
@[reassoc (attr := simp)]
theorem pullback.mapSnd_snd (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T) (hk : k ≫ a = a')
    [HasPullback π a] [HasPullback π a'] :
    pullback.mapSnd π a a' k hk ≫ pullback.snd π a = pullback.snd π a' ≫ k := by
  simp [pullback.mapSnd]

/-- Base change of the second factor along the identity is the identity. -/
@[simp]
theorem pullback.mapSnd_id (π : Y ⟶ S) (a : T ⟶ S) [HasPullback π a] :
    pullback.mapSnd π a a (𝟙 T) (by simp) = 𝟙 (pullback π a) := by
  rw [pullback.mapSnd, pullback.map_id]

/-- Base change of the second factor is compatible with composition: base change along
`l : T'' ⟶ T'` followed by base change along `k : T' ⟶ T` is base change along `l ≫ k`. -/
@[reassoc (attr := simp)]
theorem pullback.mapSnd_comp (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (a'' : T'' ⟶ S) (k : T' ⟶ T)
    (hk : k ≫ a = a') (l : T'' ⟶ T') (hl : l ≫ a' = a'') [HasPullback π a] [HasPullback π a']
    [HasPullback π a''] :
    pullback.mapSnd π a' a'' l hl ≫ pullback.mapSnd π a a' k hk =
      pullback.mapSnd π a a'' (l ≫ k) (by rw [Category.assoc, hk, hl]) := by
  ext <;> simp

/-- Base change of the second factor along a kernel pair `a₁ a₂ : T' ⟶ T` of `p : T ⟶ S` is a
kernel pair of the first projection `Y ×_S T ⟶ Y`. This is `IsKernelPair.pullback` stated with
`pullback.mapSnd`; for the two projections `T ×_S T ⟶ T`, apply it to
`IsKernelPair.of_hasPullback p`. -/
theorem pullback.isKernelPair_mapSnd (π : Y ⟶ S) {p : T ⟶ S} {a₁ a₂ : T' ⟶ T}
    (h : IsKernelPair p a₁ a₂) [HasPullback π p] [HasPullback π (a₁ ≫ p)] :
    IsKernelPair (pullback.fst π p) (pullback.mapSnd π p _ a₁ rfl)
      (pullback.mapSnd π p _ a₂ h.w.symm) :=
  h.pullback π

/-- **The kernel pair of a base change is the base change of the kernel pair.** Let `p' : X' ⟶ Y'`
be the base change of `p : X ⟶ Y` along `v : Y' ⟶ Y`, with projection `u : X' ⟶ X`, and let `(a, b)`
be a kernel pair of `p`. Let `a' b' : R' ⟶ X'` lie over `a` and `b` along `ρ : R' ⟶ R` and be
equalized by `p'`. If `R'` is the pullback of `a` and `u`, then `(a', b')` is a kernel pair of `p'`.
Mathlib's `IsKernelPair.pullback` is the case of the chosen pullbacks. -/
theorem _root_.CategoryTheory.IsKernelPair.of_isPullback {X Y X' Y' R R' : C} {p : X ⟶ Y}
    {p' : X' ⟶ Y'} {u : X' ⟶ X} {v : Y' ⟶ Y} {a b : R ⟶ X} {a' b' : R' ⟶ X'} {ρ : R' ⟶ R}
    (hk : IsKernelPair p a b) (hp : IsPullback u p' p v) (ha : IsPullback ρ a' a u)
    (hb : b' ≫ u = ρ ≫ b) (w : a' ≫ p' = b' ≫ p') : IsKernelPair p' a' b' := by
  refine (IsPullback.of_right ?_ w.symm hp).flip
  rw [hb, ← hp.w]
  exact ha.paste_horiz hk.flip

/-- The section of `pullback.snd π a` induced by a lift `s` of `a` through `π`: its first
projection is `s` and its second projection is the identity of `T`. -/
noncomputable def pullbackSection (π : Y ⟶ S) (a : T ⟶ S) (s : T ⟶ Y) (hs : s ≫ π = a)
    [HasPullback π a] : T ⟶ pullback π a :=
  pullback.lift s (𝟙 T) (by simp [hs])

/-- The first projection of the section induced by a lift `s` is `s`. -/
@[reassoc (attr := simp)]
theorem pullbackSection_fst (π : Y ⟶ S) (a : T ⟶ S) (s : T ⟶ Y) (hs : s ≫ π = a) [HasPullback π a] :
    pullbackSection π a s hs ≫ pullback.fst π a = s :=
  pullback.lift_fst _ _ _

/-- The section induced by a lift is a section of the second projection. -/
@[reassoc (attr := simp)]
theorem pullbackSection_snd (π : Y ⟶ S) (a : T ⟶ S) (s : T ⟶ Y) (hs : s ≫ π = a) [HasPullback π a] :
    pullbackSection π a s hs ≫ pullback.snd π a = 𝟙 T :=
  pullback.lift_snd _ _ _

/-- Naturality of `pullbackSection` across `pullback.mapSnd`: base change along `k` carries the
section induced by the lift `k ≫ s` of `a'` to `k` followed by the section induced by `s`. -/
@[reassoc]
theorem pullbackSection_comp_mapSnd (π : Y ⟶ S) (a : T ⟶ S) (a' : T' ⟶ S) (k : T' ⟶ T)
    (hk : k ≫ a = a') (s : T ⟶ Y) (hs : s ≫ π = a) [HasPullback π a] [HasPullback π a'] :
    pullbackSection π a' (k ≫ s) (by rw [Category.assoc, hs, hk]) ≫ pullback.mapSnd π a a' k hk =
      k ≫ pullbackSection π a s hs := by
  ext <;> simp

end CategoryTheory.Limits

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category C] {X B P S : C} {pX : P ⟶ X} {π : P ⟶ B} {f : X ⟶ S}
  {b : B ⟶ S}

/-- In a product `P = X ×_S B` with sections `x₀` of `X` and `b₀` of `B`, the slices
`sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)` pass through the same base point `(x₀, b₀)`. -/
theorem comp_slice_eq_comp_slice (H : IsPullback pX π f b) {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B) {x₀ : S ⟶ X}
    (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _) (hb₀ : b₀ ≫ b = 𝟙 _) :
    x₀ ≫ sX = b₀ ≫ sB := H.hom_ext
  (by rw [Category.assoc, Category.assoc, hsX, hsBx, reassoc_of% hb₀, Category.comp_id])
  (by rw [Category.assoc, Category.assoc, hsXb, hsB, reassoc_of% hx₀, Category.comp_id])

end CategoryTheory.IsPullback
