/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import Mathlib.CategoryTheory.EquivalenceRelation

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
* `CategoryTheory.IsKernelPair.pullbackLift`: kernel pairs of maps between fibre products.
* `CategoryTheory.IsKernelPair.of_isPullback`: the kernel pair of a base change is the base change
  of the kernel pair, for arbitrary pullback squares.
* `CategoryTheory.Limits.pullbackSection_comp_mapSnd`: `pullbackSection` is natural across
  `pullback.mapSnd`.
* `CategoryTheory.CommSq.section_comp_eq_id_of_slice`: if `X ⟶ S` is an epimorphism and
  the slice `x ↦ (x, b₀)` is a section of `X ×_S B ⟶ X`, then `b₀` is a section of `B`.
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

/-- The kernel pair of the induced map between fibre products is the fibre product of the
two kernel pairs over a jointly monic pair. -/
theorem _root_.CategoryTheory.IsKernelPair.pullbackLift {A₁ A₂ X₁ X₂ B Z W R₁ R₂ V R : C}
    {p₁ : A₁ ⟶ X₁} {p₂ : A₂ ⟶ X₂} {f₁ : X₁ ⟶ Z} {f₂ : X₂ ⟶ Z}
    {b₁ : A₁ ⟶ B} {b₂ : A₂ ⟶ B} {g₁ : W ⟶ A₁} {g₂ : W ⟶ A₂}
    {t₁ s₁ : R₁ ⟶ A₁} {t₂ s₂ : R₂ ⟶ A₂} {tV sV : V ⟶ B} [JointlyMono₂ tV sV]
    {r₁ : R₁ ⟶ V} {r₂ : R₂ ⟶ V} {ρ₁ : R ⟶ R₁} {ρ₂ : R ⟶ R₂} {t' s' : R ⟶ W}
    [HasPullback f₁ f₂] (k₁ : IsKernelPair p₁ t₁ s₁) (k₂ : IsKernelPair p₂ t₂ s₂)
    (hW : IsPullback g₁ g₂ b₁ b₂) (hR : IsPullback ρ₁ ρ₂ r₁ r₂)
    (ht₁ : r₁ ≫ tV = t₁ ≫ b₁) (ht₂ : r₂ ≫ tV = t₂ ≫ b₂)
    (hs₁ : r₁ ≫ sV = s₁ ≫ b₁) (hs₂ : r₂ ≫ sV = s₂ ≫ b₂)
    (ht'₁ : t' ≫ g₁ = ρ₁ ≫ t₁) (ht'₂ : t' ≫ g₂ = ρ₂ ≫ t₂)
    (hs'₁ : s' ≫ g₁ = ρ₁ ≫ s₁) (hs'₂ : s' ≫ g₂ = ρ₂ ≫ s₂)
    (w : (g₁ ≫ p₁) ≫ f₁ = (g₂ ≫ p₂) ≫ f₂) :
    IsKernelPair (pullback.lift (g₁ ≫ p₁) (g₂ ≫ p₂) w) t' s' := by
  refine IsPullback.mk' (pullback.hom_ext ?_ ?_) (fun X m m' ht hs ↦ ?_) (fun X x y h ↦ ?_)
  · simp [reassoc_of% ht'₁, reassoc_of% hs'₁, k₁.w]
  · simp [reassoc_of% ht'₂, reassoc_of% hs'₂, k₂.w]
  · refine hR.hom_ext (k₁.hom_ext ?_ ?_) (k₂.hom_ext ?_ ?_)
    · simpa only [Category.assoc, ht'₁] using ht =≫ g₁
    · simpa only [Category.assoc, hs'₁] using hs =≫ g₁
    · simpa only [Category.assoc, ht'₂] using ht =≫ g₂
    · simpa only [Category.assoc, hs'₂] using hs =≫ g₂
  · have h₁ : (x ≫ g₁) ≫ p₁ = (y ≫ g₁) ≫ p₁ := by
      simpa using h =≫ pullback.fst _ _
    have h₂ : (x ≫ g₂) ≫ p₂ = (y ≫ g₂) ≫ p₂ := by
      simpa using h =≫ pullback.snd _ _
    let l₁ := IsPullback.lift k₁ _ _ h₁
    let l₂ := IsPullback.lift k₂ _ _ h₂
    have hl : l₁ ≫ r₁ = l₂ ≫ r₂ := by
      refine JointlyMono₂.right_cancellation (p₁ := tV)
        (p₂ := sV) _ _ ?_ ?_
      · simp only [l₁, l₂, Category.assoc, ht₁, ht₂]
        simp only [IsPullback.lift_fst_assoc, Category.assoc, hW.w]
      · simp only [l₁, l₂, Category.assoc, hs₁, hs₂]
        simp only [IsPullback.lift_snd_assoc, Category.assoc, hW.w]
    refine ⟨hR.lift l₁ l₂ hl, hW.hom_ext ?_ ?_, hW.hom_ext ?_ ?_⟩
    · rw [Category.assoc, ht'₁, IsPullback.lift_fst_assoc]
      exact IsPullback.lift_fst k₁ _ _ _
    · rw [Category.assoc, ht'₂, IsPullback.lift_snd_assoc]
      exact IsPullback.lift_fst k₂ _ _ _
    · rw [Category.assoc, hs'₁, IsPullback.lift_fst_assoc]
      exact IsPullback.lift_snd k₁ _ _ _
    · rw [Category.assoc, hs'₂, IsPullback.lift_snd_assoc]
      exact IsPullback.lift_snd k₂ _ _ _

end CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type*} [Category C] {X B P S : C} {pX : P ⟶ X} {π : P ⟶ B} {f : X ⟶ S}
  {b : B ⟶ S}

/-- Consider a commutative square, for instance `P = X ×_S B`, in which `X ⟶ S` is an epimorphism.
Let `b₀ : S ⟶ B` be a morphism such that the slice `sX : x ↦ (x, b₀)` is a section of `P ⟶ X`.
Then `b₀` is a section of `B ⟶ S`. -/
theorem CommSq.section_comp_eq_id_of_slice [Epi f] (H : CommSq pX π f b) {sX : X ⟶ P}
    (hsX : sX ≫ pX = 𝟙 X) {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) : b₀ ≫ b = 𝟙 _ := by
  rw [← cancel_epi f, ← reassoc_of% hsXb, ← H.w, reassoc_of% hsX, Category.comp_id]

namespace IsPullback

/-- In a product `P = X ×_S B` with sections `x₀` of `X` and `b₀` of `B`, the slices
`sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)` pass through the same base point `(x₀, b₀)`. -/
theorem comp_slice_eq_comp_slice (H : IsPullback pX π f b) {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X)
    {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀) {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B) {x₀ : S ⟶ X}
    (hsBx : sB ≫ pX = b ≫ x₀) (hx₀ : x₀ ≫ f = 𝟙 _) :
    x₀ ≫ sX = b₀ ≫ sB := by
  have := epi_of_epi_fac hx₀
  have hb₀ := H.toCommSq.section_comp_eq_id_of_slice hsX hsXb
  exact H.hom_ext (by simp [hsX, hsBx, reassoc_of% hb₀]) (by simp [hsXb, hsB, reassoc_of% hx₀])

end IsPullback

end CategoryTheory
