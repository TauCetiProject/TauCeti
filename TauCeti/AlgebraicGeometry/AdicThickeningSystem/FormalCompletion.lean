/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.DirectedOpenCover
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Spf
public import TauCeti.CategoryTheory.Comma.Over

/-!
# The formal completion of a scheme along a closed subscheme

For a scheme `X` and an ideal sheaf `I` on `X`, the infinitesimal neighbourhoods
`V(I ^ (n + 1))` of the closed subscheme `V(I)` form an adic thickening system
`X.formalCompletion I`, the formal completion `X/V(I)` of `X` along `V(I)`. Stacks, Lemma 87.14.2
(0AIZ) and Definition 87.14.3 (0AMC), define completion using only the underlying closed
subset. Here the tower depends on the chosen ideal sheaf `I`. Its transition maps are the
inclusions `V(I ^ (n + 1)) ⟶ V(I ^ (n + 2))`, and the ideal sheaf of `V(I ^ (m + 1))`
in `V(I ^ (n + 1))` is the inverse image of `I ^ (m + 1)`, which is the `(m + 1)`-st power of the
ideal sheaf of `V(I)` in `V(I ^ (n + 1))`.

The levels come with closed immersions `formalCompletion.toScheme X I n : V(I ^ (n + 1)) ⟶ X`
compatible with the transitions. For `I = ⊥` the formal completion is the constant system of `X`
(`formalCompletion.botIso`), and for `I = ⊤` every level is empty. A morphism `f : X ⟶ Y` with
`J.comap f ≤ I`, i.e. carrying `V(I)` into `V(J)` scheme-theoretically, induces a morphism of formal
completions `formalCompletion.map f : X.formalCompletion I ⟶ Y.formalCompletion J`, functorially in
`f`; it is adic when `J.comap f = I`, and then every level `V(I ^ (n + 1))` is the inverse image
of `V(J ^ (n + 1))` under `f`. In particular, for an open immersion `f` and `I = J.comap f` the
levels of `formalCompletion.map f` are open immersions onto the inverse images of the image of `f`,
so the formal completions of the members of an open cover of `X` cover the levels of `X/V(I)`. In
particular the formal completions of the affine opens of `X` form a locally directed open cover of
`X/V(I)` (`formalCompletion.directedAffineCover`), along which coherent formal modules glue. The
formal completion of a locally Noetherian scheme is locally Noetherian.

For an ideal `J` of a ring `R`, the formal completion of `Spec R` along `V(J)` is the system
`spf J` of the affine schemes `Spec (R ⧸ J ^ (n + 1))` (`formalCompletion.specIso`, Stacks,
Lemma 87.14.6 (0GBA)). When `J` is finitely generated, `R` and its `J`-adic completion `R̂` have the
same reductions, so this is the formal spectrum `Spf R̂` of the adic ring `R̂`
(`formalCompletion.specIsoSpfCompletion`). For a ring homomorphism `φ : R →+* S`, the morphism of
formal completions induced by `Spec S ⟶ Spec R` is, under these identifications, the morphism
`spfMap φ : spf (J S) ⟶ spf J` given by the maps `R ⧸ J ^ (n + 1) → S ⧸ (J S) ^ (n + 1)`.

## Main definitions

* `AlgebraicGeometry.Scheme.formalCompletion`: the adic thickening system `n ↦ V(I ^ (n + 1))`.
* `AlgebraicGeometry.Scheme.formalCompletion.toScheme`: the closed immersions
  `V(I ^ (n + 1)) ⟶ X`.
* `AlgebraicGeometry.Scheme.formalCompletion.toOfScheme`: the canonical morphism from `X/V(I)` to
  the constant adic thickening system of `X`.
* `AlgebraicGeometry.Scheme.formalCompletion.subschemeIsoLevelZero`: the canonical isomorphism
  `V(I) ≅ (X.formalCompletion I).X 0` over `X`.
* `AlgebraicGeometry.Scheme.formalCompletion.map`: functoriality in pairs `(X, I)`.
* `AlgebraicGeometry.Scheme.formalCompletion.botIso`: the formal completion along `V(⊥)` is the
  constant system of `X`.
* `AlgebraicGeometry.Scheme.formalCompletion.specIso`: the formal completion of `Spec R` along
  `V(J)` is `spf J`.
* `AlgebraicGeometry.Scheme.formalCompletion.specIsoSpfCompletion`: for `J` finitely generated, the
  formal completion of `Spec R` along `V(J)` is `Spf R̂`, the formal spectrum of the `J`-adic
  completion.
* `AlgebraicGeometry.Scheme.formalCompletion.directedAffineCover`: the formal completions of the
  affine opens of `X` form a locally directed open cover of `X/V(I)`.

## Main results

* `AlgebraicGeometry.Scheme.formalCompletion_transition`: the transition maps are inclusions of
  closed subschemes.
* `AlgebraicGeometry.Scheme.formalCompletion.ker_ι`,
  `AlgebraicGeometry.Scheme.formalCompletion.ker_levelMap`: the ideal sheaves of the transitions
  are inverse images of powers of `I`.
* `AlgebraicGeometry.Scheme.formalCompletion.isLocallyNoetherian`: the formal completion of a
  locally Noetherian scheme is locally Noetherian.
* `AlgebraicGeometry.Scheme.formalCompletion.isAdicHom_map`: `formalCompletion.map f` is adic when
  `J.comap f = I`.
* `AlgebraicGeometry.Scheme.formalCompletion.isPullback_map_app`: when `J.comap f = I`, the level
  `V(I ^ (n + 1))` is the inverse image of `V(J ^ (n + 1))` under `f`.
* `AlgebraicGeometry.Scheme.formalCompletion.map_app_isoPullback_hom`: naturality of
  `(isPullback_map_app _ _ n).isoPullback` on `Over` morphisms.
* `AlgebraicGeometry.Scheme.formalCompletion.isOpenImmersion_map_app`,
  `AlgebraicGeometry.Scheme.formalCompletion.opensRange_map_app`: for an open immersion `f`, the
  levels of `formalCompletion.map f` are open immersions onto the inverse images of the image
  of `f`.
* `AlgebraicGeometry.Scheme.formalCompletion.spfMap_specIso_inv`: under `specIso`, the morphism
  of formal completions induced by `Spec S ⟶ Spec R` is `spfMap`.

## References

* [Stacks Project, Section 87.14](https://stacks.math.columbia.edu/tag/0AIZ).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

open IdealSheafData

variable (X : Scheme.{u}) (I : X.IdealSheafData)

/-- The level maps of the tower `n ↦ V(I ^ (n + 1))` are the inclusions `V(I) ⟶ V(I ^ (n + 1))`. -/
private lemma levelMap_inclusion_eq (n : ℕ) :
    TauCeti.AlgebraicGeometry.levelMap (fun k ↦ (I ^ (k + 1)).subscheme)
        (fun k ↦ inclusion (I.pow_le_pow_right (Nat.le_add_right (k + 1) 1))) n =
      inclusion (I.pow_le_pow_right (Nat.le_add_left 1 n)) := by
  induction n with
  | zero => rw [TauCeti.AlgebraicGeometry.levelMap_zero, inclusion_id]
  | succ n ih => rw [TauCeti.AlgebraicGeometry.levelMap_succ, ih, inclusion_comp]

/-- The **formal completion** `X/V(I)` of a scheme `X` along the closed subscheme `V(I)` cut out by
an ideal sheaf `I`: the adic thickening system of the infinitesimal neighbourhoods `V(I ^ (n + 1))`
with the inclusions `V(I ^ (n + 1)) ⟶ V(I ^ (n + 2))` as transitions.
Stacks, Lemma 87.14.2 (0AIZ) and Definition 87.14.3 (0AMC), use the underlying closed subset.
This tower remembers `I` already at level zero, so set-theoretic containment alone need not
induce a level-preserving map. -/
-- `@[expose]` is forced by dependent typing of component morphisms: without
-- `(X.formalCompletion I).X n` reducing definitionally to `(I ^ (n + 1)).subscheme`,
-- `formalCompletion_ι`, `formalCompletion_transition`, `formalCompletion_levelMap` and
-- `formalCompletion.toScheme_def` do not typecheck.
@[stacks 0AMC, expose, simps X]
noncomputable def formalCompletion : AdicThickeningSystem.{u} where
  X n := (I ^ (n + 1)).subscheme
  ι n := inclusion (I.pow_le_pow_right (Nat.le_add_right (n + 1) 1))
  isThickening n := by
    have := IsFirstOrderThickening.inclusion_pow_succ
      (I.pow_le_pow_right (Nat.le_add_right (n + 1) 1) :
        I ^ (n + 2) ≤ I ^ (n + 1))
    infer_instance
  adic n := by
    rw [levelMap_inclusion_eq, ker_inclusion, ker_inclusion, pow_one, ← comap_pow]

/-- The transition `V(I ^ (n + 1)) ⟶ V(I ^ (n + 2))` of the formal completion is the inclusion of
closed subschemes. -/
theorem formalCompletion_ι (n : ℕ) :
    (X.formalCompletion I).ι n =
      inclusion (I.pow_le_pow_right (Nat.le_add_right (n + 1) 1)) :=
  (rfl)

/-- The `n`-th reduction of the formal completion is the infinitesimal neighbourhood
`V(I ^ (n + 1))`. -/
theorem formalCompletion_reduction (n : ℕ) :
    (X.formalCompletion I).reduction n = (I ^ (n + 1)).subscheme := by
  rw [AdicThickeningSystem.reduction_eq, formalCompletion_X]

/-- For `m ≤ n`, the composite transition of the formal completion is the inclusion
`V(I ^ (m + 1)) ⟶ V(I ^ (n + 1))`. -/
theorem formalCompletion_transition {m n : ℕ} (h : m ≤ n) :
    (X.formalCompletion I).transition h =
      inclusion (I.pow_le_pow_right (Nat.add_le_add_right h 1)) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact (AdicThickeningSystem.transition_refl _ _).trans (inclusion_id _).symm
  | succ n ih =>
    by_cases h' : m ≤ n
    · rw [AdicThickeningSystem.transition_succ_of_le _ h', ih h', formalCompletion_ι]
      exact inclusion_comp _ _
    · obtain rfl : m = n + 1 := by omega
      exact (AdicThickeningSystem.transition_refl _ _).trans (inclusion_id _).symm

/-- The level map `V(I) ⟶ V(I ^ (n + 1))` of the formal completion is the inclusion of closed
subschemes. -/
theorem formalCompletion_levelMap (n : ℕ) :
    (X.formalCompletion I).levelMap n =
      inclusion (I.pow_le_pow_right (Nat.le_add_left 1 n)) := by
  rw [AdicThickeningSystem.levelMap_eq_transition, formalCompletion_transition]

namespace formalCompletion

/-- The closed immersion `toScheme X I n : V(I ^ (n + 1)) ⟶ X` from the `n`-th level of the formal
completion. -/
noncomputable def toScheme (n : ℕ) : (X.formalCompletion I).X n ⟶ X :=
  (I ^ (n + 1)).subschemeι

theorem toScheme_def (n : ℕ) : toScheme X I n = (I ^ (n + 1)).subschemeι :=
  (rfl)

instance isClosedImmersion_toScheme (n : ℕ) : IsClosedImmersion (toScheme X I n) :=
  inferInstanceAs (IsClosedImmersion (I ^ (n + 1)).subschemeι)

/-- The `n`-th level of the formal completion is the closed subscheme of `X` cut out by
`I ^ (n + 1)`. -/
@[simp]
theorem ker_toScheme (n : ℕ) : (toScheme X I n).ker = I ^ (n + 1) :=
  ker_subschemeι _

@[reassoc (attr := simp)]
theorem ι_toScheme (n : ℕ) :
    (X.formalCompletion I).ι n ≫ toScheme X I (n + 1) = toScheme X I n :=
  inclusion_subschemeι _

/-- The canonical morphism `X/V(I) ⟶ X` from the formal completion to the constant adic thickening
system of `X`, with components the closed immersions `toScheme X I n : V(I ^ (n + 1)) ⟶ X`. -/
noncomputable def toOfScheme : X.formalCompletion I ⟶ AdicThickeningSystem.ofScheme.obj X where
  app n := toScheme X I n
  naturality n := (ι_toScheme X I n).trans (Category.comp_id _).symm

@[simp]
theorem toOfScheme_app (n : ℕ) : (toOfScheme X I).app n = toScheme X I n :=
  (rfl)

/-- The canonical isomorphism `V(I) ≅ V(I ^ 1)` between the closed subscheme cut out by `I` and
the zeroth level of `X.formalCompletion I`. -/
noncomputable def subschemeIsoLevelZero : I.subscheme ≅ (X.formalCompletion I).X 0 where
  hom := inclusion (pow_one I).le
  inv := inclusion (pow_one I).ge
  hom_inv_id := (inclusion_comp _ _).trans (inclusion_id _)
  inv_hom_id := (inclusion_comp _ _).trans (inclusion_id _)

@[reassoc (attr := simp)]
theorem subschemeIsoLevelZero_hom_toScheme :
    (subschemeIsoLevelZero X I).hom ≫ toScheme X I 0 = I.subschemeι :=
  inclusion_subschemeι (pow_one I).le

@[reassoc (attr := simp)]
theorem subschemeIsoLevelZero_inv_subschemeι :
    (subschemeIsoLevelZero X I).inv ≫ I.subschemeι = toScheme X I 0 :=
  inclusion_subschemeι (pow_one I).ge

/-- The ideal sheaf of `V(I ^ (n + 1))` in `V(I ^ (n + 2))` is the inverse image of `I ^ (n + 1)`
along `V(I ^ (n + 2)) ⟶ X`. -/
@[simp]
theorem ker_ι (n : ℕ) :
    ((X.formalCompletion I).ι n).ker = (I ^ (n + 1)).comap (toScheme X I (n + 1)) :=
  ker_inclusion _

/-- The level `V(I)` of the formal completion is cut out of `V(I ^ (n + 1))` by the inverse image
of `I`. -/
@[simp]
theorem ker_levelMap (n : ℕ) :
    ((X.formalCompletion I).levelMap n).ker = I.comap (toScheme X I n) := by
  rw [formalCompletion_levelMap]
  exact (ker_inclusion _).trans (congrArg (comap · (toScheme X I n)) (pow_one I))

/-- The formal completion of a locally Noetherian scheme along any closed subscheme is locally
Noetherian, since closed subschemes of locally Noetherian schemes are locally Noetherian. -/
instance isLocallyNoetherian [AlgebraicGeometry.IsLocallyNoetherian X] :
    (X.formalCompletion I).IsLocallyNoetherian where
  level n := LocallyOfFiniteType.isLocallyNoetherian (toScheme X I n)

instance isIso_toScheme_bot (n : ℕ) : IsIso (toScheme X ⊥ n) :=
  (isIso_subschemeι_iff_eq_bot _).mpr (by rw [← zero_eq_bot, zero_pow n.succ_ne_zero])

/-- The formal completion along `V(⊥) = X` is the constant system of `X`. -/
noncomputable def botIso : X.formalCompletion ⊥ ≅ AdicThickeningSystem.ofScheme.obj X :=
  AdicThickeningSystem.isoMk (fun n ↦ (asIso (toScheme X ⊥ n) : _ ≅ X)) fun n ↦
    (ι_toScheme X ⊥ n).trans (Category.comp_id _).symm

theorem botIso_hom_app (n : ℕ) : (botIso X).hom.app n = toScheme X ⊥ n :=
  (AdicThickeningSystem.isoMk_hom_app _ _ n).trans (asIso_hom (toScheme X ⊥ n))

/-- The inverse of `botIso` at level `n` is the inverse of the isomorphism `toScheme X ⊥ n`. -/
@[simp]
theorem botIso_inv_app (n : ℕ) : (botIso X).inv.app n = inv (toScheme X ⊥ n) :=
  (AdicThickeningSystem.isoMk_inv_app _ _ n).trans (asIso_inv (toScheme X ⊥ n))

/-- The forward morphism of `botIso` is `toOfScheme X ⊥`. -/
@[simp]
theorem botIso_hom : (botIso X).hom = toOfScheme X ⊥ := by
  ext n
  exact botIso_hom_app X n

/-- Postcomposing `toOfScheme X ⊥` with `(botIso X).inv` gives the identity. -/
@[reassoc (attr := simp)]
theorem toOfScheme_botIso_inv : toOfScheme X ⊥ ≫ (botIso X).inv = 𝟙 (X.formalCompletion ⊥) := by
  rw [← botIso_hom, Iso.hom_inv_id]

/-- Precomposing `toOfScheme X ⊥` with `(botIso X).inv` gives the identity. -/
@[reassoc (attr := simp)]
theorem botIso_inv_toOfScheme :
    (botIso X).inv ≫ toOfScheme X ⊥ = 𝟙 (AdicThickeningSystem.ofScheme.obj X) := by
  rw [← botIso_hom, Iso.inv_hom_id]

instance isIso_toOfScheme_bot : IsIso (toOfScheme X ⊥) := by
  rw [← botIso_hom]
  infer_instance

/-- The formal completion along the empty closed subscheme `V(⊤)` has empty levels. -/
instance isEmpty_X_top (n : ℕ) : IsEmpty ((X.formalCompletion ⊤).X n) := by
  rw [formalCompletion_X, ← one_eq_top, one_pow, one_eq_top]
  infer_instance

variable {X I} {Y Z : Scheme.{u}} {J : Y.IdealSheafData} {K : Z.IdealSheafData}

/-- A morphism `f : X ⟶ Y` with `J.comap f ≤ I`, i.e. mapping `V(I)` into `V(J)`
scheme-theoretically, restricts to morphisms `V(I ^ (n + 1)) ⟶ V(J ^ (n + 1))` and hence induces a
morphism of formal completions `X/V(I) ⟶ Y/V(J)`. -/
noncomputable def map (f : X ⟶ Y) (hf : J.comap f ≤ I) :
    X.formalCompletion I ⟶ Y.formalCompletion J where
  app n := subschemeMap (I ^ (n + 1)) (J ^ (n + 1)) f (pow_le_map_pow hf (n + 1))
  naturality n := by
    refine (cancel_mono (J ^ (n + 1 + 1)).subschemeι).mp ?_
    dsimp only [formalCompletion]
    simp

/-- The component of `map f` at level `n` is the restriction of `f` to
`V(I ^ (n + 1)) ⟶ V(J ^ (n + 1))`. -/
@[reassoc (attr := simp)]
theorem map_app_toScheme (f : X ⟶ Y) (hf : J.comap f ≤ I) (n : ℕ) :
    (map f hf).app n ≫ toScheme Y J n = toScheme X I n ≫ f :=
  subschemeMap_subschemeι _ _ _ (pow_le_map_pow hf (n + 1))

@[reassoc (attr := simp)]
theorem map_toOfScheme (f : X ⟶ Y) (hf : J.comap f ≤ I) :
    map f hf ≫ toOfScheme Y J = toOfScheme X I ≫ AdicThickeningSystem.ofScheme.map f := by
  ext n
  exact map_app_toScheme f hf n

@[simp]
theorem map_id (h : I.comap (𝟙 X) ≤ I) : map (𝟙 X) h = 𝟙 (X.formalCompletion I) := by
  ext n
  rw [← cancel_mono (toScheme X I n), map_app_toScheme, AdicThickeningSystem.id_app,
    Category.comp_id, Category.id_comp]

@[reassoc (attr := simp)]
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : J.comap f ≤ I) (hg : K.comap g ≤ J) :
    map f hf ≫ map g hg =
      map (f ≫ g) ((comap_comp K f g).trans_le ((comap_mono f hg).trans hf)) := by
  ext n
  rw [← cancel_mono (toScheme Z K n), map_app_toScheme, AdicThickeningSystem.comp_app,
    Category.assoc, map_app_toScheme, map_app_toScheme_assoc]

/-- Composition of `formalCompletion.map` along a commuting triangle `f ≫ g = h`. -/
@[reassoc]
theorem map_comp_eq {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h)
    (hf : J.comap f ≤ I) (hg : K.comap g ≤ J) (hh : K.comap h ≤ I) :
    map f hf ≫ map g hg = map h hh := by
  subst hfg
  exact map_comp f g hf hg

/-- An isomorphism of schemes `u : X ≅ Y` identifying ideal sheaves induces an isomorphism of
formal completions. -/
noncomputable def mapIso (u : X ≅ Y) (hu : J.comap u.hom = I) :
    X.formalCompletion I ≅ Y.formalCompletion J where
  hom := map u.hom hu.le
  inv := map u.inv (by rw [← hu, ← comap_comp, Iso.inv_hom_id, comap_id])
  hom_inv_id := (map_comp_eq u.hom_inv_id _ _ (by rw [comap_id])).trans (map_id _)
  inv_hom_id := (map_comp_eq u.inv_hom_id _ _ (by rw [comap_id])).trans (map_id _)

/-- The forward morphism of `mapIso u hu` is `map u.hom hu.le`. -/
@[simp]
theorem mapIso_hom (u : X ≅ Y) (hu : J.comap u.hom = I) :
    (mapIso u hu).hom = map u.hom hu.le :=
  (rfl)

/-- The inverse morphism of `mapIso u hu` is `map u.inv _`. -/
@[simp]
theorem mapIso_inv (u : X ≅ Y) (hu : J.comap u.hom = I) :
    (mapIso u hu).inv = map u.inv (by rw [← hu, ← comap_comp, Iso.inv_hom_id, comap_id]) :=
  (rfl)

/-- If `V(I)` is the scheme-theoretic inverse image of `V(J)` under `f`, i.e. `J.comap f = I`, then
the induced morphism of formal completions is adic: each `V(I ^ (n + 1))` is the inverse image of
`V(J ^ (n + 1))`. -/
theorem isAdicHom_map (f : X ⟶ Y) (hf : J.comap f = I) :
    AdicThickeningSystem.IsAdicHom (map f hf.le) := by
  rw [AdicThickeningSystem.isAdicHom_iff_ker_comap]
  intro n
  rw [ker_ι, ker_ι, ← comap_comp, map_app_toScheme, comap_comp, comap_pow, hf]

/-- If `V(I)` is the scheme-theoretic inverse image of `V(J)` under `f`, then every level
`V(I ^ (n + 1))` of the formal completion of `X` is the inverse image of the level `V(J ^ (n + 1))`
of the formal completion of `Y`: the square formed by `(map f _).app n`, `f` and the closed
immersions into `X` and `Y` is cartesian. -/
theorem isPullback_map_app (f : X ⟶ Y) (hf : J.comap f = I) (n : ℕ) :
    IsPullback (toScheme X I n) ((map f hf.le).app n) f (toScheme Y J n) :=
  isPullback_of_isClosedImmersion _ _ _ _ (map_app_toScheme f hf.le n).symm <| by
    rw [ker_toScheme, ker_toScheme, comap_pow, hf]

/-- The morphism of formal completions induced by an open immersion `f : X ⟶ Y`, for the inverse
image of an ideal sheaf on `Y`, is an open immersion at every level. -/
instance isOpenImmersion_map_app (f : X ⟶ Y) [IsOpenImmersion f] (n : ℕ) :
    IsOpenImmersion ((map (I := J.comap f) f le_rfl).app n) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_map_app f rfl n) ‹_›

/-- The image of the `n`-th level of the morphism of formal completions induced by an open
immersion `f : X ⟶ Y` is the inverse image of the image of `f` in `V(J ^ (n + 1))`. -/
theorem opensRange_map_app (f : X ⟶ Y) [IsOpenImmersion f] (n : ℕ) :
    ((map (I := J.comap f) f le_rfl).app n).opensRange = toScheme Y J n ⁻¹ᵁ f.opensRange := by
  have H := isPullback_map_app (J := J) f rfl n
  calc ((map (I := J.comap f) f le_rfl).app n).opensRange =
        (H.isoPullback.hom ≫ pullback.snd f (toScheme Y J n)).opensRange := by
          congr 1
          exact H.isoPullback_hom_snd.symm
    _ = _ := (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Scheme.Hom.opensRange_pullbackSnd _ _)

/-- Naturality of `(isPullback_map_app _ _ n).isoPullback` with respect to morphisms
`g : Over.mk p ⟶ Over.mk q` over `Z`. -/
@[reassoc]
theorem map_app_isoPullback_hom {p : X ⟶ Z} {q : Y ⟶ Z} (hp : K.comap p = I)
    (hq : K.comap q = J) (g : Over.mk p ⟶ Over.mk q) (n : ℕ) :
    (map (I := I) (J := J) g.left
        (by rw [← hp, ← hq, ← comap_comp, show g.left ≫ q = p from Over.w g])).app n ≫
      (isPullback_map_app q hq n).isoPullback.hom =
      (isPullback_map_app p hp n).isoPullback.hom ≫
        ((Over.pullback (toScheme Z K n)).map g).left := by
  have hpb : IsPullback (Limits.pullback.fst q (toScheme Z K n))
      ((Over.pullback (toScheme Z K n)).obj (Over.mk q)).hom q (toScheme Z K n) := by
    simpa only [Over.pullback_obj_hom, Over.mk_hom] using
      IsPullback.of_hasPullback q (toScheme Z K n)
  refine hpb.hom_ext ?_ ?_
  · have hfst :
        ((Over.pullback (toScheme Z K n)).map g).left ≫ Limits.pullback.fst q (toScheme Z K n) =
          Limits.pullback.fst p (toScheme Z K n) ≫ g.left := by
      simpa only [Over.mk_hom] using (Over.isPullback_pullback_map_left (toScheme Z K n) g).w
    rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_fst, map_app_toScheme,
      hfst, IsPullback.isoPullback_hom_fst_assoc]
  · rw [Category.assoc, Category.assoc, Over.w]
    simp only [Over.pullback_obj_hom, Over.mk_hom, IsPullback.isoPullback_hom_snd]
    exact congrArg (·.app n) (map_comp_eq (I := I) (J := J) (K := K)
      (by simpa only [Over.mk_hom] using Over.w g) _ hq.le hp.le)

end formalCompletion

/-! ### The cover by the formal completions of the affine opens -/

namespace formalCompletion

variable (X : Scheme.{u}) (I : X.IdealSheafData)

/-- Every point of the intersection of the `n`-th levels of the formal completions of two affine
opens `U` and `V` comes from the `n`-th level of the formal completion of an affine open
`W ≤ U ⊓ V`. -/
theorem exists_lift_map_homOfLE_eq (n : ℕ) {U V : X.affineOpens}
    (x : (pullback ((map (I := I.comap U.val.ι) U.val.ι le_rfl).app n)
      ((map (I := I.comap V.val.ι) V.val.ι le_rfl).app n)).carrier) :
    ∃ (W : X.affineOpens) (hWU : W ≤ U) (hWV : W ≤ V)
      (y : ((W : X.Opens).toScheme.formalCompletion (I.comap W.val.ι)).X n),
      pullback.lift ((map (X.homOfLE hWU) (by rw [← comap_comp, X.homOfLE_ι])).app n)
        ((map (X.homOfLE hWV) (by rw [← comap_comp, X.homOfLE_ι])).app n)
        (by rw [← AdicThickeningSystem.comp_app, ← AdicThickeningSystem.comp_app,
          map_comp_eq (X.homOfLE_ι hWU) _ _ le_rfl, map_comp_eq (X.homOfLE_ι hWV) _ _ le_rfl])
        y = x := by
  have hmem (W : X.Opens) (y : (X.formalCompletion I).X n) :
      y ∈ ((map (I := I.comap W.ι) W.ι le_rfl).app n).opensRange ↔ toScheme X I n y ∈ W := by
    rw [opensRange_map_app, Scheme.Opens.opensRange_ι]; rfl
  let p := pullback.fst ((map (I := I.comap U.val.ι) U.val.ι le_rfl).app n)
    ((map (I := I.comap V.val.ι) V.val.ι le_rfl).app n) ≫
      (map (I := I.comap U.val.ι) U.val.ι le_rfl).app n
  have hU : toScheme X I n (p x) ∈ U.val := (hmem U.val _).mp ⟨_, rfl⟩
  have hV : toScheme X I n (p x) ∈ V.val := by
    refine (hmem V.val _).mp ⟨pullback.snd ((map (I := I.comap U.val.ι) U.val.ι le_rfl).app n)
      ((map (I := I.comap V.val.ι) V.val.ι le_rfl).app n) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← pullback.condition]
  obtain ⟨W, hW, hxW, hWUV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    X.isBasis_affineOpens) (TopologicalSpace.Opens.mem_inf.mpr ⟨hU, hV⟩)
  obtain ⟨y, hy⟩ := (hmem W (p x)).mpr hxW
  refine ⟨⟨W, hW⟩, hWUV.trans inf_le_left, hWUV.trans inf_le_right, y, ?_⟩
  apply p.isOpenEmbedding.injective
  rw [← hy, ← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, ← AdicThickeningSystem.comp_app,
    map_comp_eq (X.homOfLE_ι _) _ _ le_rfl]

/-- The **formal completions of the affine opens** of `X` form a locally directed open cover of
the formal completion `X/V(I)`: the member indexed by an affine open `U` is the formal completion
`U/V(I|_U)`, mapping to `X/V(I)` by the morphism induced by the inclusion of `U`, and the
transition morphisms are induced by the inclusions of affine opens. -/
-- `@[expose]` lets the members and the morphisms of the cover unfold to the formal completions of
-- the affine opens and the morphisms between them, which is how the cover is used.
@[expose, simps I₀ X f]
noncomputable def directedAffineCover : (X.formalCompletion I).DirectedOpenCover where
  I₀ := X.affineOpens
  X U := (U : X.Opens).toScheme.formalCompletion (I.comap U.val.ι)
  f U := map (I := I.comap U.val.ι) U.val.ι le_rfl
  trans h := map (X.homOfLE h) (by rw [← comap_comp, X.homOfLE_ι])
  trans_rfl U := by simp only [X.homOfLE_rfl, map_id]
  trans_trans h h' := (map_comp_eq (X.homOfLE_homOfLE h h') _ _ _).symm
  trans_f h := map_comp_eq (X.homOfLE_ι h) _ _ _
  isOpenImmersion_f_app _ _ := inferInstance
  exists_mem_range n x := by
    obtain ⟨U, hU, hx, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (TopologicalSpace.Opens.mem_top (toScheme X I n x))
    have : x ∈ ((map (I := I.comap (Scheme.Opens.ι U)) (Scheme.Opens.ι U) le_rfl).app
        n).opensRange := by
      rw [opensRange_map_app, Scheme.Opens.opensRange_ι]
      exact hx
    exact ⟨⟨U, hU⟩, this⟩
  directed n _ _ x := exists_lift_map_homOfLE_eq X I n x

/-- The transition morphisms of the cover by the formal completions of the affine opens are
induced by the inclusions of affine opens. -/
@[simp]
theorem directedAffineCover_trans {U V : X.affineOpens} (h : U ≤ V) :
    (directedAffineCover X I).trans h = map (X.homOfLE h) (by rw [← comap_comp, X.homOfLE_ι]) :=
  (rfl)

end formalCompletion

/-! ### Formal completions of affine schemes -/

namespace formalCompletion

variable {R : Type u} [CommRing R]

/-- The ideal sheaf `J ^ (n + 1) · 𝒪` on `Spec R` is the ideal sheaf of the closed immersion
`Spec (R ⧸ J ^ (n + 1)) ⟶ Spec R`. -/
private lemma ker_toScheme_eq_ker_spec (J : Ideal R) (n : ℕ) :
    (toScheme _ (ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)) n).ker =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1))))).ker := by
  rw [ker_toScheme, Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker, Ideal.map_pow,
    ofIdealTop_pow]

/-- The levelwise identification `Spec (R ⧸ J ^ (n + 1)) ≅ V(J ^ (n + 1))` over `Spec R`. -/
private noncomputable def specLevelIso (J : Ideal R) (n : ℕ) :
    (AdicThickeningSystem.spf J).X n ≅
      ((Spec (CommRingCat.of R)).formalCompletion
        (ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom))).X n :=
  @asIso _ _ _ _ (IsClosedImmersion.lift _ _ (ker_toScheme_eq_ker_spec J n).le)
    (@IsClosedImmersion.isIso_lift _ _ _ _ _ _
      (IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective)
      (ker_toScheme_eq_ker_spec J n))

private lemma specLevelIso_hom_toScheme (J : Ideal R) (n : ℕ) :
    (specLevelIso J n).hom ≫ toScheme _ _ n =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (J ^ (n + 1)))) :=
  IsClosedImmersion.lift_fac _ _ _

/-- The formal completion of `Spec R` along the closed subscheme `V(J)` is the system `spf J` of
the affine schemes `Spec (R ⧸ J ^ (n + 1))`, compatibly with the morphisms to `Spec R`.
Stacks, Lemma 87.14.6 (0GBA). -/
@[stacks 0GBA]
noncomputable def specIso (J : Ideal R) :
    (Spec (CommRingCat.of R)).formalCompletion
        (ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)) ≅
      AdicThickeningSystem.spf J :=
  (AdicThickeningSystem.isoMk (specLevelIso J) fun n ↦ by
    rw [← cancel_mono (toScheme _ _ (n + 1)), Category.assoc, Category.assoc,
      specLevelIso_hom_toScheme, ι_toScheme, specLevelIso_hom_toScheme]
    have h := (AdicThickeningSystem.spfToSpec J).naturality n
    simp only [AdicThickeningSystem.spfToSpec_app, AdicThickeningSystem.ofScheme_obj_ι] at h
    exact h.trans (Category.comp_id _)).symm

/-- Under `specIso`, the closed immersions `V(J ^ (n + 1)) ⟶ Spec R` are the morphisms
`Spec (R ⧸ J ^ (n + 1)) ⟶ Spec R` of `spfToSpec`. -/
@[reassoc (attr := simp)]
theorem specIso_inv_app_toScheme (J : Ideal R) (n : ℕ) :
    (specIso J).inv.app n ≫ toScheme _ _ n = (AdicThickeningSystem.spfToSpec J).app n := by
  rw [specIso, Iso.symm_inv, AdicThickeningSystem.isoMk_hom_app, specLevelIso_hom_toScheme,
    AdicThickeningSystem.spfToSpec_app]

/-- Under `specIso`, `toOfScheme` corresponds to `spfToSpec`. -/
@[reassoc (attr := simp)]
theorem specIso_inv_toOfScheme (J : Ideal R) :
    (specIso J).inv ≫ toOfScheme _ _ = AdicThickeningSystem.spfToSpec J := by
  ext n
  exact specIso_inv_app_toScheme J n

/-- Under `specIso`, the morphism of formal completions induced by `Spec S ⟶ Spec R` for a ring
homomorphism `φ : R →+* S` is the morphism `spfMap φ : spf (J S) ⟶ spf J` given by the maps
`R ⧸ J ^ (n + 1) → S ⧸ (J S) ^ (n + 1)`. -/
@[reassoc]
theorem spfMap_specIso_inv {S : Type u} [CommRing S] (φ : R →+* S) (J : Ideal R) :
    AdicThickeningSystem.spfMap φ Ideal.le_comap_map ≫ (specIso J).inv =
      (specIso (J.map φ)).inv ≫ map (Spec.map (CommRingCat.ofHom φ))
        (comap_ofIdealSpec (CommRingCat.ofHom φ) J).le := by
  ext n
  rw [← cancel_mono (toScheme _ _ n), AdicThickeningSystem.comp_app,
    AdicThickeningSystem.comp_app, Category.assoc, Category.assoc, specIso_inv_app_toScheme,
    map_app_toScheme, specIso_inv_app_toScheme_assoc]
  exact congrArg (·.app n) (AdicThickeningSystem.spfMap_spfToSpec φ Ideal.le_comap_map)

/-- For a finitely generated ideal `J` of `R`, the formal completion of `Spec R` along `V(J)` is
the formal spectrum of the `J`-adic completion `R̂` of `R`, compatibly with the morphisms to
`Spec R` (`specIsoSpfCompletion_inv_app_toScheme`). Stacks, Lemma 87.14.6 (0GBA). -/
@[stacks 0GBA]
noncomputable def specIsoSpfCompletion (J : Ideal R) (fg : J.FG) :
    (Spec (CommRingCat.of R)).formalCompletion
        (ofIdealTop (J.map (ΓSpecIso (CommRingCat.of R)).inv.hom)) ≅
      Spf (AdicRing.completion J fg) :=
  specIso J ≪≫ (Spf.completionIso J fg).symm

/-- Under `specIsoSpfCompletion`, the closed immersions `V(J ^ (n + 1)) ⟶ Spec R` are the
morphisms `Spec (R̂ ⧸ (J R̂) ^ (n + 1)) ⟶ Spec R̂ ⟶ Spec R`. -/
@[reassoc (attr := simp)]
theorem specIsoSpfCompletion_inv_app_toScheme (J : Ideal R) (fg : J.FG) (n : ℕ) :
    (specIsoSpfCompletion J fg).inv.app n ≫ toScheme _ _ n =
      (Spf.toSpec (AdicRing.completion J fg)).app n ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion J R))) := by
  rw [specIsoSpfCompletion, Iso.trans_inv, Iso.symm_inv, AdicThickeningSystem.comp_app,
    Category.assoc, specIso_inv_app_toScheme]
  exact congrArg (·.app n) (Spf.completionIso_hom_spfToSpec J fg)

/-- Under `specIsoSpfCompletion`, `toOfScheme` factors through
`Spf.toSpec (AdicRing.completion J fg)`. -/
@[reassoc (attr := simp)]
theorem specIsoSpfCompletion_inv_toOfScheme (J : Ideal R) (fg : J.FG) :
    (specIsoSpfCompletion J fg).inv ≫ toOfScheme _ _ =
      Spf.toSpec (AdicRing.completion J fg) ≫
        AdicThickeningSystem.ofScheme.map
          (Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion J R)))) := by
  ext n
  exact specIsoSpfCompletion_inv_app_toScheme J fg n

end formalCompletion

end AlgebraicGeometry.Scheme
