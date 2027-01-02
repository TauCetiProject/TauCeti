/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

/-!
# Transporting generating sections

This file provides a general transport for generating sections: first carry them along a
colimit-preserving functor, then read them through an isomorphism of the resulting sheaf. The
transport preserves the indexing type, invertibility of the generating morphism, and finiteness.

It also records what it means, sectionwise, for finitely many sections to generate: every
section is, locally on a covering sieve, a linear combination of the restricted generators. This
is the form in which generators are used to compute stalks.

The iterated-slice specialization provides the transport used to combine local bases over a
refinement. It is adapted from
[Brian Nugent's implementation](https://github.com/leanprover-community/mathlib4/blob/d58ff62e7a9df910516798545083fcd91b20dda6/Mathlib/Algebra/Category/ModuleCat/Sheaf/Generators.lean).

## Main declarations

* `SheafOfModules.GeneratingSections.equivOfIso_apply_π`: the generating morphism after
  transport along an isomorphism;
* `SheafOfModules.GeneratingSections.mapIso`: generating sections carried along a
  colimit-preserving functor and read through an isomorphism;
* `SheafOfModules.GeneratingSections.restrict`: generating sections restricted along an arrow;
* `SheafOfModules.GeneratingSections.ofIteratedSlice`: generating sections on an iterated slice,
  read as generating sections on the slice over the underlying object;
* `SheafOfModules.GeneratingSections.exists_sieve_sum_smul_eq`: finitely many generating sections
  generate every section locally;
* `SheafOfModules.LocallyGenerates`: finitely many sections over an object locally generate a sheaf
  of modules there, characterized by `SheafOfModules.locallyGenerates_iff_epi`. Their images under
  an epimorphism locally generate its target (`SheafOfModules.LocallyGenerates.map`).
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe u v₁ v₂ u₁ u₂

noncomputable section

namespace SheafOfModules

open _root_.SheafOfModules

section EquivOfIso

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M N : SheafOfModules.{u} R}

/-- Transporting generating sections along an isomorphism preserves their index type. -/
@[simp]
theorem _root_.SheafOfModules.GeneratingSections.equivOfIso_apply_I (e : M ≅ N)
    (σ : M.GeneratingSections) : (GeneratingSections.equivOfIso e σ).I = σ.I :=
  rfl

/-- Transporting generating sections along an isomorphism `e` composes the generating morphism
with `e`. -/
@[simp]
theorem _root_.SheafOfModules.GeneratingSections.equivOfIso_apply_π (e : M ≅ N)
    (σ : M.GeneratingSections) : (GeneratingSections.equivOfIso e σ).π = σ.π ≫ e.hom :=
  GeneratingSections.ofEpi_π _ _

/-- Transporting generating sections along an isomorphism preserves an invertible generating
morphism. -/
instance _root_.SheafOfModules.GeneratingSections.isIso_equivOfIso_π (e : M ≅ N)
    (σ : M.GeneratingSections) [hσ : IsIso σ.π] : IsIso (GeneratingSections.equivOfIso e σ).π := by
  rw [GeneratingSections.equivOfIso_apply_π]
  exact IsIso.comp_isIso' hσ inferInstance

/-- Transporting generating sections along an isomorphism preserves finiteness. -/
instance _root_.SheafOfModules.GeneratingSections.isFiniteType_equivOfIso (e : M ≅ N)
    (σ : M.GeneratingSections) [hσ : σ.IsFiniteType] :
    (GeneratingSections.equivOfIso e σ).IsFiniteType where
  finite := by
    rw [GeneratingSections.equivOfIso_apply_I]
    exact hσ.finite

end EquivOfIso

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D} {S : Sheaf K RingCat.{u}}
  [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M : SheafOfModules.{u} R} {N : SheafOfModules.{u} S} (σ : M.GeneratingSections)
  (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) [PreservesColimitsOfSize.{u, u} F]
  (η : unit S ≅ F.obj (unit R)) (e : F.obj M ≅ N)

/-- Generating sections carried along a colimit-preserving functor `F` and then read through an
isomorphism `e : F.obj M ≅ N`. -/
noncomputable def _root_.SheafOfModules.GeneratingSections.mapIso : N.GeneratingSections :=
  GeneratingSections.equivOfIso e (σ.map F η)

/-- Carrying generating sections along a functor and an isomorphism preserves their index type. -/
@[simp]
theorem _root_.SheafOfModules.GeneratingSections.mapIso_I : (σ.mapIso F η e).I = σ.I :=
  (rfl)

/-- The generating morphism of carried generating sections is the mapped generating morphism
followed by the isomorphism, read along the identification `mapIso_I` of the index types. -/
@[simp]
theorem _root_.SheafOfModules.GeneratingSections.mapIso_π :
    eqToHom (congrArg (free (R := S)) (GeneratingSections.mapIso_I σ F η e).symm) ≫
        (σ.mapIso F η e).π =
      ((mapFreeIso F σ.I η).hom ≫ F.map σ.π) ≫ e.hom :=
  -- The identification of the index types is `rfl`, so the `eqToHom` is the identity.
  ((Category.id_comp (σ.mapIso F η e).π).trans (by
    simp only [GeneratingSections.mapIso, GeneratingSections.equivOfIso_apply_π,
      GeneratingSections.map_π_eq]
    -- The two sides differ only in the `PreservesColimitsOfSize` instance recorded by `mapFreeIso`.
    rfl))

/-- Carrying generating sections along a functor and an isomorphism preserves an invertible
generating morphism. -/
instance _root_.SheafOfModules.GeneratingSections.isIso_mapIso_π [IsIso σ.π] :
    IsIso (σ.mapIso F η e).π :=
  (GeneratingSections.isIso_equivOfIso_π _ _)

/-- Carrying generating sections along a functor and an isomorphism preserves finiteness. -/
instance _root_.SheafOfModules.GeneratingSections.isFiniteType_mapIso [σ.IsFiniteType] :
    (σ.mapIso F η e).IsFiniteType :=
  (GeneratingSections.isFiniteType_equivOfIso _ _)

section Restriction

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Generating sections of `M.over X` restricted along `f : Y ⟶ X` to generating sections of
`M.over Y`: they are carried by the restriction functor `overMap R f`, which is identified with
restriction to `Y` by `overFunctorMap`. -/
def _root_.SheafOfModules.GeneratingSections.restrict {M : SheafOfModules.{u} R} {X Y : C}
    (G : (M.over X).GeneratingSections) (f : Y ⟶ X) : (M.over Y).GeneratingSections :=
  G.mapIso (overMap R f) (overMapUnitIso f).symm ((overFunctorMap R f).app M)

/-- Restricting generating sections preserves their index type. -/
@[simp]
theorem _root_.SheafOfModules.GeneratingSections.restrict_I {M : SheafOfModules.{u} R} {X Y : C}
    (G : (M.over X).GeneratingSections) (f : Y ⟶ X) : (G.restrict f).I = G.I :=
  GeneratingSections.mapIso_I _ _ _ _

/-- The generating morphism of restricted generating sections is obtained by mapping the original
generating morphism and then applying the comparison with restriction to `Y`, read along the
identification `restrict_I` of the index types. -/
@[simp]
theorem _root_.SheafOfModules.GeneratingSections.restrict_π {M : SheafOfModules.{u} R} {X Y : C}
    (G : (M.over X).GeneratingSections) (f : Y ⟶ X) :
    eqToHom (congrArg free (GeneratingSections.restrict_I G f).symm) ≫ (G.restrict f).π =
      ((mapFreeIso (overMap R f) G.I (overMapUnitIso f).symm).hom ≫
        (overMap R f).map G.π) ≫ ((overFunctorMap R f).app M).hom :=
  GeneratingSections.mapIso_π _ _ _ _

/-- Restricting generating sections preserves an invertible generating morphism. -/
instance _root_.SheafOfModules.GeneratingSections.isIso_restrict_π {M : SheafOfModules.{u} R}
    {X Y : C} (G : (M.over X).GeneratingSections) (f : Y ⟶ X) [IsIso G.π] :
    IsIso (G.restrict f).π :=
  GeneratingSections.isIso_mapIso_π _ _ _ _

/-- Restricting generating sections preserves finiteness. -/
instance _root_.SheafOfModules.GeneratingSections.isFiniteType_restrict
    {M : SheafOfModules.{u} R} {X Y : C} (G : (M.over X).GeneratingSections) (f : Y ⟶ X)
    [G.IsFiniteType] : (G.restrict f).IsFiniteType :=
  GeneratingSections.isFiniteType_mapIso _ _ _ _

end Restriction

section IteratedSlice

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M : SheafOfModules.{u} R}

/-- Generating sections of the twice-restricted sheaf `(M.over Z).over Y`, read along
`Sheaf.iteratedSliceEquivalence` as generating sections of the restriction of `M` to `Y.left`. -/
noncomputable def _root_.SheafOfModules.GeneratingSections.ofIteratedSlice {Z : C} {Y : Over Z}
    [HasSheafify (J.over Y.left) AddCommGrpCat.{u}]
    [(J.over Y.left).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify ((J.over Z).over Y) AddCommGrpCat.{u}]
    [((J.over Z).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (σ : ((M.over Z).over Y).GeneratingSections) : (M.over Y.left).GeneratingSections :=
  σ.mapIso (Sheaf.iteratedSliceEquivalence R Y).inverse
    (Sheaf.iteratedSliceEquivalenceUnitSheafIso R Y)
    (Sheaf.iteratedSliceEquivalenceInverseObjIso R Y M)

/-- Transporting generating sections off an iterated slice preserves their index type. -/
@[simp]
theorem _root_.SheafOfModules.GeneratingSections.ofIteratedSlice_I {Z : C} {Y : Over Z}
    [HasSheafify (J.over Y.left) AddCommGrpCat.{u}]
    [(J.over Y.left).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify ((J.over Z).over Y) AddCommGrpCat.{u}]
    [((J.over Z).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (σ : ((M.over Z).over Y).GeneratingSections) : σ.ofIteratedSlice.I = σ.I :=
  (by
    simpa only [GeneratingSections.ofIteratedSlice] using
      GeneratingSections.mapIso_I σ (Sheaf.iteratedSliceEquivalence R Y).inverse
        (Sheaf.iteratedSliceEquivalenceUnitSheafIso R Y)
        (Sheaf.iteratedSliceEquivalenceInverseObjIso R Y M))

/-- The generating morphism after transport off an iterated slice is the mapped generating
morphism followed by the comparison with restriction to `Y.left`, read along the identification
`ofIteratedSlice_I` of the index types. -/
@[simp]
theorem _root_.SheafOfModules.GeneratingSections.ofIteratedSlice_π {Z : C} {Y : Over Z}
    [HasSheafify (J.over Y.left) AddCommGrpCat.{u}]
    [(J.over Y.left).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify ((J.over Z).over Y) AddCommGrpCat.{u}]
    [((J.over Z).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (σ : ((M.over Z).over Y).GeneratingSections) :
    eqToHom (congrArg free (GeneratingSections.ofIteratedSlice_I σ).symm) ≫
        σ.ofIteratedSlice.π =
      ((mapFreeIso (Sheaf.iteratedSliceEquivalence R Y).inverse σ.I
          (Sheaf.iteratedSliceEquivalenceUnitSheafIso R Y)).hom ≫
        (Sheaf.iteratedSliceEquivalence R Y).inverse.map σ.π) ≫
          (Sheaf.iteratedSliceEquivalenceInverseObjIso R Y M).hom :=
  (by
    simpa only [GeneratingSections.ofIteratedSlice] using
      GeneratingSections.mapIso_π σ (Sheaf.iteratedSliceEquivalence R Y).inverse
        (Sheaf.iteratedSliceEquivalenceUnitSheafIso R Y)
        (Sheaf.iteratedSliceEquivalenceInverseObjIso R Y M))

/-- Reading a local basis through `Sheaf.iteratedSliceEquivalence` again gives a local basis. -/
instance _root_.SheafOfModules.GeneratingSections.isIso_ofIteratedSlice_π
    {Z : C} {Y : Over Z}
    [HasSheafify (J.over Y.left) AddCommGrpCat.{u}]
    [(J.over Y.left).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify ((J.over Z).over Y) AddCommGrpCat.{u}]
    [((J.over Z).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (σ : ((M.over Z).over Y).GeneratingSections) [IsIso σ.π] :
    IsIso σ.ofIteratedSlice.π :=
  GeneratingSections.isIso_mapIso_π σ (Sheaf.iteratedSliceEquivalence R Y).inverse
    (Sheaf.iteratedSliceEquivalenceUnitSheafIso R Y)
    (Sheaf.iteratedSliceEquivalenceInverseObjIso R Y M)

/-- Transporting generating sections off an iterated slice preserves finiteness. -/
instance _root_.SheafOfModules.GeneratingSections.isFiniteType_ofIteratedSlice
    {Z : C} {Y : Over Z}
    [HasSheafify (J.over Y.left) AddCommGrpCat.{u}]
    [(J.over Y.left).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify ((J.over Z).over Y) AddCommGrpCat.{u}]
    [((J.over Z).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (σ : ((M.over Z).over Y).GeneratingSections) [σ.IsFiniteType] :
    σ.ofIteratedSlice.IsFiniteType :=
  GeneratingSections.isFiniteType_mapIso σ (Sheaf.iteratedSliceEquivalence R Y).inverse
    (Sheaf.iteratedSliceEquivalenceUnitSheafIso R Y)
    (Sheaf.iteratedSliceEquivalenceInverseObjIso R Y M)

end IteratedSlice

section LocalGeneration

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {M : SheafOfModules.{u} R}

/-- Finitely many generating sections generate every section locally: a section `m` of `M` over
`Y` is, on a covering sieve of `Y`, a linear combination of the restricted generators. -/
theorem _root_.SheafOfModules.GeneratingSections.exists_sieve_sum_smul_eq
    (G : M.GeneratingSections) [Fintype G.I] {Y : C} (m : M.val.obj (Opposite.op Y)) :
    ∃ S ∈ J Y, ∀ ⦃Z : C⦄ (f : Z ⟶ Y), S f → ∃ a : G.I → R.obj.obj (Opposite.op Z),
      ∑ k, a k • (G.s k).eval (Opposite.op Z) = M.val.map f.op m := by
  -- The generating morphism is an epimorphism, hence locally surjective on underlying sheaves of
  -- abelian groups; a local preimage in the finite free sheaf is a linear combination of the
  -- tautological sections.
  refine ⟨_, Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map G.π.val) m,
    fun Z f ⟨t, ht⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_sum_smul_freeSection (R := R) t
  exact ⟨a, (freeHomEquiv_symm_val_app_sum_smul G.s _ a).symm.trans ht⟩

/-- Finitely many global sections generate `M` as soon as every section of `M` is, locally on a
covering sieve, a linear combination of their restrictions: the morphism out of the free sheaf which
they define is an epimorphism. This is the converse of
`SheafOfModules.GeneratingSections.exists_sieve_sum_smul_eq`. -/
theorem epi_freeHomEquiv_symm_of_exists_sieve {I : Type u} [Fintype I]
    (s : I → M.sections)
    (h : ∀ ⦃Y : C⦄ (m : M.val.obj (Opposite.op Y)), ∃ S ∈ J Y, ∀ ⦃Z : C⦄ (f : Z ⟶ Y), S f →
      ∃ a : I → R.obj.obj (Opposite.op Z),
        ∑ k, a k • (s k).eval (Opposite.op Z) = M.val.map f.op m) :
    Epi (M.freeHomEquiv.symm s) := by
  refine (epi_iff_isLocallySurjective _).mpr ⟨fun {Y} m ↦ ?_⟩
  obtain ⟨S, hS, H⟩ := h m
  refine J.superset_covering (fun Z f hf ↦ ?_) hS
  obtain ⟨a, ha⟩ := H f hf
  exact ⟨_, (freeHomEquiv_symm_val_app_sum_smul s _ a).trans ha⟩

end LocalGeneration

section LocallyGenerates

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{u} R} {Y : C} {I : Type*} [Fintype I]

/-- The sieve of those `f : W ⟶ Z` along which a section `m` of `M` over `Z` restricts to a linear
combination of the restrictions of finitely many sections `s` over `Y`, for a fixed `g : Z ⟶ Y`. -/
def combinationSieve (s : I → M.val.obj (Opposite.op Y)) {Z : C} (g : Z ⟶ Y)
    (m : M.val.obj (Opposite.op Z)) : Sieve Z where
  arrows W f := ∃ a : I → R.obj.obj (Opposite.op W),
    ∑ k, a k • M.val.map (f ≫ g).op (s k) = M.val.map f.op m
  downward_closed := by
    rintro W W' f ⟨a, ha⟩ f'
    have h := PresheafOfModules.map_sum_smul_map M.val (𝟙 W) f' (fun _ ↦ f ≫ g) s a
    rw [Category.assoc]
    refine ⟨fun k ↦ R.obj.map (f' ≫ 𝟙 W).op (a k), h.symm.trans ?_⟩
    refine (congrArg (M.val.map f'.op) (Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) ha)).trans
      (PresheafOfModules.map_comp_apply M.val f.op f'.op m).symm
    exact congrArg (· • _) (by simp)

/-- Membership in `combinationSieve`: the restriction of `m` is a linear combination of the
restrictions of the `s k`. -/
theorem combinationSieve_apply {s : I → M.val.obj (Opposite.op Y)} {Z : C}
    {g : Z ⟶ Y} {m : M.val.obj (Opposite.op Z)} {W : C} {f : W ⟶ Z} :
    combinationSieve s g m f ↔ ∃ a : I → R.obj.obj (Opposite.op W),
      ∑ k, a k • M.val.map (f ≫ g).op (s k) = M.val.map f.op m :=
  Iff.rfl

variable (M) in
/-- Finitely many sections `s` of `M` over `Y` *locally generate* `M` over `Y` if every section of
`M` over an object above `Y` is, on a covering sieve, a linear combination of the restrictions of
the `s k`. -/
def _root_.SheafOfModules.LocallyGenerates (s : I → M.val.obj (Opposite.op Y)) : Prop :=
  ∀ ⦃Z : C⦄ (g : Z ⟶ Y) (m : M.val.obj (Opposite.op Z)), combinationSieve s g m ∈ J Z

/-- Local generation, unfolded: for every section `m` of `M` above `Y`, the arrows along which `m`
restricts to a linear combination of the restrictions of the `s k` form a covering sieve. -/
theorem _root_.SheafOfModules.locallyGenerates_iff {s : I → M.val.obj (Opposite.op Y)} :
    M.LocallyGenerates s ↔ ∀ ⦃Z : C⦄ (g : Z ⟶ Y) (m : M.val.obj (Opposite.op Z)),
      combinationSieve s g m ∈ J Z :=
  Iff.rfl

/-- Local generation does not depend on the indexing of the sections. -/
theorem _root_.SheafOfModules.LocallyGenerates.comp_equiv {I' : Type*} [Fintype I']
    {s : I → M.val.obj (Opposite.op Y)} (h : M.LocallyGenerates s) (e : I' ≃ I) :
    M.LocallyGenerates (s ∘ e) := fun Z g m ↦ by
  refine J.superset_covering (fun W f hf ↦ ?_) (h g m)
  obtain ⟨a, ha⟩ := hf
  refine ⟨a ∘ e, ?_⟩
  exact (e.sum_comp fun k ↦ a k • M.val.map (f ≫ g).op (s k)).trans ha

/-- If `m` is a lift along `p : M ⟶ N` of the restriction of `n`, and `m` restricts to a linear
combination of the sections `s`, then `n` restricts to the same combination of their images. -/
private lemma sum_smul_map_val_app {N : SheafOfModules.{u} R} {s : I → M.val.obj (Opposite.op Y)}
    (p : M ⟶ N) {Z W V : C} {g : Z ⟶ Y} {f : W ⟶ Z} {f' : V ⟶ W} {n : N.val.obj (Opposite.op Z)}
    {m : M.val.obj (Opposite.op W)} (hm : p.val.app _ m = N.val.map f.op n)
    {a : I → R.obj.obj (Opposite.op V)}
    (ha : ∑ k, a k • M.val.map (f' ≫ f ≫ g).op (s k) = M.val.map f'.op m) :
    ∑ k, a k • N.val.map ((f' ≫ f) ≫ g).op (p.val.app _ (s k)) = N.val.map (f' ≫ f).op n := by
  have h₁ : p.val.app (Opposite.op V) (M.val.map f'.op m) = N.val.map (f' ≫ f).op n :=
    (PresheafOfModules.naturality_apply p.val f'.op m).trans <|
      (congrArg (N.val.map f'.op) hm).trans
        (PresheafOfModules.map_comp_apply N.val f.op f'.op n).symm
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans <|
    (map_sum (p.val.app (Opposite.op V)).hom _ _).symm.trans <| (congrArg _ ha).trans h₁
  rw [Category.assoc]
  exact (congrArg (a k • ·)
    (PresheafOfModules.naturality_apply p.val (f' ≫ f ≫ g).op (s k)).symm).trans
      ((p.val.app (Opposite.op V)).hom.map_smul _ _).symm

/-- The images of locally generating sections of `M` under an epimorphism `p : M ⟶ N` locally
generate `N`. -/
theorem _root_.SheafOfModules.LocallyGenerates.map [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] {N : SheafOfModules.{u} R}
    {s : I → M.val.obj (Opposite.op Y)} (h : M.LocallyGenerates s) (p : M ⟶ N) [Epi p] :
    N.LocallyGenerates fun k ↦ p.val.app (Opposite.op Y) (s k) := by
  have hp := (epi_iff_isLocallySurjective p).mp inferInstance
  refine locallyGenerates_iff.mpr fun Z g n ↦ ?_
  refine J.transitive (hp.imageSieve_mem n) _ fun W f hf ↦ ?_
  obtain ⟨m, hm⟩ := hf
  refine J.superset_covering (fun V f' hf' ↦ ?_) (locallyGenerates_iff.mp h (f ≫ g) m)
  obtain ⟨a, ha⟩ := combinationSieve_apply.mp hf'
  rw [Sieve.pullback_apply, combinationSieve_apply]
  exact ⟨a, sum_smul_map_val_app p hm ha⟩

/-- The values over any object `Y` of finitely many generating sections of `M` locally generate `M`
over `Y`. -/
theorem _root_.SheafOfModules.GeneratingSections.locallyGenerates
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G : M.GeneratingSections) [Fintype G.I] (Y : C) :
    M.LocallyGenerates fun k ↦ (G.s k).eval (Opposite.op Y) := fun Z g m ↦ by
  obtain ⟨S, hS, H⟩ := G.exists_sieve_sum_smul_eq m
  refine J.superset_covering (fun W f hf ↦ ?_) hS
  obtain ⟨a, ha⟩ := H f hf
  exact ⟨a, Eq.trans (Finset.sum_congr rfl fun k _ ↦ congrArg (a k • ·)
    ((G.s k).property (f ≫ g).op)) ha⟩

/-- Finitely many sections over a terminal object `T` which locally generate `M` there give finitely
many generating sections of `M`. -/
def _root_.SheafOfModules.LocallyGenerates.generatingSections {I : Type u} [Fintype I]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {T : C} (hT : IsTerminal T) {s : I → M.val.obj (Opposite.op T)} (h : M.LocallyGenerates s) :
    M.GeneratingSections where
  I := I
  s k := PresheafOfModules.sectionsMk (fun Z ↦ M.val.map (hT.from Z.unop).op (s k)) fun Z W f ↦ by
    rw [← PresheafOfModules.map_comp_apply]
    exact congrArg (fun g : W.unop ⟶ T ↦ M.val.map g.op (s k))
      (hT.hom_ext (f.unop ≫ hT.from Z.unop) (hT.from W.unop))
  epi := epi_freeHomEquiv_symm_of_exists_sieve _ fun Z m ↦ ⟨_, h (hT.from Z) m, fun W f ⟨a, ha⟩ ↦
    ⟨a, Eq.trans (Finset.sum_congr rfl fun k _ ↦
      congrArg (fun g : W ⟶ T ↦ a k • M.val.map g.op (s k))
        (hT.hom_ext (hT.from W) (f ≫ hT.from Z))) ha⟩⟩

/-- The generating sections defined by sections over a terminal object keep their index type. -/
@[simp]
theorem _root_.SheafOfModules.LocallyGenerates.generatingSections_I {I : Type u} [Fintype I]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {T : C} (hT : IsTerminal T) {s : I → M.val.obj (Opposite.op T)} (h : M.LocallyGenerates s) :
    (h.generatingSections hT).I = I :=
  (rfl)

/-- The generating sections defined by sections `s k` over a terminal object are the global sections
whose value over any object is the restriction of `s k`. The index `k` is transported along
`generatingSections_I`. -/
theorem _root_.SheafOfModules.LocallyGenerates.generatingSections_s_eval {I : Type u} [Fintype I]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {T : C} (hT : IsTerminal T) {s : I → M.val.obj (Opposite.op T)} (h : M.LocallyGenerates s)
    (k : (h.generatingSections hT).I) (Z : Cᵒᵖ) :
    ((h.generatingSections hT).s k).eval Z =
      M.val.map (hT.from Z.unop).op (s (cast (h.generatingSections_I hT) k)) :=
  (rfl)

/-- The generating sections defined by finitely many sections over a terminal object are finite in
number. -/
instance _root_.SheafOfModules.LocallyGenerates.isFiniteType_generatingSections {I : Type u}
    [Fintype I] [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {T : C} (hT : IsTerminal T) {s : I → M.val.obj (Opposite.op T)} (h : M.LocallyGenerates s) :
    (h.generatingSections hT).IsFiniteType where
  finite := by
    rw [LocallyGenerates.generatingSections_I]
    infer_instance

/-- Finitely many sections of `M` over `Y` locally generate `M` over `Y` exactly when the
corresponding global sections of `M.over Y` define an epimorphism from a free sheaf. -/
theorem _root_.SheafOfModules.locallyGenerates_iff_epi {I : Type u} [Fintype I]
    [HasSheafify (J.over Y) AddCommGrpCat.{u}]
    [(J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (s : I → M.val.obj (Opposite.op Y)) :
    M.LocallyGenerates s ↔
      Epi ((M.over Y).freeHomEquiv.symm fun k ↦ (M.overSectionsEquiv Y).symm (s k)) := by
  constructor
  · intro h
    refine epi_freeHomEquiv_symm_of_exists_sieve _ fun Z m ↦ ?_
    refine ⟨_, J.overEquiv_symm_mem_over Z _ (h Z.hom m), fun W f hf ↦ ?_⟩
    obtain ⟨a, ha⟩ := (Sieve.overEquiv_symm_iff _ f).mp hf
    refine ⟨a, Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) ha⟩
    rw [overSectionsEquiv_symm_apply_eval, ← Over.w f]
    -- Sections of `M.over Y` over `W` are, by definition, sections of `M` over `W.left`.
    rfl
  · intro h Z g m
    let G : (M.over Y).GeneratingSections := ⟨I, _, h⟩
    let : Fintype G.I := ‹Fintype I›
    obtain ⟨S, hS, H⟩ := G.exists_sieve_sum_smul_eq (Y := Over.mk g) m
    refine J.superset_covering (fun W f hf ↦ ?_) ((J.mem_over_iff S).mp hS)
    obtain ⟨a, ha⟩ := H _ ((Sieve.overEquiv_iff S f).mp hf)
    -- Sections of `R.over Y` over `f ≫ g : W ⟶ Y` are, by definition, sections of `R` over `W`.
    let b : I → R.obj.obj (Opposite.op W) := a
    refine ⟨b, Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) ha⟩
    exact congrArg (fun m : M.val.obj (Opposite.op W) ↦ b k • m)
      (M.overSectionsEquiv_symm_apply_eval Y (s k) (Over.mk (f ≫ g))).symm

end LocallyGenerates

end SheafOfModules

end

end TauCeti
