/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseArrow.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Opposite
public import TauCeti.CategoryTheory.Bicategory.Span.Adjunction
public import Mathlib.CategoryTheory.Limits.EpiMono
public import TauCeti.CategoryTheory.DoubleCategory.Equipment.Inclusion

/-!
# Span equipment properties: companions, restrictions, extensions, and checks

Building on `TauCeti.SpanDbl` in `TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Basic`, this
file develops companions, conjoints, cartesian restrictions, cocartesian extensions, and the
characterizations of an equipment of spans:
* `TauCeti.SpanDbl.companion` and `TauCeti.SpanDbl.conjoint`: companion and conjoint spans with
  their binding cells and companion–conjoint adjunction (`companionAdjunction`);
* `TauCeti.SpanDbl.restrict` and `TauCeti.SpanDbl.extend`: restriction via pullback
  (`f_! ⊙ S ⊙ g^*`) and extension via leg postcomposition, yielding strongly cartesian and
  cocartesian lifts and `IsFibered (srcTgt (SpanDbl C))` / `IsFibered (srcTgt (SpanDbl C)).op`;
* `TauCeti.SpanDbl.nonempty_adjunction_iff`, `TauCeti.SpanDbl.mateEquiv_commSqCompIso`, and
  `TauCeti.SpanDbl.isIso_commSqComparison_iff_isPullback`: classification of loose adjunctions and
  the Beck–Chevalley characterization of pullback squares;
* `hasCompanions`, `hasConjoints`, `isEquipment`, and inclusion/cover checks
  (`isIso_companionAdjunction_unit_iff_mono`, `isIso_companionAdjunction_counit_iff_isIso`,
  `isInclusion_iff_mono`, `isCover_iff_isIso`, `isStronglyCartesian_unitCell_iff_mono`,
  `isStronglyCocartesian_unitCell_iff_isIso`).

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2)),
  Examples 2.4, 4.15, 5.6(ii), 6.4, 6.20 (Example 2.3 in the published version).
-/

public section

universe v u

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

namespace SpanDbl

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-! ### Companions, conjoints, restrictions, and extensions -/

section CompanionConjoint

-- The apex must reduce in the types of the leg and binding-cell computation lemmas.
/-- The companion span `a ← a → b` of a tight arrow `f : a ⟶ b`. -/
@[expose, implicit_reducible]
def companion {a b : SpanDbl C} (f : a ⟶ b) : Loose a b :=
  Span.ofHom f.hom

/-- The conjoint span `b ← a → a` of a tight arrow `f : a ⟶ b`. -/
@[expose, implicit_reducible]
def conjoint {a b : SpanDbl C} (f : a ⟶ b) : Loose b a :=
  Span.ofHomRev f.hom

@[simp]
theorem companion_apex {a b : SpanDbl C} (f : a ⟶ b) : (companion f).apex = a.of := (rfl)

@[simp]
theorem companion_l {a b : SpanDbl C} (f : a ⟶ b) : (companion f).l = 𝟙 a.of := (rfl)

@[simp]
theorem companion_r {a b : SpanDbl C} (f : a ⟶ b) : (companion f).r = f.hom := (rfl)

@[simp]
theorem conjoint_apex {a b : SpanDbl C} (f : a ⟶ b) : (conjoint f).apex = a.of := (rfl)

@[simp]
theorem conjoint_l {a b : SpanDbl C} (f : a ⟶ b) : (conjoint f).l = f.hom := (rfl)

@[simp]
theorem conjoint_r {a b : SpanDbl C} (f : a ⟶ b) : (conjoint f).r = 𝟙 a.of := (rfl)

/-- The companion unit cell `looseId a ⟶ companion f` with frames `(𝟙 a, f)`. -/
def companionUnit {a b : SpanDbl C} (f : a ⟶ b) : Cell (looseId a) (companion f) (𝟙 a) f :=
  FramedHom.ofHomUnit f.hom

/-- The companion counit cell `companion f ⟶ looseId b` with frames `(f, 𝟙 b)`. -/
def companionCounit {a b : SpanDbl C} (f : a ⟶ b) : Cell (companion f) (looseId b) f (𝟙 b) :=
  FramedHom.ofHomCounit f.hom

/-- The conjoint unit cell `looseId a ⟶ conjoint f` with frames `(f, 𝟙 a)`. -/
def conjointUnit {a b : SpanDbl C} (f : a ⟶ b) : Cell (looseId a) (conjoint f) f (𝟙 a) :=
  FramedHom.ofHomRevUnit f.hom

/-- The conjoint counit cell `conjoint f ⟶ looseId b` with frames `(𝟙 b, f)`. -/
def conjointCounit {a b : SpanDbl C} (f : a ⟶ b) : Cell (conjoint f) (looseId b) (𝟙 b) f :=
  FramedHom.ofHomRevCounit f.hom

@[simp]
theorem companionUnit_hom {a b : SpanDbl C} (f : a ⟶ b) :
    FramedHom.hom (companionUnit f) = 𝟙 a.of := (rfl)

@[simp]
theorem companionCounit_hom {a b : SpanDbl C} (f : a ⟶ b) :
    FramedHom.hom (companionCounit f) = f.hom := (rfl)

@[simp]
theorem conjointUnit_hom {a b : SpanDbl C} (f : a ⟶ b) :
    FramedHom.hom (conjointUnit f) = 𝟙 a.of := (rfl)

@[simp]
theorem conjointCounit_hom {a b : SpanDbl C} (f : a ⟶ b) :
    FramedHom.hom (conjointCounit f) = f.hom := (rfl)

theorem companionUnit_vcomp_counit {a b : SpanDbl C} (f : a ⟶ b) :
    vcomp (companionUnit f) (companionCounit f) (Category.id_comp f) (Category.comp_id f) =
      unitCell f :=
  FramedHom.ofHomUnit_vcomp_ofHomCounit f.hom

theorem companionUnit_hcomp_counit {a b : SpanDbl C} (f : a ⟶ b) :
    vcomp
        (vcomp (leftUnitorInv (companion f)) (hcomp (companionUnit f) (companionCounit f))
          (Category.id_comp _) (Category.id_comp _))
        (rightUnitor (companion f)) (Category.id_comp _) (Category.id_comp _) =
      cellId (companion f) :=
  FramedHom.ofHomUnit_hcomp_ofHomCounit f.hom

theorem conjointUnit_vcomp_counit {a b : SpanDbl C} (f : a ⟶ b) :
    vcomp (conjointUnit f) (conjointCounit f) (Category.comp_id f) (Category.id_comp f) =
      unitCell f :=
  FramedHom.ofHomRevUnit_vcomp_ofHomRevCounit f.hom

theorem conjointCounit_hcomp_unit {a b : SpanDbl C} (f : a ⟶ b) :
    vcomp
        (vcomp (rightUnitorInv (conjoint f)) (hcomp (conjointCounit f) (conjointUnit f))
          (Category.id_comp _) (Category.id_comp _))
        (leftUnitor (conjoint f)) (Category.id_comp _) (Category.id_comp _) =
      cellId (conjoint f) :=
  FramedHom.ofHomRevCounit_hcomp_ofHomRevUnit f.hom

end CompanionConjoint

section Restriction

/-- Restriction of a span `S : Loose c d` along tight arrows `f : a ⟶ c` and `g : b ⟶ d`, given
by `(companion f ⊙ S) ⊙ conjoint g`. -/
@[expose]
noncomputable def restrict {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    Loose a b :=
  (companion f ⊙ S) ⊙ conjoint g

@[simp]
theorem restrict_l {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrict f S g).l =
      SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨d.of⟩) (Z := ⟨b.of⟩) (companion f ⊙ S) (conjoint g) ≫
        SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨c.of⟩) (Z := ⟨d.of⟩) (companion f) S := by
  dsimp only [restrict, looseComp]
  simp [companion]

@[simp]
theorem restrict_r {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrict f S g).r =
      SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨d.of⟩) (Z := ⟨b.of⟩) (companion f ⊙ S) (conjoint g) := by
  dsimp only [restrict, looseComp]
  simp [conjoint]

/-- The canonical cartesian cell from `restrict f S g` to `S` over frames `(f, g)`. -/
noncomputable def restrictCell {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    Cell (restrict f S g) S f g where
  hom :=
    SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨d.of⟩) (Z := ⟨b.of⟩) (companion f ⊙ S) (conjoint g) ≫
      SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨c.of⟩) (Z := ⟨d.of⟩) (companion f) S
  hom_l := by
    have hcomm := SpanBicat.comp_comm (X := ⟨a.of⟩) (Y := ⟨c.of⟩) (Z := ⟨d.of⟩) (companion f) S
    dsimp only [restrict, looseComp]
    simp only [SpanBicat.comp_l, Category.assoc, companion] at hcomm ⊢
    rw [← hcomm]
    simp
  hom_r := by
    have hcomm := SpanBicat.comp_comm (X := ⟨a.of⟩) (Y := ⟨d.of⟩) (Z := ⟨b.of⟩)
      (companion f ⊙ S) (conjoint g)
    dsimp only [restrict, looseComp] at hcomm ⊢
    simp only [SpanBicat.comp_r, Category.assoc] at hcomm ⊢
    rw [hcomm]
    simp [conjoint]

@[simp]
theorem restrictCell_hom {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    FramedHom.hom (restrictCell f S g) =
      SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨d.of⟩) (Z := ⟨b.of⟩) (companion f ⊙ S) (conjoint g) ≫
        SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨c.of⟩) (Z := ⟨d.of⟩) (companion f) S := (rfl)

/-- Universal property of the apex of `restrict f S g` as the limit of the cospan diagram
`a.of --f.hom--> c.of <--S.l-- S.apex --S.r--> d.of <--g.hom-- b.of`. -/
noncomputable def restrictApexEquiv {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d)
    (w : C) :
    (w ⟶ (restrict f S g).apex) ≃
      { t : (w ⟶ a.of) × (w ⟶ S.apex) × (w ⟶ b.of) //
        t.1 ≫ f.hom = t.2.1 ≫ S.l ∧ t.2.1 ≫ S.r = t.2.2 ≫ g.hom } where
  toFun u :=
    ⟨(u ≫ (restrict f S g).l, u ≫ FramedHom.hom (restrictCell f S g), u ≫ (restrict f S g).r),
      by rw [Category.assoc, Category.assoc, (restrictCell f S g).hom_l],
      by rw [Category.assoc, Category.assoc, (restrictCell f S g).hom_r]⟩
  invFun t :=
    SpanBicat.compLiftApex (X := ⟨a.of⟩) (Y := ⟨d.of⟩) (Z := ⟨b.of⟩)
      (S₁ := @CategoryStruct.comp (SpanBicat C ⊤ ⊤) _ ⟨a.of⟩ ⟨c.of⟩ ⟨d.of⟩ (companion f) S)
      (S₂ := conjoint g)
      (SpanBicat.compLiftApex (X := ⟨a.of⟩) (Y := ⟨c.of⟩) (Z := ⟨d.of⟩)
        (S₁ := companion f) (S₂ := S) t.val.1 t.val.2.1
        (by simpa [companion] using t.property.1))
      t.val.2.2 (by
        dsimp only [looseComp, companion, conjoint]
        simp only [SpanBicat.comp_r, ← Category.assoc, SpanBicat.compLiftApex_πᵣ]
        simpa using t.property.2)
  left_inv u := by
    dsimp only [restrict, looseComp, companion, conjoint] at u ⊢
    apply SpanBicat.comp_hom_ext_apex
    · apply SpanBicat.comp_hom_ext_apex
      · simp
      · simp [restrictCell_hom, looseComp, companion, conjoint]
    · simp
  right_inv t := by
    dsimp only [restrict, looseComp, companion, conjoint]
    ext
    · simp [← Category.assoc]
    · simp [restrictCell_hom, looseComp, companion, conjoint, ← Category.assoc]
    · simp

@[simp]
theorem restrictApexEquiv_apply_coe {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d)
    (g : b ⟶ d) (w : C) (u : w ⟶ (restrict f S g).apex) :
    ((restrictApexEquiv f S g w) u).val =
      (u ≫ (restrict f S g).l, u ≫ FramedHom.hom (restrictCell f S g),
        u ≫ (restrict f S g).r) := (rfl)

@[reassoc]
theorem restrictApexEquiv_symm_l {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d)
    {w : C} (t : { t : (w ⟶ a.of) × (w ⟶ S.apex) × (w ⟶ b.of) //
      t.1 ≫ f.hom = t.2.1 ≫ S.l ∧ t.2.1 ≫ S.r = t.2.2 ≫ g.hom }) :
    (restrictApexEquiv f S g w).symm t ≫ (restrict f S g).l = t.val.1 :=
  congrArg (fun x => x.val.1) ((restrictApexEquiv f S g w).apply_symm_apply t)

@[reassoc]
theorem restrictApexEquiv_symm_cell {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d)
    {w : C} (t : { t : (w ⟶ a.of) × (w ⟶ S.apex) × (w ⟶ b.of) //
      t.1 ≫ f.hom = t.2.1 ≫ S.l ∧ t.2.1 ≫ S.r = t.2.2 ≫ g.hom }) :
    (restrictApexEquiv f S g w).symm t ≫ FramedHom.hom (restrictCell f S g) = t.val.2.1 :=
  congrArg (fun x => x.val.2.1) ((restrictApexEquiv f S g w).apply_symm_apply t)

@[reassoc]
theorem restrictApexEquiv_symm_r {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d)
    {w : C} (t : { t : (w ⟶ a.of) × (w ⟶ S.apex) × (w ⟶ b.of) //
      t.1 ≫ f.hom = t.2.1 ≫ S.l ∧ t.2.1 ≫ S.r = t.2.2 ≫ g.hom }) :
    (restrictApexEquiv f S g w).symm t ≫ (restrict f S g).r = t.val.2.2 :=
  congrArg (fun x => x.val.2.2) ((restrictApexEquiv f S g w).apply_symm_apply t)

/-- Cartesian factorization bijection for `restrictCell f S g`. -/
noncomputable def restrictEquiv {a b c d a' b' : SpanDbl C} (f : a ⟶ c) (S : Loose c d)
    (g : b ⟶ d) (T : Loose a' b') {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (hf : h ≫ f = f') (hg : k ≫ g = g') :
    Cell T (restrict f S g) h k ≃ Cell T S f' g' where
  toFun φ := vcomp φ (restrictCell f S g) hf hg
  invFun θ :=
    { hom :=
        have hhl := FramedHom.hom_l θ
        have hhr := FramedHom.hom_r θ
        (restrictApexEquiv f S g T.apex).symm
          ⟨(T.l ≫ h.hom, FramedHom.hom θ, T.r ≫ k.hom),
            by dsimp only
               rw [hhl, Category.assoc, ← InducedCategory.comp_hom,
                 congrArg InducedCategory.Hom.hom hf],
            by dsimp only
               rw [hhr, Category.assoc, ← InducedCategory.comp_hom,
                 congrArg InducedCategory.Hom.hom hg]⟩
      hom_l := by simp only [restrictApexEquiv_symm_l]
      hom_r := by simp only [restrictApexEquiv_symm_r] }
  left_inv φ := by
    apply cell_ext
    dsimp only
    rw [Equiv.symm_apply_eq]
    ext
    · exact (FramedHom.hom_l φ).symm
    · rfl
    · exact (FramedHom.hom_r φ).symm
  right_inv θ := by
    apply cell_ext
    rw [vcomp_hom, restrictApexEquiv_symm_cell]

@[simp]
theorem restrictEquiv_apply {a b c d a' b' : SpanDbl C} (f : a ⟶ c) (S : Loose c d)
    (g : b ⟶ d) (T : Loose a' b') {h : a' ⟶ a} {k : b' ⟶ b} {f' : a' ⟶ c} {g' : b' ⟶ d}
    (hf : h ≫ f = f') (hg : k ≫ g = g') (φ : Cell T (restrict f S g) h k) :
    restrictEquiv f S g T hf hg φ = vcomp φ (restrictCell f S g) hf hg := (rfl)

@[reassoc (attr := simp)]
theorem restrictEquiv_symm_apply_hom_cell {a b c d a' b' : SpanDbl C} (f : a ⟶ c)
    (S : Loose c d) (g : b ⟶ d) (T : Loose a' b') {h : a' ⟶ a} {k : b' ⟶ b}
    {f' : a' ⟶ c} {g' : b' ⟶ d} (hf : h ≫ f = f') (hg : k ≫ g = g')
    (θ : Cell T S f' g') :
    FramedHom.hom ((restrictEquiv f S g T hf hg).symm θ) ≫
        (SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨d.of⟩) (Z := ⟨b.of⟩) (companion f ⊙ S) (conjoint g) ≫
          SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨c.of⟩) (Z := ⟨d.of⟩) (companion f) S) =
      FramedHom.hom θ :=
  restrictApexEquiv_symm_cell f S g _

/-- The morphism in `LooseArrow (SpanDbl C)` corresponding to `restrictCell f S g`. -/
noncomputable def restrictHom {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (⟨a, b, restrict f S g⟩ : LooseArrow (SpanDbl C)) ⟶ ⟨c, d, S⟩ :=
  ⟨f, g, restrictCell f S g⟩

@[simp]
theorem restrictHom_left {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrictHom f S g).left = f := (rfl)

@[simp]
theorem restrictHom_right {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrictHom f S g).right = g := (rfl)

@[simp]
theorem restrictHom_cell {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d) (g : b ⟶ d) :
    (restrictHom f S g).cell.cast (restrictHom_left f S g) (restrictHom_right f S g) =
      restrictCell f S g := by
  simp [restrictHom]

instance isStronglyCartesian_restrictHom {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose c d)
    (g : b ⟶ d) :
    (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsStronglyCartesian
      (CategoryTheory.Prod.mkHom f g) (restrictHom f S g) where
  toIsHomLift := (LooseArrow.isHomLift_srcTgt_iff f g (restrictHom f S g)).mpr ⟨rfl, rfl⟩
  universal_property' {X} hk φ' hlift := by
    rcases X with ⟨x₁, x₂, mX⟩
    let h₁ : x₁ ⟶ a := hk.1
    let h₂ : x₂ ⟶ b := hk.2
    have ⟨hφl, hφr⟩ : φ'.left = h₁ ≫ f ∧ φ'.right = h₂ ≫ g :=
      (LooseArrow.isHomLift_srcTgt_iff (D := SpanDbl C) (h₁ ≫ f) (h₂ ≫ g) φ').mp hlift
    let θ : Cell mX S (h₁ ≫ f) (h₂ ≫ g) := φ'.cell.cast hφl hφr
    let ψ₀ := (restrictEquiv f S g mX rfl rfl).symm θ
    let ψ : (⟨x₁, x₂, mX⟩ : LooseArrow (SpanDbl C)) ⟶ ⟨a, b, restrict f S g⟩ := ⟨h₁, h₂, ψ₀⟩
    have : (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsHomLift hk ψ :=
      (Functor.isHomLift_iff_map_eq (p := PseudoDoubleCategory.srcTgt (SpanDbl C))).mpr
        (Prod.ext rfl rfl)
    refine ⟨ψ, ⟨inferInstance, ?_⟩, ?_⟩
    · refine LooseArrow.Hom.ext hφl.symm hφr.symm ?_
      apply cell_ext
      have hfac : FramedHom.hom (vcomp ψ₀ (restrictCell f S g) rfl rfl) = FramedHom.hom φ'.cell :=
        (congrArg FramedHom.hom ((restrictEquiv f S g mX rfl rfl).apply_symm_apply θ)).trans
          (cell_cast_hom φ'.cell hφl hφr)
      rw [LooseArrow.comp_cell]
      exact (cell_cast_hom _ _ _).trans hfac
    · rintro χ ⟨hχ₁, hχ₂⟩
      have ⟨hχl, hχr⟩ : χ.left = h₁ ∧ χ.right = h₂ := Prod.mk.inj
        ((Functor.isHomLift_iff_map_eq (p := PseudoDoubleCategory.srcTgt (SpanDbl C))).mp hχ₁)
      refine LooseArrow.Hom.ext hχl hχr ?_
      have hfac : vcomp (χ.cell.cast hχl hχr) (restrictCell f S g) rfl rfl = θ := by
        apply cell_ext
        have h := congrArg (fun u : (⟨x₁, x₂, mX⟩ : LooseArrow (SpanDbl C)) ⟶ ⟨c, d, S⟩ =>
          FramedHom.hom u.cell) hχ₂
        rw [vcomp_hom, cell_cast_hom, restrictCell_hom, cell_cast_hom]
        rw [LooseArrow.comp_cell, vcomp_hom, restrictHom, restrictCell_hom] at h
        exact h
      exact (Equiv.eq_symm_apply (restrictEquiv f S g mX rfl rfl)).mpr hfac

/-- The source–target functor of `SpanDbl C` is a fibration. -/
noncomputable instance isFibered_srcTgt : (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun X ⟨a, b⟩ ⟨f, g⟩ =>
    ⟨⟨a, b, restrict f X.loose g⟩, restrictHom f X.loose g,
      isStronglyCartesian_restrictHom f X.loose g⟩

end Restriction

section Extension

-- The unchanged apex must reduce in extend_l, extend_r, and extendCell_hom.
/-- Extension of a span `S : Loose a b` along tight arrows `f : a ⟶ c` and `g : b ⟶ d`, given
by postcomposing the legs of `S`. -/
@[expose]
def extend {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) : Loose c d :=
  S.postcomp f.hom g.hom

@[simp]
theorem extend_apex {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extend f S g).apex = S.apex := (rfl)

@[simp]
theorem extend_l {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extend f S g).l = S.l ≫ f.hom := (rfl)

@[simp]
theorem extend_r {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extend f S g).r = S.r ≫ g.hom := (rfl)

/-- The canonical opcartesian cell from `S` to `extend f S g` over frames `(f, g)`. -/
def extendCell {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    Cell S (extend f S g) f g :=
  FramedHom.postcompCell S f.hom g.hom

@[simp]
theorem extendCell_hom {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    FramedHom.hom (extendCell f S g) = 𝟙 S.apex := (rfl)

/-- Opcartesian factorization bijection for `extendCell f S g`. -/
def extendEquiv {a b c d c' d' : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d)
    (T : Loose c' d') {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') :
    Cell (extend f S g) T h k ≃ Cell S T f' g' :=
  FramedHom.postcompEquiv S T trivial trivial
    (congrArg InducedCategory.Hom.hom hf) (congrArg InducedCategory.Hom.hom hg)

@[simp]
theorem extendEquiv_apply {a b c d c' d' : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d)
    (T : Loose c' d') {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (φ : Cell (extend f S g) T h k) :
    extendEquiv f S g T hf hg φ = vcomp (extendCell f S g) φ hf hg := (rfl)

@[simp]
theorem extendEquiv_symm_apply_hom {a b c d c' d' : SpanDbl C} (f : a ⟶ c) (S : Loose a b)
    (g : b ⟶ d) (T : Loose c' d') {h : c ⟶ c'} {k : d ⟶ d'} {f' : a ⟶ c'} {g' : b ⟶ d'}
    (hf : f ≫ h = f') (hg : g ≫ k = g') (θ : Cell S T f' g') :
    FramedHom.hom ((extendEquiv f S g T hf hg).symm θ) = FramedHom.hom θ := (rfl)

/-- Extending a span by leg postcomposition is globularly isomorphic to `(conjoint f ⊙ S) ⊙
companion g`. -/
noncomputable def extendIso {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    Iso (C := LooseHom c d) ((conjoint f ⊙ S) ⊙ companion g) (extend f S g) :=
  ((ofSpanBicat C).mapFunctor ⟨c.of⟩ ⟨d.of⟩).mapIso
    (SpanBicat.postcompIso (Wₗ := ⊤) (Wᵣ := ⊤)
      (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) (W := ⟨d.of⟩) f.hom S g.hom trivial trivial)

@[simp]
theorem extendIso_hom_hom {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    FramedHom.hom (extendIso f S g).hom =
      SpanBicat.πₗ (X := ⟨c.of⟩) (Y := ⟨b.of⟩) (Z := ⟨d.of⟩)
          (conjoint f ⊙ S) (companion g) ≫
        SpanBicat.πᵣ (X := ⟨c.of⟩) (Y := ⟨a.of⟩) (Z := ⟨b.of⟩) (conjoint f) S :=
  SpanBicat.postcompIso_hom_hom (Wₗ := ⊤) (Wᵣ := ⊤)
    (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨c.of⟩) (W := ⟨d.of⟩) f.hom S g.hom trivial trivial

@[reassoc (attr := simp)]
theorem extendIso_inv_hom_πᵣ {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    FramedHom.hom (extendIso f S g).inv ≫
        SpanBicat.πᵣ (X := ⟨c.of⟩) (Y := ⟨b.of⟩) (Z := ⟨d.of⟩)
          (conjoint f ⊙ S) (companion g) = S.r := by
  simp only [extendIso, Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map,
    ofSpanBicat_map₂, FramedHom.globularEquiv_symm_apply_hom,
    SpanBicat.postcompIso_inv_hom]
  exact SpanBicat.compLiftApex_πᵣ _ _ _

@[reassoc (attr := simp)]
theorem extendIso_inv_hom_πₗ_πₗ {a b c d : SpanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    FramedHom.hom (extendIso f S g).inv ≫
        SpanBicat.πₗ (X := ⟨c.of⟩) (Y := ⟨b.of⟩) (Z := ⟨d.of⟩)
          (conjoint f ⊙ S) (companion g) ≫
        SpanBicat.πₗ (X := ⟨c.of⟩) (Y := ⟨a.of⟩) (Z := ⟨b.of⟩) (conjoint f) S = S.l := by
  simp only [extendIso, Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map,
    ofSpanBicat_map₂, FramedHom.globularEquiv_symm_apply_hom,
    SpanBicat.postcompIso_inv_hom]
  dsimp only [extend, Span.postcomp, looseComp, companion, conjoint]
  simp only [← Category.assoc, SpanBicat.compLiftApex_πₗ]

@[reassoc (attr := simp)]
theorem extendIso_inv_hom_πₗ_πᵣ {a b c d : SpanDbl C}
    (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    FramedHom.hom (extendIso f S g).inv ≫
        SpanBicat.πₗ (X := ⟨c.of⟩) (Y := ⟨b.of⟩) (Z := ⟨d.of⟩)
          (conjoint f ⊙ S) (companion g) ≫
        SpanBicat.πᵣ (X := ⟨c.of⟩) (Y := ⟨a.of⟩) (Z := ⟨b.of⟩) (conjoint f) S = 𝟙 S.apex := by
  simp only [extendIso, Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map,
    ofSpanBicat_map₂, FramedHom.globularEquiv_symm_apply_hom,
    SpanBicat.postcompIso_inv_hom]
  dsimp only [extend, Span.postcomp, looseComp, companion, conjoint]
  simp only [← Category.assoc, SpanBicat.compLiftApex_πₗ, SpanBicat.compLiftApex_πᵣ]

/-- The morphism in `LooseArrow (SpanDbl C)` corresponding to `extendCell f S g`. -/
def extendHom {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (⟨a, b, S⟩ : LooseArrow (SpanDbl C)) ⟶ ⟨c, d, extend f S g⟩ :=
  ⟨f, g, extendCell f S g⟩

@[simp]
theorem extendHom_left {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extendHom f S g).left = f := (rfl)

@[simp]
theorem extendHom_right {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extendHom f S g).right = g := (rfl)

@[simp]
theorem extendHom_cell {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b) (g : b ⟶ d) :
    (extendHom f S g).cell.cast (extendHom_left f S g) (extendHom_right f S g) =
      extendCell f S g := by
  simp [extendHom]

instance isStronglyCocartesian_extendHom {a b c d : SpanDbl C} (f : a ⟶ c) (S : Loose a b)
    (g : b ⟶ d) :
    (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsStronglyCocartesian
      (CategoryTheory.Prod.mkHom f g) (extendHom f S g) where
  toIsHomLift := (LooseArrow.isHomLift_srcTgt_iff f g (extendHom f S g)).mpr ⟨rfl, rfl⟩
  universal_property' {Y} hk φ' hlift := by
    rcases Y with ⟨y₁, y₂, mY⟩
    let h₁ : c ⟶ y₁ := hk.1
    let h₂ : d ⟶ y₂ := hk.2
    have ⟨hφl, hφr⟩ : φ'.left = f ≫ h₁ ∧ φ'.right = g ≫ h₂ :=
      (LooseArrow.isHomLift_srcTgt_iff (D := SpanDbl C) (f ≫ h₁) (g ≫ h₂) φ').mp hlift
    let θ : Cell S mY (f ≫ h₁) (g ≫ h₂) := φ'.cell.cast hφl hφr
    let ψ₀ := (extendEquiv f S g mY rfl rfl).symm θ
    let ψ : (⟨c, d, extend f S g⟩ : LooseArrow (SpanDbl C)) ⟶ ⟨y₁, y₂, mY⟩ := ⟨h₁, h₂, ψ₀⟩
    have : (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsHomLift hk ψ :=
      (Functor.isHomLift_iff_map_eq (p := PseudoDoubleCategory.srcTgt (SpanDbl C))).mpr
        (Prod.ext rfl rfl)
    refine ⟨ψ, ⟨inferInstance, ?_⟩, ?_⟩
    · refine LooseArrow.Hom.ext hφl.symm hφr.symm ?_
      apply cell_ext
      have hfac : FramedHom.hom (vcomp (extendCell f S g) ψ₀ rfl rfl) = FramedHom.hom φ'.cell :=
        (congrArg FramedHom.hom ((extendEquiv f S g mY rfl rfl).apply_symm_apply θ)).trans
          (cell_cast_hom φ'.cell hφl hφr)
      rw [LooseArrow.comp_cell]
      exact (cell_cast_hom _ _ _).trans hfac
    · rintro χ ⟨hχ₁, hχ₂⟩
      have ⟨hχl, hχr⟩ : χ.left = h₁ ∧ χ.right = h₂ := Prod.mk.inj
        ((Functor.isHomLift_iff_map_eq (p := PseudoDoubleCategory.srcTgt (SpanDbl C))).mp hχ₁)
      refine LooseArrow.Hom.ext hχl hχr ?_
      have hfac : vcomp (extendCell f S g) (χ.cell.cast hχl hχr) rfl rfl = θ := by
        apply cell_ext
        have h := congrArg (fun u : (⟨a, b, S⟩ : LooseArrow (SpanDbl C)) ⟶ ⟨y₁, y₂, mY⟩ =>
          FramedHom.hom u.cell) hχ₂
        rw [vcomp_hom, cell_cast_hom, extendCell_hom, cell_cast_hom]
        rw [LooseArrow.comp_cell, vcomp_hom, extendHom, extendCell_hom] at h
        exact h
      exact (Equiv.eq_symm_apply (extendEquiv f S g mY rfl rfl)).mpr hfac

/-- The source–target functor of `SpanDbl C` is an opfibration (its opposite is fibered). -/
noncomputable instance isFibered_srcTgt_op :
    (PseudoDoubleCategory.srcTgt (SpanDbl C)).op.IsFibered :=
  (Functor.IsFibered.op_iff_exists_isStronglyCocartesian _).mpr fun X ⟨c, d⟩ ⟨f, g⟩ =>
    ⟨⟨c, d, extend f X.loose g⟩, extendHom f X.loose g,
      isStronglyCocartesian_extendHom f X.loose g⟩

end Extension

/-! ### Adjunctions, Beck–Chevalley, inclusions/covers, and non-flatness checks -/

section AdjunctionChecks

private noncomputable def companionData {a b : SpanDbl C} (f : a ⟶ b) : Companion f where
  loose := companion f
  unit := companionUnit f
  counit := companionCounit f
  unit_vcomp_counit := companionUnit_vcomp_counit f
  leftUnitorInv_vcomp_hcomp_unit_counit_vcomp_rightUnitor := companionUnit_hcomp_counit f

private noncomputable def conjointData {a b : SpanDbl C} (f : a ⟶ b) : Conjoint f where
  loose := conjoint f
  unit := conjointUnit f
  counit := conjointCounit f
  unit_vcomp_counit := conjointUnit_vcomp_counit f
  rightUnitorInv_vcomp_hcomp_counit_unit_vcomp_leftUnitor := conjointCounit_hcomp_unit f

/-- Every companion span is left adjoint to the corresponding conjoint span in
`LooseBicat (SpanDbl C)`. -/
noncomputable def companionAdjunction {a b : SpanDbl C} (f : a ⟶ b) :
    @Bicategory.Adjunction (LooseBicat (SpanDbl C)) _ ⟨a⟩ ⟨b⟩ (companion f) (conjoint f) :=
  (companionData f).adjunction (conjointData f)

@[reassoc (attr := simp)]
theorem companionAdjunction_unit_hom_πₗ {a b : SpanDbl C} (f : a ⟶ b) :
    FramedHom.hom (companionAdjunction f).unit ≫
        SpanBicat.πₗ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨a.of⟩) (companion f) (conjoint f) =
      𝟙 a.of := by
  rw [companionAdjunction, Companion.adjunction_unit, vcomp_hom]
  dsimp only [companionData, conjointData]
  rw [Category.assoc, hcomp_hom_πₗ (α := companionUnit f) (β := conjointUnit f),
    rightUnitorInv_hom]
  erw [SpanBicat.rightUnitor_inv_hom_πₗ_assoc]
  simp

@[reassoc (attr := simp)]
theorem companionAdjunction_unit_hom_πᵣ {a b : SpanDbl C} (f : a ⟶ b) :
    FramedHom.hom (companionAdjunction f).unit ≫
        SpanBicat.πᵣ (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨a.of⟩) (companion f) (conjoint f) =
      𝟙 a.of := by
  rw [companionAdjunction, Companion.adjunction_unit, vcomp_hom]
  dsimp only [companionData, conjointData]
  rw [Category.assoc, hcomp_hom_πᵣ (α := companionUnit f) (β := conjointUnit f),
    rightUnitorInv_hom]
  erw [SpanBicat.rightUnitor_inv_hom_πᵣ_assoc]
  simp [looseId]

@[simp]
theorem companionAdjunction_counit_hom {a b : SpanDbl C} (f : a ⟶ b) :
    FramedHom.hom (companionAdjunction f).counit =
      SpanBicat.πₗ (X := ⟨b.of⟩) (Y := ⟨a.of⟩) (Z := ⟨b.of⟩) (conjoint f) (companion f) ≫
        f.hom := by
  rw [companionAdjunction, Companion.adjunction_counit, vcomp_hom, rightUnitor_hom,
    SpanBicat.rightUnitor_hom_hom]
  dsimp only [companionData, conjointData]
  erw [hcomp_hom_πₗ (α := conjointCounit f) (β := companionCounit f)]
  simp

/-- Adjunctions in `LooseBicat (SpanDbl C)` are precisely the pairs isomorphic to
`companion f ⊣ conjoint f`. -/
theorem nonempty_adjunction_iff {a b : LooseBicat (SpanDbl C)} (L : a ⟶ b) (R : b ⟶ a) :
    Nonempty (Bicategory.Adjunction L R) ↔
      ∃ f : a.obj ⟶ b.obj, Nonempty (L ≅ companion f) ∧ Nonempty (R ≅ conjoint f) := by
  constructor
  · rintro ⟨adj⟩
    have hadj := (toSpanBicatStrict C).mapAdjunction adj
    obtain ⟨f, ⟨eL⟩, ⟨eR⟩⟩ := (SpanBicat.nonempty_adjunction_top_iff
      ((toSpanBicatStrict C).map L) ((toSpanBicatStrict C).map R)).mp ⟨hadj⟩
    -- The existential uses the comparison's object wrappers; normalize its morphism
    -- type so rewriting InducedCategory.homMk_hom can match without unfolding those wrappers.
    change a.obj.of ⟶ b.obj.of at f
    refine ⟨InducedCategory.homMk (F := SpanDbl.of) f, ⟨?_⟩, ⟨?_⟩⟩
    · rw [companion, InducedCategory.homMk_hom]
      exact ((ofSpanBicat C).mapFunctor ⟨a.obj.of⟩ ⟨b.obj.of⟩).mapIso eL
    · rw [conjoint, InducedCategory.homMk_hom]
      exact ((ofSpanBicat C).mapFunctor ⟨b.obj.of⟩ ⟨a.obj.of⟩).mapIso eR
  · rintro ⟨f, ⟨eL⟩, ⟨eR⟩⟩
    exact ⟨(ofSpanBicatStrict C).mapAdjunction (SpanBicat.adjunctionOfIso
      (X := ⟨a.obj.of⟩) (Y := ⟨b.obj.of⟩)
      (((toSpanBicat C).mapFunctor a b).mapIso eL)
      (((toSpanBicat C).mapFunctor b a).mapIso eR))⟩

end AdjunctionChecks

section BeckChevalley

variable {a' a x' x : SpanDbl C}
  {f : a' ⟶ x'} {h : a' ⟶ a} {u : x' ⟶ x} {p : a ⟶ x}

/-- The canonical Beck–Chevalley comparison cell `conjoint f ⊙ companion h ⟶ companion u ⊙
conjoint p` for a commutative square `f ≫ u = h ≫ p`. -/
noncomputable def commSqComparison (w : f ≫ u = h ≫ p) :
    Quiver.Hom (V := LooseHom x' a) (conjoint f ⊙ companion h) (companion u ⊙ conjoint p) :=
  (ofSpanBicatStrict C).map₂
    (SpanBicat.commSqComparison (Wₗ := ⊤) (Wᵣ := ⊤)
      (X' := ⟨x'.of⟩) (X := ⟨x.of⟩) (A' := ⟨a'.of⟩) (A := ⟨a.of⟩)
      (f := f.hom) (h := h.hom) (u := u.hom) (p := p.hom)
      trivial trivial trivial trivial (congrArg (InducedCategory.Hom.hom (F := SpanDbl.of)) w))

@[reassoc (attr := simp)]
theorem commSqComparison_hom_πₗ (w : f ≫ u = h ≫ p) :
    FramedHom.hom (commSqComparison w) ≫
        SpanBicat.πₗ (X := ⟨x'.of⟩) (Y := ⟨x.of⟩) (Z := ⟨a.of⟩) (companion u) (conjoint p) =
      SpanBicat.πₗ (X := ⟨x'.of⟩) (Y := ⟨a'.of⟩) (Z := ⟨a.of⟩) (conjoint f) (companion h) ≫
        f.hom :=
  SpanBicat.commSqComparison_hom_πₗ trivial trivial trivial trivial
    (congrArg (InducedCategory.Hom.hom (F := SpanDbl.of)) w)

@[reassoc (attr := simp)]
theorem commSqComparison_hom_πᵣ (w : f ≫ u = h ≫ p) :
    FramedHom.hom (commSqComparison w) ≫
        SpanBicat.πᵣ (X := ⟨x'.of⟩) (Y := ⟨x.of⟩) (Z := ⟨a.of⟩) (companion u) (conjoint p) =
      SpanBicat.πᵣ (X := ⟨x'.of⟩) (Y := ⟨a'.of⟩) (Z := ⟨a.of⟩) (conjoint f) (companion h) ≫
        h.hom :=
  SpanBicat.commSqComparison_hom_πᵣ trivial trivial trivial trivial
    (congrArg (InducedCategory.Hom.hom (F := SpanDbl.of)) w)

/-- The square isomorphism `companion h ⊙ companion p ≅ companion f ⊙ companion u` induced by
`f ≫ u = h ≫ p`. -/
noncomputable def commSqCompIso (w : f ≫ u = h ≫ p) :
    Iso (C := LooseHom a' x) (companion h ⊙ companion p) (companion f ⊙ companion u) :=
  ((ofSpanBicat C).mapFunctor ⟨a'.of⟩ ⟨x.of⟩).mapIso
    (SpanBicat.commSqCompIso (Wₗ := ⊤) (Wᵣ := ⊤)
      (X' := ⟨x'.of⟩) (X := ⟨x.of⟩) (A' := ⟨a'.of⟩) (A := ⟨a.of⟩)
      (f := f.hom) (h := h.hom) (u := u.hom) (p := p.hom)
      trivial trivial trivial trivial (congrArg (InducedCategory.Hom.hom (F := SpanDbl.of)) w))

@[simp]
theorem commSqCompIso_hom_hom (w : f ≫ u = h ≫ p) :
    FramedHom.hom (commSqCompIso w).hom =
      SpanBicat.πₗ (X := ⟨a'.of⟩) (Y := ⟨a.of⟩) (Z := ⟨x.of⟩) (companion h) (companion p) ≫
        SpanBicat.compLiftApex (X := ⟨a'.of⟩) (Y := ⟨x'.of⟩) (Z := ⟨x.of⟩)
          (S₁ := companion f) (S₂ := companion u) (𝟙 a'.of) f.hom
          (by dsimp [companion]; simp) :=
  SpanBicat.commSqCompIso_hom_hom (Wₗ := ⊤) (Wᵣ := ⊤)
    trivial trivial trivial trivial (congrArg (InducedCategory.Hom.hom (F := SpanDbl.of)) w)

private theorem mateEquiv_hom_eq_spanBicat {a b c d : LooseBicat (SpanDbl C)}
    {l₁ : a ⟶ b} {r₁ : b ⟶ a} (adj₁ : Bicategory.Adjunction l₁ r₁)
    (adj₁' : @Bicategory.Adjunction (SpanBicat C ⊤ ⊤) _ ⟨a.obj.of⟩ ⟨b.obj.of⟩ l₁ r₁)
    (hc₁ : FramedHom.hom adj₁.counit = adj₁'.counit.hom)
    {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₂ : Bicategory.Adjunction l₂ r₂)
    (adj₂' : @Bicategory.Adjunction (SpanBicat C ⊤ ⊤) _ ⟨c.obj.of⟩ ⟨d.obj.of⟩ l₂ r₂)
    (hu₂ : FramedHom.hom adj₂.unit = adj₂'.unit.hom)
    {g : a ⟶ c} {h : b ⟶ d} (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (α' : (@CategoryStruct.comp (SpanBicat C ⊤ ⊤) _ ⟨a.obj.of⟩ ⟨c.obj.of⟩ ⟨d.obj.of⟩ g l₂) ⟶
      (@CategoryStruct.comp (SpanBicat C ⊤ ⊤) _ ⟨a.obj.of⟩ ⟨b.obj.of⟩ ⟨d.obj.of⟩ l₁ h))
    (hα : FramedHom.hom α = α'.hom) :
    FramedHom.hom (Bicategory.mateEquiv adj₁ adj₂ α) =
      (Bicategory.mateEquiv (B := SpanBicat C ⊤ ⊤) adj₁' adj₂' α').hom := by
  rw [Bicategory.mateEquiv_apply adj₁ adj₂ α, Bicategory.Adjunction.homEquiv₁_apply,
    Bicategory.Adjunction.homEquiv₂_apply, Bicategory.mateEquiv_apply adj₁' adj₂' α',
    Bicategory.Adjunction.homEquiv₁_apply, Bicategory.Adjunction.homEquiv₂_apply]
  simp only [looseHom_comp_hom, SpanBicat.hom₂_comp_hom]
  refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_))
  · refine looseBicat_whiskerLeft_hom_eq r₁ ?_
    simp only [looseHom_comp_hom]
    refine congrArg₂ (· ≫ ·)
      (congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_))) ?_
    · rw [LooseBicat.rightUnitor_inv, rightUnitorInv_hom]
    · exact looseBicat_whiskerLeft_hom_eq g hu₂
    · rw [LooseBicat.associator_inv, associatorInv_hom]
    · exact looseBicat_whiskerRight_hom_eq r₂ hα
    · rw [LooseBicat.associator_hom, associator_hom]
  · rw [LooseBicat.associator_inv, associatorInv_hom]
    -- The argument h ≫ r₂ uses LooseBicat composition on the left and SpanBicat
    -- composition on the right; SpanDbl.looseComp is defined to be the latter.
    rfl
  · exact looseBicat_whiskerRight_hom_eq (h ≫ r₂) hc₁
  · rw [LooseBicat.leftUnitor_hom, leftUnitor_hom]
    -- As above, both occurrences of h ≫ r₂ use the chosen SpanBicat composition.
    rfl

/-- The Beck–Chevalley comparison cell `commSqComparison w` is the mate of `(commSqCompIso w).hom`
under the companion–conjoint adjunctions. -/
theorem mateEquiv_commSqCompIso (w : f ≫ u = h ≫ p) :
    Bicategory.mateEquiv (companionAdjunction f) (companionAdjunction p) (commSqCompIso w).hom =
      commSqComparison w := by
  apply cell_ext
  let adjf := SpanBicat.ofHomAdjunction (Wₗ := ⊤) (Wᵣ := ⊤) (X := ⟨a'.of⟩) (Y := ⟨x'.of⟩)
    f.hom trivial trivial
  let adjp := SpanBicat.ofHomAdjunction (Wₗ := ⊤) (Wᵣ := ⊤) (X := ⟨a.of⟩) (Y := ⟨x.of⟩)
    p.hom trivial trivial
  have hf : FramedHom.hom (companionAdjunction f).counit = adjf.counit.hom :=
    (companionAdjunction_counit_hom f).trans
      (SpanBicat.ofHomAdjunction_counit_hom (Wₗ := ⊤) (Wᵣ := ⊤) (X := ⟨a'.of⟩) (Y := ⟨x'.of⟩)
        f.hom trivial trivial).symm
  have hp : FramedHom.hom (companionAdjunction p).unit = adjp.unit.hom := by
    apply SpanBicat.comp_hom_ext_apex (X := ⟨a.of⟩) (Y := ⟨x.of⟩) (Z := ⟨a.of⟩)
    · rw [companionAdjunction_unit_hom_πₗ]
      exact (SpanBicat.ofHomAdjunction_unit_hom_πₗ (Wₗ := ⊤) (Wᵣ := ⊤) (X := ⟨a.of⟩)
        (Y := ⟨x.of⟩) p.hom trivial trivial).symm
    · rw [companionAdjunction_unit_hom_πᵣ]
      exact (SpanBicat.ofHomAdjunction_unit_hom_πᵣ (Wₗ := ⊤) (Wᵣ := ⊤) (X := ⟨a.of⟩)
        (Y := ⟨x.of⟩) p.hom trivial trivial).symm
  refine (mateEquiv_hom_eq_spanBicat (companionAdjunction f) adjf hf
    (companionAdjunction p) adjp hp (commSqCompIso w).hom
    (SpanBicat.commSqCompIso (Wₗ := ⊤) (Wᵣ := ⊤) (X' := ⟨x'.of⟩) (X := ⟨x.of⟩) (A' := ⟨a'.of⟩)
      (A := ⟨a.of⟩) trivial trivial trivial trivial
      (congrArg (InducedCategory.Hom.hom (F := SpanDbl.of)) w)).hom rfl).trans ?_
  exact congrArg Span.Hom.hom <| SpanBicat.mateEquiv_commSqCompIso (Wₗ := ⊤) (Wᵣ := ⊤)
    (X' := ⟨x'.of⟩) (X := ⟨x.of⟩) (A' := ⟨a'.of⟩) (A := ⟨a.of⟩)
    trivial trivial trivial trivial trivial trivial
    (congrArg (InducedCategory.Hom.hom (F := SpanDbl.of)) w)

/-- The Beck–Chevalley comparison cell of a commutative square in `SpanDbl C` is an isomorphism
iff the underlying square in `C` is a pullback. -/
theorem isIso_commSqComparison_iff_isPullback (w : f ≫ u = h ≫ p) :
    IsIso (commSqComparison w) ↔ IsPullback f.hom h.hom u.hom p.hom := by
  rw [isIso_globular_iff_isIso_hom]
  have h1 : IsIso ((toSpanBicatStrict C).map₂ (commSqComparison w)) ↔
      IsIso (FramedHom.hom (commSqComparison w)) :=
    Span.isIso_iff_isIso_hom _
  rw [← h1]
  exact SpanBicat.isIso_commSqComparison_iff_isPullback (Wₗ := ⊤) (Wᵣ := ⊤)
    trivial trivial trivial trivial (congrArg (InducedCategory.Hom.hom (F := SpanDbl.of)) w)

end BeckChevalley

section InclusionCover

/-- A tight arrow `f` in `SpanDbl C` is an inclusion (invertible companion–conjoint unit) iff it
is a monomorphism. -/
theorem isIso_companionAdjunction_unit_iff_mono {a b : SpanDbl C} (f : a ⟶ b) :
    IsIso (companionAdjunction f).unit ↔ Mono f := by
  rw [isIso_globular_iff_isIso_hom, mono_iff]
  have hu : FramedHom.hom (companionAdjunction f).unit =
      SpanBicat.compLiftApex (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨a.of⟩)
        (S₁ := companion f) (S₂ := conjoint f) (𝟙 a.of) (𝟙 a.of)
        ((Category.id_comp f.hom).trans (Category.id_comp f.hom).symm) := by
    apply SpanBicat.comp_hom_ext_apex (X := ⟨a.of⟩) (Y := ⟨b.of⟩) (Z := ⟨a.of⟩) <;> simp
  rw [hu, SpanBicat.isIso_compLiftApex_iff_isPullback]
  exact (CategoryTheory.mono_iff_isPullback f.hom).symm

/-- A tight arrow `f` in `SpanDbl C` is a cover (invertible companion–conjoint counit) iff it is
an isomorphism. -/
theorem isIso_companionAdjunction_counit_iff_isIso {a b : SpanDbl C} (f : a ⟶ b) :
    IsIso (companionAdjunction f).counit ↔ IsIso f := by
  rw [isIso_globular_iff_isIso_hom, companionAdjunction_counit_hom, isIso_iff]
  have : IsIso (companion f).l := (companion_l f).symm ▸ inferInstanceAs (IsIso (𝟙 a.of))
  have hπ : IsIso (SpanBicat.πₗ (X := ⟨b.of⟩) (Y := ⟨a.of⟩) (Z := ⟨b.of⟩)
      (conjoint f) (companion f)) :=
    (SpanBicat.isPullback_compPullbackCone (X := ⟨b.of⟩) (Y := ⟨a.of⟩) (Z := ⟨b.of⟩)
      (conjoint f) (companion f)).isIso_fst_of_isIso
  exact isIso_comp_left_iff _ _

instance hasCompanions : HasCompanions (SpanDbl C) :=
  HasCompanions.mk fun f => ⟨companionData f⟩

instance hasConjoints : HasConjoints (SpanDbl C) :=
  HasConjoints.mk fun f => ⟨conjointData f⟩

instance isEquipment : IsEquipment (SpanDbl C) := ⟨⟩

/-- A tight arrow `f` in `SpanDbl C` is an equipment inclusion iff it is a monomorphism. -/
theorem isInclusion_iff_mono {a b : SpanDbl C} (f : a ⟶ b) :
    IsInclusion f ↔ Mono f :=
  (TauCeti.isInclusion_iff_isIso_adjunction_unit (companionData f) (conjointData f)).trans
    (isIso_companionAdjunction_unit_iff_mono f)

/-- A tight arrow `f` in `SpanDbl C` is an equipment cover iff it is an isomorphism. -/
theorem isCover_iff_isIso {a b : SpanDbl C} (f : a ⟶ b) :
    IsCover f ↔ IsIso f :=
  (TauCeti.isCover_iff_isIso_adjunction_counit (companionData f) (conjointData f)).trans
    (isIso_companionAdjunction_counit_iff_isIso f)

private theorem isStronglyCartesian_unitCell_of_mono {a b : SpanDbl C} (f : a ⟶ b) [Mono f.hom] :
    (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsStronglyCartesian
      (CategoryTheory.Prod.mkHom f f) ((PseudoDoubleCategory.unit (SpanDbl C)).map f) := by
  have : (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsHomLift
      (CategoryTheory.Prod.mkHom f f) ((PseudoDoubleCategory.unit (SpanDbl C)).map f) :=
    (LooseArrow.isHomLift_srcTgt_iff f f ((PseudoDoubleCategory.unit (SpanDbl C)).map f)).mpr
      ⟨rfl, rfl⟩
  refine ⟨fun {X} hk φ' hlift => ?_⟩
  rcases X with ⟨x₁, x₂, mX⟩
  let h₁ : x₁ ⟶ a := hk.1
  let h₂ : x₂ ⟶ a := hk.2
  have ⟨hφl, hφr⟩ : φ'.left = h₁ ≫ f ∧ φ'.right = h₂ ≫ f :=
    (LooseArrow.isHomLift_srcTgt_iff (D := SpanDbl C) (h₁ ≫ f) (h₂ ≫ f) φ').mp hlift
  have hl := FramedHom.hom_l φ'.cell
  have hr := FramedHom.hom_r φ'.cell
  dsimp only [PseudoDoubleCategory.unit, looseId] at hl hr
  simp only [Span.id_l, Span.id_r] at hl hr
  have hl1 : FramedHom.hom φ'.cell = mX.l ≫ φ'.left.hom := (Category.comp_id _).symm.trans hl
  have hr1 : FramedHom.hom φ'.cell = mX.r ≫ φ'.right.hom := (Category.comp_id _).symm.trans hr
  have hcomp : mX.l ≫ h₁.hom ≫ f.hom = mX.r ≫ h₂.hom ≫ f.hom :=
    (congrArg (fun u : _ ⟶ b => mX.l ≫ u.hom) hφl).symm.trans
      ((hl1.symm.trans hr1).trans (congrArg (fun u : _ ⟶ b => mX.r ≫ u.hom) hφr))
  have heq : mX.l ≫ h₁.hom = mX.r ≫ h₂.hom :=
    (cancel_mono f.hom).mp (by simpa only [← Category.assoc] using hcomp)
  let ψ : (⟨x₁, x₂, mX⟩ : LooseArrow (SpanDbl C)) ⟶ (PseudoDoubleCategory.unit (SpanDbl C)).obj a :=
    ⟨h₁, h₂, ⟨mX.l ≫ h₁.hom, by dsimp [PseudoDoubleCategory.unit, looseId]; simp,
      by dsimp [PseudoDoubleCategory.unit, looseId]; simp [heq]⟩⟩
  have : (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsHomLift hk ψ :=
    (Functor.isHomLift_iff_map_eq (p := PseudoDoubleCategory.srcTgt (SpanDbl C))).mpr
      (Prod.ext rfl rfl)
  refine ⟨ψ, ⟨inferInstance, ?_⟩, ?_⟩
  · refine LooseArrow.Hom.ext hφl.symm hφr.symm ?_
    apply cell_ext
    rw [LooseArrow.comp_cell]
    refine (cell_cast_hom _ _ _).trans ?_
    rw [vcomp_hom]
    dsimp only [PseudoDoubleCategory.unit, ψ]
    rw [unitCell_hom, Category.assoc]
    exact (congrArg (fun u : _ ⟶ b => mX.l ≫ u.hom) hφl.symm).trans
      (hl.symm.trans (Category.comp_id _))
  · rintro χ ⟨hχ₁, _⟩
    have ⟨hχl, hχr⟩ : χ.left = h₁ ∧ χ.right = h₂ := Prod.mk.inj
      ((Functor.isHomLift_iff_map_eq (p := PseudoDoubleCategory.srcTgt (SpanDbl C))).mp hχ₁)
    refine LooseArrow.Hom.ext hχl hχr ?_
    apply cell_ext
    have hχl' := FramedHom.hom_l χ.cell
    dsimp only [PseudoDoubleCategory.unit, looseId] at hχl'
    simp only [hχl, Span.id_l] at hχl'
    rw [cell_cast_hom]
    exact (Category.comp_id _).symm.trans hχl'

/-- The unit cell of a tight arrow `f` in `SpanDbl C` is strongly cartesian iff `f` is a
monomorphism. -/
theorem isStronglyCartesian_unitCell_iff_mono {a b : SpanDbl C} (f : a ⟶ b) :
    (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsStronglyCartesian
      (CategoryTheory.Prod.mkHom f f) ((PseudoDoubleCategory.unit (SpanDbl C)).map f) ↔ Mono f := by
  rw [mono_iff]
  refine ⟨fun hcart => ⟨fun {z} g₁ g₂ h => ?_⟩, fun _ => isStronglyCartesian_unitCell_of_mono f⟩
  let p := PseudoDoubleCategory.srcTgt (SpanDbl C)
  let Z : LooseArrow (SpanDbl C) := ⟨⟨z⟩, ⟨z⟩, Span.id z⟩
  let g₁' : (⟨z⟩ : SpanDbl C) ⟶ a := InducedCategory.homMk (F := SpanDbl.of) g₁
  let g₂' : (⟨z⟩ : SpanDbl C) ⟶ a := InducedCategory.homMk (F := SpanDbl.of) g₂
  let φ' : Z ⟶ (PseudoDoubleCategory.unit (SpanDbl C)).obj b := ⟨g₁' ≫ f, g₂' ≫ f,
    ⟨g₁ ≫ f.hom, by
        dsimp [PseudoDoubleCategory.unit, Z, looseId]
        simp [g₁', InducedCategory.comp_hom (F := SpanDbl.of)], by
        dsimp [PseudoDoubleCategory.unit, Z, looseId]
        simpa [g₂', InducedCategory.comp_hom (F := SpanDbl.of)] using h⟩⟩
  have hl : p.IsHomLift
      (CategoryTheory.Prod.mkHom g₁' g₂' ≫ CategoryTheory.Prod.mkHom f f) φ' :=
    (LooseArrow.isHomLift_srcTgt_iff _ _ φ').mpr ⟨rfl, rfl⟩
  let χ := Functor.IsStronglyCartesian.map p (CategoryTheory.Prod.mkHom f f)
    ((PseudoDoubleCategory.unit (SpanDbl C)).map f)
    (g := CategoryTheory.Prod.mkHom g₁' g₂') rfl φ'
  have ⟨hχl, hχr⟩ := (LooseArrow.isHomLift_srcTgt_iff (D := SpanDbl C) g₁' g₂' χ).mp
    (Functor.IsStronglyCartesian.map_isHomLift p (CategoryTheory.Prod.mkHom f f)
      ((PseudoDoubleCategory.unit (SpanDbl C)).map f)
      (g := CategoryTheory.Prod.mkHom g₁' g₂') rfl φ')
  have hl1 : FramedHom.hom χ.cell = g₁ := by
    have hl' := FramedHom.hom_l χ.cell
    dsimp only [PseudoDoubleCategory.unit, looseId, Z] at hl'
    simp only [hχl, Span.id_l] at hl'
    exact (Category.comp_id _).symm.trans
      (hl'.trans ((Category.id_comp _).trans (InducedCategory.homMk_hom (F := SpanDbl.of) g₁)))
  have hl2 : FramedHom.hom χ.cell = g₂ := by
    have hr' := FramedHom.hom_r χ.cell
    dsimp only [PseudoDoubleCategory.unit, looseId, Z] at hr'
    simp only [hχr, Span.id_r] at hr'
    exact (Category.comp_id _).symm.trans
      (hr'.trans ((Category.id_comp _).trans (InducedCategory.homMk_hom (F := SpanDbl.of) g₂)))
  exact hl1.symm.trans hl2

/-- The unit cell of a tight arrow `f` in `SpanDbl C` is strongly cocartesian iff `f` is an
isomorphism. -/
theorem isStronglyCocartesian_unitCell_iff_isIso {a b : SpanDbl C} (f : a ⟶ b) :
    (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsStronglyCocartesian
      (CategoryTheory.Prod.mkHom f f) ((PseudoDoubleCategory.unit (SpanDbl C)).map f) ↔
      IsIso f := by
  constructor
  · intro hcocart
    let p := PseudoDoubleCategory.srcTgt (SpanDbl C)
    let ff := CategoryTheory.Prod.mkHom f f
    let u := (PseudoDoubleCategory.unit (SpanDbl C)).map f
    let idb := CategoryTheory.Prod.mkHom (𝟙 b) (𝟙 b)
    let Y : LooseArrow (SpanDbl C) := ⟨b, b, extend f (looseId a) f⟩
    let φ' : (PseudoDoubleCategory.unit (SpanDbl C)).obj a ⟶ Y := extendHom f (looseId a) f
    have hl : p.IsHomLift (ff ≫ idb) φ' :=
      (LooseArrow.isHomLift_srcTgt_iff _ _ φ').mpr
        ⟨(Category.comp_id f).symm, (Category.comp_id f).symm⟩
    let χ := Functor.IsStronglyCocartesian.map p ff u (g := idb) rfl φ'
    have hχl : χ.left = 𝟙 b :=
      ((LooseArrow.isHomLift_srcTgt_iff (D := SpanDbl C) (𝟙 b) (𝟙 b) χ).mp
        (Functor.IsStronglyCocartesian.map_isHomLift p ff u (g := idb) rfl φ')).1
    have hinv_hom : f.hom ≫ FramedHom.hom χ.cell = 𝟙 a.of := by
      have hf := congrArg (fun w : _ ⟶ Y => FramedHom.hom w.cell)
        (Functor.IsStronglyCocartesian.fac p ff u (g := idb) rfl φ')
      rw [LooseArrow.comp_cell, vcomp_hom] at hf
      dsimp only [PseudoDoubleCategory.unit, φ', extendHom, looseId, Y, extend] at hf
      simp only [extendCell_hom] at hf
      exact hf
    have hhom_inv : FramedHom.hom χ.cell ≫ f.hom = 𝟙 b.of := by
      have hl' := FramedHom.hom_l χ.cell
      dsimp only [PseudoDoubleCategory.unit, looseId, Y, extend] at hl'
      simp only [hχl, Span.postcomp_l, Span.id_l] at hl'
      exact (congrArg (FramedHom.hom χ.cell ≫ ·) (Category.id_comp f.hom)).symm.trans
        (hl'.trans (Category.id_comp _))
    have : IsIso f.hom := ⟨⟨FramedHom.hom χ.cell, hinv_hom, hhom_inv⟩⟩
    exact isIso_of_isIso_hom f
  · intro _
    have : (PseudoDoubleCategory.srcTgt (SpanDbl C)).IsHomLift (CategoryTheory.Prod.mkHom f f)
        ((PseudoDoubleCategory.unit (SpanDbl C)).map f) :=
      (LooseArrow.isHomLift_srcTgt_iff f f ((PseudoDoubleCategory.unit (SpanDbl C)).map f)).mpr
        ⟨rfl, rfl⟩
    have : IsIso ((PseudoDoubleCategory.unit (SpanDbl C)).map f) :=
      (PseudoDoubleCategory.unit (SpanDbl C)).map_isIso f
    infer_instance

end InclusionCover

end SpanDbl

end TauCeti
