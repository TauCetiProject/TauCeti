/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.OmegaSpectrum
public import TauCeti.AlgebraicTopology.Spectra.PullbackHom
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Realization

/-!
# Stabilization cells and functorial Ω-spectra

The free spectra on simplices form a strong generator of finitely presentable objects. This
gives local finite presentability of symmetric spectra and a uniform small object argument
for any small family of maps, including those built from mapping cylinders.

We factor the free stabilization maps as projective cofibrations followed by projections
admitting sections in the left class against level fibrations. Adjoining the pushout-products
of these cofibrations with the boundary inclusions to the free horns gives
`localizationCells`. Their right lifting property is equivalent to level fibration together
with trivial fibration lifting on the mapping-space corners.

The small object argument gives a functorial projective cofibration from each spectrum
to an Ω-spectrum, `omegaReplacement.i`. The right lifting property for terminal maps is
characterized exactly using the simplicial Kan-complex test for weak homotopy equivalences.
This implies the realization-based Ω-spectrum condition. We do not assume the converse
or claim that this already constructs a stable model structure.

## References

* Adámek and Rosický, *Locally Presentable and Accessible Categories*, Theorem 1.20.
* Hovey, Shipley and Smith, *Symmetric spectra*, §§3.4 and 5.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory MorphismProperty HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen
open scoped Simplicial DayFunctor

namespace TauCeti.SymmetricSpectrum

open PointedSSet

/-! ### Local finite presentability -/

/-- Maps from the free spectrum on a based simplex represent the simplices of each level. -/
noncomputable def freeSimplexHomEquiv (n : ℕ) (m : SimplexCategory) (E : SymmetricSpectrum) :
    ((free n).obj (addBasepoint.obj (SSet.stdSimplex.obj m)) ⟶ E) ≃
      ((evaluation n).obj E).right.obj (Opposite.op m) :=
  ((freeAddBasepointAdjunction n).homEquiv _ E).trans SSet.yonedaEquiv

/-- Postcomposition out of a free simplex acts by the corresponding map on simplices. -/
lemma freeSimplexHomEquiv_comp (n : ℕ) (m : SimplexCategory) {E F : SymmetricSpectrum}
    (a : (free n).obj (addBasepoint.obj (SSet.stdSimplex.obj m)) ⟶ E) (g : E ⟶ F) :
    freeSimplexHomEquiv n m F (a ≫ g) =
      ((evaluation n).map g).right.app _ (freeSimplexHomEquiv n m E a) := by
  simp only [freeSimplexHomEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_right,
    SSet.yonedaEquiv_comp]
  rfl

/-- A map of symmetric spectra is invertible exactly when it is bijective on all simplices
of all levels. -/
theorem isIso_iff_bijective_levels {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    IsIso f ↔ ∀ (n : ℕ) (m : SimplexCategoryᵒᵖ),
      Function.Bijective (((evaluation n).map f).right.app m) := by
  constructor
  · intro _ n m
    rw [← isIso_iff_bijective]
    exact (forgetBasepoint.mapIso ((evaluation n).mapIso (asIso f))).app m |>.isIso_hom
  · intro h
    have : IsIso f.hom := by
      rw [← isIso_iff_of_reflects_iso _ (DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor,
        NatTrans.isIso_iff_isIso_app]
      rintro ⟨n⟩
      rw [← isIso_iff_of_reflects_iso _ forgetBasepoint, NatTrans.isIso_iff_isIso_app]
      exact fun m ↦ (isIso_iff_bijective _).2 (h n m)
    have : IsModHom SymmetricSequence.sphere (asIso f.hom).hom := f.isModHom
    let e := Mod.mkIso' (M := X) (N := Y) (asIso f.hom)
    have : e.hom = f := by
      apply Mod.Hom.ext
      exact Mod.mkIso'_hom_hom _
    rw [← this]
    infer_instance

/-- The free spectra on simplices with disjoint basepoint, taken in every degree, form a
strong generator. They detect both equality and invertibility on the underlying simplices. -/
theorem isStrongGenerator_freeSimplices :
    (ObjectProperty.ofObj fun i : ℕ × SimplexCategory ↦
      (free i.1).obj (addBasepoint.obj (SSet.stdSimplex.obj i.2))).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro X Y f g h
    apply Mod.Hom.ext
    apply DayFunctor.hom_ext
    apply NatTrans.ext
    funext ⟨n⟩
    apply Under.UnderMorphism.ext
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨a, rfl⟩ := (freeSimplexHomEquiv n m.unop X).surjective x
    exact (freeSimplexHomEquiv_comp n m.unop a f).symm.trans
      ((congrArg (freeSimplexHomEquiv n m.unop Y) (h _ ⟨(n, m.unop)⟩ a)).trans
        (freeSimplexHomEquiv_comp n m.unop a g))
  · intro X Y f _ h
    rw [isIso_iff_bijective_levels]
    intro n m
    constructor
    · intro x y he
      obtain ⟨a, rfl⟩ := (freeSimplexHomEquiv n m.unop X).surjective x
      obtain ⟨b, rfl⟩ := (freeSimplexHomEquiv n m.unop X).surjective y
      apply congrArg
      apply (cancel_mono f).1
      apply (freeSimplexHomEquiv n m.unop Y).injective
      rwa [freeSimplexHomEquiv_comp, freeSimplexHomEquiv_comp]
    · intro y
      obtain ⟨b, rfl⟩ := (freeSimplexHomEquiv n m.unop Y).surjective y
      obtain ⟨a, rfl⟩ := h _ ⟨(n, m.unop)⟩ b
      exact ⟨_, (freeSimplexHomEquiv_comp n m.unop a f).symm⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Symmetric spectra are locally finitely presentable. -/
instance : IsCardinalLocallyPresentable SymmetricSpectrum Cardinal.aleph0.{0} := by
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, isStrongGenerator_freeSimplices, ?_⟩
  rintro _ ⟨⟨n, m⟩⟩
  rw [isCardinalPresentable_iff]
  infer_instance

instance : IsLocallyPresentable.{0} SymmetricSpectrum where
  exists_cardinal := ⟨.aleph0, inferInstance, inferInstance⟩

/-- Any small family of spectrum maps admits a uniform regular cardinal for the small object
argument. In particular its members need not have finitely presentable domains. -/
theorem hasSmallObjectArgument_of_isSmall (T : MorphismProperty SymmetricSpectrum)
    [IsSmall.{0} T] : HasSmallObjectArgument.{0} T := by
  let P := ObjectProperty.ofObj fun i : T.toSet ↦ i.val.left
  obtain ⟨κ, hκ, h⟩ := ObjectProperty.le_isCardinalPresentable.{0} P
  have : Nonempty κ.ord.ToType := by simpa using hκ.out.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact ⟨κ, inferInstance, inferInstance,
    { preservesColimit {A B X Y} i hi f hf := by
        have := (isCardinalPresentable_iff κ A).1
          (h A (ObjectProperty.ofObj_apply _ (⟨Arrow.mk i, hi⟩ : T.toSet)))
        have := preservesColimitsOfShape_of_isCardinalPresentable A κ κ.ord.ToType
        infer_instance }⟩

/-! ### Projective mapping cylinders -/

end TauCeti.SymmetricSpectrum

namespace TauCeti.PointedSSet

open ConcreteCategory in
/-- The smash unit is a Kan complex, since its underlying simplicial set is constant. -/
instance kanComplex_smashUnit : SSet.KanComplex (𝟙_ PointedSSet.{u}).right := by
  let U := 𝟙_ PointedSSet.{u}
  let u : (CategoryTheory.Functor.const _).obj (ULift.{u} Bool) ⟶ U.right :=
    { app n := ↾fun b : ULift.{u} Bool ↦ if b.down then tensorUnitSimplex n else U.point n
      naturality := by
        intro n m f
        ext b
        rcases b with ⟨_ | _⟩
        · exact (map_point U f).symm
        · exact (map_tensorUnitSimplex f).symm }
  have : IsIso u := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    constructor
    · intro a b h
      rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
      · rfl
      · exact (tensorUnitSimplex_ne_point n h.symm).elim
      · exact (tensorUnitSimplex_ne_point n h).elim
      · rfl
    · intro x
      rcases eq_point_or_eq_tensorUnitSimplex x with rfl | rfl
      · exact ⟨⟨false⟩, rfl⟩
      · exact ⟨⟨true⟩, rfl⟩
  have : Fibration (inv u) :=
    (HomotopicalAlgebra.fibration_iff _).2 ((fibrations _).of_isIso _)
  exact isFibrant_of_fibration (inv u)

end TauCeti.PointedSSet

namespace TauCeti.SymmetricSpectrum

open PointedSSet

/-- There is a based interval object: a monomorphism from the two copies of the unit and
a contraction whose first section is an anodyne extension. -/
private lemma exists_interval :
    ∃ (K : PointedSSet.{0}) (j : (𝟙_ _) ⨿ (𝟙_ _) ⟶ K) (p : K ⟶ 𝟙_ _),
      j ≫ p = coprod.desc (𝟙 _) (𝟙 _) ∧ Mono j.right ∧
        SSet.anodyneExtensions (coprod.inl ≫ j).right := by
  have : HasFactorization (monomorphisms SSet.{0}) (monomorphisms SSet.{0}).rlp := by
    rw [← llp_rlp_I, rlp_llp_rlp]
    infer_instance
  let U := 𝟙_ PointedSSet.{0}
  let D := factorizationData (monomorphisms SSet.{0}).under
    (monomorphisms SSet.{0}).rlp.under (coprod.desc (𝟙 U) (𝟙 U))
  refine ⟨D.Z, D.i, D.p, D.fac, D.hi, ?_⟩
  have hp : (monomorphisms SSet.{0}).rlp D.p.right := D.hp
  have : Fibration D.p.right :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (antitone_rlp J_le_monomorphisms _ hp)
  have : SSet.KanComplex D.Z.right := isFibrant_of_fibration D.p.right
  have he : (coprod.inl ≫ D.i).right ≫ D.p.right = 𝟙 _ := by
    rw [← Under.comp_right, Category.assoc, D.fac, coprod.inl_desc, Under.id_right]
  have := mono_of_mono_fac he
  rw [SSet.anodyneExtensions_iff_isWeakHomotopyEquivalence]
  have := SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms hp
  have : SSet.IsWeakHomotopyEquivalence ((coprod.inl ≫ D.i).right ≫ D.p.right) := by
    rw [he]
    infer_instance
  exact SSet.IsWeakHomotopyEquivalence.of_postcomp _ D.p.right

/-- Between projectively cofibrant spectra there is a mapping cylinder factorization into
a projective cofibration and a projection admitting a section in the left class against
level fibrations. -/
noncomputable def projectiveMappingCylinder {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (hX : projectiveCofibrations (initial.to X)) (hY : projectiveCofibrations (initial.to Y)) :
    MapFactorizationData projectiveCofibrations
      (fun {A B} (p : A ⟶ B) ↦ ∃ s : B ⟶ A, s ≫ p = 𝟙 B ∧ levelFibrations.llp s) f := by
  apply Classical.choice
  obtain ⟨K, j, p, w, hm, ha⟩ := exists_interval
  let U := 𝟙_ PointedSSet.{0}
  let F := levelSmash X
  let e := levelSmashUnitIso X
  let g : F.obj U ⟶ Y := e.hom ≫ f
  let a := coprodComparison F U U ≫ F.map j
  let b := coprod.map g (𝟙 (F.obj U))
  have hab : a ≫ F.map p ≫ g = b ≫ coprod.desc (𝟙 Y) g := by
    apply coprod.hom_ext
    · dsimp only [a, b]
      rw [Category.assoc, inl_coprodComparison_assoc, ← Category.assoc (F.map j),
        ← F.map_comp, w, ← Category.assoc, ← F.map_comp, coprod.inl_desc, F.map_id,
        Category.id_comp, coprod.inl_map_assoc, coprod.inl_desc, Category.comp_id]
    · dsimp only [a, b]
      rw [Category.assoc, inr_coprodComparison_assoc, ← Category.assoc (F.map j),
        ← F.map_comp, w, ← Category.assoc, ← F.map_comp, coprod.inr_desc, F.map_id,
        Category.id_comp, coprod.inr_map_assoc, coprod.inr_desc, Category.id_comp]
  have sq := IsPushout.of_hasPushout a b
  refine ⟨{ Z := pushout a b
            i := e.inv ≫ coprod.inr ≫ pushout.inr a b
            p := pushout.desc _ _ hab
            fac := by
              rw [Category.assoc, Category.assoc, pushout.inr_desc, coprod.inr_desc]
              exact e.inv_hom_id_assoc f
            hi := ?_
            hp := ?_ }⟩
  · have h₁ : projectiveCofibrations (coprod.inr : F.obj U ⟶ Y ⨿ F.obj U) :=
      projectiveCofibrations.of_isPushout (IsPushout.of_hasBinaryCoproduct' Y (F.obj U)).flip hY
    have h₂ : projectiveCofibrations a :=
      projectiveCofibrations.comp_mem _ _ ((projectiveCofibrations_iff _).2
        (levelTrivialFibrations.llp.of_isIso _))
        (projectiveCofibrations_levelSmash_map hX j)
    exact projectiveCofibrations.comp_mem _ _ ((projectiveCofibrations_iff _).2
        (levelTrivialFibrations.llp.of_isIso _))
      (projectiveCofibrations.comp_mem _ _ h₁ (projectiveCofibrations.of_isPushout sq.flip h₂))
  · refine ⟨coprod.inl ≫ pushout.inr a b, by simp, ?_⟩
    refine levelFibrations.llp.of_isPushout
      (((IsPushout.of_coprod_inl_with_id g (F.obj U)).paste_horiz sq).flip) ?_
    dsimp only [a]
    rw [inl_coprodComparison_assoc, ← Functor.map_comp]
    exact llp_levelFibrations_levelSmash_map_of_anodyne hX ha

/-! ### The localization cells -/

/-- The projective mapping cylinder of the free stabilization map at level `n`. -/
noncomputable abbrev stabilizationCylinder (n : ℕ) :=
  projectiveMappingCylinder (freeStabilizationMap n (𝟙_ _))
    (projectiveCofibrations_initial_to_free _ _) (projectiveCofibrations_initial_to_free _ _)

/-- Boundary pushout-products with the cofibration legs of the stabilization cylinders. -/
def stabilizationCells : MorphismProperty SymmetricSpectrum :=
  ofHoms fun i : ℕ × ℕ ↦
    (Functor.PushoutObjObj.ofHasPushout simplicialTensor (SSet.boundary i.1).ι
      (stabilizationCylinder i.2).i).ι

/-- Adjoin the stabilization cells to the free horn inclusions. -/
def localizationCells : MorphismProperty SymmetricSpectrum :=
  freeCells J.{0} ⊔ stabilizationCells

instance : IsSmall.{0} localizationCells := by
  rw [localizationCells, sup_eq_iSup]
  have (b : Bool) : IsSmall.{0} (bif b then freeCells J.{0} else stabilizationCells) := by
    cases b <;> simp only [Bool.cond_true, Bool.cond_false, stabilizationCells] <;> infer_instance
  infer_instance

instance : HasSmallObjectArgument.{0} localizationCells :=
  hasSmallObjectArgument_of_isSmall _

/-- The extra cells only impose lifting conditions on projective cofibrations. -/
theorem localizationCells_le_projectiveCofibrations :
    localizationCells ≤ projectiveCofibrations := by
  rw [localizationCells]
  apply sup_le
  · exact (le_llp_rlp (freeCells J.{0})).trans
      ((congrArg MorphismProperty.llp rlp_freeCells_J).le.trans
        llp_levelFibrations_le_projectiveCofibrations)
  · rw [stabilizationCells]
    rintro _ _ _ ⟨⟨m, n⟩⟩
    exact projectiveCofibrations_simplicialTensor_pushoutObjObjι
      (stabilizationCylinder n).hi
      (Functor.PushoutObjObj.ofHasPushout simplicialTensor (SSet.boundary m).ι _)

/-- The localization factorization has a projective cofibration as its left leg. -/
theorem llp_rlp_localizationCells_le_projectiveCofibrations :
    localizationCells.rlp.llp ≤ projectiveCofibrations := by
  have h : levelTrivialFibrations ≤ localizationCells.rlp := by
    intro X Y p hp A B i hi
    exact (projectiveCofibrations_iff _).1 (localizationCells_le_projectiveCofibrations _ hi) p hp
  exact fun _ _ i hi ↦ (projectiveCofibrations_iff _).2 (antitone_llp h i hi)

/-- Lifting against the localization cells is detected by the level condition and trivial
fibration lifting for one mapping-space corner per level. -/
theorem rlp_localizationCells_iff {E F : SymmetricSpectrum} (p : E ⟶ F)
    (P : ∀ n : ℕ, simplicialMappingSpace.PullbackObjObj (stabilizationCylinder n).i p) :
    localizationCells.rlp p ↔ levelFibrations p ∧
      ∀ n, (monomorphisms SSet.{0}).rlp (P n).π := by
  conv_rhs =>
    lhs
    rw [← rlp_freeCells_J]
  rw [localizationCells, stabilizationCells, SSet.rlp_monomorphisms]
  have corner (m n : ℕ) :
      HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout simplicialTensor
        (SSet.boundary m).ι (stabilizationCylinder n).i).ι p ↔
      HasLiftingProperty (SSet.boundary m).ι (P n).π :=
    simplicialTensorMappingSpaceAdjunction₂.hasLiftingProperty_iff
      (Functor.PushoutObjObj.ofHasPushout simplicialTensor (SSet.boundary m).ι
        (stabilizationCylinder n).i).flip (P n)
  constructor
  · intro hp
    refine ⟨fun _ _ i hi ↦ hp i (Or.inl hi), ?_⟩
    rintro n _ _ _ ⟨m⟩
    exact (corner m n).1 (hp _ (Or.inr ⟨(m, n)⟩))
  · rintro ⟨hp, h⟩ A B i (hi | ⟨⟨m, n⟩⟩)
    · exact hp i hi
    exact (corner m n).2 (h n (SSet.boundary m).ι ⟨m⟩)

/-- The terminal map lifts against the localization cells precisely for Kan levels on which
the stabilization maps induce simplicial weak homotopy equivalences. -/
theorem rlp_localizationCells_terminal_from_iff (E : SymmetricSpectrum) :
    localizationCells.rlp (terminal.from E) ↔
      levelFibrations (terminal.from E) ∧ ∀ n, SSet.IsWeakHomotopyEquivalence
        ((mappingSpaceBifunctor.map (freeStabilizationMap n (𝟙_ _)).op).app E).right := by
  let P (n : ℕ) := Functor.PullbackObjObj.ofIsTerminal simplicialMappingSpace
    (stabilizationCylinder n).i (terminal.from E) terminalIsTerminal
  rw [rlp_localizationCells_iff _ P]
  refine and_congr_right fun hE ↦ forall_congr' fun n ↦ ?_
  have := (levelFibrations_terminal_from_iff E).1 hE
  let D := stabilizationCylinder n
  let G := simplicialMappingSpace.flip.obj E
  obtain ⟨s, hs, hls⟩ := D.hp
  have hw : SSet.IsWeakHomotopyEquivalence (G.map s.op) :=
    SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_mappingSpaceBifunctor_map_app hls)
  have he : G.map D.p.op ≫ G.map s.op = 𝟙 _ := by
    rw [← G.map_comp, ← op_comp, hs, op_id, G.map_id]
  have : Fibration (P n).π :=
    fibration_simplicialMappingSpace_pullbackObjObjπ D.hi hE (P n)
  have : SSet.KanComplex (P n).pt :=
    kanComplex_mappingSpace (projectiveCofibrations_initial_to_free _ _)
  rw [SSet.rlp_monomorphisms_iff_isWeakHomotopyEquivalence]
  change SSet.IsWeakHomotopyEquivalence (G.map D.i.op) ↔
    SSet.IsWeakHomotopyEquivalence (G.map (freeStabilizationMap n (𝟙_ _)).op)
  conv_rhs => rw [← D.fac, op_comp, G.map_comp]
  exact (SSet.isWeakHomotopyEquivalence_section_comp_iff _ _ he).symm

/-- Each object right orthogonal in the lifting sense to the localization cells is an
Ω-spectrum. -/
theorem isOmegaSpectrum_of_rlp_localizationCells {E : SymmetricSpectrum}
    (hE : localizationCells.rlp (terminal.from E)) : IsOmegaSpectrum E := by
  rw [isOmegaSpectrum_iff_levelFibrations_and_mappingSpace]
  obtain ⟨h, hf⟩ := (rlp_localizationCells_terminal_from_iff E).1 hE
  refine ⟨h, fun n ↦ ?_⟩
  have := hf n
  exact weakEquivalence_of_isWeakHomotopyEquivalence _

/-- Functorial replacement into the right class generated by the free horns and the
stabilization cells. Its underlying functor is `omegaReplacement.Z`. -/
noncomputable def omegaReplacement :
    MapFactorizationData (localizationCells.rlp.llp.functorCategory SymmetricSpectrum)
      (localizationCells.rlp.functorCategory SymmetricSpectrum)
      (show 𝟭 SymmetricSpectrum ⟶ (Functor.const _).obj (⊤_ SymmetricSpectrum) from
        { app := fun X ↦ terminal.from X
          naturality := fun _ _ _ ↦ terminalIsTerminal.hom_ext _ _ }) :=
  factorizationData _ _ _

/-- The comparison to the replacement is a projective cofibration. -/
theorem projectiveCofibrations_omegaReplacement (X : SymmetricSpectrum) :
    projectiveCofibrations (omegaReplacement.i.app X) :=
  llp_rlp_localizationCells_le_projectiveCofibrations _ (omegaReplacement.hi X)

/-- The replacement of any symmetric spectrum is an Ω-spectrum. -/
theorem isOmegaSpectrum_omegaReplacement (X : SymmetricSpectrum) :
    IsOmegaSpectrum (omegaReplacement.Z.obj X) := by
  apply isOmegaSpectrum_of_rlp_localizationCells
  rw [terminalIsTerminal.hom_ext (terminal.from _) (omegaReplacement.p.app X)]
  exact omegaReplacement.hp X

end TauCeti.SymmetricSpectrum
