/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Bifunctor.Colimit
public import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport
public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
public import TauCeti.Algebra.Homology.Single.Coproduct
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Shift
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.HomotopyCategory.ShortExact
import TauCeti.Algebra.Homology.HomotopyCofiber

/-!
# K-flat cochain complexes

A cochain complex is K-flat if tensoring it with any acyclic complex is acyclic.
Flatness of an object is expressed by exactness of its tensor functor. A flat object
in any integer degree is K-flat. A partial converse holds. If the complex concentrated at `M` in one
degree is K-flat, then `M ⊗ -` preserves monomorphisms.
The bounded and bounded-above criteria for complexes of
flat objects follow by totalization in `TauCeti.Algebra.Homology.Monoidal.KFlat.Total`.
The statements apply to modules and to sheaves of modules without choosing points
of the underlying site.

K-flatness is invariant under homotopy equivalence and shifts, and has the two out of three
property in degreewise split short exact sequences, so the mapping cone of a morphism of K-flat
complexes is K-flat. Tensoring with a K-flat complex preserves quasi-isomorphisms, and this
characterizes K-flat complexes; it is the property that makes K-flat complexes compute derived
tensor products.

K-flat complexes are closed under colimits whose shape has exact colimits in the
underlying category and commutes with tensoring by each object, such as filtered
colimits of modules. A complex with zero differentials is the coproduct of its terms,
so it is K-flat when its terms are flat and countable coproducts are exact and commute
with tensoring on the right. Some bound or condition on the differentials is needed.
An unbounded acyclic complex of flat objects need not be
K-flat. K-flat resolutions of unbounded complexes are constructed in
`TauCeti.Algebra.Homology.Monoidal.KFlat.Resolution`.

The totalized tensor product of K-flat complexes `P` and `Q` is K-flat when the coproduct
preservation conditions for the associator hold for `P`, `Q` and each test complex.
In particular, iterated tensor products of K-flat models in the monoidal category of
cochain complexes need no further K-flat resolutions of the intermediate products.

## Main definitions and results

* `CochainComplex.kFlat`: the object property of K-flat complexes, closed under isomorphisms
  and shifts.
* `CategoryTheory.Limits.IsZero.isKFlat`: every zero complex is K-flat.
* `CochainComplex.isKFlat_of_homotopyEquiv`, `CochainComplex.isKFlat_shift_iff`: invariance
  under homotopy equivalence and shifts.
* `CategoryTheory.ShortComplex.ShortExact.isKFlat_X₁`, `isKFlat_X₂`, `isKFlat_X₃`: two out of
  three in a degreewise split short exact sequence.
* `CochainComplex.isKFlat_mappingCone`: mapping cones of morphisms of K-flat complexes.
* `CochainComplex.quasiIso_id_tensorHom`, `CochainComplex.isKFlat_iff_quasiIso_id_tensorHom`:
  tensoring with a K-flat complex preserves quasi-isomorphisms, and this characterizes
  K-flatness.
* `CochainComplex.isKFlat_single_of_flat`, `CochainComplex.isKFlat_tensorUnit`: stalks of flat
  objects and the monoidal unit complex are K-flat.
* `CochainComplex.IsKFlat.preservesMonomorphisms_tensorLeft`: if `M` in a single degree is
  K-flat, then `M ⊗ -` preserves monomorphisms.
* `HomologicalComplex.Acyclic.mapHomologicalComplex_tensorRight`: in a braided category,
  tensoring on the right with a flat object preserves acyclic complexes.
* `CochainComplex.isKFlat_of_isColimit`: closure under suitable colimits.
* `CochainComplex.isKFlat_of_d_eq_zero`: complexes with zero differentials and flat terms are
  K-flat.
* `CochainComplex.isKFlat_tensorUnit'`: the monoidal unit `𝟙_ (CochainComplex C ℤ)` is K-flat.
* `CochainComplex.isKFlat_tensorObj`, `CochainComplex.isKFlat_tensor`: closure under totalized
  tensor products. Hence K-flat complexes form a monoidal full subcategory
  (`CochainComplex.isMonoidal_kFlat`).

The tensor factor containing the K-flat complex is placed on the left. In a symmetric
monoidal category this is the usual K-flat condition, with the two factors interchanged
by the Koszul symmetry.

## References

* The Stacks Project, Cohomology on Sites, Section 21.17, Flat resolutions.
* The Stacks Project, More on Algebra, Section 15.60, K-flat complexes, in particular Tag
  06Y2 for shifts and the two out of three property.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [∀ K L : CochainComplex C ℤ, HasTensor K L]

namespace CochainComplex

/-- A complex is K-flat if tensoring it on the left preserves acyclicity. -/
class IsKFlat (K : CochainComplex C ℤ) : Prop where
  /-- Tensoring a K-flat complex with an acyclic complex gives an acyclic complex. -/
  acyclic_tensor (A : CochainComplex C ℤ) : A.Acyclic → (tensorObj K A).Acyclic

/-- The characteristic acyclicity criterion for K-flatness. -/
lemma isKFlat_iff (K : CochainComplex C ℤ) :
    K.IsKFlat ↔ ∀ A : CochainComplex C ℤ, A.Acyclic → (tensorObj K A).Acyclic :=
  ⟨fun h ↦ h.acyclic_tensor, fun h ↦ ⟨h⟩⟩

/-- Every zero complex is K-flat. -/
theorem _root_.CategoryTheory.Limits.IsZero.isKFlat {P : CochainComplex C ℤ}
    (h : IsZero P) : P.IsKFlat :=
  -- Evaluation of the flipped cochain tensor functor at P is tensorObj P A.
  ⟨fun A _ ↦ acyclic_of_isZero _ (((curriedTensor C).map₂CochainComplex.flip.obj A).map_isZero h)⟩

/-- K-flatness is invariant under an isomorphism of complexes. -/
lemma isKFlat_of_iso {K L : CochainComplex C ℤ} (e : K ≅ L) [K.IsKFlat] :
    L.IsKFlat := by
  constructor
  intro A hA i
  exact ExactAt.of_iso (IsKFlat.acyclic_tensor A hA i)
    (((curriedTensor C).map₂CochainComplex.flip.obj A).mapIso e)

variable (C) in
/-- The object property on `CochainComplex C ℤ` selecting K-flat complexes. -/
protected def kFlat : ObjectProperty (CochainComplex C ℤ) :=
  fun K ↦ K.IsKFlat

@[simp]
lemma kFlat_iff (K : CochainComplex C ℤ) :
    CochainComplex.kFlat C K ↔ K.IsKFlat := (Iff.rfl)

variable (C) in
instance : (CochainComplex.kFlat C).IsClosedUnderIsomorphisms where
  of_iso e hK := by
    rw [kFlat_iff] at hK ⊢
    exact isKFlat_of_iso e

/-- K-flatness is invariant under homotopy equivalence, so it is a property of objects of the
homotopy category. -/
theorem isKFlat_of_homotopyEquiv {K L : CochainComplex C ℤ} (e : HomotopyEquiv K L)
    [K.IsKFlat] : L.IsKFlat := by
  constructor
  intro A hA i
  exact (exactAt_iff_of_quasiIsoAt
    (HomotopyEquiv.mapBifunctor (curriedTensor C) (.up ℤ) e (HomotopyEquiv.refl A)).hom i).1
      (IsKFlat.acyclic_tensor A hA i)

/-- A shift of a K-flat complex is K-flat. -/
instance isKFlat_shift (K : CochainComplex C ℤ) [K.IsKFlat] (n : ℤ) : (K⟦n⟧).IsKFlat := by
  constructor
  intro A hA i
  refine ExactAt.of_iso ?_ (mapBifunctorShift₁Iso K A (curriedTensor C) n).symm
  exact (exactAt_shift_iff (tensorObj K A) n i (n + i) rfl).2 (IsKFlat.acyclic_tensor A hA _)

/-- A complex is K-flat if and only if any of its shifts is. -/
@[simp]
lemma isKFlat_shift_iff (K : CochainComplex C ℤ) (n : ℤ) : (K⟦n⟧).IsKFlat ↔ K.IsKFlat :=
  ⟨fun _ ↦ isKFlat_of_iso (K := (K⟦n⟧)⟦-n⟧)
    ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app K),
    fun _ ↦ inferInstance⟩

variable (C) in
instance : (CochainComplex.kFlat C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK ↦ by
    rw [kFlat_iff] at hK
    rw [ObjectProperty.prop_shift_iff, kFlat_iff]
    infer_instance⟩

end CochainComplex

namespace CategoryTheory.ShortComplex.ShortExact

/-- K-flatness is preserved by degreewise split extensions of complexes. -/
theorem isKFlat_X₂ {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) [∀ i, IsSplitMono (S.f.f i)]
    [S.X₁.IsKFlat] [S.X₃.IsKFlat] : S.X₂.IsKFlat := by
  constructor
  intro A hA
  exact (shortExact_tensorRightShortComplex A S hS).acyclic_X₂
    (CochainComplex.IsKFlat.acyclic_tensor A hA) (CochainComplex.IsKFlat.acyclic_tensor A hA)

/-- K-flatness passes to the subcomplex in a degreewise split extension of complexes whose
middle and quotient terms are K-flat. -/
theorem isKFlat_X₁ {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) [∀ i, IsSplitMono (S.f.f i)]
    [S.X₂.IsKFlat] [S.X₃.IsKFlat] : S.X₁.IsKFlat := by
  constructor
  intro A hA
  have h₂ := CochainComplex.IsKFlat.acyclic_tensor (K := S.X₂) A hA
  have h₃ := CochainComplex.IsKFlat.acyclic_tensor (K := S.X₃) A hA
  have hT := shortExact_tensorRightShortComplex A S hS
  exact hT.acyclic_X₁ ((_root_.quasiIso_iff _).2 fun i ↦
    (quasiIsoAt_iff_exactAt _ i (h₂ i)).2 (h₃ i))

/-- K-flatness passes to the quotient in a degreewise split extension of complexes whose
subcomplex and middle terms are K-flat. -/
theorem isKFlat_X₃ {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) [∀ i, IsSplitMono (S.f.f i)]
    [S.X₁.IsKFlat] [S.X₂.IsKFlat] : S.X₃.IsKFlat := by
  constructor
  intro A hA
  have h₁ := CochainComplex.IsKFlat.acyclic_tensor (K := S.X₁) A hA
  have h₂ := CochainComplex.IsKFlat.acyclic_tensor (K := S.X₂) A hA
  have hT := shortExact_tensorRightShortComplex A S hS
  exact hT.acyclic_X₃ ((_root_.quasiIso_iff _).2 fun i ↦
    (quasiIsoAt_iff_exactAt _ i (h₁ i)).2 (h₂ i))

end CategoryTheory.ShortComplex.ShortExact

omit [∀ K L : CochainComplex C ℤ, HasTensor K L] in
/-- In a braided monoidal abelian category, tensoring on the right with a flat object `G` preserves
acyclic complexes: by the braiding, `- ⊗ G` is isomorphic to `G ⊗ -`, which is exact. -/
theorem HomologicalComplex.Acyclic.mapHomologicalComplex_tensorRight [BraidedCategory C]
    {ι : Type*} {c : ComplexShape ι} {E : HomologicalComplex C c} (hE : E.Acyclic) (G : C)
    [PreservesFiniteLimits (tensorLeft G)] [PreservesFiniteColimits (tensorLeft G)] :
    (((tensorRight G).mapHomologicalComplex c).obj E).Acyclic := by
  have : PreservesFiniteLimits (tensorRight G) :=
    preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight G)
  have : PreservesFiniteColimits (tensorRight G) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight G)
  exact fun i ↦ (hE i).map (tensorRight G)

namespace CochainComplex

/-- A flat object placed in any integer degree is K-flat. -/
theorem isKFlat_single_of_flat (M : C) (n : ℤ)
    [PreservesFiniteLimits (tensorLeft M)] [PreservesFiniteColimits (tensorLeft M)] :
    IsKFlat ((single C (.up ℤ) n).obj M) := by
  constructor
  intro A hA i
  let e := ((curriedTensor C).mapBifunctorSingleRowNatIso M n).app A
  refine ExactAt.of_iso (L := tensorObj ((single C (.up ℤ) n).obj M) A) ?_ e.symm
  exact (exactAt_shift_iff (((tensorLeft M).mapHomologicalComplex (.up ℤ)).obj A)
    (-n) i (-n + i) rfl).2 ((hA _).map (tensorLeft M))

/-- The unit cochain complex `HomologicalComplex.tensorUnit C (.up ℤ)` is K-flat. -/
instance isKFlat_tensorUnit : IsKFlat (HomologicalComplex.tensorUnit C (.up ℤ)) := by
  have : PreservesFiniteLimits (tensorLeft (𝟙_ C)) :=
    preservesFiniteLimits_of_natIso (MonoidalCategory.leftUnitorNatIso C).symm
  have : PreservesFiniteColimits (tensorLeft (𝟙_ C)) :=
    preservesFiniteColimits_of_natIso (MonoidalCategory.leftUnitorNatIso C).symm
  exact isKFlat_single_of_flat (𝟙_ C) 0

/-- The mapping cone of a morphism between K-flat complexes is K-flat. -/
instance isKFlat_mappingCone {K L : CochainComplex C ℤ} (φ : K ⟶ L) [K.IsKFlat] [L.IsKFlat] :
    (mappingCone φ).IsKFlat := by
  let S := mappingCone.triangleRotateShortComplex φ
  have hS : S.ShortExact := mappingCone.shortExact_triangleRotateShortComplex φ
  have (n : ℤ) : IsSplitMono (S.f.f n) :=
    (mappingCone.triangleRotateShortComplexSplitting φ n).isSplitMono_f
  have : S.X₁.IsKFlat := inferInstanceAs L.IsKFlat
  have : S.X₃.IsKFlat := inferInstanceAs (K⟦(1 : ℤ)⟧).IsKFlat
  exact hS.isKFlat_X₂

section QuasiIso

variable (K : CochainComplex C ℤ) [K.IsKFlat]

/-- Tensoring with a K-flat complex preserves quasi-isomorphisms which are split monomorphisms in
each degree: their cokernel is acyclic, and stays so after tensoring. -/
private lemma quasiIso_id_tensorHom_of_isSplitMono {A B : CochainComplex C ℤ} (i : A ⟶ B)
    [QuasiIso i] [∀ n, IsSplitMono (i.f n)] : QuasiIso (tensorHom (𝟙 K) i) := by
  have : Mono i := mono_of_mono_f i fun _ ↦ inferInstance
  have hS := TauCeti.cokernelSequence_shortExact i
  have (n : ℤ) : IsSplitMono ((ShortComplex.cokernelSequence i).f.f n) :=
    inferInstanceAs (IsSplitMono (i.f n))
  have hA : (ShortComplex.cokernelSequence i).X₃.Acyclic := hS.quasiIso_f_iff.1 ‹_›
  exact (shortExact_tensorLeftShortComplex K hS).quasiIso_f_iff.2
    (IsKFlat.acyclic_tensor _ hA)

/-- Tensoring with a K-flat complex preserves the projection `Z ⊞ B ⟶ B` when `Z` is acyclic: its
kernel `Z` stays acyclic after tensoring. -/
private lemma quasiIso_id_tensorHom_biprod_snd {Z B : CochainComplex C ℤ} (hZ : Z.Acyclic) :
    QuasiIso (tensorHom (𝟙 K) (biprod.snd : Z ⊞ B ⟶ B)) := by
  have hS := (ShortComplex.Splitting.ofHasBinaryBiproduct Z B).shortExact
  have (n : ℤ) : IsSplitMono ((biprod.inl : Z ⟶ Z ⊞ B).f n) :=
    IsSplitMono.mk' ⟨(biprod.fst : Z ⊞ B ⟶ Z).f n, by rw [← comp_f, biprod.inl_fst, id_f]⟩
  exact (shortExact_tensorLeftShortComplex K hS).quasiIso_g_iff.2 (IsKFlat.acyclic_tensor _ hZ)

/-- **Tensoring with a K-flat complex preserves quasi-isomorphisms.** -/
instance quasiIso_id_tensorHom {A B : CochainComplex C ℤ} (f : A ⟶ B) [QuasiIso f] :
    QuasiIso (tensorHom (𝟙 K) f) := by
  -- Factor `f` as `A ⟶ Z ⊞ B ⟶ B`, where `Z` is the acyclic mapping cone of `𝟙 A`, the first map
  -- is `(inr, f)`, split in each degree, and the second is the projection.
  let Z := homotopyCofiber (𝟙 A)
  have hZ : Z.Acyclic := homotopyCofiber.acyclic_id A fun j ↦ ⟨j - 1, by simp⟩
  let i : A ⟶ Z ⊞ B := biprod.lift (homotopyCofiber.inr (𝟙 A)) f
  have (n : ℤ) : IsSplitMono (i.f n) := IsSplitMono.mk'
    { retraction := (biprod.fst : Z ⊞ B ⟶ Z).f n ≫ homotopyCofiber.sndX (𝟙 A) n
      id := by
        rw [← Category.assoc, ← comp_f, biprod.lift_fst, homotopyCofiber.inr_f,
          homotopyCofiber.inrX_sndX] }
  have hf : i ≫ biprod.snd = f := biprod.lift_snd _ _
  have : QuasiIso (biprod.snd : Z ⊞ B ⟶ B) :=
    ((ShortComplex.Splitting.ofHasBinaryBiproduct Z B).shortExact).quasiIso_g_iff.2 hZ
  have : QuasiIso i := (quasiIso_iff_comp_right i biprod.snd).1 (hf ▸ ‹_›)
  have := quasiIso_id_tensorHom_of_isSplitMono K i
  have := quasiIso_id_tensorHom_biprod_snd K (B := B) hZ
  have e : tensorHom (𝟙 K) f = tensorHom (𝟙 K) i ≫ tensorHom (𝟙 K) biprod.snd := by
    simpa [hf] using mapBifunctorMap_comp (curriedTensor C) (.up ℤ) (𝟙 K) (𝟙 K) i biprod.snd
  rw [e]
  infer_instance

end QuasiIso

open ZeroObject in
/-- A complex is K-flat if and only if tensoring with it preserves quasi-isomorphisms. -/
theorem isKFlat_iff_quasiIso_id_tensorHom (K : CochainComplex C ℤ) :
    K.IsKFlat ↔ ∀ ⦃A B : CochainComplex C ℤ⦄ (f : A ⟶ B) [QuasiIso f],
      QuasiIso (tensorHom (𝟙 K) f) := by
  refine ⟨fun _ _ _ f _ ↦ inferInstance, fun h ↦ ⟨fun A hA i ↦ ?_⟩⟩
  have : QuasiIso (0 : A ⟶ 0) := (quasiIso_iff _).2 fun j ↦
    (quasiIsoAt_iff_exactAt' _ j (acyclic_of_isZero _ (isZero_zero _) j)).2 (hA j)
  have hz : IsZero (tensorObj K (0 : CochainComplex C ℤ)) :=
    ((curriedTensor C).mapBifunctorLeft (.up ℤ) (.up ℤ) K).map_isZero (isZero_zero _)
  exact (quasiIsoAt_iff_exactAt' (tensorHom (𝟙 K) (0 : A ⟶ 0)) i
    (acyclic_of_isZero _ hz i)).1 inferInstance

/-- If the complex concentrated at `M` in degree `n` is K-flat, tensoring on the left by
`M` preserves monomorphisms. -/
theorem IsKFlat.preservesMonomorphisms_tensorLeft {M : C} {n : ℤ}
    (hK : IsKFlat ((single C (.up ℤ) n).obj M)) : (tensorLeft M).PreservesMonomorphisms := by
  let T := tensorLeft M
  let G := T.mapHomologicalComplex (.up ℤ)
  have hG {A B : CochainComplex C ℤ} (π : A ⟶ B) (hπ : QuasiIso π) :
      QuasiIso (G.map π) := by
    apply (quasiIso_shift_iff (G.map π) (-n)).mp
    apply (NatIso.quasiIso_map_iff ((curriedTensor _).mapBifunctorSingleRowNatIso M n) π).mp
    exact quasiIso_id_tensorHom ((single C (.up ℤ) n).obj M) π
  constructor
  intro X Y f hf
  let S := single C (.up ℤ) 0
  -- Degree -1 cohomology of the tensored cone detects the kernel of T.map f.
  have hs := (TauCeti.cokernelSequence_shortExact f).map_of_exact S
  have hπ := hG _ (mappingCone.quasiIso_descShortComplex hs)
  have hz : (G.obj (S.obj (Limits.cokernel f))).ExactAt (-1) :=
    ExactAt.of_iso (exactAt_single_obj (.up ℤ) 0 _ (-1) (by decide))
      ((singleMapHomologicalComplex T (.up ℤ) 0).app _).symm
  have he : (G.obj (mappingCone (S.map f))).ExactAt (-1) :=
    (quasiIsoAt_iff_exactAt' _ (-1) hz).mp (hπ.quasiIsoAt (-1))
  have hm := ((exactAt_mappingCone_iff (G.map (S.map f)) (-1)).mp
    (ExactAt.of_iso he (mappingCone.mapHomologicalComplexIso (S.map f) T))).2
  rw [neg_add_cancel] at hm
  let H := HomologicalComplex.homologyFunctor C (.up ℤ) 0
  let e : (S ⋙ G) ⋙ H ≅ T :=
    Functor.isoWhiskerRight (singleMapHomologicalComplex T (.up ℤ) 0) H ≪≫
      Functor.associator T S H ≪≫
      Functor.isoWhiskerLeft T (homologyFunctorSingleIso _ _ _) ≪≫ T.rightUnitor
  have : Mono (((S ⋙ G) ⋙ H).map f) := hm
  rw [← NatIso.naturality_1 e f]
  infer_instance

section Colimit

variable {S : Type*} [Category* S] [HasColimitsOfShape S C] [HasExactColimitsOfShape S C]
  [∀ X : C, PreservesColimitsOfShape S (tensorRight X)]

/-- A colimit of K-flat complexes is K-flat, for colimits of a shape that are exact in `C` and
commute with tensoring by each object. For modules over a commutative ring this applies to every
filtered colimit. -/
theorem isKFlat_of_isColimit {G : S ⥤ CochainComplex C ℤ} {s : Cocone G} (hs : IsColimit s)
    [∀ j, (G.obj j).IsKFlat] : s.pt.IsKFlat := by
  have (X : C) : PreservesColimitsOfShape S ((curriedTensor C).flip.obj X) :=
    inferInstanceAs (PreservesColimitsOfShape S (tensorRight X))
  constructor
  intro A hA i
  -- tensoring with `A` and then taking homology in degree `i` preserves the colimit, and the
  -- homology of each `G j ⊗ A` vanishes
  have hH := isColimitOfPreserves (homologyFunctor C (.up ℤ) i)
    (isColimitOfPreserves ((curriedTensor C).map₂CochainComplex.flip.obj A) hs)
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  exact hH.hom_ext fun j ↦
    ((exactAt_iff_isZero_homology _ _).1 (IsKFlat.acyclic_tensor A hA i)).eq_of_src _ _

end Colimit

section ZeroDifferential

variable [HasColimitsOfShape (Discrete ℤ) C] [HasExactColimitsOfShape (Discrete ℤ) C]
  [∀ X : C, PreservesColimitsOfShape (Discrete ℤ) (tensorRight X)]

/-- A cochain complex with zero differentials and flat terms is K-flat, when countable
coproducts in `C` are exact and commute with tensoring by each object. -/
theorem isKFlat_of_d_eq_zero (K : CochainComplex C ℤ) (hK : ∀ i j, K.d i j = 0)
    [∀ i, PreservesFiniteLimits (tensorLeft (K.X i))]
    [∀ i, PreservesFiniteColimits (tensorLeft (K.X i))] : K.IsKFlat := by
  have (n : Discrete ℤ) :
      IsKFlat ((Discrete.functor fun n ↦ (single C (.up ℤ) n).obj (K.X n)).obj n) :=
    isKFlat_single_of_flat _ n.as
  exact isKFlat_of_isColimit (G := Discrete.functor fun n ↦ (single C (.up ℤ) n).obj (K.X n))
    (HomologicalComplex.isColimitCofanSingleOfDEqZero K hK)

/-- A functor preserving zero morphisms maps a zero-differential complex to a K-flat complex when
its terms have flat images, provided countable coproducts in the target are exact and commute with
tensoring on the right. -/
theorem _root_.CategoryTheory.Functor.isKFlat_map_graded
    {B : Type*} [Category* B] [HasZeroMorphisms B] (F : B ⥤ C) [F.PreservesZeroMorphisms]
    (A : ℤ → B)
    [∀ n, PreservesFiniteLimits (tensorLeft (F.obj (A n)))]
    [∀ n, PreservesFiniteColimits (tensorLeft (F.obj (A n)))] :
    IsKFlat ((F.mapHomologicalComplex (.up ℤ)).obj (HomologicalComplex.graded (.up ℤ) A)) := by
  rw [F.mapHomologicalComplex_obj_graded]
  exact isKFlat_of_d_eq_zero _ fun _ _ ↦ rfl

end ZeroDifferential

section TensorUnit

variable [∀ (X Y : GradedObject ℤ C), GradedObject.HasTensor X Y]
  [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X Y Z]

/-- The monoidal unit of cochain complexes, the unit `𝟙_ C` placed in degree `0`, is K-flat. -/
instance isKFlat_tensorUnit' : (𝟙_ (CochainComplex C ℤ)).IsKFlat :=
  ⟨fun A hA i ↦ (hA i).of_iso (λ_ A).symm⟩

end TensorUnit

/-- The totalized tensor product of K-flat complexes `P` and `Q` is K-flat if, for each complex
`A`, tensoring on the right by each term of `A` preserves the coproducts defining `tensorObj P Q`
and tensoring on the left by each term of `P` preserves those defining `tensorObj Q A`. -/
instance isKFlat_tensorObj (P Q : CochainComplex C ℤ) [P.IsKFlat] [Q.IsKFlat]
    [∀ A, HasGoodTensor₁₂ P Q A] [∀ A, HasGoodTensor₂₃ P Q A] :
    IsKFlat (tensorObj P Q) where
  acyclic_tensor A hA i :=
    (IsKFlat.acyclic_tensor (K := P) _ (IsKFlat.acyclic_tensor (K := Q) A hA) i).of_iso
      (HomologicalComplex.associator P Q A).symm

/-- In the monoidal category of cochain complexes, the tensor product of two K-flat complexes
is K-flat without any boundedness or braiding assumption. -/
instance isKFlat_tensor {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C]
    [∀ (X Y : GradedObject ℤ C), GradedObject.HasTensor X Y]
    [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
    [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X Y Z]
    (P Q : CochainComplex C ℤ) [P.IsKFlat] [Q.IsKFlat] : (P ⊗ Q).IsKFlat :=
  inferInstanceAs (IsKFlat (HomologicalComplex.tensorObj P Q))

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃ in
/-- K-flat complexes contain the monoidal unit and are closed under tensor products, so they form a
monoidal full subcategory of the cochain complexes. -/
instance isMonoidal_kFlat {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C]
    [∀ (X Y : GradedObject ℤ C), GradedObject.HasTensor X Y]
    [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X Y Z]
    [∀ (X Y Z : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X Y Z] :
    (CochainComplex.kFlat C).IsMonoidal where
  prop_unit := (kFlat_iff _).2 inferInstance
  prop_tensor K L hK hL :=
    have := (kFlat_iff K).1 hK
    have := (kFlat_iff L).1 hL
    (kFlat_iff _).2 inferInstance

end CochainComplex
