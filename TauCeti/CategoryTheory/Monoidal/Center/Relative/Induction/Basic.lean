/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Induction.Term
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.OfHom
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Preadditive
public import TauCeti.CategoryTheory.Semisimple.DualBasis

/-!
# Induction into the centre of a tensor functor

Let `C` be a rigid, `k`-linear, finite semisimple abelian monoidal category over an algebraically
closed field `k`, with finitely many simple classes and finite-dimensional morphism spaces, as a
fusion category is (simplicity of the unit is not needed). Let `D` be a `k`-linear monoidal
category with bilinear tensor product and finite biproducts, which need be neither rigid nor
abelian, and let `F : C ⥤ D` be a strong monoidal, additive, `k`-linear functor. The tensor product
of `C` is not assumed to be `k`-bilinear. For `V : D` the object

`I_F V = ⨁ S, F S ⊗ V ⊗ F Sᘁ`,

summed over the simple classes `S` of `C`, carries a canonical half-braiding relative to `F`, and
`V ↦ I_F V` is a functor `D ⥤ Z(F)` into the centre of `F`
(`CategoryTheory.Functor.RelativeCenter`), the induction functor of `F`. Mathematically it is
right adjoint to the forgetful functor `Z(F) ⥤ D`; for `F` the identity it is the induction
functor `CategoryTheory.Center.induction` into the Drinfeld centre, whose construction this file
follows with `F` inserted. Compared with the coinduction functor, the left adjoint of the
forgetful functor, it shows that every object of `Z(F)` is projective relative to the central
comonad when the global dimension of `C` is nonzero, which is the input for the vanishing of the
Davydov–Yetter cohomology of `F`. This file constructs the functor, not the adjunction.

The component of the half-braiding `I_F V ⊗ F U ⟶ F U ⊗ I_F V` from the summand of `S` to that
of `T` is, up to associators,

`∑ i, (F bᵢ ≫ δ) ▷ V ▷ F Sᘁ ▷ F U ≫ F U ◁ F T ◁ V ◁ (μ ≫ F m(bᵢ*))`,

where `bᵢ` runs over a basis of `S ⟶ U ⊗ T` in `C`, `bᵢ*` over the dual basis of `U ⊗ T ⟶ S`,
`m(g) : Sᘁ ⊗ U ⟶ Tᘁ` is the mate `CategoryTheory.ExactPairing.unrotateEquiv` of `g`, and `μ` and `δ`
are the tensor comparisons of `F`. The dual bases live in `C`, so the arguments for the Drinfeld
centre apply: naturality in `U` is the naturality of the canonical element `∑ i, bᵢ* ⊗ bᵢ`, and
compatibility with the tensorator of `F` follows from the computation of the canonical element of
`S ⟶ U ⊗ U' ⊗ R` through the simple constituents of `U' ⊗ R`. At the unit of `C` the
components are the unitors conjugated by the unit of `F`. Since `C` is left rigid, the family is
invertible (`CategoryTheory.Functor.RelativeHalfBraiding.ofHom`).

## Main declarations

The summands `CategoryTheory.Functor.RelativeCenter.inductionTerm` of the half-braiding and their
laws are in `TauCeti.CategoryTheory.Monoidal.Center.Relative.Induction.Term`.

* `CategoryTheory.Functor.RelativeCenter.inductionβComponent`: the components of the
  half-braiding, independent of the chosen basis by
  `CategoryTheory.Functor.RelativeCenter.inductionβComponent_eq`;
* `CategoryTheory.Functor.RelativeCenter.inductionObj` and
  `CategoryTheory.Functor.RelativeCenter.inductionβHom`: the object `⨁ S, F S ⊗ V ⊗ F Sᘁ` and its
  half-braiding, characterized by its components
  (`CategoryTheory.Functor.RelativeCenter.ι_whiskerRight_inductionβHom_whiskerLeft_π`);
* `CategoryTheory.Functor.RelativeCenter.inductionHalfBraiding` and
  `CategoryTheory.Functor.RelativeCenter.inductionCenterObj`: the resulting object of `Z(F)`;
* `CategoryTheory.Functor.RelativeCenter.induction`: the induction functor `D ⥤ Z(F)`, additive
  and `k`-linear.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Definitions 3.1 and 3.2, for the
  centre of a tensor functor.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.13
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RelativeCenter

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (V : D)

/-- The component `(F S ⊗ V ⊗ F Sᘁ) ⊗ F U ⟶ F U ⊗ F T ⊗ V ⊗ F Tᘁ` of the half-braiding of
`inductionObj F V`, for simple classes `S` and `T`: the sum of `inductionTerm` over a basis of
`S ⟶ U ⊗ T` and its dual basis. It does not depend on the basis (`inductionβComponent_eq`). -/
def inductionβComponent (U : C) (S T : SimpleClasses C) :
    (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) ⊗ F.obj U ⟶ F.obj U ⊗ F.obj T.repr ⊗ V ⊗ F.obj T.reprᘁ :=
  ∑ i, inductionTerm k F V ((Module.finBasis k (S.repr ⟶ U ⊗ T.repr)).homDual i)
    (Module.finBasis k (S.repr ⟶ U ⊗ T.repr) i)

/-- `inductionβComponent` may be computed with any basis of `S ⟶ U ⊗ T`. -/
theorem inductionβComponent_eq (U : C) (S T : SimpleClasses C) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι k (S.repr ⟶ U ⊗ T.repr)) :
    inductionβComponent k F V U S T = ∑ i, inductionTerm k F V (b.homDual i) (b i) :=
  Basis.sum_homDual_eq _ _ _

/-- The components of the half-braiding are natural in the object braided past. -/
theorem whiskerLeft_comp_inductionβComponent {U U' : C} (f : U ⟶ U') (S T : SimpleClasses C) :
    (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) ◁ F.map f ≫ inductionβComponent k F V U' S T =
      inductionβComponent k F V U S T ≫ F.map f ▷ (F.obj T.repr ⊗ V ⊗ F.obj T.reprᘁ) := by
  simp only [inductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerLeft_comp_inductionTerm, inductionTerm_comp_whiskerRight]
  exact (Basis.sum_homDual_comp _ _ (f ▷ T.repr) (inductionTerm k F V)).symm

/-- The components of the half-braiding are natural in `V`. -/
theorem whiskerRight_comp_inductionβComponent {V' : D} (h : V ⟶ V') (U : C)
    (S T : SimpleClasses C) :
    (F.obj S.repr ◁ h ▷ F.obj S.reprᘁ) ▷ F.obj U ≫ inductionβComponent k F V' U S T =
      inductionβComponent k F V U S T ≫ F.obj U ◁ F.obj T.repr ◁ h ▷ F.obj T.reprᘁ := by
  simp only [inductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerRight_comp_inductionTerm]

/-- At the unit object, the diagonal components of the half-braiding are the unitors, conjugated
by the unit of `F`. -/
theorem whiskerLeft_ε_comp_inductionβComponent_tensorUnit_self (S : SimpleClasses C) :
    (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) ◁ ε F ≫ inductionβComponent k F V (𝟙_ C) S S =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ ε F ▷ (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) := by
  rw [inductionβComponent, Basis.sum_homDual_eq_of_iso _ (λ_ S.repr).symm,
    Iso.symm_inv, Iso.symm_hom, whiskerLeft_ε_comp_inductionTerm_leftUnitor]

/-- At the unit object, the off-diagonal components of the half-braiding vanish. -/
theorem inductionβComponent_tensorUnit_of_ne {S T : SimpleClasses C} (h : S ≠ T) :
    inductionβComponent k F V (𝟙_ C) S T = 0 := by
  have := SimpleClasses.homOrthogonal_repr (D := C) h
  exact Basis.sum_homDual_eq_zero_of_iso _ (λ_ T.repr) _

variable [Fintype (SimpleClasses C)]

/-- The components of the half-braiding at `Y ⊗ Z`, after the tensorator of `F`, are composites of
those at `Y` and at `Z`, summed over the intermediate simple class. -/
theorem whiskerLeft_μ_comp_inductionβComponent_tensor [MonoidalPreadditive C] (Y Z : C)
    (S R : SimpleClasses C) :
    (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) ◁ μ F Y Z ≫ inductionβComponent k F V (Y ⊗ Z) S R =
      ∑ T, (α_ _ _ _).inv ≫ inductionβComponent k F V Y S T ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        F.obj Y ◁ inductionβComponent k F V Z T R ≫ (α_ _ _ _).inv ≫
        μ F Y Z ▷ (F.obj R.repr ⊗ V ⊗ F.obj R.reprᘁ) := by
  rw [inductionβComponent, sum_homDual_tensor_eq_sum_whiskerLeft_homDual Y Z R.repr _
    (fun T ↦ Module.finBasis k (T.repr ⟶ Z ⊗ R.repr))
    (fun T ↦ Module.finBasis k (S.repr ⟶ Y ⊗ T.repr))]
  simp only [inductionβComponent, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp, whiskerLeft_μ_comp_inductionTerm_tensor]

variable [HasFiniteBiproducts D]

/-- The summand `F S ⊗ V ⊗ F Sᘁ` of `inductionObj F V` indexed by the simple class `S`. -/
abbrev inductionSummand (S : SimpleClasses C) : D :=
  F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ

/-- The object `⨁ S, F S ⊗ V ⊗ F Sᘁ` of `D`, summed over the simple classes `S` of `C`. It
underlies the image of `V` under the induction functor of `F`. -/
abbrev inductionObj : D :=
  ⨁ inductionSummand F V

/-- The half-braiding of `inductionObj F V` at `U`, assembled from the components
`inductionβComponent`. -/
def inductionβHom (U : C) : inductionObj F V ⊗ F.obj U ⟶ F.obj U ⊗ inductionObj F V :=
  ∑ S, ∑ T, biproduct.π (inductionSummand F V) S ▷ F.obj U ≫ inductionβComponent k F V U S T ≫
    F.obj U ◁ biproduct.ι (inductionSummand F V) T

/-- The components of `inductionβHom` are `inductionβComponent`. -/
@[reassoc (attr := simp)]
theorem ι_whiskerRight_inductionβHom_whiskerLeft_π (U : C) (S T : SimpleClasses C) :
    biproduct.ι (inductionSummand F V) S ▷ F.obj U ≫ inductionβHom k F V U ≫
      F.obj U ◁ biproduct.π (inductionSummand F V) T = inductionβComponent k F V U S T :=
  biproduct.ι_whiskerRight_sum_sum_whiskerLeft_π _ S T

omit [IsAlgClosed k] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [CategoryTheory.Linear k D] [MonoidalLinear k D]
  [F.Monoidal] [F.Additive] [F.Linear k] in
/-- Morphisms `inductionObj F V ⊗ Y ⟶ Y' ⊗ inductionObj F V'` are determined by their
components. -/
theorem inductionObj_hom_ext {V' Y Y' : D}
    {f g : inductionObj F V ⊗ Y ⟶ Y' ⊗ inductionObj F V'}
    (h : ∀ S T, biproduct.ι (inductionSummand F V) S ▷ Y ≫ f ≫
      Y' ◁ biproduct.π (inductionSummand F V') T =
        biproduct.ι (inductionSummand F V) S ▷ Y ≫ g ≫
          Y' ◁ biproduct.π (inductionSummand F V') T) :
    f = g :=
  biproduct.hom_ext_whiskerRight_whiskerLeft h

/-- The half-braiding of `inductionObj F V` is natural in the object braided past. -/
theorem inductionβHom_naturality {U U' : C} (f : U ⟶ U') :
    inductionObj F V ◁ F.map f ≫ inductionβHom k F V U' =
      inductionβHom k F V U ≫ F.map f ▷ inductionObj F V := by
  refine inductionObj_hom_ext F V fun S T ↦ ?_
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
    ← whisker_exchange, ι_whiskerRight_inductionβHom_whiskerLeft_π_assoc,
    whiskerLeft_comp_inductionβComponent]

/-- The half-braiding of `inductionObj F V` is compatible with the tensorator of `F`. -/
theorem inductionβHom_tensor [MonoidalPreadditive C] (Y Z : C) :
    inductionObj F V ◁ μ F Y Z ≫ inductionβHom k F V (Y ⊗ Z) =
      (α_ _ _ _).inv ≫ inductionβHom k F V Y ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        F.obj Y ◁ inductionβHom k F V Z ≫ (α_ _ _ _).inv ≫ μ F Y Z ▷ inductionObj F V := by
  refine inductionObj_hom_ext F V fun S R ↦ ?_
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
    whiskerLeft_μ_comp_inductionβComponent_tensor,
    ← whisker_exchange (μ F Y Z) (biproduct.π (inductionSummand F V) R),
    biproduct.ι_whiskerRight_whiskerRight_whiskerLeft_whiskerLeft_π_assoc]
  simp only [ι_whiskerRight_inductionβHom_whiskerLeft_π, Preadditive.sum_comp, Category.assoc]

/-- The half-braiding of `inductionObj F V` is compatible with the unit of `F`. -/
theorem inductionβHom_tensorUnit :
    inductionObj F V ◁ ε F ≫ inductionβHom k F V (𝟙_ C) =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ ε F ▷ inductionObj F V := by
  classical
  refine inductionObj_hom_ext F V fun S T ↦ ?_
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
    rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  by_cases h : S = T
  · subst h
    rw [biproduct.ι_π_self, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      whiskerLeft_ε_comp_inductionβComponent_tensorUnit_self]
  · rw [biproduct.ι_π_ne _ h, inductionβComponent_tensorUnit_of_ne k F V h]
    simp

/-- The morphism `⨁ S, F S ⊗ V ⊗ F Sᘁ ⟶ ⨁ S, F S ⊗ V' ⊗ F Sᘁ` induced by `h : V ⟶ V'`. -/
abbrev inductionMap {V V' : D} (h : V ⟶ V') : inductionObj F V ⟶ inductionObj F V' :=
  biproduct.map fun S ↦ F.obj S.repr ◁ h ▷ F.obj S.reprᘁ

/-- `inductionMap F h` commutes with the half-braidings of `inductionObj F V` and
`inductionObj F V'`. -/
theorem inductionMap_whiskerRight_comp_inductionβHom {V' : D} (h : V ⟶ V') (U : C) :
    inductionMap F h ▷ F.obj U ≫ inductionβHom k F V' U =
      inductionβHom k F V U ≫ F.obj U ◁ inductionMap F h := by
  refine inductionObj_hom_ext F V fun S T ↦ ?_
  simp only [← MonoidalCategory.comp_whiskerRight_assoc, biproduct.ι_map, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, biproduct.map_π]
  rw [MonoidalCategory.comp_whiskerRight_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
    MonoidalCategory.whiskerLeft_comp, ι_whiskerRight_inductionβHom_whiskerLeft_π_assoc,
    whiskerRight_comp_inductionβComponent]

variable [LeftRigidCategory C] [MonoidalPreadditive C]

/-- The half-braiding relative to `F` of `inductionObj F V = ⨁ S, F S ⊗ V ⊗ F Sᘁ`. Its components
are `inductionβHom k F V`, and its inverse components are obtained from them using left duals
(`CategoryTheory.Functor.RelativeHalfBraiding.ofHom`). -/
def inductionHalfBraiding : F.RelativeHalfBraiding (inductionObj F V) :=
  RelativeHalfBraiding.ofHom (inductionβHom_tensorUnit k F V) (inductionβHom_tensor k F V)
    (inductionβHom_naturality k F V)

/-- The components of `inductionHalfBraiding k F V` are `inductionβHom k F V`. -/
@[simp]
theorem inductionHalfBraiding_β_hom (U : C) :
    ((inductionHalfBraiding k F V).β U).hom = inductionβHom k F V U :=
  RelativeHalfBraiding.ofHom_β_hom _ _ _ U

/-- The object `⨁ S, F S ⊗ V ⊗ F Sᘁ` of the centre of `F`, with the half-braiding
`inductionHalfBraiding`. -/
@[expose]
def inductionCenterObj : F.RelativeCenter :=
  ⟨inductionObj F V, inductionHalfBraiding k F V⟩

/-- The object of `D` underlying `inductionCenterObj k F V` is `inductionObj F V`. -/
@[simp]
theorem inductionCenterObj_obj : (inductionCenterObj k F V).obj = inductionObj F V :=
  rfl

/-- The half-braiding of `inductionCenterObj k F V` is `inductionHalfBraiding k F V`. -/
@[simp]
theorem inductionCenterObj_halfBraiding :
    (inductionCenterObj k F V).halfBraiding = inductionHalfBraiding k F V :=
  rfl

/-- The **induction functor** `D ⥤ Z(F)` of a tensor functor `F` out of a fusion category: it
sends `V` to `⨁ S, F S ⊗ V ⊗ F Sᘁ`, summed over the simple classes `S` of `C`, with the
half-braiding `inductionHalfBraiding` built from dual bases of the spaces `S ⟶ U ⊗ T` of `C`. -/
@[expose]
def induction : D ⥤ F.RelativeCenter where
  obj V := inductionCenterObj k F V
  map h :=
    { f := inductionMap F h
      comm U := by simpa using inductionMap_whiskerRight_comp_inductionβHom k F _ h U }
  map_id V := by
    ext : 1
    exact biproduct.hom_ext _ _ fun S ↦ by simp
  map_comp f g := by
    ext : 1
    exact biproduct.hom_ext _ _ fun S ↦ by simp

/-- The induction functor of `F` sends `V` to `inductionCenterObj k F V`. -/
@[simp]
theorem induction_obj : (induction k F).obj V = inductionCenterObj k F V :=
  rfl

/-- The morphism underlying the induction of `h` is `inductionMap F h`. -/
@[simp]
theorem induction_map_f {V' : D} (h : V ⟶ V') : ((induction k F).map h).f = inductionMap F h :=
  rfl

/-- The induction functor of `F` is additive. -/
instance instAdditiveInduction : (induction k F).Additive where
  map_add {V V'} f g := by
    ext : 1
    -- Re-express the underlying morphism equality at `inductionObj F V ⟶ inductionObj F V'`, where
    -- the biproduct projections can be rewritten.
    change inductionMap F (f + g) = inductionMap F f + inductionMap F g
    refine biproduct.hom_ext _ _ fun S ↦ ?_
    simp [Preadditive.add_comp, MonoidalPreadditive.whiskerLeft_add,
      MonoidalPreadditive.add_whiskerRight]

/-- The induction functor of `F` is `k`-linear. -/
instance instLinearInduction : (induction k F).Linear k where
  map_smul {V V'} f r := by
    ext : 1
    -- Re-express the underlying morphism equality at `inductionObj F V ⟶ inductionObj F V'`, where
    -- the biproduct projections can be rewritten.
    change inductionMap F (r • f) = r • inductionMap F f
    refine biproduct.hom_ext _ _ fun S ↦ ?_
    simp [CategoryTheory.Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight]

end Fusion

end CategoryTheory.Functor.RelativeCenter
