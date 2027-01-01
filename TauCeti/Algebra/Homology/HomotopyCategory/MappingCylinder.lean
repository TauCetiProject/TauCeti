/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import TauCeti.Algebra.Homology.Contractible
public import TauCeti.Algebra.Homology.HomotopyCategory.Variation

/-!
# The mapping cylinder sequence of a cochain map

For `φ : K ⟶ L`, the mapping cylinder replaces `L` by `L ⊞ Cone(𝟙 K)` so that
specialization becomes a degreewise split injection. Its quotient is the unshifted
mapping cone of `φ`. A square of cochain maps acts on all three terms, so one can
make this replacement before forgetting a group action.

The triangle of this degreewise split sequence in the homotopy category is the standard
cone triangle, including its connecting morphism. For an additive functor `F`
and a natural endomorphism of `F` acting trivially on the image of `K`, `variationToCylinder`
factors the difference from the identity through the quotient after applying
`F`. Projection to the image of `L` recovers the usual cone variation after restriction.
The quotient factor is natural in squares and satisfies the variation product law.

This is the replacement used to define variation in SGA 7 II, Exposé XIII, 1.4.3.
We use Mathlib's `CochainComplex.mappingCone.map` and the contraction of the cone of an
identity, together with `Homotopy.biprodInl` and `CochainComplex.mappingCone.variation`.
-/

public section

noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex Pretriangulated

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L K' L' : CochainComplex C ℤ} (φ : K ⟶ L)

/-- The cylinder sequence `K ⟶ L ⊞ Cone(𝟙 K) ⟶ Cone(φ)`. The minus sign on the
second component of the injection makes the quotient restrict to the canonical
inclusion of `L` in the cone. -/
@[expose, implicit_reducible, simps!]
def mappingCylinderSequence : ShortComplex (CochainComplex C ℤ) :=
  let sq : CommSq φ (mappingCone.inr (𝟙 K)) (mappingCone.inr φ)
      (mappingCone.map (𝟙 K) φ (𝟙 K) φ (by simp)) :=
    ⟨(mappingCone.triangleMap (𝟙 K) φ (𝟙 K) φ (by simp)).comm₂.symm⟩
  sq.shortComplex

namespace mappingCylinderSequence

/-- The degreewise splitting projects onto the unshifted copy of `K` with a minus
sign. Its complementary section uses the shifted copy of `K` and the original `L`. -/
def splitting (n : ℤ) :
    ((mappingCylinderSequence φ).map (eval C (.up ℤ) n)).Splitting where
  r := -(biprod.snd : L ⊞ mappingCone (𝟙 K) ⟶ _).f n ≫
    (mappingCone.snd (𝟙 K)).v n n (add_zero n)
  s := (mappingCone.snd φ).v n n (add_zero n) ≫
      (biprod.inl : L ⟶ L ⊞ mappingCone (𝟙 K)).f n +
    (mappingCone.fst φ).val.v n (n + 1) rfl ≫
      (mappingCone.inl (𝟙 K)).v (n + 1) n (by omega) ≫
      (biprod.inr : _ ⟶ L ⊞ mappingCone (𝟙 K)).f n
  f_r := by
    dsimp [mappingCylinderSequence, HomologicalComplex.eval]
    simp
  s_g := by
    dsimp [mappingCylinderSequence, HomologicalComplex.eval]
    apply mappingCone.ext_from φ (n + 1) n rfl <;> simp [add_comp, comp_add]
  id := by
    dsimp [ShortComplex.map, mappingCylinderSequence, HomologicalComplex.eval]
    apply biprodX_ext_from
    · simp [comp_add]
    · apply mappingCone.ext_from _ (n + 1) n rfl <;>
        apply biprodX_ext_to <;> simp [comp_add, add_comp]

@[simp]
lemma splitting_r (n : ℤ) :
    (splitting φ n).r = -(biprod.snd : L ⊞ mappingCone (𝟙 K) ⟶ _).f n ≫
      (mappingCone.snd (𝟙 K)).v n n (add_zero n) :=
  (rfl)

@[simp]
lemma splitting_s (n : ℤ) :
    (splitting φ n).s = (mappingCone.snd φ).v n n (add_zero n) ≫
        (biprod.inl : L ⟶ L ⊞ mappingCone (𝟙 K)).f n +
      (mappingCone.fst φ).val.v n (n + 1) rfl ≫
        (mappingCone.inl (𝟙 K)).v (n + 1) n (by omega) ≫
        (biprod.inr : _ ⟶ L ⊞ mappingCone (𝟙 K)).f n :=
  (rfl)

/-- If the source vanishes through degree `n` and the target below `n`, the
replacement target also vanishes below `n`. -/
lemma isStrictlyGE (n : ℤ) [K.IsStrictlyGE (n + 1)] [L.IsStrictlyGE n] :
    (mappingCylinderSequence φ).X₂.IsStrictlyGE n := by
  rw [mappingCylinderSequence_X₂, isStrictlyGE_iff]
  intro i hi
  have := isStrictlyGE_mappingCone (𝟙 K) (n + 1) (n + 1) n
  rw [(biprodXIso L (mappingCone (𝟙 K)) i).isZero_iff, biprod_isZero_iff]
  exact ⟨L.isZero_of_isStrictlyGE n i hi, (mappingCone (𝟙 K)).isZero_of_isStrictlyGE n i hi⟩

/-- A square induces a morphism of cylinder sequences. On the middle term the map
is the direct sum of the target map and the map of identity cones on the source. -/
def map (ψ : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L') (w : φ ≫ b = a ≫ ψ) :
    mappingCylinderSequence φ ⟶ mappingCylinderSequence ψ where
  τ₁ := a
  τ₂ := biprod.map b (mappingCone.map (𝟙 K) (𝟙 K') a a (by simp))
  τ₃ := mappingCone.map φ ψ a b w
  comm₁₂ := by
    dsimp [mappingCylinderSequence]
    apply biprod.hom_ext
    · simp [w]
    · simpa using (mappingCone.triangleMap (𝟙 K) (𝟙 K') a a (by simp)).comm₂.symm
  comm₂₃ := by
    dsimp [mappingCylinderSequence]
    apply biprod.hom_ext'
    · simpa using (mappingCone.triangleMap φ ψ a b w).comm₂.symm
    · simp only [biprod.inr_map_assoc, biprod.inr_desc,
        biprod.inr_desc_assoc, ← mappingCone.map_comp]
      congr 1 <;> simp [w]

section

variable (ψ : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L') (w : φ ≫ b = a ≫ ψ)

@[simp]
lemma map_τ₁ : (map φ ψ a b w).τ₁ = a := (rfl)

@[simp]
lemma map_τ₂ : (map φ ψ a b w).τ₂ =
    biprod.map b (mappingCone.map (𝟙 K) (𝟙 K') a a (by simp)) := (rfl)

@[simp]
lemma map_τ₃ : (map φ ψ a b w).τ₃ = mappingCone.map φ ψ a b w := (rfl)

end

/-- The identity square induces the identity on the cylinder sequence. -/
@[simp]
lemma map_id : map φ φ (𝟙 _) (𝟙 _) (by simp) = 𝟙 _ := by
  apply ShortComplex.hom_ext
  · rfl
  · dsimp [map, mappingCylinderSequence]
    apply biprod.hom_ext <;> simp [mappingCone.map_id]
  · exact mappingCone.map_id _

/-- The map induced by a composite square is the composite of the induced maps. -/
@[reassoc]
lemma map_comp {K'' L'' : CochainComplex C ℤ} (ψ : K' ⟶ L') (χ : K'' ⟶ L'')
    (a : K ⟶ K') (b : L ⟶ L') (w : φ ≫ b = a ≫ ψ)
    (a' : K' ⟶ K'') (b' : L' ⟶ L'') (w' : ψ ≫ b' = a' ≫ χ) :
    map φ χ (a ≫ a') (b ≫ b') (by rw [reassoc_of% w, w', assoc]) =
      map φ ψ a b w ≫ map ψ χ a' b' w' := by
  apply ShortComplex.hom_ext
  · rfl
  · dsimp [map, mappingCylinderSequence]
    apply biprod.hom_ext <;> simp [← mappingCone.map_comp]
  · exact mappingCone.map_comp _ _ _ _ _ w _ _ w'

/-- Cylinder replacement is functorial on the category of cochain maps. -/
@[expose, simps]
def functor (C : Type*) [Category* C] [Preadditive C] [HasBinaryBiproducts C] :
    Arrow (CochainComplex C ℤ) ⥤ ShortComplex (CochainComplex C ℤ) where
  obj X := mappingCylinderSequence X.hom
  map f := map _ _ f.left f.right f.w.symm
  map_id X := map_id X.hom
  map_comp f g := map_comp _ _ _ _ _ f.w.symm _ _ g.w.symm

/-- The cylinder splitting has the sign of the standard cone triangle. -/
@[simp]
lemma cocycleOfDegreewiseSplit_eq :
    cocycleOfDegreewiseSplit _ (splitting φ) = -mappingCone.fst φ := by
  ext n m h
  subst m
  dsimp [cocycleOfDegreewiseSplit, splitting, mappingCylinderSequence, HomologicalComplex.eval]
  simp [add_comp, mappingCone.d_snd_v (𝟙 K) n (n + 1) rfl, comp_add]

/-- In the homotopy category, projection off the contractible summand identifies
the triangle of the cylinder sequence with the standard cone triangle. The maps
on the source and the cone are identities. -/
def trianglehIso :
    trianglehOfDegreewiseSplit _ (splitting φ) ≅ mappingCone.triangleh φ := by
  let e := HomotopyCategory.isoOfHomotopyEquiv
    ((mappingCone.homotopyToZeroOfId K).biprodInl (K := L))
  refine Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_
  · simp [e, HomotopyCategory.isoOfHomotopyEquiv, ← Functor.map_comp]
  · rw [Iso.refl_hom, comp_id, ← cancel_epi e.hom, Iso.symm_hom, e.hom_inv_id_assoc]
    simp [e, HomotopyCategory.isoOfHomotopyEquiv, ← Functor.map_comp]
  · simp [homOfDegreewiseSplit, mappingCone.triangle]

@[simp]
lemma trianglehIso_hom_hom₁ : (trianglehIso φ).hom.hom₁ = 𝟙 _ := (rfl)

@[simp]
lemma trianglehIso_hom_hom₂ : (trianglehIso φ).hom.hom₂ =
    (HomotopyCategory.quotient C (.up ℤ)).map
      (biprod.fst : L ⊞ mappingCone (𝟙 K) ⟶ L) := by
  simp [trianglehIso, HomotopyCategory.isoOfHomotopyEquiv]

@[simp]
lemma trianglehIso_hom_hom₃ : (trianglehIso φ).hom.hom₃ = 𝟙 _ := (rfl)

@[simp]
lemma trianglehIso_inv_hom₁ : (trianglehIso φ).inv.hom₁ = 𝟙 _ := (rfl)

@[simp]
lemma trianglehIso_inv_hom₂ : (trianglehIso φ).inv.hom₂ =
    (HomotopyCategory.quotient C (.up ℤ)).map
      (biprod.inl : L ⟶ L ⊞ mappingCone (𝟙 K)) := by
  simp [trianglehIso, HomotopyCategory.isoOfHomotopyEquiv]

@[simp]
lemma trianglehIso_inv_hom₃ : (trianglehIso φ).inv.hom₃ = 𝟙 _ := (rfl)

variable {A : Type*} [Category* A] [Abelian A] {X Y : CochainComplex A ℤ} (f : X ⟶ Y)

/-- In an abelian category the cone is the cokernel of the cylinder injection. -/
lemma shortExact : (mappingCylinderSequence f).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n => (splitting f n).shortExact

/-- The cylinder quotient is epic after any additive restriction, by its
degreewise splitting. -/
instance epi_map_g {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Epi ((F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g) :=
  epi_of_epi_f _ fun n => ((splitting φ n).map F).epi_g

variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The sequence remains short exact after any additive change of category,
even if the functor is not exact. -/
lemma shortExact_map :
    ((mappingCylinderSequence φ).map (F.mapHomologicalComplex (.up ℤ))).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n => ((splitting φ n).map F).shortExact

open mappingCone
attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

variable {σ : (F.mapHomologicalComplex (.up ℤ)).obj L ⟶ (F.mapHomologicalComplex (.up ℤ)).obj L}
  (hσ : (F.mapHomologicalComplex (.up ℤ)).map φ ≫ σ =
    (F.mapHomologicalComplex (.up ℤ)).map φ)

/-- After geometric restriction the cone variation factors the difference from
the identity on the original summand and is zero on the contractible summand.
The operator need only exist after applying the additive functor. -/
@[reassoc]
lemma map_g_variation :
    (F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g ≫
      (mapHomologicalComplexIso φ F).hom ≫ variation hσ =
    (F.mapHomologicalComplex (.up ℤ)).map (biprod.fst : L ⊞ mappingCone (𝟙 K) ⟶ L) ≫ (σ - 𝟙 _) := by
  rw [← cancel_epi ((F.mapHomologicalComplex (.up ℤ)).mapBiprod L (mappingCone (𝟙 K))).inv,
    Functor.mapBiprod_inv]
  apply biprod.hom_ext'
  · simp only [biprod.inl_desc_assoc, ← Functor.map_comp_assoc, mappingCylinderSequence_g,
      biprod.inl_desc, biprod.inl_fst]
    rw [← assoc, map_inr, inr_variation, CategoryTheory.Functor.map_id, id_comp]
  · simp only [biprod.inr_desc_assoc, ← Functor.map_comp_assoc, mappingCylinderSequence_g,
      biprod.inr_desc, biprod.inr_fst, Functor.map_zero, zero_comp]
    rw [mapHomologicalComplexIso_hom_map_assoc,
      variation_naturality (comp_id _) hσ _ (by simp [hσ]), variation_id, zero_comp, comp_zero]

/-- A map out of the restricted cylinder quotient is the underlying variation
exactly when its composite with the quotient is the projected difference. -/
lemma eq_variation_iff
    (v : (F.mapHomologicalComplex (.up ℤ)).obj (mappingCone φ) ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj L) :
    v = (mapHomologicalComplexIso φ F).hom ≫ variation hσ ↔
      (F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g ≫ v =
        (F.mapHomologicalComplex (.up ℤ)).map (biprod.fst : L ⊞ mappingCone (𝟙 K) ⟶ L) ≫
          (σ - 𝟙 _) := by
  rw [← cancel_epi ((F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g),
    map_g_variation]

section Action

variable {F} (α : F ⟶ F)
  (hK : (NatTrans.mapHomologicalComplex α (.up ℤ)).app K = 𝟙 _)

/-- Variation with values in the replacement target. For an inertia operator on
the forgetful functor, triviality on the source is the only action hypothesis. -/
def variationToCylinder :
    (F.mapHomologicalComplex (.up ℤ)).obj (mappingCone φ) ⟶
    (F.mapHomologicalComplex (.up ℤ)).obj (mappingCylinderSequence φ).X₂ :=
  (mapHomologicalComplexIso φ F).hom ≫
    variation (σ := (NatTrans.mapHomologicalComplex α (.up ℤ)).app L)
      (by rw [NatTrans.naturality, hK, id_comp]) ≫
    (F.mapHomologicalComplex (.up ℤ)).map biprod.inl

/-- Cylinder variation is cone variation followed by the first summand inclusion. -/
lemma variationToCylinder_def :
    variationToCylinder φ α hK =
      (mapHomologicalComplexIso φ F).hom ≫
        variation (σ := (NatTrans.mapHomologicalComplex α (.up ℤ)).app L)
          (by rw [NatTrans.naturality, hK, id_comp]) ≫
        (F.mapHomologicalComplex (.up ℤ)).map biprod.inl :=
  (rfl)

/-- Projection from the cylinder recovers cone variation under the canonical
comparison of cones. -/
@[reassoc (attr := simp)]
lemma variationToCylinder_map_fst :
    variationToCylinder φ α hK ≫
      (F.mapHomologicalComplex (.up ℤ)).map (biprod.fst : L ⊞ mappingCone (𝟙 K) ⟶ L) =
    (mapHomologicalComplexIso φ F).hom ≫
      variation (σ := (NatTrans.mapHomologicalComplex α (.up ℤ)).app L)
        (by rw [NatTrans.naturality, hK, id_comp]) := by
  simp [variationToCylinder_def, ← Functor.map_comp]

/-- Cylinder variation has zero component in the contractible summand. -/
@[reassoc (attr := simp)]
lemma variationToCylinder_map_snd :
    variationToCylinder φ α hK ≫
      (F.mapHomologicalComplex (.up ℤ)).map
        (biprod.snd : L ⊞ mappingCone (𝟙 K) ⟶ mappingCone (𝟙 K)) = 0 := by
  simp [variationToCylinder_def, ← Functor.map_comp]

/-- The quotient followed by variation is the difference from the identity
on the restricted cylinder. -/
@[reassoc]
lemma map_g_variationToCylinder :
    (F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g ≫
      variationToCylinder φ α hK =
    (NatTrans.mapHomologicalComplex α (.up ℤ)).app (mappingCylinderSequence φ).X₂ - 𝟙 _ := by
  rw [variationToCylinder_def, map_g_variation_assoc,
    ← cancel_epi ((F.mapHomologicalComplex (.up ℤ)).mapBiprod L (mappingCone (𝟙 K))).inv,
    Functor.mapBiprod_inv]
  apply biprod.hom_ext'
  · simp [comp_sub, sub_comp, ← Functor.map_comp, NatTrans.naturality]
  · have h : (NatTrans.mapHomologicalComplex α (.up ℤ)).app (mappingCone (𝟙 K)) = 𝟙 _ := by
      rw [← cancel_mono (mapHomologicalComplexIso (𝟙 K) F).hom,
        mapHomologicalComplexIso_hom_naturality, id_comp]
      simp [hK, mappingCone.map_id]
    simp [comp_sub, ← Functor.map_comp, NatTrans.naturality, h]

/-- In the other order the same two maps give the difference from the identity
on the restricted cone. -/
@[reassoc]
lemma variationToCylinder_map_g :
    variationToCylinder φ α hK ≫
      (F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g =
    (NatTrans.mapHomologicalComplex α (.up ℤ)).app (mappingCone φ) - 𝟙 _ := by
  rw [← cancel_epi ((F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g),
    map_g_variationToCylinder_assoc]
  dsimp [mappingCylinderSequence, CommSq.shortComplex]
  simp [sub_comp, comp_sub, NatTrans.naturality]

/-- The difference on the cylinder determines its factor uniquely at the level
of cochain maps. -/
lemma eq_variationToCylinder_iff
    (v : (F.mapHomologicalComplex (.up ℤ)).obj (mappingCone φ) ⟶
      (F.mapHomologicalComplex (.up ℤ)).obj (mappingCylinderSequence φ).X₂) :
    v = variationToCylinder φ α hK ↔
      (F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g ≫ v =
        (NatTrans.mapHomologicalComplex α (.up ℤ)).app (mappingCylinderSequence φ).X₂ - 𝟙 _ := by
  rw [← cancel_epi ((F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g),
    map_g_variationToCylinder]

/-- The identity operator has zero cylinder variation. -/
@[simp]
lemma variationToCylinder_id :
    variationToCylinder φ (𝟙 F) (by simp [NatTrans.mapHomologicalComplex_id]) = 0 := by
  rw [eq_comm, eq_variationToCylinder_iff]
  simp [NatTrans.mapHomologicalComplex_id]

/-- The product law for the quotient factor, with composition in diagrammatic order. -/
lemma variationToCylinder_comp (β : F ⟶ F)
    (hβ : (NatTrans.mapHomologicalComplex β (.up ℤ)).app K = 𝟙 _) :
    variationToCylinder φ (α ≫ β) (by simp [NatTrans.mapHomologicalComplex_comp, hK, hβ]) =
      variationToCylinder φ α hK ≫
        (F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g ≫
          variationToCylinder φ β hβ +
      variationToCylinder φ α hK + variationToCylinder φ β hβ := by
  rw [eq_comm, eq_variationToCylinder_iff]
  simp only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app, comp_add,
    map_g_variationToCylinder, map_g_variationToCylinder_assoc, sub_comp, comp_sub,
    id_comp, comp_id]
  abel

/-- A commutative square carries cylinder variation to cylinder variation
for the same operator on the restriction functor. -/
@[reassoc]
lemma variationToCylinder_naturality (ψ : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (w : φ ≫ b = a ≫ ψ) (hK' : (NatTrans.mapHomologicalComplex α (.up ℤ)).app K' = 𝟙 _) :
    (F.mapHomologicalComplex (.up ℤ)).map (mappingCone.map φ ψ a b w) ≫
      variationToCylinder ψ α hK' =
    variationToCylinder φ α hK ≫ (F.mapHomologicalComplex (.up ℤ)).map (map φ ψ a b w).τ₂ := by
  rw [← cancel_epi ((F.mapHomologicalComplex (.up ℤ)).map (mappingCylinderSequence φ).g),
    map_g_variationToCylinder_assoc, ← map_τ₃, ← Functor.map_comp_assoc,
    ← (map φ ψ a b w).comm₂₃]
  simp only [Functor.map_comp, assoc, map_g_variationToCylinder, sub_comp, comp_sub,
    NatTrans.naturality, comp_id, id_comp]

end Action

end mappingCylinderSequence

end CochainComplex
