/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import TauCeti.CategoryTheory.Limits.Shapes.Products
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Naturality in relative simplicial homology

For a pair of simplicial sets `P`, given by a monomorphism `X ⟶ Y`, Mathlib constructs the short
exact sequence of chain complexes `0 ⟶ C(X) ⟶ C(Y) ⟶ C(Y, X) ⟶ 0` and the connecting morphism
`Hₙ(Y, X) ⟶ Hₘ(X)` for `m + 1 = n`.  This file shows that a morphism of pairs induces a morphism
of these short exact sequences, and deduces that the connecting morphism is natural, so that it
forms a natural transformation `SSetPair.homologyδNatTrans`.

It also records that the quotient maps from ambient to relative chains, and the maps
`Hₙ(Y) ⟶ Hₙ(Y, X)` which they induce on homology and which need not be epimorphisms, are natural in
the pair: they commute with morphisms of simplicial-set pairs. The short exact sequence of chain
complexes of a pair is split in each degree, because the map `C(X) ⟶ C(Y)` is induced by the
injection of the `n`-simplices of `X` into those of `Y` (`SSetPair.chainComplexXSplitting`); so
the relative chains are a retract of the ambient chains (`SSetPair.chainComplexXRetract`), and are
projective when those are (`SSetPair.projective_chainComplex_X`). The splitting computes the
connecting morphism on a relative cycle: lift it by the section, take the boundary and retract it
onto the chains of `X` (`SSetPair.homologyπ_homologyδ`). A morphism of pairs which is a
quasi-isomorphism on subcomplexes and ambient simplicial sets is a quasi-isomorphism on relative
chains (`SSetPair.quasiIso_chainComplexMap`), hence induces isomorphisms on relative homology.
Multiplication by a natural number invertible on the coefficients is invertible on relative chains
(`SSetPair.isIso_smul_id_chainComplex`), as it is on the chains of `X` and of `Y`.
The maps `Hₙ(Y) ⟶ Hₙ(Y, X)`, the maps induced by morphisms of pairs and the connecting morphism on
homology are also natural in the coefficient object (`SSetPair.homologyπ_coefficient_naturality`,
`SSetPair.homologyMap_coefficient_naturality`, `SSetPair.homologyδ_coefficient_naturality`), the
last through the morphism of short exact sequences of chain complexes induced by a morphism of
coefficients (`SSetPair.chainComplexShortComplexCoefficientMap`), and the relative chains are
additive in the coefficient object (the `Functor.Additive` instance on
`SSetPair.chainComplexFunctor`).

The source is Eilenberg--Steenrod, *Foundations of Algebraic Topology*, Chapters I--III.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe w

namespace SSetPair

variable {C : Type*} [Category* C] [HasCoproducts.{w} C] [Preadditive C]

/-- The morphism of chain complex sequences `C(X) ⟶ C(Y) ⟶ C(Y, X)` induced by a morphism of
pairs of simplicial sets. -/
noncomputable def chainComplexShortComplexMap {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C) :
    P.chainComplexShortComplex R ⟶ P'.chainComplexShortComplex R where
  τ₁ := SSet.chainComplexMap f.left R
  τ₂ := SSet.chainComplexMap f.right R
  τ₃ := chainComplexMap f R
  comm₁₂ := ((chainComplexFunctorLeftToRight C).app R).naturality f
  comm₂₃ := ((chainComplexFunctorπ C).app R).naturality f

@[simp]
lemma chainComplexShortComplexMap_τ₁ {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C) :
    (chainComplexShortComplexMap f R).τ₁ = SSet.chainComplexMap f.left R := by
  rw [chainComplexShortComplexMap.eq_def]

@[simp]
lemma chainComplexShortComplexMap_τ₂ {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C) :
    (chainComplexShortComplexMap f R).τ₂ = SSet.chainComplexMap f.right R := by
  rw [chainComplexShortComplexMap.eq_def]

@[simp]
lemma chainComplexShortComplexMap_τ₃ {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C) :
    (chainComplexShortComplexMap f R).τ₃ = chainComplexMap f R := by
  rw [chainComplexShortComplexMap.eq_def]

section CoefficientNaturality

variable {R R' : C} (φ : R ⟶ R') (P : SSetPair.{w})

/-- The morphism of short exact sequences `0 ⟶ C(X) ⟶ C(Y) ⟶ C(Y, X) ⟶ 0` of chain complexes of a
pair of simplicial sets induced by a morphism of coefficients. -/
def chainComplexShortComplexCoefficientMap :
    P.chainComplexShortComplex R ⟶ P.chainComplexShortComplex R' where
  τ₁ := ((SSet.chainComplexFunctor C).map φ).app P.left
  τ₂ := ((SSet.chainComplexFunctor C).map φ).app P.right
  τ₃ := ((chainComplexFunctor C).map φ).app P
  comm₁₂ := (((SSet.chainComplexFunctor C).map φ).naturality P.hom).symm
  comm₂₃ := congrArg (fun η ↦ η.app P) ((chainComplexFunctorπ C).naturality φ)

@[simp]
lemma chainComplexShortComplexCoefficientMap_τ₁ :
    (chainComplexShortComplexCoefficientMap φ P).τ₁ =
      ((SSet.chainComplexFunctor C).map φ).app P.left := by
  rw [chainComplexShortComplexCoefficientMap.eq_def]

@[simp]
lemma chainComplexShortComplexCoefficientMap_τ₂ :
    (chainComplexShortComplexCoefficientMap φ P).τ₂ =
      ((SSet.chainComplexFunctor C).map φ).app P.right := by
  rw [chainComplexShortComplexCoefficientMap.eq_def]

@[simp]
lemma chainComplexShortComplexCoefficientMap_τ₃ :
    (chainComplexShortComplexCoefficientMap φ P).τ₃ = ((chainComplexFunctor C).map φ).app P := by
  rw [chainComplexShortComplexCoefficientMap.eq_def]

end CoefficientNaturality

/-- The chain maps induced by a morphism of pairs on the chains of the subobjects and of the ambient
simplicial sets commute with the inclusions of subobject chains into ambient chains. -/
@[reassoc]
lemma chainComplexMap_left_comp_chainComplexMap_hom (R : C) {P P' : SSetPair.{w}} (f : P ⟶ P') :
    SSet.chainComplexMap f.left R ≫ SSet.chainComplexMap P'.hom R =
      SSet.chainComplexMap P.hom R ≫ SSet.chainComplexMap f.right R :=
  ((chainComplexFunctorLeftToRight C).app R).naturality f

/-- The quotient maps from ambient to relative chains commute with the chain maps induced by a
morphism of pairs. -/
@[reassoc]
lemma chainComplexπ_naturality (R : C) {P P' : SSetPair.{w}} (f : P ⟶ P') :
    SSet.chainComplexMap f.right R ≫ P'.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap f R :=
  ((chainComplexFunctorπ C).app R).naturality f

/-- The chain of a simplex of the subobject vanishes in relative chains. -/
-- Explicit functors in `app` keep the identity functors in `P.hom` out of the simp pattern.
@[reassoc (attr := simp)]
lemma ιChainComplex_hom_app_comp_chainComplexπ (R : C) (P : SSetPair.{w}) {n : ℕ}
    (x : P.left _⦋n⦌) :
    P.right.ιChainComplex (R := R) (P.hom.app (F := P.left) (G := P.right) _ x) ≫
      (P.chainComplexπ R).f n = 0 := by
  rw [← SSet.ι_chainComplexMap_f P.left P.right P.hom R x, Category.assoc,
    P.chainComplex_condition_f, comp_zero]

/-- The map of relative chains induced by a morphism of pairs sends the class of a simplex to the
class of its image. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_chainComplexπ_f_chainComplexMap_f (R : C) {P P' : SSetPair.{w}} (f : P ⟶ P')
    {n : ℕ} (x : P.right _⦋n⦌) :
    P.right.ιChainComplex x ≫ (P.chainComplexπ R).f n ≫ (chainComplexMap f R).f n =
      P'.right.ιChainComplex (f.right.app (op ⦋n⦌) x) ≫ (P'.chainComplexπ R).f n := by
  rw [← HomologicalComplex.comp_f, ← chainComplexπ_naturality, HomologicalComplex.comp_f,
    SSet.ι_chainComplexMap_f_assoc]

/-- If multiplication by a natural number `n` is invertible on the coefficients `R`, it is
invertible on the relative chains of every pair of simplicial sets, which are a cokernel of chains
on which it is invertible. -/
lemma isIso_smul_id_chainComplex (P : SSetPair.{w}) (R : C) (n : ℕ) [IsIso (n • 𝟙 R)] :
    IsIso (n • 𝟙 (P.chainComplex R)) := by
  -- The cokernel cofork of `P` is stated for `SSet.chainComplexMap P.hom R`, from
  -- `((𝟭 SSet).obj P.left).chainComplex R` to `((𝟭 SSet).obj P.right).chainComplex R`.
  have : IsIso (n • 𝟙 (((𝟭 SSet).obj P.left).chainComplex R)) :=
    (SSet.chainComplexFunctor C ⋙ (evaluation _ _).obj P.left).isIso_smul_id_obj n R
  have : IsIso (n • 𝟙 (((𝟭 SSet).obj P.right).chainComplex R)) :=
    (SSet.chainComplexFunctor C ⋙ (evaluation _ _).obj P.right).isIso_smul_id_obj n R
  exact CokernelCofork.IsColimit.isIso_smul_id_pt (P.isColimitCokernelCoforkChainComplex R) n

/-- In each degree, the map from the chains of the subobject of a pair of simplicial sets to the
chains of the ambient simplicial set is a split monomorphism. -/
-- The term has type `IsSplitMono (Sigma.map' (P.hom.app (op ⦋n⦌)) fun _ ↦ 𝟙 R)`, so it uses the
-- definitional unfolding of `(sigmaConst.obj R).map` through which the degree-`n` component of
-- `SSet.chainComplexMap` reindexes a coproduct of copies of `R`.
instance (R : C) (P : SSetPair.{w}) (n : ℕ) : IsSplitMono ((SSet.chainComplexMap P.hom R).f n) :=
  TauCeti.isSplitMono_sigmaMap' (fun _ ↦ R) (P.hom.app (op ⦋n⦌))
    ((mono_iff_injective _).1 inferInstance)

/-- The chain map of a monomorphism of simplicial sets splits in every degree. -/
theorem _root_.SSet.isSplitMono_chainComplexMap_f (R : C) {X Y : SSet.{w}} (f : X ⟶ Y)
    [Mono f] (i : ℕ) : IsSplitMono ((SSet.chainComplexMap f R).f i) :=
  inferInstanceAs (IsSplitMono ((SSet.chainComplexMap (SSetPair.of f).hom R).f i))

/-- The degree-`n` part `0 ⟶ Cₙ(X; R) ⟶ Cₙ(Y; R) ⟶ Cₙ(Y, X; R) ⟶ 0` of the sequence of chain
complexes of a pair `X ⟶ Y` of simplicial sets is split, for coefficients in any preadditive
category with coproducts: its first map is a split monomorphism, and the relative chains are the
cokernel of this map. -/
noncomputable def chainComplexXSplitting (R : C) (P : SSetPair.{w}) (n : ℕ) :
    (ShortComplex.mk _ _ (P.chainComplex_condition_f R n)).Splitting :=
  let h := P.isColimitCokernelCoforkChainComplexX R n
  { r := (binaryBiconeOfIsSplitMonoOfCokernel h).fst
    s := (binaryBiconeOfIsSplitMonoOfCokernel h).inr
    f_r := (binaryBiconeOfIsSplitMonoOfCokernel h).inl_fst
    s_g := (binaryBiconeOfIsSplitMonoOfCokernel h).inr_snd
    id := IsBilimit.binary_total (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel h) }

/-- The relative chains `Cₙ(Y, X; R)` of a pair `X ⟶ Y` of simplicial sets are a retract of the
ambient chains `Cₙ(Y; R)`: the degree-`n` sequence `0 ⟶ Cₙ(X) ⟶ Cₙ(Y) ⟶ Cₙ(Y, X) ⟶ 0` is split
(`SSetPair.chainComplexXSplitting`), so the quotient map to the relative chains has a section. -/
noncomputable def chainComplexXRetract (R : C) (P : SSetPair.{w}) (n : ℕ) :
    Retract ((P.chainComplex R).X n) ((P.right.chainComplex R).X n) :=
  ⟨(chainComplexXSplitting R P n).s, (P.chainComplexπ R).f n, (chainComplexXSplitting R P n).s_g⟩

@[simp]
lemma chainComplexXRetract_i (R : C) (P : SSetPair.{w}) (n : ℕ) :
    (chainComplexXRetract R P n).i = (chainComplexXSplitting R P n).s := (rfl)

@[simp]
lemma chainComplexXRetract_r (R : C) (P : SSetPair.{w}) (n : ℕ) :
    (chainComplexXRetract R P n).r = (P.chainComplexπ R).f n := (rfl)

/-- The relative chains `Cₙ(Y, X; R)` of a pair of simplicial sets are projective whenever the
ambient chains `Cₙ(Y; R)` are, for instance for chains with coefficients in a projective module. -/
instance projective_chainComplex_X (R : C) (P : SSetPair.{w}) (n : ℕ)
    [Projective ((P.right.chainComplex R).X n)] : Projective ((P.chainComplex R).X n) :=
  (chainComplexXRetract R P n).projective

variable {A : Type*} [Category* A] [HasCoproducts.{w} A] [Abelian A]

/-- The connecting morphism of the long exact sequence of a pair of simplicial sets is natural:
for a morphism of pairs `f : P ⟶ P'`, the square formed by the connecting morphisms
`Hₙ(P) ⟶ Hₘ(P.left)` and `Hₙ(P') ⟶ Hₘ(P'.left)` and the maps induced by `f` commutes. -/
@[reassoc]
lemma homologyδ_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') (R : A) (n m : ℕ)
    (h : m + 1 = n := by lia) :
    P.homologyδ R n m h ≫ SSet.homologyMap f.left R m =
      SSetPair.homologyMap f R n ≫ P'.homologyδ R n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (chainComplexShortComplexMap f R)
    (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R) n m
    (by simpa)

/-- The connecting morphism `Hₙ(Y, X) ⟶ Hₘ(X)` of the long exact sequence of a pair of simplicial
sets `X ⟶ Y`, for `m + 1 = n`, as a natural transformation from relative homology to the homology
of the subobject. -/
noncomputable def homologyδNatTrans (R : A) (n m : ℕ) (h : m + 1 = n := by lia) :
    SSetPair.homologyFunctor.{w} R n ⟶
      (SSetPair.forget ⋙ Arrow.leftFunc) ⋙ SSet.homologyFunctor R m where
  app P := P.homologyδ R n m h
  naturality _ _ f := (homologyδ_naturality f R n m h).symm

@[simp]
lemma homologyδNatTrans_app (R : A) (n m : ℕ) (h : m + 1 = n) (P : SSetPair.{w}) :
    (homologyδNatTrans R n m h).app P = P.homologyδ R n m h := by
  rw [homologyδNatTrans.eq_def]

section CoefficientNaturality

variable {R R' : A} (φ : R ⟶ R') (P : SSetPair.{w})

/-- **The connecting morphism of a pair of simplicial sets is natural in the coefficients.** -/
@[reassoc]
lemma homologyδ_coefficient_naturality (n m : ℕ) (h : m + 1 = n) :
    P.homologyδ R n m h ≫
        HomologicalComplex.homologyMap (((SSet.chainComplexFunctor A).map φ).app P.left) m =
      HomologicalComplex.homologyMap (((chainComplexFunctor A).map φ).app P) n ≫
        P.homologyδ R' n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    (chainComplexShortComplexCoefficientMap (φ := φ) (P := P)) _ _ n m h

end CoefficientNaturality

/-- The boundary of the lift of a relative cycle by the degreewise section of the quotient map
`C(Y) ⟶ C(Y, X)` comes from the chains of `X`: retracting it onto `X` and including back does not
change it. -/
lemma chainComplexXSplitting_s_d_r_comp (P : SSetPair.{w}) (R : A) (m : ℕ) :
    ((P.chainComplex R).iCycles (m + 1) ≫ (chainComplexXSplitting R P (m + 1)).s ≫
        (P.right.chainComplex R).d (m + 1) m ≫ (chainComplexXSplitting R P m).r) ≫
        (SSet.chainComplexMap P.hom R).f m =
      (P.chainComplex R).iCycles (m + 1) ≫ (chainComplexXSplitting R P (m + 1)).s ≫
        (P.right.chainComplex R).d (m + 1) m := by
  have hr := (chainComplexXSplitting R P m).r_f
  have hsg := (chainComplexXSplitting R P (m + 1)).s_g
  dsimp at hr hsg
  have hπ : (P.chainComplex R).iCycles (m + 1) ≫ (chainComplexXSplitting R P (m + 1)).s ≫
      (P.right.chainComplex R).d (m + 1) m ≫ (P.chainComplexπ R).f m = 0 := by
    rw [← HomologicalComplex.Hom.comm, reassoc_of% hsg, HomologicalComplex.iCycles_d]
  simp only [Category.assoc, hr, Preadditive.comp_sub, Category.comp_id, reassoc_of% hπ,
    zero_comp, sub_zero]

/-- The retracted boundary of the lift of a relative cycle is a cycle of the subobject. -/
lemma chainComplexXSplitting_s_d_r_comp_d (P : SSetPair.{w}) (R : A) (m j : ℕ) :
    ((P.chainComplex R).iCycles (m + 1) ≫ (chainComplexXSplitting R P (m + 1)).s ≫
        (P.right.chainComplex R).d (m + 1) m ≫ (chainComplexXSplitting R P m).r) ≫
        (P.left.chainComplex R).d m j = 0 := by
  rw [← cancel_mono ((SSet.chainComplexMap P.hom R).f j), zero_comp, Category.assoc,
    ← HomologicalComplex.Hom.comm, ← Category.assoc, chainComplexXSplitting_s_d_r_comp]
  simp

/-- On a relative cycle, the connecting morphism `Hₘ₊₁(Y, X) ⟶ Hₘ(X)` is computed by the
degreewise splitting of `0 ⟶ C(X) ⟶ C(Y) ⟶ C(Y, X) ⟶ 0`: lift the cycle to a chain of `Y` by the
section, take its boundary and retract it onto the chains of `X`. -/
@[reassoc]
lemma homologyπ_homologyδ (P : SSetPair.{w}) (R : A) (m : ℕ) :
    (P.chainComplex R).homologyπ (m + 1) ≫ P.homologyδ R (m + 1) m =
      (P.left.chainComplex R).liftCycles
          ((P.chainComplex R).iCycles (m + 1) ≫ (chainComplexXSplitting R P (m + 1)).s ≫
            (P.right.chainComplex R).d (m + 1) m ≫ (chainComplexXSplitting R P m).r) _
          rfl (chainComplexXSplitting_s_d_r_comp_d P R m _) ≫
        (P.left.chainComplex R).homologyπ m := by
  have := (P.shortExact_chainComplexShortComplex R).δ_eq (m + 1) m (by simp)
    ((P.chainComplex R).iCycles (m + 1)) (by simp)
    ((P.chainComplex R).iCycles (m + 1) ≫ (chainComplexXSplitting R P (m + 1)).s)
    (by
      have hsg := (chainComplexXSplitting R P (m + 1)).s_g
      dsimp at hsg
      simp [hsg])
    ((P.chainComplex R).iCycles (m + 1) ≫ (chainComplexXSplitting R P (m + 1)).s ≫
      (P.right.chainComplex R).d (m + 1) m ≫ (chainComplexXSplitting R P m).r)
    (by simpa using chainComplexXSplitting_s_d_r_comp P R m) _ rfl
  have hlift : (P.chainComplex R).liftCycles ((P.chainComplex R).iCycles (m + 1)) m (by simp)
      (by simp) = 𝟙 _ := by
    rw [← cancel_mono ((P.chainComplex R).iCycles (m + 1)), HomologicalComplex.liftCycles_i,
      Category.id_comp]
  rw [hlift, Category.id_comp] at this
  exact this

/-- A morphism of pairs of simplicial sets which is a quasi-isomorphism on the subcomplexes and
on the ambient simplicial sets is a quasi-isomorphism on relative chains. -/
lemma quasiIso_chainComplexMap {P P' : SSetPair.{w}} (f : P ⟶ P') (R : A)
    [QuasiIso (SSet.chainComplexMap f.left R)] [QuasiIso (SSet.chainComplexMap f.right R)] :
    QuasiIso (SSetPair.chainComplexMap f R) := by
  have := HomologicalComplex.HomologySequence.quasiIso_τ₃ (chainComplexShortComplexMap f R)
    (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R)
    (by rw [chainComplexShortComplexMap_τ₁]; infer_instance)
    (by rw [chainComplexShortComplexMap_τ₂]; infer_instance)
  rwa [chainComplexShortComplexMap_τ₃] at this

/-- A morphism of pairs of simplicial sets which is a quasi-isomorphism on the subcomplexes and
on the ambient simplicial sets induces isomorphisms on relative homology. -/
lemma isIso_homologyMap_of_quasiIso {P P' : SSetPair.{w}} (f : P ⟶ P') (R : A)
    [QuasiIso (SSet.chainComplexMap f.left R)] [QuasiIso (SSet.chainComplexMap f.right R)]
    (n : ℕ) : IsIso (SSetPair.homologyMap f R n) := by
  have := quasiIso_chainComplexMap f R
  infer_instance

variable {D : Type*} [Category* D] [HasCoproducts.{w} D] [Preadditive D]
  [CategoryWithHomology D]

/-- The maps from ambient to relative simplicial homology induced by the quotient maps of chain
complexes are natural in the pair. -/
@[reassoc (attr := simp)]
lemma homologyπ_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') (R : D) (n : ℕ) :
    SSet.homologyMap f.right R n ≫ P'.homologyπ R n =
      P.homologyπ R n ≫ SSetPair.homologyMap f R n := by
  have h : SSet.chainComplexMap f.right R ≫ P'.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap f R :=
    ((chainComplexFunctorπ D).app R).naturality f
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h]

/-- An isomorphism of coefficients induces an isomorphism of relative homology functors. -/
def _root_.CategoryTheory.Iso.relativeHomologyFunctorCoefficientIso
    {M N : D} (e : M ≅ N) (n : ℕ) :
    SSetPair.homologyFunctor.{w} M n ≅ SSetPair.homologyFunctor.{w} N n :=
  Functor.isoWhiskerRight ((SSetPair.chainComplexFunctor D).mapIso e)
    (HomologicalComplex.homologyFunctor _ (.down ℕ) n)

/-- The forward map on relative homology is induced by the forward coefficient map. -/
@[simp]
lemma _root_.CategoryTheory.Iso.relativeHomologyFunctorCoefficientIso_hom_app
    {M N : D} (e : M ≅ N) (n : ℕ) (P : SSetPair.{w}) :
    (e.relativeHomologyFunctorCoefficientIso n).hom.app P =
      HomologicalComplex.homologyMap (((chainComplexFunctor D).map e.hom).app P) n :=
  (rfl)

/-- The inverse map on relative homology is induced by the inverse coefficient map. -/
@[simp]
lemma _root_.CategoryTheory.Iso.relativeHomologyFunctorCoefficientIso_inv_app
    {M N : D} (e : M ≅ N) (n : ℕ) (P : SSetPair.{w}) :
    (e.relativeHomologyFunctorCoefficientIso n).inv.app P =
      HomologicalComplex.homologyMap (((chainComplexFunctor D).map e.inv).app P) n :=
  (rfl)

/-- The maps from ambient to relative simplicial homology induced by the quotient maps of chain
complexes are natural in the coefficient object. -/
@[reassoc]
lemma homologyπ_coefficient_naturality (P : SSetPair.{w}) {R R' : D} (φ : R ⟶ R') (n : ℕ) :
    HomologicalComplex.homologyMap (((SSet.chainComplexFunctor D).map φ).app P.right) n ≫
        P.homologyπ R' n =
      P.homologyπ R n ≫
        HomologicalComplex.homologyMap (((chainComplexFunctor D).map φ).app P) n := by
  have h : ((SSet.chainComplexFunctor D).map φ).app P.right ≫ P.chainComplexπ R' =
      P.chainComplexπ R ≫ ((chainComplexFunctor D).map φ).app P :=
    congrArg (fun η ↦ η.app P) ((chainComplexFunctorπ D).naturality φ)
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h]

/-- The maps on relative simplicial homology induced by morphisms of pairs are natural in the
coefficient object. -/
@[reassoc]
lemma homologyMap_coefficient_naturality {P P' : SSetPair.{w}} (f : P ⟶ P') {R R' : D}
    (φ : R ⟶ R') (n : ℕ) :
    SSetPair.homologyMap f R n ≫
        HomologicalComplex.homologyMap (((chainComplexFunctor D).map φ).app P') n =
      HomologicalComplex.homologyMap (((chainComplexFunctor D).map φ).app P) n ≫
        SSetPair.homologyMap f R' n := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ((chainComplexFunctor D).map φ).naturality f]

variable (C) in
/-- **Relative simplicial chains are additive in the coefficients.** The relative chains of a pair
of simplicial sets with coefficients in `R` are a quotient of the chains of the ambient simplicial
set, which are additive in `R` (`SSet.chainComplexFunctor`), and the quotient map is an
epimorphism natural in `R`. -/
instance : (chainComplexFunctor.{w} C).Additive where
  map_add {R R' f g} := NatTrans.ext <| funext fun P ↦ by
    refine (cancel_epi (P.chainComplexπ R)).1 ?_
    have h (φ : R ⟶ R') : ((SSet.chainComplexFunctor C).map φ).app P.right ≫ P.chainComplexπ R' =
        P.chainComplexπ R ≫ ((chainComplexFunctor C).map φ).app P :=
      congrArg (fun η ↦ η.app P) ((chainComplexFunctorπ C).naturality φ)
    rw [NatTrans.app_add, Preadditive.comp_add, ← h, ← h, ← h, Functor.map_add, NatTrans.app_add,
      Preadditive.add_comp]

end SSetPair
