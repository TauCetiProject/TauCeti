/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Closed

/-!
# Smash products of free symmetric spectra

The Day convolution of two free symmetric sequences represents the choice of a map on
the smash of their generators in the sum of their degrees. Extension of scalars to the
sphere then computes the smash product of two free spectra.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Proposition 2.2.6(1).
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped Simplicial DayFunctor ExternalProduct

namespace TauCeti.SymmetricSequence

/-- Pairs of translates generate the tensor product of two free levels. -/
noncomputable def isColimitFreeLevelTensor (n m : ℕ) (K L : PointedSSet.{0})
    (p q : FiniteBijection) :
    IsColimit (Cofan.mk (((free n).obj K).functor.obj p ⊗ ((free m).obj L).functor.obj q)
      (fun στ : (FiniteBijection.mk n ⟶ p) × (FiniteBijection.mk m ⟶ q) ↦
        (freeι n K ≫ ((free n).obj K).functor.map στ.1) ⊗ₘ
          (freeι m L ≫ ((free m).obj L).functor.map στ.2))) := by
  let c := isColimitCofanMkObjOfIsColimit
    (tensorRight (((free m).obj L).functor.obj q)) _ _ (isColimitFreeLevel n K p)
  let d := isColimitCofanMkObjOfIsColimit (tensorLeft K) _ _ (isColimitFreeLevel m L q)
  let desc (s : Cofan fun _ : (FiniteBijection.mk n ⟶ p) × (FiniteBijection.mk m ⟶ q) ↦
      K ⊗ L) :=
    Cofan.IsColimit.desc c (fun σ ↦ Cofan.IsColimit.desc d (fun τ ↦ s.inj (σ, τ)))
  have fac (s : Cofan fun _ : (FiniteBijection.mk n ⟶ p) × (FiniteBijection.mk m ⟶ q) ↦
      K ⊗ L) (σ : FiniteBijection.mk n ⟶ p) (τ : FiniteBijection.mk m ⟶ q) :
      ((freeι n K ≫ ((free n).obj K).functor.map σ) ⊗ₘ
        (freeι m L ≫ ((free m).obj L).functor.map τ)) ≫ desc s = s.inj (σ, τ) := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc]
    refine Eq.trans ?_ (Cofan.IsColimit.fac d (fun b ↦ s.inj (σ, b)) τ)
    exact congrArg (_ ≫ ·) (Cofan.IsColimit.fac c
      (fun a ↦ Cofan.IsColimit.desc d (fun b ↦ s.inj (a, b))) σ)
  refine Cofan.IsColimit.mk _ desc (fun s στ ↦ fac s στ.1 στ.2) ?_
  intro s f h
  refine Cofan.IsColimit.hom_ext c _ _ fun σ ↦ Cofan.IsColimit.hom_ext d _ _ fun τ ↦ ?_
  have he := (h (σ, τ)).trans (fac s σ τ).symm
  dsimp only [cofan_mk_inj] at he
  rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc] at he
  exact he

variable {n m : ℕ} {K L : PointedSSet.{0}} {Z : SymmetricSequence.{0}}

/-- Descent from two levels evaluates on the pair of translates indexing the summand. -/
@[reassoc]
lemma tensorHom_comp_isColimitFreeLevelTensor_desc {p q : FiniteBijection}
    {Y : PointedSSet.{0}}
    (g : (FiniteBijection.mk n ⟶ p) × (FiniteBijection.mk m ⟶ q) → (K ⊗ L ⟶ Y))
    (σ : FiniteBijection.mk n ⟶ p) (τ : FiniteBijection.mk m ⟶ q) :
    ((freeι n K ≫ ((free n).obj K).functor.map σ) ⊗ₘ
      (freeι m L ≫ ((free m).obj L).functor.map τ)) ≫
      Cofan.IsColimit.desc (isColimitFreeLevelTensor n m K L p q) g = g (σ, τ) :=
  Cofan.IsColimit.fac (isColimitFreeLevelTensor n m K L p q) g (σ, τ)

/-- Extend a map on the two generators by the block action. -/
private noncomputable def freePairDesc
    (f : K ⊗ L ⟶ Z.functor.obj (FiniteBijection.mk n ⊗ FiniteBijection.mk m)) :
    ((free n).obj K).functor ⊠ ((free m).obj L).functor ⟶
      tensor FiniteBijection ⋙ Z.functor where
  app x := Cofan.IsColimit.desc (isColimitFreeLevelTensor n m K L x.1 x.2)
    (fun στ ↦ f ≫ Z.functor.map (στ.1 ⊗ₘ στ.2))
  naturality := by
    rintro ⟨p, q⟩ ⟨p', q'⟩ g
    apply Cofan.IsColimit.hom_ext (isColimitFreeLevelTensor n m K L p q)
    rintro ⟨σ, τ⟩
    dsimp only [cofan_mk_inj, externalProductBifunctor_obj_map, Functor.comp_map, tensor_map]
    rw [← MonoidalCategory.tensorHom_def, ← Category.assoc, tensorHom_comp_tensorHom]
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp,
      tensorHom_comp_isColimitFreeLevelTensor_desc]
    rw [← Category.assoc, tensorHom_comp_isColimitFreeLevelTensor_desc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, tensorHom_comp_tensorHom]

/-- The universal bilinear generator at the sum of the two generating degrees. -/
noncomputable def freeTensorι (n m : ℕ) (K L : PointedSSet.{0}) :
    K ⊗ L ⟶ (((free n).obj K ⊗ (free m).obj L).functor.obj
      (FiniteBijection.mk (n + m))) :=
  -- The target of the Day map has index mk n ⊗ mk m, whose length is n + m by definition.
  (freeι n K ⊗ₘ freeι m L) ≫ (DayFunctor.η _ _).app (FiniteBijection.mk n, FiniteBijection.mk m)

/-- The generating tensor is the pair of generators followed by the Day structure map. -/
lemma freeTensorι_def (n m : ℕ) (K L : PointedSSet.{0}) :
    freeTensorι n m K L = (freeι n K ⊗ₘ freeι m L) ≫
      (DayFunctor.η ((free n).obj K) ((free m).obj L)).app
        (FiniteBijection.mk n, FiniteBijection.mk m) :=
  (rfl)

/-- Evaluating a transformation on the bilinear generator uses the Day component
at the tensor of the two generating indices. -/
lemma freeTensorι_comp_app (α : ((free n).obj K ⊗ (free m).obj L) ⟶ Z) :
    freeTensorι n m K L ≫ α.natTrans.app (FiniteBijection.mk (n + m)) =
      (freeι n K ⊗ₘ freeι m L) ≫
        (DayFunctor.η ((free n).obj K) ((free m).obj L)).app
          (FiniteBijection.mk n, FiniteBijection.mk m) ≫
          α.natTrans.app (FiniteBijection.mk n ⊗ FiniteBijection.mk m) :=
  Category.assoc _ _ _

/-- The generating tensor commutes with maps in both input variables. -/
@[reassoc (attr := simp)]
lemma freeTensorι_naturality (n m : ℕ) {K' L' : PointedSSet.{0}} (f : K ⟶ K') (g : L ⟶ L') :
    (f ⊗ₘ g) ≫ freeTensorι n m K' L' =
      freeTensorι n m K L ≫ ((free n).map f ⊗ₘ (free m).map g).natTrans.app
        (FiniteBijection.mk (n + m)) := by
  rw [freeTensorι_comp_app, freeTensorι_def, DayFunctor.η_app_comp_tensorHom_natTrans_app,
    ← Category.assoc (f ⊗ₘ g), ← Category.assoc (freeι n K ⊗ₘ freeι m L),
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, freeι_naturality, freeι_naturality]

private lemma freeTensorι_desc
    (f : K ⊗ L ⟶ Z.functor.obj (FiniteBijection.mk (n + m))) :
    freeTensorι n m K L ≫
      (DayFunctor.tensorDesc (freePairDesc (Z := Z) (n := n) (m := m) f)).natTrans.app
      (FiniteBijection.mk (n + m)) = f := by
  rw [freeTensorι_comp_app, DayFunctor.η_comp_tensorDesc_app]
  have h := tensorHom_comp_isColimitFreeLevelTensor_desc (n := n) (m := m) (K := K) (L := L)
    (p := FiniteBijection.mk n) (q := FiniteBijection.mk m)
    (fun στ ↦ f ≫ Z.functor.map (στ.1 ⊗ₘ στ.2)) (𝟙 _) (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id, id_tensorHom_id] at h
  refine h.trans ?_
  -- The identity is on `mk n ⊗ mk m`, definitionally `mk (n + m)` by `tensorObj`.
  erw [Z.functor.map_id, Category.comp_id]

private lemma pair_fac (α : ((free n).obj K ⊗ (free m).obj L) ⟶ Z)
    {p q : FiniteBijection} (σ : FiniteBijection.mk n ⟶ p) (τ : FiniteBijection.mk m ⟶ q) :
    ((freeι n K ≫ ((free n).obj K).functor.map σ) ⊗ₘ
      (freeι m L ≫ ((free m).obj L).functor.map τ)) ≫
      (DayFunctor.η ((free n).obj K) ((free m).obj L)).app (p, q) ≫ α.natTrans.app (p ⊗ q) =
      (freeTensorι n m K L ≫ α.natTrans.app (FiniteBijection.mk (n + m))) ≫
        Z.functor.map (σ ⊗ₘ τ) := by
  rw [← tensorHom_comp_tensorHom, Category.assoc,
    DayFunctor.tensorHom_comp_η_app_comp_natTrans_app, freeTensorι_comp_app]
  simp only [Category.assoc]

/-- A map out of the product of two free sequences is determined on one generator. -/
@[ext]
lemma freeTensor_hom_ext {α β : ((free n).obj K ⊗ (free m).obj L) ⟶ Z}
    (h : freeTensorι n m K L ≫ α.natTrans.app (FiniteBijection.mk (n + m)) =
      freeTensorι n m K L ≫ β.natTrans.app (FiniteBijection.mk (n + m))) : α = β := by
  apply DayFunctor.tensor_hom_ext
  intro p q
  apply Cofan.IsColimit.hom_ext (isColimitFreeLevelTensor n m K L p q)
  rintro ⟨σ, τ⟩
  exact (pair_fac α σ τ).trans
    ((congrArg (· ≫ Z.functor.map (σ ⊗ₘ τ)) h).trans (pair_fac β σ τ).symm)

/-- The Day product of free sequences adds degrees and smashes generators. -/
noncomputable def freeTensorFreeIso (n m : ℕ) (K L : PointedSSet.{0}) :
    ((free n).obj K ⊗ (free m).obj L) ≅ (free (n + m)).obj (K ⊗ L) where
  hom := DayFunctor.tensorDesc (freePairDesc (n := n) (m := m)
    (Z := (free (n + m)).obj (K ⊗ L)) (freeι (n + m) (K ⊗ L)))
  inv := ((freeEvaluationAdjunction (n + m)).homEquiv _ _).symm (freeTensorι n m K L)
  hom_inv_id := by
    apply freeTensor_hom_ext
    rw [DayFunctor.comp_natTrans, NatTrans.comp_app, ← Category.assoc, freeTensorι_desc,
      freeι_comp_homEquiv_symm, DayFunctor.id_natTrans, NatTrans.id_app, Category.comp_id]
  inv_hom_id := by
    apply free_hom_ext
    rw [DayFunctor.comp_natTrans, NatTrans.comp_app, ← Category.assoc, freeι_comp_homEquiv_symm,
      freeTensorι_desc, DayFunctor.id_natTrans, NatTrans.id_app, Category.comp_id]

/-- The free product comparison takes the bilinear generator to the free generator. -/
@[reassoc (attr := simp)]
lemma freeTensorι_comp_freeTensorFreeIso_hom (n m : ℕ) (K L : PointedSSet.{0}) :
    freeTensorι n m K L ≫ (freeTensorFreeIso n m K L).hom.natTrans.app
      (FiniteBijection.mk (n + m)) = freeι (n + m) (K ⊗ L) :=
  freeTensorι_desc (n := n) (m := m) (Z := (free (n + m)).obj (K ⊗ L))
    (freeι (n + m) (K ⊗ L))

/-- The inverse sends the free generator to the tensor of the two generators. -/
@[reassoc (attr := simp)]
lemma freeι_comp_freeTensorFreeIso_inv (n m : ℕ) (K L : PointedSSet.{0}) :
    freeι (n + m) (K ⊗ L) ≫ (freeTensorFreeIso n m K L).inv.natTrans.app
      (FiniteBijection.mk (n + m)) = freeTensorι n m K L :=
  freeι_comp_homEquiv_symm (n + m) (freeTensorι n m K L)

/-- The free tensor identification is natural in both generators. -/
@[reassoc]
lemma freeTensorFreeIso_hom_naturality (n m : ℕ) {K' L' : PointedSSet.{0}}
    (f : K ⟶ K') (g : L ⟶ L') :
    ((free n).map f ⊗ₘ (free m).map g) ≫ (freeTensorFreeIso n m K' L').hom =
      (freeTensorFreeIso n m K L).hom ≫ (free (n + m)).map (f ⊗ₘ g) := by
  apply freeTensor_hom_ext
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app,
    freeTensorι_comp_freeTensorFreeIso_hom_assoc]
  rw [← Category.assoc, ← freeTensorι_naturality, Category.assoc,
    freeTensorι_comp_freeTensorFreeIso_hom, freeι_naturality]

/-- The inverse free tensor comparison is natural on generators. -/
@[reassoc]
lemma freeTensorFreeIso_inv_naturality (n m : ℕ) {K' L' : PointedSSet.{0}}
    (f : K ⟶ K') (g : L ⟶ L') :
    (free (n + m)).map (f ⊗ₘ g) ≫ (freeTensorFreeIso n m K' L').inv =
      (freeTensorFreeIso n m K L).inv ≫ ((free n).map f ⊗ₘ (free m).map g) :=
  (CommSq.mk (freeTensorFreeIso_hom_naturality n m f g) :
    CommSq ((free n).map f ⊗ₘ (free m).map g) (freeTensorFreeIso n m K L).hom
      (freeTensorFreeIso n m K' L').hom ((free (n + m)).map (f ⊗ₘ g))).vert_inv.w

/-- The free tensor comparison as a natural isomorphism in the second variable. -/
noncomputable def freeTensorFreeNatIso (n m : ℕ) (K : PointedSSet.{0}) :
    free m ⋙ tensorLeft ((free n).obj K) ≅ tensorLeft K ⋙ free (n + m) :=
  NatIso.ofComponents (fun L ↦ freeTensorFreeIso n m K L) (by
    intro L L' g
    simpa using freeTensorFreeIso_hom_naturality n m (𝟙 K) g)

/-- The forward component of the tensor comparison on generators. -/
@[simp]
lemma freeTensorFreeNatIso_hom_app (n m : ℕ) (K L : PointedSSet.{0}) :
    (freeTensorFreeNatIso n m K).hom.app L = (freeTensorFreeIso n m K L).hom :=
  (rfl)

/-- The inverse component of the tensor comparison is the inverse at the given generators. -/
@[simp]
lemma freeTensorFreeNatIso_inv_app (n m : ℕ) (K L : PointedSSet.{0}) :
    (freeTensorFreeNatIso n m K).inv.app L = (freeTensorFreeIso n m K L).inv :=
  (rfl)

end TauCeti.SymmetricSequence

namespace TauCeti.SymmetricSpectrum

/-- Acting by a free sequence on a free spectrum adds their generating degrees.
This is the unbalanced comparison used both by level smash and by the spectrum smash. -/
noncomputable def freeTensorSequenceIso (n m : ℕ) (K : PointedSSet.{0}) :
    SymmetricSequence.free m ⋙ Mod.tensorLeft ((free n).obj K) ≅
      MonoidalCategory.tensorLeft K ⋙ free (n + m) :=
  Functor.isoWhiskerLeft (SymmetricSequence.free m)
      (Mod.tensorLeftFreeIso (A := SymmetricSequence.sphere) ((SymmetricSequence.free n).obj K)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerRight (SymmetricSequence.freeTensorFreeNatIso n m K)
      (freeMod SymmetricSequence.sphere) ≪≫
    Functor.associator _ _ _

/-- The forward unbalanced comparison reassociates and extends the sequence comparison. -/
@[simp]
lemma freeTensorSequenceIso_hom_app (n m : ℕ) (K L : PointedSSet.{0}) :
    (freeTensorSequenceIso n m K).hom.app L =
      (Mod.tensorLeftFreeIso (A := SymmetricSequence.sphere)
        ((SymmetricSequence.free n).obj K)).hom.app ((SymmetricSequence.free m).obj L) ≫
      (freeMod SymmetricSequence.sphere).map (SymmetricSequence.freeTensorFreeIso n m K L).hom := by
  simp [freeTensorSequenceIso]

/-- The inverse unbalanced comparison is the inverse free tensor comparison extended
to the sphere module, followed by reassociation. -/
@[simp]
lemma freeTensorSequenceIso_inv_app (n m : ℕ) (K L : PointedSSet.{0}) :
    (freeTensorSequenceIso n m K).inv.app L =
      (freeMod SymmetricSequence.sphere).map (SymmetricSequence.freeTensorFreeIso n m K L).inv ≫
        (Mod.tensorLeftFreeIso (A := SymmetricSequence.sphere)
          ((SymmetricSequence.free n).obj K)).inv.app ((SymmetricSequence.free m).obj L) := by
  simp [freeTensorSequenceIso]

/-- The smash product of free symmetric spectra is free in the sum of their degrees. -/
noncomputable def freeSmashFreeIso (n m : ℕ) (K L : PointedSSet.{0}) :
    ((free n).obj K ⊗ (free m).obj L) ≅ (free (n + m)).obj (K ⊗ L) :=
  (Mod.tensorFreeIso ((free n).obj K)).app ((SymmetricSequence.free m).obj L) ≪≫
    (freeTensorSequenceIso n m K).app L

/-- On the generating sequence the inverse comparison inserts the two module units
and projects to the balanced tensor. -/
@[reassoc (attr := simp↓)]
lemma freeModι_comp_freeSmashFreeIso_inv_hom (n m : ℕ) (K L : PointedSSet.{0}) :
    freeModι SymmetricSequence.sphere ((SymmetricSequence.free (n + m)).obj (K ⊗ L)) ≫
        (freeSmashFreeIso n m K L).inv.hom =
      (SymmetricSequence.freeTensorFreeIso n m K L).inv ≫
        (freeModι SymmetricSequence.sphere ((SymmetricSequence.free n).obj K) ⊗ₘ
          freeModι SymmetricSequence.sphere ((SymmetricSequence.free m).obj L)) ≫
          Mod.tensorπ ((free n).obj K) ((free m).obj L) := by
  simp only [freeSmashFreeIso, Iso.trans_inv, Iso.app_inv, freeTensorSequenceIso_inv_app,
    Mod.comp_hom', Mod.tensorLeftFreeIso_inv_app_hom, Mod.tensorFreeIso_inv_app_hom,
    Category.assoc]
  rw [← freeModι_naturality_assoc, freeModι_tensor_assoc, MonoidalCategory.tensorHom_def,
    Category.assoc]
  -- The underlying module of a free spectrum is the free sphere module
  -- on the corresponding free symmetric sequence by definition.
  simp only [free, Functor.comp_obj]

/-- The two generators inserted into the balanced smash product. -/
noncomputable def freeSmashι (n m : ℕ) (K L : PointedSSet.{0}) :
    K ⊗ L ⟶ (evaluation (n + m)).obj ((free n).obj K ⊗ (free m).obj L) :=
      SymmetricSequence.freeTensorι n m K L ≫
        ((freeModι SymmetricSequence.sphere ((SymmetricSequence.free n).obj K) ⊗ₘ
          freeModι SymmetricSequence.sphere ((SymmetricSequence.free m).obj L)) ≫
          Mod.tensorπ ((free n).obj K) ((free m).obj L)).natTrans.app
            (FiniteBijection.mk (n + m))

lemma freeSmashι_def (n m : ℕ) (K L : PointedSSet.{0}) :
    freeSmashι n m K L =
      SymmetricSequence.freeTensorι n m K L ≫
        ((freeModι SymmetricSequence.sphere ((SymmetricSequence.free n).obj K) ⊗ₘ
          freeModι SymmetricSequence.sphere ((SymmetricSequence.free m).obj L)) ≫
          Mod.tensorπ ((free n).obj K) ((free m).obj L)).natTrans.app
            (FiniteBijection.mk (n + m)) :=
  (rfl)

/-- The inverse smash comparison carries the generator in degree `n + m` to the product
of generators in the balanced tensor. -/
@[reassoc (attr := simp↓)]
lemma freeι_comp_evaluation_map_freeSmashFreeIso_inv (n m : ℕ) (K L : PointedSSet.{0}) :
    freeι (n + m) (K ⊗ L) ≫ (evaluation (n + m)).map (freeSmashFreeIso n m K L).inv =
      freeSmashι n m K L := by
  have h := congrArg (fun g : (SymmetricSequence.free (n + m)).obj (K ⊗ L) ⟶ _ ↦
    g.natTrans.app (FiniteBijection.mk (n + m))) (freeModι_comp_freeSmashFreeIso_inv_hom n m K L)
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app] at h
  rw [freeSmashι_def]
  -- Evaluation takes the underlying sequence map at the given degree.
  dsimp only [evaluation]
  rw [freeι_eq, Category.assoc, h, ← Category.assoc,
    SymmetricSequence.freeι_comp_freeTensorFreeIso_inv]
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app]

/-- The smash comparison sends the pair of generators to the free generator. -/
@[reassoc (attr := simp↓)]
lemma freeSmashι_comp_evaluation_map_freeSmashFreeIso_hom (n m : ℕ) (K L : PointedSSet.{0}) :
    freeSmashι n m K L ≫ (evaluation (n + m)).map (freeSmashFreeIso n m K L).hom =
      freeι (n + m) (K ⊗ L) := by
  rw [← freeι_comp_evaluation_map_freeSmashFreeIso_inv, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, (evaluation (n + m)).map_id, Category.comp_id]

/-- Maps from the smash of free spectra agree when they agree on the product generator. -/
@[ext]
lemma freeSmash_hom_ext {n m : ℕ} {K L : PointedSSet.{0}} {E : SymmetricSpectrum}
    {f g : (free n).obj K ⊗ (free m).obj L ⟶ E}
    (h : freeSmashι n m K L ≫ (evaluation (n + m)).map f =
      freeSmashι n m K L ≫ (evaluation (n + m)).map g) : f = g := by
  apply (cancel_epi (freeSmashFreeIso n m K L).inv).mp
  apply free_hom_ext
  rw [(evaluation (n + m)).map_comp, (evaluation (n + m)).map_comp,
    freeι_comp_evaluation_map_freeSmashFreeIso_inv_assoc,
    freeι_comp_evaluation_map_freeSmashFreeIso_inv_assoc]
  exact h

/-- The inverse smash comparison is natural in both generators. -/
@[reassoc]
lemma freeSmashFreeIso_inv_naturality (n m : ℕ) {K L K' L' : PointedSSet.{0}}
    (f : K ⟶ K') (g : L ⟶ L') :
    (free (n + m)).map (f ⊗ₘ g) ≫ (freeSmashFreeIso n m K' L').inv =
      (freeSmashFreeIso n m K L).inv ≫ ((free n).map f ⊗ₘ (free m).map g) := by
  apply freeMod_hom_ext
  rw [Mod.comp_hom', Mod.comp_hom']
  rw [← Category.assoc, freeModι_comp_free_map_hom (n + m) (f ⊗ₘ g), Category.assoc]
  rw [freeModι_comp_freeSmashFreeIso_inv_hom,
    ← Category.assoc _ (freeSmashFreeIso n m K L).inv.hom,
    freeModι_comp_freeSmashFreeIso_inv_hom, ← Category.assoc,
    SymmetricSequence.freeTensorFreeIso_inv_naturality]
  simp only [Category.assoc, Mod.tensorπ_tensorHom_hom]
  apply congrArg ((SymmetricSequence.freeTensorFreeIso n m K L).inv ≫ ·)
  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    freeModι_comp_free_map_hom, freeModι_comp_free_map_hom]

/-- The product generator is natural in both pointed simplicial sets. -/
@[reassoc (attr := simp)]
lemma freeSmashι_naturality (n m : ℕ) {K L K' L' : PointedSSet.{0}}
    (f : K ⟶ K') (g : L ⟶ L') :
    (f ⊗ₘ g) ≫ freeSmashι n m K' L' =
      freeSmashι n m K L ≫ (evaluation (n + m)).map ((free n).map f ⊗ₘ (free m).map g) := by
  rw [← freeι_comp_evaluation_map_freeSmashFreeIso_inv,
    ← freeι_comp_evaluation_map_freeSmashFreeIso_inv, ← Category.assoc, freeι_naturality,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    freeSmashFreeIso_inv_naturality]

/-- The smash comparison is natural in both generators. -/
@[reassoc]
lemma freeSmashFreeIso_hom_naturality (n m : ℕ) {K L K' L' : PointedSSet.{0}}
    (f : K ⟶ K') (g : L ⟶ L') :
    ((free n).map f ⊗ₘ (free m).map g) ≫ (freeSmashFreeIso n m K' L').hom =
      (freeSmashFreeIso n m K L).hom ≫ (free (n + m)).map (f ⊗ₘ g) :=
  (CommSq.mk (freeSmashFreeIso_inv_naturality n m f g) :
    CommSq ((free (n + m)).map (f ⊗ₘ g)) (freeSmashFreeIso n m K L).symm.hom
      (freeSmashFreeIso n m K' L').symm.hom ((free n).map f ⊗ₘ (free m).map g)).vert_inv.w

end TauCeti.SymmetricSpectrum
