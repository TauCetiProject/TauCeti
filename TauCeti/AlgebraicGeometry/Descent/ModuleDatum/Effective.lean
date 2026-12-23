/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.KernelPair

/-!
# Compatible descent data on quasi-coherent sheaves as descent data along a quotient map

Let `p : S' ⟶ S` be a morphism of schemes, `D` a descent datum relative to `p` on `π : X ⟶ S'`,
with action `D.act : S' ×_S X ⟶ X`, and `φ : D.act^* M ≅ pr₂^* M` a compatible descent datum on a
quasi-coherent sheaf `M` on `X` (`TauCeti.DescentDatum.ModuleDatum`). Suppose that `D` is
effective, or more generally that a morphism `q : X ⟶ T` identifies the action space `S' ×_S X`
with the kernel pair `X ×_T X`, the action and the second projection being the two projections.
Then `φ` is a descent datum on `M` along the single morphism `q`: on the chosen pullbacks given by
the action spaces (`TauCeti.DescentDatum.chosenPullback₃`), its gluing morphism is the isomorphism
of `φ` and its cocycle and unit conditions are those of `φ`
(`TauCeti.DescentDatum.ModuleDatum.descentData`). When `q` is flat, surjective and
quasi-compact, fpqc descent of quasi-coherent sheaves (`qcohPseudofunctor_isStack_fpqcTopology`)
makes this descent datum effective, so that `M` descends to a quasi-coherent sheaf on `T`. This is
how the polarisation descends in polarised descent (`TauCeti.AlgebraicGeometry.Descent.Polarised`).

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum.descentData`: a compatible descent datum on a quasi-coherent
  sheaf, as a descent datum along a quotient map `q` of `D`.
* `TauCeti.DescentDatum.ModuleDatum.descentData_hom_act_snd`: on the action space, viewed as
  `X ×_T X`, its gluing morphism is `φ`.
* `TauCeti.DescentDatum.ModuleDatum.descentData_hom_eq_pullHom`: every gluing morphism of
  `φ.descentData hq` is a restriction of `φ`.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1 and §7.
* The Stacks Project, Chapter *Descent*, Sections *Descent of quasi-coherent sheaves* and
  *Descent data for schemes over schemes*.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
  Pseudofunctor.LocallyDiscreteOpToCat TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum

variable {S S' T : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}

/-- The second projection `S' ×_S X ⟶ X`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)
/-- The first projection `S' ×_S (S' ×_S X) ⟶ S'`. -/
local notation "q₁" => pullback.fst p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- The second projection `S' ×_S (S' ×_S X) ⟶ S' ×_S X`. -/
local notation "q₂" => pullback.snd p (pullback.fst p (X.hom ≫ p) ≫ p)
/-- The face map `(s₁, (s₂, x)) ↦ (s₁, s₂ · x)`. -/
local notation "μ[" D "]" => pullback.lift q₁ (q₂ ≫ DescentDatum.act D)
  (DescentDatum.fst_comp_eq_snd_act_comp D)
/-- The face map `(s₁, (s₂, x)) ↦ (s₁, x)`. -/
local notation "ρ" => pullback.lift q₁ (q₂ ≫ pr₂) (DescentDatum.fst_comp_eq_snd_snd_comp p X)
/-- The section `x ↦ (π x, x)`. -/
local notation "ε" => pullback.lift X.hom (𝟙 X.left) (Eq.symm (Category.id_comp (X.hom ≫ p)))

namespace ModuleDatum

variable {D : DescentDatum p X} {q : X.left ⟶ T} {M : X.left.Modules} [M.IsQuasicoherent]

/-- The isomorphism `D.act^* M ≅ pr₂^* M` of a compatible descent datum `φ` on a quasi-coherent
sheaf `M`, as a morphism of quasi-coherent sheaves on the action space. -/
def qcohHom (φ : D.ModuleDatum M) :
    (qcohPseudofunctor.map D.act.op.toLoc).toFunctor.obj
        (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left) ⟶
      (qcohPseudofunctor.map (pr₂).op.toLoc).toFunctor.obj
        (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left) :=
  ObjectProperty.homMk φ.iso.hom

/-- The underlying morphism of sheaves of modules of `qcohHom φ` is the isomorphism of `φ`. -/
@[simp]
lemma qcohHom_hom (φ : D.ModuleDatum M) : (qcohHom φ).hom = φ.iso.hom :=
  (rfl)

/-- Along a morphism `g` to the action space, viewed as `X ×_T X`, the restriction `pullHom'` of
the gluing morphism `qcohHom φ` on chosen pullbacks is the restriction of `qcohHom φ` along `g`. -/
lemma pullHom'_qcohHom (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q)
    {Z : Scheme.{u}} (r : Z ⟶ T) (g : Z ⟶ pullback p (X.hom ≫ p)) (f₁ f₂ : Z ⟶ X.left)
    (hf₁ : f₁ ≫ q = r) (hf₂ : f₂ ≫ q = r) (hp₁ : g ≫ D.act = f₁) (hp₂ : g ≫ pr₂ = f₂) :
    Pseudofunctor.DescentData'.pullHom' (F := qcohPseudofunctor) (f := fun _ : Unit ↦ q)
      (sq := fun _ _ ↦ hq.chosenPullback)
      (obj := fun _ ↦ (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left))
      (obj' := fun _ ↦ (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left))
      (fun _ _ ↦ qcohHom φ) r (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂ =
      pullHom (qcohHom φ) g f₁ f₂ hp₁ hp₂ :=
  Pseudofunctor.DescentData'.pullHom'_eq_pullHom (F := qcohPseudofunctor) (f := fun _ : Unit ↦ q)
    (sq := fun _ _ ↦ hq.chosenPullback) (hom := fun _ _ ↦ qcohHom φ) r f₁ f₂ g hf₁ hf₂ hp₁ hp₂

/-- **The descent datum along the quotient map, on chosen pullbacks.** Let `q : X ⟶ T` exhibit the
action space of `D` as the fibre product `X ×_T X`, the action and the second projection being the
two projections. A compatible descent datum `φ` on a quasi-coherent sheaf `M` on `X` is then a
descent datum on `M` along `q`, on the chosen pullbacks given by the action spaces
(`TauCeti.DescentDatum.chosenPullback₃`). Its cocycle and unit conditions are those of `φ`. -/
@[expose] def descentData' (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q) :
    qcohPseudofunctor.DescentData' (f := fun _ : Unit ↦ q) (fun _ _ ↦ hq.chosenPullback)
      (fun _ _ _ ↦ chosenPullback₃ D hq) where
  obj _ := (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left)
  hom _ _ := qcohHom φ
  -- The identity and composites of morphisms of quasi-coherent sheaves are those of the underlying
  -- sheaves (`InducedCategory.id_hom`, `InducedCategory.comp_hom`). They are applied through
  -- `Eq.trans` because `qcohPseudofunctor.obj` is `QuasicoherentSheaf` only up to unfolding, so
  -- `rw` cannot find them.
  pullHom'_hom_self _ :=
    (pullHom'_qcohHom φ hq q ε _ _ (Category.id_comp q) (Category.id_comp q) D.lift_act
      (pullback.lift_snd _ _ _)).trans
      (ObjectProperty.hom_ext _ ((qcohPseudofunctor_pullHom_hom _ _ _ _ _ _).trans
        (by rw [qcohHom_hom]; exact φ.unit.trans (InducedCategory.id_hom _).symm)))
  pullHom'_hom_comp _ _ _ := by
    have hμ₁ : (μ[D] ≫ D.act) ≫ q = (chosenPullback₃ D hq).p := by simp
    have hμ₂ : (μ[D] ≫ pr₂) ≫ q = (chosenPullback₃ D hq).p := by simp [hq.w]
    have hq₂ : (q₂ ≫ pr₂) ≫ q = (chosenPullback₃ D hq).p := by simp [hq.w]
    refine ((pullHom'_qcohHom φ hq _ μ[D] _ _ hμ₁ hμ₂ rfl rfl =≫ _).trans
      ((_ ≫= pullHom'_qcohHom φ hq _ q₂ _ _ hμ₂ hq₂ (pullback.lift_snd _ _ _).symm rfl).trans
        ?_)).trans (pullHom'_qcohHom φ hq _ ρ _ _ hμ₁ hq₂ D.act_assoc.symm
          (pullback.lift_snd _ _ _)).symm
    have e₁ := qcohPseudofunctor_pullHom_hom φ.qcohHom μ[D] (μ[D] ≫ D.act) (μ[D] ≫ pr₂) rfl rfl
    have e₂ := qcohPseudofunctor_pullHom_hom φ.qcohHom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂)
      (pullback.lift_snd _ _ _).symm rfl
    have e₃ := qcohPseudofunctor_pullHom_hom φ.qcohHom ρ (μ[D] ≫ D.act) (q₂ ≫ pr₂)
      D.act_assoc.symm (pullback.lift_snd _ _ _)
    rw [qcohHom_hom] at e₁ e₂ e₃
    exact ObjectProperty.hom_ext _ ((InducedCategory.comp_hom _ _).trans
      (((congrArg₂ (· ≫ ·) e₁ e₂).trans φ.cocycle).trans e₃.symm))

/-- The sheaf carrying `descentData' φ hq` is `M`. -/
@[simp]
lemma descentData'_obj (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q) (i : Unit) :
    (descentData' φ hq).obj i = (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left) :=
  (rfl)

/-- The gluing morphism of `descentData' φ hq` is the isomorphism of `φ`. -/
@[simp]
lemma descentData'_hom (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q) (i j : Unit) :
    (descentData' φ hq).hom i j = qcohHom φ :=
  (rfl)

/-- **The descent datum along the quotient map.** Let `q : X ⟶ T` exhibit the action space of `D`
as the fibre product `X ×_T X`, the action and the second projection being the two projections.
A compatible descent datum `φ` on a quasi-coherent sheaf `M` on `X` is then a descent datum on `M`
along the single morphism `q`, in the sense of
`CategoryTheory.Pseudofunctor.DescentData` for quasi-coherent sheaves. -/
@[expose] def descentData (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q) :
    qcohPseudofunctor.DescentData (fun _ : Unit ↦ q) :=
  (descentData' φ hq).descentData

/-- The sheaf carrying `φ.descentData hq` is `M`. -/
@[simp]
lemma descentData_obj_obj (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q) (i : Unit) :
    ((φ.descentData hq).obj i).obj = M :=
  (rfl)

/-- On the action space, viewed as `X ×_T X`, the gluing morphism of `φ.descentData hq` is the
isomorphism `D.act^* M ≅ pr₂^* M` of `φ`. -/
@[simp]
lemma descentData_hom_act_snd (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q) :
    (φ.descentData hq).hom (D.act ≫ q) (i₁ := ()) (i₂ := ()) D.act pr₂ rfl hq.w.symm =
      qcohHom φ :=
  Pseudofunctor.DescentData'.pullHom'_eq_hom (descentData' φ hq) () ()

/-- **The gluing morphisms of `φ.descentData hq` are restrictions of `φ`.** For `f₁ f₂ : Y ⟶ X`
with `f₁ ≫ q = f₂ ≫ q`, the gluing morphism `f₁^* M ⟶ f₂^* M` of `φ.descentData hq` is the
restriction of `φ : D.act^* M ≅ pr₂^* M` along any `k : Y ⟶ S' ×_S X` with `k ≫ D.act = f₁` and
`k ≫ pr₂ = f₂`, which exists because the action space is the kernel pair of `q`. -/
lemma descentData_hom_eq_pullHom (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q)
    {Y : Scheme.{u}} (r : Y ⟶ T) (f₁ f₂ : Y ⟶ X.left) (hf₁ : f₁ ≫ q = r) (hf₂ : f₂ ≫ q = r)
    (k : Y ⟶ pullback p (X.hom ≫ p)) (hk₁ : k ≫ D.act = f₁) (hk₂ : k ≫ pr₂ = f₂) :
    (φ.descentData hq).hom r (i₁ := ()) (i₂ := ()) f₁ f₂ hf₁ hf₂ =
      pullHom (qcohHom φ) k f₁ f₂ hk₁ hk₂ := by
  rw [← φ.descentData_hom_act_snd hq]
  exact ((φ.descentData hq).pullHom_hom k (D.act ≫ q) r (by rw [reassoc_of% hk₁, hf₁]) D.act pr₂
    rfl hq.w.symm f₁ f₂ hk₁ hk₂).symm

end ModuleDatum

end TauCeti.DescentDatum
