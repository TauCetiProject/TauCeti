/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.RelativelyAmple
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum.KernelPair

/-!
# Descending sheaves of modules along an effective descent datum

Let `p : S' ⟶ S` be a morphism of schemes, `D` a descent datum relative to `p` on `π : X ⟶ S'`,
with action `D.act : S' ×_S X ⟶ X`, and `φ : D.act^* M ≅ pr₂^* M` a compatible descent datum on a
sheaf of modules `M` on `X` (`TauCeti.DescentDatum.ModuleDatum`). Suppose that `D` is effective,
or more generally that a morphism `q : X ⟶ T` identifies the action space `S' ×_S X` with the
kernel pair `X ×_T X`, the action and the second projection being the two projections. Then `φ` is
a descent datum on `M` along the single morphism `q`: on the chosen pullbacks given by the action
spaces (`TauCeti.DescentDatum.chosenPullback₃`), its gluing morphism is the isomorphism of `φ` and
its cocycle and unit conditions are those of `φ`
(`TauCeti.DescentDatum.ModuleDatum.descentData`). When `q` is flat, surjective and
quasi-compact, fpqc descent of quasi-coherent sheaves makes this descent datum effective:
`M` descends to a quasi-coherent sheaf on `T`, which is invertible if `M` is.

Applied to polarised descent, this descends the polarisation together with the scheme. Along a
surjective, flat and quasi-compact `p`, a descent datum on a scheme `X` carrying a relatively ample
invertible sheaf `L` with compatible descent datum is effective
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple`), with
descended scheme `Y` and quotient map `X ≅ Y ×_S S' ⟶ Y`, a base change of `p`. The sheaf `L` then
descends to an invertible sheaf on `Y`, which is relatively ample over `S` since relative ampleness
can be tested after the base change `p`
(`TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_pullback_iff_of_isPullback`).

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum.descentData`: a compatible descent datum on a quasi-coherent
  sheaf, as a descent datum along a quotient map `q` of `D`.
* `TauCeti.DescentDatum.ModuleDatum.exists_nonempty_iso_descentData` and
  `TauCeti.DescentDatum.ModuleDatum.exists_invertibleSheaf_nonempty_iso_descentData`: along a flat,
  surjective and quasi-compact quotient map, quasi-coherent and invertible sheaves with compatible
  descent data descend.
* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_invertibleSheaf_of_isRelativelyAmple`:
  **polarised descent, with the polarisation**. The scheme descends, and its relatively ample
  invertible sheaf descends to a relatively ample invertible sheaf on the descended scheme.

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
  pullHom'_hom_self _ := by
    have h := Pseudofunctor.DescentData'.pullHom'_eq_pullHom (F := qcohPseudofunctor)
      (f := fun _ : Unit ↦ q) (sq := fun _ _ ↦ hq.chosenPullback)
      (obj := fun _ ↦ (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left))
      (obj' := fun _ ↦ (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left))
      (hom := fun _ _ ↦ φ.qcohHom) q (i₁ := ()) (i₂ := ()) (𝟙 X.left)
      (𝟙 X.left) ε (Category.id_comp q) (Category.id_comp q) D.lift_act (pullback.lift_snd _ _ _)
    refine h.trans (ObjectProperty.hom_ext _ ?_)
    exact (qcohPseudofunctor_pullHom_hom _ _ _ _ _ _).trans φ.unit
  pullHom'_hom_comp _ _ _ := by
    have h (g : _ ⟶ pullback p (X.hom ≫ p)) (f₁ f₂ : _ ⟶ X.left)
        (hf₁ : f₁ ≫ q = (chosenPullback₃ D hq).p) (hf₂ : f₂ ≫ q = (chosenPullback₃ D hq).p)
        (hp₁ : g ≫ D.act = f₁) (hp₂ : g ≫ pr₂ = f₂) :=
      Pseudofunctor.DescentData'.pullHom'_eq_pullHom (F := qcohPseudofunctor)
        (f := fun _ : Unit ↦ q) (sq := fun _ _ ↦ hq.chosenPullback)
        (obj := fun _ ↦ (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left))
        (obj' := fun _ ↦ (⟨M, inferInstance⟩ : QuasicoherentSheaf X.left))
        (hom := fun _ _ ↦ φ.qcohHom) _ (i₁ := ()) (i₂ := ())
        f₁ f₂ g hf₁ hf₂ hp₁ hp₂
    have hP : (chosenPullback₃ D hq).p = μ[D] ≫ D.act ≫ q := rfl
    have hμ₁ : (μ[D] ≫ D.act) ≫ q = (chosenPullback₃ D hq).p := (Category.assoc _ _ _).trans hP.symm
    have hμ₂ : (μ[D] ≫ pr₂) ≫ q = (chosenPullback₃ D hq).p :=
      ((Category.assoc _ _ _).trans (μ[D] ≫= hq.w.symm)).trans hP.symm
    have hq₁ : (q₂ ≫ D.act) ≫ q = (chosenPullback₃ D hq).p :=
      ((pullback.lift_snd _ _ _).symm =≫ q).trans hμ₂
    have hq₂ : (q₂ ≫ pr₂) ≫ q = (chosenPullback₃ D hq).p :=
      (Category.assoc _ _ _).trans
        ((q₂ ≫= hq.w.symm).trans ((Category.assoc _ _ _).symm.trans hq₁))
    refine ((h μ[D] _ _ hμ₁ hμ₂ rfl rfl =≫ _).trans
      ((_ ≫= h q₂ _ _ hμ₂ hq₂ (pullback.lift_snd _ _ _).symm rfl).trans ?_)).trans
        (h ρ _ _ hμ₁ hq₂ D.act_assoc.symm (pullback.lift_snd _ _ _)).symm
    have e₁ := qcohPseudofunctor_pullHom_hom φ.qcohHom μ[D] (μ[D] ≫ D.act) (μ[D] ≫ pr₂) rfl rfl
    have e₂ := qcohPseudofunctor_pullHom_hom φ.qcohHom q₂ (μ[D] ≫ pr₂) (q₂ ≫ pr₂)
      (pullback.lift_snd _ _ _).symm rfl
    have e₃ := qcohPseudofunctor_pullHom_hom φ.qcohHom ρ (μ[D] ≫ D.act) (q₂ ≫ pr₂)
      D.act_assoc.symm (pullback.lift_snd _ _ _)
    rw [qcohHom_hom] at e₁ e₂ e₃
    exact ObjectProperty.hom_ext _ (((congrArg₂ (· ≫ ·) e₁ e₂).trans φ.cocycle).trans e₃.symm)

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
  rfl

/-- On the action space, viewed as `X ×_T X`, the gluing morphism of `φ.descentData hq` is the
isomorphism `D.act^* M ≅ pr₂^* M` of `φ`. -/
@[simp]
lemma descentData_hom_act_snd (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q) :
    (φ.descentData hq).hom (D.act ≫ q) (i₁ := ()) (i₂ := ()) D.act pr₂ rfl hq.w.symm =
      qcohHom φ :=
  Pseudofunctor.DescentData'.pullHom'_eq_hom (descentData' φ hq) () ()

/-- A single flat, surjective and quasi-compact morphism is an fpqc covering family. -/
private lemma ofArrows_mem_fpqcTopology {Z : Scheme.{u}} (q : Z ⟶ T) [Flat q] [Surjective q]
    [QuasiCompact q] : Sieve.ofArrows (fun _ : Unit ↦ Z) (fun _ ↦ q) ∈ Scheme.fpqcTopology T := by
  rw [Sieve.ofArrows, Presieve.ofArrows_pUnit.{0}]
  exact Precoverage.generate_mem_toGrothendieck q.singleton_mem_fpqcPrecoverage

/-- **Effective descent of quasi-coherent sheaves along an effective descent datum.** If the
quotient map `q : X ⟶ T` of `D` is flat, surjective and quasi-compact, then every quasi-coherent
sheaf `M` on `X` with a compatible descent datum `φ` descends to a quasi-coherent sheaf on `T`, its
canonical descent datum along `q` being isomorphic to that of `φ`. -/
theorem exists_nonempty_iso_descentData [Flat q] [Surjective q] [QuasiCompact q]
    (φ : D.ModuleDatum M) (hq : IsPullback D.act pr₂ q q) :
    ∃ N : QuasicoherentSheaf T,
      Nonempty ((qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj N ≅ φ.descentData hq) :=
  have := qcohPseudofunctor.isEquivalence_toDescentData _ (ofArrows_mem_fpqcTopology q)
  ⟨_, ⟨(qcohPseudofunctor.toDescentData _).objObjPreimageIso (φ.descentData hq)⟩⟩

/-- **Effective descent of invertible sheaves along an effective descent datum.** If the quotient
map `q : X ⟶ T` of `D` is flat, surjective and quasi-compact, then every invertible sheaf `L` on `X`
with a compatible descent datum `φ` descends to an invertible sheaf on `T`, its canonical descent
datum along `q` being isomorphic to that of `φ`. -/
theorem exists_invertibleSheaf_nonempty_iso_descentData [Flat q] [Surjective q] [QuasiCompact q]
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) (hq : IsPullback D.act pr₂ q q) :
    ∃ L' : InvertibleSheaf T,
      Nonempty ((qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj
        ((InvertibleSheaf.toQuasicoherent T).obj L') ≅ φ.descentData hq) :=
  exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology _ (ofArrows_mem_fpqcTopology q) _
    fun _ ↦ L.property

end ModuleDatum

/-- **Polarised descent, with the polarisation.** Along a surjective, flat and quasi-compact
`p : S' ⟶ S`, let `D` be a descent datum on `X ⟶ S'` and `L` a relatively ample invertible sheaf on
`X` with a compatible descent datum `φ`. Then `D` is effective, with descended scheme `Y ⟶ S` and
`g : Y ×_S S' ≅ X`, and `L` descends along the quotient map `X ≅ Y ×_S S' ⟶ Y` to an invertible
sheaf `L'` on `Y`, relatively ample over `S`: the canonical descent datum of `L'` along the quotient
map is isomorphic to the one given by `φ`. -/
theorem exists_baseChange_hom_isIso_invertibleSheaf_of_isRelativelyAmple [Surjective p] [Flat p]
    [QuasiCompact p] (D : DescentDatum p X) (L : InvertibleSheaf X.left)
    (φ : D.ModuleDatum L.obj) (hL : (LineBundleClass.mk L).IsRelativelyAmple X.hom) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D) (_ : IsIso g.hom) (L' : InvertibleSheaf Y.left),
      (LineBundleClass.mk L').IsRelativelyAmple Y.hom ∧
        Nonempty ((qcohPseudofunctor.toDescentData
          (fun _ : Unit ↦ CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p)).obj
            ((InvertibleSheaf.toQuasicoherent Y.left).obj L') ≅
          φ.descentData g.isPullback_act_snd) := by
  obtain ⟨Y, g, hg⟩ := exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple D L φ hL
  obtain ⟨L', ⟨e⟩⟩ := φ.exists_invertibleSheaf_nonempty_iso_descentData g.isPullback_act_snd
  refine ⟨Y, g, hg, L', ?_, ⟨e⟩⟩
  set q := CategoryTheory.inv g.hom.left ≫ pullback.fst Y.hom p
  have H : IsPullback q X.hom Y.hom p :=
    (IsPullback.of_hasPullback Y.hom p).of_iso (asIso g.hom.left) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp [q]) (by simp) (by simp) (by simp)
  have hcls : LineBundleClass.pullback q (LineBundleClass.mk L') = LineBundleClass.mk L := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj q L') ≪≫
      (SheafOfModules.isQuasicoherent X.left.ringCatSheaf).ι.mapIso
        (Pseudofunctor.DescentData.isoApp e ())⟩
  rw [← LineBundleClass.isRelativelyAmple_pullback_iff_of_isPullback H, hcls]
  exact hL

end TauCeti.DescentDatum
