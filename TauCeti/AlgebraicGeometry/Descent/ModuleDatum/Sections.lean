/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum.Effective
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
public import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# Sections of a descended quasi-coherent sheaf

Let `p : S' ⟶ S` be a morphism of schemes, `D` a descent datum relative to `p` on `X ⟶ S'`, and
`q : X ⟶ T` a morphism identifying the action space `S' ×_S X` with the kernel pair `X ×_T X`,
the action `D.act` and the second projection `pr₂` being the two projections; for instance the
quotient map `X ≅ Y ×_S S' ⟶ Y` of an effective `D`. A compatible descent datum `φ` on a
quasi-coherent sheaf `M` on `X` is then a descent datum along `q`
(`TauCeti.DescentDatum.ModuleDatum.descentData`).

This file identifies the global sections of a sheaf descended from `φ` with the global sections
of `M` invariant under `φ` (`TauCeti.DescentDatum.ModuleDatum.invariants`), those `t` with
`φ (D.act^* t) = pr₂^* t`.

First, with no hypothesis on `q`, the morphisms from the canonical descent datum of the structure
sheaf `𝒪_T` along `q` to `φ.descentData` are the invariant sections
(`TauCeti.DescentDatum.ModuleDatum.descentDataHomEquivInvariants`). Such a morphism is a morphism
`q^* 𝒪_T ⟶ M`, which is its value `t` on the free generator `q^* 1`, and its compatibility with the
gluing isomorphisms on `X ×_T X = S' ×_S X` is the invariance of `t`: both sides are morphisms out
of the free module `D.act^* q^* 𝒪_T`, determined by their values on its generator, and these values
are `φ (D.act^* t)` and `pr₂^* t`. By the descent-data condition along the single kernel pair
square (`CategoryTheory.Pseudofunctor.DescentData.homMkOfIsPullback`), compatibility there
suffices.

Second, if `q` generates an fpqc covering sieve, morphisms of quasi-coherent sheaves descend along
`q` (`TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_isPrestack_fpqcTopology`). Global
sections of a quasi-coherent sheaf `E` on `T` are morphisms `𝒪_T ⟶ E`. So if the canonical descent
datum of `E` along `q` is isomorphic to `φ.descentData`, through `e`, then pulling back along `q`
and applying the resulting `q^* E ≅ M` is an additive equivalence from `Γ(T, E)` onto the
invariant sections of `M` (`TauCeti.DescentDatum.ModuleDatum.sectionsAddEquivInvariants`). This is
the descent of sections in fpqc descent of quasi-coherent sheaves; applied to a polarisation it
descends the global sections of the polarisation together with the polarised scheme (SGA 1,
Exposé VIII, §7).

## Main declarations

* `TauCeti.DescentDatum.ModuleDatum.descentDataHomEquivInvariants`: morphisms of descent data
  along `q` from the structure sheaf to `φ.descentData` are the invariant sections of `M`.
* `TauCeti.DescentDatum.ModuleDatum.sectionsAddEquivInvariants`: **descent of sections**. Along an
  fpqc covering `q`, the global sections of a quasi-coherent sheaf descended from `φ` are the
  invariant sections of `M`, by pullback along `q`
  (`TauCeti.DescentDatum.ModuleDatum.coe_sectionsAddEquivInvariants_apply`).

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §1 and §7.
* The Stacks Project, Chapter *Descent*, Section *Descent of quasi-coherent sheaves*.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.DescentDatum.ModuleDatum

variable {S S' T : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}

/-- The second projection `S' ×_S X ⟶ X`. -/
local notation "pr₂" => pullback.snd p (X.hom ≫ p)

variable {D : DescentDatum p X} {q : X.left ⟶ T} {M : X.left.Modules} (φ : D.ModuleDatum M)

/-- The pullback `q^* 1` of the global section `1` of `𝒪_T`, a global section of `q^* 𝒪_T`. -/
private abbrev pullbackOne (q : X.left ⟶ T) :
    Γ((Scheme.Modules.pullback q).obj (𝟙_ T.Modules), ⊤) :=
  q.pullbackSectionsLE (𝟙_ T.Modules) ⊤ ⊤ q.preimage_top.ge (1 : Γ(T, ⊤))

/-- The global section `q^* 1` of `q^* 𝒪_T` is a free generator. -/
private theorem isIso_unitHomEquivTop_symm_pullbackOne (q : X.left ⟶ T) :
    IsIso (C := X.left.Modules)
      (((Scheme.Modules.pullback q).obj (𝟙_ T.Modules)).unitHomEquivTop.symm (pullbackOne q)) :=
  Scheme.Modules.isIso_unitHomEquivTop_symm_pullbackSectionsLE q (M := 𝟙_ T.Modules)
    (1 : Γ(T, ⊤)) (Scheme.Modules.isIso_unitHomEquivTop_symm_one (X := T))

/-- The global section `a^* q^* 1` of `a^* q^* 𝒪_T` is a free generator. -/
private theorem epi_unitHomEquivTop_symm_pullbackSectionsLE_pullbackOne
    {Y : Scheme.{u}} (a : Y ⟶ X.left) (q : X.left ⟶ T) :
    Epi (C := Y.Modules) (((Scheme.Modules.pullback a).obj
      ((Scheme.Modules.pullback q).obj (𝟙_ T.Modules))).unitHomEquivTop.symm
        (a.pullbackSectionsLE _ ⊤ ⊤ a.preimage_top.ge (pullbackOne q))) := by
  have := Scheme.Modules.isIso_unitHomEquivTop_symm_pullbackSectionsLE a _
    (isIso_unitHomEquivTop_symm_pullbackOne q)
  exact IsIso.epi_of_iso _

/-- The morphism `q^* 𝒪_T ≅ 𝒪_X ⟶ M` of a global section `t` of `M`. -/
private abbrev pullbackUnitHom (q : X.left ⟶ T) (t : Γ(M, ⊤)) :
    (Scheme.Modules.pullback q).obj (𝟙_ T.Modules) ⟶ M :=
  (Scheme.Modules.pullbackObjUnitIso q).hom ≫
    (show Scheme.Modules.unit X.left ⟶ M from M.unitHomEquivTop.symm t)

/-- The morphism `q^* 𝒪_T ≅ 𝒪_X ⟶ M` of a global section `t` of `M` sends `q^* 1` to `t`. -/
private theorem pullbackUnitHom_app_pullbackOne (q : X.left ⟶ T) (t : Γ(M, ⊤)) :
    (pullbackUnitHom q t).app ⊤ (pullbackOne q) = t := by
  rw [Scheme.Modules.Hom.comp_app_apply, Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSectionsLE]
  -- `q^♯ 1 = 1`, and the morphism of `t` sends `1` to `t` (`unitHomEquivTop_apply`).
  refine (congrArg _ (map_one (q.appLE ⊤ ⊤ q.preimage_top.ge).hom)).trans ?_
  exact ((M.unitHomEquivTop_apply _).symm.trans (M.unitHomEquivTop.apply_symm_apply t))

/-- A morphism `f₀ : q^* 𝒪_T ⟶ M` is compatible with the gluing isomorphisms of the canonical
descent datum of `𝒪_T` and of `φ.descentData` on the action space exactly when its value on the
free generator `q^* 1` is invariant under `φ`. -/
private theorem comm_iff_mem_invariants (hq : IsPullback D.act pr₂ q q)
    (f₀ : (Scheme.Modules.pullback q).obj (𝟙_ T.Modules) ⟶ M) :
    (Scheme.Modules.pullback D.act).map f₀ ≫ φ.iso.hom =
        (Scheme.Modules.pullbackCompIsoOfCommSq hq.toCommSq).hom.app (𝟙_ T.Modules) ≫
          (Scheme.Modules.pullback pr₂).map f₀ ↔
      f₀.app ⊤ (pullbackOne q) ∈ φ.invariants := by
  -- Both sides, evaluated on the generator `D.act^* q^* 1`, give `φ (D.act^* t)` and `pr₂^* t`
  -- for `t = f₀ (q^* 1)`.
  have hL : ((Scheme.Modules.pullback D.act).map f₀ ≫ φ.iso.hom).app ⊤
      (D.act.pullbackSectionsLE _ ⊤ ⊤ D.act.preimage_top.ge (pullbackOne q)) =
        φ.iso.hom.app ⊤ (D.act.pullbackSections M ⊤ (f₀.app ⊤ (pullbackOne q))) := by
    rw [Scheme.Modules.Hom.comp_app_apply, Scheme.Hom.pullbackSectionsLE_naturality,
      Scheme.Hom.pullbackSectionsLE_top]
  have hR : ((Scheme.Modules.pullbackCompIsoOfCommSq hq.toCommSq).hom.app (𝟙_ T.Modules) ≫
        (Scheme.Modules.pullback pr₂).map f₀).app ⊤
          (D.act.pullbackSectionsLE _ ⊤ ⊤ D.act.preimage_top.ge (pullbackOne q)) =
      Scheme.Hom.pullbackSectionsLE pr₂ M ⊤ ⊤ (Scheme.Hom.preimage_top pr₂).ge
        (f₀.app ⊤ (pullbackOne q)) := by
    rw [Scheme.Modules.Hom.comp_app_apply,
      Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE hq.toCommSq
        (𝟙_ T.Modules) ⊤ ⊤ q.preimage_top.ge ⊤ q.preimage_top.ge ⊤ D.act.preimage_top.ge
        (Scheme.Hom.preimage_top pr₂).ge (1 : Γ(T, ⊤)),
      Scheme.Hom.pullbackSectionsLE_naturality]
  rw [Scheme.Hom.pullbackSectionsLE_top pr₂ M (f₀.app ⊤ (pullbackOne q))] at hR
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [ModuleDatum.mem_invariants_iff, ← hL, ← hR, h]
  · exact Scheme.Modules.hom_ext_of_epi_unitHomEquivTop_symm _
      (epi_unitHomEquivTop_symm_pullbackSectionsLE_pullbackOne D.act q)
      (hL.trans ((ModuleDatum.mem_invariants_iff.mp h).trans hR.symm))

variable [M.IsQuasicoherent]

/-- The invariant section attached to a morphism of descent data along `q` from the structure
sheaf to `φ.descentData`: its value on the free generator `q^* 1` of `q^* 𝒪_T`. -/
private def sectionOfDescentDataHom (hq : IsPullback D.act pr₂ q q)
    (f : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj (𝟙_ (QuasicoherentSheaf T)) ⟶
      φ.descentData hq) :
    φ.invariants :=
  ⟨(f.hom ()).hom.app ⊤ (pullbackOne q), by
    refine (comm_iff_mem_invariants φ hq (f.hom ()).hom).mp ?_
    have h := f.comm (D.act ≫ q) D.act pr₂ rfl hq.w.symm (i₁ := ()) (i₂ := ())
    rw [φ.descentData_hom_act_snd hq] at h
    have h' := (qcohPseudofunctor_toDescentData_obj_hom_comp_iff (fun _ : Unit ↦ q) hq.toCommSq
      (𝟙_ (QuasicoherentSheaf T)) (f.hom ()) (f.hom ()) (qcohHom φ)).mp h
    rwa [qcohHom_hom] at h'⟩

/-- The morphism of descent data along `q` from the structure sheaf to `φ.descentData` attached to
an invariant section `t`: the morphism `q^* 𝒪_T ≅ 𝒪_X ⟶ M` sending `1` to `t`. -/
private def descentDataHomOfInvariants (hq : IsPullback D.act pr₂ q q) (t : φ.invariants) :
    (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj (𝟙_ (QuasicoherentSheaf T)) ⟶
      φ.descentData hq :=
  Pseudofunctor.DescentData.homMkOfIsPullback
    (fun _ ↦ ObjectProperty.homMk (pullbackUnitHom q (M := M) t))
    (fun _ _ ↦ hq) fun _ _ ↦ by
      rw [φ.descentData_hom_act_snd hq]
      refine (qcohPseudofunctor_toDescentData_obj_hom_comp_iff (fun _ : Unit ↦ q) hq.toCommSq
        (𝟙_ (QuasicoherentSheaf T)) _ _ (qcohHom φ)).mpr ?_
      rw [qcohHom_hom]
      refine (comm_iff_mem_invariants φ hq _).mpr ?_
      exact (pullbackUnitHom_app_pullbackOne q (t : Γ(M, ⊤))).symm ▸ t.property

/-- The value of `descentDataHomOfInvariants φ hq t` on the free generator `q^* 1` is `t`. -/
private theorem descentDataHomOfInvariants_hom_hom_app_pullbackOne (hq : IsPullback D.act pr₂ q q)
    (t : φ.invariants) (i : Unit) :
    ((descentDataHomOfInvariants φ hq t).hom i).hom.app ⊤ (pullbackOne q) = (t : Γ(M, ⊤)) := by
  have h : ((descentDataHomOfInvariants φ hq t).hom i).hom = pullbackUnitHom q (M := M) t :=
    congrArg InducedCategory.Hom.hom (Pseudofunctor.DescentData.homMkOfIsPullback_hom _ _ _ i)
  exact (congrArg (fun g ↦ g.app ⊤ (pullbackOne q)) h).trans
    (pullbackUnitHom_app_pullbackOne q (t : Γ(M, ⊤)))

/-- **Morphisms of descent data from the structure sheaf are invariant sections.** Let
`q : X ⟶ T` identify the action space `S' ×_S X` of `D` with the kernel pair `X ×_T X`. A morphism
from the canonical descent datum of `𝒪_T` along `q` to the descent datum `φ.descentData hq` of a
compatible module datum `φ` on `M` is a morphism `q^* 𝒪_T ⟶ M` compatible with the gluing
isomorphisms. It corresponds to its value on the free generator `q^* 1`
(`coe_descentDataHomEquivInvariants_apply`), which is invariant under `φ`, and every invariant
section arises in this way. No hypothesis on `q` is needed. -/
def descentDataHomEquivInvariants (hq : IsPullback D.act pr₂ q q) :
    ((qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj (𝟙_ (QuasicoherentSheaf T)) ⟶
      φ.descentData hq) ≃ φ.invariants where
  toFun := sectionOfDescentDataHom φ hq
  invFun := descentDataHomOfInvariants φ hq
  left_inv f := by
    -- Both morphisms of descent data have components out of `q^* 𝒪_T`, determined by their values
    -- on its free generator `q^* 1`, which agree.
    refine Pseudofunctor.DescentData.hom_ext fun i ↦ ObjectProperty.hom_ext _ ?_
    refine Scheme.Modules.hom_ext_of_epi_unitHomEquivTop_symm (pullbackOne q)
      (have := isIso_unitHomEquivTop_symm_pullbackOne q; IsIso.epi_of_iso _)
      (descentDataHomOfInvariants_hom_hom_app_pullbackOne φ hq _ i)
  right_inv t := Subtype.ext (descentDataHomOfInvariants_hom_hom_app_pullbackOne φ hq t ())

/-- The morphism of descent data attached to an invariant section `t` has as components the
morphism `q^* 𝒪_T ≅ 𝒪_X ⟶ M` sending `1` to `t`. -/
theorem descentDataHomEquivInvariants_symm_apply_hom_hom (hq : IsPullback D.act pr₂ q q)
    (t : φ.invariants) (i : Unit) :
    (((descentDataHomEquivInvariants φ hq).symm t).hom i).hom =
      (Scheme.Modules.pullbackObjUnitIso q).hom ≫
        (M.unitHomEquivTop.symm (t : Γ(M, ⊤)) : Scheme.Modules.unit X.left ⟶ M) :=
  congrArg InducedCategory.Hom.hom (Pseudofunctor.DescentData.homMkOfIsPullback_hom _ _ _ i)

/-- The invariant section attached to a morphism of descent data from the structure sheaf is its
value on the free generator `q^* 1` of `q^* 𝒪_T`. -/
theorem coe_descentDataHomEquivInvariants_apply (hq : IsPullback D.act pr₂ q q)
    (f : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj (𝟙_ (QuasicoherentSheaf T)) ⟶
      φ.descentData hq) :
    (descentDataHomEquivInvariants φ hq f : Γ(M, ⊤)) =
      (f.hom ()).hom.app ⊤
        (q.pullbackSectionsLE (𝟙_ T.Modules) ⊤ ⊤ q.preimage_top.ge (1 : Γ(T, ⊤))) :=
  (rfl)

/-- The underlying equivalence of `sectionsAddEquivInvariants`. -/
private def sectionsEquivInvariants (hq : IsPullback D.act pr₂ q q)
    (hcov : Sieve.ofArrows _ (fun _ : Unit ↦ q) ∈ Scheme.fpqcTopology T) {E : QuasicoherentSheaf T}
    (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj E ≅ φ.descentData hq) :
    Γ(E.obj, ⊤) ≃ φ.invariants :=
  (Scheme.Modules.unitHomEquivTop (X := T) E.obj).symm.trans <|
    (ObjectProperty.fullyFaithfulι _).homEquiv.symm.trans <|
      (qcohPseudofunctor.fullyFaithfulToDescentData _ hcov).homEquiv.trans <|
        ((Iso.refl _).homCongr e).trans (descentDataHomEquivInvariants φ hq)

/-- `sectionsEquivInvariants` pulls a section back along `q` and applies `q^* E ≅ M`. -/
private theorem coe_sectionsEquivInvariants_apply (hq : IsPullback D.act pr₂ q q)
    (hcov : Sieve.ofArrows _ (fun _ : Unit ↦ q) ∈ Scheme.fpqcTopology T) {E : QuasicoherentSheaf T}
    (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj E ≅ φ.descentData hq)
    (s : Γ(E.obj, ⊤)) :
    (sectionsEquivInvariants φ hq hcov e s : Γ(M, ⊤)) =
      (qcohPullbackIsoOfToDescentDataIso e ()).hom.app ⊤
        (q.pullbackSectionsLE E.obj ⊤ ⊤ q.preimage_top.ge s) := by
  set τ : Scheme.Modules.unit T ⟶ E.obj := (Scheme.Modules.unitHomEquivTop (X := T) E.obj).symm s
  set g : 𝟙_ (QuasicoherentSheaf T) ⟶ E := (ObjectProperty.fullyFaithfulι _).homEquiv.symm τ
  have hg : g.hom = τ := by
    simp only [g]
    exact (ObjectProperty.fullyFaithfulι _).map_preimage (X := 𝟙_ (QuasicoherentSheaf T)) (Y := E) τ
  set H := (Iso.refl _).homCongr e
    ((qcohPseudofunctor.fullyFaithfulToDescentData _ hcov).homEquiv g)
  have hH : (H.hom ()).hom = (Scheme.Modules.pullback q).map τ ≫ (e.hom.hom ()).hom := by
    have : H = (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).map g ≫ e.hom := by
      simp only [H, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
      rfl
    rw [this, Pseudofunctor.DescentData.comp_hom]
    -- The composite in `QuasicoherentSheaf X` is that of the underlying modules, and the
    -- component of the canonical descent datum of `g` is the pullback of `g` along `q`.
    exact (ObjectProperty.FullSubcategory.comp_hom _ _ _).trans
      (congrArg (· ≫ _) ((qcohPseudofunctor_map_toFunctor_map_hom q.op.toLoc g).trans
        (congrArg _ hg)))
  change (descentDataHomEquivInvariants φ hq H : Γ(M, ⊤)) = _
  rw [coe_descentDataHomEquivInvariants_apply, qcohPullbackIsoOfToDescentDataIso_hom]
  refine (congrArg (fun k ↦ k.app ⊤ (pullbackOne q)) hH).trans ?_
  -- The goal mixes `X.Modules` with `SheafOfModules`, so `rw` misses the factors and the steps
  -- are chained with `Eq.trans`.
  refine (Scheme.Modules.Hom.comp_app_apply ((Scheme.Modules.pullback q).map τ)
    (e.hom.hom ()).hom (pullbackOne q)).trans (congrArg (fun y ↦ (e.hom.hom ()).hom.app ⊤ y)
      ((Scheme.Hom.pullbackSectionsLE_naturality q (𝟙_ T.Modules) ⊤ ⊤ q.preimage_top.ge τ
        (1 : Γ(T, ⊤))).trans (congrArg _ ?_)))
  -- The morphism `τ` of `s` sends `1` to `s` (`unitHomEquivTop_apply`).
  exact ((Scheme.Modules.unitHomEquivTop_apply (X := T) E.obj τ).symm).trans
    ((Scheme.Modules.unitHomEquivTop (X := T) E.obj).apply_symm_apply s)

/-- **Descent of sections.** Let `q : X ⟶ T` identify the action space `S' ×_S X` of `D` with the
kernel pair `X ×_T X` and generate an fpqc covering sieve, for instance the quotient map of an
effective descent datum along a surjective, flat and quasi-compact `p`. Let `E` be a
quasi-coherent sheaf on `T` descended from a compatible module datum `φ` on `M`: its canonical
descent datum along `q` is isomorphic to `φ.descentData hq`, through `e`. Then pulling back along
`q` and applying `q^* E ≅ M` (`qcohPullbackIsoOfToDescentDataIso`) is an additive equivalence from
the global sections of `E` onto the global sections of `M` invariant under `φ`
(`coe_sectionsAddEquivInvariants_apply`). -/
def sectionsAddEquivInvariants (hq : IsPullback D.act pr₂ q q)
    (hcov : Sieve.ofArrows _ (fun _ : Unit ↦ q) ∈ Scheme.fpqcTopology T) {E : QuasicoherentSheaf T}
    (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj E ≅ φ.descentData hq) :
    Γ(E.obj, ⊤) ≃+ φ.invariants where
  __ := sectionsEquivInvariants φ hq hcov e
  map_add' s s' := Subtype.ext <| by
    simp only [Equiv.toFun_as_coe, AddSubgroup.coe_add, coe_sectionsEquivInvariants_apply,
      map_add]
    -- The two sums are formed in `Γ(M, ⊤)` and in the equal sections of the sheaf carrying
    -- `φ.descentData hq`.
    rfl

/-- The invariant section descended from a global section `s` of `E` is the image of its pullback
`q^* s` under `q^* E ≅ M`. -/
theorem coe_sectionsAddEquivInvariants_apply (hq : IsPullback D.act pr₂ q q)
    (hcov : Sieve.ofArrows _ (fun _ : Unit ↦ q) ∈ Scheme.fpqcTopology T) {E : QuasicoherentSheaf T}
    (e : (qcohPseudofunctor.toDescentData (fun _ : Unit ↦ q)).obj E ≅ φ.descentData hq)
    (s : Γ(E.obj, ⊤)) :
    (sectionsAddEquivInvariants φ hq hcov e s : Γ(M, ⊤)) =
      (qcohPullbackIsoOfToDescentDataIso e ()).hom.app ⊤
        (q.pullbackSectionsLE E.obj ⊤ ⊤ q.preimage_top.ge s) :=
  coe_sectionsEquivInvariants_apply φ hq hcov e s

end TauCeti.DescentDatum.ModuleDatum
