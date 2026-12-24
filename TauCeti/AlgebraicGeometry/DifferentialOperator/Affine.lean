/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferentialOperator.Basic
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.AffineScheme.Cover
public import TauCeti.AlgebraicGeometry.AffineScheme.Opens
public import TauCeti.AlgebraicGeometry.Scheme.RestrictionAlgebra
public import TauCeti.RingTheory.Derivation.DifferentialOperator.Localization
import TauCeti.CategoryTheory.Thin

/-!
# Differential operators on quasi-affine opens

On a quasi-affine open, a differential operator of order at most `m` on the ring of sections extends
uniquely to an endomorphism of the restricted structure sheaf of order at most `m`. The extensions
on basic opens are obtained by localizing the operator. They determine the endomorphism because the
basic opens are cover-dense in the site of opens contained in the given one.

* `Scheme.Opens.differentialOperatorsEquiv` identifies each stage of the order filtration with
  algebraic differential operators on the coordinate ring.
* `Scheme.Opens.differentialOperatorsSubringEquiv` identifies the rings of differential operators.
  Compactness of the quasi-affine open implies that locally finite order is bounded order.
* `Scheme.isIso_toPresheafOfDifferentialOperators_Spec` identifies the differential operators
  on the base scheme with its structure sheaf.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

attribute [local instance] algebraOfOver

variable {X : Scheme.{u}} {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
  {U : X.Opens} {m : ℕ}

local instance (g : Γ(X, U)) : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
  isScalarTower_restrictionAlgebra (X.basicOpen_le g)

local instance (U : X.Opens)
    [CompactSpace U.toScheme] [QuasiSeparatedSpace U.toScheme] (g : Γ(X, U)) :
    IsLocalization.Away g Γ(X, X.basicOpen g) :=
  isLocalization_basicOpen_of_qcqs
    (isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace U.toScheme)))
    ((isQuasiSeparated_iff_quasiSeparatedSpace _ U.isOpen).mpr
      (inferInstanceAs (QuasiSeparatedSpace U.toScheme))) g

/-- The extension to a basic open of a differential operator on a qcqs open. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Opens.extendDifferentialOperatorToBasicOpen
    (U : X.Opens) [CompactSpace U.toScheme] [QuasiSeparatedSpace U.toScheme] (g : Γ(X, U))
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    TauCeti.differentialOperators k Γ(X, X.basicOpen g) Γ(X, X.basicOpen g)
      Γ(X, X.basicOpen g) m :=
  TauCeti.differentialOperators.extendOfIsLocalization (.powers g) _
    (Algebra.linearMap Γ(X, U) Γ(X, X.basicOpen g))
    ⟨(Algebra.linearMap Γ(X, U) Γ(X, X.basicOpen g)).restrictScalars k ∘ₗ D.val,
      LinearMap.restrictScalars_comp_mem_differentialOperators _ D.property⟩

@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Opens.extendDifferentialOperatorToBasicOpen_apply_restrict
    (U : X.Opens) [CompactSpace U.toScheme] [QuasiSeparatedSpace U.toScheme] (g : Γ(X, U))
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) (s : Γ(X, U)) :
    (U.extendDifferentialOperatorToBasicOpen g D).val
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op s) =
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op (D.val s) := by
  -- restriction to the basic open is the algebra map, along which the operator was extended
  have hr (x : Γ(X, U)) : X.presheaf.map (homOfLE (X.basicOpen_le g)).op x =
      Algebra.linearMap Γ(X, U) Γ(X, X.basicOpen g) x := by
    rw [Algebra.linearMap_apply, algebraMap_section_basicOpen]
  rw [hr, hr, Scheme.Opens.extendDifferentialOperatorToBasicOpen,
    TauCeti.differentialOperators.extendOfIsLocalization_apply, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply]

/-- Localization extensions commute with restriction between basic opens of the same qcqs
open. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.extendDifferentialOperatorToBasicOpen_naturality
    (U : X.Opens) [CompactSpace U.toScheme] [QuasiSeparatedSpace U.toScheme] (g h : Γ(X, U))
    (j : X.basicOpen h ⟶ X.basicOpen g)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m)
    (s : Γ(X, X.basicOpen g)) :
    X.presheaf.map j.op ((U.extendDifferentialOperatorToBasicOpen g D).val s) =
      (U.extendDifferentialOperatorToBasicOpen h D).val (X.presheaf.map j.op s) := by
  let := Scheme.restrictionAlgebra j.le
  have : IsScalarTower k Γ(X, X.basicOpen g) Γ(X, X.basicOpen h) :=
    isScalarTower_restrictionAlgebra j.le
  let r := (Algebra.linearMap Γ(X, X.basicOpen g) Γ(X, X.basicOpen h)).restrictScalars k
  have ej : j = homOfLE j.le := Subsingleton.elim _ _
  have h₁ : r ∘ₗ (U.extendDifferentialOperatorToBasicOpen g D).val ∈
      TauCeti.differentialOperators k Γ(X, X.basicOpen g) Γ(X, X.basicOpen g)
        Γ(X, X.basicOpen h) m :=
    (Algebra.linearMap Γ(X, X.basicOpen g)
      Γ(X, X.basicOpen h)).restrictScalars_comp_mem_differentialOperators
        (U.extendDifferentialOperatorToBasicOpen g D).property
  have h₂ : (U.extendDifferentialOperatorToBasicOpen h D).val ∘ₗ r ∈
      TauCeti.differentialOperators k Γ(X, X.basicOpen g) Γ(X, X.basicOpen g)
        Γ(X, X.basicOpen h) m :=
    TauCeti.comp_restrictScalars_mem_differentialOperators
      (U.extendDifferentialOperatorToBasicOpen h D).property
      (Algebra.linearMap Γ(X, X.basicOpen g) Γ(X, X.basicOpen h))
  have e := TauCeti.differentialOperators.eq_of_isLocalizedModule (.powers g)
    (Algebra.linearMap Γ(X, U) Γ(X, X.basicOpen g)) h₁ h₂ (fun x ↦ by
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply,
        Scheme.Opens.extendDifferentialOperatorToBasicOpen_apply_restrict, r,
        LinearMap.restrictScalars_apply, algebraMap_restrictionAlgebra, ← ej]
      have e (x : Γ(X, U)) : X.presheaf.map j.op
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op x) =
          X.presheaf.map (homOfLE (X.basicOpen_le h)).op x :=
        X.presheaf.map_map_apply _ _ _ x
      rw [e, e, Scheme.Opens.extendDifferentialOperatorToBasicOpen_apply_restrict])
  simpa only [LinearMap.comp_apply, r, LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
    algebraMap_restrictionAlgebra, ← ej] using LinearMap.congr_fun e s

/-- The extensions to the basic opens of `U`, as a morphism of presheaves on these basic opens. -/
private noncomputable def extendToBasicOpens (U : X.Opens) [CompactSpace U.toScheme]
    [QuasiSeparatedSpace U.toScheme]
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    (inducedFunctor fun g : Γ(X, U) ↦ Over.mk (homOfLE (X.basicOpen_le g))).op ⋙
        (Over.forget U).op ⋙
          (Modules.sectionsBasePresheafFunctor k).obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (inducedFunctor fun g : Γ(X, U) ↦ Over.mk (homOfLE (X.basicOpen_le g))).op ⋙
        (Over.forget U).op ⋙
          (Modules.sectionsBasePresheafFunctor k).obj (SheafOfModules.unit X.ringCatSheaf) where
  app g := ModuleCat.ofHom (X := Γ(X, X.basicOpen g.unop)) (Y := Γ(X, X.basicOpen g.unop))
    (U.extendDifferentialOperatorToBasicOpen g.unop D).val
  naturality g h j := by
    ext s
    exact (U.extendDifferentialOperatorToBasicOpen_naturality g.unop h.unop j.unop.hom.left D
      s).symm

variable (k) in
/-- The structure sheaf restricted to `U`, as a sheaf of `k`-modules. -/
private noncomputable abbrev structureSheafOver (U : X.Opens) :
    Sheaf ((Opens.grothendieckTopology X).over U) (ModuleCat.{u} k) :=
  Sheaf.over ⟨_, Modules.isSheaf_sectionsBasePresheafFunctor_obj k
    (SheafOfModules.unit X.ringCatSheaf)⟩ U

/-- Restricting an endomorphism of the structure sheaf on `U` to the basic opens of `U`, through
the equivalence `restrictHomEquivHom` for the cover-dense functor of basic opens, gives its
components `endApp` there. This holds by definition: the inverse of that equivalence is
whiskering, and `structureSheafOver k U` has the presheaf of which `StructureEnd` consists of
endomorphisms as its underlying presheaf. -/
private theorem restrictHomEquivHom_symm_app (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (D : X.StructureEnd k U) (g : Γ(X, U)) :
    (((Functor.IsCoverDense.restrictHomEquivHom (ℱ' := structureSheafOver k U)
      (G := inducedFunctor fun g : Γ(X, U) ↦ Over.mk (homOfLE (X.basicOpen_le g)))).symm
        D.asHom).app (op g)).hom = endApp D (Over.mk (homOfLE (X.basicOpen_le g))) :=
  (endApp_def D _).symm

/-- A differential operator on the sections of a quasi-affine open extends to an endomorphism of
its restricted structure sheaf. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Opens.extendDifferentialOperator
    (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) : X.StructureEnd k U :=
  End.of (Functor.IsCoverDense.restrictHomEquivHom (ℱ' := structureSheafOver k U)
    (extendToBasicOpens U D))

@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Opens.endApp_extendDifferentialOperator_basicOpen
    (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) (g : Γ(X, U)) :
    endApp (U.extendDifferentialOperator D) (Over.mk (homOfLE (X.basicOpen_le g))) =
      (U.extendDifferentialOperatorToBasicOpen g D).val :=
  (restrictHomEquivHom_symm_app U _ g).symm.trans (congrArg ModuleCat.Hom.hom
    (NatTrans.congr_app ((Functor.IsCoverDense.restrictHomEquivHom
      (ℱ' := structureSheafOver k U)).symm_apply_apply (extendToBasicOpens U D)) (op g)))

@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Opens.endApp_extendDifferentialOperator
    (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    endApp (U.extendDifferentialOperator D) (Over.mk (𝟙 U)) = D.val := by
  ext s
  refine U.eq_of_basicOpen_restrict_eq le_rfl fun g hg ↦ ?_
  let j : Over.mk (homOfLE (X.basicOpen_le g)) ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE hg)
  refine (endApp_naturality _ j s).trans ?_
  rw [Scheme.Opens.endApp_extendDifferentialOperator_basicOpen]
  exact U.extendDifferentialOperatorToBasicOpen_apply_restrict g D s

/-- Extension of an operator of order at most `m` preserves the bound on all subopens. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.extendDifferentialOperator_mem_differentialOperators
    (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    U.extendDifferentialOperator D ∈ (X.differentialOperators k m).obj (op U) := by
  apply mem_differentialOperators_iff.mpr
  intro V
  refine endApp_mem_differentialOperators_of_le_iSup _ V
    (fun g : {g : Γ(X, U) // X.basicOpen g ≤ V.left} ↦
      Over.mk (homOfLE (X.basicOpen_le g.val)))
    (fun g ↦ Over.homMk (homOfLE g.property)) (U.le_iSup_basicOpen V.hom.le) fun g ↦ ?_
  rw [Scheme.Opens.endApp_extendDifferentialOperator_basicOpen]
  exact (U.extendDifferentialOperatorToBasicOpen g.val D).property

/-- Bounded-order differential operators on a quasi-affine open are determined by their action on
its sections. Operators of differing order can be compared using a common bound. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.eq_of_mem_differentialOperators_of_endApp_eq
    (U : X.Opens) [U.toScheme.IsQuasiAffine] {D E : X.StructureEnd k U}
    (hD : D ∈ (X.differentialOperators k m).obj (op U))
    (hE : E ∈ (X.differentialOperators k m).obj (op U))
    (h : endApp D (Over.mk (𝟙 U)) = endApp E (Over.mk (𝟙 U))) : D = E := by
  have hb (g : Γ(X, U)) :
      endApp D (Over.mk (homOfLE (X.basicOpen_le g))) =
        endApp E (Over.mk (homOfLE (X.basicOpen_le g))) := by
    refine TauCeti.differentialOperators.eq_of_isLocalizedModule (.powers g)
      (Algebra.linearMap Γ(X, U) Γ(X, X.basicOpen g))
      (B := Γ(X, X.basicOpen g)) (N := Γ(X, X.basicOpen g))
      (mem_differentialOperators_iff.mp hD (Over.mk (homOfLE (X.basicOpen_le g))))
      (mem_differentialOperators_iff.mp hE (Over.mk (homOfLE (X.basicOpen_le g)))) fun s ↦ ?_
    let j : Over.mk (homOfLE (X.basicOpen_le g)) ⟶ Over.mk (𝟙 U) :=
      Over.homMk (homOfLE (X.basicOpen_le g))
    rw [Algebra.linearMap_apply, algebraMap_section_basicOpen]
    exact (endApp_naturality D j s).symm.trans
      ((congrArg (X.presheaf.map j.left.op) (LinearMap.congr_fun h s)).trans
        (endApp_naturality E j s))
  refine End.ext ((Functor.IsCoverDense.restrictHomEquivHom (ℱ' := structureSheafOver k U)
    (G := inducedFunctor fun g : Γ(X, U) ↦ Over.mk (homOfLE (X.basicOpen_le g)))).symm.injective
      (NatTrans.ext (funext fun g ↦ ModuleCat.hom_ext ?_)))
  exact (restrictHomEquivHom_symm_app U D g.unop).trans
    ((hb g.unop).trans (restrictHomEquivHom_symm_app U E g.unop).symm)

/-- On a quasi-affine open, evaluation on its ring of sections identifies the order filtration of
the sheaf of differential operators with the algebraic order filtration. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Opens.differentialOperatorsEquiv
    (U : X.Opens) [U.toScheme.IsQuasiAffine] (m : ℕ) :
    X.differentialOperatorsSubmodule k U m ≃ₗ[k]
      TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m :=
  { toFun D := ⟨endApp D.val (Over.mk (𝟙 U)),
      mem_differentialOperators_iff.mp (mem_differentialOperatorsSubmodule.mp D.property)
        (Over.mk (𝟙 U))⟩
    invFun D := ⟨U.extendDifferentialOperator D,
      mem_differentialOperatorsSubmodule.mpr
        (U.extendDifferentialOperator_mem_differentialOperators D)⟩
    left_inv D := Subtype.ext (U.eq_of_mem_differentialOperators_of_endApp_eq
      (U.extendDifferentialOperator_mem_differentialOperators _)
      (mem_differentialOperatorsSubmodule.mp D.property)
      (U.endApp_extendDifferentialOperator _))
    right_inv D := Subtype.ext (U.endApp_extendDifferentialOperator D)
    map_add' D E := Subtype.ext (endApp_add D.val E.val _)
    map_smul' c D := Subtype.ext (endApp_smul c D.val _) }

@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Opens.coe_differentialOperatorsEquiv_apply
    (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (D : X.differentialOperatorsSubmodule k U m) :
    (U.differentialOperatorsEquiv m D).val = endApp D.val (Over.mk (𝟙 U)) := (rfl)

@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Opens.coe_differentialOperatorsEquiv_symm_apply
    (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    ((U.differentialOperatorsEquiv m).symm D).val = U.extendDifferentialOperator D := (rfl)

/-- The quasi-affine comparison commutes with the inclusions in the order filtration. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.differentialOperatorsEquiv_inclusion
    (U : X.Opens) [U.toScheme.IsQuasiAffine] {n : ℕ} (h : m ≤ n)
    (D : X.differentialOperatorsSubmodule k U m) :
    U.differentialOperatorsEquiv n
        (Submodule.inclusion (differentialOperatorsSubmodule_mono h) D) =
      Submodule.inclusion (TauCeti.differentialOperators_mono h)
        (U.differentialOperatorsEquiv m D) :=
  Subtype.ext rfl

/-- The quasi-affine comparison sends multiplication to composition, with the composite of order
at most `m + n`. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.coe_differentialOperatorsEquiv_mul
    (U : X.Opens) [U.toScheme.IsQuasiAffine] {n : ℕ}
    (D : X.differentialOperatorsSubmodule k U m) (E : X.differentialOperatorsSubmodule k U n) :
    (U.differentialOperatorsEquiv (m + n) ⟨D.val * E.val,
      mem_differentialOperatorsSubmodule.mpr (mul_mem_differentialOperators
        (mem_differentialOperatorsSubmodule.mp D.property)
        (mem_differentialOperatorsSubmodule.mp E.property))⟩).val =
      (U.differentialOperatorsEquiv m D).val ∘ₗ (U.differentialOperatorsEquiv n E).val :=
  endApp_mul _ _ _

/-- The finite-order algebraic differential operators are the sections of the sheaf of rings
of differential operators over a quasi-affine open. -/
noncomputable def _root_.AlgebraicGeometry.Scheme.Opens.differentialOperatorsSubringEquiv
    (U : X.Opens) [U.toScheme.IsQuasiAffine] :
    X.differentialOperatorsSubring k U ≃+*
      TauCeti.differentialOperatorsSubring k Γ(X, U) Γ(X, U) := by
  have hc : IsCompact (U : Set X) :=
    isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace U.toScheme))
  let f : X.differentialOperatorsSubring k U →+*
      TauCeti.differentialOperatorsSubring k Γ(X, U) Γ(X, U) :=
    { toFun D := ⟨endApp D.val (Over.mk (𝟙 U)),
        hc.endApp_mem_differentialOperatorsSubring D⟩
      map_one' := Subtype.ext (endApp_one _)
      map_zero' := Subtype.ext (endApp_zero _)
      map_add' _ _ := Subtype.ext (endApp_add _ _ _)
      map_mul' _ _ := Subtype.ext (endApp_mul _ _ _) }
  refine RingEquiv.ofBijective f ⟨fun D E e ↦ ?_, fun D ↦ ?_⟩
  · obtain ⟨m, hm⟩ :=
      (hc.mem_differentialOperatorsSubring_iff_exists D.val).mp D.property
    obtain ⟨n, hn⟩ :=
      (hc.mem_differentialOperatorsSubring_iff_exists E.val).mp E.property
    exact Subtype.ext (U.eq_of_mem_differentialOperators_of_endApp_eq
      (differentialOperators_mono (le_max_left m n) _ hm)
      (differentialOperators_mono (le_max_right m n) _ hn) (congrArg Subtype.val e))
  · obtain ⟨m, hm⟩ := (TauCeti.mem_differentialOperatorsSubring _ _ _ _).mp D.property
    exact ⟨⟨U.extendDifferentialOperator ⟨D.val, hm⟩,
      mem_differentialOperatorsSubring_of_mem
        (U.extendDifferentialOperator_mem_differentialOperators _)⟩,
      Subtype.ext (U.endApp_extendDifferentialOperator _)⟩

@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Opens.coe_differentialOperatorsSubringEquiv_apply
    (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (D : X.differentialOperatorsSubring k U) :
    (U.differentialOperatorsSubringEquiv D).val = endApp D.val (Over.mk (𝟙 U)) := (rfl)

/-- The inverse quasi-affine comparison extends the operator on the coordinate ring using any
finite order bound. -/
theorem _root_.AlgebraicGeometry.Scheme.Opens.coe_differentialOperatorsSubringEquiv_symm_apply
    (U : X.Opens) [U.toScheme.IsQuasiAffine]
    (D : TauCeti.differentialOperatorsSubring k Γ(X, U) Γ(X, U))
    (hm : D.val ∈ TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    (U.differentialOperatorsSubringEquiv.symm D).val =
      U.extendDifferentialOperator ⟨D.val, hm⟩ := by
  let E : X.differentialOperatorsSubring k U := ⟨U.extendDifferentialOperator ⟨D.val, hm⟩,
    mem_differentialOperatorsSubring_of_mem
      (U.extendDifferentialOperator_mem_differentialOperators _)⟩
  have e : U.differentialOperatorsSubringEquiv.symm D = E :=
    U.differentialOperatorsSubringEquiv.symm_apply_eq.mpr
      (Subtype.ext (U.endApp_extendDifferentialOperator ⟨D.val, hm⟩).symm)
  exact congrArg Subtype.val e

/-! ### The base scheme -/

-- The following proof is adapted from Tau Ceti PR #45819.
/-- Every endomorphism of the structure sheaf of `Spec k`, over the base ring `k`, has order
zero. In particular this holds for every section of the sheaf of differential operators. -/
theorem Opens.mem_differentialOperators_zero_Spec (V : (Spec (.of k)).Opens)
    (D : (Spec (.of k)).StructureEnd k V) :
    D ∈ ((Spec (.of k)).differentialOperators k 0).obj (op V) := by
  let T := Spec (CommRingCat.of k)
  -- Since `k → Γ(T, ⊤)` is bijective, it is a localization at the trivial submonoid.
  have hb : Function.Bijective (algebraMap k Γ(T, ⊤)) := by
    rw [algebraMap_spec_eq (R := CommRingCat.of k)]
    have hi : algebraMap k (CommRingCat.of k) = RingHom.id k := Algebra.algebraMap_self
    rw [hi, RingHom.comp_id]
    exact bijective_algebraMap_Spec_top
  have : IsLocalization (⊥ : Submonoid k) Γ(T, ⊤) :=
    IsLocalization.of_le_isUnit_of_bijective (by simp [Algebra.algebraMapSubmonoid]) hb
  apply mem_differentialOperators_iff.mpr
  intro W
  refine endApp_mem_differentialOperators_of_le_iSup D W
    (fun g : {g : Γ(T, ⊤) // T.basicOpen g ≤ W.left} ↦
      Over.mk (homOfLE (g.property.trans W.hom.le)))
    (fun g ↦ Over.homMk (homOfLE g.property))
    ((⊤ : T.Opens).le_iSup_basicOpen le_top) fun g ↦ ?_
  -- Maps between modules over a localization are linear over it as soon as they are linear over
  -- the original ring. Applied to `k → Γ(T, ⊤)`, this makes the `k`-linear component of `D` on
  -- `D(g)` linear over `Γ(T, ⊤)`; applied to `Γ(T, ⊤) → Γ(T, D(g))`, it then makes it linear over
  -- `Γ(T, D(g))`, which is the condition for order zero.
  have := IsLocalization.linearMap_compatibleSMul (⊥ : Submonoid k) Γ(T, ⊤)
    Γ(T, T.basicOpen g.val) Γ(T, T.basicOpen g.val)
  have := IsLocalization.linearMap_compatibleSMul (.powers g.val) Γ(T, T.basicOpen g.val)
    Γ(T, T.basicOpen g.val) Γ(T, T.basicOpen g.val)
  let L : Γ(T, T.basicOpen g.val) →ₗ[k] Γ(T, T.basicOpen g.val) :=
    endApp D (Over.mk (homOfLE (g.property.trans W.hom.le)))
  exact TauCeti.mem_differentialOperators_zero_iff.mpr fun a x ↦
    ((L.restrictScalars Γ(T, ⊤)).restrictScalars Γ(T, T.basicOpen g.val)).map_smul a x

/-- On `Spec k` the canonical map from the structure sheaf to the sheaf of `k`-linear
differential operators is an isomorphism of presheaves of rings. -/
instance isIso_toPresheafOfDifferentialOperators_Spec :
    IsIso ((Spec (.of k)).toPresheafOfDifferentialOperators k) := by
  have (V : (Spec (.of k)).Opensᵒᵖ) :
      IsIso (((Spec (.of k)).toPresheafOfDifferentialOperators k).app V) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun f g e ↦ ?_, fun D ↦ ?_⟩
    · have e' := congrArg Subtype.val e
      rw [coe_toPresheafOfDifferentialOperators_app_apply,
        coe_toPresheafOfDifferentialOperators_app_apply] at e'
      exact (toStructureEnd_injective V.unop) e'
    · obtain ⟨f, hf⟩ := mem_differentialOperators_zero_iff.mp
        (V.unop.mem_differentialOperators_zero_Spec D.val)
      exact ⟨f, Subtype.ext ((coe_toPresheafOfDifferentialOperators_app_apply V f).trans hf)⟩
  exact NatIso.isIso_of_isIso_app _

end AlgebraicGeometry.Scheme
