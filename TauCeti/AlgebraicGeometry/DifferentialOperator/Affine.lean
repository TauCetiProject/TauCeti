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
public import TauCeti.RingTheory.Derivation.DifferentialOperator.Localization
public import TauCeti.RingTheory.Derivation.DifferentialOperator.FiniteOrder

/-!
# Differential operators on affine opens

On an affine open, a differential operator of bounded order on the ring of sections extends
uniquely to the restricted structure sheaf. The extensions on basic opens are obtained by
localizing the operator, and their values on smaller opens glue by the sheaf condition.

* `IsAffineOpen.differentialOperatorsEquiv` identifies each stage of the order filtration with
  algebraic differential operators on the coordinate ring.
* `IsAffineOpen.differentialOperatorsSubringEquiv` identifies the rings of differential operators.
  Compactness of the affine open implies that locally finite order is bounded order.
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
  {U V : X.Opens} {m : ℕ}

private noncomputable abbrev resLinear (i : V ⟶ U) : Γ(X, U) →ₗ[k] Γ(X, V) :=
  (((Modules.sectionsBasePresheafFunctor k).obj (SheafOfModules.unit X.ringCatSheaf)).map i.op).hom

@[simp] private theorem resLinear_apply (i : V ⟶ U) (x : Γ(X, U)) :
    resLinear (k := k) i x = X.presheaf.map i.op x := (rfl)

/-- The extension to a basic open of a differential operator on an affine open. -/
noncomputable def _root_.AlgebraicGeometry.IsAffineOpen.extendDifferentialOperatorToBasicOpen
    (hU : IsAffineOpen U) (g : Γ(X, U))
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    TauCeti.differentialOperators k Γ(X, X.basicOpen g) Γ(X, X.basicOpen g)
      Γ(X, X.basicOpen g) m := by
  let := hU.isLocalization_basicOpen g
  let : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    .of_algebraMap_eq fun c ↦ (presheaf_map_algebraMap _ c).symm
  exact TauCeti.differentialOperators.extendOfIsLocalization (.powers g) _
    (Algebra.linearMap Γ(X, U) Γ(X, X.basicOpen g))
    ⟨resLinear (homOfLE (X.basicOpen_le g)) ∘ₗ D.val, by
      simpa only [LinearMap.comp_id] using
        TauCeti.comp_comp_mem_differentialOperators (ρ := LinearMap.id)
          (σ := resLinear (homOfLE (X.basicOpen_le g)))
          (fun a ↦ ⟨a, fun _ ↦ rfl, fun y ↦ by
            simp [Algebra.smul_def, algebraMap_section_basicOpen]⟩) D.property⟩

@[simp]
theorem _root_.AlgebraicGeometry.IsAffineOpen.extendDifferentialOperatorToBasicOpen_apply_restrict
    (hU : IsAffineOpen U) (g : Γ(X, U))
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) (s : Γ(X, U)) :
    (hU.extendDifferentialOperatorToBasicOpen g D).val
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op s) =
      X.presheaf.map (homOfLE (X.basicOpen_le g)).op (D.val s) := by
  let := hU.isLocalization_basicOpen g
  let : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    .of_algebraMap_eq fun c ↦ (presheaf_map_algebraMap _ c).symm
  unfold IsAffineOpen.extendDifferentialOperatorToBasicOpen
  exact TauCeti.differentialOperators.extendOfIsLocalization_apply _ _ _

/-- Localization extensions commute with restriction between basic opens of the same affine
open. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.extendDifferentialOperatorToBasicOpen_naturality
    (hU : IsAffineOpen U) (g h : Γ(X, U))
    (j : X.basicOpen h ⟶ X.basicOpen g)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m)
    (s : Γ(X, X.basicOpen g)) :
    X.presheaf.map j.op ((hU.extendDifferentialOperatorToBasicOpen g D).val s) =
      (hU.extendDifferentialOperatorToBasicOpen h D).val (X.presheaf.map j.op s) := by
  let := hU.isLocalization_basicOpen g
  let : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
    .of_algebraMap_eq fun c ↦ (presheaf_map_algebraMap _ c).symm
  let := Scheme.restrictionAlgebra j.le
  have : IsScalarTower k Γ(X, X.basicOpen g) Γ(X, X.basicOpen h) :=
    .of_algebraMap_eq fun c ↦ (presheaf_map_algebraMap j c).symm
  let r := resLinear (k := k) j
  have hr : ∀ (a b : Γ(X, X.basicOpen g)), r (a * b) = a • r b := by
    intro a b
    have ej : j = homOfLE j.le := Subsingleton.elim _ _
    simp [r, Algebra.smul_def, algebraMap_restrictionAlgebra, ← ej]
  have h₁ : r ∘ₗ (hU.extendDifferentialOperatorToBasicOpen g D).val ∈
      TauCeti.differentialOperators k Γ(X, X.basicOpen g) Γ(X, X.basicOpen g)
        Γ(X, X.basicOpen h) m :=
    by simpa only [LinearMap.comp_id] using
      TauCeti.comp_comp_mem_differentialOperators (ρ := LinearMap.id) (σ := r)
        (fun a ↦ ⟨a, fun _ ↦ rfl, hr a⟩) (hU.extendDifferentialOperatorToBasicOpen g D).property
  have h₂ : (hU.extendDifferentialOperatorToBasicOpen h D).val ∘ₗ r ∈
      TauCeti.differentialOperators k Γ(X, X.basicOpen g) Γ(X, X.basicOpen g)
        Γ(X, X.basicOpen h) m :=
    by simpa only [LinearMap.id_comp] using
      TauCeti.comp_comp_mem_differentialOperators (ρ := r) (σ := LinearMap.id)
        (fun a ↦ ⟨algebraMap Γ(X, X.basicOpen g) Γ(X, X.basicOpen h) a, fun b ↦ hr a b,
          fun y ↦ algebraMap_smul Γ(X, X.basicOpen h) a y⟩)
        (hU.extendDifferentialOperatorToBasicOpen h D).property
  have e := TauCeti.differentialOperators.eq_of_isLocalizedModule (.powers g)
    (Algebra.linearMap Γ(X, U) Γ(X, X.basicOpen g)) h₁ h₂ (fun x ↦ by
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, algebraMap_section_basicOpen,
        IsAffineOpen.extendDifferentialOperatorToBasicOpen_apply_restrict, r, resLinear_apply]
      have e (x : Γ(X, U)) : X.presheaf.map j.op
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op x) =
          X.presheaf.map (homOfLE (X.basicOpen_le h)).op x := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        rfl
      rw [e, e, IsAffineOpen.extendDifferentialOperatorToBasicOpen_apply_restrict])
  exact LinearMap.congr_fun e s

/-- The local values of the extensions on basic opens contained in `V` determine a unique
section of the structure sheaf over `V`. -/
private theorem existsUnique_extendToOpen (hU : IsAffineOpen U) (hVU : V ≤ U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) (s : Γ(X, V)) :
    ∃! t : Γ(X, V), ∀ (g : Γ(X, U)) (hg : X.basicOpen g ≤ V),
      X.presheaf.map (homOfLE hg).op t =
        (hU.extendDifferentialOperatorToBasicOpen g D).val (X.presheaf.map (homOfLE hg).op s) := by
  let I := {g : Γ(X, U) // X.basicOpen g ≤ V}
  let W (g : I) := X.basicOpen g.val
  let v (g : I) := (hU.extendDifferentialOperatorToBasicOpen g.val D).val
    (X.presheaf.map (homOfLE g.property).op s)
  have he : ∀ i j : I, X.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (v i) =
      X.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (v j) := by
    intro i j
    have e : X.basicOpen (i.val * j.val) = W i ⊓ W j := X.basicOpen_mul _ _
    -- Test equality after transporting the intersection to the basic open of the product.
    apply (ConcreteCategory.bijective_of_isIso (X.presheaf.map (eqToHom e).op)).1
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    have h₁ : X.basicOpen (i.val * j.val) ≤ X.basicOpen i.val := e.le.trans inf_le_left
    have h₂ : X.basicOpen (i.val * j.val) ≤ X.basicOpen j.val := e.le.trans inf_le_right
    -- Inclusions of opens are unique, so the compositions are the indicated restriction maps.
    rw [Subsingleton.elim (eqToHom e ≫ homOfLE inf_le_left) (homOfLE h₁),
      Subsingleton.elim (eqToHom e ≫ homOfLE inf_le_right) (homOfLE h₂)]
    dsimp only [v]
    rw [hU.extendDifferentialOperatorToBasicOpen_naturality i.val (i.val * j.val) (homOfLE h₁),
      hU.extendDifferentialOperatorToBasicOpen_naturality j.val (i.val * j.val) (homOfLE h₂),
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    rfl
  obtain ⟨t, ht, _⟩ := X.sheaf.existsUnique_gluing' W V (fun g ↦ homOfLE g.property)
    (hU.le_iSup_basicOpen hVU) v he
  exact ⟨t, fun g hg ↦ ht ⟨g, hg⟩, fun t' ht' ↦
    hU.eq_of_basicOpen_restrict_eq hVU fun g hg ↦ (ht' g hg).trans (ht ⟨g, hg⟩).symm⟩

private noncomputable def extendToOpenFun (hU : IsAffineOpen U) (hVU : V ≤ U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) (s : Γ(X, V)) : Γ(X, V) :=
  (existsUnique_extendToOpen hU hVU D s).exists.choose

private theorem extendToOpenFun_restrict (hU : IsAffineOpen U) (hVU : V ≤ U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) (s : Γ(X, V))
    (g : Γ(X, U)) (hg : X.basicOpen g ≤ V) :
    X.presheaf.map (homOfLE hg).op (extendToOpenFun hU hVU D s) =
      (hU.extendDifferentialOperatorToBasicOpen g D).val (X.presheaf.map (homOfLE hg).op s) :=
  (existsUnique_extendToOpen hU hVU D s).exists.choose_spec g hg

private noncomputable def extendToOpenLinear (hU : IsAffineOpen U) (hVU : V ≤ U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    Γ(X, V) →ₗ[k] Γ(X, V) where
  toFun := extendToOpenFun hU hVU D
  map_add' s t := hU.eq_of_basicOpen_restrict_eq hVU fun g hg ↦ by
    simp [extendToOpenFun_restrict]
  map_smul' c s := hU.eq_of_basicOpen_restrict_eq hVU fun g hg ↦ by
    have hr (x : Γ(X, V)) :
        X.presheaf.map (homOfLE hg).op (c • x) = c • X.presheaf.map (homOfLE hg).op x :=
      (resLinear (homOfLE hg)).map_smul c x
    rw [RingHom.id_apply, hr, extendToOpenFun_restrict, extendToOpenFun_restrict, hr, map_smul]

private theorem extendToOpenLinear_restrict (hU : IsAffineOpen U) (hVU : V ≤ U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) (s : Γ(X, V))
    (g : Γ(X, U)) (hg : X.basicOpen g ≤ V) :
    X.presheaf.map (homOfLE hg).op (extendToOpenLinear hU hVU D s) =
      (hU.extendDifferentialOperatorToBasicOpen g D).val (X.presheaf.map (homOfLE hg).op s) :=
  extendToOpenFun_restrict hU hVU D s g hg

private theorem extendToOpenLinear_naturality (hU : IsAffineOpen U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m)
    {V W : Over U} (j : W ⟶ V) (s : Γ(X, V.left)) :
    X.presheaf.map j.left.op (extendToOpenLinear hU V.hom.le D s) =
      extendToOpenLinear hU W.hom.le D (X.presheaf.map j.left.op s) := by
  apply hU.eq_of_basicOpen_restrict_eq W.hom.le
  intro g hg
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  rw [Subsingleton.elim (homOfLE hg ≫ j.left) (homOfLE (hg.trans j.left.le))]
  simp only [extendToOpenLinear_restrict, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp]
  rfl

/-- A differential operator on the sections of an affine open extends to an endomorphism of
its restricted structure sheaf. -/
noncomputable def _root_.AlgebraicGeometry.IsAffineOpen.extendDifferentialOperator
    (hU : IsAffineOpen U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) : X.StructureEnd k U :=
  StructureEnd.ofApp (fun W ↦ extendToOpenLinear hU W.hom.le D) (extendToOpenLinear_naturality hU D)

@[simp]
theorem _root_.AlgebraicGeometry.IsAffineOpen.endApp_extendDifferentialOperator_basicOpen
    (hU : IsAffineOpen U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) (g : Γ(X, U)) :
    endApp (hU.extendDifferentialOperator D) (Over.mk (homOfLE (X.basicOpen_le g))) =
      (hU.extendDifferentialOperatorToBasicOpen g D).val := by
  rw [IsAffineOpen.extendDifferentialOperator, endApp_ofApp _ (extendToOpenLinear_naturality hU D)]
  ext s
  simpa using extendToOpenLinear_restrict hU (X.basicOpen_le g) D s g le_rfl

@[simp]
theorem _root_.AlgebraicGeometry.IsAffineOpen.endApp_extendDifferentialOperator
    (hU : IsAffineOpen U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    endApp (hU.extendDifferentialOperator D) (Over.mk (𝟙 U)) = D.val := by
  rw [IsAffineOpen.extendDifferentialOperator, endApp_ofApp _ (extendToOpenLinear_naturality hU D)]
  ext s
  apply hU.eq_of_basicOpen_restrict_eq le_rfl
  intro g hg
  rw [extendToOpenLinear_restrict,
    IsAffineOpen.extendDifferentialOperatorToBasicOpen_apply_restrict]

/-- Extension of an affine operator of order at most `m` preserves the bound on all subopens. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.extendDifferentialOperator_mem_differentialOperators
    (hU : IsAffineOpen U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    hU.extendDifferentialOperator D ∈ (X.differentialOperators k m).obj (op U) := by
  apply mem_differentialOperators_iff.mpr
  intro V
  refine endApp_mem_differentialOperators_of_le_iSup _ V
    (fun g : {g : Γ(X, U) // X.basicOpen g ≤ V.left} ↦ Over.mk (homOfLE (X.basicOpen_le g.val)))
    (fun g ↦ Over.homMk (homOfLE g.property)) (hU.le_iSup_basicOpen V.hom.le) fun g ↦ ?_
  rw [IsAffineOpen.endApp_extendDifferentialOperator_basicOpen]
  exact (hU.extendDifferentialOperatorToBasicOpen g.val D).property

/-- Bounded-order differential operators on an affine open are determined by their action on
its sections. Operators of differing order can be compared using a common bound. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.structureEnd_ext
    (hU : IsAffineOpen U) {D E : X.StructureEnd k U}
    (hD : D ∈ (X.differentialOperators k m).obj (op U))
    (hE : E ∈ (X.differentialOperators k m).obj (op U))
    (h : endApp D (Over.mk (𝟙 U)) = endApp E (Over.mk (𝟙 U))) : D = E := by
  have hb (g : Γ(X, U)) :
      endApp D (Over.mk (homOfLE (X.basicOpen_le g))) =
        endApp E (Over.mk (homOfLE (X.basicOpen_le g))) := by
    let := hU.isLocalization_basicOpen g
    let : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen g) :=
      .of_algebraMap_eq fun c ↦ (presheaf_map_algebraMap _ c).symm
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
  ext V s
  refine hU.eq_of_basicOpen_restrict_eq V.hom.le fun g hg ↦ ?_
  let j : Over.mk (homOfLE (X.basicOpen_le g)) ⟶ V := Over.homMk (homOfLE hg)
  exact (endApp_naturality D j s).trans
    ((LinearMap.congr_fun (hb g) (X.presheaf.map j.left.op s)).trans (endApp_naturality E j s).symm)

/-- On an affine open, evaluation on its ring of sections identifies the order filtration of
the sheaf of differential operators with the algebraic order filtration. -/
noncomputable def _root_.AlgebraicGeometry.IsAffineOpen.differentialOperatorsEquiv
    (hU : IsAffineOpen U) (m : ℕ) :
    X.differentialOperatorsSubmodule k U m ≃ₗ[k]
      TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m :=
  { toFun D := ⟨endApp D.val (Over.mk (𝟙 U)),
      mem_differentialOperators_iff.mp (mem_differentialOperatorsSubmodule.mp D.property)
        (Over.mk (𝟙 U))⟩
    invFun D := ⟨hU.extendDifferentialOperator D,
      mem_differentialOperatorsSubmodule.mpr
        (hU.extendDifferentialOperator_mem_differentialOperators D)⟩
    left_inv D := Subtype.ext (hU.structureEnd_ext
      (hU.extendDifferentialOperator_mem_differentialOperators _)
      (mem_differentialOperatorsSubmodule.mp D.property)
      (hU.endApp_extendDifferentialOperator _))
    right_inv D := Subtype.ext (hU.endApp_extendDifferentialOperator D)
    map_add' D E := Subtype.ext (endApp_add D.val E.val _)
    map_smul' c D := Subtype.ext (endApp_smul c D.val _) }

@[simp]
theorem _root_.AlgebraicGeometry.IsAffineOpen.coe_differentialOperatorsEquiv_apply
    (hU : IsAffineOpen U)
    (D : X.differentialOperatorsSubmodule k U m) :
    (hU.differentialOperatorsEquiv m D).val = endApp D.val (Over.mk (𝟙 U)) := (rfl)

@[simp]
theorem _root_.AlgebraicGeometry.IsAffineOpen.coe_differentialOperatorsEquiv_symm_apply
    (hU : IsAffineOpen U)
    (D : TauCeti.differentialOperators k Γ(X, U) Γ(X, U) Γ(X, U) m) :
    ((hU.differentialOperatorsEquiv m).symm D).val = hU.extendDifferentialOperator D := (rfl)

/-- Compactness gives a uniform order bound for a locally finite-order operator. -/
theorem mem_differentialOperatorsSubring_iff_exists_of_isCompact (hU : IsCompact (U : Set X))
    (D : X.StructureEnd k U) : D ∈ X.differentialOperatorsSubring k U ↔
      ∃ m, D ∈ (X.differentialOperators k m).obj (op U) := by
  refine ⟨fun hD ↦ ?_, fun ⟨m, hm⟩ ↦ mem_differentialOperatorsSubring_of_mem hm⟩
  classical
  choose W hW n hx hn using fun x : U ↦ (mem_differentialOperatorsSubring_iff.mp hD) x x.property
  obtain ⟨s, hs⟩ := hU.elim_finite_subcover (fun x ↦ (W x : Set X)) (fun x ↦ (W x).isOpen)
    (fun x hx' ↦ Set.mem_iUnion.mpr ⟨⟨x, hx'⟩, hx ⟨x, hx'⟩⟩)
  refine ⟨s.sup n, ?_⟩
  apply mem_differentialOperators_iff.mpr
  intro V
  refine endApp_mem_differentialOperators_of_le_iSup D V
    (fun i : s ↦ (Over.map (homOfLE (hW i.val))).obj
      (Over.mk (homOfLE (inf_le_right : V.left ⊓ W i.val ≤ W i.val))))
    (fun i ↦ Over.homMk (homOfLE inf_le_left)) (fun x hxV ↦ ?_) fun i ↦ ?_
  · obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (hs (V.hom.le hxV))
    exact Opens.mem_iSup.mpr ⟨⟨j, hj⟩, hxV, hxj⟩
  · have hi := differentialOperators_mono (Finset.le_sup (f := n) i.property) _ (hn i.val)
    rw [← endApp_restrictEnd]
    exact mem_differentialOperators_iff.mp hi
      (Over.mk (homOfLE (inf_le_right : V.left ⊓ W i.val ≤ W i.val)))

/-- The affine comparison commutes with the inclusions in the order filtration. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.differentialOperatorsEquiv_inclusion
    (hU : IsAffineOpen U) {n : ℕ} (h : m ≤ n)
    (D : X.differentialOperatorsSubmodule k U m) :
    hU.differentialOperatorsEquiv n
        (Submodule.inclusion (differentialOperatorsSubmodule_mono h) D) =
      Submodule.inclusion (TauCeti.differentialOperators_mono h)
        (hU.differentialOperatorsEquiv m D) :=
  Subtype.ext rfl

/-- The affine comparison sends multiplication to composition, with orders adding. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.coe_differentialOperatorsEquiv_mul
    (hU : IsAffineOpen U) {n : ℕ}
    (D : X.differentialOperatorsSubmodule k U m) (E : X.differentialOperatorsSubmodule k U n) :
    (hU.differentialOperatorsEquiv (m + n) ⟨D.val * E.val,
      mem_differentialOperatorsSubmodule.mpr (mul_mem_differentialOperators
        (mem_differentialOperatorsSubmodule.mp D.property)
        (mem_differentialOperatorsSubmodule.mp E.property))⟩).val =
      (hU.differentialOperatorsEquiv m D).val ∘ₗ (hU.differentialOperatorsEquiv n E).val :=
  endApp_mul _ _ _

/-- On a compact open, the component of a section of the sheaf of differential operators on that
open is an algebraic differential operator of finite order. -/
theorem endApp_mem_differentialOperatorsSubring (hU : IsCompact (U : Set X))
    (D : X.differentialOperatorsSubring k U) :
    endApp D.val (Over.mk (𝟙 U)) ∈ TauCeti.differentialOperatorsSubring k Γ(X, U) Γ(X, U) := by
  obtain ⟨m, hm⟩ :=
    (mem_differentialOperatorsSubring_iff_exists_of_isCompact hU D.val).mp D.property
  exact (TauCeti.mem_differentialOperatorsSubring _ _ _ _).mpr
    ⟨m, mem_differentialOperators_iff.mp hm (Over.mk (𝟙 U))⟩

/-- The finite-order algebraic differential operators are the sections of the sheaf of rings
of differential operators over an affine open. -/
noncomputable def _root_.AlgebraicGeometry.IsAffineOpen.differentialOperatorsSubringEquiv
    (hU : IsAffineOpen U) :
    X.differentialOperatorsSubring k U ≃+*
      TauCeti.differentialOperatorsSubring k Γ(X, U) Γ(X, U) := by
  let f : X.differentialOperatorsSubring k U →+*
      TauCeti.differentialOperatorsSubring k Γ(X, U) Γ(X, U) :=
    { toFun D := ⟨endApp D.val (Over.mk (𝟙 U)),
        endApp_mem_differentialOperatorsSubring hU.isCompact D⟩
      map_one' := Subtype.ext (endApp_one _)
      map_zero' := Subtype.ext (endApp_zero _)
      map_add' _ _ := Subtype.ext (endApp_add _ _ _)
      map_mul' _ _ := Subtype.ext (endApp_mul _ _ _) }
  refine RingEquiv.ofBijective f ⟨fun D E e ↦ ?_, fun D ↦ ?_⟩
  · obtain ⟨m, hm⟩ :=
      (mem_differentialOperatorsSubring_iff_exists_of_isCompact hU.isCompact D.val).mp D.property
    obtain ⟨n, hn⟩ :=
      (mem_differentialOperatorsSubring_iff_exists_of_isCompact hU.isCompact E.val).mp E.property
    exact Subtype.ext (hU.structureEnd_ext
      (differentialOperators_mono (le_max_left m n) _ hm)
      (differentialOperators_mono (le_max_right m n) _ hn) (congrArg Subtype.val e))
  · obtain ⟨m, hm⟩ := (TauCeti.mem_differentialOperatorsSubring _ _ _ _).mp D.property
    exact ⟨⟨hU.extendDifferentialOperator ⟨D.val, hm⟩,
      mem_differentialOperatorsSubring_of_mem
        (hU.extendDifferentialOperator_mem_differentialOperators _)⟩,
      Subtype.ext (hU.endApp_extendDifferentialOperator _)⟩

@[simp]
theorem _root_.AlgebraicGeometry.IsAffineOpen.coe_differentialOperatorsSubringEquiv_apply
    (hU : IsAffineOpen U)
    (D : X.differentialOperatorsSubring k U) :
    (hU.differentialOperatorsSubringEquiv D).val = endApp D.val (Over.mk (𝟙 U)) := (rfl)

/-! ### The base scheme -/

/-- Every endomorphism of the structure sheaf of `Spec k`, over the base ring `k`, has order
zero. In particular this holds for every section of the sheaf of differential operators.
Adapted from the proof of Tau Ceti PR #45819 (closed unmerged). -/
theorem mem_differentialOperators_zero_Spec (V : (Spec (.of k)).Opens)
    (D : (Spec (.of k)).StructureEnd k V) :
    D ∈ ((Spec (.of k)).differentialOperators k 0).obj (op V) := by
  let : IsLocalization (⊥ : Submonoid k) k := IsLocalization.self bot_le
  have hb : Function.Bijective (algebraMap k Γ(Spec (.of k), ⊤)) := by
    rw [algebraMap_spec_eq (R := CommRingCat.of k)]
    exact (bijective_algebraMap_Spec_top (R := CommRingCat.of k)).comp Function.bijective_id
  let : IsLocalization (⊥ : Submonoid k) Γ(Spec (.of k), ⊤) :=
    IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofBijective (Algebra.ofId k Γ(Spec (.of k), ⊤)) hb)
  apply mem_differentialOperators_iff.mpr
  intro W
  let T := Spec (CommRingCat.of k)
  refine endApp_mem_differentialOperators_of_le_iSup D W
    (fun g : {g : Γ(T, ⊤) // T.basicOpen g ≤ W.left} ↦
      Over.mk (homOfLE (g.property.trans W.hom.le)))
    (fun g ↦ Over.homMk (homOfLE g.property))
    ((isAffineOpen_top T).le_iSup_basicOpen le_top) fun g ↦ ?_
  have : IsScalarTower k Γ(T, ⊤) Γ(T, T.basicOpen g.val) :=
    .of_algebraMap_eq fun c ↦ (presheaf_map_algebraMap _ c).symm
  have := IsLocalization.linearMap_compatibleSMul (⊥ : Submonoid k) Γ(T, ⊤)
    Γ(T, T.basicOpen g.val) Γ(T, T.basicOpen g.val)
  have := IsLocalization.linearMap_compatibleSMul (.powers g.val) Γ(T, T.basicOpen g.val)
    Γ(T, T.basicOpen g.val) Γ(T, T.basicOpen g.val)
  let L : Γ(T, T.basicOpen g.val) →ₗ[k] Γ(T, T.basicOpen g.val) :=
    endApp D (Over.mk (homOfLE (g.property.trans W.hom.le)))
  have hL : L ∈ TauCeti.differentialOperators k Γ(T, T.basicOpen g.val) Γ(T, T.basicOpen g.val)
      Γ(T, T.basicOpen g.val) 0 :=
    TauCeti.mem_differentialOperators_zero_iff.mpr fun a x ↦
      ((L.restrictScalars Γ(T, ⊤)).restrictScalars Γ(T, T.basicOpen g.val)).map_smul a x
  exact hL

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
        (mem_differentialOperators_zero_Spec V.unop D.val)
      exact ⟨f, Subtype.ext ((coe_toPresheafOfDifferentialOperators_app_apply V f).trans hf)⟩
  exact NatIso.isIso_of_isIso_app _

end AlgebraicGeometry.Scheme
