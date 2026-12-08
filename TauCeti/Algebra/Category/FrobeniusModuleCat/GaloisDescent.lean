/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Span
import TauCeti.RepresentationTheory.Invariants

/-!
# Galois descent of difference modules

A semilinear action of a finite Galois group that commutes with the difference operator
preserves an invertible operator on the invariant vectors. The canonical scalar-extension
isomorphism for vector spaces is then horizontal. Equivariant horizontal maps restrict to the
fixed vectors, and every horizontal map between descended modules extends uniquely to an
equivariant map. The descended module has the same cardinal rank over its coefficient field.

This is the finite descent step in van der Put and Reversat, *Galois theory of q-difference
equations*, Proposition 1.9. The scalar-extension comparison uses
`TauCeti.GaloisDescent.liftBaseChange_invariants_bijective_of_isGaloisGroup`. The proof that
extended maps are equivariant uses `TauCeti.GaloisDescent.span_invariants_eq_top`.
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] in
/-- The original coefficient action on the carrier of a restricted module. -/
local instance (V : ModuleCat L) :
    Module L ((ModuleCat.restrictScalars (algebraMap K L)).obj V) := V.isModule

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] in
local instance (V : ModuleCat L) :
    IsScalarTower K L ((ModuleCat.restrictScalars (algebraMap K L)).obj V) :=
  IsScalarTower.of_compHom K L V

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}

/-- A semilinear action on a difference module that commutes with its operator. -/
@[ext]
structure GaloisDescentData (G : Type*) [Group G] [MulSemiringAction G L]
    (K : Type u) [CommRing K] [Algebra K L] (M : FrobeniusModuleCat (τ : L →+* L)) where
  /-- The linear representation over the base ring. -/
  representation : Representation K G ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)
  /-- The action intertwines scalar multiplication with the action on the coefficient ring. -/
  map_smul (g : G) (a : L) (v : ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)) :
    representation g ((a • (v : M.carrier) : M.carrier) :
      (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) =
        ((g • a) • (representation g v : M.carrier) : M.carrier)
  /-- Every action operator commutes with the difference operator. -/
  commute_frobenius (g : G) (v : ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)) :
    representation g (M.frobenius v) = M.frobenius (representation g v)

namespace GaloisDescentData

variable {M N : FrobeniusModuleCat (τ : L →+* L)} (D : GaloisDescentData G K M)
  {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

private theorem frobenius_mem_invariants_iff
    (v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :
    (M.frobenius v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) ∈
      D.representation.invariants ↔ v ∈ D.representation.invariants := by
  simp only [Representation.mem_invariants]
  constructor <;> intro hv g
  · apply M.frobenius_bijective.injective
    rw [← D.commute_frobenius, hv g]
  · rw [D.commute_frobenius, hv g]

include h in
private def restrictedFrobenius :
    (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier →ₛₗ[(σ : K →+* K)]
      (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier :=
  let e := (restrictScalarsCompForgetIso (algebraMap K L) h).app M
  e.hom.hom.comp (((restrictScalars (algebraMap K L) h).obj M).frobenius.comp e.inv.hom)

private theorem restrictedFrobenius_apply
    (v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :
    restrictedFrobenius (M := M) h v = M.frobenius v := by
  let e := (restrictScalarsCompForgetIso (algebraMap K L) h).app M
  change e.hom (((restrictScalars (algebraMap K L) h).obj M).frobenius (e.inv v)) = M.frobenius v
  have he := restrictScalarsCompForgetIso_inv_app_frobenius (algebraMap K L) h M v
  rw [← Iso.app_inv] at he
  rw [he]
  exact ModuleCat.hom_inv_apply e _

include h in
/-- The restriction of the difference operator to the invariant submodule. -/
def invariantFrobenius :
    D.representation.invariants →ₛₗ[(σ : K →+* K)] D.representation.invariants :=
  (restrictedFrobenius (M := M) h).restrict fun v hv ↦ by
    rw [restrictedFrobenius_apply (M := M) h]
    exact (D.frobenius_mem_invariants_iff v).mpr hv

/-- On invariant vectors the restricted operator acts by the original difference operator. -/
@[simp]
theorem invariantFrobenius_apply_val (v : D.representation.invariants) :
    (D.invariantFrobenius h v).val = M.frobenius v.val := by
  rw [invariantFrobenius, LinearMap.coe_restrict_apply, restrictedFrobenius_apply (M := M) h]

/-- The restriction of the difference operator to the invariant submodule is bijective. -/
theorem invariantFrobenius_bijective : Function.Bijective (D.invariantFrobenius h) := by
  have hF := M.frobenius_bijective
  refine ⟨fun v w hvw ↦ ?_, fun w ↦ ?_⟩
  · apply Subtype.ext
    have hvw' := congrArg Subtype.val hvw
    rw [D.invariantFrobenius_apply_val h, D.invariantFrobenius_apply_val h] at hvw'
    exact hF.injective hvw'
  · obtain ⟨v, hv⟩ := hF.surjective w.val
    have hvFix := (D.frobenius_mem_invariants_iff v).mp (by rw [hv]; exact w.property)
    refine ⟨⟨v, hvFix⟩, Subtype.ext ?_⟩
    rw [D.invariantFrobenius_apply_val h]
    exact hv

include h in
/-- The descended difference module on the invariant submodule. -/
@[expose]
def descend : FrobeniusModuleCat (σ : K →+* K) :=
  letI := (ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_iff σ
    (M := ModuleCat.of K D.representation.invariants)
    (N := ModuleCat.of K D.representation.invariants) (D.invariantFrobenius h)).mpr
    (D.invariantFrobenius_bijective h)
  ofFrobenius (ModuleCat.of K D.representation.invariants) (D.invariantFrobenius h)

/-- The carrier of the descended module is the invariant submodule. -/
theorem descend_carrier :
    (D.descend h).carrier = ModuleCat.of K D.representation.invariants := (rfl)

/-- The operator of the descended module is the restriction to invariant vectors. -/
@[simp]
theorem descend_frobenius_val (v : (D.descend h).carrier) :
    ((D.descend h).frobenius v).val = M.frobenius v.val := by
  unfold descend
  rw [frobenius_ofFrobenius]
  exact D.invariantFrobenius_apply_val h v

variable (E : GaloisDescentData G K N)

/-- A horizontal map is equivariant if it also intertwines the descent actions. -/
def IsEquivariant (f : M ⟶ N) : Prop :=
  D.representation.IsIntertwiningMap E.representation
    ((ModuleCat.restrictScalars (algebraMap K L)).map f.hom.f).hom

/-- A horizontal map is equivariant exactly when it commutes with the action on every vector. -/
theorem isEquivariant_iff (f : M ⟶ N) :
    D.IsEquivariant E f ↔ ∀ (g : G)
      (v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier),
      E.representation g (f.hom.f v) = f.hom.f (D.representation g v) := by
  simp only [IsEquivariant, Representation.isIntertwiningMap_iff,
    ModuleCat.restrictScalars.map_apply]
  exact ⟨fun hf g v ↦ (hf g v).symm, fun hf g v ↦ (hf g v).symm⟩

private def descendModuleMap (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (D.descend h).carrier ⟶ (E.descend h).carrier :=
  let F := ((ModuleCat.restrictScalars (algebraMap K L)).map f.hom.f).hom
  ModuleCat.ofHom (F.intertwiningMap_of_isIntertwiningMap D.representation E.representation
    hf.isIntertwining).invariantsMap

private theorem descendModuleMap_val (f : M ⟶ N) (hf : D.IsEquivariant E f)
    (v : (D.descend h).carrier) :
    (D.descendModuleMap h E f hf v).val = f.hom.f v.val := by
  let F := ((ModuleCat.restrictScalars (algebraMap K L)).map f.hom.f).hom
  let f' := F.intertwiningMap_of_isIntertwiningMap D.representation E.representation
    hf.isIntertwining
  change (f'.invariantsMap (v : D.representation.invariants)).val = _
  exact (Representation.IntertwiningMap.coe_invariantsMap_apply f' v).trans
    (ModuleCat.restrictScalars.map_apply (algebraMap K L) f.hom.f v.val)

/-- Restrict an equivariant horizontal map to the invariant submodules. -/
def descendMap (f : M ⟶ N) (hf : D.IsEquivariant E f) : D.descend h ⟶ E.descend h :=
  homMkOfFrobenius (D.descendModuleMap h E f hf) fun v ↦ Subtype.ext <| by
    simp only [descendModuleMap_val, descend_frobenius_val]
    exact map_frobenius f v.val

/-- A descended map acts on invariant vectors by the original horizontal map. -/
@[simp]
theorem descendMap_val (f : M ⟶ N) (hf : D.IsEquivariant E f) (v : (D.descend h).carrier) :
    ((D.descendMap h E f hf).hom.f v).val = f.hom.f v.val := by
  have hh : (D.descendMap h E f hf).hom.f = D.descendModuleMap h E f hf :=
    homMkOfFrobenius_hom_f _ _
  rw [hh]
  exact D.descendModuleMap_val h E f hf v

/-- The identity horizontal map intertwines the descent action. -/
theorem isEquivariant_id : D.IsEquivariant D (𝟙 M) := by
  rw [isEquivariant_iff]
  intro g v
  rfl

/-- The composite of equivariant horizontal maps intertwines the descent actions. -/
theorem IsEquivariant.comp {P : FrobeniusModuleCat (τ : L →+* L)} {J : GaloisDescentData G K P}
    {f : M ⟶ N} {g : N ⟶ P} (hf : D.IsEquivariant E f) (hg : E.IsEquivariant J g) :
    D.IsEquivariant J (f ≫ g) := by
  rw [isEquivariant_iff] at hf hg ⊢
  intro k v
  change J.representation k (g.hom.f (f.hom.f v)) = g.hom.f (f.hom.f (D.representation k v))
  rw [hg k (f.hom.f v), hf k v]

/-- Descending the identity map gives the identity of the descended module. -/
@[simp]
theorem descendMap_id : D.descendMap h D (𝟙 M) D.isEquivariant_id = 𝟙 (D.descend h) := by
  refine hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (v : (D.descend h).carrier) ↦ ?_))
  apply Subtype.ext
  change ((D.descendMap h D (𝟙 M) D.isEquivariant_id).hom.f v).val = v.val
  exact D.descendMap_val h D _ _ v

/-- The composite of descended maps is the descent of the original composite. -/
@[simp, reassoc]
theorem descendMap_comp {P : FrobeniusModuleCat (τ : L →+* L)} (J : GaloisDescentData G K P)
    {f : M ⟶ N} {g : N ⟶ P} (hf : D.IsEquivariant E f) (hg : E.IsEquivariant J g) :
    D.descendMap h E f hf ≫ E.descendMap h J g hg =
      D.descendMap h J (f ≫ g) (IsEquivariant.comp D E hf hg) := by
  refine hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (v : (D.descend h).carrier) ↦ ?_))
  apply Subtype.ext
  change ((E.descendMap h J g hg).hom.f ((D.descendMap h E f hf).hom.f v)).val =
    ((D.descendMap h J (f ≫ g) (IsEquivariant.comp D E hf hg)).hom.f v).val
  rw [E.descendMap_val h J g hg, D.descendMap_val h E f hf v, D.descendMap_val h J _ _ v]
  rfl

include h in
private def extendInvariants :
    ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier ⟶ M.carrier :=
  (ModuleCat.extendScalarsAlgebraMapIso (D.descend h).carrier).hom ≫
    ModuleCat.ofHom (D.representation.invariants.subtype.liftBaseChange L)

private theorem extendInvariants_tmul (a : L) (v : (D.descend h).carrier) :
    D.extendInvariants h (a ⊗ₜ[K,algebraMap K L] v) = a • (v.val : M.carrier) := by
  change D.representation.invariants.subtype.liftBaseChange L
    ((ModuleCat.extendScalarsAlgebraMapIso (D.descend h).carrier).hom
      (a ⊗ₜ[K,algebraMap K L] v)) = _
  calc
    _ = D.representation.invariants.subtype.liftBaseChange L (a ⊗ₜ[K] v) :=
      congrArg _ (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (D.descend h).carrier a v)
    _ = _ := LinearMap.liftBaseChange_tmul L D.representation.invariants.subtype a v

end GaloisDescentData

end CommRing

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  [Finite G] [IsGaloisGroup G K L]

namespace GaloisDescentData

variable {M N : FrobeniusModuleCat (τ : L →+* L)} (D : GaloisDescentData G K M)
  {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (E : GaloisDescentData G K N)

private theorem extendInvariants_bijective : Function.Bijective (D.extendInvariants h) :=
  (GaloisDescent.liftBaseChange_invariants_bijective_of_isGaloisGroup D.map_smul).comp
    ((ConcreteCategory.isIso_iff_bijective
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) (D.descend h).carrier).hom).mp inferInstance)

/-- The descended module has the same cardinal rank over the base field. -/
theorem rank_descend : Module.rank K (D.descend h).carrier = Module.rank L M.carrier := by
  change Module.rank K D.representation.invariants =
    Module.rank L ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)
  simpa only [Cardinal.lift_id] using GaloisDescent.lift_rank_invariants_eq D.map_smul

/-- Descent preserves finite-dimensionality over the corresponding coefficient fields. -/
instance [Module.Finite L M.carrier] : Module.Finite K (D.descend h).carrier :=
  (GaloisDescent.finite_invariants_iff D.map_smul).mpr ‹Module.Finite L M.carrier›

/-- The descended module and the original module have equal `Module.finrank` over their
respective fields. -/
theorem finrank_descend : Module.finrank K (D.descend h).carrier = Module.finrank L M.carrier :=
  GaloisDescent.finrank_invariants_eq D.map_smul

/-- Extending scalars on the invariant difference module recovers the original module. -/
def descendIso : (extendScalars (algebraMap K L) h).obj (D.descend h) ≅ M := by
  haveI : IsIso (D.extendInvariants h) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (D.extendInvariants_bijective h)
  refine isoMkOfFrobenius (asIso (D.extendInvariants h))
    (map_extendScalars_frobenius _ _ _ fun v ↦ ?_)
  simp only [asIso_hom, extendInvariants_tmul, descend_frobenius_val, one_smul]
  exact one_smul L (M.frobenius v.val)

/-- The comparison sends a pure tensor to scalar multiplication on invariant vectors. -/
@[simp]
theorem descendIso_hom_tmul (a : L) (v : (D.descend h).carrier) :
    (D.descendIso h).hom.hom.f (a ⊗ₜ[K,algebraMap K L] v) = a • (v.val : M.carrier) := by
  have hh : (D.descendIso h).hom.hom.f = D.extendInvariants h := by
    rw [descendIso, isoMkOfFrobenius_hom_hom_f, asIso_hom]
  rw [hh]
  exact D.extendInvariants_tmul h a v

/-- The inverse comparison sends an invariant vector to the tensor with coefficient one. -/
@[simp]
theorem descendIso_inv_apply_val (v : (D.descend h).carrier) :
    (D.descendIso h).inv.hom.f v.val = (1 : L) ⊗ₜ[K,algebraMap K L] v := by
  have he := (D.descendIso h).hom_inv_id
  rw [← one_smul L (v.val : M.carrier), ← D.descendIso_hom_tmul h]
  exact congrArg (fun f ↦ f.hom.f ((1 : L) ⊗ₜ[K,algebraMap K L] v)) he

private theorem extendScalars_map_comp_descendIso_hom_one_tmul
    (f : D.descend h ⟶ E.descend h) (v : (D.descend h).carrier) :
    ((extendScalars (algebraMap K L) h).map f ≫ (E.descendIso h).hom).hom.f
      ((1 : L) ⊗ₜ[K,algebraMap K L] v) = (f.hom.f v).val := by
  have hm := extendScalars_map_hom_f (algebraMap K L) h f
  have ht : ((extendScalars (algebraMap K L) h).map f).hom.f
      ((1 : L) ⊗ₜ[K,algebraMap K L] v) = (1 : L) ⊗ₜ[K,algebraMap K L] f.hom.f v :=
    (congrArg (fun k ↦ k ((1 : L) ⊗ₜ[K,algebraMap K L] v)) hm).trans
      (ModuleCat.ExtendScalars.map_tmul _ _ _ _)
  change (E.descendIso h).hom.hom.f
    (((extendScalars (algebraMap K L) h).map f).hom.f ((1 : L) ⊗ₜ[K,algebraMap K L] v)) = _
  have hv := (E.descendIso_hom_tmul h 1 (f.hom.f v)).trans (one_smul L _)
  exact (congrArg (E.descendIso h).hom.hom.f ht).trans hv

/-- The descent comparison is natural for equivariant horizontal maps. -/
@[reassoc]
theorem descendIso_hom_naturality (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (extendScalars (algebraMap K L) h).map (D.descendMap h E f hf) ≫ (E.descendIso h).hom =
      (D.descendIso h).hom ≫ f := by
  apply hom_ext
  refine ModuleCat.ExtendScalars.hom_ext fun v ↦ ?_
  have hv := (D.descendIso_hom_tmul h 1 v).trans (one_smul L _)
  refine (D.extendScalars_map_comp_descendIso_hom_one_tmul h E _ v).trans ?_
  rw [D.descendMap_val h E f hf v]
  exact congrArg f.hom.f hv.symm

private def extendDescendedMap (f : D.descend h ⟶ E.descend h) : M ⟶ N :=
  (D.descendIso h).inv ≫ (extendScalars (algebraMap K L) h).map f ≫ (E.descendIso h).hom

private theorem extendDescendedMap_on_invariants (f : D.descend h ⟶ E.descend h)
    (v : (D.descend h).carrier) : (D.extendDescendedMap h E f).hom.f v.val = (f.hom.f v).val := by
  let F := (extendScalars (algebraMap K L) h).map f ≫ (E.descendIso h).hom
  change F.hom.f ((D.descendIso h).inv.hom.f v.val) = _
  rw [D.descendIso_inv_apply_val h v]
  exact D.extendScalars_map_comp_descendIso_hom_one_tmul h E f v

private def semilinearAction (g : G) :
    M.carrier →ₛₗ[MulSemiringAction.toRingHom G L g] M.carrier where
  toFun v := D.representation g v
  map_add' v w := (D.representation g).map_add v w
  map_smul' a v := D.map_smul g a v

private theorem isEquivariant_extendDescendedMap (f : D.descend h ⟶ E.descend h) :
    D.IsEquivariant E (D.extendDescendedMap h E f) := by
  rw [isEquivariant_iff]
  intro g v
  let F := (D.extendDescendedMap h E f).hom.f.hom
  have := IsGaloisGroup.faithful (G := G) (B := L) K
  have he : (E.semilinearAction g).comp F = F.comp (D.semilinearAction g) := by
    have hs := GaloisDescent.span_invariants_eq_top (ρ := D.representation) D.map_smul
    refine LinearMap.ext_on hs ?_
    intro w hw
    let x : (D.descend h).carrier := ⟨w, hw⟩
    change E.representation g (F w) = F (D.representation g w)
    rw [(D.representation.mem_invariants w).mp hw g]
    change E.representation g (F x.val) = F x.val
    rw [show F x.val = (f.hom.f x).val from D.extendDescendedMap_on_invariants h E f x]
    exact (E.representation.mem_invariants _).mp (f.hom.f x).property g
  exact LinearMap.congr_fun he v

/-- Horizontal maps between the descended modules correspond to equivariant horizontal maps
between the original modules. -/
def descendHomEquiv : (D.descend h ⟶ E.descend h) ≃ {f : M ⟶ N // D.IsEquivariant E f} where
  toFun f := ⟨D.extendDescendedMap h E f, D.isEquivariant_extendDescendedMap h E f⟩
  invFun f := D.descendMap h E f.val f.property
  left_inv f := by
    refine hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (v : (D.descend h).carrier) ↦ ?_))
    apply Subtype.ext
    change ((D.descendMap h E (D.extendDescendedMap h E f)
      (D.isEquivariant_extendDescendedMap h E f)).hom.f v).val = (f.hom.f v).val
    rw [descendMap_val, extendDescendedMap_on_invariants]
  right_inv f := by
    apply Subtype.ext
    simp [extendDescendedMap, D.descendIso_hom_naturality h E f.val f.property]

/-- Extending a map and taking its equivariant representative conjugates by the comparisons. -/
theorem descendHomEquiv_apply_val (f : D.descend h ⟶ E.descend h) :
    ((D.descendHomEquiv h E) f).val =
      (D.descendIso h).inv ≫ (extendScalars (algebraMap K L) h).map f ≫
        (E.descendIso h).hom := (rfl)

/-- The horizontal extension of a map on invariant vectors agrees with that map on those
vectors. -/
@[simp]
theorem descendHomEquiv_apply_val_apply (f : D.descend h ⟶ E.descend h)
    (v : (D.descend h).carrier) :
    ((D.descendHomEquiv h E) f).val.hom.f v.val = (f.hom.f v).val :=
  D.extendDescendedMap_on_invariants h E f v

/-- In the inverse direction, the equivalence restricts a map to the invariant vectors. -/
@[simp]
theorem descendHomEquiv_symm_apply
    (f : {f : M ⟶ N // D.IsEquivariant E f}) :
    (D.descendHomEquiv h E).symm f = D.descendMap h E f.val f.property := (rfl)

end GaloisDescentData

end TauCeti.FrobeniusModuleCat
