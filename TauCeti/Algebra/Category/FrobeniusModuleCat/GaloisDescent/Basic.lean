/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RepresentationTheory.GaloisDescent.Finite
import TauCeti.RepresentationTheory.GaloisDescent.Span
import TauCeti.RepresentationTheory.Invariants

/-!
# Galois descent of difference modules

Let `L/K` have a finite Galois group and let the coefficient automorphisms on `K` and `L` be
compatible. Let `γ` be the automorphism of the group that conjugation by the coefficient
automorphism of `L` induces. A semilinear action `ρ` of the group on a difference module over `L`
with `ρ (γ g) ∘ Φ = Φ ∘ ρ g` restricts the difference operator `Φ` to the invariant vectors. The
identity automorphism `γ` gives the actions that commute with `Φ`. Extending
scalars on the descended module recovers the original module by a horizontal isomorphism.
The descended module has the same rank over `K` as the original module has over `L`.
Equivariant horizontal maps restrict to the fixed vectors, and every horizontal map between
descended modules extends uniquely to an equivariant map.

This is the finite descent step in van der Put and Reversat, *Galois theory of q-difference
equations*, Proposition 1.9. The comparison is the horizontal form of
`TauCeti.GaloisDescent.liftBaseChange_invariants_bijective_of_isGaloisGroup`.
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

open scoped ModuleCat.RestrictedAction

section CommRing

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}

/-- A semilinear action on a difference module that is compatible with its operator `Φ`: for an
automorphism `γ` of the group, `ρ (γ g) ∘ Φ = Φ ∘ ρ g`. If the group is the Galois group of `L/K`
and `τ` is the coefficient automorphism, then `γ` is the conjugation `g ↦ τ g τ⁻¹`. For
`γ = MulEquiv.refl G` the action commutes with `Φ`. -/
@[ext]
structure GaloisDescentData (G : Type*) [Group G] [MulSemiringAction G L]
    (K : Type u) [CommRing K] [Algebra K L] (γ : G ≃* G)
    (M : FrobeniusModuleCat (τ : L →+* L)) where
  /-- The linear representation over the base ring. -/
  representation : Representation K G ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)
  /-- The action intertwines scalar multiplication with the action on the coefficient ring. -/
  map_smul (g : G) (a : L) (v : ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)) :
    representation g ((a • (v : M.carrier) : M.carrier) :
      (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) =
        ((g • a) • (representation g v : M.carrier) : M.carrier)
  /-- The difference operator carries the action of `g` to the action of `γ g`. -/
  representation_frobenius (g : G)
      (v : ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)) :
    representation (γ g) (M.frobenius v) = M.frobenius (representation g v)

namespace GaloisDescentData

variable {γ : G ≃* G} {M N : FrobeniusModuleCat (τ : L →+* L)}
  (D : GaloisDescentData G K γ M)
  {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

/-- The `g`-semilinear endomorphism of `M` induced by Galois descent data. -/
def semilinearMap (g : G) :
    M.carrier →ₛₗ[MulSemiringAction.toRingHom G L g] M.carrier where
  toFun v := D.representation g v
  map_add' v w := (D.representation g).map_add v w
  map_smul' a v := D.map_smul g a v

/-- The semilinear action agrees with `D.representation` on elements. -/
@[simp]
theorem semilinearMap_apply (g : G) (v : M.carrier) :
    D.semilinearMap g v = D.representation g v :=
  (rfl)

/-- The identity element acts as the identity semilinear map. -/
theorem semilinearMap_one_apply (v : M.carrier) : D.semilinearMap 1 v = v := by
  rw [semilinearMap_apply]
  exact DFunLike.congr_fun (map_one D.representation) v

/-- Semilinear maps compose according to multiplication in `G`. -/
theorem semilinearMap_mul_apply (g h : G) (v : M.carrier) :
    D.semilinearMap (g * h) v = D.semilinearMap g (D.semilinearMap h v) := by
  simp only [semilinearMap_apply]
  exact DFunLike.congr_fun (map_mul D.representation g h) v

/-- Each semilinear action operator is bijective. -/
theorem semilinearMap_bijective (g : G) : Function.Bijective (D.semilinearMap g) :=
  D.representation.apply_bijective g

private theorem frobenius_mem_invariants_iff
    (v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :
    (M.frobenius v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) ∈
      D.representation.invariants ↔ v ∈ D.representation.invariants := by
  simp only [Representation.mem_invariants]
  constructor <;> intro hv g
  · apply M.frobenius_bijective.injective
    rw [← D.representation_frobenius, hv (γ g)]
  · rw [← γ.apply_symm_apply g, D.representation_frobenius, hv (γ.symm g)]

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
  -- Use categorical application for the transported operator to apply the comparison lemma.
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

variable (E : GaloisDescentData G K γ N)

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

private def toIntertwiningMap (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    D.representation.IntertwiningMap E.representation :=
  let F := ((ModuleCat.restrictScalars (algebraMap K L)).map f.hom.f).hom
  F.intertwiningMap_of_isIntertwiningMap D.representation E.representation hf.isIntertwining

private def descendModuleMap (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (D.descend h).carrier ⟶ (E.descend h).carrier :=
  ModuleCat.ofHom (D.toIntertwiningMap E f hf).invariantsMap

private theorem descendModuleMap_val (f : M ⟶ N) (hf : D.IsEquivariant E f)
    (v : (D.descend h).carrier) :
    (D.descendModuleMap h E f hf v).val = f.hom.f v.val := by
  -- The carrier of each descended module is definitionally its invariant submodule.
  change ((D.toIntertwiningMap E f hf).invariantsMap v).val = _
  exact (Representation.IntertwiningMap.coe_invariantsMap_apply _ v).trans
    (ModuleCat.restrictScalars.map_apply (algebraMap K L) f.hom.f v.val)

/-- Restrict an equivariant horizontal map to the invariant submodules. -/
def descendMap (f : M ⟶ N) (hf : D.IsEquivariant E f) : D.descend h ⟶ E.descend h :=
  homMkOfFrobenius (D.descendModuleMap h E f hf) fun v ↦ Subtype.ext <| by
    simp only [descendModuleMap_val, descend_frobenius_val]
    exact map_frobenius f v.val

private theorem descendMap_hom_f (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (D.descendMap h E f hf).hom.f = D.descendModuleMap h E f hf :=
  homMkOfFrobenius_hom_f _ _

/-- A descended map acts on invariant vectors by the original horizontal map. -/
@[simp]
theorem descendMap_val (f : M ⟶ N) (hf : D.IsEquivariant E f) (v : (D.descend h).carrier) :
    ((D.descendMap h E f hf).hom.f v).val = f.hom.f v.val := by
  rw [descendMap_hom_f]
  exact D.descendModuleMap_val h E f hf v

/-- The identity horizontal map intertwines the descent action. -/
@[simp]
theorem isEquivariant_id : D.IsEquivariant D (𝟙 M) := by
  rw [IsEquivariant, id_hom_f, (ModuleCat.restrictScalars (algebraMap K L)).map_id,
    ModuleCat.hom_id, ← Representation.IntertwiningMap.toLinearMap_id D.representation]
  exact ⟨(Representation.IntertwiningMap.id D.representation).isIntertwining⟩

variable {D E} in
/-- The composite of equivariant horizontal maps intertwines the descent actions. -/
theorem IsEquivariant.comp {P : FrobeniusModuleCat (τ : L →+* L)} {J : GaloisDescentData G K γ P}
    {f : M ⟶ N} {g : N ⟶ P} (hf : D.IsEquivariant E f) (hg : E.IsEquivariant J g) :
    D.IsEquivariant J (f ≫ g) := by
  rw [IsEquivariant, comp_hom_f, Functor.map_comp, ModuleCat.hom_comp]
  exact ⟨((E.toIntertwiningMap J g hg).comp (D.toIntertwiningMap E f hf)).isIntertwining⟩

/-- Descending the identity map gives the identity of the descended module. -/
@[simp]
theorem descendMap_id : D.descendMap h D (𝟙 M) D.isEquivariant_id = 𝟙 (D.descend h) := by
  apply hom_ext
  apply ModuleCat.hom_ext
  rw [descendMap_hom_f, id_hom_f, descendModuleMap]
  -- The restricted identity is the identity intertwiner on the invariant carrier.
  erw [ModuleCat.hom_ofHom, ModuleCat.hom_id]
  exact Representation.IntertwiningMap.invariantsMap_id (ρ := D.representation)

/-- The composite of descended maps is the descent of the original composite. -/
@[simp, reassoc]
theorem descendMap_comp {P : FrobeniusModuleCat (τ : L →+* L)} (J : GaloisDescentData G K γ P)
    {f : M ⟶ N} {g : N ⟶ P} (hf : D.IsEquivariant E f) (hg : E.IsEquivariant J g) :
    D.descendMap h E f hf ≫ E.descendMap h J g hg =
      D.descendMap h J (f ≫ g) (hf.comp hg) := by
  apply hom_ext
  apply ModuleCat.hom_ext
  simp only [comp_hom_f, descendMap_hom_f, descendModuleMap]
  -- Restricting scalars preserves the underlying composition definitionally.
  erw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  exact (Representation.IntertwiningMap.invariantsMap_comp
    (E.toIntertwiningMap J g hg) (D.toIntertwiningMap E f hf)).symm

/-- The zero horizontal map is equivariant for any Galois descent data. -/
@[simp]
theorem isEquivariant_zero : D.IsEquivariant E (0 : M ⟶ N) := by
  rw [IsEquivariant, zero_hom_f, Functor.map_zero, ModuleCat.hom_zero]
  exact ⟨fun g v ↦ by rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]⟩

/-- Descending the zero horizontal map yields the zero map. -/
@[simp]
theorem descendMap_zero : D.descendMap h E 0 (D.isEquivariant_zero E) = 0 := by
  apply hom_ext
  apply ModuleCat.hom_ext
  ext v
  apply Subtype.ext
  rw [descendMap_val]
  simp only [zero_hom_f, ModuleCat.hom_zero, LinearMap.zero_apply]
  -- The descended carrier is the invariant submodule only after unfolding `descend`, so the
  -- zero lemmas are applied by unification rather than by rewriting.
  exact (LinearMap.zero_apply (M := M.carrier) (M₂ := N.carrier) _).trans
    (ZeroMemClass.coe_zero E.representation.invariants).symm

variable {D E} in
/-- The inverse of an equivariant horizontal isomorphism is equivariant. -/
theorem IsEquivariant.inv {f : M ⟶ N} [IsIso f] (hf : D.IsEquivariant E f) :
    E.IsEquivariant D (CategoryTheory.inv f) := by
  let e := (forget (τ : L →+* L)).mapIso (asIso f)
  refine ⟨fun g ↦ Function.Semiconj.inverse_left (hf.isIntertwining g) ?_ ?_⟩
  · intro x
    rw [ModuleCat.restrictScalars.map_apply]
    exact ModuleCat.inv_hom_apply e x
  · intro y
    rw [ModuleCat.restrictScalars.map_apply]
    exact ModuleCat.hom_inv_apply e y

variable {D E} in
/-- The inverse of a horizontal isomorphism with equivariant forward map is equivariant. -/
theorem IsEquivariant.iso_inv {e : M ≅ N} (he : D.IsEquivariant E e.hom) :
    E.IsEquivariant D e.inv := by
  rw [← IsIso.Iso.inv_hom]
  exact he.inv

/-- Equal equivariant horizontal maps descend to the same horizontal map. -/
theorem descendMap_congr {f₁ f₂ : M ⟶ N} (hf₁ : D.IsEquivariant E f₁)
    (hf₂ : D.IsEquivariant E f₂) (hfg : f₁ = f₂) :
    D.descendMap h E f₁ hf₁ = D.descendMap h E f₂ hf₂ := by
  subst hfg
  rfl

/-- Descend an equivariant horizontal isomorphism to an isomorphism of the descended modules. -/
def descendMapIso (e : M ≅ N) (he : D.IsEquivariant E e.hom) :
    D.descend h ≅ E.descend h where
  hom := D.descendMap h E e.hom he
  inv := E.descendMap h D e.inv he.iso_inv
  hom_inv_id :=
    (D.descendMap_comp h E D _ _).trans <|
      (D.descendMap_congr h D _ D.isEquivariant_id e.hom_inv_id).trans (D.descendMap_id h)
  inv_hom_id :=
    (E.descendMap_comp h D E _ _).trans <|
      (E.descendMap_congr h E _ E.isEquivariant_id e.inv_hom_id).trans (E.descendMap_id h)

/-- The forward map of a descended isomorphism is the descent of the original forward map. -/
@[simp]
theorem descendMapIso_hom (e : M ≅ N) (he : D.IsEquivariant E e.hom) :
    (D.descendMapIso h E e he).hom = D.descendMap h E e.hom he :=
  (rfl)

/-- The inverse of a descended isomorphism is the descent of the original inverse. -/
@[simp]
theorem descendMapIso_inv (e : M ≅ N) (he : D.IsEquivariant E e.hom) :
    (D.descendMapIso h E e he).inv = E.descendMap h D e.inv he.iso_inv :=
  (rfl)

include h in
private def extendInvariants :
    ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier ⟶ M.carrier :=
  (ModuleCat.extendScalarsAlgebraMapIso (D.descend h).carrier).hom ≫
    ModuleCat.ofHom (D.representation.invariants.subtype.liftBaseChange L)

private theorem extendInvariants_tmul (a : L) (v : (D.descend h).carrier) :
    D.extendInvariants h (a ⊗ₜ[K,algebraMap K L] v) = a • (v.val : M.carrier) := by
  unfold extendInvariants
  -- The categorical base change is definitionally the carrier of the Frobenius base change.
  erw [ModuleCat.comp_apply, ModuleCat.ofHom_apply,
    ModuleCat.extendScalarsAlgebraMapIso_hom_tmul, LinearMap.liftBaseChange_tmul,
    Submodule.coe_subtype]

end GaloisDescentData

end CommRing

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  [Finite G] [IsGaloisGroup G K L]

namespace GaloisDescentData

variable {γ : G ≃* G} {M N : FrobeniusModuleCat (τ : L →+* L)}
  (D : GaloisDescentData G K γ M)
  {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (E : GaloisDescentData G K γ N)

private theorem extendInvariants_bijective : Function.Bijective (D.extendInvariants h) :=
  (GaloisDescent.liftBaseChange_invariants_bijective_of_isGaloisGroup D.map_smul).comp
    ((ConcreteCategory.isIso_iff_bijective
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) (D.descend h).carrier).hom).mp inferInstance)

/-- The rank of the descended module over `K` equals the rank of the original module over `L`. -/
theorem rank_descend : Module.rank K (D.descend h).carrier = Module.rank L M.carrier := by
  rw [descend_carrier]
  exact GaloisDescent.rank_invariants_eq D.map_smul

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
  simp only [asIso_hom, extendInvariants_tmul, one_smul]
  -- This equality is originally stated on the restricted carrier, which has the same elements.
  exact D.descend_frobenius_val h v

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
theorem descendIso_inv_apply_coe (v : (D.descend h).carrier) :
    (D.descendIso h).inv.hom.f v.val = (1 : L) ⊗ₜ[K,algebraMap K L] v := by
  have he := (D.descendIso h).hom_inv_id
  rw [← one_smul L (v.val : M.carrier), ← D.descendIso_hom_tmul h]
  exact congrArg (fun f ↦ f.hom.f ((1 : L) ⊗ₜ[K,algebraMap K L] v)) he

/-- The descent comparison is natural for equivariant horizontal maps. -/
@[reassoc]
theorem descendIso_hom_naturality (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (extendScalars (algebraMap K L) h).map (D.descendMap h E f hf) ≫ (E.descendIso h).hom =
      (D.descendIso h).hom ≫ f := by
  apply hom_ext
  refine ModuleCat.ExtendScalars.hom_ext fun v ↦ ?_
  simp only [comp_hom_f, extendScalars_map_hom_f]
  -- The scalar-extension tensor is typed on the underlying module of the Frobenius base change.
  erw [ModuleCat.comp_apply (D.descendIso h).hom.hom.f f.hom.f,
    ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul,
    E.descendIso_hom_tmul, D.descendIso_hom_tmul, one_smul, one_smul, descendMap_val]

/-- Under scalar extension, a descended map is the original map conjugated by the descent
comparisons. -/
@[reassoc]
theorem extendScalars_map_descendMap (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (extendScalars (algebraMap K L) h).map (D.descendMap h E f hf) =
      (D.descendIso h).hom ≫ f ≫ (E.descendIso h).inv := by
  rw [← D.descendIso_hom_naturality_assoc h E f hf, Iso.hom_inv_id, Category.comp_id]

private def extendDescendedMap (f : D.descend h ⟶ E.descend h) : M ⟶ N :=
  (D.descendIso h).inv ≫ (extendScalars (algebraMap K L) h).map f ≫ (E.descendIso h).hom

private theorem extendDescendedMap_on_invariants (f : D.descend h ⟶ E.descend h)
    (v : (D.descend h).carrier) : (D.extendDescendedMap h E f).hom.f v.val = (f.hom.f v).val := by
  simp only [extendDescendedMap, comp_hom_f, extendScalars_map_hom_f]
  -- The invariant subtype and the Frobenius base change supply the carrier identifications.
  erw [ModuleCat.comp_apply, descendIso_inv_apply_coe, ModuleCat.comp_apply,
    ModuleCat.ExtendScalars.map_tmul, descendIso_hom_tmul, one_smul]

private theorem isEquivariant_extendDescendedMap (f : D.descend h ⟶ E.descend h) :
    D.IsEquivariant E (D.extendDescendedMap h E f) := by
  rw [isEquivariant_iff]
  intro g v
  let F := (D.extendDescendedMap h E f).hom.f.hom
  have := IsGaloisGroup.faithful (G := G) (B := L) K
  have he : (E.semilinearMap g).comp F = F.comp (D.semilinearMap g) := by
    have hs := GaloisDescent.span_invariants_eq_top (ρ := D.representation) D.map_smul
    refine LinearMap.ext_on hs ?_
    intro w hw
    let x : (D.descend h).carrier := ⟨w, hw⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, semilinearMap_apply, semilinearMap_apply]
    have hx : F w = (f.hom.f x).val := D.extendDescendedMap_on_invariants h E f x
    rw [(D.representation.mem_invariants w).mp hw g, hx]
    exact (E.representation.mem_invariants _).mp (f.hom.f x).property g
  -- Pointwise, `he` is the goal: composites of linear maps and `semilinearMap_apply` apply by
  -- `rfl`, and `v` on the restricted carrier is an element of `M.carrier`.
  exact LinearMap.congr_fun he v

/-- Horizontal maps between the descended modules correspond to equivariant horizontal maps
between the original modules. -/
def descendHomEquiv : (D.descend h ⟶ E.descend h) ≃ {f : M ⟶ N // D.IsEquivariant E f} where
  toFun f := ⟨D.extendDescendedMap h E f, D.isEquivariant_extendDescendedMap h E f⟩
  invFun f := D.descendMap h E f.val f.property
  left_inv f := by
    apply hom_ext
    refine ConcreteCategory.ext_apply fun v ↦ Subtype.ext ?_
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
