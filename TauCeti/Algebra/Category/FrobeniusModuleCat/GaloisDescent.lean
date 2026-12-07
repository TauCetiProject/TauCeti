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
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Galois descent of difference modules

A semilinear action of a finite Galois group that commutes with the difference operator
preserves an invertible operator on the invariant vectors. The canonical scalar-extension
isomorphism for vector spaces is then horizontal. Equivariant horizontal maps restrict to the
fixed vectors, and every horizontal map between descended modules extends uniquely to an
equivariant map. The descended module has the same dimension over its coefficient field.

This is the finite descent step in van der Put and Reversat, *Galois theory of q-difference
equations*, Proposition 1.9. The scalar-extension comparison uses
`TauCeti.GaloisDescent.span_invariants_eq_top` and
`TauCeti.GaloisDescent.liftBaseChange_injective_of_invariant`.
-/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.FrobeniusModuleCat

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}

/-- A semilinear action on a difference module that commutes with its operator. -/
@[ext]
structure GaloisDescentData (G : Type*) [Group G] [MulSemiringAction G L]
    (K : Type u) [Field K] [Algebra K L] (M : FrobeniusModuleCat (τ : L →+* L)) where
  /-- The linear representation over the base field. -/
  representation : Representation K G ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)
  /-- The action intertwines scalar multiplication with the action on the coefficient field. -/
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

private theorem frobenius_mem_invariants
    {v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier}
    (hv : v ∈ D.representation.invariants) :
    (M.frobenius v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) ∈
      D.representation.invariants :=
  (D.representation.mem_invariants _).mpr fun g ↦ by
    rw [D.commute_frobenius, (D.representation.mem_invariants v).mp hv g]

include h in
/-- The restriction of the difference operator to the invariant subspace. -/
def invariantFrobenius :
    D.representation.invariants →ₛₗ[(σ : K →+* K)] D.representation.invariants where
  toFun v := ⟨M.frobenius v.val, D.frobenius_mem_invariants v.property⟩
  map_add' v w := Subtype.ext (M.frobenius.map_add v.val w.val)
  map_smul' a v := Subtype.ext <| by
    have ha : algebraMap K L (σ a) = τ (algebraMap K L a) := RingHom.congr_fun h a
    exact (M.frobenius.map_smulₛₗ (algebraMap K L a) v.val).trans
      (congrArg (· • M.frobenius v.val) ha.symm)

/-- The inverse difference operator also preserves the invariant subspace. -/
theorem invariantFrobenius_bijective : Function.Bijective (D.invariantFrobenius h) := by
  have hF := M.frobenius_bijective
  refine ⟨fun v w hvw ↦ Subtype.ext (hF.injective (congrArg Subtype.val hvw)), ?_⟩
  intro w
  obtain ⟨v, hv⟩ := hF.surjective w.val
  have hvFix : (v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) ∈
      D.representation.invariants :=
    (D.representation.mem_invariants _).mpr fun g ↦ hF.injective <| by
      exact (D.commute_frobenius g v).symm.trans <|
        (congrArg (fun x ↦ D.representation g x) hv).trans
          (((D.representation.mem_invariants w.val).mp w.property g).trans hv.symm)
  exact ⟨⟨v, hvFix⟩, Subtype.ext hv⟩

include h in
/-- The descended difference module on the invariant subspace. -/
@[expose]
def descend : FrobeniusModuleCat (σ : K →+* K) := by
  letI := (ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_iff σ
    (M := ModuleCat.of K D.representation.invariants)
    (N := ModuleCat.of K D.representation.invariants) (D.invariantFrobenius h)).mpr
    (D.invariantFrobenius_bijective h)
  exact ofFrobenius (ModuleCat.of K D.representation.invariants) (D.invariantFrobenius h)

/-- The operator of the descended module is the restriction to invariant vectors. -/
@[simp]
theorem descend_frobenius_val (v : (D.descend h).carrier) :
    ((D.descend h).frobenius v).val = M.frobenius v.val := by
  unfold descend
  rw [frobenius_ofFrobenius]
  rfl

include h in
private def invariantInclusion : (D.descend h).carrier →ₛₗ[algebraMap K L] M.carrier where
  toFun v := v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include h in
private def extendInvariants :
    ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier ⟶ M.carrier :=
  (ModuleCat.extendScalarsHomEquivSemilinearMap (algebraMap K L) _ _).symm
    (D.invariantInclusion h)

private theorem extendInvariants_tmul (a : L) (v : (D.descend h).carrier) :
    D.extendInvariants h (a ⊗ₜ[K,algebraMap K L] v) = a • (v.val : M.carrier) :=
  ModuleCat.extendScalarsHomEquivSemilinearMap_symm_apply_tmul
    (algebraMap K L) (D.invariantInclusion h) a v

variable (E : GaloisDescentData G K N)

/-- A horizontal map is equivariant if it also intertwines the descent actions. -/
def IsEquivariant (f : M ⟶ N) : Prop :=
  ∀ (g : G) (v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier),
    E.representation g (f.hom.f v) = f.hom.f (D.representation g v)

private theorem map_mem_invariants {f : M ⟶ N} (hf : D.IsEquivariant E f)
    {v : (ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier}
    (hv : v ∈ D.representation.invariants) :
    (f.hom.f v : (ModuleCat.restrictScalars (algebraMap K L)).obj N.carrier) ∈
      E.representation.invariants :=
  (E.representation.mem_invariants _).mpr fun g ↦ (hf g v).trans
    (congrArg f.hom.f ((D.representation.mem_invariants _).mp hv g))

private def descendModuleMap (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (D.descend h).carrier ⟶ (E.descend h).carrier :=
  ModuleCat.ofHom (((ModuleCat.restrictScalars (algebraMap K L)).map f.hom.f).hom.restrict
    fun _ hv ↦ D.map_mem_invariants E hf hv)

/-- Restrict an equivariant horizontal map to the invariant subspaces. -/
def descendMap (f : M ⟶ N) (hf : D.IsEquivariant E f) : D.descend h ⟶ E.descend h :=
  homMkOfFrobenius (D.descendModuleMap h E f hf) fun v ↦ Subtype.ext <|
    (congrArg f.hom.f (D.descend_frobenius_val h v)).trans <|
      (map_frobenius f v.val).trans (E.descend_frobenius_val h (D.descendModuleMap h E f hf v)).symm

/-- A descended map acts on invariant vectors by the original horizontal map. -/
@[simp]
theorem descendMap_val (f : M ⟶ N) (hf : D.IsEquivariant E f) (v : (D.descend h).carrier) :
    ((D.descendMap h E f hf).hom.f v).val = f.hom.f v.val := by
  have hh : (D.descendMap h E f hf).hom.f = D.descendModuleMap h E f hf :=
    homMkOfFrobenius_hom_f _ _
  exact (congrArg (fun k ↦ (k v).val) hh).trans
    (ModuleCat.restrictScalars.map_apply (algebraMap K L) f.hom.f v.val)

/-- The identity horizontal map intertwines the descent action. -/
theorem isEquivariant_id : D.IsEquivariant D (𝟙 M) := by
  intro g v
  exact (congrArg (D.representation g) (ModuleCat.id_apply _ v)).trans
    (ModuleCat.id_apply _ (D.representation g v)).symm

/-- The composite of equivariant horizontal maps intertwines the descent actions. -/
theorem IsEquivariant.comp {P : FrobeniusModuleCat (τ : L →+* L)} {J : GaloisDescentData G K P}
    {f : M ⟶ N} {g : N ⟶ P} (hf : D.IsEquivariant E f) (hg : E.IsEquivariant J g) :
    D.IsEquivariant J (f ≫ g) := by
  intro k v
  exact (congrArg (J.representation k) (ModuleCat.comp_apply f.hom.f g.hom.f v)).trans <|
    (hg k (f.hom.f v)).trans <|
      (congrArg g.hom.f (hf k v)).trans
        (ModuleCat.comp_apply f.hom.f g.hom.f (D.representation k v)).symm

@[simp]
theorem descendMap_id : D.descendMap h D (𝟙 M) D.isEquivariant_id = 𝟙 (D.descend h) := by
  apply hom_ext
  ext v
  apply Subtype.ext
  exact (D.descendMap_val h D _ _ v).trans (ModuleCat.id_apply _ v.val)

/-- Descending a composite agrees with composing the descended maps. -/
theorem descendMap_comp {P : FrobeniusModuleCat (τ : L →+* L)} (J : GaloisDescentData G K P)
    {f : M ⟶ N} {g : N ⟶ P} (hf : D.IsEquivariant E f) (hg : E.IsEquivariant J g) :
    D.descendMap h J (f ≫ g) (IsEquivariant.comp D E hf hg) =
      D.descendMap h E f hf ≫ E.descendMap h J g hg := by
  apply hom_ext
  ext v
  apply Subtype.ext
  exact (D.descendMap_val h J _ _ v).trans <|
    (ModuleCat.comp_apply _ _ _).trans <|
      (congrArg g.hom.f (D.descendMap_val h E f hf v).symm).trans
        (E.descendMap_val h J g hg ((D.descendMap h E f hf).hom.f v)).symm

variable [Finite G] [IsGaloisGroup G K L]

section VectorSpaceDescent

/-- The original coefficient action on the carrier of a restricted module. -/
local instance (V : ModuleCat L) :
    Module L ((ModuleCat.restrictScalars (algebraMap K L)).obj V) := V.isModule

local instance (V : ModuleCat L) :
    IsScalarTower K L ((ModuleCat.restrictScalars (algebraMap K L)).obj V) :=
  IsScalarTower.of_compHom K L V

private theorem bijective_liftInvariants :
    Function.Bijective (D.representation.invariants.subtype.liftBaseChange L) := by
  have := IsGaloisGroup.faithful (G := G) (B := L) K
  refine ⟨GaloisDescent.liftBaseChange_injective_of_invariant
    (ρ := D.representation) (f := D.representation.invariants.subtype)
      Subtype.val_injective ?_, ?_⟩
  · intro g a v
    exact (D.map_smul g a v.val).trans
      (congrArg (fun x : M.carrier ↦ (g • a) • x)
        ((D.representation.mem_invariants _).mp v.property g))
  · rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange,
      Submodule.range_subtype, GaloisDescent.span_invariants_eq_top D.map_smul]

private theorem extendInvariants_bijective : Function.Bijective (D.extendInvariants h) := by
  -- The categorical tensor uses the module along the ring hom, whereas vector-space descent
  -- uses the original algebra structure. The identity on coefficients compares the two.
  let coeff : (ModuleCat.restrictScalars (algebraMap K L)).obj (ModuleCat.of L L) ≃ₗ[K] L :=
    { toEquiv := Equiv.refl L
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a b ↦ (@Algebra.smul_def K L _ _ _ a b).symm }
  let e := TensorProduct.congr coeff (LinearEquiv.refl K D.representation.invariants)
  have he (x : ((extendScalars (algebraMap K L) h).obj (D.descend h)).carrier) :
      D.extendInvariants h x = D.representation.invariants.subtype.liftBaseChange L (e x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a v =>
      have ht : e (a ⊗ₜ[K,algebraMap K L] v) =
          coeff a ⊗ₜ[K] (LinearEquiv.refl K D.representation.invariants) v :=
        TensorProduct.congr_tmul coeff (LinearEquiv.refl K D.representation.invariants) a v
      exact (D.extendInvariants_tmul h a v).trans <|
        ((congrArg (D.representation.invariants.subtype.liftBaseChange L) ht).trans
            (LinearMap.liftBaseChange_tmul L D.representation.invariants.subtype (coeff a) v)).symm
    | add x y hx hy =>
      exact ((D.extendInvariants h).hom.map_add x y).trans <|
        (congrArg₂ (· + ·) hx hy).trans <|
          (((D.representation.invariants.subtype.liftBaseChange L).map_add _ _).symm.trans
            (congrArg (D.representation.invariants.subtype.liftBaseChange L) (e.map_add x y).symm))
  exact (funext he).symm ▸ D.bijective_liftInvariants.comp e.bijective

/-- Descent preserves finite-dimensionality over the corresponding coefficient fields. -/
instance [Module.Finite L M.carrier] : Module.Finite K (D.descend h).carrier := by
  have := IsGaloisGroup.finiteDimensional G K L
  have : Module.Finite L ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) :=
    ‹Module.Finite L M.carrier›
  have := Module.Finite.trans (R := K) L
    ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier)
  exact FiniteDimensional.of_injective D.representation.invariants.subtype Subtype.val_injective

/-- The descended module has the same dimension over the base field. -/
theorem finrank_descend : Module.finrank K (D.descend h).carrier = Module.finrank L M.carrier :=
  (Module.finrank_baseChange (R := L) (S := K) (M' := D.representation.invariants)).symm.trans
    (LinearEquiv.ofBijective _ D.bijective_liftInvariants).finrank_eq

end VectorSpaceDescent

/-- Extending scalars on the invariant difference module recovers the original module. -/
def descendIso : (extendScalars (algebraMap K L) h).obj (D.descend h) ≅ M := by
  haveI : IsIso (D.extendInvariants h) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (D.extendInvariants_bijective h)
  refine isoMkOfFrobenius (asIso (D.extendInvariants h))
    (map_extendScalars_frobenius _ _ _ fun v ↦ ?_)
  simp only [asIso_hom, extendInvariants_tmul, descend_frobenius_val]
  exact (one_smul L (M.frobenius v.val)).trans (congrArg M.frobenius (one_smul L v.val)).symm

/-- The comparison sends a pure tensor to scalar multiplication on invariant vectors. -/
@[simp]
theorem descendIso_hom_tmul (a : L) (v : (D.descend h).carrier) :
    (D.descendIso h).hom.hom.f (a ⊗ₜ[K,algebraMap K L] v) = a • (v.val : M.carrier) := by
  have hh : (D.descendIso h).hom.hom.f = D.extendInvariants h := by
    rw [descendIso, isoMkOfFrobenius_hom_hom_f, asIso_hom]
  exact (congrArg (fun f ↦ f (a ⊗ₜ[K,algebraMap K L] v)) hh).trans (D.extendInvariants_tmul h a v)

private theorem extendMap_comp_descendIso_tmul (f : D.descend h ⟶ E.descend h) (a : L)
    (v : (D.descend h).carrier) :
    ((extendScalars (algebraMap K L) h).map f ≫ (E.descendIso h).hom).hom.f
        (a ⊗ₜ[K,algebraMap K L] v) = a • ((f.hom.f v).val : N.carrier) := by
  have hmap : ((extendScalars (algebraMap K L) h).map f).hom.f
      (a ⊗ₜ[K,algebraMap K L] v) = a ⊗ₜ[K,algebraMap K L] f.hom.f v :=
    (congrArg (fun k ↦ k (a ⊗ₜ[K,algebraMap K L] v))
      (extendScalars_map_hom_f (algebraMap K L) h f)).trans
        (ModuleCat.ExtendScalars.map_tmul _ _ _ _)
  exact (ModuleCat.comp_apply _ _ _).trans <|
    (congrArg (E.descendIso h).hom.hom.f hmap).trans (E.descendIso_hom_tmul h a _)

/-- The descent comparison is natural for equivariant horizontal maps. -/
@[reassoc]
theorem descendMap_comp_descendIso (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (extendScalars (algebraMap K L) h).map (D.descendMap h E f hf) ≫ (E.descendIso h).hom =
      (D.descendIso h).hom ≫ f := by
  apply hom_ext
  -- Use extensionality on the generators `1 ⊗ v` of the scalar extension.
  refine ModuleCat.ExtendScalars.hom_ext fun v ↦ ?_
  have hD := (D.descendIso_hom_tmul h 1 v).trans (one_smul L v.val)
  have hE := (D.extendMap_comp_descendIso_tmul h E (D.descendMap h E f hf) 1 v).trans
    ((one_smul L _).trans (D.descendMap_val h E f hf v))
  exact hE.trans ((ModuleCat.comp_apply _ _ _).trans (congrArg f.hom.f hD)).symm

private def extendDescendedMap (f : D.descend h ⟶ E.descend h) : M ⟶ N :=
  (D.descendIso h).inv ≫ (extendScalars (algebraMap K L) h).map f ≫ (E.descendIso h).hom

private theorem extendDescendedMap_on_invariants (f : D.descend h ⟶ E.descend h)
    (v : (D.descend h).carrier) : (D.extendDescendedMap h E f).hom.f v.val = (f.hom.f v).val := by
  have he : (D.descendIso h).hom ≫ D.extendDescendedMap h E f =
      (extendScalars (algebraMap K L) h).map f ≫ (E.descendIso h).hom := by
    simp [extendDescendedMap]
  have hv := (D.descendIso_hom_tmul h 1 v).trans (one_smul L v.val)
  exact (congrArg (D.extendDescendedMap h E f).hom.f hv.symm).trans <|
    (ModuleCat.comp_apply _ _ _).symm.trans <|
      (congrArg (fun g ↦ g.hom.f ((1 : L) ⊗ₜ[K,algebraMap K L] v)) he).trans
        ((D.extendMap_comp_descendIso_tmul h E f 1 v).trans (one_smul L _))

private def semilinearAction (g : G) :
    M.carrier →ₛₗ[MulSemiringAction.toRingHom G L g] M.carrier where
  toFun v := D.representation g v
  map_add' v w := (D.representation g).map_add v w
  map_smul' a v := D.map_smul g a v

private theorem span_invariants :
    Submodule.span L (Set.range fun v : D.representation.invariants ↦ (v.val : M.carrier)) = ⊤ := by
  let : Module L ((ModuleCat.restrictScalars (algebraMap K L)).obj M.carrier) := M.carrier.isModule
  have := IsGaloisGroup.faithful (G := G) (B := L) K
  exact (congrArg (Submodule.span L) Subtype.range_coe).trans
    (GaloisDescent.span_invariants_eq_top (ρ := D.representation) D.map_smul)

private theorem isEquivariant_extendDescendedMap (f : D.descend h ⟶ E.descend h) :
    D.IsEquivariant E (D.extendDescendedMap h E f) := by
  intro g v
  let F := (D.extendDescendedMap h E f).hom.f.hom
  have he : (E.semilinearAction g).comp F = F.comp (D.semilinearAction g) := by
    apply LinearMap.ext_on_range D.span_invariants
    intro w
    have hw := (D.representation.mem_invariants w.val).mp w.property g
    have hfw := (E.representation.mem_invariants (f.hom.f w).val).mp (f.hom.f w).property g
    have hv := D.extendDescendedMap_on_invariants h E f w
    exact (congrArg (E.semilinearAction g) hv).trans (hfw.trans
      (hv.symm.trans (congrArg F hw.symm)))
  exact LinearMap.congr_fun he v

/-- Horizontal maps between the descended modules correspond to equivariant horizontal maps
between the original modules. -/
def descendHomEquiv : (D.descend h ⟶ E.descend h) ≃ {f : M ⟶ N // D.IsEquivariant E f} where
  toFun f := ⟨D.extendDescendedMap h E f, D.isEquivariant_extendDescendedMap h E f⟩
  invFun f := D.descendMap h E f.val f.property
  left_inv f := by
    apply hom_ext
    ext v
    apply Subtype.ext
    exact (D.descendMap_val h E _ _ v).trans (D.extendDescendedMap_on_invariants h E f v)
  right_inv f := by
    apply Subtype.ext
    simp [extendDescendedMap, D.descendMap_comp_descendIso h E f.val f.property]

/-- Extending a map and taking its equivariant representative conjugates by the comparisons. -/
@[simp]
theorem descendHomEquiv_apply_val (f : D.descend h ⟶ E.descend h) :
    ((D.descendHomEquiv h E) f).val =
      (D.descendIso h).inv ≫ (extendScalars (algebraMap K L) h).map f ≫
        (E.descendIso h).hom := (rfl)

/-- In the inverse direction, the equivalence restricts a map to the invariant vectors. -/
@[simp]
theorem descendHomEquiv_symm_apply
    (f : {f : M ⟶ N // D.IsEquivariant E f}) :
    (D.descendHomEquiv h E).symm f = D.descendMap h E f.val f.property := (rfl)

end GaloisDescentData

end TauCeti.FrobeniusModuleCat
