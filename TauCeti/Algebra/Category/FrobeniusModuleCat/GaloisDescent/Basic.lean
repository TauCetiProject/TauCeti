/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Abelian
public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.StableSubmodule
public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.RepresentationTheory.GaloisDescent.Discrete
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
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
The instance `isIso_extendScalarsDescendHom` gives invertibility in the finite case, and
`descendIso_hom` identifies the forward map with the general comparison.
The descended module has the same rank over `K` as the original module has over `L`.
Equivariant horizontal maps restrict to the fixed vectors, and every horizontal map between
descended modules extends uniquely to an equivariant map.

For an arbitrary Galois extension of fields, `GaloisDescentData.extendScalarsDescendHom` is an
isomorphism exactly when the action is smooth for the Krull topology
(`GaloisDescentData.isIso_extendScalarsDescendHom_iff_isSmooth`). In this case
`GaloisDescentData.rank_descend_of_isSmooth` gives equality of ranks. This applies to descent
from a separable closure to the maximal unramified extension with a lift of Frobenius.

For finite groups see van der Put and Reversat, *Galois theory of q-difference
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

private theorem frobenius_mem_invariants {v : M.carrier} (hv : v ∈ D.representation.invariants) :
    M.frobenius v ∈ D.representation.invariants :=
  (D.frobenius_mem_invariants_iff v).mpr hv

private theorem frobeniusEquiv_symm_mem_invariants {v : M.carrier}
    (hv : v ∈ D.representation.invariants) :
    M.frobeniusEquiv.symm v ∈ D.representation.invariants := by
  apply (D.frobenius_mem_invariants_iff (M.frobeniusEquiv.symm v)).mp
  simpa only [M.frobenius_frobeniusEquiv_symm] using hv

include h in
/-- The descended difference module on the invariant submodule. -/
@[expose]
def descend : FrobeniusModuleCat (σ : K →+* K) :=
  M.restrictToSubmodule (algebraMap K L) h D.representation.invariants
    (fun _ hv ↦ by exact D.frobenius_mem_invariants hv)
    (fun _ hv ↦ by exact D.frobeniusEquiv_symm_mem_invariants hv)

/-- The carrier of the descended module is the invariant submodule. -/
theorem descend_carrier :
    (D.descend h).carrier = ModuleCat.of K D.representation.invariants := (rfl)

/-- The operator of the descended module is the restriction to invariant vectors. -/
@[simp]
theorem descend_frobenius_val (v : (D.descend h).carrier) :
    ((D.descend h).frobenius v).val = M.frobenius v.val :=
  M.restrictToSubmodule_frobenius_val (algebraMap K L) h D.representation.invariants _ _ v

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

private theorem map_mem_invariants (f : M ⟶ N) (hf : D.IsEquivariant E f)
    {v : M.carrier} (hv : v ∈ D.representation.invariants) :
    f.hom.f v ∈ E.representation.invariants := by
  let e := D.toIntertwiningMap E f hf
  let w := e.invariantsMap ⟨v, hv⟩
  have hw : w.val = f.hom.f v :=
    (Representation.IntertwiningMap.coe_invariantsMap_apply e ⟨v, hv⟩).trans
      (ModuleCat.restrictScalars.map_apply (algebraMap K L) f.hom.f v)
  exact hw ▸ w.property

/-- Restrict an equivariant horizontal map to the invariant submodules. -/
def descendMap (f : M ⟶ N) (hf : D.IsEquivariant E f) : D.descend h ⟶ E.descend h :=
  restrictToSubmoduleMap (algebraMap K L) h (L := D.representation.invariants)
    (L' := E.representation.invariants) f (fun _ hv ↦ D.map_mem_invariants E f hf hv)

/-- A descended map acts on invariant vectors by the original horizontal map. -/
@[simp]
theorem descendMap_val (f : M ⟶ N) (hf : D.IsEquivariant E f) (v : (D.descend h).carrier) :
    ((D.descendMap h E f hf).hom.f v).val = f.hom.f v.val :=
  restrictToSubmoduleMap_val (algebraMap K L) h f (fun _ hv ↦ D.map_mem_invariants E f hf hv) v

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
  exact restrictToSubmoduleMap_id (algebraMap K L) h

/-- The composite of descended maps is the descent of the original composite. -/
@[simp, reassoc]
theorem descendMap_comp {P : FrobeniusModuleCat (τ : L →+* L)} (J : GaloisDescentData G K γ P)
    {f : M ⟶ N} {g : N ⟶ P} (hf : D.IsEquivariant E f) (hg : E.IsEquivariant J g) :
    D.descendMap h E f hf ≫ E.descendMap h J g hg =
      D.descendMap h J (f ≫ g) (hf.comp hg) := by
  exact restrictToSubmoduleMap_comp (algebraMap K L) h f g
    (fun _ hv ↦ D.map_mem_invariants E f hf hv) (fun _ hv ↦ E.map_mem_invariants J g hg hv)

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

/-- For compatible coefficient automorphisms, extend scalars on the invariant module and
evaluate in the original difference module. -/
def extendScalarsDescendHom : (extendScalars (algebraMap K L) h).obj (D.descend h) ⟶ M :=
  M.restrictToSubmoduleComparison (algebraMap K L) h D.representation.invariants
    (fun _ hv ↦ D.frobenius_mem_invariants hv)
    (fun _ hv ↦ D.frobeniusEquiv_symm_mem_invariants hv)

/-- The comparison sends a pure tensor to the corresponding multiple of the invariant vector. -/
@[simp]
theorem extendScalarsDescendHom_tmul (a : L) (v : (D.descend h).carrier) :
    (D.extendScalarsDescendHom h).hom.f (a ⊗ₜ[K,algebraMap K L] v) = a • (v.val : M.carrier) := by
  unfold extendScalarsDescendHom
  exact M.restrictToSubmoduleComparison_tmul (algebraMap K L) h D.representation.invariants
    (fun _ hv ↦ D.frobenius_mem_invariants hv)
    (fun _ hv ↦ D.frobeniusEquiv_symm_mem_invariants hv) a v

/-- The comparison commutes with equivariant horizontal maps. -/
@[reassoc]
theorem extendScalarsDescendHom_naturality (f : M ⟶ N) (hf : D.IsEquivariant E f) :
    (extendScalars (algebraMap K L) h).map (D.descendMap h E f hf) ≫ E.extendScalarsDescendHom h =
      D.extendScalarsDescendHom h ≫ f := by
  unfold extendScalarsDescendHom
  exact restrictToSubmoduleComparison_naturality (algebraMap K L) h f
    (fun _ hv ↦ D.map_mem_invariants E f hf hv)

open scoped ModuleCat.Algebra in
/-- The comparison is invertible exactly when the inclusion of invariants is a base change. -/
theorem isIso_extendScalarsDescendHom_iff :
    IsIso (D.extendScalarsDescendHom h) ↔
      IsBaseChange L (D.representation.invariants : Submodule K M.carrier).subtype := by
  unfold extendScalarsDescendHom
  exact M.isIso_restrictToSubmoduleComparison_iff h D.representation.invariants
    (fun _ hv ↦ D.frobenius_mem_invariants hv)
    (fun _ hv ↦ D.frobeniusEquiv_symm_mem_invariants hv)

end GaloisDescentData

end CommRing

section Galois

open scoped ModuleCat.Algebra

namespace GaloisDescentData

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  {τ : L ≃+* L} {γ : Gal(L/K) ≃* Gal(L/K)} {M : FrobeniusModuleCat (τ : L →+* L)}
  (D : GaloisDescentData Gal(L/K) K γ M) {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))

/-- Over a Galois extension with compatible coefficient automorphisms, the descent comparison
is an isomorphism exactly when each vector has open stabilizer in the Krull topology. -/
theorem isIso_extendScalarsDescendHom_iff_isSmooth :
    IsIso (D.extendScalarsDescendHom h) ↔ D.representation.IsSmooth := by
  rw [D.isIso_extendScalarsDescendHom_iff h]
  constructor
  · intro hb
    apply GaloisDescent.isSmooth_of_span_invariants_eq_top D.map_smul
    have hspan := hb.span_range_eq_top
    rw [← LinearMap.coe_range, Submodule.range_subtype] at hspan
    exact hspan
  · intro hs
    exact IsBaseChange.iff_liftBaseChange_bijective.mpr
      (GaloisDescent.liftBaseChange_invariants_bijective D.map_smul)

/-- Over a Galois extension with compatible coefficient automorphisms, smooth descent preserves
the rank of a difference module, including in infinite dimension. -/
theorem rank_descend_of_isSmooth (hs : D.representation.IsSmooth) :
    Module.rank K (D.descend h).carrier = Module.rank L M.carrier := by
  have hb := (D.isIso_extendScalarsDescendHom_iff h).mp
    ((D.isIso_extendScalarsDescendHom_iff_isSmooth h).mpr hs)
  rw [descend_carrier]
  exact hb.rank_eq.symm

end GaloisDescentData

end Galois

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L] {τ : L ≃+* L}
  [Finite G] [IsGaloisGroup G K L]

namespace GaloisDescentData

variable {γ : G ≃* G} {M N : FrobeniusModuleCat (τ : L →+* L)}
  (D : GaloisDescentData G K γ M)
  {σ : K ≃+* K}
  (h : (algebraMap K L).comp (σ : K →+* K) = (τ : L →+* L).comp (algebraMap K L))
  (E : GaloisDescentData G K γ N)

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

/-- For a finite Galois group, scalar extension of the invariant module recovers the original
difference module via the comparison map. -/
instance isIso_extendScalarsDescendHom :
    IsIso (D.extendScalarsDescendHom h) :=
  (D.isIso_extendScalarsDescendHom_iff h).mpr
    (IsBaseChange.iff_liftBaseChange_bijective.mpr
      (GaloisDescent.liftBaseChange_invariants_bijective_of_isGaloisGroup D.map_smul))

/-- Extending scalars on the invariant difference module recovers the original module. -/
def descendIso : (extendScalars (algebraMap K L) h).obj (D.descend h) ≅ M :=
  asIso (D.extendScalarsDescendHom h)

/-- The forward map of finite Galois descent is the scalar extension comparison. -/
theorem descendIso_hom : (D.descendIso h).hom = D.extendScalarsDescendHom h :=
  asIso_hom _

/-- The comparison sends a pure tensor to scalar multiplication on invariant vectors. -/
@[simp]
theorem descendIso_hom_tmul (a : L) (v : (D.descend h).carrier) :
    (D.descendIso h).hom.hom.f (a ⊗ₜ[K,algebraMap K L] v) = a • (v.val : M.carrier) := by
  rw [descendIso_hom]
  exact D.extendScalarsDescendHom_tmul h a v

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
  rw [D.descendIso_hom, E.descendIso_hom]
  exact D.extendScalarsDescendHom_naturality h E f hf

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
