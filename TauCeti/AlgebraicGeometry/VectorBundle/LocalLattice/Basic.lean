/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Module.Lattice
import TauCeti.AlgebraicGeometry.Modules.GenericSections
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.Algebra.Module.LinearMap.CompHom
public import TauCeti.Algebra.Category.ModuleCat.FullSubcategory
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Subring
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Local lattices of finite locally free sheaves

For an integral scheme `X` and finite locally free sheaf `E`, `stalkToGenericFiber E x : E_x → E_η`
(over `X.stalkSubringEquiv x`) embeds `E_x` onto a full `X.stalkSubring x`-lattice
`localLattice E x`. Generic-fiber morphisms and isomorphisms extend uniquely iff they map local
lattices into/onto target ones (codimension-one points suffice in dimension `≤ 1`), and dominant
pullbacks push local lattices forward (isomorphisms preserve them).

For a generic isomorphism `g : E_η ≅ F_η`, the inverse image `modifiedLattice g x` of the
target lattice is full in `E_η`. The comparison `g.symm ≪≫ k` of two modifications extends
uniquely to a regular isomorphism exactly when their modified lattices agree at every point.
In dimension at most one it suffices to check codimension-one points. In particular,
modifications with disjoint supports commute up to this unique isomorphism.

Given an identification `e` of the generic fiber with `V`, `modelLattice E e x` transports
`localLattice E x` along `e` so that different bundles can be compared inside `V`.
The uniqueness criteria for `modelLattice` specialize to those for `modifiedLattice` by
taking the coordinates given by the inverse of the generic isomorphism.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry ChangeOfRings TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]

/-! ### Stalk embeddings and local lattices -/

private theorem stalkToGenericFiber_compatible (E : FiniteLocallyFreeSheaf X) (x : X)
    {U V : X.Opens} (i : U ⟶ V) (hx : x ∈ U) (s : Γ(E.obj, V)) :
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    have : Nonempty V := ⟨⟨x, i.le hx⟩⟩
    sectionsToGenericFiber E U (E.obj.val.map i.op s) = sectionsToGenericFiber E V s := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nonempty V := ⟨⟨x, i.le hx⟩⟩
  exact sectionsToGenericFiber_restrict E i s

private def stalkToGenericFiberLinear (E : FiniteLocallyFreeSheaf X) (x : X) :
    let := Module.compHom ((genericFiber X).obj E).obj (X.stalkSubringEquiv x).toRingHom
    E.obj.presheaf.stalk x →ₗ[X.presheaf.stalk x] ((genericFiber X).obj E).obj :=
  let := Module.compHom ((genericFiber X).obj E).obj (X.stalkSubringEquiv x).toRingHom
  E.obj.val.stalkLiftCommRing (S := X.presheaf) x (fun U hx ↦
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    (sectionsToGenericFiber E U).toAddMonoidHom)
      (stalkToGenericFiber_compatible E x) (fun U hx r s ↦ by
        have : Nonempty U := ⟨⟨x, hx⟩⟩
        refine ((sectionsToGenericFiber E U).map_smulₛₗ r s).trans ?_
        exact congrArg (· • _) (X.coe_stalkSubringEquiv_germ hx r).symm)

/-- The canonical map `E_x → E_η`, semilinear over `X.stalkSubringEquiv x`. -/
def stalkToGenericFiber (E : FiniteLocallyFreeSheaf X) (x : X) :
    E.obj.presheaf.stalk x →ₛₗ[(X.stalkSubringEquiv x : X.presheaf.stalk x →+* X.stalkSubring x)]
      ((genericFiber X).obj E).obj :=
  let := Module.compHom ((genericFiber X).obj E).obj (X.stalkSubringEquiv x).toRingHom
  (stalkToGenericFiberLinear E x).toSemilinearMapOfCompHom (fun _ _ ↦ rfl)

private theorem stalkToGenericFiber_apply (E : FiniteLocallyFreeSheaf X) (x : X)
    (m : E.obj.presheaf.stalk x) :
    stalkToGenericFiber E x m = stalkToGenericFiberLinear E x m := by
  let := Module.compHom ((genericFiber X).obj E).obj (X.stalkSubringEquiv x).toRingHom
  unfold stalkToGenericFiber
  exact congrFun (LinearMap.coe_toSemilinearMapOfCompHom (stalkToGenericFiberLinear E x) _) m

/-- On germs over `U ∋ x`, `stalkToGenericFiber` agrees with `sectionsToGenericFiber`. -/
@[simp]
theorem stalkToGenericFiber_germ (E : FiniteLocallyFreeSheaf X) (x : X)
    (U : X.Opens) [Nonempty U] (hx : x ∈ U) (s : Γ(E.obj, U)) :
    stalkToGenericFiber E x (E.obj.presheaf.germ U x hx s) = sectionsToGenericFiber E U s := by
  let := Module.compHom ((genericFiber X).obj E).obj (X.stalkSubringEquiv x).toRingHom
  rw [stalkToGenericFiber_apply, stalkToGenericFiberLinear]
  exact (E.obj.val.stalkLiftCommRing_germ (S := X.presheaf) x _
    (stalkToGenericFiber_compatible E x) _ U hx s).trans
      (congrFun (LinearMap.toAddMonoidHom_coe (sectionsToGenericFiber E U)) s)

/-- `stalkToGenericFiber` is natural in morphisms of finite locally free sheaves. -/
@[simp]
theorem stalkToGenericFiber_naturality {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F)
    (x : X) (m : E.obj.presheaf.stalk x) :
    stalkToGenericFiber F x (φ.hom.stalkₗ x m) =
      ((genericFiber X).map φ).hom (stalkToGenericFiber E x m) := by
  obtain ⟨U, hxU, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [Scheme.Modules.Hom.stalkₗ_germ, stalkToGenericFiber_germ, stalkToGenericFiber_germ,
    sectionsToGenericFiber_naturality]

/-- The map `stalkToGenericFiber E x : E_x → E_η` is injective. -/
theorem stalkToGenericFiber_injective (E : FiniteLocallyFreeSheaf X) (x : X) :
    Function.Injective (stalkToGenericFiber E x) := by
  rw [injective_iff_map_eq_zero]; intro m hm
  obtain ⟨U, hxU, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  rw [stalkToGenericFiber_germ] at hm
  have hs : s = 0 := sectionsToGenericFiber_injective E U (hm.trans (map_zero _).symm)
  rw [hs, map_zero]

/-- The image of `stalkToGenericFiber E x` spans the generic fiber over `k(X)`. -/
theorem span_range_stalkToGenericFiber_eq_top (E : FiniteLocallyFreeSheaf X) (x : X) :
    Submodule.span X.functionField (Set.range (stalkToGenericFiber E x)) = ⊤ := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  refine top_unique fun v _ ↦ Submodule.span_mono ?_
    (span_range_sectionsToGenericFiber_eq_top E U hU ▸ Submodule.mem_top)
  rintro _ ⟨s, rfl⟩
  exact ⟨E.obj.presheaf.germ U x hxU s, stalkToGenericFiber_germ E x U hxU s⟩

/-- The *local lattice* of a finite locally free sheaf `E` at a point `x : X`: the image of the
stalk `E_x` inside the generic fiber `E_η`, as an `X.stalkSubring x`-submodule. -/
def localLattice (E : FiniteLocallyFreeSheaf X) (x : X) :
    Submodule (X.stalkSubring x) ((genericFiber X).obj E).obj :=
  LinearMap.range (stalkToGenericFiber E x)

theorem localLattice_def (E : FiniteLocallyFreeSheaf X) (x : X) :
    localLattice E x = LinearMap.range (stalkToGenericFiber E x) := (rfl)

/-- A vector lies in `localLattice E x` iff it is in the range of `stalkToGenericFiber E x`. -/
@[simp]
theorem mem_localLattice_iff (E : FiniteLocallyFreeSheaf X) (x : X)
    (v : ((genericFiber X).obj E).obj) :
    v ∈ localLattice E x ↔ ∃ m : E.obj.presheaf.stalk x, stalkToGenericFiber E x m = v :=
  by rw [localLattice_def, LinearMap.mem_range]

/-- Every regular section on `U ∋ x` lies in `localLattice E x`. -/
theorem sectionsToGenericFiber_mem_localLattice (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    [Nonempty U] {x : X} (hx : x ∈ U) (s : Γ(E.obj, U)) :
    sectionsToGenericFiber E U s ∈ localLattice E x :=
  ⟨E.obj.presheaf.germ U x hx s, stalkToGenericFiber_germ E x U hx s⟩

/-- A generic vector comes from a section on a nonempty open `U` iff it lies in the local
lattice at every point of `U`. -/
theorem mem_range_sectionsToGenericFiber_iff (E : FiniteLocallyFreeSheaf X) (U : X.Opens)
    [Nonempty U] (v : ((genericFiber X).obj E).obj) :
    v ∈ Set.range (sectionsToGenericFiber E U) ↔ ∀ x ∈ U, v ∈ localLattice E x :=
  E.obj.mem_range_sections_iff_forall_mem_range_stalk
    (fun V _ ↦ sectionsToGenericFiber E V) (fun x ↦ stalkToGenericFiber E x)
    (fun V _ ↦ sectionsToGenericFiber_injective E V) (stalkToGenericFiber_germ E) v

/-- The generic fiber is torsion-free over the image of each stalk. -/
instance isTorsionFree_genericFiber (E : FiniteLocallyFreeSheaf X) (x : X) :
    Module.IsTorsionFree (X.stalkSubring x) ((genericFiber X).obj E).obj :=
  Module.IsTorsionFree.trans_faithfulSMul (X.stalkSubring x) X.functionField
    ((genericFiber X).obj E).obj

/-- Every local lattice of a finite locally free sheaf is a full lattice in the generic fiber. -/
instance isFullLattice_localLattice (E : FiniteLocallyFreeSheaf X) (x : X) :
    (localLattice E x).IsFullLattice X.functionField := by
  have hfg : (localLattice E x).FG := Submodule.fg_range (stalkToGenericFiber E x)
  exact { toIsLattice := Submodule.IsLattice.of_fg X.functionField hfg
          span_eq_top := span_range_stalkToGenericFiber_eq_top E x }

/-- A regular morphism maps each local lattice into the target local lattice. -/
theorem genericFiber_map_mem_localLattice {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) (x : X)
    {v : ((genericFiber X).obj E).obj} (hv : v ∈ localLattice E x) :
    ((genericFiber X).map φ).hom v ∈ localLattice F x := by
  obtain ⟨m, rfl⟩ := hv; exact ⟨φ.hom.stalkₗ x m, stalkToGenericFiber_naturality φ x m⟩

/-- An isomorphism maps each local lattice onto the target local lattice. -/
theorem map_localLattice_eq_of_iso {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) (x : X) :
    (localLattice E x).map
        (((genericFiber X).map e.hom).hom.hom.restrictScalars (X.stalkSubring x)) =
      localLattice F x := by
  apply (ModuleCat.fullSubcategory_map_submodule_eq_iff ((genericFiber X).mapIso e) _ _).mpr
  rw [Functor.mapIso_hom, Functor.mapIso_inv]
  exact ⟨fun _ ↦ genericFiber_map_mem_localLattice e.hom x,
    fun _ ↦ genericFiber_map_mem_localLattice e.inv x⟩

/-- Generators of the sections on an affine neighbourhood span the local lattice. -/
theorem localLattice_eq_span_of_span_eq_top (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    [Nonempty U] (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) {I : Type*}
    (e : I → Γ(E.obj, U)) (he : Submodule.span Γ(X, U) (Set.range e) = ⊤) :
    localLattice E x =
      Submodule.span (X.stalkSubring x)
        (Set.range fun i ↦ sectionsToGenericFiber E U (e i)) := by
  let y : U := ⟨x, hx⟩
  let := X.presheaf.algebra_section_stalk y
  let := E.obj.moduleSectionStalk y
  let := E.obj.isScalarTower_sectionStalk y
  have := hU.isLocalization_stalk y
  have := E.obj.isLocalizedModule_germₗ y hU
  have h := span_eq_top_of_isLocalizedModule (X.presheaf.stalk x)
    (hU.primeIdealOf y).asIdeal.primeCompl (E.obj.germₗ y) he
  rw [localLattice_def, LinearMap.range_eq_map, ← h, Submodule.map_span,
    ← Set.range_comp, ← Set.range_comp]
  congr 2
  funext i
  exact (congrArg (stalkToGenericFiber E x) (E.obj.germₗ_apply y (e i))).trans
    (stalkToGenericFiber_germ E x U hx (e i))

/-- At a point of coheight zero, the local lattice is the entire generic fiber. -/
theorem localLattice_eq_top_of_coheight_eq_zero (E : FiniteLocallyFreeSheaf X) {x : X}
    (hx : Order.coheight x = 0) : localLattice E x = ⊤ :=
  X.fullLattice_eq_top_of_coheight_eq_zero hx _

@[simp]
theorem localLattice_genericPoint (E : FiniteLocallyFreeSheaf X) :
    E.localLattice (genericPoint X) = ⊤ :=
  E.localLattice_eq_top_of_coheight_eq_zero (Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint)

section
open Module
variable (E : FiniteLocallyFreeSheaf X)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Local lattices are free over the stalk subring, giving bases adapted to a point. -/
instance free_localLattice (x : X) : Module.Free (X.stalkSubring x) (E.localLattice x) := by
  rw [localLattice_def]
  exact Module.Free.of_equiv (LinearEquiv.ofInjective _ (E.stalkToGenericFiber_injective x))

variable {ι : Type*}

/-- At any point a given generic basis can be replaced by one spanning the local lattice. -/
theorem exists_basis_localLattice_eq_span (x : X)
    (b : Basis ι X.functionField ((genericFiber X).obj E).obj) :
    ∃ c : Basis ι X.functionField ((genericFiber X).obj E).obj,
      E.localLattice x = Submodule.span (X.stalkSubring x) (Set.range c) := by
  exact (E.localLattice x).exists_basis_eq_span b

end

section
variable (E : FiniteLocallyFreeSheaf X)

private def genericStalkLinear :
    E.obj.presheaf.stalk (genericPoint X) →ₗ[X.functionField] ((genericFiber X).obj E).obj :=
  (E.stalkToGenericFiber (genericPoint X)).toLinearMapOfCompHom fun a v ↦ by
    rw [RingHom.coe_coe, Subring.smul_def, Scheme.coe_stalkSubringEquiv_genericPoint]

/-- The generic stalk as a vector space over the function field identifies with
the generic fiber defined by pullback. -/
def genericStalkEquiv :
    E.obj.presheaf.stalk (genericPoint X) ≃ₗ[X.functionField] ((genericFiber X).obj E).obj :=
  LinearEquiv.ofBijective (genericStalkLinear E) (by
    rw [genericStalkLinear, LinearMap.coe_toLinearMapOfCompHom]
    refine ⟨E.stalkToGenericFiber_injective _, ?_⟩
    apply LinearMap.range_eq_top.mp
    rw [← localLattice_def]
    exact E.localLattice_eq_top_of_coheight_eq_zero (Order.coheight_eq_zero.mpr
      TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint))

@[simp] theorem genericStalkEquiv_apply (v : E.obj.presheaf.stalk (genericPoint X)) :
    E.genericStalkEquiv v = E.stalkToGenericFiber (genericPoint X) v := by
  rw [genericStalkEquiv, LinearEquiv.ofBijective_apply, genericStalkLinear,
    LinearMap.coe_toLinearMapOfCompHom]

@[simp] theorem genericStalkEquiv_symm_stalkToGenericFiber
    (v : E.obj.presheaf.stalk (genericPoint X)) :
    E.genericStalkEquiv.symm (E.stalkToGenericFiber (genericPoint X) v) = v :=
  by rw [← E.genericStalkEquiv_apply, LinearEquiv.symm_apply_apply]

theorem genericStalkEquiv_germ (U : X.Opens) [Nonempty U]
    (s : Γ(E.obj, U)) :
    E.genericStalkEquiv (E.obj.presheaf.germ U _ (Scheme.genericPoint_mem U) s) =
      E.sectionsToGenericFiber U s :=
  by rw [genericStalkEquiv_apply, stalkToGenericFiber_germ]

@[simp] theorem genericStalkEquiv_symm_sectionsToGenericFiber (U : X.Opens) [Nonempty U]
    (s : Γ(E.obj, U)) :
    E.genericStalkEquiv.symm (E.sectionsToGenericFiber U s) =
      E.obj.presheaf.germ U _ (Scheme.genericPoint_mem U) s := by
  rw [← E.genericStalkEquiv_germ, LinearEquiv.symm_apply_apply]

/-- The generic stalk identification intertwines the stalk and generic fiber maps. -/
theorem genericStalkEquiv_naturality {A B : FiniteLocallyFreeSheaf X} (g : A ⟶ B) :
    ((genericFiber X).map g).hom.hom ∘ₗ A.genericStalkEquiv.toLinearMap =
      B.genericStalkEquiv.toLinearMap ∘ₗ
        PresheafOfModules.stalkMapCommRing (S := X.presheaf) (genericPoint X) g.hom.val := by
  ext x
  rw [← Scheme.Modules.Hom.stalkₗ_eq_stalkMapCommRing]
  -- The second composite is over the stalk at the generic point, definitionally the
  -- function field. This identification keeps comp_apply from rewriting both sides.
  change ((genericFiber X).map g).hom.hom (A.genericStalkEquiv x) =
    B.genericStalkEquiv (g.hom.stalkₗ (genericPoint X) x)
  rw [genericStalkEquiv_apply, genericStalkEquiv_apply]
  exact (stalkToGenericFiber_naturality g (genericPoint X) x).symm

/-- Surjectivity on generic fibers makes the generic stalk of the cokernel trivial. -/
theorem subsingleton_generic_stalk_cokernel {A B : FiniteLocallyFreeSheaf X} (φ : A ⟶ B)
    (hφ : Function.Surjective ((genericFiber X).map φ).hom) :
    Subsingleton ((cokernel φ.hom).presheaf.stalk (genericPoint X)) := by
  apply φ.hom.subsingleton_stalk_cokernel_of_surjective_stalkₗ
  intro v
  obtain ⟨w, hw⟩ := hφ (B.genericStalkEquiv v)
  obtain ⟨m, hm⟩ := A.genericStalkEquiv.surjective w
  refine ⟨m, B.genericStalkEquiv.injective ?_⟩
  rw [genericStalkEquiv_apply, stalkToGenericFiber_naturality, ← genericStalkEquiv_apply, hm]
  exact hw

/-- Every generic vector is represented by a section on some nonempty open. -/
theorem exists_sectionsToGenericFiber (v : ((genericFiber X).obj E).obj) :
    ∃ (U : X.Opens) (_ : Nonempty U) (s : Γ(E.obj, U)), E.sectionsToGenericFiber U s = v := by
  obtain ⟨m, rfl⟩ := E.genericStalkEquiv.surjective v
  obtain ⟨U, hx, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  have hU : Nonempty U := ⟨⟨_, hx⟩⟩
  exact ⟨U, hU, s, E.genericStalkEquiv_germ U s |>.symm⟩

end

/-! ### Regular extension and isomorphism criteria -/

/-- Gluing lifts of `f(s)` over a nonempty open `U`. -/
private lemma exists_section_of_forall_maps_localLattice {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F)
    (hf : ∀ x : X, ∀ v ∈ localLattice E x, f.hom v ∈ localLattice F x)
    {U : X.Opens} [Nonempty U] (s : Γ(E.obj, U)) :
    ∃ t : Γ(F.obj, U), sectionsToGenericFiber F U t = f.hom (sectionsToGenericFiber E U s) := by
  apply (mem_range_sectionsToGenericFiber_iff F U _).mpr
  exact fun x hx ↦ hf x _ (sectionsToGenericFiber_mem_localLattice E hx s)

private lemma exists_hom_of_genericFiberMap {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F)
    (hf : ∀ x : X, ∀ v ∈ localLattice E x, f.hom v ∈ localLattice F x) :
    ∃ φ : E ⟶ F, ∀ (U : X.Opens) [Nonempty U] (s : Γ(E.obj, U)),
      sectionsToGenericFiber F U (φ.hom.app U s) = f.hom (sectionsToGenericFiber E U s) := by
  have hsec (U : X.Opens) (s : Γ(E.obj, U)) :
      ∃ t : Γ(F.obj, U),
        ∀ _ : Nonempty U, sectionsToGenericFiber F U t = f.hom (sectionsToGenericFiber E U s) := by
    rcases isEmpty_or_nonempty U with hU | _
    · exact ⟨0, fun hne ↦ (hU.false hne.some).elim⟩
    · obtain ⟨t, ht⟩ := exists_section_of_forall_maps_localLattice f hf s; exact ⟨t, fun _ ↦ ht⟩
  let appFun (U : X.Opens) (s : Γ(E.obj, U)) : Γ(F.obj, U) := (hsec U s).choose
  have happ (U : X.Opens) (hU : Nonempty U) (s : Γ(E.obj, U)) := (hsec U s).choose_spec hU
  refine ⟨ObjectProperty.homMk ⟨{
    app U := ModuleCat.ofHom
      { toFun := appFun U.unop
        map_add' (s₁ s₂ : Γ(E.obj, U.unop)) := by
          exact section_ext_of_genericFiber F U.unop fun hU ↦
            (happ U.unop hU (s₁ + s₂)).trans <| by
              -- The chosen sections in happ are the values of appFun by definition.
              rw [map_add, map_add, ← happ U.unop hU s₁, ← happ U.unop hU s₂, ← map_add]; rfl
        map_smul' (r : Γ(X, U.unop)) (s : Γ(E.obj, U.unop)) := by
          exact section_ext_of_genericFiber F U.unop fun hU ↦ by
            -- Restricting scalars leaves the underlying sections unchanged.
            change sectionsToGenericFiber F U.unop (appFun U.unop (r • s)) =
              sectionsToGenericFiber F U.unop (r • appFun U.unop s)
            rw [happ U.unop hU, (sectionsToGenericFiber E U.unop).map_smulₛₗ, map_smul,
              (sectionsToGenericFiber F U.unop).map_smulₛₗ, happ U.unop hU] }
    naturality {U V} i := by
      ext (s : Γ(E.obj, U.unop))
      refine section_ext_of_genericFiber F V.unop fun hV ↦ ?_
      have hU : Nonempty U.unop := ⟨⟨hV.some.val, i.unop.le hV.some.property⟩⟩
      -- A module presheaf restriction acts on the underlying sections.
      change sectionsToGenericFiber F V.unop (appFun V.unop (E.obj.presheaf.map i.unop.op s)) =
        sectionsToGenericFiber F V.unop (F.obj.presheaf.map i.unop.op (appFun U.unop s))
      rw [sectionsToGenericFiber_restrict F i.unop, happ U.unop hU, happ V.unop hV,
        sectionsToGenericFiber_restrict E i.unop] }⟩, fun U hU s ↦ happ U hU s⟩

/-- A generic-fiber morphism extends uniquely to a bundle morphism iff it preserves local
lattices at every point `x : X`. -/
theorem existsUnique_genericFiber_map_eq_iff_forall_point {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    (∃! φ : E ⟶ F, (genericFiber X).map φ = f) ↔
      ∀ x : X, ∀ v ∈ localLattice E x, f.hom v ∈ localLattice F x := by
  refine ⟨fun ⟨φ, hφ, _⟩ x v hv ↦ hφ ▸ genericFiber_map_mem_localLattice φ x hv, fun hf ↦ ?_⟩
  obtain ⟨φ, happ⟩ := exists_hom_of_genericFiberMap f hf
  have hmap : (genericFiber X).map φ = f := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext
    obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := genericPoint X) (U := ⊤) trivial
    have : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
    apply LinearMap.ext_on_range (span_range_sectionsToGenericFiber_eq_top E U hU)
    intro s
    exact (sectionsToGenericFiber_naturality φ U s).symm.trans (happ U s)
  exact ⟨φ, hmap, fun ψ hψ ↦ (genericFiber X).map_injective (hψ.trans hmap.symm)⟩

/-- In dimension at most one, a generic-fiber morphism extends uniquely to a bundle morphism iff it
preserves codimension-one local lattices. -/
theorem existsUnique_genericFiber_map_eq_iff_forall_codimensionOnePoint
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    {E F : FiniteLocallyFreeSheaf X} (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    (∃! φ : E ⟶ F, (genericFiber X).map φ = f) ↔
      ∀ p : CodimensionOnePoint X, ∀ v ∈ localLattice E (p : X),
        f.hom v ∈ localLattice F (p : X) := by
  rw [existsUnique_genericFiber_map_eq_iff_forall_point]
  refine CodimensionOnePoint.forall_iff_of_coheight_le_one hX _ fun x hx v _ ↦ ?_
  rw [localLattice_eq_top_of_coheight_eq_zero F hx]
  exact Submodule.mem_top

/-- A generic-fiber isomorphism extends uniquely to a bundle isomorphism iff it maps each local
lattice onto the target local lattice. -/
theorem existsUnique_genericFiber_mapIso_eq_iff_forall_point {E F : FiniteLocallyFreeSheaf X}
    (e : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (∃! φ : E ≅ F, (genericFiber X).mapIso φ = e) ↔
      ∀ x : X,
        (localLattice E x).map (e.hom.hom.hom.restrictScalars (X.stalkSubring x)) =
          localLattice F x := by
  refine ⟨fun ⟨φ, hφ, _⟩ x ↦ hφ ▸ map_localLattice_eq_of_iso φ x, fun he ↦ ?_⟩
  have h x := (ModuleCat.fullSubcategory_map_submodule_eq_iff e _ _).mp (he x)
  have hhom := fun x ↦ (h x).1
  have hinv := fun x ↦ (h x).2
  obtain ⟨φ, hφ, -⟩ := (existsUnique_genericFiber_map_eq_iff_forall_point e.hom).mpr hhom
  obtain ⟨ψ, hψ, -⟩ := (existsUnique_genericFiber_map_eq_iff_forall_point e.inv).mpr hinv
  refine ⟨⟨φ, ψ, (genericFiber X).map_injective (by simp [hφ, hψ]),
    (genericFiber X).map_injective (by simp [hφ, hψ])⟩, Iso.ext hφ, fun iso' hiso' ↦ Iso.ext <|
      (genericFiber X).map_injective <| by
        rw [← Functor.mapIso_hom, hiso', hφ]⟩

/-- In dimension at most one, a generic-fiber isomorphism extends uniquely to a bundle isomorphism
iff it maps each codimension-one local lattice onto the target one. -/
theorem existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint
    (hX : ∀ y : X, Order.coheight y ≤ 1)
    {E F : FiniteLocallyFreeSheaf X} (e : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (∃! φ : E ≅ F, (genericFiber X).mapIso φ = e) ↔
      ∀ p : CodimensionOnePoint X,
        (localLattice E (p : X)).map (e.hom.hom.hom.restrictScalars (X.stalkSubring (p : X))) =
          localLattice F (p : X) := by
  rw [existsUnique_genericFiber_mapIso_eq_iff_forall_point]
  refine CodimensionOnePoint.forall_iff_of_coheight_le_one hX _ fun x hx ↦ ?_
  rw [localLattice_eq_top_of_coheight_eq_zero E hx, localLattice_eq_top_of_coheight_eq_zero F hx,
    ModuleCat.fullSubcategory_map_submodule_eq_iff]
  simp

/-! ### Pullback of local lattices -/

/-- A dominant pullback carries `localLattice E (g y)` into `localLattice (g^* E) y`. -/
theorem pullbackGenericSemilinear_mem_localLattice {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X)
    [IsDominant g] (E : FiniteLocallyFreeSheaf X) (y : Y)
    {v : ((genericFiber X).obj E).obj} (hv : v ∈ localLattice E (g y)) :
    pullbackGenericSemilinear g E v ∈ localLattice ((pullback g).obj E) y := by
  obtain ⟨m, rfl⟩ := hv
  obtain ⟨U, hyU, s, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨g y, hyU⟩⟩
  have hyV : y ∈ g ⁻¹ᵁ U := hyU
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨y, hyV⟩⟩
  rw [stalkToGenericFiber_germ, ← sectionsToGenericFiber_pullbackSectionsLE g E le_rfl s]
  exact sectionsToGenericFiber_mem_localLattice _ hyV _

/-- For a dominant morphism the pulled-back local lattice is generated over the target
stalk subring by the image of the source lattice. -/
theorem localLattice_pullback_eq_span {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X)
    [IsDominant g] (E : FiniteLocallyFreeSheaf X) (y : Y) :
    localLattice ((pullback g).obj E) y = Submodule.span (Y.stalkSubring y)
      (pullbackGenericSemilinear g E '' (localLattice E (g y) : Set _)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := g y) (U := ⊤) trivial
    obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := g ⁻¹ᵁ U) hyU
    have : Nonempty U := ⟨⟨g y, hyU⟩⟩
    have : Nonempty V := ⟨⟨y, hyV⟩⟩
    let F := (pullback g).obj E
    let α := eqToHom (pullback_obj_obj g E).symm
    let := (g.appLE U V hVU).hom.toAlgebra
    let := Module.compHom Γ(F.obj, V) (algebraMap Γ(X, U) Γ(Y, V))
    have : IsScalarTower Γ(X, U) Γ(Y, V) Γ(F.obj, V) := .of_algebraMap_smul fun _ _ ↦ rfl
    let φ := g.appPullbackSectionsLEₗ E.obj α hVU (fun _ ↦ rfl)
    have hbc : IsBaseChange Γ(Y, V) φ :=
      g.isBaseChange_app_pullbackSectionsLE_of_isIso E.obj α hU hV hVU
        (fun _ ↦ rfl) φ (g.appPullbackSectionsLEₗ_apply E.obj α hVU _)
    rw [localLattice_eq_span_of_span_eq_top F hV hyV φ hbc.span_range_eq_top]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    dsimp only [φ]
    rw [g.appPullbackSectionsLEₗ_apply E.obj α hVU _ s]
    exact Submodule.subset_span ⟨_, sectionsToGenericFiber_mem_localLattice E hyU s,
      (sectionsToGenericFiber_pullbackSectionsLE g E hVU s).symm⟩
  · rintro _ ⟨_, hv, rfl⟩
    exact pullbackGenericSemilinear_mem_localLattice g E y hv

/-- `pullbackGenericSemilinear e.hom E` restricted to `Scheme.stalkSubringEquivOfIso e y`. -/
def pullbackGenericSemilinearStalkOfIso {Y : Scheme.{u}} [IsIntegral Y] (e : Y ≅ X)
    (E : FiniteLocallyFreeSheaf X) (y : Y) :
    ((genericFiber X).obj E).obj →ₛₗ[(Scheme.stalkSubringEquivOfIso e y :
      X.stalkSubring (e.hom y) →+* Y.stalkSubring y)]
      ((genericFiber Y).obj ((pullback e.hom).obj E)).obj where
  toFun := pullbackGenericSemilinear e.hom E
  map_add' := map_add _
  map_smul' a v :=
    ((pullbackGenericSemilinear e.hom E).map_smulₛₗ (a : X.functionField) v).trans
      (congrArg (· • _) (Scheme.coe_stalkSubringEquivOfIso_apply e y a).symm)

/-- Restricting scalars on the pullback map leaves its value unchanged. -/
@[simp] theorem pullbackGenericSemilinearStalkOfIso_apply {Y : Scheme.{u}} [IsIntegral Y]
    (e : Y ≅ X) (E : FiniteLocallyFreeSheaf X) (y : Y) (v : ((genericFiber X).obj E).obj) :
    pullbackGenericSemilinearStalkOfIso e E y v = pullbackGenericSemilinear e.hom E v :=
  (rfl)

/-- For `e : Y ≅ X`, `localLattice (e^* E) y` is the image of `localLattice E (e.hom y)`. -/
theorem localLattice_pullback_of_iso {Y : Scheme.{u}} [IsIntegral Y] (e : Y ≅ X)
    (E : FiniteLocallyFreeSheaf X) (y : Y) :
    localLattice ((pullback e.hom).obj E) y =
      (localLattice E (e.hom y)).map (pullbackGenericSemilinearStalkOfIso e E y) := by
  rw [localLattice_pullback_eq_span]
  have he : ⇑(pullbackGenericSemilinear e.hom E) = ⇑(pullbackGenericSemilinearStalkOfIso e E y) :=
    funext fun v ↦ (pullbackGenericSemilinearStalkOfIso_apply e E y v).symm
  rw [he, ← Submodule.map_span, Submodule.span_eq]

/-- Membership in `localLattice (e^* E) y` for an isomorphism `e : Y ≅ X`. -/
theorem mem_localLattice_pullback_iff_of_iso {Y : Scheme.{u}} [IsIntegral Y] (e : Y ≅ X)
    (E : FiniteLocallyFreeSheaf X) (y : Y)
    (w : ((genericFiber Y).obj ((pullback e.hom).obj E)).obj) :
    w ∈ localLattice ((pullback e.hom).obj E) y ↔
      ∃ v ∈ localLattice E (e.hom y), pullbackGenericSemilinear e.hom E v = w := by
  simp only [localLattice_pullback_of_iso, Submodule.mem_map,
    pullbackGenericSemilinearStalkOfIso_apply]

/-! ### Local lattices in chosen rational coordinates -/

section Model

variable (E : FiniteLocallyFreeSheaf X)
variable {V : Type*} [AddCommGroup V] [Module X.functionField V]
  (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V)

/-- For a bundle `E` with generic fiber identified with `V` by `e`, the image of
`E.localLattice x` in `V` as an `X.stalkSubring x`-submodule. -/
def modelLattice (x : X) : Submodule (X.stalkSubring x) V :=
  (E.localLattice x).map (e.restrictScalars (X.stalkSubring x)).toLinearMap

theorem modelLattice_def (x : X) :
    modelLattice E e x =
      (E.localLattice x).map (e.restrictScalars (X.stalkSubring x)).toLinearMap := (rfl)

@[simp]
theorem modelLattice_refl (x : X) :
    modelLattice E (LinearEquiv.refl _ _) x = E.localLattice x := by
  rw [modelLattice_def]
  exact Submodule.map_id _

/-- A second change of rational coordinates transports the model lattice by its
restriction to the local ring. -/
theorem modelLattice_trans {W : Type*} [AddCommGroup W] [Module X.functionField W]
    (g : V ≃ₗ[X.functionField] W) (x : X) :
    modelLattice E (e.trans g) x =
      (modelLattice E e x).map (g.restrictScalars (X.stalkSubring x)).toLinearMap := by
  rw [modelLattice_def, modelLattice_def, LinearEquiv.restrictScalars_toLinearMap,
    LinearEquiv.coe_trans, LinearMap.restrictScalars_comp, Submodule.map_comp,
    LinearEquiv.restrictScalars_toLinearMap, LinearEquiv.restrictScalars_toLinearMap]

/-- Membership in transported coordinates can be checked in the source lattice. -/
@[simp]
theorem mem_modelLattice_iff (x : X) (v : V) :
    v ∈ modelLattice E e x ↔ e.symm v ∈ E.localLattice x := by
  rw [modelLattice_def, Submodule.mem_map_equiv, LinearEquiv.symm_restrictScalars,
    LinearEquiv.restrictScalars_apply]

instance isFullLattice_modelLattice (x : X) :
    (modelLattice E e x).IsFullLattice X.functionField :=
  Submodule.IsFullLattice.map (E.localLattice x) e

instance free_modelLattice (x : X) : Module.Free (X.stalkSubring x) (modelLattice E e x) :=
  Module.Free.of_equiv ((E.localLattice x).equivMapOfInjective
    (e.restrictScalars (X.stalkSubring x)).toLinearMap e.injective)

/-- At the generic point the lattice imposes no condition. -/
@[simp]
theorem modelLattice_genericPoint : modelLattice E e (genericPoint X) = ⊤ :=
  X.fullLattice_eq_top_of_coheight_eq_zero
    (Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint) _

include e in
/-- Change rational coordinates so that a prescribed full lattice is realized
at a given point when the lattice is free. -/
theorem exists_modelLattice_eq (x : X)
    (M : Submodule (X.stalkSubring x) V) [M.IsFullLattice X.functionField]
    [Module.Free (X.stalkSubring x) M] :
    ∃ f : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] V, modelLattice E f x = M := by
  obtain ⟨g⟩ := Submodule.nonempty_linearEquiv_of_isFullLattice X.functionField
    (modelLattice E e x) M
  refine ⟨e.trans (g.extendOfIsFullLattice (K := X.functionField)), ?_⟩
  rw [modelLattice_trans]
  exact g.extendOfIsFullLattice_map (K := X.functionField)

end Model

section Comparison

variable {F H : FiniteLocallyFreeSheaf X} {V : Type*} [AddCommGroup V] [Module X.functionField V]
    (f : ((genericFiber X).obj F).obj ≃ₗ[X.functionField] V)
    (k : ((genericFiber X).obj H).obj ≃ₗ[X.functionField] V)

/-- The rational comparison carries one local lattice onto the other exactly when their
images in the common vector space agree. -/
theorem map_localLattice_eq_iff_modelLattice_eq (x : X) :
    (F.localLattice x).map ((f.trans k.symm).restrictScalars (X.stalkSubring x)).toLinearMap =
      H.localLattice x ↔ modelLattice F f x = modelLattice H k x := by
  refine (Submodule.map_injective_of_injective
    (k.restrictScalars (X.stalkSubring x)).injective).eq_iff.symm.trans ?_
  have he : (f.trans k.symm).trans k = f := LinearEquiv.symm_trans_cancel_right k f
  rw [← modelLattice_def, ← modelLattice_def, ← modelLattice_trans, he]

/-- Two bundle models of the same rational vector space are uniquely isomorphic over
that space exactly when they prescribe the same lattice at every point. -/
theorem existsUnique_genericFiber_mapIso_eq_iff_forall_modelLattice_eq :
    (∃! φ : F ≅ H, (genericFiber X).mapIso φ =
      ObjectProperty.isoMk _ (f.trans k.symm).toModuleIso) ↔
      ∀ x : X, modelLattice F f x = modelLattice H k x := by
  rw [existsUnique_genericFiber_mapIso_eq_iff_forall_point]
  simp_rw [ModuleCat.fullSubcategory_isoMk_restrictScalars, map_localLattice_eq_iff_modelLattice_eq]

/-- In dimension at most one, equality of the model lattices in codimension one suffices. -/
theorem existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint_modelLattice_eq
    (hX : ∀ y : X, Order.coheight y ≤ 1) :
    (∃! φ : F ≅ H, (genericFiber X).mapIso φ =
      ObjectProperty.isoMk _ (f.trans k.symm).toModuleIso) ↔
      ∀ p : CodimensionOnePoint X, modelLattice F f p = modelLattice H k p := by
  rw [existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint hX]
  simp_rw [ModuleCat.fullSubcategory_isoMk_restrictScalars, map_localLattice_eq_iff_modelLattice_eq]

end Comparison

section Modification

variable {E F H : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F)

/-- The target lattice `F.localLattice x` transported by `g.inv` to the source generic fiber.
It consists of the vectors whose images under `g.hom` belong to `F.localLattice x`. -/
def modifiedLattice (x : X) :
    Submodule (X.stalkSubring x) ((genericFiber X).obj E).obj :=
  modelLattice F (((finiteProjectiveModules _).ι.mapIso g.symm).toLinearEquiv) x

theorem modifiedLattice_eq_modelLattice (x : X) :
    modifiedLattice g x =
      modelLattice F (((finiteProjectiveModules _).ι.mapIso g.symm).toLinearEquiv) x := (rfl)

theorem modifiedLattice_def (x : X) :
    modifiedLattice g x =
      (F.localLattice x).map (g.inv.hom.hom.restrictScalars (X.stalkSubring x)) := by
  rw [modifiedLattice_eq_modelLattice, modelLattice_def,
    ModuleCat.fullSubcategory_toLinearEquiv_restrictScalars, Iso.symm_hom]

/-- The modified lattice as the image of the target lattice under the inverse gauge. -/
theorem coe_modifiedLattice (x : X) :
    (modifiedLattice g x : Set _) = g.inv.hom '' (F.localLattice x : Set _) := by
  rw [modifiedLattice_def, Submodule.map_coe, LinearMap.coe_restrictScalars]

/-- The modified lattice remains full in the original generic fiber. -/
instance isFullLattice_modifiedLattice (x : X) :
    (modifiedLattice g x).IsFullLattice X.functionField := by
  rw [modifiedLattice_eq_modelLattice]
  infer_instance

@[simp] theorem mem_modifiedLattice_iff (x : X) (v : ((genericFiber X).obj E).obj) :
    v ∈ modifiedLattice g x ↔ g.hom.hom v ∈ F.localLattice x := by
  rw [modifiedLattice_eq_modelLattice, mem_modelLattice_iff,
    ModuleCat.fullSubcategory_toLinearEquiv_symm,
    Iso.toLinearEquiv_apply, Functor.mapIso_hom, ObjectProperty.ι_map]

/-- The modified lattice is the inverse image of the target lattice. -/
theorem modifiedLattice_eq_comap (x : X) :
    modifiedLattice g x =
      (F.localLattice x).comap (g.hom.hom.hom.restrictScalars (X.stalkSubring x)) := by
  ext v
  rw [mem_modifiedLattice_iff, Submodule.mem_comap, LinearMap.restrictScalars_apply]

@[simp] theorem modifiedLattice_mapIso (φ : E ≅ F) (x : X) :
    modifiedLattice ((genericFiber X).mapIso φ) x = E.localLattice x := by
  rw [modifiedLattice_def, Functor.mapIso_inv]
  exact map_localLattice_eq_of_iso φ.symm x

theorem modifiedLattice_symm (x : X) :
    modifiedLattice g.symm x =
      (E.localLattice x).map (g.hom.hom.hom.restrictScalars (X.stalkSubring x)) := by
  rw [modifiedLattice_def, Iso.symm_inv]

/-- The image lattice lies in the target lattice exactly when the generic map preserves
local sections at the given point. -/
theorem modifiedLattice_symm_le_iff (x : X) :
    modifiedLattice g.symm x ≤ F.localLattice x ↔
      Set.MapsTo g.hom.hom (E.localLattice x) (F.localLattice x) := by
  rw [modifiedLattice_symm, Submodule.map_le_iff_le_comap]
  simp only [Set.MapsTo, SetLike.mem_coe, le_iff_mem_imp_mem, Submodule.mem_comap,
    LinearMap.restrictScalars_apply]

@[simp] theorem modifiedLattice_refl (E : FiniteLocallyFreeSheaf X) (x : X) :
    modifiedLattice (Iso.refl ((genericFiber X).obj E)) x = E.localLattice x := by
  ext
  simp

/-- The inverse image of the target lattice commutes with pullback by a scheme isomorphism. -/
theorem modifiedLattice_pullbackGenericIso {Y : Scheme.{u}} [IsIntegral Y]
    (e : Y ≅ X) (y : Y) :
    modifiedLattice (pullbackGenericIso e.hom g) y =
      (modifiedLattice g (e.hom y)).map (pullbackGenericSemilinearStalkOfIso e E y) := by
  rw [modifiedLattice_def, modifiedLattice_def, localLattice_pullback_of_iso]
  apply SetLike.coe_injective
  simp only [Submodule.map_coe, LinearMap.coe_restrictScalars, Set.image_image,
    pullbackGenericSemilinearStalkOfIso_apply, pullbackGenericIso_inv_hom,
    pullbackGenericMap_apply_semilinear]

variable (h : (genericFiber X).obj F ≅ (genericFiber X).obj H)

theorem modifiedLattice_trans (x : X) :
    modifiedLattice (g ≪≫ h) x =
      (modifiedLattice h x).map (g.inv.hom.hom.restrictScalars (X.stalkSubring x)) := by
  rw [modifiedLattice_eq_modelLattice, modifiedLattice_eq_modelLattice, Iso.trans_symm,
    ModuleCat.fullSubcategory_toLinearEquiv_trans, modelLattice_trans,
    ModuleCat.fullSubcategory_toLinearEquiv_restrictScalars, Iso.symm_hom]

variable (k : (genericFiber X).obj E ≅ (genericFiber X).obj H)

theorem map_localLattice_eq_iff_modifiedLattice_eq (x : X) :
    (F.localLattice x).map ((g.inv ≫ k.hom).hom.hom.restrictScalars (X.stalkSubring x)) =
      H.localLattice x ↔ modifiedLattice g x = modifiedLattice k x := by
  rw [modifiedLattice_eq_modelLattice, modifiedLattice_eq_modelLattice,
    ← map_localLattice_eq_iff_modelLattice_eq, ModuleCat.fullSubcategory_toLinearEquiv_symm,
    ← ModuleCat.fullSubcategory_toLinearEquiv_trans]
  rw [ModuleCat.fullSubcategory_toLinearEquiv_restrictScalars, Iso.trans_hom, Iso.symm_hom]

/-- A generic isomorphism preserves the lattice at a point exactly when its inverse does. -/
@[simp] theorem modifiedLattice_symm_eq_iff (x : X) :
    modifiedLattice g.symm x = F.localLattice x ↔ modifiedLattice g x = E.localLattice x := by
  rw [modifiedLattice_symm]
  simpa only [Iso.refl_inv, Category.id_comp, modifiedLattice_refl, eq_comm] using
    map_localLattice_eq_iff_modifiedLattice_eq (Iso.refl _) g x

/-- Two modifications are regularly isomorphic via the rational comparison exactly
when they prescribe the same lattices in the source generic fiber. -/
theorem existsUnique_genericFiber_mapIso_eq_iff_forall_modifiedLattice_eq :
    (∃! φ : F ≅ H, (genericFiber X).mapIso φ = g.symm ≪≫ k) ↔
      ∀ x : X, modifiedLattice g x = modifiedLattice k x := by
  rw [existsUnique_genericFiber_mapIso_eq_iff_forall_point]
  simp_rw [Iso.trans_hom, Iso.symm_hom, map_localLattice_eq_iff_modifiedLattice_eq]

/-- In dimension at most one the comparison extends uniquely if and only if the
modified lattices agree at every codimension-one point. -/
theorem existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint_modifiedLattice_eq
    (hX : ∀ y : X, Order.coheight y ≤ 1) :
    (∃! φ : F ≅ H, (genericFiber X).mapIso φ = g.symm ≪≫ k) ↔
      ∀ p : CodimensionOnePoint X, modifiedLattice g p = modifiedLattice k p := by
  rw [existsUnique_genericFiber_mapIso_eq_iff_forall_codimensionOnePoint hX]
  simp_rw [Iso.trans_hom, Iso.symm_hom, map_localLattice_eq_iff_modifiedLattice_eq]

/-- Changes supported on disjoint sets commute up to the unique regular isomorphism
inducing the rational comparison. The hypotheses describe the two orders of replacement
in the fixed generic fiber, for any choices of bundles realizing those replacements. -/
theorem existsUnique_genericFiber_mapIso_eq_of_disjoint
    (h : (genericFiber X).obj E ≅ (genericFiber X).obj H)
    {S T : Set X} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)] (hd : Disjoint S T)
    (L M : ∀ x : X, Submodule (X.stalkSubring x) ((genericFiber X).obj E).obj)
    (hg : ∀ x, modifiedLattice g x =
      if x ∈ T then M x else if x ∈ S then L x else E.localLattice x)
    (hh : ∀ x, modifiedLattice h x =
      if x ∈ S then L x else if x ∈ T then M x else E.localLattice x) :
    ∃! φ : F ≅ H,
      (genericFiber X).mapIso φ = g.symm ≪≫ h := by
  apply (existsUnique_genericFiber_mapIso_eq_iff_forall_modifiedLattice_eq g h).mpr
  intro x
  rw [hg, hh]
  apply ite_ite_comm
  exact fun hx ↦ Set.disjoint_right.mp hd hx

end Modification

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace CategoryTheory.Iso

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} [IsIntegral X] {E F H : FiniteLocallyFreeSheaf X}
    (g : (genericFiber X).obj E ≅ (genericFiber X).obj F)

/-- The modified lattice is free over the stalk subring. -/
instance free_modifiedLattice (x : X) :
    Module.Free (X.stalkSubring x) (modifiedLattice g x) := by
  rw [modifiedLattice_eq_modelLattice]
  infer_instance

variable (k : (genericFiber X).obj E ≅ (genericFiber X).obj H)

/-- A rational comparison is regular at a point precisely when the corresponding
lattices in the original generic fiber are ordered by inclusion. -/
theorem mapsTo_localLattice_iff_modifiedLattice_le (x : X) :
    Set.MapsTo (g.inv ≫ k.hom).hom (F.localLattice x) (H.localLattice x) ↔
      modifiedLattice g x ≤ modifiedLattice k x := by
  rw [modifiedLattice_def g, Submodule.map_le_iff_le_comap]
  simp only [Set.MapsTo, le_iff_mem_imp_mem, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, mem_modifiedLattice_iff, ObjectProperty.FullSubcategory.comp_hom,
    ConcreteCategory.comp_apply, SetLike.mem_coe]

/-- The rational comparison extends to a unique bundle map exactly when the modified
lattices are ordered by inclusion at every point. -/
theorem existsUnique_genericFiber_map_eq_iff_forall_modifiedLattice_le :
    (∃! φ : F ⟶ H, (genericFiber X).map φ = g.inv ≫ k.hom) ↔
      ∀ x : X, modifiedLattice g x ≤ modifiedLattice k x := by
  rw [existsUnique_genericFiber_map_eq_iff_forall_point]
  exact forall_congr' (g.mapsTo_localLattice_iff_modifiedLattice_le k)

/-- In dimension at most one, the rational comparison extends to a unique bundle map
exactly when the modified lattices are ordered by inclusion at codimension-one points. -/
theorem existsUnique_genericFiber_map_eq_iff_forall_codimensionOnePoint_modifiedLattice_le
    (hX : ∀ y : X, Order.coheight y ≤ 1) :
    (∃! φ : F ⟶ H, (genericFiber X).map φ = g.inv ≫ k.hom) ↔
      ∀ p : CodimensionOnePoint X, modifiedLattice g p ≤ modifiedLattice k p := by
  rw [existsUnique_genericFiber_map_eq_iff_forall_codimensionOnePoint hX]
  exact forall_congr' fun p ↦ g.mapsTo_localLattice_iff_modifiedLattice_le k p

end CategoryTheory.Iso
