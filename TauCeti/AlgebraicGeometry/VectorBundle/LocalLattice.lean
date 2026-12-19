/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Subring
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Local lattices of finite locally free sheaves

For an integral scheme `X` and finite locally free sheaf `E`, `stalkToGenericFiber E x : E_x → E_η`
(over `X.stalkSubringEquiv x`) embeds `E_x` onto a full `X.stalkSubring x`-lattice
`localLattice E x`. Generic-fiber morphisms and isomorphisms extend uniquely iff they map local
lattices into/onto target ones (codimension-one points suffice in dimension `≤ 1`), and dominant
pullbacks push local lattices forward (isomorphisms preserve them).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry ChangeOfRings TensorProduct

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]

/-! ### Stalk embeddings and local lattices -/

/-- Cocone on open neighborhoods of `x` sending sections to `E_η`. -/
private def stalkToGenericFiberCocone (E : FiniteLocallyFreeSheaf X) (x : X) :
    Cocone ((OpenNhds.inclusion x).op ⋙ E.obj.presheaf) where
  pt := AddCommGrpCat.of ((genericFiber X).obj E).obj
  ι := {
    app U := have : Nonempty (U.unop.val : X.Opens) := ⟨⟨x, U.unop.property⟩⟩
      AddCommGrpCat.ofHom (sectionsToGenericFiber E U.unop.val).toAddMonoidHom
    naturality {U V} i := by
      ext s
      have : Nonempty (U.unop.val : X.Opens) := ⟨⟨x, U.unop.property⟩⟩
      have : Nonempty (V.unop.val : X.Opens) := ⟨⟨x, V.unop.property⟩⟩
      exact sectionsToGenericFiber_restrict E (homOfLE i.unop.le) s }

/-- The additive map `E_x →+ E_η` induced by `sectionsToGenericFiber`. -/
private def stalkToGenericFiberAddHom (E : FiniteLocallyFreeSheaf X) (x : X) :
    E.obj.presheaf.stalk x →+ ((genericFiber X).obj E).obj :=
  (colimit.desc ((OpenNhds.inclusion x).op ⋙ E.obj.presheaf) (stalkToGenericFiberCocone E x)).hom

/-- The canonical map `E_x → E_η`, semilinear over `X.stalkSubringEquiv x`. -/
def stalkToGenericFiber (E : FiniteLocallyFreeSheaf X) (x : X) :
    E.obj.presheaf.stalk x →ₛₗ[(X.stalkSubringEquiv x).toRingHom]
      ((genericFiber X).obj E).obj where
  toFun := stalkToGenericFiberAddHom E x
  map_add' := map_add _
  map_smul' a m := by
    obtain ⟨U, hxU, r, rfl⟩ := X.presheaf.exists_germ_eq a
    obtain ⟨V, hVU, hxV, s, rfl⟩ := E.obj.presheaf.exists_le_germ_eq m hxU
    have : Nonempty V := ⟨⟨x, hxV⟩⟩
    have hgerm (t : Γ(E.obj, V)) : stalkToGenericFiberAddHom E x (E.obj.presheaf.germ V x hxV t) =
        sectionsToGenericFiber E V t := ConcreteCategory.congr_hom
      (colimit.ι_desc (stalkToGenericFiberCocone E x) (op (⟨V, hxV⟩ : OpenNhds x))) t
    rw [← X.presheaf.germ_res_apply (homOfLE hVU) x hxV r, ← E.obj.germ_smul,
      hgerm, hgerm, (sectionsToGenericFiber E V).map_smulₛₗ]
    exact congrArg (· • _) (by rw [RingEquiv.coe_toRingHom, Scheme.coe_stalkSubringEquiv_apply,
      Scheme.algebraMap_germ_eq_germToFunctionField])

/-- On germs over `U ∋ x`, `stalkToGenericFiber` agrees with `sectionsToGenericFiber`. -/
@[simp]
theorem stalkToGenericFiber_germ (E : FiniteLocallyFreeSheaf X) (x : X)
    (U : X.Opens) [Nonempty U] (hx : x ∈ U) (s : Γ(E.obj, U)) :
    stalkToGenericFiber E x (E.obj.presheaf.germ U x hx s) = sectionsToGenericFiber E U s :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (stalkToGenericFiberCocone E x) (op (⟨U, hx⟩ : OpenNhds x))) s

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

omit [IsIntegral X] in
/-- Over an affine open `U ∋ x`, every stalk element `m` satisfies `u • m = germ s` for a
section `s : Γ(E, U)` and a section `r : Γ(X, U)` whose germ at `x` is a unit. -/
private lemma exists_germ_unit_smul_eq (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (m : E.obj.presheaf.stalk x) :
    ∃ (s : Γ(E.obj, U)) (r : Γ(X, U)),
      IsUnit (X.presheaf.germ U x hx r) ∧
        X.presheaf.germ U x hx r • m = E.obj.presheaf.germ U x hx s := by
  let y : U := ⟨x, hx⟩
  let := X.presheaf.algebra_section_stalk y; let := E.obj.moduleSectionStalk y
  obtain ⟨⟨s, r⟩, hsr⟩ := (E.obj.isLocalizedModule_germₗ y hU).surj m
  exact ⟨s, r.val, @IsLocalization.map_units Γ(X, U) _ (hU.primeIdealOf y).asIdeal.primeCompl
    (X.presheaf.stalk x) _ (X.presheaf.algebra_section_stalk y) (hU.isLocalization_stalk y) r,
    by rw [← E.obj.section_smul_stalk_def y r m, ← Submonoid.smul_def, hsr,
      Scheme.Modules.germₗ_apply]⟩

/-- The map `stalkToGenericFiber E x : E_x → E_η` is injective. -/
theorem stalkToGenericFiber_injective (E : FiniteLocallyFreeSheaf X) (x : X) :
    Function.Injective (stalkToGenericFiber E x) := by
  rw [injective_iff_map_eq_zero]; intro m hm
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  obtain ⟨s, r, ⟨u, hu⟩, hrm⟩ := exists_germ_unit_smul_eq E hU hxU m
  have hs0 : s = 0 := sectionsToGenericFiber_injective E U hU <| by
    rw [← stalkToGenericFiber_germ E x U hxU s, ← hrm, (stalkToGenericFiber E x).map_smulₛₗ, hm,
      smul_zero, map_zero]
  simpa [smul_smul] using congrArg (u⁻¹.val • ·) (show u.val • m = 0 by rw [hu, hrm, hs0, map_zero])

/-- The image of `stalkToGenericFiber E x` spans the generic fiber over `k(X)`. -/
theorem span_range_stalkToGenericFiber (E : FiniteLocallyFreeSheaf X) (x : X) :
    Submodule.span X.functionField (Set.range (stalkToGenericFiber E x)) = ⊤ := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let := Module.compHom ((genericFiber X).obj E).obj (X.germToFunctionField U).hom
  have : IsScalarTower Γ(X, U) X.functionField ((genericFiber X).obj E).obj :=
    IsScalarTower.of_compHom _ _ _
  refine top_unique fun v _ ↦ Submodule.span_mono ?_
    ((isBaseChange_sectionsToGenericFiber E U hU).span_range_eq_top ▸ Submodule.mem_top)
  rintro _ ⟨s, rfl⟩
  exact ⟨E.obj.presheaf.germ U x hxU s, stalkToGenericFiber_germ E x U hxU s⟩

/-- The *local lattice* of a finite locally free sheaf `E` at a point `x : X`: the image of the
stalk `E_x` inside the generic fiber `E_η`, as an `X.stalkSubring x`-submodule. -/
def localLattice (E : FiniteLocallyFreeSheaf X) (x : X) :
    Submodule (X.stalkSubring x) ((genericFiber X).obj E).obj where
  carrier := Set.range (stalkToGenericFiber E x)
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨(X.stalkSubringEquiv x).symm c • a, by
    rw [(stalkToGenericFiber E x).map_smulₛₗ]; simp⟩

/-- A vector lies in `localLattice E x` iff it is in the range of `stalkToGenericFiber E x`. -/
@[simp]
theorem mem_localLattice_iff (E : FiniteLocallyFreeSheaf X) (x : X)
    (v : ((genericFiber X).obj E).obj) :
    v ∈ localLattice E x ↔ ∃ m : E.obj.presheaf.stalk x, stalkToGenericFiber E x m = v :=
  Iff.rfl

/-- Every regular section on `U ∋ x` lies in `localLattice E x`. -/
theorem sectionsToGenericFiber_mem_localLattice (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    [Nonempty U] {x : X} (hx : x ∈ U) (s : Γ(E.obj, U)) :
    sectionsToGenericFiber E U s ∈ localLattice E x :=
  ⟨E.obj.presheaf.germ U x hx s, stalkToGenericFiber_germ E x U hx s⟩

/-- Every local lattice of a finite locally free sheaf is a full lattice in the generic fiber. -/
instance isFullLattice_localLattice (E : FiniteLocallyFreeSheaf X) (x : X) :
    (localLattice E x).IsFullLattice X.functionField := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := X.presheaf.stalk x) (M := E.obj.presheaf.stalk x)
  have hfg : (localLattice E x).FG := ⟨S.image (stalkToGenericFiber E x),
    le_antisymm (Submodule.span_le.mpr fun _ hv ↦ by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv); exact ⟨m, rfl⟩) <| by
      rintro _ ⟨m, rfl⟩
      induction (hS ▸ Submodule.mem_top (x := m) : m ∈ Submodule.span _ (S : Set _))
          using Submodule.span_induction with
      | mem _ hs => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs))
      | zero => exact map_zero (stalkToGenericFiber E x) ▸ Submodule.zero_mem _
      | add _ _ _ _ h1 h2 => exact map_add (stalkToGenericFiber E x) _ _ ▸ Submodule.add_mem _ h1 h2
      | smul a _ _ h => exact (stalkToGenericFiber E x).map_smulₛₗ a _ ▸
          Submodule.smul_mem _ (X.stalkSubringEquiv x a) h⟩
  exact { toIsLattice := Submodule.IsLattice.of_fg X.functionField hfg
          span_eq_top := span_range_stalkToGenericFiber E x }

/-- A regular morphism maps each local lattice into the target local lattice. -/
theorem map_localLattice_le {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) (x : X)
    {v : ((genericFiber X).obj E).obj} (hv : v ∈ localLattice E x) :
    ((genericFiber X).map φ).hom v ∈ localLattice F x := by
  obtain ⟨m, rfl⟩ := hv; exact ⟨φ.hom.stalkₗ x m, stalkToGenericFiber_naturality φ x m⟩

/-- An isomorphism maps each local lattice onto the target local lattice. -/
theorem map_localLattice_eq_of_isIso {E F : FiniteLocallyFreeSheaf X} (e : E ≅ F) (x : X) :
    (localLattice E x).map
        (((genericFiber X).map e.hom).hom.hom.restrictScalars (X.stalkSubring x)) =
      localLattice F x := by
  ext w
  refine ⟨fun hw ↦ ?_, fun hw ↦ ⟨((genericFiber X).map e.inv).hom w, map_localLattice_le e.inv x hw,
    ConcreteCategory.congr_hom (congrArg (·.hom) ((genericFiber X).mapIso e).inv_hom_id) w⟩⟩
  obtain ⟨_, hv, rfl⟩ := Submodule.mem_map.mp hw
  exact map_localLattice_le e.hom x hv

/-- On a nonempty affine open `U ∋ x`, a `Γ(X, U)`-basis of `Γ(E, U)` maps to a spanning set of
`localLattice E x` over `X.stalkSubring x`. -/
theorem localLattice_eq_span_of_free_over (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    [Nonempty U] (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) {I : Type*} [Finite I]
    (e : Module.Basis I Γ(X, U) Γ(E.obj, U)) :
    localLattice E x =
      Submodule.span (X.stalkSubring x)
        (Set.range fun i ↦ sectionsToGenericFiber E U (e i)) := by
  have := Fintype.ofFinite I
  let y : U := ⟨x, hx⟩
  let := X.presheaf.algebra_section_stalk y; let := E.obj.moduleSectionStalk y
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk y.val) (E.obj.presheaf.stalk y.val) :=
    IsScalarTower.of_algebraMap_smul fun r m ↦ (E.obj.section_smul_stalk_def y r m).symm
  let ex := (E.obj.isBaseChange_germₗ y hU).basis e
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦
    hi ▸ sectionsToGenericFiber_mem_localLattice E hx (e i))
  rintro _ ⟨m, rfl⟩
  rw [← ex.sum_repr m, map_sum]
  exact Submodule.sum_mem _ fun i _ ↦ (stalkToGenericFiber E x).map_smulₛₗ _ _ ▸
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by
      rw [show ex i = E.obj.germₗ y (e i) from (E.obj.isBaseChange_germₗ y hU).basis_apply e i,
        Scheme.Modules.germₗ_apply, stalkToGenericFiber_germ]⟩)

/-- At a point of coheight zero, the local lattice is the entire generic fiber. -/
theorem localLattice_eq_top_of_coheight_eq_zero (E : FiniteLocallyFreeSheaf X) {x : X}
    (hx : Order.coheight x = 0) : localLattice E x = ⊤ := by
  refine eq_top_iff.mpr fun v _ ↦ ?_
  have hmem : v ∈ Submodule.span X.functionField (Set.range (stalkToGenericFiber E x)) :=
    span_range_stalkToGenericFiber E x ▸ Submodule.mem_top
  exact Submodule.span_induction (fun _ ⟨m, hm⟩ ↦ hm ▸ ⟨m, rfl⟩) (Submodule.zero_mem _)
    (fun _ _ _ _ ↦ Submodule.add_mem _) (fun a _ _ hx' ↦ (localLattice E x).smul_mem
      (⟨a, X.stalkSubring_eq_top_of_coheight_eq_zero hx ▸ trivial⟩ : X.stalkSubring x) hx') hmem

/-! ### Regular extension and isomorphism criteria -/

/-- Sections of a finite locally free sheaf over any nonempty open inject into the generic fiber. -/
theorem sectionsToGenericFiber_injective_of_nonempty (E : FiniteLocallyFreeSheaf X)
    (U : X.Opens) [Nonempty U] : Function.Injective (sectionsToGenericFiber E U) := by
  intro s t hst
  refine TopCat.Presheaf.IsSheaf.section_ext E.obj.isSheaf fun x hx ↦ ?_
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  refine ⟨V, hVU, hxV, sectionsToGenericFiber_injective E V hV ?_⟩
  rw [sectionsToGenericFiber_restrict E (homOfLE hVU),
    sectionsToGenericFiber_restrict E (homOfLE hVU), hst]

/-- Local existence of a regular section lifting `f(s)` on a nonempty affine open where `F` is
free, assuming `f` preserves local lattices. -/
private lemma exists_local_section_of_forall_maps_localLattice {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F)
    (hf : ∀ x : X, ∀ v ∈ localLattice E x, f.hom v ∈ localLattice F x)
    {U : X.Opens} [Nonempty U] (s : Γ(E.obj, U)) (x : U) :
    ∃ (V : X.Opens) (_ : Nonempty V) (_ : (x : X) ∈ V) (_ : V ≤ U) (t : Γ(F.obj, V)),
      sectionsToGenericFiber F V t = f.hom (sectionsToGenericFiber E U s) := by
  obtain ⟨I, _, -, W, hxW, _, ht0⟩ := F.exists_bijective_linearCombination (x : X)
  classical
  obtain ⟨V, hV, hxV, hVUW⟩ :=
    exists_isAffineOpen_mem_and_subset (x := (x : X)) (U := U ⊓ W) ⟨x.property, hxW⟩
  have hneV : Nonempty V := ⟨⟨x.val, hxV⟩⟩
  have hVU : V ≤ U := hVUW.trans inf_le_left
  let e : Module.Basis I Γ(X, V) Γ(F.obj, V) :=
    (Pi.basisFun Γ(X, V) I).map
      (LinearEquiv.ofBijective _ (ht0 V (homOfLE (hVUW.trans inf_le_right))))
  let := Module.compHom ((genericFiber X).obj F).obj (X.germToFunctionField V).hom
  have : IsScalarTower Γ(X, V) X.functionField ((genericFiber X).obj F).obj :=
    IsScalarTower.of_compHom _ _ _
  let hbcF := isBaseChange_sectionsToGenericFiber F V hV; let b := hbcF.basis e
  let w := f.hom (sectionsToGenericFiber E U s)
  have hcoord (i : I) : ∃ a : Γ(X, V), X.germToFunctionField V a = b.repr w i := by
    rw [X.exists_germToFunctionField_eq_iff_forall_mem_stalkSubring]
    intro y hyV
    have hw : w ∈ localLattice F y := by
      change f.hom (sectionsToGenericFiber E U s) ∈ _
      rw [← sectionsToGenericFiber_restrict E (homOfLE hVU) s]
      exact hf y _ (sectionsToGenericFiber_mem_localLattice E hyV _)
    rw [localLattice_eq_span_of_free_over F hV hyV e] at hw
    refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by simpa [map_add] using (X.stalkSubring y).add_mem h1 h2)
      (fun c z _ hc ↦ by
        rw [show c • z = (c : X.functionField) • z from rfl, map_smul]
        exact (X.stalkSubring y).mul_mem c.property hc) hw
    dsimp only at hj; rw [← hj]
    rw [show sectionsToGenericFiber F V (e j) = b j from (hbcF.basis_apply e j).symm,
      b.repr_self, Finsupp.single_apply]
    split_ifs <;> simp [(X.stalkSubring y).one_mem, (X.stalkSubring y).zero_mem]
  choose a ha using hcoord
  refine ⟨V, hneV, hxV, hVU, ∑ i : I, a i • e i, ?_⟩
  rw [map_sum]; change _ = w; rw [show w = ∑ i : I, b.repr w i • b i from (b.sum_repr w).symm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(sectionsToGenericFiber F V).map_smulₛₗ, ha i]
    exact congrArg (b.repr w i • ·) (hbcF.basis_apply e i).symm

/-- Gluing lifts of `f(s)` over a nonempty open `U`. -/
private lemma exists_section_of_forall_maps_localLattice {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F)
    (hf : ∀ x : X, ∀ v ∈ localLattice E x, f.hom v ∈ localLattice F x)
    {U : X.Opens} [Nonempty U] (s : Γ(E.obj, U)) :
    ∃ t : Γ(F.obj, U), sectionsToGenericFiber F U t = f.hom (sectionsToGenericFiber E U s) := by
  choose V hneV hxV hVU t ht using exists_local_section_of_forall_maps_localLattice f hf s
  have hcompat : TopCat.Presheaf.IsCompatible F.obj.presheaf V t := fun x y ↦ by
    have : Nonempty (V x ⊓ V y : X.Opens) :=
      ⟨⟨genericPoint X, Scheme.genericPoint_mem _, Scheme.genericPoint_mem _⟩⟩
    exact sectionsToGenericFiber_injective_of_nonempty F (V x ⊓ V y) (by
      rw [sectionsToGenericFiber_restrict F (Opens.infLELeft _ _),
        sectionsToGenericFiber_restrict F (Opens.infLERight _ _), ht x, ht y])
  obtain ⟨tU, htU, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨F.obj.presheaf, F.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X) V U (fun x ↦ homOfLE (hVU x))
    (fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩) t hcompat
  obtain ⟨x⟩ := ‹Nonempty U›; have := hneV x
  exact ⟨tU, by rw [← sectionsToGenericFiber_restrict F (homOfLE (hVU x)) tU,
    show F.obj.presheaf.map (homOfLE (hVU x)).op tU = t x from htU x, ht x]⟩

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
  have hsub (U : X.Opens) (hU : IsEmpty U) : Subsingleton Γ(F.obj, U) :=
    have : Subsingleton Γ(X, U) :=
      Scheme.subsingleton_of_genericPoint_notMem fun h ↦ hU.false ⟨genericPoint X, h⟩
    Module.subsingleton Γ(X, U) _
  refine ⟨ObjectProperty.homMk ⟨{
    app U := ModuleCat.ofHom
      { toFun := appFun U.unop
        map_add' (s₁ s₂ : Γ(E.obj, U.unop)) := by
          rcases isEmpty_or_nonempty U.unop with hU | hU; · exact (hsub U.unop hU).elim _ _
          exact sectionsToGenericFiber_injective_of_nonempty F U.unop <|
            (happ U.unop hU (s₁ + s₂)).trans <| by
              rw [map_add, map_add, ← happ U.unop hU s₁, ← happ U.unop hU s₂, ← map_add]; rfl
        map_smul' (r : Γ(X, U.unop)) (s : Γ(E.obj, U.unop)) := by
          rcases isEmpty_or_nonempty U.unop with hU | hU; · exact (hsub U.unop hU).elim _ _
          exact sectionsToGenericFiber_injective_of_nonempty F U.unop <| by
            change sectionsToGenericFiber F U.unop (appFun U.unop (r • s)) =
              sectionsToGenericFiber F U.unop (r • appFun U.unop s)
            rw [happ U.unop hU, (sectionsToGenericFiber E U.unop).map_smulₛₗ, map_smul,
              (sectionsToGenericFiber F U.unop).map_smulₛₗ, happ U.unop hU] }
    naturality {U V} i := by
      ext (s : Γ(E.obj, U.unop))
      rcases isEmpty_or_nonempty V.unop with hV | hV; · exact (hsub V.unop hV).elim _ _
      have hU : Nonempty U.unop := ⟨⟨hV.some.val, i.unop.le hV.some.property⟩⟩
      exact sectionsToGenericFiber_injective_of_nonempty F V.unop <| by
        change sectionsToGenericFiber F V.unop (appFun V.unop (E.obj.presheaf.map i.unop.op s)) =
          sectionsToGenericFiber F V.unop (F.obj.presheaf.map i.unop.op (appFun U.unop s))
        rw [sectionsToGenericFiber_restrict F i.unop, happ U.unop hU, happ V.unop hV,
          sectionsToGenericFiber_restrict E i.unop] }⟩, fun U hU s ↦ happ U hU s⟩

/-- A generic-fiber morphism extends uniquely to a bundle morphism iff it preserves local
lattices at every point `x : X`. -/
theorem existsUnique_map_genericFiber_eq_iff_forall_point {E F : FiniteLocallyFreeSheaf X}
    (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    (∃! φ : E ⟶ F, (genericFiber X).map φ = f) ↔
      ∀ x : X, ∀ v ∈ localLattice E x, f.hom v ∈ localLattice F x := by
  refine ⟨fun ⟨φ, hφ, _⟩ x v hv ↦ hφ ▸ map_localLattice_le φ x hv, fun hf ↦ ?_⟩
  obtain ⟨φ, happ⟩ := exists_hom_of_genericFiberMap f hf
  have hmap : (genericFiber X).map φ = f := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; ext v
    obtain ⟨U, hU, hxU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := genericPoint X) (U := ⊤) trivial
    have : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
    let := Module.compHom ((genericFiber X).obj E).obj (X.germToFunctionField U).hom
    have : IsScalarTower Γ(X, U) X.functionField ((genericFiber X).obj E).obj :=
      IsScalarTower.of_compHom _ _ _
    induction ((isBaseChange_sectionsToGenericFiber E U hU).span_range_eq_top ▸
        Submodule.mem_top (x := v)) using Submodule.span_induction with
    | mem _ hs => obtain ⟨s, rfl⟩ := hs
                  exact (sectionsToGenericFiber_naturality φ U s).symm.trans (happ U s)
    | zero => exact (map_zero ((genericFiber X).map φ).hom.hom).trans (map_zero f.hom.hom).symm
    | add _ _ _ _ h1 h2 => rw [map_add ((genericFiber X).map φ).hom.hom, map_add f.hom.hom, h1, h2]
    | smul a _ _ h => rw [map_smul ((genericFiber X).map φ).hom.hom, map_smul f.hom.hom, h]
  exact ⟨φ, hmap, fun ψ hψ ↦ (genericFiber X).map_injective (hψ.trans hmap.symm)⟩

/-- In dimension at most one, a generic-fiber morphism extends uniquely to a bundle morphism iff it
preserves codimension-one local lattices. -/
theorem existsUnique_map_genericFiber_eq_iff (hX : ∀ y : X, Order.coheight y ≤ 1)
    {E F : FiniteLocallyFreeSheaf X} (f : (genericFiber X).obj E ⟶ (genericFiber X).obj F) :
    (∃! φ : E ⟶ F, (genericFiber X).map φ = f) ↔
      ∀ p : CodimensionOnePoint X, ∀ v ∈ localLattice E (p : X),
        f.hom v ∈ localLattice F (p : X) := by
  rw [existsUnique_map_genericFiber_eq_iff_forall_point]
  refine ⟨fun h p ↦ h p, fun h x v hv ↦ ?_⟩
  rcases eq_or_lt_of_le (hX x) with h1 | h0
  · exact h ⟨x, h1⟩ v hv
  · rw [localLattice_eq_top_of_coheight_eq_zero F (Order.lt_one_iff.mp h0)]; trivial

/-- A generic-fiber isomorphism extends uniquely to a bundle isomorphism iff it maps each local
lattice onto the target local lattice. -/
theorem existsUnique_iso_genericFiber_eq_iff_forall_point {E F : FiniteLocallyFreeSheaf X}
    (e : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (∃! φ : E ≅ F, (genericFiber X).mapIso φ = e) ↔
      ∀ x : X,
        (localLattice E x).map (e.hom.hom.hom.restrictScalars (X.stalkSubring x)) =
          localLattice F x := by
  refine ⟨fun ⟨φ, hφ, _⟩ x ↦ hφ ▸ map_localLattice_eq_of_isIso φ x, fun he ↦ ?_⟩
  have hhom : ∀ x, ∀ v ∈ localLattice E x, e.hom.hom v ∈ localLattice F x :=
    fun x v hv ↦ he x ▸ ⟨v, hv, rfl⟩
  have hinv : ∀ x, ∀ w ∈ localLattice F x, e.inv.hom w ∈ localLattice E x := fun x w hw ↦ by
    obtain ⟨v, hv, hv_eq⟩ := Submodule.mem_map.mp (he x ▸ hw)
    exact hv_eq ▸ (ConcreteCategory.congr_hom (congrArg (·.hom) e.hom_inv_id) v).symm ▸ hv
  obtain ⟨φ, hφ, -⟩ := (existsUnique_map_genericFiber_eq_iff_forall_point e.hom).mpr hhom
  obtain ⟨ψ, hψ, -⟩ := (existsUnique_map_genericFiber_eq_iff_forall_point e.inv).mpr hinv
  refine ⟨⟨φ, ψ, (genericFiber X).map_injective (by simp [hφ, hψ]),
    (genericFiber X).map_injective (by simp [hφ, hψ])⟩, Iso.ext hφ, fun iso' hiso' ↦ Iso.ext <|
      (genericFiber X).map_injective <| by
        rw [show (genericFiber X).map iso'.hom = e.hom from congrArg Iso.hom hiso', hφ]⟩

/-- In dimension at most one, a generic-fiber isomorphism extends uniquely to a bundle isomorphism
iff it maps each codimension-one local lattice onto the target one. -/
theorem existsUnique_iso_genericFiber_eq_iff (hX : ∀ y : X, Order.coheight y ≤ 1)
    {E F : FiniteLocallyFreeSheaf X} (e : (genericFiber X).obj E ≅ (genericFiber X).obj F) :
    (∃! φ : E ≅ F, (genericFiber X).mapIso φ = e) ↔
      ∀ p : CodimensionOnePoint X,
        (localLattice E (p : X)).map (e.hom.hom.hom.restrictScalars (X.stalkSubring (p : X))) =
          localLattice F (p : X) := by
  rw [existsUnique_iso_genericFiber_eq_iff_forall_point]
  refine ⟨fun h p ↦ h p, fun h x ↦ ?_⟩
  rcases eq_or_lt_of_le (hX x) with h1 | h0
  · exact h ⟨x, h1⟩
  · rw [localLattice_eq_top_of_coheight_eq_zero E (Order.lt_one_iff.mp h0),
      localLattice_eq_top_of_coheight_eq_zero F (Order.lt_one_iff.mp h0)]
    exact eq_top_iff.mpr fun w _ ↦ ⟨e.inv.hom w, trivial,
      ConcreteCategory.congr_hom (congrArg (·.hom) e.inv_hom_id) w⟩

/-! ### Pullback of local lattices -/

/-- The `g^*`-semilinear map `E_η → (g^* E)_η` induced by a dominant morphism `g : Y ⟶ X`. -/
def pullbackGenericSemilinear {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X) [IsDominant g]
    (E : FiniteLocallyFreeSheaf X) :
    ((genericFiber X).obj E).obj →ₛₗ[g.functionFieldMap.hom]
      ((genericFiber Y).obj ((pullback g).obj E)).obj where
  toFun v := (genericFiberPullbackIso g E).hom
    ((1 : Y.functionField) ⊗ₜ[X.functionField, g.functionFieldMap.hom] v)
  map_add' u v := by
    refine (congrArg (genericFiberPullbackIso g E).hom ?_).trans (map_add _ _ _)
    exact TensorProduct.tmul_add (R := X.functionField) _ u v
  map_smul' a v := by
    refine (congrArg (genericFiberPullbackIso g E).hom ?_).trans
      (map_smul (genericFiberPullbackIso g E).hom.hom (g.functionFieldMap.hom a) _)
    refine (TensorProduct.smul_tmul (R := X.functionField)
      (M := (ModuleCat.restrictScalars g.functionFieldMap.hom).obj
        (ModuleCat.of Y.functionField Y.functionField)) a (1 : Y.functionField) v).symm.trans ?_
    exact (ModuleCat.ExtendScalars.smul_tmul g.functionFieldMap.hom
      (g.functionFieldMap.hom a) (1 : Y.functionField) v).symm

/-- `pullbackGenericSemilinear g E` acts via `genericFiberPullbackIso g E` on `1 ⊗ v`. -/
@[simp]
theorem pullbackGenericSemilinear_apply {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X)
    [IsDominant g] (E : FiniteLocallyFreeSheaf X) (v : ((genericFiber X).obj E).obj) :
    pullbackGenericSemilinear g E v = (genericFiberPullbackIso g E).hom
      ((1 : Y.functionField) ⊗ₜ[X.functionField, g.functionFieldMap.hom] v) :=
  (rfl)

private lemma moduleSpecΓAddEquiv_eq_id {A : CommRingCat.{u}} (P : (Spec A).Modules)
    (x : (moduleSpecΓFunctor (R := A)).obj P) :
    (P.moduleSpecΓAddEquiv x : (moduleSpecΓFunctor (R := A)).obj P) = x := by
  have h1 := P.fromTildeΓ.moduleSpecΓAddEquiv_naturality
    (tilde.toOpen ((moduleSpecΓFunctor (R := A)).obj P) ⊤ x)
  have hto := Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top
    ((moduleSpecΓFunctor (R := A)).obj P) x
  have h2 := P.fromTildeΓ_val_app_toOpen_top x
  exact (congrArg P.moduleSpecΓAddEquiv h2.symm).trans
    (h1.trans ((congrArg (P.fromTildeΓ.app ⊤) hto).trans h2))

private lemma moduleSpecΓPullback_one_tmul_eq {R S : CommRingCat.{u}} (f : R ⟶ S)
    (N : (Spec R).Modules) (x : Γ(N, ⊤)) :
    ((Scheme.Modules.pullback (Spec.map f)).obj N).moduleSpecΓAddEquiv
      ((f.moduleSpecΓPullback.app N).hom ((1 : S) ⊗ₜ[R, f.hom] N.moduleSpecΓAddEquiv.symm x)) =
      (Spec.map f).pullbackSectionsLE N ⊤ ⊤ (by simp) x := by
  have hnat := ((Scheme.Modules.pullbackPushforwardAdjunction
    (Spec.map f)).unit.app N).moduleSpecΓAddEquiv_naturality (N.moduleSpecΓAddEquiv.symm x)
  dsimp only [Functor.id_obj] at hnat; rw [AddEquiv.apply_symm_apply] at hnat
  exact (moduleSpecΓAddEquiv_eq_id _ _).trans <|
    (f.moduleSpecΓPullback_app_one_tmul N (N.moduleSpecΓAddEquiv.symm x)).trans <|
    (moduleSpecΓAddEquiv_eq_id _ _).symm.trans <| hnat.trans
    ((Scheme.Hom.pullbackSectionsLE_self (Spec.map f) N ⊤ x).trans
      (Scheme.Hom.pullbackSections_apply (Spec.map f) N ⊤ x)).symm

/-- Pulling back a section over `U` to `V ≤ g ⁻¹ᵁ U` commutes with `pullbackGenericSemilinear`. -/
theorem sectionsToGenericFiber_pullbackSectionsLE {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X)
    [IsDominant g] (E : FiniteLocallyFreeSheaf X) {U : X.Opens} [Nonempty U] {V : Y.Opens}
    [Nonempty V] (hVU : V ≤ g ⁻¹ᵁ U) (s : Γ(E.obj, U)) :
    sectionsToGenericFiber ((pullback g).obj E) V
        ((eqToHom (pullback_obj_obj g E).symm).app V (g.pullbackSectionsLE E.obj U V hVU s)) =
      pullbackGenericSemilinear g E (sectionsToGenericFiber E U s) := by
  let jX := X.fromSpecStalk (genericPoint X); let jY := Y.fromSpecStalk (genericPoint Y)
  let φ := Spec.map g.functionFieldMap; let N := (Scheme.Modules.pullback jX).obj E.obj
  let M : (Spec Y.functionField).Modules :=
    (Scheme.Modules.pullback jY).obj ((pullback g).obj E).obj
  let sq := Scheme.Modules.pullbackCompIsoOfCommSq
    (⟨g.SpecMap_functionFieldMap_fromSpecStalk⟩ : CommSq φ jY jX g)
  have hpreU : ⊤ ≤ jX ⁻¹ᵁ U := (Scheme.fromSpecStalk_preimage_eq_top (Scheme.genericPoint_mem U)).ge
  apply M.moduleSpecΓAddEquiv.injective.comp
    (ConcreteCategory.bijective_of_isIso (eqToHom (genericFiber_obj_obj _))).1
  dsimp only [Function.comp_apply]
  rw [sectionsToGenericFiber_apply, pullbackGenericSemilinear_apply, genericFiberPullbackIso_hom]
  have h1 : (eqToHom (genericFiber_obj_obj E)).hom (sectionsToGenericFiber E U s) =
      N.moduleSpecΓAddEquiv.symm (jX.pullbackSectionsLE E.obj U ⊤ hpreU s) :=
    N.moduleSpecΓAddEquiv.injective
      ((sectionsToGenericFiber_apply E U s).trans (AddEquiv.apply_symm_apply _ _).symm)
  have hcomp_eq : moduleSpecΓFunctor.obj ((Scheme.Modules.pullback jY).obj
      ((Scheme.Modules.pullback g).obj E.obj)) = moduleSpecΓFunctor.obj M :=
    congrArg (moduleSpecΓFunctor.obj <| (Scheme.Modules.pullback jY).obj ·)
      (pullback_obj_obj g E).symm
  have hpb (x) : M.moduleSpecΓAddEquiv ((eqToHom hcomp_eq).hom x) =
      (((Scheme.Modules.pullback jY).map (eqToHom (pullback_obj_obj g E).symm)).app ⊤)
        (((Scheme.Modules.pullback jY).obj
          ((Scheme.Modules.pullback g).obj E.obj)).moduleSpecΓAddEquiv x) := by
    rw [← Scheme.Modules.Hom.moduleSpecΓAddEquiv_naturality, eqToHom_map, eqToHom_map]
  have hassoc :
      ((ModuleCat.extendScalars g.functionFieldMap.hom).map (eqToHom (genericFiber_obj_obj E)) ≫
        g.functionFieldMap.moduleSpecΓPullback.app N ≫ moduleSpecΓFunctor.map (sq.hom.app E.obj) ≫
        eqToHom (by simp only [Functor.comp_obj, genericFiber_obj_obj, pullback_obj_obj]; rfl)) ≫
      eqToHom (genericFiber_obj_obj ((pullback g).obj E)) =
      (ModuleCat.extendScalars g.functionFieldMap.hom).map (eqToHom (genericFiber_obj_obj E)) ≫
        g.functionFieldMap.moduleSpecΓPullback.app N ≫ moduleSpecΓFunctor.map (sq.hom.app E.obj) ≫
        eqToHom hcomp_eq := by simp only [Category.assoc, eqToHom_trans]
  have hstep1 := (ModuleCat.ExtendScalars.map_tmul g.functionFieldMap.hom
    (eqToHom (genericFiber_obj_obj E)) (1 : Y.functionField) _).trans (congrArg _ h1)
  have hrhs := (congrArg M.moduleSpecΓAddEquiv (ConcreteCategory.congr_hom hassoc _)).trans <|
    (hpb _).trans <| congrArg _ <| ((sq.hom.app E.obj).moduleSpecΓAddEquiv_naturality _).trans <|
      congrArg _ <| (congrArg _ (congrArg _ hstep1)).trans
        (moduleSpecΓPullback_one_tmul_eq g.functionFieldMap N _)
  refine Eq.trans ?_ hrhs.symm
  rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_comp_hom jX E.obj U φ ⊤ hpreU (by simp),
    Scheme.Hom.pullbackSectionsLE_congr, Scheme.Hom.pullbackSectionsLE_comp,
    ← Scheme.Hom.pullbackSectionsLE_naturality]

/-- A dominant pullback carries `localLattice E (g y)` into `localLattice (g^* E) y`. -/
theorem pullbackGenericSemilinear_mem_localLattice {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ X)
    [IsDominant g] (E : FiniteLocallyFreeSheaf X) (y : Y)
    {v : ((genericFiber X).obj E).obj} (hv : v ∈ localLattice E (g y)) :
    pullbackGenericSemilinear g E v ∈ localLattice ((pullback g).obj E) y := by
  obtain ⟨m, rfl⟩ := hv
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := g y) (U := ⊤) trivial
  obtain ⟨V, _, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := g ⁻¹ᵁ U) hyU
  have : Nonempty U := ⟨⟨g y, hyU⟩⟩; have : Nonempty V := ⟨⟨y, hyV⟩⟩
  obtain ⟨s, r, hr_unit, hrm⟩ := exists_germ_unit_smul_eq E hU hyU m
  obtain ⟨u, hu⟩ : IsUnit (Y.presheaf.germ V y hyV (g.appLE U V hVU r)) :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_germ g U V hVU hyV) r ▸
      hr_unit.map (g.stalkMap y).hom
  have hseq : X.germToFunctionField U r • stalkToGenericFiber E (g y) m =
      sectionsToGenericFiber E U s := by
    rw [← stalkToGenericFiber_germ E (g y) U hyU s, ← hrm, (stalkToGenericFiber E (g y)).map_smulₛₗ]
    exact congrArg (· • _) (by rw [RingEquiv.coe_toRingHom, Scheme.coe_stalkSubringEquiv_apply,
      Scheme.algebraMap_germ_eq_germToFunctionField])
  have hmem : g.functionFieldMap (X.germToFunctionField U r) •
      pullbackGenericSemilinear g E (stalkToGenericFiber E (g y) m) ∈
      localLattice ((pullback g).obj E) y :=
    (pullbackGenericSemilinear g E).map_smulₛₗ _ _ ▸ hseq ▸
      sectionsToGenericFiber_pullbackSectionsLE g E hVU s ▸
      sectionsToGenericFiber_mem_localLattice _ hyV _
  have hcoeff : g.functionFieldMap (X.germToFunctionField U r) =
      ((Y.stalkSubringEquiv y u.val : Y.stalkSubring y) : Y.functionField) := by
    rw [Scheme.coe_stalkSubringEquiv_apply, hu, Scheme.algebraMap_germ_eq_germToFunctionField]
    exact (ConcreteCategory.congr_hom (g.germToFunctionField_functionFieldMap U) r).trans
      (ConcreteCategory.congr_hom
        (Y.presheaf.germ_res (homOfLE hVU) (genericPoint Y) (Scheme.genericPoint_mem V)) _).symm
  have hinv : ((Y.stalkSubringEquiv y u⁻¹.val : Y.stalkSubring y) : Y.functionField) *
      ((Y.stalkSubringEquiv y u.val : Y.stalkSubring y) : Y.functionField) = 1 := by
    rw [← Subring.coe_mul, ← map_mul, Units.inv_mul, map_one, Subring.coe_one]
  simpa [hcoeff, Subring.smul_def, smul_smul, hinv] using
    (localLattice ((pullback g).obj E) y).smul_mem (Y.stalkSubringEquiv y u⁻¹.val) hmem

/-- `pullbackGenericSemilinear e.hom E` restricted to `Scheme.stalkSubringIsoOfIso e y`. -/
def pullbackGenericSemilinearStalk {Y : Scheme.{u}} [IsIntegral Y] (e : Y ≅ X)
    (E : FiniteLocallyFreeSheaf X) (y : Y) :
    ((genericFiber X).obj E).obj →ₛₗ[(Scheme.stalkSubringIsoOfIso e y).toRingHom]
      ((genericFiber Y).obj ((pullback e.hom).obj E)).obj where
  toFun := pullbackGenericSemilinear e.hom E
  map_add' := map_add _
  map_smul' a v :=
    ((pullbackGenericSemilinear e.hom E).map_smulₛₗ (a : X.functionField) v).trans
      (congrArg (· • _) (Scheme.coe_stalkSubringIsoOfIso_apply e y a).symm)

omit [IsIntegral X] in
private lemma exists_pullbackSections_eq {Y : Scheme.{u}} (e : Y ≅ X)
    (E : FiniteLocallyFreeSheaf X) {U : X.Opens} (hU : IsAffineOpen U)
    (t0 : Γ((Scheme.Modules.pullback e.hom).obj E.obj, e.hom ⁻¹ᵁ U)) :
    ∃ s : Γ(E.obj, U), e.hom.pullbackSections E.obj U s = t0 := by
  have hV := hU.preimage_of_isIso e.hom
  let z := (e.hom.pullbackSectionsEquiv E.obj hU hV).symm t0
  let one : (ModuleCat.restrictScalars (e.hom.app U).hom).obj
    (ModuleCat.of Γ(Y, e.hom ⁻¹ᵁ U) Γ(Y, e.hom ⁻¹ᵁ U)) := (1 : Γ(Y, e.hom ⁻¹ᵁ U))
  have hz : ∃ s : Γ(E.obj, U), one ⊗ₜ[Γ(X, U), (e.hom.app U).hom] s = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a s =>
      obtain ⟨a', rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2 a
      refine ⟨a' • s, (TensorProduct.smul_tmul (R := Γ(X, U)) a' one s).symm.trans ?_⟩
      change ((e.hom.app U).hom a' * 1) ⊗ₜ[Γ(X, U), (e.hom.app U).hom] s = _; rw [mul_one]; rfl
    | add _ _ hx hy =>
      obtain ⟨sx, hsx⟩ := hx; obtain ⟨sy, hsy⟩ := hy
      exact ⟨sx + sy, (TensorProduct.tmul_add (R := Γ(X, U)) one sx sy).trans
        (congrArg₂ (· + ·) hsx hsy)⟩
  obtain ⟨s, hs⟩ := hz
  exact ⟨s, (e.hom.pullbackSectionsEquiv_one_tmul E.obj hU hV s).symm.trans
    ((congrArg _ hs).trans ((e.hom.pullbackSectionsEquiv E.obj hU hV).apply_symm_apply t0))⟩

/-- For `e : Y ≅ X`, `localLattice (e^* E) y` is the image of `localLattice E (e.hom y)`. -/
theorem localLattice_pullback {Y : Scheme.{u}} [IsIntegral Y] (e : Y ≅ X)
    (E : FiniteLocallyFreeSheaf X) (y : Y) :
    localLattice ((pullback e.hom).obj E) y =
      (localLattice E (e.hom y)).map (pullbackGenericSemilinearStalk e E y) := by
  refine le_antisymm ?_ fun _ ⟨_, hv, hw⟩ ↦
    hw ▸ pullbackGenericSemilinear_mem_localLattice e.hom E y hv
  rintro w ⟨m, rfl⟩
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := e.hom y) (U := ⊤) trivial
  let V : Y.Opens := e.hom ⁻¹ᵁ U; have hV := hU.preimage_of_isIso e.hom
  have : Nonempty U := ⟨⟨e.hom y, hyU⟩⟩; have : Nonempty V := ⟨⟨y, hyU⟩⟩
  obtain ⟨t, r, ⟨u, hu⟩, hrm⟩ := exists_germ_unit_smul_eq ((pullback e.hom).obj E) hV hyU m
  obtain ⟨s, hs⟩ := exists_pullbackSections_eq e E hU ((eqToHom (pullback_obj_obj e.hom E)).app V t)
  have ht_img : sectionsToGenericFiber ((pullback e.hom).obj E) V t =
      pullbackGenericSemilinear e.hom E (sectionsToGenericFiber E U s) := by
    rw [← sectionsToGenericFiber_pullbackSectionsLE e.hom E le_rfl s]
    congr 1; rw [Scheme.Hom.pullbackSectionsLE_self e.hom E.obj U s, hs]
    exact (ConcreteCategory.congr_hom (by simp : (eqToHom (pullback_obj_obj e.hom E) ≫
      eqToHom (pullback_obj_obj e.hom E).symm).app V = 𝟙 _) t).symm
  refine ⟨(Scheme.stalkSubringIsoOfIso e y).symm (Y.stalkSubringEquiv y u⁻¹.val) •
      sectionsToGenericFiber E U s,
    (localLattice E (e.hom y)).smul_mem _ (sectionsToGenericFiber_mem_localLattice E hyU s), ?_⟩
  rw [(pullbackGenericSemilinearStalk e E y).map_smulₛₗ, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  change (Y.stalkSubringEquiv y u⁻¹.val) •
    pullbackGenericSemilinear e.hom E (sectionsToGenericFiber E U s) = _
  rw [← ht_img, ← stalkToGenericFiber_germ _ y V hyU t, ← hrm,
    (stalkToGenericFiber _ y).map_smulₛₗ, ← hu]; simp [Subring.smul_def, smul_smul]

/-- Membership in `localLattice (e^* E) y` for an isomorphism `e : Y ≅ X`. -/
theorem mem_localLattice_pullback_iff {Y : Scheme.{u}} [IsIntegral Y] (e : Y ≅ X)
    (E : FiniteLocallyFreeSheaf X) (y : Y)
    (w : ((genericFiber Y).obj ((pullback e.hom).obj E)).obj) :
    w ∈ localLattice ((pullback e.hom).obj E) y ↔
      ∃ v ∈ localLattice E (e.hom y), pullbackGenericSemilinear e.hom E v = w := by
  rw [localLattice_pullback]; rfl

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
