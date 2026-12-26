/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.FinitePresentation

/-!
# Local lattices of the internal Hom bundle

Under the generic fiber comparison, the lattice of the internal Hom consists of the
linear maps preserving local lattices. A rational map therefore extends uniquely to
a section of the internal Hom on a nonempty open precisely when it preserves the
lattices there. In dimension at most one it suffices to test codimension-one points.

For any open, including the empty one, the criteria for morphisms and isomorphisms of
the restricted sheaves describe their action on sections over all nonempty subopens.
-/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry
namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open _root_.AlgebraicGeometry
universe u

variable {X : Scheme.{u}} (E F : FiniteLocallyFreeSheaf X)

variable [IsIntegral X]

/-- The generic fiber of the internal Hom identifies with maps between the generic fibers. -/
def ihomGenericFiberEquiv :
    ((genericFiber X).obj ((ihom E).obj F)).obj ≃ₗ[X.functionField]
      (((genericFiber X).obj E).obj →ₗ[X.functionField] ((genericFiber X).obj F).obj) :=
  ((ihom E).obj F).genericStalkEquiv.symm.trans
    ((Scheme.Modules.ihomStalkLinearEquiv E.obj F.obj (genericPoint X)).trans
      (E.genericStalkEquiv.arrowCongr F.genericStalkEquiv))

/-- Evaluation of sections commutes with passage to the generic fiber. -/
@[simp↓] theorem ihomGenericFiberEquiv_sectionsToGenericFiber (U : X.Opens) [Nonempty U]
    (s : Γ(((ihom E).obj F).obj, U)) (m : Γ(E.obj, U)) :
    E.ihomGenericFiberEquiv F (((ihom E).obj F).sectionsToGenericFiber U s)
        (E.sectionsToGenericFiber U m) =
      F.sectionsToGenericFiber U
        (((E.obj.ihomObjEquiv F.obj U s).val.app (op (Over.mk (𝟙 U)))) m) := by
  -- The underlying module of the internal Hom bundle is the sheaf internal Hom.
  rw [← genericStalkEquiv_germ, ← genericStalkEquiv_germ, ihomGenericFiberEquiv]
  erw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply,
    LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply,
    Scheme.Modules.ihomStalkLinearEquiv_germ_apply]
  exact F.genericStalkEquiv_germ U _

/-- Evaluation on stalks commutes with passage to the generic fiber. -/
@[simp↓] theorem ihomGenericFiberEquiv_stalkToGenericFiber (x : X)
    (s : ((ihom E).obj F).obj.presheaf.stalk x) (m : E.obj.presheaf.stalk x) :
    E.ihomGenericFiberEquiv F (((ihom E).obj F).stalkToGenericFiber x s)
        (E.stalkToGenericFiber x m) =
      F.stalkToGenericFiber x (Scheme.Modules.ihomStalkLinearEquiv E.obj F.obj x s m) := by
  obtain ⟨U, hx, s, rfl⟩ := ((ihom E).obj F).obj.presheaf.exists_germ_eq s
  obtain ⟨V, hy, m, rfl⟩ := E.obj.presheaf.exists_germ_eq m
  let W : X.Opens := U ⊓ V
  have h : x ∈ W := ⟨hx, hy⟩
  have : Nonempty W := ⟨⟨x, h⟩⟩
  rw [← ((ihom E).obj F).obj.presheaf.germ_res_apply (homOfLE inf_le_left) x h s,
    ← E.obj.presheaf.germ_res_apply (homOfLE inf_le_right) x h m]
  -- Use the stalk of the underlying internal Hom sheaf at the common open.
  erw [Scheme.Modules.ihomStalkLinearEquiv_germ_apply]
  simp only [stalkToGenericFiber_germ, ihomGenericFiberEquiv_sectionsToGenericFiber]
  exact (F.stalkToGenericFiber_germ x W h _).symm

variable (f : ((genericFiber X).obj E).obj →ₗ[X.functionField] ((genericFiber X).obj F).obj)

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- A rational map comes from a germ of the internal Hom exactly when it preserves the lattices. -/
@[simp↓] theorem ihomGenericFiberEquiv_symm_mem_localLattice_iff (x : X) :
    (E.ihomGenericFiberEquiv F).symm f ∈ ((ihom E).obj F).localLattice x ↔
      Set.MapsTo f (E.localLattice x) (F.localLattice x) := by
  rw [mem_localLattice_iff]
  constructor
  · rintro ⟨s, hs⟩ v hv
    obtain ⟨m, rfl⟩ := (E.mem_localLattice_iff x _).mp hv
    rw [LinearEquiv.eq_symm_apply] at hs
    rw [← hs, ihomGenericFiberEquiv_stalkToGenericFiber]
    exact (F.mem_localLattice_iff x _).mpr ⟨_, rfl⟩
  · intro h
    -- Transport the restricted map between the lattices back to the stalks.
    rw [localLattice_def, localLattice_def] at h
    let i := LinearEquiv.ofInjective (E.stalkToGenericFiber x) (E.stalkToGenericFiber_injective x)
    let j := LinearEquiv.ofInjective (F.stalkToGenericFiber x) (F.stalkToGenericFiber_injective x)
    let l := (f.restrictScalars (X.stalkSubring x)).restrict
      (p := (E.stalkToGenericFiber x).range) (q := (F.stalkToGenericFiber x).range)
      (fun _ hv ↦ h hv)
    let g : E.obj.presheaf.stalk x →ₗ[X.presheaf.stalk x] F.obj.presheaf.stalk x :=
      j.symm.toLinearMap ∘ₛₗ (l ∘ₛₗ i.toLinearMap)
    obtain ⟨s, hs⟩ := (Scheme.Modules.ihomStalkLinearEquiv E.obj F.obj x).surjective g
    refine ⟨s, (E.ihomGenericFiberEquiv F).eq_symm_apply.mpr ?_⟩
    apply LinearMap.ext_on_range (E.span_range_stalkToGenericFiber_eq_top x)
    intro m
    -- Here s is a germ of the underlying module of the internal Hom bundle.
    erw [ihomGenericFiberEquiv_stalkToGenericFiber, hs]
    have hl : (l (i m) : ((genericFiber X).obj F).obj) = f (E.stalkToGenericFiber x m) := by
      dsimp only [l, i]
      erw [LinearMap.coe_restrict_apply, LinearMap.restrictScalars_apply,
        LinearEquiv.ofInjective_apply]
    -- The transported map g first applies i, then l, and finally the inverse of j.
    exact (LinearEquiv.ofInjective_symm_apply (F.stalkToGenericFiber x)
      (h := F.stalkToGenericFiber_injective x) (l (i m))).trans hl

/-- A rational map has a unique extension over an open iff it preserves the lattices there. -/
theorem existsUnique_ihomSection_iff_forall_mem (U : X.Opens) [Nonempty U] :
    (∃! s : Γ(((ihom E).obj F).obj, U),
      E.ihomGenericFiberEquiv F (((ihom E).obj F).sectionsToGenericFiber U s) = f) ↔
      ∀ x ∈ U, Set.MapsTo f (E.localLattice x) (F.localLattice x) := by
  simp_rw [← LinearEquiv.eq_symm_apply, ← ihomGenericFiberEquiv_symm_mem_localLattice_iff,
    ← mem_range_sectionsToGenericFiber_iff]
  exact (((ihom E).obj F).sectionsToGenericFiber_injective U).existsUnique_iff_exists

omit [IsIntegral X] in
private theorem forall_mem_iff_forall_codimensionOnePoint_mem {U : X.Opens}
    (hU : ∀ x ∈ U, Order.coheight x ≤ 1) (P : X → Prop)
    (h0 : ∀ x, Order.coheight x = 0 → P x) :
    (∀ x ∈ U, P x) ↔ ∀ p : CodimensionOnePoint X, (p : X) ∈ U → P p := by
  refine ⟨fun h p ↦ h p, fun h x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (hU x hx) with h1 | hlt
  · exact h ⟨x, h1⟩ hx
  · exact h0 x (Order.lt_one_iff.mp hlt)

private theorem forall_mapsTo_localLattice_iff_forall_codimensionOnePoint_mem {U : X.Opens}
    (hU : ∀ x ∈ U, Order.coheight x ≤ 1) :
    (∀ x ∈ U, Set.MapsTo f (E.localLattice x) (F.localLattice x)) ↔
      ∀ p : CodimensionOnePoint X, (p : X) ∈ U →
        Set.MapsTo f (E.localLattice p) (F.localLattice p) := by
  refine forall_mem_iff_forall_codimensionOnePoint_mem hU _ fun x hx ↦ ?_
  rw [F.localLattice_eq_top_of_coheight_eq_zero hx]
  exact fun _ _ ↦ Submodule.mem_top

/-- On an open of dimension at most one it suffices to check points of codimension one. -/
theorem existsUnique_ihomSection_iff_forall_codimensionOnePoint_mem (U : X.Opens) [Nonempty U]
    (hU : ∀ x ∈ U, Order.coheight x ≤ 1) :
    (∃! s : Γ(((ihom E).obj F).obj, U),
      E.ihomGenericFiberEquiv F (((ihom E).obj F).sectionsToGenericFiber U s) = f) ↔
      ∀ p : CodimensionOnePoint X, (p : X) ∈ U →
        Set.MapsTo f (E.localLattice p) (F.localLattice p) := by
  rw [existsUnique_ihomSection_iff_forall_mem,
    forall_mapsTo_localLattice_iff_forall_codimensionOnePoint_mem E F f hU]

/-- A section of the internal Hom acts on sections over each smaller nonempty open. -/
theorem ihomGenericFiberEquiv_sectionsToGenericFiber_app {U V : X.Opens}
    [Nonempty U] [Nonempty V] (i : V ⟶ U)
    (s : Γ(((ihom E).obj F).obj, U)) (m : Γ(E.obj, V)) :
    E.ihomGenericFiberEquiv F (((ihom E).obj F).sectionsToGenericFiber U s)
        (E.sectionsToGenericFiber V m) =
      F.sectionsToGenericFiber V (((E.obj.ihomObjEquiv F.obj U s).val.app (op (Over.mk i))) m) := by
  rw [← sectionsToGenericFiber_restrict _ i s, ihomGenericFiberEquiv_sectionsToGenericFiber]
  -- Restricting along i and evaluating at the identity gives evaluation at i.
  exact congrArg (F.sectionsToGenericFiber V)
    (SheafOfModules.ihomObjEquiv_map_app (R := X.sheaf) E.obj F.obj s i (𝟙 V) m)

/-- A rational map extends uniquely to the restrictions over an open iff it preserves
the local lattices at all points of that open. -/
theorem existsUnique_overHom_iff_forall_mem (U : X.Opens) :
    (∃! φ : E.obj.over U ⟶ F.obj.over U, ∀ (V : X.Opens) [Nonempty V] (i : V ⟶ U)
      (m : Γ(E.obj, V)), F.sectionsToGenericFiber V (φ.val.app (op (Over.mk i)) m) =
        f (E.sectionsToGenericFiber V m)) ↔
      ∀ x ∈ U, Set.MapsTo f (E.localLattice x) (F.localLattice x) := by
  rcases isEmpty_or_nonempty U with hU | hU
  · have e := E.obj.ihomObjEquiv F.obj U
    refine ⟨fun _ x hx ↦ (hU.false ⟨x, hx⟩).elim, fun _ ↦ ⟨0, ?_, ?_⟩⟩
    · intro V hV i m
      exact (hU.false ⟨hV.some.val, i.le hV.some.property⟩).elim
    · intro φ _
      apply e.symm.injective
      exact ((ihom E).obj F).section_ext_of_genericFiber U fun hn ↦ (hU.false hn.some).elim
  rw [← E.existsUnique_ihomSection_iff_forall_mem F f U]
  symm
  apply (E.obj.ihomObjEquiv F.obj U).existsUnique_congr
  intro s
  constructor
  · intro hs V _ i m
    exact (ihomGenericFiberEquiv_sectionsToGenericFiber_app E F i s m).symm.trans
      (DFunLike.congr_fun hs _)
  · intro h
    obtain ⟨V, hV, hx, i⟩ :=
      exists_isAffineOpen_mem_and_subset (x := genericPoint X) (U := U) (Scheme.genericPoint_mem U)
    have : Nonempty V := ⟨⟨genericPoint X, hx⟩⟩
    apply LinearMap.ext_on_range (span_range_sectionsToGenericFiber_eq_top E V hV)
    intro m
    exact (ihomGenericFiberEquiv_sectionsToGenericFiber_app E F (homOfLE i) s m).trans
      (h V (homOfLE i) m)


/-- In dimension at most one, lattice preservation in codimension one detects extension. -/
theorem existsUnique_overHom_iff_forall_codimensionOnePoint_mem
    (U : X.Opens) (hU : ∀ x ∈ U, Order.coheight x ≤ 1) :
    (∃! φ : E.obj.over U ⟶ F.obj.over U, ∀ (V : X.Opens) [Nonempty V] (i : V ⟶ U)
      (m : Γ(E.obj, V)), F.sectionsToGenericFiber V (φ.val.app (op (Over.mk i)) m) =
        f (E.sectionsToGenericFiber V m)) ↔
      ∀ p : CodimensionOnePoint X, (p : X) ∈ U →
        Set.MapsTo f (E.localLattice p) (F.localLattice p) := by
  rw [existsUnique_overHom_iff_forall_mem,
    forall_mapsTo_localLattice_iff_forall_codimensionOnePoint_mem E F f hU]

variable (e : ((genericFiber X).obj E).obj ≃ₗ[X.functionField] ((genericFiber X).obj F).obj)

private theorem overHom_comp_eq_id {U : X.Opens} (φ : E.obj.over U ⟶ F.obj.over U)
    (ψ : F.obj.over U ⟶ E.obj.over U)
    (hφ : ∀ (V : X.Opens) [Nonempty V] (i : V ⟶ U) (m : Γ(E.obj, V)),
      F.sectionsToGenericFiber V (φ.val.app (op (Over.mk i)) m) = e (E.sectionsToGenericFiber V m))
    (hψ : ∀ (V : X.Opens) [Nonempty V] (i : V ⟶ U) (m : Γ(F.obj, V)),
      E.sectionsToGenericFiber V (ψ.val.app (op (Over.mk i)) m) =
        e.symm (F.sectionsToGenericFiber V m)) : φ ≫ ψ = 𝟙 _ := by
  apply E.overHom_ext_of_genericFiber E
  intro V _ i m
  -- The component of a composite acts by successive application.
  exact (hψ V i _).trans ((congrArg e.symm (hφ V i m)).trans (e.symm_apply_apply _))

/-- A rational isomorphism extends uniquely over an open iff it identifies the local lattices
at all points of that open. -/
theorem existsUnique_overIso_iff_forall_mem (U : X.Opens) :
    (∃! φ : E.obj.over U ≅ F.obj.over U, ∀ (V : X.Opens) [Nonempty V] (i : V ⟶ U)
      (m : Γ(E.obj, V)), F.sectionsToGenericFiber V (φ.hom.val.app (op (Over.mk i)) m) =
        e (E.sectionsToGenericFiber V m)) ↔
      ∀ x ∈ U, e '' ↑(E.localLattice x) = F.localLattice x := by
  have hf := E.existsUnique_overHom_iff_forall_mem F e.toLinearMap U
  have hg := F.existsUnique_overHom_iff_forall_mem E e.symm.toLinearMap U
  simp only [LinearEquiv.coe_toLinearMap] at hf hg
  simp_rw [Set.image_eq_iff_surjOn_mapsTo]
  constructor
  · rintro ⟨φ, hφ, _⟩
    have h := hf.mp ⟨φ.hom, hφ, fun ψ hψ ↦ E.overHom_ext_of_genericFiber F
      fun V _ i m ↦ (hψ V i m).trans (hφ V i m).symm⟩
    have hi (V : X.Opens) [Nonempty V] (i : V ⟶ U) (m : Γ(F.obj, V)) :
        E.sectionsToGenericFiber V (φ.inv.val.app (op (Over.mk i)) m) =
          e.symm (F.sectionsToGenericFiber V m) := by
      refine e.eq_symm_apply.mpr ((hφ V i _).symm.trans ?_)
      -- Evaluate the inverse law at the section m.
      exact congrArg (F.sectionsToGenericFiber V)
        (congrArg (fun g : F.obj.over U ⟶ F.obj.over U ↦ g.val.app (op (Over.mk i)) m)
          φ.inv_hom_id)
    have h' := hg.mp ⟨φ.inv, hi, fun ψ hψ ↦ F.overHom_ext_of_genericFiber E
      fun V _ i m ↦ (hψ V i m).trans (hi V i m).symm⟩
    exact fun x hx ↦ ⟨Set.RightInvOn.surjOn (fun y _ ↦ e.apply_symm_apply y) (h' x hx), h x hx⟩
  · intro h
    obtain ⟨φ, hφ, hu⟩ := hf.mpr fun x hx ↦ (h x hx).2
    obtain ⟨ψ, hψ, _⟩ := hg.mpr fun x hx ↦
      Set.LeftInvOn.mapsTo (fun y _ ↦ e.symm_apply_apply y) (h x hx).1
    exact ⟨⟨φ, ψ, E.overHom_comp_eq_id F e φ ψ hφ hψ,
      F.overHom_comp_eq_id E e.symm ψ φ hψ hφ⟩, hφ, fun χ hχ ↦ Iso.ext (hu χ.hom hχ)⟩

/-- In dimension at most one, lattice equality in codimension one detects isomorphisms. -/
theorem existsUnique_overIso_iff_forall_codimensionOnePoint_mem
    (U : X.Opens) (hU : ∀ x ∈ U, Order.coheight x ≤ 1) :
    (∃! φ : E.obj.over U ≅ F.obj.over U, ∀ (V : X.Opens) [Nonempty V] (i : V ⟶ U)
      (m : Γ(E.obj, V)), F.sectionsToGenericFiber V (φ.hom.val.app (op (Over.mk i)) m) =
        e (E.sectionsToGenericFiber V m)) ↔
      ∀ p : CodimensionOnePoint X, (p : X) ∈ U →
        e '' ↑(E.localLattice p) = F.localLattice p := by
  rw [existsUnique_overIso_iff_forall_mem]
  refine forall_mem_iff_forall_codimensionOnePoint_mem hU _ fun x hx ↦ ?_
  rw [E.localLattice_eq_top_of_coheight_eq_zero hx, F.localLattice_eq_top_of_coheight_eq_zero hx]
  simp

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
