/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.LisseMonodromy.Basic
import Mathlib.Algebra.Module.TransferInstance
import TauCeti.AlgebraicGeometry.Sites.Etale.GermExt
import TauCeti.AlgebraicGeometry.Sites.Etale.LocallyConstant.Germ
import TauCeti.CategoryTheory.Galois.SmoothRepresentation
import TauCeti.CategoryTheory.Sites.Point.Basic

/-!
# The monodromy equivalence for locally constant sheaves of finite modules

Let `S` be a connected scheme with a geometric point `x` and let `Λ` be a ring. The functor
`TauCeti.FiniteEtaleScheme.finiteLocallyConstantMonodromy Λ x` sends an étale sheaf of `Λ`-modules
on `S` which is locally constant with finite values to its stalk at `x` with the monodromy action of
the étale fundamental group. This file proves that it is an equivalence onto the finite `Λ`-modules
with a continuous linear action of the étale fundamental group, that is the smooth representations
whose underlying set is finite. When `Λ` is finite these sheaves are the finite lisse sheaves. No
hypothesis on the characteristic of `Λ` or the residue characteristics of `S` is needed. The
finiteness of the values is needed: a locally constant sheaf with infinite values, on a nodal curve
for instance, need not become constant on a finite étale cover.

Full faithfulness is `TauCeti.FiniteEtaleScheme.full_finiteLocallyConstantMonodromy` and
`TauCeti.FiniteEtaleScheme.faithful_finiteLocallyConstantMonodromy`. For essential surjectivity, a
finite continuous representation `M` is in particular a finite set with a continuous action, so it
is the stalk of a finite locally constant sheaf of sets `T`. A section of `T` over `U` has a value
in `M` at each geometric point of `U` joined to `x` by a path, and is determined by these values.
Locally the sections of `T` are the members of families `m ↦ s m` with values `σ • m`, where `σ`
depends on the point but not on `m`. As `M` is a representation, the values of the sections over `U`
form a submodule, so `T` is a sheaf of modules, and these families trivialize it.

## Main definitions

* `TauCeti.FiniteEtaleScheme.finiteLocallyConstantMonodromyEquivalence`: the equivalence between
  locally constant sheaves of finite `Λ`-modules and finite continuous representations of the étale
  fundamental group.
* `TauCeti.VanishingCycles.lisseMonodromyEquiv`: for a finite ring `Λ`, the equivalence between
  finite lisse sheaves and finite continuous representations.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§4–7.
* The Stacks Project, Section 58.6 (tag 0BND), *Fundamental groups of schemes*.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry PreGaloisCategory
  TauCeti.AlgebraicGeometry.Scheme

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S : Scheme.{u}} {Λ : Type u} [Ring Λ] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {x : Spec (.of Ω) ⟶ S}

section Construction

variable {M : Type u} [AddCommGroup M] [Module Λ M]

/-- A finite locally constant sheaf of sets whose stalk at `x` is a given representation, as a set
with an action of the étale fundamental group. -/
private structure SetModel (ρ : Representation Λ (EtaleFundamentalGroup x) M) where
  sheaf : FiniteLocallyConstantSheaf S
  equiv : (finiteLocallyConstantStalk x).obj sheaf ≃ M
  equiv_smul (σ : EtaleFundamentalGroup x) (a : (finiteLocallyConstantStalk x).obj sheaf) :
    equiv (σ • a) = ρ σ (equiv a)

variable (x) in
/-- A geometric point of `S` with a lift to `U` and a path from `x`. -/
private structure PathPoint (U : S.Etale) where
  {K : Type u}
  [field : Field K]
  [isSepClosed : IsSepClosed K]
  pt : Spec (.of K) ⟶ S
  path : EtalePath x pt
  lift : (Scheme.pointSmallEtale pt).fiber.obj U

attribute [local instance] PathPoint.field PathPoint.isSepClosed

/-- The image of a lifted geometric point under a morphism of étale `S`-schemes. -/
private noncomputable def PathPoint.map {U V : S.Etale} (f : U ⟶ V) (i : PathPoint x U) :
    PathPoint x V :=
  ⟨i.pt, i.path, (Scheme.pointSmallEtale i.pt).fiber.map f i.lift⟩

namespace SetModel

variable {ρ : Representation Λ (EtaleFundamentalGroup x) M} (D : SetModel ρ)

/-- The sections over `U`. -/
private abbrev Sec (U : S.Etale) : Type u := D.sheaf.obj.obj.obj (op U)

/-- The restriction of sections. -/
private abbrev res {U V : S.Etale} (f : V ⟶ U) (s : D.Sec U) : D.Sec V :=
  D.sheaf.obj.obj.map f.op s

/-- The value in `M` of a section at a lifted geometric point joined to `x` by a path: its germ
there, transported back to `x`. -/
private noncomputable def ev {U : S.Etale} (i : PathPoint x U) (s : D.Sec U) : M :=
  D.equiv ((stalkPathIso i.path).inv.app D.sheaf
    ((Scheme.pointSmallEtale i.pt).toPresheafFiber U i.lift D.sheaf.obj.obj s))

private theorem ev_res {U V : S.Etale} (f : V ⟶ U) (i : PathPoint x V) (s : D.Sec U) :
    D.ev i (D.res f s) = D.ev (i.map f) s :=
  congrArg (fun a ↦ D.equiv ((stalkPathIso i.path).inv.app D.sheaf a))
    ((Scheme.pointSmallEtale i.pt).toPresheafFiber_w_apply f i.lift D.sheaf.obj.obj s)

private theorem ev_eq_iff {U : S.Etale} (i : PathPoint x U) (s t : D.Sec U) :
    D.ev i s = D.ev i t ↔ ∃ (V : S.Etale) (f : V ⟶ U)
      (v : (Scheme.pointSmallEtale i.pt).fiber.obj V),
      (Scheme.pointSmallEtale i.pt).fiber.map f v = i.lift ∧ D.res f s = D.res f t := by
  rw [← (Scheme.pointSmallEtale i.pt).toPresheafFiber_eq_iff']
  refine (D.equiv.injective.eq_iff).trans ?_
  exact ((stalkPathIso i.path).app D.sheaf).toEquiv.symm.injective.eq_iff

private theorem ev_injective [ConnectedSpace S] {U : S.Etale} {s t : D.Sec U}
    (h : ∀ i : PathPoint x U, D.ev i s = D.ev i t) : s = t := by
  refine Scheme.eq_of_forall_toPresheafFiber_eq D.sheaf.obj fun K _ _ y u ↦ ?_
  obtain ⟨γ⟩ := nonempty_fiber_iso x y
  exact ((stalkPathIso γ).app D.sheaf).toEquiv.symm.injective
    (D.equiv.injective (h ⟨y, γ, u⟩))

/-- Families of values which come locally from sections come from a section. -/
private theorem exists_section [ConnectedSpace S] {U : S.Etale} (f : PathPoint x U → M)
    (h : ∀ i : PathPoint x U, ∃ (V : S.Etale) (g : V ⟶ U)
      (v : (Scheme.pointSmallEtale i.pt).fiber.obj V),
      (Scheme.pointSmallEtale i.pt).fiber.map g v = i.lift ∧
        ∃ r : D.Sec V, ∀ j, D.ev j r = f (j.map g)) :
    ∃ s : D.Sec U, ∀ i, D.ev i s = f i := by
  have map_comp {V W : S.Etale} (g : V ⟶ U) (k : W ⟶ V) (j : PathPoint x W) :
      j.map (k ≫ g) = (j.map k).map g :=
    congrArg (fun u ↦ (⟨j.pt, j.path, u⟩ : PathPoint x U))
      (ConcreteCategory.congr_hom ((Scheme.pointSmallEtale j.pt).fiber.map_comp k g) j.lift)
  let R : Sieve U :=
    { arrows V g := ∃ r : D.Sec V, ∀ j, D.ev j r = f (j.map g)
      downward_closed := by
        rintro V W g ⟨r, hr⟩ k
        exact ⟨D.res k r, fun j ↦ by rw [ev_res, hr, map_comp]⟩ }
  have hR : R ∈ Scheme.smallEtaleTopology S U :=
    (Scheme.mem_smallEtaleTopology_iff_forall_fiber R).2 fun K _ _ y u ↦ by
      obtain ⟨γ⟩ := nonempty_fiber_iso x y
      obtain ⟨V, g, v, hv, hr⟩ := h ⟨y, γ, u⟩
      exact ⟨V, g, v, hr, hv⟩
  choose r hr using fun (V : S.Etale) (g : V ⟶ U) (hg : R g) ↦ hg
  have hcompat : Presieve.FamilyOfElements.Compatible (P := D.sheaf.obj.obj) (R := R.arrows) r := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ hw
    refine D.ev_injective fun j ↦ ?_
    rw [ev_res, ev_res, hr, hr, ← map_comp, ← map_comp, hw]
  obtain ⟨s, hs, -⟩ := (isSheaf_iff_isSheaf_of_type _ _).1 D.sheaf.obj.property R hR r hcompat
  refine ⟨s, fun i ↦ ?_⟩
  obtain ⟨V, g, v, hv, hg⟩ := h i
  have hi : (⟨i.pt, i.path, v⟩ : PathPoint x V).map g = i :=
    congrArg (fun u ↦ (⟨i.pt, i.path, u⟩ : PathPoint x U)) hv
  have h' := D.ev_res g ⟨i.pt, i.path, v⟩ s
  rw [show D.res g s = r V g hg from hs g hg, hr, hi] at h'
  exact h'.symm

/-- A family of sections over `V` indexed by `M` whose values at each point are the elements of `M`
moved by an element of the fundamental group. -/
private def IsFrame {V : S.Etale} (a : M → D.Sec V) : Prop :=
  ∀ i : PathPoint x V, ∃ σ : EtaleFundamentalGroup x, ∀ m, D.ev i (a m) = ρ σ m

private theorem IsFrame.res {V W : S.Etale} {a : M → D.Sec V} (ha : D.IsFrame a) (f : W ⟶ V) :
    D.IsFrame fun m ↦ D.res f (a m) := fun i ↦ by
  obtain ⟨σ, hσ⟩ := ha (i.map f)
  exact ⟨σ, fun m ↦ by rw [ev_res, hσ]⟩

/-- Every section agrees with a member of a given frame near a given point. -/
private theorem IsFrame.exists_res_eq {V : S.Etale} {a : M → D.Sec V} (ha : D.IsFrame a)
    (i : PathPoint x V) (s : D.Sec V) :
    ∃ (W : S.Etale) (f : W ⟶ V) (w : (Scheme.pointSmallEtale i.pt).fiber.obj W) (m : M),
      (Scheme.pointSmallEtale i.pt).fiber.map f w = i.lift ∧ D.res f s = D.res f (a m) := by
  obtain ⟨σ, hσ⟩ := ha i
  obtain ⟨W, f, w, hw, h⟩ := (D.ev_eq_iff i s (a (ρ σ⁻¹ (D.ev i s)))).1
    (by rw [hσ, Representation.self_inv_apply])
  exact ⟨W, f, w, _, hw, h⟩

variable [Finite M] [ρ.IsSmooth]

/-- There is a frame over a finite étale `S`-scheme with nonempty geometric fibre. -/
private theorem exists_isFrame [ConnectedSpace S] :
    ∃ (X : FiniteEtaleScheme S) (_ : (fiber x).obj X) (a : M → D.Sec ((toEtale S).obj X)),
      D.IsFrame a := by
  obtain ⟨X, htriv⟩ := exists_pointedGaloisObject_apply_eq_of_isSmooth (fiber x) ρ
  have := X.isGalois
  choose g hg using fun p : (fiber x).obj X.obj ↦ MulAction.exists_smul_eq
    (EtaleFundamentalGroup x) X.pt p
  -- The section attached to `m` has germ `ρ σ m` at `σ • X.pt`.
  have key (m : M) : ∃ s : D.Sec ((toEtale S).obj X.obj), ∀ p : (fiber x).obj X.obj,
      D.equiv (germ x p D.sheaf.obj s) = ρ (g p) m := by
    let δ : (finiteLocallyConstantStalk x).obj ((toFiniteLocallyConstantSheaf S).obj X.obj) ≃
        (fiber x).obj X.obj := ((toFiniteLocallyConstantSheafCompStalkIso x).app X.obj).toEquiv
    have hδ (σ : EtaleFundamentalGroup x) (p : (fiber x).obj X.obj) :
        δ.symm (σ • p) = σ • δ.symm p :=
      toFiniteLocallyConstantSheafCompStalkIso_inv_app_smul X.obj σ p
    obtain ⟨φ, hφ⟩ := exists_finiteLocallyConstantStalk_map_eq (x := x)
      (F := (toFiniteLocallyConstantSheaf S).obj X.obj) (G := D.sheaf)
      (fun a ↦ D.equiv.symm (ρ (g (δ a)) m)) fun σ a ↦ by
        obtain ⟨p, rfl⟩ := δ.symm.surjective a
        refine (congrArg (fun q ↦ D.equiv.symm (ρ (g q) m))
          ((Equiv.eq_symm_apply δ).1 (hδ σ p).symm)).trans ?_
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_eq,
          D.equiv_smul, Equiv.apply_symm_apply, ← mul_apply_eq_comp, ← map_mul]
        exact htriv _ _ (by rw [hg, mul_smul, hg]) m
    refine ⟨φ.hom.hom.app _ (𝟙 _), fun p ↦ ?_⟩
    have h₁ : δ.symm p = germ x p ((toSheaf S).obj X.obj) (𝟙 _) :=
      toFiniteLocallyConstantSheafCompStalkIso_inv_app_apply x X.obj p
    rw [← Equiv.eq_symm_apply]
    refine (germ_naturality_apply x p φ.hom _).symm.trans ?_
    refine (congrArg ((finiteLocallyConstantStalk x).map φ) h₁.symm).trans ((hφ _).trans ?_)
    rw [Equiv.apply_symm_apply]
  choose a ha using key
  refine ⟨X.obj, X.pt, a, fun i ↦ ?_⟩
  obtain ⟨p, hp⟩ := ((fiberCompInclIso i.pt).app X.obj).toEquiv.surjective i.lift
  let u : (Scheme.pointSmallEtale i.pt).fiber.obj ((toEtale S).obj X.obj) :=
    (fiberCompInclIso i.pt).hom.app X.obj p
  have hi : (⟨i.pt, i.path, u⟩ : PathPoint x _) = i :=
    congrArg (fun u ↦ (⟨i.pt, i.path, u⟩ : PathPoint x ((toEtale S).obj X.obj))) hp
  refine ⟨g (i.path.inv.app X.obj p), fun m ↦ ?_⟩
  refine (congrArg (fun j ↦ D.ev j (a m)) hi.symm).trans (Eq.trans ?_ (ha m _))
  have h := stalkPathIso_inv_app_germ i.path D.sheaf p (a m)
  rw [germ_def i.pt] at h
  exact congrArg D.equiv h

/-- There is a frame near every point. -/
private theorem exists_isFrame_near [ConnectedSpace S] {U : S.Etale} (i : PathPoint x U) :
    ∃ (V : S.Etale) (f : V ⟶ U) (v : (Scheme.pointSmallEtale i.pt).fiber.obj V)
      (a : M → D.Sec V), (Scheme.pointSmallEtale i.pt).fiber.map f v = i.lift ∧ D.IsFrame a := by
  obtain ⟨X, p, a, ha⟩ := D.exists_isFrame
  let q : (Scheme.pointSmallEtale i.pt).fiber.obj ((toEtale S).obj X) :=
    (fiberCompInclIso i.pt).hom.app X (i.path.hom.app X p)
  obtain ⟨V, v, f, g, hv, -⟩ := (Scheme.pointSmallEtale i.pt).exists_fiber_map_eq_fiber_map_eq
    i.lift q
  exact ⟨V, f, v, _, hv, ha.res D g⟩

variable [ConnectedSpace S]

/-- Applying to the values of two sections a binary operation on `M` that commutes with `ρ` gives
the values of a section: near each point, both sections are members of one frame. -/
private theorem exists_ev_eq_map₂ {U : S.Etale} (L : M → M → M)
    (hL : ∀ σ m m', ρ σ (L m m') = L (ρ σ m) (ρ σ m')) (s t : D.Sec U) :
    ∃ r : D.Sec U, ∀ i, D.ev i r = L (D.ev i s) (D.ev i t) := by
  refine D.exists_section _ fun i ↦ ?_
  obtain ⟨V, f, v, a, hv, ha⟩ := D.exists_isFrame_near i
  -- Shrink the neighbourhood until both sections belong to the frame.
  obtain ⟨V₁, f₁, v₁, m, hv₁, h₁⟩ := ha.exists_res_eq D ⟨i.pt, i.path, v⟩ (D.res f s)
  obtain ⟨V₂, f₂, v₂, m', hv₂, h₂⟩ := (ha.res D f₁).exists_res_eq D ⟨i.pt, i.path, v₁⟩
    (D.res f₁ (D.res f t))
  refine ⟨V₂, f₂ ≫ f₁ ≫ f, v₂, by simp [hv₁, hv₂, hv], D.res f₂ (D.res f₁ (a (L m m'))),
    fun j ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := (ha.res D f₁).res D f₂ j
  have e (s : D.Sec U) : D.res (f₂ ≫ f₁ ≫ f) s = D.res f₂ (D.res f₁ (D.res f s)) := by
    simp [res]
  rw [hσ, ← ev_res, ← ev_res, e, e, h₁, h₂, hσ, hσ, hL]

/-- The values of the sections over `U`, as a submodule of the families of elements of `M`. -/
private noncomputable def values (U : S.Etale) : Submodule Λ (PathPoint x U → M) where
  carrier := Set.range fun s i ↦ D.ev i s
  zero_mem' := by
    -- No section is at hand yet, so the zero family is glued directly from frame members.
    obtain ⟨s, hs⟩ := D.exists_section (U := U) 0 fun i ↦ by
      obtain ⟨V, f, v, a, hv, ha⟩ := D.exists_isFrame_near i
      refine ⟨V, f, v, hv, a 0, fun j ↦ ?_⟩
      obtain ⟨σ, hσ⟩ := ha j
      rw [hσ, map_zero, Pi.zero_apply]
    exact ⟨s, funext hs⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    obtain ⟨r, hr⟩ := D.exists_ev_eq_map₂ (· + ·) (fun σ ↦ map_add (ρ σ)) s t
    exact ⟨r, funext hr⟩
  smul_mem' := by
    rintro c _ ⟨s, rfl⟩
    obtain ⟨r, hr⟩ := D.exists_ev_eq_map₂ (fun m _ ↦ c • m) (fun σ m _ ↦ map_smul (ρ σ) c m) s s
    exact ⟨r, funext hr⟩

/-- Sections are determined by their values. -/
private noncomputable def equivValues (U : S.Etale) : D.Sec U ≃ D.values U :=
  Equiv.ofInjective _ fun _ _ h ↦ D.ev_injective (congrFun h)

/-- The module of sections over `U`: its operations are those of `M` on values. -/
private noncomputable def sections (U : S.Etale) : ModuleCat.{u} Λ :=
  letI := (D.equivValues U).addCommGroup
  letI := (D.equivValues U).addEquiv.module Λ
  ModuleCat.of Λ (D.Sec U)

private theorem ev_add {U : S.Etale} (i : PathPoint x U) (s t : D.sections U) :
    D.ev i (s + t : D.sections U) = D.ev i s + D.ev i t := by
  -- The addition of `D.sections U`, a module on `D.Sec U` by `ModuleCat.of`, is transferred from
  -- `D.values U` along `equivValues` (`Equiv.add_def`).
  have h : D.equivValues U (s + t) = D.equivValues U s + D.equivValues U t :=
    (congrArg (D.equivValues U) ((D.equivValues U).add_def s t)).trans
      ((D.equivValues U).apply_symm_apply _)
  -- The value at `i` of a section is the `i`-th coordinate of its image under `equivValues`.
  exact congrFun (congrArg Subtype.val h) i

private theorem ev_smul {U : S.Etale} (i : PathPoint x U) (c : Λ) (s : D.sections U) :
    D.ev i (c • s : D.sections U) = c • D.ev i s := by
  -- The scalar multiplication of `D.sections U` is transferred from `D.values U` along
  -- `equivValues` (`Equiv.smul_def`).
  have h : D.equivValues U (c • s) = c • D.equivValues U s :=
    (congrArg (D.equivValues U) ((D.equivValues U).smul_def c s)).trans
      ((D.equivValues U).apply_symm_apply _)
  exact congrFun (congrArg Subtype.val h) i

/-- The presheaf of modules of sections. -/
private noncomputable def modulePresheaf : S.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj U := D.sections U.unop
  map {U V} f := ModuleCat.ofHom (X := D.sections U.unop) (Y := D.sections V.unop)
    { toFun s := D.res f.unop s
      map_add' s t := D.ev_injective fun i ↦ by
        refine (D.ev_res f.unop i _).trans ((D.ev_add _ s t).trans (Eq.trans ?_
          (D.ev_add i _ _).symm))
        exact congrArg₂ (· + ·) (D.ev_res f.unop i s).symm (D.ev_res f.unop i t).symm
      map_smul' c s := D.ev_injective fun i ↦ by
        refine (D.ev_res f.unop i _).trans ((D.ev_smul _ c s).trans (Eq.trans ?_
          (D.ev_smul i _ _).symm))
        exact congrArg (c • ·) (D.ev_res f.unop i s).symm }
  map_id U := by
    ext s
    exact ConcreteCategory.congr_hom (D.sheaf.obj.obj.map_id U) s
  map_comp f g := by
    ext s
    exact ConcreteCategory.congr_hom (D.sheaf.obj.obj.map_comp f g) s

/-- The sheaf of modules of sections. -/
private noncomputable def moduleSheaf : Sheaf (Scheme.smallEtaleTopology S) (ModuleCat.{u} Λ) :=
  ⟨D.modulePresheaf,
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
      (Presheaf.isSheaf_of_isSheaf_comp _ _ (CategoryTheory.forget AddCommGrpCat.{u})
        D.sheaf.obj.property)⟩

private theorem toPresheafFiber_eq_iff {U : S.Etale} (i : PathPoint x U) (s t : D.sections U) :
    (Scheme.pointSmallEtale i.pt).toPresheafFiber U i.lift D.moduleSheaf.obj s =
        (Scheme.pointSmallEtale i.pt).toPresheafFiber U i.lift D.moduleSheaf.obj t ↔
      D.ev i s = D.ev i t :=
  ((Scheme.pointSmallEtale i.pt).toPresheafFiber_eq_iff' (P := D.moduleSheaf.obj) ..).trans
    (D.ev_eq_iff i s t).symm

private theorem isLocallyConstantIn_moduleSheaf :
    D.moduleSheaf.IsLocallyConstantIn (Scheme.smallEtaleTopology S)
      (fun N : ModuleCat.{u} Λ ↦ Finite N) := by
  obtain ⟨X, p, a, ha⟩ := D.exists_isFrame
  let φ : ModuleCat.of Λ M ⟶ D.moduleSheaf.obj.obj (op ((toEtale S).obj X)) :=
    ModuleCat.ofHom (Y := D.sections ((toEtale S).obj X))
      { toFun := a
        map_add' m m' := D.ev_injective fun i ↦ by
          obtain ⟨σ, hσ⟩ := ha i
          refine Eq.trans ?_ (D.ev_add i _ _).symm
          rw [hσ, hσ, hσ, map_add]
        map_smul' c m := D.ev_injective fun i ↦ by
          obtain ⟨σ, hσ⟩ := ha i
          refine Eq.trans ?_ (D.ev_smul i _ _).symm
          rw [hσ, hσ, map_smul, RingHom.id_apply] }
  -- `X` covers `S`, since all its geometric fibres are nonempty.
  have hX : Surjective ((toEtale S).obj X).hom := ⟨fun s ↦ by
    let y := S.fromSpecAlgebraicClosure s
    obtain ⟨γ⟩ := nonempty_fiber_iso x y
    let q : (Scheme.pointSmallEtale y).fiber.obj ((toEtale S).obj X) :=
      (fiberCompInclIso y).hom.app X (γ.hom.app X p)
    exact ⟨_, (Scheme.pointSmallEtaleFiberObjToPreimage y
      (S.fromSpecAlgebraicClosure_apply s _) q).property⟩⟩
  refine Sheaf.IsLocallyConstantIn.of_bijective_germ D.moduleSheaf ((toEtale S).obj X).hom φ
    (fun K _ _ y u ↦ ?_) (inferInstanceAs (Finite M))
  obtain ⟨γ⟩ := nonempty_fiber_iso x y
  let i : PathPoint x ((toEtale S).obj X) := ⟨y, γ, u⟩
  obtain ⟨σ, hσ⟩ := ha i
  refine ⟨fun m m' h ↦ ?_, fun b ↦ ?_⟩
  · have := (D.toPresheafFiber_eq_iff i (a m) (a m')).1 h
    rw [hσ, hσ] at this
    simpa using congrArg (ρ σ⁻¹) this
  · obtain ⟨U, u', s, rfl⟩ := (Scheme.pointSmallEtale y).toPresheafFiber_jointly_surjective b
    obtain ⟨W, w, f, g, rfl, rfl⟩ :=
      (Scheme.pointSmallEtale y).exists_fiber_map_eq_fiber_map_eq u' u
    let j : PathPoint x W := ⟨y, γ, w⟩
    refine ⟨ρ σ⁻¹ (D.ev j (D.res f s)), ?_⟩
    refine ((Scheme.pointSmallEtale y).toPresheafFiber_w_apply g w D.moduleSheaf.obj _).symm.trans
      (Eq.trans ?_ ((Scheme.pointSmallEtale y).toPresheafFiber_w_apply f w D.moduleSheaf.obj s))
    refine (D.toPresheafFiber_eq_iff j (D.res g (a _)) (D.res f s)).2 ?_
    exact (D.ev_res g j _).trans ((hσ _).trans (ρ.self_inv_apply σ _))

/-- The locally constant sheaf of modules of sections. -/
private noncomputable def moduleModel : FiniteLocallyConstantModuleSheaf S Λ :=
  ⟨D.moduleSheaf, D.isLocallyConstantIn_moduleSheaf⟩

/-- The sheaf of sets underlying `D.moduleModel` is `D.sheaf`. -/
private noncomputable def forgetModuleModelIso :
    (forgetModule S Λ).obj D.moduleModel ≅ D.sheaf :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (NatIso.ofComponents fun _ ↦ Iso.refl _))

/-- The stalk of `D.moduleModel` at `x` is `M`, as a set. -/
private noncomputable def stalkEquiv : (etaleStalk Λ x).obj D.moduleModel.obj ≃ M :=
  (forgetModuleStalkEquiv x D.moduleModel).trans
    (((finiteLocallyConstantStalk x).mapIso D.forgetModuleModelIso).toEquiv.trans D.equiv)

private theorem stalkEquiv_toPresheafFiber {U : S.Etale}
    (u : (Scheme.pointSmallEtale x).fiber.obj U) (s : D.sections U) :
    D.stalkEquiv ((Scheme.pointSmallEtale x).toPresheafFiber U u D.moduleSheaf.obj s) =
      D.ev ⟨x, Iso.refl _, u⟩ s := by
  refine congrArg D.equiv ?_
  refine (congrArg ((finiteLocallyConstantStalk x).map D.forgetModuleModelIso.hom)
    (forgetModuleStalkEquiv_toPresheafFiber D.moduleModel U u s)).trans ?_
  refine ((Scheme.pointSmallEtale x).toPresheafFiber_naturality_apply
    D.forgetModuleModelIso.hom.hom.hom U u _).trans ?_
  rw [stalkPathIso_refl]
  -- `forgetModuleModelIso` has identity components (`Iso.refl`), so both sides are the germ of
  -- `s` at `u`.
  rfl

private theorem stalkEquiv_monodromyRepresentation (σ : EtaleFundamentalGroup x)
    (a : (etaleStalk Λ x).obj D.moduleModel.obj) :
    D.stalkEquiv (monodromyRepresentation x D.moduleModel σ a) = ρ σ (D.stalkEquiv a) := by
  refine Eq.trans (congrArg D.equiv ?_) (D.equiv_smul σ _)
  exact (congrArg ((finiteLocallyConstantStalk x).map D.forgetModuleModelIso.hom)
    (forgetModuleStalkEquiv_monodromyRepresentation D.moduleModel σ a)).trans
      (finiteLocallyConstantStalk_map_smul _ σ _)

/-- The stalk of `D.moduleModel` at `x` is `M`. -/
private noncomputable def stalkLinearEquiv : (etaleStalk Λ x).obj D.moduleModel.obj ≃ₗ[Λ] M where
  __ := D.stalkEquiv
  map_add' a b := by
    obtain ⟨U, u, s, t, rfl, rfl⟩ :=
      (Scheme.pointSmallEtale x).toPresheafFiber_jointly_surjective₂ (P := D.moduleSheaf.obj) a b
    -- The underlying function is `D.stalkEquiv`.
    change D.stalkEquiv _ = D.stalkEquiv _ + D.stalkEquiv _
    refine (congrArg D.stalkEquiv (map_add ((Scheme.pointSmallEtale x).toPresheafFiber U u
      D.moduleSheaf.obj).hom s t).symm).trans ?_
    refine (D.stalkEquiv_toPresheafFiber u _).trans ((D.ev_add _ s t).trans ?_)
    exact congrArg₂ (· + ·) (D.stalkEquiv_toPresheafFiber u s).symm
      (D.stalkEquiv_toPresheafFiber u t).symm
  map_smul' c a := by
    obtain ⟨U, u, s, rfl⟩ :=
      (Scheme.pointSmallEtale x).toPresheafFiber_jointly_surjective (P := D.moduleSheaf.obj) a
    -- The underlying function is `D.stalkEquiv`.
    change D.stalkEquiv _ = c • D.stalkEquiv _
    refine (congrArg D.stalkEquiv (map_smul ((Scheme.pointSmallEtale x).toPresheafFiber U u
      D.moduleSheaf.obj).hom c s).symm).trans ?_
    refine (D.stalkEquiv_toPresheafFiber u _).trans ((D.ev_smul _ c s).trans ?_)
    exact congrArg (c • ·) (D.stalkEquiv_toPresheafFiber u s).symm

end SetModel

end Construction

variable [ConnectedSpace S]

/-- **Every finite continuous representation of the fundamental group is a monodromy
representation.** -/
public instance essSurj_finiteLocallyConstantMonodromy :
    (finiteLocallyConstantMonodromy (S := S) Λ x).EssSurj where
  mem_essImage V := by
    have : Finite V.obj.obj.V := V.property
    let ρ := V.obj.obj.ρ
    have : ρ.IsSmooth := V.obj.property
    -- The action of the fundamental group on the underlying set of `V` through `ρ`.
    let : MulAction (EtaleFundamentalGroup x) V.obj.obj.V := MulAction.compHom _ ρ
    have hsmul (σ : EtaleFundamentalGroup x) (m : V.obj.obj.V) : σ • m = ρ σ m := by
      rw [MulAction.compHom_smul_def, Module.End.smul_def]
    have hstab (m : V.obj.obj.V) :
        MulAction.stabilizer (EtaleFundamentalGroup x) m = ρ.stabilizer m := by
      ext σ
      rw [MulAction.mem_stabilizer_iff, Representation.mem_stabilizer, hsmul]
    obtain ⟨T, e, he⟩ := exists_equiv_finiteLocallyConstantStalk (x := x) V.obj.obj.V
      fun m ↦ hstab m ▸ Representation.IsSmooth.isOpen_stabilizer (ρ := ρ) m
    let D : SetModel ρ := ⟨T, e, fun σ a ↦ (he σ a).trans (hsmul σ _)⟩
    exact ⟨D.moduleModel, ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso D.stalkLinearEquiv fun σ ↦
      LinearMap.ext fun a ↦ D.stalkEquiv_monodromyRepresentation σ a)⟩⟩

/-- The monodromy functor is an equivalence of categories. -/
public instance isEquivalence_finiteLocallyConstantMonodromy :
    (finiteLocallyConstantMonodromy (S := S) Λ x).IsEquivalence where

variable (Λ x) in
/-- **Locally constant sheaves of finite modules are finite continuous representations.** For a
connected scheme `S` with a geometric point `x`, the stalk at `x` with its monodromy action is an
equivalence from étale sheaves of `Λ`-modules on `S` which are locally constant with finite values
to finite `Λ`-modules with a continuous linear action of the étale fundamental group at `x`. -/
public noncomputable def finiteLocallyConstantMonodromyEquivalence :
    FiniteLocallyConstantModuleSheaf S Λ ≌ FiniteSmoothRep.{u} Λ (EtaleFundamentalGroup x) :=
  (finiteLocallyConstantMonodromy Λ x).asEquivalence

/-- The functor of `finiteLocallyConstantMonodromyEquivalence` is the stalk with its monodromy
action. -/
@[simp]
public theorem finiteLocallyConstantMonodromyEquivalence_functor :
    (finiteLocallyConstantMonodromyEquivalence (S := S) Λ x).functor =
      finiteLocallyConstantMonodromy Λ x :=
  (rfl)

end TauCeti.FiniteEtaleScheme

namespace TauCeti.VanishingCycles

open FiniteEtaleScheme

variable {S : Scheme.{u}} [ConnectedSpace S] {Λ : Type u} [Ring Λ] [Finite Λ]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] {x : Spec (.of Ω) ⟶ S}

variable (Λ x) in
/-- **Finite lisse sheaves are finite continuous representations.** For a finite ring `Λ` and a
connected scheme `S` with a geometric point `x`, the stalk at `x` with its monodromy action is an
equivalence from finite lisse étale sheaves of `Λ`-modules on `S` to finite `Λ`-modules with a
continuous linear action of the étale fundamental group at `x`. -/
public noncomputable def lisseMonodromyEquiv :
    ObjectProperty.FullSubcategory (fun F : Sheaf (Scheme.smallEtaleTopology S) (ModuleCat.{u} Λ) ↦
      F.IsFiniteLisse) ≌ FiniteSmoothRep.{u} Λ (EtaleFundamentalGroup x) :=
  (ObjectProperty.fullSubcategoryCongr (funext fun _ ↦
    propext Sheaf.isLocallyConstantIn_finite_iff_isFiniteLisse.symm)).trans
      (finiteLocallyConstantMonodromyEquivalence Λ x)

/-- `lisseMonodromyEquiv` sends a finite lisse sheaf to its stalk with the monodromy
representation. -/
@[simp]
public theorem lisseMonodromyEquiv_functor_obj
    (F : ObjectProperty.FullSubcategory (fun F : Sheaf (Scheme.smallEtaleTopology S)
      (ModuleCat.{u} Λ) ↦ F.IsFiniteLisse)) :
    (lisseMonodromyEquiv Λ x).functor.obj F = (finiteLocallyConstantMonodromy Λ x).obj
      ⟨F.obj, Sheaf.isLocallyConstantIn_finite_iff_isFiniteLisse.2 F.property⟩ :=
  (rfl)

/-- `lisseMonodromyEquiv` sends a morphism of finite lisse sheaves to the induced map of stalks with
their monodromy representations. -/
public theorem lisseMonodromyEquiv_functor_map
    {F G : ObjectProperty.FullSubcategory (fun F : Sheaf (Scheme.smallEtaleTopology S)
      (ModuleCat.{u} Λ) ↦ F.IsFiniteLisse)} (f : F ⟶ G) :
    (lisseMonodromyEquiv Λ x).functor.map f =
      eqToHom (lisseMonodromyEquiv_functor_obj F) ≫
        (finiteLocallyConstantMonodromy Λ x).map (ObjectProperty.homMk f.hom) ≫
          eqToHom (lisseMonodromyEquiv_functor_obj G).symm := by
  simp only [lisseMonodromyEquiv, finiteLocallyConstantMonodromyEquivalence,
    Equivalence.trans_functor, Functor.comp_map, Functor.asEquivalence_functor]
  -- Both functors send `F` to the same object, so the remaining `eqToHom` is the identity.
  exact (Category.id_comp _).symm

end TauCeti.VanishingCycles
