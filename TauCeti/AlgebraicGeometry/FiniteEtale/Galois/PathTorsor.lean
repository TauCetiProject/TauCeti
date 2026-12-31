/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import TauCeti.CategoryTheory.Category.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality
public import TauCeti.CategoryTheory.Galois.IsoTopology
public import TauCeti.GroupTheory.GroupExtension.NonabelianH1
public import TauCeti.GroupTheory.GroupExtension.Of.Surjective
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.TopologicalTorsor
import TauCeti.CategoryTheory.Aut.Basic

/-!
# The torsor of arithmetic paths between two sections

Let `f : T ⟶ S` be a morphism of schemes with two sections `a` and `b`, and let `y` be a geometric
point of `S`. For `S = Spec k` and a `k`-scheme `T = X`, the sections are rational points of `X`
and the fundamental group `π₁(S, y)` is the absolute Galois group of `k`.

An **arithmetic path** from `b` to `a` (`TauCeti.FiniteEtaleScheme.ArithmeticPath`) is an étale
path `γ : fiber (y ≫ b) ≅ fiber (y ≫ a)` in `T` whose image in `S` (`mapFiberIso`) is the constant
path at `y`. Equivalently, on a finite étale cover pulled back from `S`, `γ` is the identity once
the fibres at `y ≫ b` and `y ≫ a` are both identified with the fibre at `y`. For a geometrically
connected `k`-scheme these are the étale paths of `X ×_k k^s`.

Write `s_b = mapAutFiber b` and `s_a = mapAutFiber a` for the sections of
`π₁(T, y ≫ b) → π₁(S, y)` and `π₁(T, y ≫ a) → π₁(S, y)` given by `b` and `a`, and `N_b` for the
kernel of the first homomorphism (`TauCeti.FiniteEtaleScheme.geometricKernel`). When `T` is
connected, the arithmetic paths form a `(π₁(S, y), N_b)`-torsor in the sense of
`TauCeti.IsSemilinearTorsor`:

* `N_b` acts on the right by precomposition, simply transitively and continuously;
* `σ ∈ π₁(S, y)` acts by `γ ↦ s_a(σ) ∘ γ ∘ s_b(σ)⁻¹`, and this action is semilinear for the
  action of `π₁(S, y)` on `N_b` by conjugation through `s_b`.

Its class in continuous nonabelian `H¹(π₁(S, y), N_b)` (`TauCeti.NonabelianH1.ofTorsor`) is the
path class of `a` relative to `b` of nonabelian Chabauty. It is computed by **transport**: an
arithmetic path `γ` moves the section `s_a` to the section
`t_γ(σ) = γ⁻¹ ∘ s_a(σ) ∘ γ` of `π₁(T, y ≫ b) → π₁(S, y)`
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.transport`), and the cocycle of the point `γ` is the
difference cocycle `σ ↦ t_γ(σ) s_b(σ)⁻¹` of `t_γ` relative to `s_b`
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.ofPoint_eq_toCocycleOf`). Hence the class of the
torsor is the class of `t_γ` in the classification of sections by `H¹`
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.ofTorsor_eq_continuousNonabelianH1Equiv_mk`), and it
is the base point exactly when some arithmetic path is fixed by `π₁(S, y)`, exactly when `t_γ` is
conjugate to `s_b` by an element of `N_b`
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.exists_forall_smul_eq_iff_isConj`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.geometricKernel f hb y`: the kernel `N_b` of
  `π₁(T, y ≫ b) → π₁(S, y)`, on which `π₁(S, y)` acts by conjugation through `s_b`.
* `TauCeti.FiniteEtaleScheme.sectionExtension f hb y`: the extension
  `1 → N_b → π₁(T, y ≫ b) → π₁(S, y) → 1`, and
  `TauCeti.FiniteEtaleScheme.sectionSplitting f hb y` its splitting `s_b`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath f ha hb y`: the arithmetic paths from `b` to `a`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.transport γ`: the splitting `t_γ` transported from `s_a`
  along `γ`.

## Main results

* `TauCeti.FiniteEtaleScheme.ArithmeticPath.instNonempty`: arithmetic paths exist when `T` is
  connected.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.instIsSemilinearTorsor`: the arithmetic paths form a
  topological `N_b`-torsor with a continuous semilinear action of `π₁(S, y)`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.smul_eq_self_iff`: `σ` fixes `γ` exactly when `γ`
  carries `s_b(σ)` to `s_a(σ)`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.transport_op_smul`: changing the path by `n ∈ N_b`
  conjugates the transported section by `n`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.ofTorsor_eq_continuousNonabelianH1Equiv_mk`: the class
  of the torsor is the class of any transported section.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.exists_forall_smul_eq_iff_isConj`: a fixed arithmetic
  path exists exactly when a transported section is `N_b`-conjugate to `s_b`.

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1, Proposition 1 and its proof.
* M. Kim, *The unipotent Albanese map and Selmer varieties for curves*, Publ. RIMS **45** (2009),
  §1.
* The Stacks Project, Lemma 58.14.3 (tag 0BTX).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry PreGaloisCategory MulOpposite

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section Section

variable (f : T ⟶ S) {b : S ⟶ T} (hb : b ≫ f = 𝟙 S) (y : Spec (.of Ω) ⟶ S)

/-- The homomorphism of fundamental groups induced by a section `b` of `f` is a section of the
homomorphism induced by `f`. -/
@[simp]
theorem mapAutFiber_mapAutFiber_of_comp_eq_id (σ : Aut (fiber y)) :
    mapAutFiber f (Category.comp_comp_eq_of_comp_eq_id y hb) (mapAutFiber b rfl σ) = σ := by
  rw [mapAutFiber_mapAutFiber hb rfl _ (Category.comp_id y), mapAutFiber_id]
  simp

/-- The **geometric kernel** `N_b`: the kernel of the homomorphism `π₁(T, y ≫ b) → π₁(S, y)`
induced by `f`, at the image `y ≫ b` of `y` under a section `b` of `f`. -/
def geometricKernel : Subgroup (Aut (fiber (y ≫ b))) :=
  (mapAutFiber f (Category.comp_comp_eq_of_comp_eq_id y hb)).toMonoidHom.ker

variable {f hb y} in
/-- A loop at `y ≫ b` lies in the geometric kernel exactly when its image in `S` is trivial. -/
theorem mem_geometricKernel_iff {σ : Aut (fiber (y ≫ b))} :
    σ ∈ geometricKernel f hb y ↔ mapAutFiber f (Category.comp_comp_eq_of_comp_eq_id y hb) σ = 1 :=
  Iff.rfl

instance : (geometricKernel f hb y).Normal :=
  MonoidHom.normal_ker (mapAutFiber f (Category.comp_comp_eq_of_comp_eq_id y hb)).toMonoidHom

/-- `π₁(S, y)` acts on the geometric kernel `N_b` by conjugation through the section
`mapAutFiber b` given by `b`. -/
instance : MulDistribMulAction (Aut (fiber y)) (geometricKernel f hb y) :=
  MulDistribMulAction.compHom _
    ((MulAut.conjNormal (H := geometricKernel f hb y)).comp (mapAutFiber b rfl).toMonoidHom)

/-- `σ ∈ π₁(S, y)` acts on `N_b` by conjugation by `mapAutFiber b rfl σ`. -/
@[simp]
theorem coe_smul_geometricKernel (σ : Aut (fiber y)) (n : geometricKernel f hb y) :
    ((σ • n : geometricKernel f hb y) : Aut (fiber (y ≫ b))) =
      mapAutFiber b rfl σ * n * (mapAutFiber b rfl σ)⁻¹ :=
  MulAut.conjNormal_apply (H := geometricKernel f hb y) (mapAutFiber b rfl σ) n

instance : ContinuousSMul (Aut (fiber y)) (geometricKernel f hb y) where
  continuous_smul := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    ((((mapAutFiber b rfl).continuous.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).mul
        ((mapAutFiber b rfl).continuous.comp continuous_fst).inv).congr fun p ↦
    (coe_smul_geometricKernel f hb y p.1 p.2).symm

/-- The extension `1 → N_b → π₁(T, y ≫ b) → π₁(S, y) → 1` given by a section `b` of `f`. -/
def sectionExtension :
    GroupExtension (geometricKernel f hb y) (Aut (fiber (y ≫ b))) (Aut (fiber y)) :=
  GroupExtension.ofSurjective
    (f := (mapAutFiber f (Category.comp_comp_eq_of_comp_eq_id y hb)).toMonoidHom)
    fun σ ↦ ⟨mapAutFiber b rfl σ, mapAutFiber_mapAutFiber_of_comp_eq_id f hb y σ⟩

/-- The inclusion of `sectionExtension f hb y` is the inclusion of the geometric kernel. -/
@[simp]
theorem sectionExtension_inl (n : geometricKernel f hb y) :
    (sectionExtension f hb y).inl n = n :=
  congrFun (congrArg DFunLike.coe (GroupExtension.ofSurjective_inl _)) n

/-- The projection of `sectionExtension f hb y` is the homomorphism induced by `f`. -/
@[simp]
theorem sectionExtension_rightHom (σ : Aut (fiber (y ≫ b))) :
    (sectionExtension f hb y).rightHom σ =
      mapAutFiber f (Category.comp_comp_eq_of_comp_eq_id y hb) σ :=
  congrFun (congrArg DFunLike.coe (GroupExtension.ofSurjective_rightHom _)) σ

/-- The inclusion of the geometric kernel carries the subspace topology. -/
theorem isInducing_sectionExtension_inl : Topology.IsInducing (sectionExtension f hb y).inl :=
  (funext (sectionExtension_inl f hb y) : ⇑(sectionExtension f hb y).inl = Subtype.val) ▸
    Topology.IsInducing.subtypeVal

/-- The splitting `s_b = mapAutFiber b` of `sectionExtension f hb y`. -/
def sectionSplitting : (sectionExtension f hb y).Splitting where
  toMonoidHom := (mapAutFiber b rfl).toMonoidHom
  rightInverse_rightHom σ := by
    rw [sectionExtension_rightHom]
    exact mapAutFiber_mapAutFiber_of_comp_eq_id f hb y σ

@[simp]
theorem sectionSplitting_apply (σ : Aut (fiber y)) :
    sectionSplitting f hb y σ = mapAutFiber b rfl σ :=
  (rfl)

/-- The splitting `s_b` is continuous. -/
theorem continuous_sectionSplitting : Continuous (sectionSplitting f hb y) :=
  (mapAutFiber b rfl).continuous

/-- The action of `π₁(S, y)` on `N_b` is conjugation through the splitting `s_b`, as required by
the classification of splittings by `H¹`. -/
theorem smul_eq_conjAct (σ : Aut (fiber y)) (n : geometricKernel f hb y) :
    σ • n = (sectionExtension f hb y).conjAct (sectionSplitting f hb y σ) n :=
  (sectionExtension f hb y).inl_injective <| by
    rw [GroupExtension.inl_conjAct_comm, sectionExtension_inl, sectionExtension_inl,
      coe_smul_geometricKernel, sectionSplitting_apply]

end Section

variable (f : T ⟶ S) {a b : S ⟶ T} (ha : a ≫ f = 𝟙 S) (hb : b ≫ f = 𝟙 S)
  (y : Spec (.of Ω) ⟶ S)

/-- An **arithmetic path** from the section `b` to the section `a` of `f` at a geometric point `y`
of `S`: an étale path from `y ≫ b` to `y ≫ a` in `T` whose image in `S` is the constant path at
`y`. -/
@[ext]
structure ArithmeticPath where
  /-- The underlying étale path in `T`. -/
  iso : fiber (y ≫ b) ≅ fiber (y ≫ a)
  /-- The image of the path in `S` is the constant path. -/
  mapFiberIso_iso : mapFiberIso f (Category.comp_comp_eq_of_comp_eq_id y hb)
    (Category.comp_comp_eq_of_comp_eq_id y ha) iso = Iso.refl (fiber y)

namespace ArithmeticPath

attribute [simp] mapFiberIso_iso

/-- The constant arithmetic path at a section. -/
def refl : ArithmeticPath f hb hb y where
  iso := Iso.refl _
  mapFiberIso_iso := mapFiberIso_refl _ _

@[simp]
theorem refl_iso : (refl f hb y).iso = Iso.refl _ :=
  (rfl)

variable {f ha hb y}

/-- The inverse of an arithmetic path. -/
def symm (γ : ArithmeticPath f ha hb y) : ArithmeticPath f hb ha y where
  iso := γ.iso.symm
  mapFiberIso_iso := by rw [mapFiberIso_symm, γ.mapFiberIso_iso, Iso.refl_symm]

@[simp]
theorem symm_iso (γ : ArithmeticPath f ha hb y) : γ.symm.iso = γ.iso.symm :=
  (rfl)

/-- The composite of two arithmetic paths. -/
def trans {c : S ⟶ T} {hc : c ≫ f = 𝟙 S} (γ : ArithmeticPath f ha hb y)
    (δ : ArithmeticPath f hc ha y) : ArithmeticPath f hc hb y where
  iso := γ.iso ≪≫ δ.iso
  mapFiberIso_iso := by
    rw [mapFiberIso_trans f _ (Category.comp_comp_eq_of_comp_eq_id y ha), γ.mapFiberIso_iso,
      δ.mapFiberIso_iso, Iso.refl_trans]

@[simp]
theorem trans_iso {c : S ⟶ T} {hc : c ≫ f = 𝟙 S} (γ : ArithmeticPath f ha hb y)
    (δ : ArithmeticPath f hc ha y) : (γ.trans δ).iso = γ.iso ≪≫ δ.iso :=
  (rfl)

/-! ### The right action of the geometric kernel -/

/-- The geometric kernel `N_b` acts on the right on arithmetic paths by precomposition:
`op n • γ` is `n` followed by `γ`. -/
instance : SMul (geometricKernel f hb y)ᵐᵒᵖ (ArithmeticPath f ha hb y) where
  smul n γ :=
    { iso := op (n.unop : Aut (fiber (y ≫ b))) • γ.iso
      mapFiberIso_iso := by
        rw [Aut.op_smul_iso_def, unop_op,
          mapFiberIso_trans f _ (Category.comp_comp_eq_of_comp_eq_id y hb),
          ← mapAutFiber_apply_asIso, mem_geometricKernel_iff.1 n.unop.property, γ.mapFiberIso_iso]
        simp }

@[simp]
theorem iso_op_smul (n : (geometricKernel f hb y)ᵐᵒᵖ) (γ : ArithmeticPath f ha hb y) :
    (n • γ).iso = (n.unop : Aut (fiber (y ≫ b))).asIso ≪≫ γ.iso :=
  (rfl)

instance : MulAction (geometricKernel f hb y)ᵐᵒᵖ (ArithmeticPath f ha hb y) where
  one_smul γ := ArithmeticPath.ext <| by simp
  mul_smul n n' γ := ArithmeticPath.ext <| by simp

/-- The element of `N_b` carrying the arithmetic path `δ` to `γ` by precomposition. -/
instance : SDiv (geometricKernel f hb y)ᵐᵒᵖ (ArithmeticPath f ha hb y) where
  sdiv γ δ := op ⟨.of (γ.iso ≪≫ δ.iso.symm), mem_geometricKernel_iff.2 <| Aut.ext <| by
    rw [mapAutFiber_apply_asIso, mapFiberIso_trans f _ (Category.comp_comp_eq_of_comp_eq_id y ha),
      mapFiberIso_symm, γ.mapFiberIso_iso, δ.mapFiberIso_iso]
    simp⟩

@[simp]
theorem coe_unop_sdiv (γ δ : ArithmeticPath f ha hb y) :
    ((γ /ₛ δ).unop : Aut (fiber (y ≫ b))) = .of (γ.iso ≪≫ δ.iso.symm) :=
  (rfl)

/-- **The arithmetic paths form a torsor under the geometric kernel**, acting on the right by
precomposition, as soon as there is one. -/
instance [Nonempty (ArithmeticPath f ha hb y)] :
    Torsor (geometricKernel f hb y)ᵐᵒᵖ (ArithmeticPath f ha hb y) where
  sdiv_smul' γ δ := ArithmeticPath.ext <| by simp
  smul_sdiv' n γ := unop_injective <| Subtype.ext <| Aut.ext <| by simp

/-- **Arithmetic paths exist when `T` is connected**: correct any étale path from `y ≫ b` to
`y ≫ a` by the image under `b` of the inverse of its image in `S`. -/
instance instNonempty [PreconnectedSpace T] : Nonempty (ArithmeticPath f ha hb y) := by
  obtain ⟨γ⟩ := nonempty_fiber_iso (y ≫ b) (y ≫ a)
  let τ : Aut (fiber y) := .of (mapFiberIso f (Category.comp_comp_eq_of_comp_eq_id y hb)
    (Category.comp_comp_eq_of_comp_eq_id y ha) γ)
  refine ⟨⟨(mapAutFiber b rfl τ⁻¹).asIso ≪≫ γ, ?_⟩⟩
  rw [mapFiberIso_trans f _ (Category.comp_comp_eq_of_comp_eq_id y hb), ← mapAutFiber_apply_asIso,
    mapAutFiber_mapAutFiber_of_comp_eq_id f hb]
  exact Iso.symm_self_id _

/-! ### Topology -/

/-- Arithmetic paths carry the topology of étale paths, that of natural isomorphisms of functors
to finite sets with discrete components. -/
instance : TopologicalSpace (ArithmeticPath f ha hb y) :=
  .induced iso inferInstance

/-- The topology of arithmetic paths is induced from that of étale paths. -/
theorem isInducing_iso : Topology.IsInducing (iso : ArithmeticPath f ha hb y → _) :=
  ⟨rfl⟩

@[fun_prop]
theorem continuous_iso : Continuous (iso : ArithmeticPath f ha hb y → _) :=
  isInducing_iso.continuous

instance : ContinuousSMul (geometricKernel f hb y)ᵐᵒᵖ (ArithmeticPath f ha hb y) where
  continuous_smul := isInducing_iso.continuous_iff.2 <|
    (continuous_asIso.comp (continuous_subtypeVal.comp
      (continuous_unop.comp continuous_fst))).isoTrans (continuous_iso.comp continuous_snd)

instance [Nonempty (ArithmeticPath f ha hb y)] :
    IsTopologicalTorsor (ArithmeticPath f ha hb y) where
  continuous_sdiv := continuous_op.comp <| Continuous.subtype_mk
    (continuous_of.comp ((continuous_iso.comp continuous_fst).isoTrans
      (continuous_iso.comp continuous_snd).isoSymm)) _

/-! ### The action of the fundamental group of `S` -/

/-- `σ ∈ π₁(S, y)` acts on arithmetic paths from `b` to `a` by `γ ↦ s_a(σ) ∘ γ ∘ s_b(σ)⁻¹`, where
`s_a = mapAutFiber a` and `s_b = mapAutFiber b`. -/
instance : SMul (Aut (fiber y)) (ArithmeticPath f ha hb y) where
  smul σ γ :=
    { iso := (mapAutFiber b rfl σ)⁻¹.asIso ≪≫ γ.iso ≪≫ (mapAutFiber a rfl σ).asIso
      mapFiberIso_iso := by
        rw [mapFiberIso_trans f _ (Category.comp_comp_eq_of_comp_eq_id y hb),
          mapFiberIso_trans f _ (Category.comp_comp_eq_of_comp_eq_id y ha),
          ← mapAutFiber_apply_asIso, ← mapAutFiber_apply_asIso, γ.mapFiberIso_iso, map_inv,
          mapAutFiber_mapAutFiber_of_comp_eq_id f hb, mapAutFiber_mapAutFiber_of_comp_eq_id f ha]
        simp }

@[simp]
theorem iso_smul (σ : Aut (fiber y)) (γ : ArithmeticPath f ha hb y) :
    (σ • γ).iso = (mapAutFiber b rfl σ)⁻¹.asIso ≪≫ γ.iso ≪≫ (mapAutFiber a rfl σ).asIso :=
  (rfl)

instance : MulAction (Aut (fiber y)) (ArithmeticPath f ha hb y) where
  one_smul γ := ArithmeticPath.ext <| by simp
  mul_smul σ τ γ := ArithmeticPath.ext <| by simp

instance : ContinuousSMul (Aut (fiber y)) (ArithmeticPath f ha hb y) where
  continuous_smul := isInducing_iso.continuous_iff.2 <|
    (continuous_asIso.comp ((mapAutFiber b rfl).continuous.comp continuous_fst).inv).isoTrans
      ((continuous_iso.comp continuous_snd).isoTrans
        (continuous_asIso.comp ((mapAutFiber a rfl).continuous.comp continuous_fst)))

/-- **The action of `π₁(S, y)` on arithmetic paths is semilinear** for its action on the
geometric kernel by conjugation through `s_b`. -/
instance instIsSemilinearTorsor [Nonempty (ArithmeticPath f ha hb y)] :
    IsSemilinearTorsor (Aut (fiber y)) (geometricKernel f hb y) (ArithmeticPath f ha hb y) where
  smul_op_smul σ n γ := ArithmeticPath.ext <| by
    simp only [iso_smul, iso_op_smul, unop_op, coe_smul_geometricKernel, Aut.mul_asIso,
      Aut.inv_asIso]
    ext1
    simp

/-- `σ` fixes the arithmetic path `γ` exactly when `γ` carries `s_b(σ)` to `s_a(σ)`. -/
theorem smul_eq_self_iff {σ : Aut (fiber y)} {γ : ArithmeticPath f ha hb y} :
    σ • γ = γ ↔ γ.iso.conjAut (mapAutFiber b rfl σ) = mapAutFiber a rfl σ := by
  have h : (σ • γ).iso = mapAutFiber a rfl σ • op (mapAutFiber b rfl σ)⁻¹ • γ.iso := by
    rw [iso_smul, Aut.smul_iso_def, Aut.op_smul_iso_def, unop_op, Iso.trans_assoc]
  rw [ArithmeticPath.ext_iff, h, smul_comm, MulOpposite.op_inv, inv_smul_eq_iff, ← Iso.conjAut_smul,
    eq_comm]
  exact ⟨IsCancelSMul.right_cancel _ _ _, congrArg (· • γ.iso)⟩

/-! ### Transport of sections -/

/-- The **transport** of the section `s_a` along an arithmetic path `γ` from `b` to `a`:
the splitting `σ ↦ γ⁻¹ ∘ s_a(σ) ∘ γ` of `π₁(T, y ≫ b) → π₁(S, y)`. -/
def transport (γ : ArithmeticPath f ha hb y) :
    (sectionExtension f hb y).Splitting where
  toMonoidHom := γ.iso.symm.conjAut.toMonoidHom.comp (mapAutFiber a rfl).toMonoidHom
  rightInverse_rightHom σ := by
    have h := mapAutFiber_conjAut f (Category.comp_comp_eq_of_comp_eq_id y ha)
      (Category.comp_comp_eq_of_comp_eq_id y hb) γ.iso.symm (mapAutFiber a rfl σ)
    rw [mapFiberIso_symm, γ.mapFiberIso_iso, mapAutFiber_mapAutFiber_of_comp_eq_id f ha] at h
    rw [sectionExtension_rightHom]
    refine h.trans ?_
    ext1
    simp [Iso.conjAut_apply]

theorem transport_apply (γ : ArithmeticPath f ha hb y) (σ : Aut (fiber y)) :
    γ.transport σ = γ.iso.symm.conjAut (mapAutFiber a rfl σ) :=
  (rfl)

/-- The transported section is continuous. -/
theorem continuous_transport (γ : ArithmeticPath f ha hb y) : Continuous γ.transport :=
  γ.iso.symm.continuous_conjAut.comp (mapAutFiber a rfl).continuous

/-- Transport along the constant path is the section `s_b`. -/
@[simp]
theorem transport_refl : (refl f hb y).transport = sectionSplitting f hb y := by
  refine DFunLike.ext _ _ fun σ ↦ ?_
  rw [transport_apply, sectionSplitting_apply, refl_iso, Iso.refl_symm]
  ext1
  simp [Iso.conjAut_apply]

/-- **Changing the arithmetic path by `n ∈ N_b` conjugates the transported section by `n`.** -/
theorem transport_op_smul (n : geometricKernel f hb y) (γ : ArithmeticPath f ha hb y)
    (σ : Aut (fiber y)) :
    (op n • γ).transport σ = (n : Aut (fiber (y ≫ b)))⁻¹ * γ.transport σ * n := by
  ext1
  simp [transport_apply, Iso.conjAut_apply]

/-- **Transport along a composite is iterated transport.** -/
theorem transport_trans {c : S ⟶ T} {hc : c ≫ f = 𝟙 S} (γ : ArithmeticPath f ha hb y)
    (δ : ArithmeticPath f hc ha y) (σ : Aut (fiber y)) :
    (γ.trans δ).transport σ = γ.iso.symm.conjAut (δ.transport σ) := by
  ext1
  simp [transport_apply, Iso.conjAut_apply]

/-- The arithmetic path `γ` is fixed by `σ` exactly when the transported section agrees with
`s_b` at `σ`. -/
theorem smul_eq_self_iff_transport_eq {σ : Aut (fiber y)} {γ : ArithmeticPath f ha hb y} :
    σ • γ = γ ↔ γ.transport σ = sectionSplitting f hb y σ := by
  rw [smul_eq_self_iff, transport_apply, sectionSplitting_apply, ← Iso.conjAut_symm_apply,
    MulEquiv.symm_apply_eq, eq_comm]

/-! ### The class of the torsor -/


/-- The difference of the transported section and `s_b` is continuous, so that it is a continuous
cocycle. -/
theorem continuous_sectionDiff_transport (γ : ArithmeticPath f ha hb y) :
    Continuous (GroupExtension.sectionDiff γ.transport.toSection
      (sectionSplitting f hb y).toSection) :=
  (GroupExtension.Splitting.continuous_sectionDiff_iff (isInducing_sectionExtension_inl f hb y)
    (continuous_sectionSplitting f hb y)).2 γ.continuous_transport

/-- **The cocycle of an arithmetic path `γ` is the difference cocycle** `σ ↦ t_γ(σ) s_b(σ)⁻¹` of
the transported section `t_γ` relative to `s_b`. -/
theorem ofPoint_eq_toCocycleOf [Nonempty (ArithmeticPath f ha hb y)]
    (γ : ArithmeticPath f ha hb y) :
    NonabelianH1.Cocycle.ofPoint (Aut (fiber y)) γ =
      (sectionSplitting f hb y).toCocycleOf (smul_eq_conjAct f hb y) γ.transport
        γ.continuous_sectionDiff_transport := by
  ext σ : 1
  have hc := GroupExtension.Splitting.inl_toCocycleOf (sectionSplitting f hb y)
    (smul_eq_conjAct f hb y) γ.transport γ.continuous_sectionDiff_transport σ
  rw [sectionExtension_inl] at hc
  rw [NonabelianH1.Cocycle.ofPoint_apply_eq_iff, ArithmeticPath.ext_iff, iso_smul, iso_op_smul,
    unop_op, hc, Aut.mul_asIso, transport_apply, Iso.conjAut_apply, sectionSplitting_apply]
  ext1
  simp

/-- **The class of the torsor of arithmetic paths is the class of a transported section** under the
classification of splittings of `π₁(T, y ≫ b) → π₁(S, y)` by `H¹(π₁(S, y), N_b)`, relative to
`s_b`. -/
theorem ofTorsor_eq_continuousNonabelianH1Equiv_mk [Nonempty (ArithmeticPath f ha hb y)]
    (γ : ArithmeticPath f ha hb y) :
    NonabelianH1.ofTorsor (Aut (fiber y)) (ArithmeticPath f ha hb y) =
      (sectionSplitting f hb y).continuousNonabelianH1Equiv (smul_eq_conjAct f hb y)
        (isInducing_sectionExtension_inl f hb y) (continuous_sectionSplitting f hb y)
        (GroupExtension.ContinuousConjClasses.mk γ.transport γ.continuous_transport) := by
  rw [NonabelianH1.ofTorsor_eq_mk γ, ofPoint_eq_toCocycleOf,
    GroupExtension.Splitting.continuousNonabelianH1Equiv_mk]

/-- **Neutral path classes.** Some arithmetic path from `b` to `a` is fixed by `π₁(S, y)` exactly
when the section transported along any arithmetic path `γ` is conjugate to `s_b` by an element of
the geometric kernel. -/
theorem exists_forall_smul_eq_iff_isConj (γ : ArithmeticPath f ha hb y) :
    (∃ δ : ArithmeticPath f ha hb y, ∀ σ : Aut (fiber y), σ • δ = δ) ↔
      (sectionExtension f hb y).IsConj γ.transport (sectionSplitting f hb y) := by
  have : Nonempty (ArithmeticPath f ha hb y) := ⟨γ⟩
  rw [← NonabelianH1.ofTorsor_eq_one_iff, NonabelianH1.ofTorsor_eq_mk γ, ofPoint_eq_toCocycleOf,
    GroupExtension.Splitting.mk_toCocycleOf_eq_one_iff]

end ArithmeticPath

end TauCeti.FiniteEtaleScheme
