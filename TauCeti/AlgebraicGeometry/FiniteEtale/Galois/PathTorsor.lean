/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import TauCeti.CategoryTheory.Category.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Functoriality.Path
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
the fibres at `y ≫ b` and `y ≫ a` are both identified with the fibre at `y`. For a quasi-compact,
quasi-separated, geometrically connected `k`-scheme `X`, the arithmetic exact sequence (Stacks,
tag 0BTX) identifies these with the étale paths of `X ×_k k^s`; this identification is not proved
here.

Write `s_b = mapAutFiber b` and `s_a = mapAutFiber a` for the sections of
`π₁(T, y ≫ b) → π₁(S, y)` and `π₁(T, y ≫ a) → π₁(S, y)` given by `b` and `a`, and `N_b` for the
kernel of the first homomorphism (`TauCeti.FiniteEtaleScheme.geometricKernel`). When `T` is
connected, the arithmetic paths form a `(π₁(S, y), N_b)`-torsor in the sense of
`TauCeti.IsSemilinearTorsor` (Kim, Cent. Eur. J. Math. 2010, pp. 637–642):

* `N_b` acts on the right by precomposition, simply transitively and continuously;
* `σ ∈ π₁(S, y)` acts by `γ ↦ s_a(σ) ∘ γ ∘ s_b(σ)⁻¹`, and this action is semilinear for the
  action of `π₁(S, y)` on `N_b` by conjugation through `s_b`.

Its class in continuous nonabelian `H¹(π₁(S, y), N_b)` (`TauCeti.NonabelianH1.ofTorsor`) is the
path class of `a` relative to `b` of nonabelian Chabauty (Kim, Cent. Eur. J. Math. 2010,
pp. 637–642; Kim, Invent. Math. 2005, §1, Proposition 1). It is computed by **transport**: an
arithmetic path `γ` moves the section `s_a` to the section
`t_γ(σ) = γ⁻¹ ∘ s_a(σ) ∘ γ` of `π₁(T, y ≫ b) → π₁(S, y)`
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.transport`, the section `mapAutFiberSection` of `a`
along `γ⁻¹`), and the cocycle of the point `γ` is the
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

* `TauCeti.FiniteEtaleScheme.ArithmeticPath.nonempty_iff`: arithmetic paths from `b` to `a` exist
  exactly when étale paths from `y ≫ b` to `y ≫ a` do, and
  `TauCeti.FiniteEtaleScheme.ArithmeticPath.instNonempty`: they exist when `T` is connected.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.isClosedEmbedding_iso`: the arithmetic paths form a
  closed subspace of the étale paths; they are compact, Hausdorff and totally disconnected, and so
  is the geometric kernel (`TauCeti.FiniteEtaleScheme.isClosed_geometricKernel`).
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.instIsSemilinearTorsor`: the arithmetic paths form a
  topological `N_b`-torsor with a continuous semilinear action of `π₁(S, y)`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.smul_eq_self_iff`: `σ` fixes `γ` exactly when `γ`
  carries `s_b(σ)` to `s_a(σ)`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.transport_eq_mapAutFiberSection`: the transported
  section is a section `mapAutFiberSection`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.transport_op_smul`: changing the path by `n ∈ N_b`
  conjugates the transported section by `n`, and
  `TauCeti.FiniteEtaleScheme.ArithmeticPath.isConj_transport`: the transported sections along any
  two arithmetic paths are `N_b`-conjugate.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.coe_ofPoint_apply`: the cocycle of an arithmetic path
  `γ` is `σ ↦ t_γ(σ) s_b(σ)⁻¹`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.ofTorsor_eq_continuousNonabelianH1Equiv_mk`: the class
  of the torsor is the class of any transported section.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.exists_forall_smul_eq_iff_isConj`: a fixed arithmetic
  path exists exactly when a transported section is `N_b`-conjugate to `s_b`.

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1, Proposition 1 and its proof.
* M. Kim, *Fundamental groups and Diophantine geometry*, Cent. Eur. J. Math. **8** (2010),
  633–645, pp. 637–642.
* The Stacks Project, Lemma 58.14.3 (tag 0BTX).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry PreGaloisCategory MulOpposite

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section Section

variable (f : T ⟶ S) {b : S ⟶ T} (hb : b ≫ f = 𝟙 S) (y : Spec (.of Ω) ⟶ S)

/-- The **geometric kernel** `N_b`: the kernel of the homomorphism `π₁(T, y ≫ b) → π₁(S, y)`
induced by `f`, at the image `y ≫ b` of `y` under a section `b` of `f`. -/
def geometricKernel : Subgroup (Aut (fiber (y ≫ b))) :=
  (mapAutFiber f (Category.comp_comp_eq_of_comp_eq_id y hb)).toMonoidHom.ker

variable {f hb y} in
/-- A loop at `y ≫ b` lies in the geometric kernel exactly when its image in `S` is trivial. -/
theorem mem_geometricKernel_iff {σ : Aut (fiber (y ≫ b))} :
    σ ∈ geometricKernel f hb y ↔ mapAutFiber f (Category.comp_comp_eq_of_comp_eq_id y hb) σ = 1 :=
  Iff.rfl

/-- The geometric kernel is closed. -/
theorem isClosed_geometricKernel :
    IsClosed (geometricKernel f hb y : Set (Aut (fiber (y ≫ b)))) := by
  rw [geometricKernel, MonoidHom.coe_ker]
  exact isClosed_singleton.preimage (mapAutFiber f _).continuous

instance : CompactSpace (geometricKernel f hb y) :=
  isCompact_iff_compactSpace.1 (isClosed_geometricKernel f hb y).isCompact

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
    fun σ ↦ ⟨mapAutFiber b rfl σ, mapAutFiber_mapAutFiber_of_comp_eq_id hb rfl _ σ⟩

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
    exact mapAutFiber_mapAutFiber_of_comp_eq_id hb rfl _ σ

@[simp]
theorem sectionSplitting_apply (σ : Aut (fiber y)) :
    sectionSplitting f hb y σ = mapAutFiber b rfl σ :=
  (rfl)

/-- The splitting `s_b` is continuous. -/
theorem continuous_sectionSplitting : Continuous (sectionSplitting f hb y) :=
  (mapAutFiber b rfl).continuous

/-- The action of `π₁(S, y)` on `N_b` is conjugation through the splitting `s_b`, as required by
the classification of splittings by `H¹`. -/
theorem smul_geometricKernel_eq_conjAct (σ : Aut (fiber y)) (n : geometricKernel f hb y) :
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

/-! ### Groupoid laws

`refl`, `symm` and `trans` satisfy the laws of the corresponding operations on `Iso`. -/

@[simp]
theorem symm_symm (γ : ArithmeticPath f ha hb y) : γ.symm.symm = γ :=
  ArithmeticPath.ext <| by simp

variable (f hb y) in
@[simp]
theorem refl_symm : (refl f hb y).symm = refl f hb y :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem refl_trans (γ : ArithmeticPath f ha hb y) : (refl f hb y).trans γ = γ :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem trans_refl (γ : ArithmeticPath f ha hb y) : γ.trans (refl f ha y) = γ :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem self_trans_symm (γ : ArithmeticPath f ha hb y) : γ.trans γ.symm = refl f hb y :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem symm_trans_self (γ : ArithmeticPath f ha hb y) : γ.symm.trans γ = refl f ha y :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem trans_assoc {c d : S ⟶ T} {hc : c ≫ f = 𝟙 S} {hd : d ≫ f = 𝟙 S}
    (γ : ArithmeticPath f ha hb y) (δ : ArithmeticPath f hc ha y) (ε : ArithmeticPath f hd hc y) :
    (γ.trans δ).trans ε = γ.trans (δ.trans ε) :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem trans_symm {c : S ⟶ T} {hc : c ≫ f = 𝟙 S} (γ : ArithmeticPath f ha hb y)
    (δ : ArithmeticPath f hc ha y) : (γ.trans δ).symm = δ.symm.trans γ.symm :=
  ArithmeticPath.ext <| by simp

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

/-- **Arithmetic paths from `b` to `a` exist exactly when étale paths from `y ≫ b` to `y ≫ a`
do.** -/
theorem nonempty_iff :
    Nonempty (ArithmeticPath f ha hb y) ↔ Nonempty (fiber (y ≫ b) ≅ fiber (y ≫ a)) := by
  refine ⟨fun ⟨γ⟩ ↦ ⟨γ.iso⟩, fun ⟨γ⟩ ↦ ?_⟩
  -- Correct `γ` by the image under `b` of the inverse of its image in `S`.
  let τ : Aut (fiber y) := .of (mapFiberIso f (Category.comp_comp_eq_of_comp_eq_id y hb)
    (Category.comp_comp_eq_of_comp_eq_id y ha) γ)
  refine ⟨⟨(mapAutFiber b rfl τ⁻¹).asIso ≪≫ γ, ?_⟩⟩
  rw [mapFiberIso_trans f _ (Category.comp_comp_eq_of_comp_eq_id y hb), ← mapAutFiber_apply_asIso,
    mapAutFiber_mapAutFiber_of_comp_eq_id hb rfl, Aut.inv_asIso]
  exact Iso.symm_self_id _

/-- **Arithmetic paths exist when `T` is connected**: any two sections `a`, `b` of `f` are joined
by an étale path in `T` whose image in `S` is the constant path at `y`. -/
instance instNonempty [PreconnectedSpace T] : Nonempty (ArithmeticPath f ha hb y) :=
  nonempty_iff.2 (nonempty_fiber_iso _ _)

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

/-- The topology of arithmetic paths is that of a subspace of the étale paths. -/
theorem isEmbedding_iso : Topology.IsEmbedding (iso : ArithmeticPath f ha hb y → _) :=
  ⟨isInducing_iso, fun _ _ ↦ ArithmeticPath.ext⟩

instance : T2Space (ArithmeticPath f ha hb y) :=
  T2Space.of_injective_continuous (fun _ _ ↦ ArithmeticPath.ext) continuous_iso

instance : TotallyDisconnectedSpace (ArithmeticPath f ha hb y) :=
  isEmbedding_iso.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The inverse of an arithmetic path depends continuously on it. -/
@[fun_prop]
theorem continuous_symm :
    Continuous (symm : ArithmeticPath f ha hb y → ArithmeticPath f hb ha y) :=
  isInducing_iso.continuous_iff.2 <| continuous_iso.isoSymm.congr fun γ ↦ (symm_iso γ).symm

/-- The composite of two arithmetic paths depends continuously on them. -/
theorem continuous_trans {c : S ⟶ T} {hc : c ≫ f = 𝟙 S} :
    Continuous fun p : ArithmeticPath f ha hb y × ArithmeticPath f hc ha y ↦ p.1.trans p.2 :=
  isInducing_iso.continuous_iff.2 <| ((continuous_iso.comp continuous_fst).isoTrans
    (continuous_iso.comp continuous_snd)).congr fun p ↦ (trans_iso p.1 p.2).symm

instance : ContinuousSMul (geometricKernel f hb y)ᵐᵒᵖ (ArithmeticPath f ha hb y) where
  continuous_smul := isInducing_iso.continuous_iff.2 <|
    ((continuous_autAsIso.comp (continuous_subtypeVal.comp
      (continuous_unop.comp continuous_fst))).isoTrans (continuous_iso.comp continuous_snd)).congr
        fun p ↦ (iso_op_smul p.1 p.2).symm

instance [Nonempty (ArithmeticPath f ha hb y)] :
    IsTopologicalTorsor (ArithmeticPath f ha hb y) where
  continuous_sdiv := by
    have h : Continuous fun p : ArithmeticPath f ha hb y × ArithmeticPath f ha hb y ↦
        ((p.1 /ₛ p.2).unop : Aut (fiber (y ≫ b))) :=
      (continuous_autOf.comp ((continuous_iso.comp continuous_fst).isoTrans
        (continuous_iso.comp continuous_snd).isoSymm)).congr fun p ↦ (coe_unop_sdiv p.1 p.2).symm
    exact continuous_op.comp (Topology.IsInducing.subtypeVal.continuous_iff.2 h)

/-- The space of arithmetic paths is compact. -/
instance : CompactSpace (ArithmeticPath f ha hb y) := by
  rcases isEmpty_or_nonempty (ArithmeticPath f ha hb y) with h | h
  · infer_instance
  · -- The arithmetic paths are the orbit of any one `γ` under the compact group `N_b`.
    obtain ⟨γ⟩ := id h
    exact Function.Surjective.compactSpace (f := fun n : (geometricKernel f hb y)ᵐᵒᵖ ↦ n • γ)
      (continuous_id.smul continuous_const) fun δ ↦ ⟨δ /ₛ γ, sdiv_smul δ γ⟩

/-- The arithmetic paths form a closed subspace of the étale paths. -/
theorem isClosedEmbedding_iso :
    Topology.IsClosedEmbedding (iso : ArithmeticPath f ha hb y → _) :=
  continuous_iso.isClosedEmbedding fun _ _ ↦ ArithmeticPath.ext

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
          mapAutFiber_mapAutFiber_of_comp_eq_id hb rfl,
          mapAutFiber_mapAutFiber_of_comp_eq_id ha rfl]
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
    ((continuous_autAsIso.comp ((mapAutFiber b rfl).continuous.comp continuous_fst).inv).isoTrans
      ((continuous_iso.comp continuous_snd).isoTrans
        (continuous_autAsIso.comp ((mapAutFiber a rfl).continuous.comp continuous_fst)))).congr
          fun p ↦ (iso_smul p.1 p.2).symm

/-- `π₁(S, y)` fixes the constant arithmetic path. -/
@[simp]
theorem smul_refl (σ : Aut (fiber y)) : σ • refl f hb y = refl f hb y :=
  ArithmeticPath.ext <| by
    ext1
    simp [Aut.inv_asIso]

/-- The action of `π₁(S, y)` commutes with inversion of arithmetic paths. -/
theorem smul_symm (σ : Aut (fiber y)) (γ : ArithmeticPath f ha hb y) :
    σ • γ.symm = (σ • γ).symm :=
  ArithmeticPath.ext <| by
    ext1
    simp [Aut.inv_asIso]

/-- The action of `π₁(S, y)` commutes with composition of arithmetic paths. -/
theorem smul_trans {c : S ⟶ T} {hc : c ≫ f = 𝟙 S} (σ : Aut (fiber y))
    (γ : ArithmeticPath f ha hb y) (δ : ArithmeticPath f hc ha y) :
    σ • γ.trans δ = (σ • γ).trans (σ • δ) :=
  ArithmeticPath.ext <| by
    ext1
    simp [Aut.inv_asIso]

/-- The action of `N_b` on the first path of a composite is its action on the composite. -/
@[simp]
theorem op_smul_trans {c : S ⟶ T} {hc : c ≫ f = 𝟙 S} (n : (geometricKernel f hb y)ᵐᵒᵖ)
    (γ : ArithmeticPath f ha hb y) (δ : ArithmeticPath f hc ha y) :
    (n • γ).trans δ = n • γ.trans δ :=
  ArithmeticPath.ext <| by simp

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
the splitting `σ ↦ γ⁻¹ ∘ s_a(σ) ∘ γ` of `π₁(T, y ≫ b) → π₁(S, y)`, that is, the homomorphism
`mapAutFiberPath a rfl γ⁻¹`. -/
def transport (γ : ArithmeticPath f ha hb y) :
    (sectionExtension f hb y).Splitting where
  toMonoidHom := (mapAutFiberPath a rfl γ.iso.symm).toMonoidHom
  rightInverse_rightHom σ := by
    rw [sectionExtension_rightHom]
    refine (mapAutFiber_mapAutFiberPath a rfl ha (Category.comp_comp_eq_of_comp_eq_id y ha)
      (Category.comp_comp_eq_of_comp_eq_id y hb) (Category.comp_id y) γ.iso.symm σ).trans ?_
    rw [mapFiberIso_symm, γ.mapFiberIso_iso, mapAutFiber_id]
    ext1
    simp [Iso.conjAut_apply]

/-- The transported section is the homomorphism `mapAutFiberPath a rfl γ⁻¹`. -/
theorem coe_transport (γ : ArithmeticPath f ha hb y) :
    ⇑γ.transport = mapAutFiberPath a rfl γ.iso.symm :=
  (rfl)

theorem transport_apply (γ : ArithmeticPath f ha hb y) (σ : Aut (fiber y)) :
    γ.transport σ = γ.iso.symm.conjAut (mapAutFiber a rfl σ) :=
  mapAutFiberPath_apply a rfl γ.iso.symm σ

/-- The transported section is the section `mapAutFiberSection` of `f` given by `a` and the
étale path `γ⁻¹`, whose image in `S` is the constant path. -/
theorem transport_eq_mapAutFiberSection (γ : ArithmeticPath f ha hb y) (σ : Aut (fiber y)) :
    γ.transport σ = mapAutFiberSection f a rfl (Category.comp_comp_eq_of_comp_eq_id y ha)
      (Category.comp_comp_eq_of_comp_eq_id y hb) γ.iso.symm σ := by
  have hσ : (mapFiberIso f (Category.comp_comp_eq_of_comp_eq_id y ha)
      (Category.comp_comp_eq_of_comp_eq_id y hb) γ.iso.symm).symm.conjAut σ = σ := by
    rw [mapFiberIso_symm, γ.mapFiberIso_iso]
    ext1
    simp [Iso.conjAut_apply]
  rw [transport_apply, mapAutFiberSection_apply, hσ]

/-- The transported section is continuous. -/
theorem continuous_transport (γ : ArithmeticPath f ha hb y) : Continuous γ.transport :=
  (mapAutFiberPath a rfl γ.iso.symm).continuous

/-- Transport along the constant path is the section `s_b`. -/
@[simp]
theorem transport_refl : (refl f hb y).transport = sectionSplitting f hb y :=
  DFunLike.coe_injective <| by
    rw [coe_transport, refl_iso, Iso.refl_symm, mapAutFiberPath_refl]
    exact (funext (sectionSplitting_apply f hb y)).symm

/-- **Changing the arithmetic path by `n ∈ N_b` conjugates the transported section by `n`.** -/
theorem transport_op_smul (n : geometricKernel f hb y) (γ : ArithmeticPath f ha hb y)
    (σ : Aut (fiber y)) :
    (op n • γ).transport σ = (n : Aut (fiber (y ≫ b)))⁻¹ * γ.transport σ * n := by
  have h : (Aut.of (γ.iso.symm.symm ≪≫ (op n • γ).iso.symm) : Aut (fiber (y ≫ b))) =
      (n : Aut (fiber (y ≫ b)))⁻¹ := by
    ext1
    simp [Aut.inv_asIso]
  rw [coe_transport, coe_transport, mapAutFiberPath_eq_conj a rfl γ.iso.symm, h, inv_inv]

/-- **The transported sections along any two arithmetic paths are `N_b`-conjugate.** -/
theorem isConj_transport (γ γ' : ArithmeticPath f ha hb y) :
    (sectionExtension f hb y).IsConj γ.transport γ'.transport := by
  have : Nonempty (ArithmeticPath f ha hb y) := ⟨γ⟩
  refine ⟨(γ /ₛ γ').unop⁻¹, funext fun σ ↦ ?_⟩
  conv_lhs => rw [← sdiv_smul γ γ', ← op_unop (γ /ₛ γ')]
  rw [transport_op_smul, sectionExtension_inl, InvMemClass.coe_inv, inv_inv]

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

/-- The value at `σ` of the cocycle of an arithmetic path `γ` is `t_γ(σ) s_b(σ)⁻¹`. -/
theorem coe_ofPoint_apply [Nonempty (ArithmeticPath f ha hb y)] (γ : ArithmeticPath f ha hb y)
    (σ : Aut (fiber y)) :
    (NonabelianH1.Cocycle.ofPoint (Aut (fiber y)) γ σ : Aut (fiber (y ≫ b))) =
      γ.transport σ * (mapAutFiber b rfl σ)⁻¹ := by
  rw [NonabelianH1.Cocycle.ofPoint_apply, coe_unop_sdiv]
  ext1
  simp [transport_apply, Iso.conjAut_apply]

/-- **The cocycle of an arithmetic path `γ` is the difference cocycle** `σ ↦ t_γ(σ) s_b(σ)⁻¹` of
the transported section `t_γ` relative to `s_b`. -/
theorem ofPoint_eq_toCocycleOf [Nonempty (ArithmeticPath f ha hb y)]
    (γ : ArithmeticPath f ha hb y) :
    NonabelianH1.Cocycle.ofPoint (Aut (fiber y)) γ =
      (sectionSplitting f hb y).toCocycleOf (smul_geometricKernel_eq_conjAct f hb y) γ.transport
        γ.continuous_sectionDiff_transport := by
  ext σ : 1
  refine (sectionExtension f hb y).inl_injective ?_
  rw [GroupExtension.Splitting.inl_toCocycleOf, sectionExtension_inl, coe_ofPoint_apply,
    sectionSplitting_apply]

/-- **The class of the torsor of arithmetic paths is the class of a transported section** under the
classification of splittings of `π₁(T, y ≫ b) → π₁(S, y)` by `H¹(π₁(S, y), N_b)`, relative to
`s_b`. -/
theorem ofTorsor_eq_continuousNonabelianH1Equiv_mk [Nonempty (ArithmeticPath f ha hb y)]
    (γ : ArithmeticPath f ha hb y) :
    NonabelianH1.ofTorsor (Aut (fiber y)) (ArithmeticPath f ha hb y) =
      (sectionSplitting f hb y).continuousNonabelianH1Equiv (smul_geometricKernel_eq_conjAct f hb y)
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
