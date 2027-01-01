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
# The torsor of arithmetic paths between two endpoints

Let `f : T ⟶ S` be a morphism of schemes and let `a`, `b` be geometric points of `T` over the same
geometric point `y` of `S`. For `S = Spec k` and a `k`-scheme `T = X`, the fundamental group
`π₁(S, y)` is the absolute Galois group of `k`, and the image `y ≫ b` of `y` under a rational
point `b` of `X` is such a geometric point.

An **arithmetic path** from `b` to `a` (`TauCeti.FiniteEtaleScheme.ArithmeticPath`) is an étale
path `γ : fiber b ≅ fiber a` in `T` whose image in `S` (`mapFiberIso`) is the constant path at `y`.
Equivalently, on a finite étale cover pulled back from `S`, `γ` is the identity once the fibres at
`b` and `a` are both identified with the fibre at `y`. For a quasi-compact, quasi-separated,
geometrically connected `k`-scheme `X`, the arithmetic exact sequence (Stacks, tag 0BTX)
identifies these with the étale paths of `X ×_k k^s`; this identification is not proved here.

Write `N_b` for the kernel of `π₁(T, b) → π₁(S, y)`
(`TauCeti.FiniteEtaleScheme.geometricKernel`). It acts on the right on arithmetic paths by
precomposition, simply transitively and continuously.

An **endpoint** over `y` (`TauCeti.FiniteEtaleScheme.Endpoint`) is a geometric point `b` over `y`
together with a continuous section `s_b` of `π₁(T, b) → π₁(S, y)`; a section `b` of `f` gives the
endpoint `y ≫ b` with `s_b = mapAutFiber b`
(`TauCeti.FiniteEtaleScheme.Endpoint.ofSection`). Between two endpoints, the arithmetic paths form
a `(π₁(S, y), N_b)`-torsor in the sense of `TauCeti.IsSemilinearTorsor` (Kim, Cent. Eur. J. Math.
2010, pp. 637–642): `σ ∈ π₁(S, y)` acts by `γ ↦ s_a(σ) ∘ γ ∘ s_b(σ)⁻¹`, and this action is
semilinear for the action of `π₁(S, y)` on `N_b` by conjugation through `s_b`.

The types `N_b` and `ArithmeticPath` depend only on the points of the endpoints, while these two
actions also depend on the sections `s_a` and `s_b`. So the actions are not global instances but
definitions taking the endpoints explicitly
(`TauCeti.FiniteEtaleScheme.Endpoint.geometricKernelAction` and
`TauCeti.FiniteEtaleScheme.ArithmeticPath.endpointAction`), to be enabled with
`attribute [local instance]`, or with `letI` when several sections at one point are compared.

Its class in continuous nonabelian `H¹(π₁(S, y), N_b)` (`TauCeti.NonabelianH1.ofTorsor`) is the
path class of `a` relative to `b` of nonabelian Chabauty (Kim, Cent. Eur. J. Math. 2010,
pp. 637–642; Kim, Invent. Math. 2005, §1, Proposition 1). It is computed by **transport**: an
arithmetic path `γ` moves the section `s_a` to the section
`t_γ(σ) = γ⁻¹ ∘ s_a(σ) ∘ γ` of `π₁(T, b) → π₁(S, y)`
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.transport`; for the endpoint of a section `a` of `f`,
it is the section `mapAutFiberSection` of `a` along `γ⁻¹`), and the cocycle of the point `γ` is the
difference cocycle `σ ↦ t_γ(σ) s_b(σ)⁻¹` of `t_γ` relative to `s_b`
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.ofPoint_eq_toCocycleOf`). Hence the class of the
torsor is the class of `t_γ` in the classification of sections by `H¹`
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.ofTorsor_eq_continuousNonabelianH1Equiv_mk`), and it
is the base point exactly when some arithmetic path is fixed by `π₁(S, y)`, exactly when `t_γ` is
conjugate to `s_b` by an element of `N_b`
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.exists_forall_smul_eq_iff_isConj`).

## Main definitions

* `TauCeti.FiniteEtaleScheme.geometricKernel f hb`: the kernel `N_b` of `π₁(T, b) → π₁(S, y)`.
* `TauCeti.FiniteEtaleScheme.Endpoint f y`: a geometric point of `T` over `y` with a continuous
  section of the induced homomorphism of fundamental groups, and
  `TauCeti.FiniteEtaleScheme.Endpoint.ofSection` the endpoint given by a section of `f`.
* `TauCeti.FiniteEtaleScheme.Endpoint.extension b`: the extension
  `1 → N_b → π₁(T, b) → π₁(S, y) → 1`, on whose kernel `π₁(S, y)` acts by conjugation through
  `s_b`, and
  `TauCeti.FiniteEtaleScheme.Endpoint.splitting b` its splitting `s_b`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath f ha hb`: the arithmetic paths from `b` to `a`.
* `TauCeti.FiniteEtaleScheme.Endpoint.geometricKernelAction b` and
  `TauCeti.FiniteEtaleScheme.ArithmeticPath.endpointAction a b`: the actions of `π₁(S, y)` on
  `N_b` and on the arithmetic paths from `b` to `a`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.transport γ`: the splitting `t_γ` transported from `s_a`
  along `γ`.

## Main results

* `TauCeti.FiniteEtaleScheme.ArithmeticPath.nonempty_iff`: when `π₁(T, b) → π₁(S, y)` is
  surjective, arithmetic paths from `b` to `a` exist exactly when étale paths do, and
  `TauCeti.FiniteEtaleScheme.ArithmeticPath.instNonempty`: they exist between two endpoints when
  `T` is connected.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.isClosedEmbedding_iso`: the arithmetic paths form a
  closed subspace of the étale paths; they are compact, Hausdorff and totally disconnected, and so
  is the geometric kernel (`TauCeti.FiniteEtaleScheme.isClosed_geometricKernel`).
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.instIsSemilinearTorsor`: the arithmetic paths between
  two endpoints form a topological `N_b`-torsor with a continuous semilinear action of
  `π₁(S, y)`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.smul_eq_self_iff`: `σ` fixes `γ` exactly when `γ`
  carries `s_b(σ)` to `s_a(σ)`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.coe_transport_ofSection` and
  `TauCeti.FiniteEtaleScheme.ArithmeticPath.transport_eq_mapAutFiberSection`: from the endpoint of
  a section of `f`, the transported section is `mapAutFiberPath`, and a section
  `mapAutFiberSection`.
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

section Kernel

variable (f : T ⟶ S) {b : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (hb : b ≫ f = y)

/-- The **geometric kernel** `N_b`: the kernel of the homomorphism `π₁(T, b) → π₁(S, y)` induced
by `f`, at a geometric point `b` of `T` over `y`. -/
def geometricKernel : Subgroup (Aut (fiber b)) :=
  (mapAutFiber f hb).toMonoidHom.ker

variable {f hb} in
/-- A loop at `b` lies in the geometric kernel exactly when its image in `S` is trivial. -/
@[simp]
theorem mem_geometricKernel_iff {σ : Aut (fiber b)} :
    σ ∈ geometricKernel f hb ↔ mapAutFiber f hb σ = 1 :=
  Iff.rfl

/-- The image in `S` of an element of the geometric kernel is trivial. -/
@[simp]
theorem mapAutFiber_coe_geometricKernel (n : geometricKernel f hb) : mapAutFiber f hb n = 1 :=
  mem_geometricKernel_iff.1 n.property

/-- The geometric kernel is closed. -/
theorem isClosed_geometricKernel : IsClosed (geometricKernel f hb : Set (Aut (fiber b))) := by
  rw [geometricKernel, MonoidHom.coe_ker]
  exact isClosed_singleton.preimage (mapAutFiber f _).continuous

instance : CompactSpace (geometricKernel f hb) :=
  isCompact_iff_compactSpace.1 (isClosed_geometricKernel f hb).isCompact

instance : (geometricKernel f hb).Normal :=
  MonoidHom.normal_ker (mapAutFiber f hb).toMonoidHom

end Kernel

/-- An **endpoint** of `f` over a geometric point `y` of `S`: a geometric point `pt` of `T` over
`y`, together with a continuous section `s = sect` of the homomorphism `π₁(T, pt) → π₁(S, y)`
induced by `f`. A section of `f` gives an endpoint (`Endpoint.ofSection`), but the section of
fundamental groups need not come from a section of `f`. -/
structure Endpoint (f : T ⟶ S) (y : Spec (.of Ω) ⟶ S) where
  /-- The underlying geometric point of `T`. -/
  pt : Spec (.of Ω) ⟶ T
  /-- The point lies over `y`. -/
  comp_eq : pt ≫ f = y
  /-- The section `π₁(S, y) →ₜ* π₁(T, pt)`. -/
  sect : Aut (fiber y) →ₜ* Aut (fiber pt)
  /-- `sect` is a section of the homomorphism induced by `f`. -/
  mapAutFiber_sect (σ : Aut (fiber y)) : mapAutFiber f comp_eq (sect σ) = σ

namespace Endpoint

attribute [simp] mapAutFiber_sect

/-- Two endpoints are equal when their points are equal and their sections agree after transport
along that equality. -/
@[ext (iff := false)]
theorem ext {f : T ⟶ S} {y : Spec (.of Ω) ⟶ S} {b b' : Endpoint f y} (h : b.pt = b'.pt)
    (hs : ∀ σ, mapAutFiber (𝟙 T) (by rw [Category.comp_id, h]) (b.sect σ) = b'.sect σ) :
    b = b' := by
  obtain ⟨pt, _, sect, _⟩ := b
  obtain ⟨pt', _, sect', _⟩ := b'
  dsimp only at h hs
  subst h
  congr
  ext σ : 1
  rw [← hs, mapAutFiber_id, ContinuousMonoidHom.coe_id, id_eq]

section OfSection

variable {f : T ⟶ S} {b : S ⟶ T} (hb : b ≫ f = 𝟙 S) (y : Spec (.of Ω) ⟶ S)

/-- The endpoint given by a section `b` of `f`: the point `y ≫ b`, with the section
`mapAutFiber b` of `π₁(T, y ≫ b) → π₁(S, y)`. Its body is exposed so that its point is `y ≫ b` by
definition. -/
@[expose] def ofSection : Endpoint f y where
  pt := y ≫ b
  comp_eq := Category.comp_comp_eq_of_comp_eq_id y hb
  sect := mapAutFiber b rfl
  mapAutFiber_sect := mapAutFiber_mapAutFiber_of_comp_eq_id hb rfl _

/-- The point of the endpoint of a section `b` is `y ≫ b`. -/
theorem ofSection_pt : (ofSection hb y).pt = y ≫ b :=
  (rfl)

/-- The section of fundamental groups of the endpoint of a section `b` is `mapAutFiber b`. -/
@[simp]
theorem ofSection_sect_apply (σ : Aut (fiber y)) : (ofSection hb y).sect σ = mapAutFiber b rfl σ :=
  (rfl)

end OfSection

variable {f : T ⟶ S} {y : Spec (.of Ω) ⟶ S} (b : Endpoint f y)

/-- The homomorphism of fundamental groups at an endpoint is surjective. -/
theorem mapAutFiber_surjective : Function.Surjective (mapAutFiber f b.comp_eq) :=
  fun σ ↦ ⟨b.sect σ, b.mapAutFiber_sect σ⟩

/-- `π₁(S, y)` acts on the geometric kernel `N_b` at an endpoint by conjugation through its
section `s_b`. This is not a global instance: the type `N_b` depends only on the point of `b`, and
two endpoints with the same point and different sections give different actions on it. -/
@[implicit_reducible]
def geometricKernelAction : MulDistribMulAction (Aut (fiber y)) (geometricKernel f b.comp_eq) :=
  MulDistribMulAction.compHom _
    ((MulAut.conjNormal (H := geometricKernel f b.comp_eq)).comp b.sect.toMonoidHom)

attribute [local instance] geometricKernelAction

/-- `σ ∈ π₁(S, y)` acts on `N_b` by conjugation by `s_b(σ)`. -/
@[simp]
theorem coe_smul_geometricKernel (σ : Aut (fiber y)) (n : geometricKernel f b.comp_eq) :
    ((σ • n : geometricKernel f b.comp_eq) : Aut (fiber b.pt)) = b.sect σ * n * (b.sect σ)⁻¹ :=
  MulAut.conjNormal_apply (H := geometricKernel f b.comp_eq) (b.sect σ) n

instance : ContinuousSMul (Aut (fiber y)) (geometricKernel f b.comp_eq) where
  continuous_smul := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    (((b.sect.continuous.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd)).mul
        (b.sect.continuous.comp continuous_fst).inv).congr fun p ↦
    (coe_smul_geometricKernel b p.1 p.2).symm

/-- The extension `1 → N_b → π₁(T, b) → π₁(S, y) → 1` at an endpoint `b`. -/
def extension : GroupExtension (geometricKernel f b.comp_eq) (Aut (fiber b.pt)) (Aut (fiber y)) :=
  GroupExtension.ofSurjective (f := (mapAutFiber f b.comp_eq).toMonoidHom) b.mapAutFiber_surjective

/-- The inclusion of `b.extension` is the inclusion of the geometric kernel. -/
@[simp]
theorem extension_inl (n : geometricKernel f b.comp_eq) : b.extension.inl n = n :=
  congrFun (congrArg DFunLike.coe (GroupExtension.ofSurjective_inl _)) n

/-- The projection of `b.extension` is the homomorphism induced by `f`. -/
@[simp]
theorem extension_rightHom (σ : Aut (fiber b.pt)) :
    b.extension.rightHom σ = mapAutFiber f b.comp_eq σ :=
  congrFun (congrArg DFunLike.coe (GroupExtension.ofSurjective_rightHom _)) σ

/-- The inclusion of the geometric kernel carries the subspace topology. -/
theorem isInducing_extension_inl : Topology.IsInducing b.extension.inl :=
  (funext b.extension_inl : ⇑b.extension.inl = Subtype.val) ▸ Topology.IsInducing.subtypeVal

/-- The splitting `s_b` of `b.extension`. -/
def splitting : b.extension.Splitting where
  toMonoidHom := b.sect.toMonoidHom
  rightInverse_rightHom σ := by
    rw [extension_rightHom, MonoidHom.toFun_eq_coe, ContinuousMonoidHom.coe_toMonoidHom]
    exact b.mapAutFiber_sect σ

@[simp]
theorem splitting_apply (σ : Aut (fiber y)) : b.splitting σ = b.sect σ :=
  (rfl)

/-- The splitting `s_b` is continuous. -/
theorem continuous_splitting : Continuous b.splitting :=
  b.sect.continuous

/-- The action of `π₁(S, y)` on `N_b` is conjugation through the splitting `s_b`, as required by
the classification of splittings by `H¹`. -/
theorem smul_geometricKernel_eq_conjAct (σ : Aut (fiber y)) (n : geometricKernel f b.comp_eq) :
    σ • n = b.extension.conjAct (b.splitting σ) n :=
  b.extension.inl_injective <| by
    rw [GroupExtension.inl_conjAct_comm, extension_inl, extension_inl, coe_smul_geometricKernel,
      splitting_apply]

end Endpoint

variable (f : T ⟶ S) {a b : Spec (.of Ω) ⟶ T} {y : Spec (.of Ω) ⟶ S} (ha : a ≫ f = y)
  (hb : b ≫ f = y)

/-- An **arithmetic path** from `b` to `a`, two geometric points of `T` over the same geometric
point `y` of `S`: an étale path from `b` to `a` in `T` whose image in `S` is the constant path at
`y`. -/
@[ext]
structure ArithmeticPath where
  /-- The underlying étale path in `T`. -/
  iso : fiber b ≅ fiber a
  /-- The image of the path in `S` is the constant path. -/
  mapFiberIso_iso : mapFiberIso f hb ha iso = Iso.refl (fiber y)

namespace ArithmeticPath

attribute [simp] mapFiberIso_iso

/-- The constant arithmetic path at a point. -/
def refl : ArithmeticPath f hb hb where
  iso := Iso.refl _
  mapFiberIso_iso := mapFiberIso_refl _ _

@[simp]
theorem refl_iso : (refl f hb).iso = Iso.refl _ :=
  (rfl)

variable {f ha hb}

/-- The inverse of an arithmetic path. -/
def symm (γ : ArithmeticPath f ha hb) : ArithmeticPath f hb ha where
  iso := γ.iso.symm
  mapFiberIso_iso := by rw [mapFiberIso_symm, γ.mapFiberIso_iso, Iso.refl_symm]

@[simp]
theorem symm_iso (γ : ArithmeticPath f ha hb) : γ.symm.iso = γ.iso.symm :=
  (rfl)

/-- The composite of two arithmetic paths. -/
def trans {c : Spec (.of Ω) ⟶ T} {hc : c ≫ f = y} (γ : ArithmeticPath f ha hb)
    (δ : ArithmeticPath f hc ha) : ArithmeticPath f hc hb where
  iso := γ.iso ≪≫ δ.iso
  mapFiberIso_iso := by
    rw [mapFiberIso_trans f _ ha, γ.mapFiberIso_iso, δ.mapFiberIso_iso, Iso.refl_trans]

@[simp]
theorem trans_iso {c : Spec (.of Ω) ⟶ T} {hc : c ≫ f = y} (γ : ArithmeticPath f ha hb)
    (δ : ArithmeticPath f hc ha) : (γ.trans δ).iso = γ.iso ≪≫ δ.iso :=
  (rfl)

/-! ### Groupoid laws

`refl`, `symm` and `trans` satisfy the laws of the corresponding operations on `Iso`. -/

@[simp]
theorem symm_symm (γ : ArithmeticPath f ha hb) : γ.symm.symm = γ :=
  ArithmeticPath.ext <| by simp

variable (f hb) in
@[simp]
theorem refl_symm : (refl f hb).symm = refl f hb :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem refl_trans (γ : ArithmeticPath f ha hb) : (refl f hb).trans γ = γ :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem trans_refl (γ : ArithmeticPath f ha hb) : γ.trans (refl f ha) = γ :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem self_trans_symm (γ : ArithmeticPath f ha hb) : γ.trans γ.symm = refl f hb :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem symm_trans_self (γ : ArithmeticPath f ha hb) : γ.symm.trans γ = refl f ha :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem trans_assoc {c d : Spec (.of Ω) ⟶ T} {hc : c ≫ f = y} {hd : d ≫ f = y}
    (γ : ArithmeticPath f ha hb) (δ : ArithmeticPath f hc ha) (ε : ArithmeticPath f hd hc) :
    (γ.trans δ).trans ε = γ.trans (δ.trans ε) :=
  ArithmeticPath.ext <| by simp

@[simp]
theorem trans_symm {c : Spec (.of Ω) ⟶ T} {hc : c ≫ f = y} (γ : ArithmeticPath f ha hb)
    (δ : ArithmeticPath f hc ha) : (γ.trans δ).symm = δ.symm.trans γ.symm :=
  ArithmeticPath.ext <| by simp

/-! ### The right action of the geometric kernel -/

/-- The geometric kernel `N_b` acts on the right on arithmetic paths by precomposition:
`op n • γ` is `n` followed by `γ`. -/
instance : SMul (geometricKernel f hb)ᵐᵒᵖ (ArithmeticPath f ha hb) where
  smul n γ :=
    { iso := op (n.unop : Aut (fiber b)) • γ.iso
      mapFiberIso_iso := by
        rw [Aut.op_smul_iso_def, unop_op, mapFiberIso_trans f _ hb, ← mapAutFiber_apply_asIso,
          mapAutFiber_coe_geometricKernel, γ.mapFiberIso_iso]
        simp }

@[simp]
theorem iso_op_smul (n : (geometricKernel f hb)ᵐᵒᵖ) (γ : ArithmeticPath f ha hb) :
    (n • γ).iso = (n.unop : Aut (fiber b)).asIso ≪≫ γ.iso :=
  (rfl)

instance : MulAction (geometricKernel f hb)ᵐᵒᵖ (ArithmeticPath f ha hb) where
  one_smul γ := ArithmeticPath.ext <| by simp
  mul_smul n n' γ := ArithmeticPath.ext <| by simp

/-- The element of `N_b` carrying the arithmetic path `δ` to `γ` by precomposition. -/
instance : SDiv (geometricKernel f hb)ᵐᵒᵖ (ArithmeticPath f ha hb) where
  sdiv γ δ := op ⟨.of (γ.iso ≪≫ δ.iso.symm), mem_geometricKernel_iff.2 <| Aut.ext <| by
    rw [mapAutFiber_apply_asIso, mapFiberIso_trans f _ ha, mapFiberIso_symm, γ.mapFiberIso_iso,
      δ.mapFiberIso_iso]
    simp⟩

@[simp]
theorem coe_unop_sdiv (γ δ : ArithmeticPath f ha hb) :
    ((γ /ₛ δ).unop : Aut (fiber b)) = .of (γ.iso ≪≫ δ.iso.symm) :=
  (rfl)

/-- **The arithmetic paths form a torsor under the geometric kernel**, acting on the right by
precomposition, as soon as there is one. -/
instance [Nonempty (ArithmeticPath f ha hb)] :
    Torsor (geometricKernel f hb)ᵐᵒᵖ (ArithmeticPath f ha hb) where
  sdiv_smul' γ δ := ArithmeticPath.ext <| by simp
  smul_sdiv' n γ := unop_injective <| Subtype.ext <| Aut.ext <| by simp

/-- The action of `N_b` on the first path of a composite is its action on the composite. -/
@[simp]
theorem op_smul_trans {c : Spec (.of Ω) ⟶ T} {hc : c ≫ f = y} (n : (geometricKernel f hb)ᵐᵒᵖ)
    (γ : ArithmeticPath f ha hb) (δ : ArithmeticPath f hc ha) :
    (n • γ).trans δ = n • γ.trans δ :=
  ArithmeticPath.ext <| by simp

/-- **Arithmetic paths from `b` to `a` exist exactly when étale paths do**, provided that every
loop at `y` lifts to a loop at `b`. -/
theorem nonempty_iff (h : Function.Surjective (mapAutFiber f hb)) :
    Nonempty (ArithmeticPath f ha hb) ↔ Nonempty (fiber b ≅ fiber a) := by
  refine ⟨fun ⟨γ⟩ ↦ ⟨γ.iso⟩, fun ⟨γ⟩ ↦ ?_⟩
  -- Correct `γ` by a lift of the inverse of its image in `S`.
  obtain ⟨ρ, hρ⟩ := h (Aut.of (mapFiberIso f hb ha γ))⁻¹
  refine ⟨⟨ρ.asIso ≪≫ γ, ?_⟩⟩
  rw [mapFiberIso_trans f _ hb, ← mapAutFiber_apply_asIso, hρ, Aut.inv_asIso]
  exact Iso.symm_self_id _

/-- **Arithmetic paths between two endpoints exist when `T` is connected**: they are joined by an
étale path in `T` whose image in `S` is the constant path at `y`. -/
instance instNonempty [PreconnectedSpace T] {a b : Endpoint f y} :
    Nonempty (ArithmeticPath f a.comp_eq b.comp_eq) :=
  (nonempty_iff b.mapAutFiber_surjective).2 (nonempty_fiber_iso _ _)

/-! ### Topology -/

/-- Arithmetic paths carry the topology of étale paths, that of natural isomorphisms of functors
to finite sets with discrete components. -/
instance : TopologicalSpace (ArithmeticPath f ha hb) :=
  .induced iso inferInstance

/-- The topology of arithmetic paths is induced from that of étale paths. -/
theorem isInducing_iso : Topology.IsInducing (iso : ArithmeticPath f ha hb → _) :=
  ⟨rfl⟩

@[fun_prop]
theorem continuous_iso : Continuous (iso : ArithmeticPath f ha hb → _) :=
  isInducing_iso.continuous

/-- The topology of arithmetic paths is that of a subspace of the étale paths. -/
theorem isEmbedding_iso : Topology.IsEmbedding (iso : ArithmeticPath f ha hb → _) :=
  ⟨isInducing_iso, fun _ _ ↦ ArithmeticPath.ext⟩

instance : T2Space (ArithmeticPath f ha hb) :=
  T2Space.of_injective_continuous (fun _ _ ↦ ArithmeticPath.ext) continuous_iso

instance : TotallyDisconnectedSpace (ArithmeticPath f ha hb) :=
  isEmbedding_iso.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The inverse of an arithmetic path depends continuously on it. -/
@[fun_prop]
theorem continuous_symm : Continuous (symm : ArithmeticPath f ha hb → ArithmeticPath f hb ha) :=
  isInducing_iso.continuous_iff.2 <| continuous_iso.isoSymm.congr fun γ ↦ (symm_iso γ).symm

/-- The composite of two arithmetic paths depends continuously on them. -/
theorem continuous_trans {c : Spec (.of Ω) ⟶ T} {hc : c ≫ f = y} :
    Continuous fun p : ArithmeticPath f ha hb × ArithmeticPath f hc ha ↦ p.1.trans p.2 :=
  isInducing_iso.continuous_iff.2 <| ((continuous_iso.comp continuous_fst).isoTrans
    (continuous_iso.comp continuous_snd)).congr fun p ↦ (trans_iso p.1 p.2).symm

instance : ContinuousSMul (geometricKernel f hb)ᵐᵒᵖ (ArithmeticPath f ha hb) where
  continuous_smul := isInducing_iso.continuous_iff.2 <|
    ((continuous_autAsIso.comp (continuous_subtypeVal.comp
      (continuous_unop.comp continuous_fst))).isoTrans (continuous_iso.comp continuous_snd)).congr
        fun p ↦ (iso_op_smul p.1 p.2).symm

instance [Nonempty (ArithmeticPath f ha hb)] : IsTopologicalTorsor (ArithmeticPath f ha hb) where
  continuous_sdiv := by
    have h : Continuous fun p : ArithmeticPath f ha hb × ArithmeticPath f ha hb ↦
        ((p.1 /ₛ p.2).unop : Aut (fiber b)) :=
      (continuous_autOf.comp ((continuous_iso.comp continuous_fst).isoTrans
        (continuous_iso.comp continuous_snd).isoSymm)).congr fun p ↦ (coe_unop_sdiv p.1 p.2).symm
    exact continuous_op.comp (Topology.IsInducing.subtypeVal.continuous_iff.2 h)

/-- The space of arithmetic paths is compact. -/
instance : CompactSpace (ArithmeticPath f ha hb) := by
  rcases isEmpty_or_nonempty (ArithmeticPath f ha hb) with h | h
  · infer_instance
  · -- The arithmetic paths are the orbit of any one `γ` under the compact group `N_b`.
    obtain ⟨γ⟩ := id h
    exact Function.Surjective.compactSpace (f := fun n : (geometricKernel f hb)ᵐᵒᵖ ↦ n • γ)
      (continuous_id.smul continuous_const) fun δ ↦ ⟨δ /ₛ γ, sdiv_smul δ γ⟩

/-- The arithmetic paths form a closed subspace of the étale paths. -/
theorem isClosedEmbedding_iso : Topology.IsClosedEmbedding (iso : ArithmeticPath f ha hb → _) :=
  continuous_iso.isClosedEmbedding fun _ _ ↦ ArithmeticPath.ext

end ArithmeticPath

namespace ArithmeticPath

/-! ### The action of the fundamental group of `S` -/

variable {f : T ⟶ S} {y : Spec (.of Ω) ⟶ S} {a b : Endpoint f y}

variable (a b) in
/-- `σ ∈ π₁(S, y)` acts on arithmetic paths between endpoints `b` and `a` by
`γ ↦ s_a(σ) ∘ γ ∘ s_b(σ)⁻¹`. This is not a global instance: the type of arithmetic paths depends
only on the points of `a` and `b`, not on the sections `s_a` and `s_b`. -/
@[implicit_reducible]
def endpointAction : MulAction (Aut (fiber y)) (ArithmeticPath f a.comp_eq b.comp_eq) where
  smul σ γ :=
    { iso := (b.sect σ)⁻¹.asIso ≪≫ γ.iso ≪≫ (a.sect σ).asIso
      mapFiberIso_iso := by
        rw [mapFiberIso_trans f _ b.comp_eq, mapFiberIso_trans f _ a.comp_eq,
          ← mapAutFiber_apply_asIso, ← mapAutFiber_apply_asIso, γ.mapFiberIso_iso, map_inv,
          Endpoint.mapAutFiber_sect, Endpoint.mapAutFiber_sect]
        simp }
  -- `iso_smul` needs the finished action, so the underlying paths of `•` are written out here.
  one_smul γ := ArithmeticPath.ext <|
    show (b.sect 1)⁻¹.asIso ≪≫ γ.iso ≪≫ (a.sect 1).asIso = γ.iso by simp
  mul_smul σ τ γ := ArithmeticPath.ext <|
    show (b.sect (σ * τ))⁻¹.asIso ≪≫ γ.iso ≪≫ (a.sect (σ * τ)).asIso =
      (b.sect σ)⁻¹.asIso ≪≫ ((b.sect τ)⁻¹.asIso ≪≫ γ.iso ≪≫ (a.sect τ).asIso) ≪≫
        (a.sect σ).asIso by simp

attribute [local instance] Endpoint.geometricKernelAction endpointAction

@[simp]
theorem iso_smul (σ : Aut (fiber y)) (γ : ArithmeticPath f a.comp_eq b.comp_eq) :
    (σ • γ).iso = (b.sect σ)⁻¹.asIso ≪≫ γ.iso ≪≫ (a.sect σ).asIso :=
  (rfl)

instance : ContinuousSMul (Aut (fiber y)) (ArithmeticPath f a.comp_eq b.comp_eq) where
  continuous_smul := isInducing_iso.continuous_iff.2 <|
    ((continuous_autAsIso.comp (b.sect.continuous.comp continuous_fst).inv).isoTrans
      ((continuous_iso.comp continuous_snd).isoTrans
        (continuous_autAsIso.comp (a.sect.continuous.comp continuous_fst)))).congr
          fun p ↦ (iso_smul p.1 p.2).symm

/-- `π₁(S, y)` fixes the constant arithmetic path. -/
@[simp]
theorem smul_refl (σ : Aut (fiber y)) : σ • refl f b.comp_eq = refl f b.comp_eq :=
  ArithmeticPath.ext <| by
    ext1
    simp [Aut.inv_asIso]

/-- The action of `π₁(S, y)` commutes with inversion of arithmetic paths. -/
theorem smul_symm (σ : Aut (fiber y)) (γ : ArithmeticPath f a.comp_eq b.comp_eq) :
    σ • γ.symm = (σ • γ).symm :=
  ArithmeticPath.ext <| by
    ext1
    simp [Aut.inv_asIso]

/-- The action of `π₁(S, y)` commutes with composition of arithmetic paths. -/
theorem smul_trans {c : Endpoint f y} (σ : Aut (fiber y))
    (γ : ArithmeticPath f a.comp_eq b.comp_eq) (δ : ArithmeticPath f c.comp_eq a.comp_eq) :
    σ • γ.trans δ = (σ • γ).trans (σ • δ) :=
  ArithmeticPath.ext <| by
    ext1
    simp [Aut.inv_asIso]

/-- **The action of `π₁(S, y)` on arithmetic paths is semilinear** for its action on the
geometric kernel by conjugation through `s_b`. -/
instance instIsSemilinearTorsor [Nonempty (ArithmeticPath f a.comp_eq b.comp_eq)] :
    IsSemilinearTorsor (Aut (fiber y)) (geometricKernel f b.comp_eq)
      (ArithmeticPath f a.comp_eq b.comp_eq) where
  smul_op_smul σ n γ := ArithmeticPath.ext <| by
    simp only [iso_smul, iso_op_smul, unop_op, Endpoint.coe_smul_geometricKernel, Aut.mul_asIso,
      Aut.inv_asIso]
    ext1
    simp

/-- `σ` fixes the arithmetic path `γ` exactly when `γ` carries `s_b(σ)` to `s_a(σ)`. -/
theorem smul_eq_self_iff {σ : Aut (fiber y)} {γ : ArithmeticPath f a.comp_eq b.comp_eq} :
    σ • γ = γ ↔ γ.iso.conjAut (b.sect σ) = a.sect σ := by
  have h : (σ • γ).iso = a.sect σ • op (b.sect σ)⁻¹ • γ.iso := by
    rw [iso_smul, Aut.smul_iso_def, Aut.op_smul_iso_def, unop_op, Iso.trans_assoc]
  rw [ArithmeticPath.ext_iff, h, smul_comm, MulOpposite.op_inv, inv_smul_eq_iff, ← Iso.conjAut_smul,
    eq_comm]
  exact ⟨IsCancelSMul.right_cancel _ _ _, congrArg (· • γ.iso)⟩

/-! ### Transport of sections -/

/-- The **transport** of the section `s_a` along an arithmetic path `γ` from `b` to `a`:
the splitting `σ ↦ γ⁻¹ ∘ s_a(σ) ∘ γ` of `π₁(T, b) → π₁(S, y)`. -/
def transport (γ : ArithmeticPath f a.comp_eq b.comp_eq) : b.extension.Splitting where
  toMonoidHom := γ.iso.symm.conjAut.toMonoidHom.comp a.sect.toMonoidHom
  rightInverse_rightHom σ := by
    rw [Endpoint.extension_rightHom, MonoidHom.toFun_eq_coe, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      mapAutFiber_conjAut f a.comp_eq b.comp_eq, Endpoint.mapAutFiber_sect, mapFiberIso_symm,
      γ.mapFiberIso_iso]
    ext1
    simp [Iso.conjAut_apply]

theorem transport_apply (γ : ArithmeticPath f a.comp_eq b.comp_eq) (σ : Aut (fiber y)) :
    γ.transport σ = γ.iso.symm.conjAut (a.sect σ) :=
  (rfl)

/-- The transported section is continuous. -/
theorem continuous_transport (γ : ArithmeticPath f a.comp_eq b.comp_eq) :
    Continuous γ.transport :=
  γ.iso.symm.continuous_conjAut.comp a.sect.continuous

section OfSection

variable {a' : S ⟶ T} (ha' : a' ≫ f = 𝟙 S)

/-- From the endpoint of a section `a'` of `f`, the transported section is the homomorphism
`mapAutFiberPath a' rfl γ⁻¹`. -/
theorem coe_transport_ofSection
    (γ : ArithmeticPath f (Endpoint.ofSection ha' y).comp_eq b.comp_eq) :
    ⇑γ.transport = mapAutFiberPath a' rfl γ.iso.symm :=
  funext fun σ ↦ by
    rw [transport_apply, Endpoint.ofSection_sect_apply]
    exact (mapAutFiberPath_apply a' rfl γ.iso.symm σ).symm

/-- From the endpoint of a section `a'` of `f`, the transported section is the section
`mapAutFiberSection` of `f` given by `a'` and the étale path `γ⁻¹`, whose image in `S` is the
constant path. -/
theorem transport_eq_mapAutFiberSection
    (γ : ArithmeticPath f (Endpoint.ofSection ha' y).comp_eq b.comp_eq) (σ : Aut (fiber y)) :
    γ.transport σ = mapAutFiberSection f a' rfl (Category.comp_comp_eq_of_comp_eq_id y ha')
      b.comp_eq γ.iso.symm σ := by
  have hγ : mapFiberIso f (Category.comp_comp_eq_of_comp_eq_id y ha') b.comp_eq γ.iso.symm =
      Iso.refl _ :=
    (mapFiberIso_symm f _ _ γ.iso).trans (by rw [γ.mapFiberIso_iso, Iso.refl_symm])
  have hσ : (mapFiberIso f (Category.comp_comp_eq_of_comp_eq_id y ha') b.comp_eq
      γ.iso.symm).symm.conjAut σ = σ := by
    rw [hγ]
    ext1
    simp [Iso.conjAut_apply]
  rw [transport_apply]
  refine Eq.trans ?_ (mapAutFiberSection_apply f a' rfl _ b.comp_eq γ.iso.symm σ).symm
  rw [hσ]
  -- The two sides live over `(Endpoint.ofSection ha' y).pt` and `y ≫ a'`, which agree by
  -- definition only, so the value of the section is substituted by `congrArg`, not by `rw`.
  exact congrArg γ.iso.symm.conjAut (Endpoint.ofSection_sect_apply ha' y σ)

end OfSection

/-- Transport along the constant path is the section `s_b`. -/
@[simp]
theorem transport_refl : (refl f b.comp_eq).transport = b.splitting :=
  DFunLike.coe_injective <| funext fun σ ↦ by
    rw [transport_apply, refl_iso, Iso.refl_symm, Endpoint.splitting_apply]
    ext1
    simp [Iso.conjAut_apply]

/-- **Changing the arithmetic path by `n ∈ N_b` conjugates the transported section by `n`.** -/
theorem transport_op_smul (n : geometricKernel f b.comp_eq)
    (γ : ArithmeticPath f a.comp_eq b.comp_eq) (σ : Aut (fiber y)) :
    (op n • γ).transport σ = (n : Aut (fiber b.pt))⁻¹ * γ.transport σ * n := by
  ext1
  simp [transport_apply, Iso.conjAut_apply, Aut.inv_asIso]

/-- **The transported sections along any two arithmetic paths are `N_b`-conjugate.** -/
theorem isConj_transport (γ γ' : ArithmeticPath f a.comp_eq b.comp_eq) :
    b.extension.IsConj γ.transport γ'.transport := by
  have : Nonempty (ArithmeticPath f a.comp_eq b.comp_eq) := ⟨γ⟩
  refine ⟨(γ /ₛ γ').unop⁻¹, funext fun σ ↦ ?_⟩
  conv_lhs => rw [← sdiv_smul γ γ', ← op_unop (γ /ₛ γ')]
  rw [transport_op_smul, Endpoint.extension_inl, InvMemClass.coe_inv, inv_inv]

/-- **Transport along a composite is iterated transport.** -/
theorem transport_trans {c : Endpoint f y} (γ : ArithmeticPath f a.comp_eq b.comp_eq)
    (δ : ArithmeticPath f c.comp_eq a.comp_eq) (σ : Aut (fiber y)) :
    (γ.trans δ).transport σ = γ.iso.symm.conjAut (δ.transport σ) := by
  ext1
  simp [transport_apply, Iso.conjAut_apply]

/-- The arithmetic path `γ` is fixed by `σ` exactly when the transported section agrees with
`s_b` at `σ`. -/
theorem smul_eq_self_iff_transport_eq {σ : Aut (fiber y)}
    {γ : ArithmeticPath f a.comp_eq b.comp_eq} :
    σ • γ = γ ↔ γ.transport σ = b.splitting σ := by
  rw [smul_eq_self_iff, transport_apply, Endpoint.splitting_apply, ← Iso.conjAut_symm_apply,
    MulEquiv.symm_apply_eq, eq_comm]

/-! ### The class of the torsor -/

/-- The difference of the transported section and `s_b` is continuous, so that it is a continuous
cocycle. -/
theorem continuous_sectionDiff_transport (γ : ArithmeticPath f a.comp_eq b.comp_eq) :
    Continuous (GroupExtension.sectionDiff γ.transport.toSection b.splitting.toSection) :=
  (GroupExtension.Splitting.continuous_sectionDiff_iff b.isInducing_extension_inl
    b.continuous_splitting).2 γ.continuous_transport

/-- The value at `σ` of the cocycle of an arithmetic path `γ` is `t_γ(σ) s_b(σ)⁻¹`. -/
theorem coe_ofPoint_apply [Nonempty (ArithmeticPath f a.comp_eq b.comp_eq)]
    (γ : ArithmeticPath f a.comp_eq b.comp_eq) (σ : Aut (fiber y)) :
    (NonabelianH1.Cocycle.ofPoint (Aut (fiber y)) γ σ : Aut (fiber b.pt)) =
      γ.transport σ * (b.sect σ)⁻¹ := by
  rw [NonabelianH1.Cocycle.ofPoint_apply, coe_unop_sdiv]
  ext1
  simp [transport_apply, Iso.conjAut_apply]

/-- **The cocycle of an arithmetic path `γ` is the difference cocycle** `σ ↦ t_γ(σ) s_b(σ)⁻¹` of
the transported section `t_γ` relative to `s_b`. -/
theorem ofPoint_eq_toCocycleOf [Nonempty (ArithmeticPath f a.comp_eq b.comp_eq)]
    (γ : ArithmeticPath f a.comp_eq b.comp_eq) :
    NonabelianH1.Cocycle.ofPoint (Aut (fiber y)) γ =
      b.splitting.toCocycleOf b.smul_geometricKernel_eq_conjAct γ.transport
        γ.continuous_sectionDiff_transport := by
  ext σ : 1
  refine b.extension.inl_injective ?_
  rw [GroupExtension.Splitting.inl_toCocycleOf, Endpoint.extension_inl, coe_ofPoint_apply,
    Endpoint.splitting_apply]

/-- **The class of the torsor of arithmetic paths is the class of a transported section** under the
classification of splittings of `π₁(T, b) → π₁(S, y)` by `H¹(π₁(S, y), N_b)`, relative to
`s_b`. -/
theorem ofTorsor_eq_continuousNonabelianH1Equiv_mk
    [Nonempty (ArithmeticPath f a.comp_eq b.comp_eq)] (γ : ArithmeticPath f a.comp_eq b.comp_eq) :
    NonabelianH1.ofTorsor (Aut (fiber y)) (ArithmeticPath f a.comp_eq b.comp_eq) =
      b.splitting.continuousNonabelianH1Equiv b.smul_geometricKernel_eq_conjAct
        b.isInducing_extension_inl b.continuous_splitting
        (GroupExtension.ContinuousConjClasses.mk γ.transport γ.continuous_transport) := by
  rw [NonabelianH1.ofTorsor_eq_mk γ, ofPoint_eq_toCocycleOf,
    GroupExtension.Splitting.continuousNonabelianH1Equiv_mk]

/-- **Neutral path classes.** Some arithmetic path from `b` to `a` is fixed by `π₁(S, y)` exactly
when the section transported along any arithmetic path `γ` is conjugate to `s_b` by an element of
the geometric kernel. -/
theorem exists_forall_smul_eq_iff_isConj (γ : ArithmeticPath f a.comp_eq b.comp_eq) :
    (∃ δ : ArithmeticPath f a.comp_eq b.comp_eq, ∀ σ : Aut (fiber y), σ • δ = δ) ↔
      b.extension.IsConj γ.transport b.splitting := by
  have : Nonempty (ArithmeticPath f a.comp_eq b.comp_eq) := ⟨γ⟩
  rw [← NonabelianH1.ofTorsor_eq_one_iff, NonabelianH1.ofTorsor_eq_mk γ, ofPoint_eq_toCocycleOf,
    GroupExtension.Splitting.mk_toCocycleOf_eq_one_iff]

end ArithmeticPath

end TauCeti.FiniteEtaleScheme
