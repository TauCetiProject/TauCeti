/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.TensorialForm.EquivariantMap
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Pushing connection forms forward along morphisms of principal bundles

Let `P` be a smooth principal `G`-bundle and `Q` a smooth principal `H`-bundle over the same base
`B`, let `φ : G →* H` be a smooth homomorphism with differential `dφ : 𝔤 → 𝔥` at the identity, and
let `f : P → Q` be a smooth map of fibres over each point of `B` which is equivariant along `φ`,
`f (p · g) = f p · φ g`. The main example is the canonical map `p ↦ [p, 1]` from `P` to its
extension of structure group `P ×_φ H` (`TauCeti.PrincipalBundle.Extend.inl`); every such `f`
identifies `Q` with `P ×_φ H` (`TauCeti.PrincipalBundle.Extend.equivOfEquivariant`).

A connection form `A` on `P` **pushes forward** to a unique connection form `A'` on `Q` with

`f^* A' = dφ ∘ A`

(`TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_isConnectionForm_mpullback_eq_mapCoeff`),
the connection form `TauCeti.PrincipalBundle.pushforwardForm IG IH f hf φ A`. So `f` carries
horizontal vectors of `A` to horizontal vectors of `A'`. The pullback relation is the one under
which `A` and `A'` induce the same covariant derivatives on associated bundles
(`TauCeti.AssociatedBundle.covariantDerivative_equivOfEquivariant`), so this is how a connection
on `P` gives connections on its extensions: for a `Spinᶜ` structure twisted by a circle bundle,
the twisted bundle is the extension of a fibre product along the multiplication of `Spinᶜ(n)` by
the central circle, and a pair of connections on the factors pushes forward to it.

**Construction.** The connection form `A'` is glued from local potentials
(`TauCeti.PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq`). Along the section `f ∘ s`
of `Q` given by a smooth local section `s` of `P`, its potential is `dφ ∘ s^* A`. These
potentials transform correctly: if `s' = s · k` then `f ∘ s' = (f ∘ s) · (φ ∘ k)`, and
`dφ` intertwines the adjoint actions, `dφ ∘ Ad_k = Ad_{φ k} ∘ dφ`
(`MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap`), and the Maurer–Cartan forms,
`(φ ∘ k)^* θ_H = dφ ∘ k^* θ_G` (`ContMDiffMonoidMorphism.leftMaurerCartanForm_apply_mfderiv`).
The relation `f^* A' = dφ ∘ A` holds on the image of `ds` by construction, and on vertical vectors
because `f` carries the fundamental vector field of `ξ` to that of `dφ ξ`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_apply_rightFundamentalVectorField`); through
every point of `P` passes a smooth local section, and these two kinds of vectors span its tangent
space (`TauCeti.PrincipalBundle.exists_eq_mfderiv_add_rightFundamentalVectorField`). Conversely,
any connection form `A''` with `f^* A'' = dφ ∘ A` has the same potentials along every `f ∘ s`, so
uniqueness of the glued form gives `A'' = A'`.

## Main definitions

* `TauCeti.PrincipalBundle.pushforwardForm IG IH f hf φ A`: the pushforward of a connection form
  `A` on `P` along `f`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.eq_of_mpullback_fiberwiseMap_eq`: a connection form on
  `Q` is determined by its pullback along `f`.
* `TauCeti.PrincipalBundle.IsConnectionForm.existsUnique_isConnectionForm_mpullback_eq_mapCoeff`:
  there is exactly one connection form `A'` on `Q` with `f^* A' = dφ ∘ A`.
* `TauCeti.PrincipalBundle.IsConnectionForm.pushforwardForm`,
  `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_pushforwardForm`,
  `TauCeti.PrincipalBundle.IsConnectionForm.eq_pushforwardForm`: the pushforward is a connection
  form, it satisfies `f^* A' = dφ ∘ A`, and it is the only connection form which does.
* `TauCeti.PrincipalBundle.IsConnectionForm.pushforwardForm_add_mpullback_proj`: for commutative
  structure groups, the pushforward of `A + π^* a` is that of `A` plus `π^* (dφ ∘ a)`.
* `TauCeti.PrincipalBundle.IsConnectionForm.pushforwardForm_id`,
  `TauCeti.PrincipalBundle.IsConnectionForm.pushforwardForm_comp`: pushing forward along the
  identity returns the connection form, and pushing forward along a composite is pushing forward
  twice.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6, Proposition 6.1.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.8.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (fiberwiseMap fiberwiseMap_homeomorph homeomorph proj)

namespace TauCeti.PrincipalBundle

variable {B G H : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH]

variable (IG IH) in
/-- The **pushforward of a connection form** `A` on `P` along a smooth map `f : P → Q` of fibres:
a form `A'` on `Q` with `f^* A' = dφ ∘ A`, chosen when one is a connection form. When `A` is a
connection form, `φ : G →* H` is smooth, `f` is equivariant along `φ` and the base is Hausdorff,
σ-compact and finite-dimensional, it is the unique connection form on `Q` with this property
(`TauCeti.PrincipalBundle.IsConnectionForm.pushforwardForm`,
`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_pushforwardForm`,
`TauCeti.PrincipalBundle.IsConnectionForm.eq_pushforwardForm`). -/
def pushforwardForm (f : ∀ b, P b → Q b)
    (hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f))
    (φ : G →* H) (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1 :=
  Classical.epsilon fun A' ↦ IsConnectionForm A' ∧ SmoothForm.mpullback _ hf A' =
    SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} {f : ∀ b, P b → Q b}
  {hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f)}
  {φ : G →* H}

/-- The smooth local sections of `P`: a section `s` together with an open set `U` over which the
map `b ↦ s b` into the charted total space is smooth. They index the local potentials glued into
the pushforward of a connection form. -/
private abbrev SmoothLocalSection (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] (P : B → Type*)
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P] :=
  {p : Set B × (∀ b, P b) // IsOpen p.1 ∧
    ContMDiffOn IB (IB.prod IG) ∞ (fun b ↦ homeomorph G P ⟨b, p.2 b⟩) p.1}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] in
/-- **The local potential along `f ∘ s`.** For a section `s` of `P` differentiable at `b`, the
pullback of a form `η` on `Q` along the section `f ∘ s` of `Q` is, at `b`, the pullback along `s`
of `f^* η`. -/
private theorem mpullback_comp_apply (η : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1)
    {s : ∀ b, P b} {b : B}
    (hs : MDifferentiableAt IB (IB.prod IG) (fun y ↦ homeomorph G P ⟨y, s y⟩) b) :
    mpullback (F := EH) IB (IB.prod IH) (fun y ↦ homeomorph H Q ⟨y, f y (s y)⟩) η.val b =
      mpullback (F := EH) IB (IB.prod IG) (fun y ↦ homeomorph G P ⟨y, s y⟩)
        (SmoothForm.mpullback _ hf η).val b := by
  have hfun : (fun y ↦ homeomorph H Q ⟨y, f y (s y)⟩) =
      fiberwiseMap (F := G) (F' := H) f ∘ fun y ↦ homeomorph G P ⟨y, s y⟩ :=
    funext fun y ↦ (fiberwiseMap_homeomorph f ⟨y, s y⟩).symm
  rw [hfun, mpullback_comp_at hs ((hf _).mdifferentiableAt (by simp)),
    SmoothForm.coe_mpullback]

omit [Group G] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IsManifold IB ∞ B]
  [LieGroup IG ∞ G] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q] [LieGroup IH ∞ H]
  [ContMDiffFiberBundle ∞ H Q IB IH] in
/-- Through every point `p` of `P` passes a smooth local section
(`TauCeti.ManifoldTotalSpace.exists_contMDiffOn_section_apply_eq`), as an index of the gluing. -/
private theorem exists_smoothLocalSection (b : B) (p : P b) :
    ∃ i : SmoothLocalSection IB IG G P, b ∈ i.val.1 ∧ i.val.2 b = p := by
  obtain ⟨U, s, hU, hb, hs, rfl⟩ :=
    ManifoldTotalSpace.exists_contMDiffOn_section_apply_eq (IB := IB) (IF := IG) (F := G) (n := ∞)
      b p
  exact ⟨⟨(U, s), hU, hs⟩, hb, rfl⟩

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [∀ b, MulAction Hᵐᵒᵖ (Q b)]
  [PrincipalBundle H Q] [LieGroup IH ∞ H] [ContMDiffFiberBundle ∞ H Q IB IH] in
/-- The potential `s^* (dφ ∘ A)` along a section `s` is `dφ` applied to the potential `s^* A`. -/
private theorem mpullback_mapCoeff_apply (s : B → ManifoldTotalSpace G P) (b : B)
    (v : TangentSpace IB b) :
    TauCeti.mpullback (F := EH) IB (IB.prod IG) s
        (SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A).val b ![v] =
      φ.groupLieAlgebraMap IG IH (TauCeti.mpullback (F := EG) IB (IB.prod IG) s A.val b ![v]) := by
  rw [TauCeti.mpullback_apply_one, TauCeti.mpullback_apply_one,
    SmoothForm.coe_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A]
  exact RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _

omit [ContMDiffFiberBundle ∞ H Q IB IH] in
/-- **The pushed-forward potentials transform as local potentials.** Let `s` and `s'` be sections
of `P` smooth at `b`, and `g` a map into `H` with `f ∘ s' = (f ∘ s) · g` near `b`. Then
`s'^* (dφ ∘ A) - g^* θ_H = Ad(g⁻¹) (s^* (dφ ∘ A))` at `b`. Indeed `s' = s · k` for the division
map `k`, so `g = φ ∘ k` near `b` by freeness of the action on `Q`, and `dφ` intertwines the
adjoint actions and the Maurer–Cartan forms. -/
private theorem mpullback_mapCoeff_sub_mpullback_leftMaurerCartanForm (hA : IsConnectionForm A)
    (hφ : ContMDiff IG IH ∞ φ) (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    {s s' : ∀ b, P b} {g : B → H} {b : B}
    (hs : ContMDiffAt IB (IB.prod IG) ∞ (fun y ↦ homeomorph G P ⟨y, s y⟩) b)
    (hs' : ContMDiffAt IB (IB.prod IG) ∞ (fun y ↦ homeomorph G P ⟨y, s' y⟩) b)
    (hev : ∀ᶠ y in 𝓝 b, f y (s' y) = op (g y) • f y (s y)) (v : TangentSpace IB b) :
    TauCeti.mpullback (F := EH) IB (IB.prod IG) (fun y ↦ homeomorph G P ⟨y, s' y⟩)
        (SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A).val b ![v] -
      TauCeti.mpullback (F := EH) IB IH g (leftMaurerCartanForm IH H).val b ![v] =
        Lie.adjointContinuousLinearMap (I := IH) (g b)⁻¹
          (TauCeti.mpullback (F := EH) IB (IB.prod IG) (fun y ↦ homeomorph G P ⟨y, s y⟩)
            (SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A).val b
              ![v]) := by
  let k : B → G := fun y ↦ division G (s y) (s' y)
  have hk : MDifferentiableAt IB IG k b :=
    (ContMDiffAt.division (f := id) (p := s) (q := s') hs hs').mdifferentiableAt (by simp)
  have hs'k : (fun y ↦ homeomorph G P ⟨y, s' y⟩) = fun y ↦ op (k y) • homeomorph G P ⟨y, s y⟩ :=
    funext fun y ↦ by simp only [k, ManifoldTotalSpace.smul_homeomorph, smul_division]
  -- By freeness of the action on `Q`, the transition from `f ∘ s` to `f ∘ s'` is `φ ∘ k`.
  have hgk : g =ᶠ[𝓝 b] fun y ↦ φ (k y) := by
    filter_upwards [hev] with y hy
    rw [← smul_division (G := G) (s y) (s' y), hfφ] at hy
    exact (smul_eq_smul_iff.1 hy).symm
  -- `(φ ∘ k)^* θ_H = dφ ∘ k^* θ_G`.
  have hθ : TauCeti.mpullback (F := EH) IB IH g (leftMaurerCartanForm IH H).val b ![v] =
      φ.groupLieAlgebraMap IG IH
        (TauCeti.mpullback (F := EG) IB IG k (leftMaurerCartanForm IG G).val b ![v]) := by
    rw [hgk.mpullback_eq, TauCeti.mpullback_apply_one, TauCeti.mpullback_apply_one,
      show (fun y ↦ φ (k y)) = ⇑φ ∘ k from rfl,
      mfderiv_comp_apply b ((hφ _).mdifferentiableAt (by simp)) hk]
    exact ContMDiffMonoidMorphism.leftMaurerCartanForm_apply_mfderiv ⟨φ, hφ⟩ (k b) _
  rw [mpullback_mapCoeff_apply, mpullback_mapCoeff_apply, hθ, hs'k]
  refine (ContinuousLinearMap.map_sub _ _ _).symm.trans <| (congrArg _
    (hA.mpullback_op_smul_apply_sub_mpullback_apply (hs.mdifferentiableAt (by simp)) hk v)).trans ?_
  refine (φ.groupLieAlgebraMap_adjointContinuousLinearMap (k b)⁻¹ _).trans ?_
  rw [hgk.eq_of_nhds, map_inv]

/-- **The pullback relation from the potentials.** If a connection form `A'` on `Q` has potential
`s^* (dφ ∘ A)` along `f ∘ s` for every smooth local section `s` of `P`, then `f^* A' = dφ ∘ A`: at
a point `s b`, a tangent vector is `ds u` plus a vertical vector, and both forms reproduce `dφ` on
vertical vectors. -/
private theorem mpullback_eq_mapCoeff_of_forall_mpullback_eq (hA : IsConnectionForm A)
    (hφ : ContMDiff IG IH ∞ φ) (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1} (hA' : IsConnectionForm A')
    (hpot : ∀ i : SmoothLocalSection IB IG G P, ∀ b ∈ i.val.1, ∀ v : TangentSpace IB b,
      TauCeti.mpullback (F := EH) IB (IB.prod IH) (fun y ↦ homeomorph H Q ⟨y, f y (i.val.2 y)⟩)
          A'.val b ![v] =
        TauCeti.mpullback (F := EH) IB (IB.prod IG) (fun y ↦ homeomorph G P ⟨y, i.val.2 y⟩)
          (SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A).val b ![v]) :
    SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A := by
  refine SmoothBundleForm.ext_eval₁ fun x w ↦ ?_
  obtain ⟨⟨b, p⟩, rfl⟩ := (homeomorph G P).surjective x
  obtain ⟨i, hi, rfl⟩ := exists_smoothLocalSection (IB := IB) (IG := IG) (G := G) b p
  have hs : MDifferentiableAt IB (IB.prod IG) (fun y ↦ homeomorph G P ⟨y, i.val.2 y⟩) b :=
    (i.property.2.contMDiffAt (i.property.1.mem_nhds hi)).mdifferentiableAt (by simp)
  obtain ⟨ξ, hξ⟩ := exists_eq_mfderiv_add_rightFundamentalVectorField hs
    (.of_forall fun y ↦ by simp) w
  rw [hξ, ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_add]
  congr 1
  · -- On `ds u` this is the hypothesis on the potential along `f ∘ s`.
    have h (u : TangentSpace IB b) := hpot i b hi u
    simp only [mpullback_comp_apply (hf := hf) A' hs, TauCeti.mpullback_apply_one] at h
    exact h _
  · -- On vertical vectors both forms take the value `dφ ξ`.
    rw [hA'.mpullback_apply_rightFundamentalVectorField φ hf
      (fun g ↦ ManifoldTotalSpace.fiberwiseMap_smul (fun b p a ↦ hfφ b p a.unop) (op g))
      ((hφ 1).mdifferentiableAt (by simp)),
      SmoothForm.coe_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A]
    exact (congrArg _ (hA.apply_rightFundamentalVectorField _ ξ)).symm.trans
      (RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ _ _).symm

namespace IsConnectionForm

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] in
/-- **A connection form is determined by its pullback along a map of fibres.** -/
theorem eq_of_mpullback_fiberwiseMap_eq {g : ∀ b, P b → Q b}
    {η η' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
    (hη : IsConnectionForm η) (hη' : IsConnectionForm η')
    (hg : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) g))
    (h : SmoothForm.mpullback _ hg η = SmoothForm.mpullback _ hg η') : η = η' := by
  refine sub_eq_zero.1 ((hη.isAdTensorialForm_sub hη').eq_of_mpullback_fiberwiseMap_eq .zero hg ?_)
  rw [map_sub, h, sub_self, map_zero]

variable [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]

/-- **Pushing a connection form forward.** Let `f : P → Q` be a smooth map of fibres which is
equivariant along a smooth homomorphism `φ : G →* H`, `f (p · g) = f p · φ g`. For every connection
form `A` on `P` there is exactly one connection form `A'` on `Q` with `f^* A' = dφ ∘ A`, where
`dφ` is the differential of `φ` at the identity. -/
theorem existsUnique_isConnectionForm_mpullback_eq_mapCoeff (hA : IsConnectionForm A)
    (hφ : ContMDiff IG IH ∞ φ)
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p) :
    ∃! A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1, IsConnectionForm A' ∧
      SmoothForm.mpullback _ hf A' =
        SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A := by
  -- Glue the potentials `s^* (dφ ∘ A)` along the sections `f ∘ s`, for all smooth local
  -- sections `s` of `P`.
  have hsec (i : SmoothLocalSection IB IG G P) {b : B} (hb : b ∈ i.val.1) :
      ContMDiffAt IB (IB.prod IG) ∞ (fun y ↦ homeomorph G P ⟨y, i.val.2 y⟩) b :=
    i.property.2.contMDiffAt (i.property.1.mem_nhds hb)
  obtain ⟨A', ⟨hA', hpot⟩, huniq⟩ := existsUnique_isConnectionForm_mpullback_eq
    (P := Q) (IG := IH) (U := fun i : SmoothLocalSection IB IG G P ↦ i.val.1)
    (σ := fun i y ↦ f y (i.val.2 y))
    (a := fun i ↦ TauCeti.mpullback (F := EH) IB (IB.prod IG)
      (fun y ↦ homeomorph G P ⟨y, i.val.2 y⟩)
      (SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A).val)
    (fun i ↦ i.property.1)
    (fun b ↦ by
      obtain ⟨p⟩ := nonempty_fiber_of_nonempty G P b
      obtain ⟨i, hi, -⟩ := exists_smoothLocalSection (IB := IB) (IG := IG) (G := G) b p
      exact ⟨i, hi⟩)
    (fun i ↦ (hf.comp_contMDiffOn i.property.2).congr fun y _ ↦ by
      rw [Function.comp_apply, fiberwiseMap_homeomorph])
    (fun i b hb ↦ ((SmoothForm.contMDiff _ _).mpullback_form (hsec i hb)
      (by simp)).contMDiffWithinAt)
    (fun i j _ b hbi hbj _ hev v ↦
      mpullback_mapCoeff_sub_mpullback_leftMaurerCartanForm hA hφ hfφ (hsec i hbi) (hsec j hbj)
        hev v)
  refine ⟨A', ⟨hA', mpullback_eq_mapCoeff_of_forall_mpullback_eq hA hφ hfφ hA' hpot⟩,
    fun A'' ⟨hA'', h''⟩ ↦ huniq A'' ⟨hA'', fun i b hb v ↦ ?_⟩⟩
  rw [mpullback_comp_apply (hf := hf) A'' ((hsec i hb).mdifferentiableAt (by simp)), h'']

variable (hA : IsConnectionForm A) (hφ : ContMDiff IG IH ∞ φ)
  (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
include hA hφ hfφ

/-- **The pushforward of a connection form is a connection form.** -/
protected theorem pushforwardForm :
    IsConnectionForm (PrincipalBundle.pushforwardForm IG IH f hf φ A) :=
  (Classical.epsilon_spec
    (hA.existsUnique_isConnectionForm_mpullback_eq_mapCoeff hφ hfφ).exists).1

/-- **The pushforward of a connection form `A` along `f` pulls back to `dφ ∘ A`**: `f` carries the
horizontal vectors of `A` to horizontal vectors of the pushforward. -/
theorem mpullback_pushforwardForm :
    SmoothForm.mpullback _ hf (PrincipalBundle.pushforwardForm IG IH f hf φ A) =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A :=
  (Classical.epsilon_spec
    (hA.existsUnique_isConnectionForm_mpullback_eq_mapCoeff hφ hfφ).exists).2

/-- **Uniqueness of the pushforward**: a connection form `A'` on `Q` with `f^* A' = dφ ∘ A` is the
pushforward of `A` along `f`. -/
theorem eq_pushforwardForm {A' : SmoothForm (IB.prod IH) (ManifoldTotalSpace H Q) EH 1}
    (hA' : IsConnectionForm A')
    (h : SmoothForm.mpullback _ hf A' =
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A) :
    A' = PrincipalBundle.pushforwardForm IG IH f hf φ A :=
  (hA.existsUnique_isConnectionForm_mpullback_eq_mapCoeff hφ hfφ).unique ⟨hA', h⟩
    ⟨hA.pushforwardForm hφ hfφ, hA.mpullback_pushforwardForm hφ hfφ⟩

/-- **Two connection forms have the same pushforward along `f` exactly when `dφ` does not see their
difference**: `dφ ∘ A = dφ ∘ A'`. For the determinant of a unitary bundle, these are the connection
forms with the same determinant connection. -/
theorem pushforwardForm_eq_pushforwardForm_iff
    {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA' : IsConnectionForm A') :
    PrincipalBundle.pushforwardForm IG IH f hf φ A =
        PrincipalBundle.pushforwardForm IG IH f hf φ A' ↔
      SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A =
        SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) A' := by
  refine ⟨fun h ↦ ?_, fun h ↦ hA'.eq_pushforwardForm hφ hfφ (hA.pushforwardForm hφ hfφ) ?_⟩
  · rw [← hA.mpullback_pushforwardForm (hf := hf) hφ hfφ, h,
      hA'.mpullback_pushforwardForm hφ hfφ]
  · rw [hA.mpullback_pushforwardForm hφ hfφ, h]

/-- **Pushforward commutes with translations** for commutative structure groups: the pushforward of
`A + π^* a`, for a `𝔤`-valued one-form `a` on the base, is the pushforward of `A` plus
`π^* (dφ ∘ a)`. -/
theorem pushforwardForm_add_mpullback_proj [IsMulCommutative G] [IsMulCommutative H]
    (a : SmoothForm IB B EG 1) :
    PrincipalBundle.pushforwardForm IG IH f hf φ
        (A + SmoothForm.mpullback (proj G P) (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG) a) =
      PrincipalBundle.pushforwardForm IG IH f hf φ A +
        SmoothForm.mpullback (proj H Q) (ManifoldTotalSpace.contMDiff_proj ∞ H Q IB IH)
          (SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) a) := by
  refine ((hA.add_mpullback_proj a).eq_pushforwardForm hφ hfφ
    ((hA.pushforwardForm (hf := hf) hφ hfφ).add_mpullback_proj _) ?_).symm
  -- `f` covers the identity, so `f^* π^* b = π^* b`.
  rw [map_add, hA.mpullback_pushforwardForm hφ hfφ, mpullback_fiberwiseMap_mpullback_proj,
    map_add (SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH)),
    SmoothForm.mpullback_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH)]

omit hφ hfφ in
/-- **Pushing forward along the identity** returns the connection form. -/
theorem pushforwardForm_id
    (hid : ContMDiff (IB.prod IG) (IB.prod IG) ∞
      (fiberwiseMap (F := G) (F' := G) fun b ↦ (id : P b → P b))) :
    PrincipalBundle.pushforwardForm IG IG (fun b ↦ id) hid (MonoidHom.id G) A = A := by
  refine (hA.eq_pushforwardForm contMDiff_id (fun _ _ _ ↦ rfl) hA ?_).symm
  have hd : (MonoidHom.id G).groupLieAlgebraMap IG IG = ContinuousLinearMap.id ℝ EG := by
    rw [MonoidHom.groupLieAlgebraMap_id]
    -- The Lie algebra `GroupLieAlgebra IG G` is the model space `EG`.
    rfl
  rw [SmoothForm.mpullback_congr hid contMDiff_id ManifoldTotalSpace.fiberwiseMap_id,
    SmoothForm.mpullback_id, hd, SmoothForm.mapCoeff_id]

/-- **Functoriality of the pushforward.** Pushing forward along `f` and then along `f'`, equivariant
along `φ` and `ψ`, is pushing forward along the composite `f' ∘ f`, equivariant along `ψ ∘ φ`. -/
theorem pushforwardForm_comp {K : Type*} {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
    [Group K] [TopologicalSpace K] [ChartedSpace HK K]
    {R : B → Type*} [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
    [FiberBundle K R] [∀ b, MulAction Kᵐᵒᵖ (R b)] [PrincipalBundle K R]
    [LieGroup IK ∞ K] [ContMDiffFiberBundle ∞ K R IB IK] {f' : ∀ b, Q b → R b}
    (hf' : ContMDiff (IB.prod IH) (IB.prod IK) ∞ (fiberwiseMap (F := H) (F' := K) f'))
    {ψ : H →* K} (hψ : ContMDiff IH IK ∞ ψ)
    (hfψ : ∀ b (q : Q b) (h : H), f' b (op h • q) = op (ψ h) • f' b q)
    (hf'f : ContMDiff (IB.prod IG) (IB.prod IK) ∞
      (fiberwiseMap (F := G) (F' := K) fun b ↦ f' b ∘ f b)) :
    PrincipalBundle.pushforwardForm IG IK (fun b ↦ f' b ∘ f b) hf'f (ψ.comp φ) A =
      PrincipalBundle.pushforwardForm IH IK f' hf' ψ
        (PrincipalBundle.pushforwardForm IG IH f hf φ A) := by
  have hA' := hA.pushforwardForm (hf := hf) hφ hfφ
  refine (hA.eq_pushforwardForm (hψ.comp hφ) (fun b p g ↦ ?_) (hA'.pushforwardForm hψ hfψ)
    ?_).symm
  · simp only [Function.comp_apply, MonoidHom.coe_comp, hfφ, hfψ]
  · -- `(f' ∘ f)^* A'' = f^* f'^* A'' = f^* (dψ ∘ A') = dψ ∘ f^* A' = dψ ∘ dφ ∘ A`.
    rw [SmoothForm.mpullback_congr hf'f (hf'.comp hf) (ManifoldTotalSpace.fiberwiseMap_comp f' f),
      ← SmoothForm.mpullback_mpullback _ _ hf hf', hA'.mpullback_pushforwardForm hψ hfψ,
      SmoothForm.mpullback_mapCoeff (F := EH) (G := EK) (ψ.groupLieAlgebraMap IH IK),
      hA.mpullback_pushforwardForm (hf := hf) hφ hfφ,
      MonoidHom.groupLieAlgebraMap_comp ψ φ
        ((hψ 1).mdifferentiableAt (by simp)) ((hφ 1).mdifferentiableAt (by simp))]
    exact SmoothForm.mapCoeff_mapCoeff (F := EG) (G := EH) (G' := EK) _ _ A

end IsConnectionForm

end TauCeti.PrincipalBundle
