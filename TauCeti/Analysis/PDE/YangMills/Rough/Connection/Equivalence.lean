/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.Equivalence
public import TauCeti.Analysis.PDE.YangMills.Rough.Connection.Basic
import TauCeti.MeasureTheory.Function.Gluing

/-!
# The rough connections on an open set and their equivalence

Let `S` be a compact matrix structure group with group `G` and let `X` be an open subset of a real
inner product space of finite dimension `d ≥ 3`. An isomorphism `f` of rough bundles
(`ClosedSubgroup.RoughBundle.Isomorphism`), with maps `T k` on a common refinement `(W k)`,
transports a connection with potentials `A i` to one with potentials `A' a` when

`A' (r k) = T k · A (l k)` almost everywhere on `W k`.

Every connection has a transport along every isomorphism, and it is unique almost everywhere.

The rough connections on `X`, that is pairs of a rough bundle on `X` and a connection of class
`W^{1,d/2}_loc` on it, make up the class `A^{1,d/2}_loc(X)` of Oh and Tataru
(`TauCeti.CompactMatrixStructureGroup.RoughConnection`). Two of them are equivalent if one is a
transport of the other. This is an equivalence relation, and equivalent connections have the same
curvature norm `|F|` almost everywhere. A potential `A` of class `W^{1,d/2}_loc(X)` is a connection
on the trivial bundle, and two such potentials are equivalent exactly when they are related by a
gauge transformation in `G^{2,d/2}_loc(X)`.

## Main declarations

* `TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsTransport`: transport along an isomorphism,
  with `exists_isTransport`, `IsTransport.ae_potential_eq`, `IsTransport.congr_ae` and
  `IsTransport.ae_curvatureNorm_eq`.
* `TauCeti.CompactMatrixStructureGroup.RoughConnection`: the class `A^{1,d/2}_loc(X)`.
* `TauCeti.CompactMatrixStructureGroup.RoughConnection.IsEquivalent`: equivalence of rough
  connections, with `equivalence_isEquivalent` and `IsEquivalent.ae_curvatureNorm_eq`.
* `TauCeti.CompactMatrixStructureGroup.RoughConnection.ofPotential`: global potentials, with
  `isEquivalent_ofPotential_iff`; `isEquivalent_ofPotential_iff_exists` says when a rough connection
  has the global potential `A`, and `isEquivalent_bundle_trivial_iff` when it has one.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace ClosedSubgroup
open scoped ENNReal

namespace TauCeti.CompactMatrixStructureGroup

universe w₁ w₂ w₃ w₄ w

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {X Y : Opens E}
  {μ : Measure E}

/-! ### Transport of connections -/

namespace ConnectionOn

variable {P : RoughBundle.{w₁} S.group X μ} {Q : RoughBundle.{w₂} S.group X μ}
  {R : RoughBundle.{w₃} S.group X μ} {D : S.ConnectionOn P} {D' D₁ : S.ConnectionOn Q}
  {D'' : S.ConnectionOn R}

/-- `D.IsTransport f D'` says that the connection `D'` on `Q` is the **transport** of the connection
`D` on `P` along the isomorphism `f` from `P` to `Q`: on every member `W k` of the common
refinement, the maps `T k` of `f` send the potential of `D` to that of `D'`,
`A' (r k) = T k · A (l k)`. -/
def IsTransport (D : S.ConnectionOn P) (f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q)
    (D' : S.ConnectionOn Q) : Prop :=
  ∀ k, S.IsGaugeTransformOn (f.cover k) (f.gauge k) (D.potential (f.left k))
    (D'.potential (f.right k)) μ

/-- The constructor-and-eliminator form of
`TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsTransport`. -/
theorem isTransport_iff {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q} :
    D.IsTransport f D' ↔ ∀ k, S.IsGaugeTransformOn (f.cover k) (f.gauge k)
      (D.potential (f.left k)) (D'.potential (f.right k)) μ :=
  Iff.rfl

/-- Transport along the isomorphism over the refinement by the `U i ∩ V a` defined by intertwining
maps `T i a` means `A' a = T i a · A i` on every `U i ∩ V a`. -/
theorem isTransport_toIsomorphism_iff {T : P.ι → Q.ι → E → Matrix n n ℂ}
    {hT : P.IsIntertwiner Q T} : D.IsTransport hT.toIsomorphism D' ↔
      ∀ i a, S.IsGaugeTransformOn (P.cover i ⊓ Q.cover a) (T i a) (D.potential i)
        (D'.potential a) μ :=
  ⟨fun h i a => h (i, a), fun h p => h p.1 p.2⟩

/-- **Transports only depend on the almost-everywhere class of the potentials.** If `D'` is a
transport of `D` and the potentials of `D₁` agree with those of `D'` almost everywhere, then `D₁` is
a transport of `D`. The converse, in dimension `d ≥ 3`, is
`TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsTransport.ae_potential_eq`. -/
theorem IsTransport.congr_ae [OpensMeasurableSpace E]
    {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q} (h : D.IsTransport f D')
    (hD : ∀ a, ∀ᵐ x ∂μ, x ∈ Q.cover a → D'.potential a x = D₁.potential a x) :
    D.IsTransport f D₁ :=
  fun k => (h k).congr_ae .rfl .rfl <| (ae_restrict_iff' (f.cover k).isOpen.measurableSet).2 <|
    (hD (f.right k)).mono fun _ hx hk => hx (f.cover_le_right k hk)

/-- Transports restrict to smaller open sets. -/
theorem IsTransport.restrict {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    (h : D.IsTransport f D') (hY : Y ≤ X) :
    (D.restrict hY).IsTransport (f.restrict hY) (D'.restrict hY) :=
  fun k => (h k).mono inf_le_left

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- A connection is its own transport along the identity. -/
theorem isTransport_refl (D : S.ConnectionOn P) : D.IsTransport (.refl P) D :=
  fun _ => isGaugeTransformOn_one

/-- The connection on a refinement of the cover is a transport. -/
theorem isTransport_refine (D : S.ConnectionOn P) {κ : Type w} (r : κ → P.ι) (W : κ → Opens E)
    (hW : ∀ k, W k ≤ P.cover (r k)) (hX : ⨆ k, W k = X) :
    D.IsTransport (.refine P r W hW hX) (D.refine r W hW hX) :=
  fun _ => isGaugeTransformOn_one

/-- If `D'` is the transport of `D` along `f`, then `D` is the transport of `D'` along the inverse
of `f`, in dimension `d ≥ 3`. -/
theorem IsTransport.symm {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    (h : D.IsTransport f D') (hd : 3 ≤ finrank ℝ E) : D'.IsTransport f.symm D :=
  fun k => (h k).inv_of_finrank (f.memWkpLoc_gauge k) hd

/-- Transports compose, in dimension `d ≥ 3`. -/
theorem IsTransport.trans {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    {g : RoughBundle.Isomorphism.{w₂, w₃, w₄} Q R} (h : D.IsTransport f D')
    (h' : D'.IsTransport g D'') (hd : 3 ≤ finrank ℝ E) : D.IsTransport (f.trans g hd) D'' := by
  intro p
  have hle : f.cover p.1 ⊓ g.cover p.2 ≤ Q.cover (g.left p.2) ⊓ Q.cover (f.right p.1) :=
    le_inf (inf_le_right.trans (g.cover_le_left p.2)) (inf_le_left.trans (f.cover_le_right p.1))
  have hg := (g.memWkpLoc_gauge p.2).mono (inf_le_right : f.cover p.1 ⊓ g.cover p.2 ≤ _)
  have hQ := (Q.memWkpLoc_transition (g.left p.2) (f.right p.1)).mono hle
  exact (((h' p.2).mono inf_le_right).mul_of_finrank ((D'.isGaugeTransformOn _ _).mono hle) hg hQ
    hd).mul_of_finrank ((h p.1).mono inf_le_left) (.mul_of_critical one_le_two hd hg hQ)
      ((f.memWkpLoc_gauge p.1).mono inf_le_left) hd

/-- In dimension `d ≥ 3`, transport along `f` is the same as transport along the intertwining maps
`T i a` determined by `f` on the intersections `U i ∩ V a` of the two covers
(`ClosedSubgroup.RoughBundle.Isomorphism.exists_isIntertwiner`). -/
theorem isTransport_iff_isTransport_toIsomorphism {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    {T : P.ι → Q.ι → E → Matrix n n ℂ} (hT : P.IsIntertwiner Q T) (hd : 3 ≤ finrank ℝ E)
    (hfT : ∀ i a k, ∀ᵐ x ∂μ, x ∈ P.cover i → x ∈ Q.cover a → x ∈ f.cover k →
      T i a x = Q.transition a (f.right k) x * f.gauge k x * P.transition (f.left k) i x) :
    D.IsTransport f D' ↔ D.IsTransport hT.toIsomorphism D' := by
  rw [isTransport_toIsomorphism_iff]
  constructor
  · intro h i a
    rw [← f.iSup_inf_cover i a, isGaugeTransformOn_iSup_iff]
    intro k
    have hQ := f.inf_cover_le_right i a k
    have hP := f.inf_cover_le_left i a k
    have hQO := (Q.memWkpLoc_transition a (f.right k)).mono hQ
    have hfO := (f.memWkpLoc_gauge k).mono (inf_le_right : P.cover i ⊓ Q.cover a ⊓ _ ≤ _)
    refine ((((D'.isGaugeTransformOn _ _).mono hQ).mul_of_finrank ((h k).mono inf_le_right) hQO hfO
      hd).mul_of_finrank ((D.isGaugeTransformOn _ _).mono hP) 
      (.mul_of_critical one_le_two hd hQO hfO)
      ((P.memWkpLoc_transition _ _).mono hP) hd).congr_ae ?_ .rfl .rfl
    refine (ae_restrict_iff' (Opens.isOpen _).measurableSet).2 ?_
    exact (hfT i a k).mono fun x hx h => (hx h.1.1 h.1.2 h.2).symm
  · intro h k
    refine ((h (f.left k) (f.right k)).mono (le_inf (f.cover_le_left k)
      (f.cover_le_right k))).congr_ae ?_ .rfl .rfl
    refine (ae_restrict_iff' (f.cover k).isOpen.measurableSet).2 ?_
    filter_upwards [hfT (f.left k) (f.right k) k, P.ae_transition_self (f.left k),
      Q.ae_transition_self (f.right k)] with x hx hP hQ hk
    have hkP := f.cover_le_left k hk
    have hkQ := f.cover_le_right k hk
    rw [hx hkP hkQ hk, hP hkP, hQ hkQ, one_mul, mul_one]

/-- A connection has a transport along intertwining maps on the intersections of two covers. -/
private theorem exists_isTransport_toIsomorphism (D : S.ConnectionOn P)
    {T : P.ι → Q.ι → E → Matrix n n ℂ} (hT : P.IsIntertwiner Q T) (hd : 3 ≤ finrank ℝ E) :
    ∃ D' : S.ConnectionOn Q, D.IsTransport hT.toIsomorphism D' := by
  -- On `U i ∩ V a` the transported potential is `B i a = T i a · A i`.
  choose B hB using fun i a =>
    exists_isGaugeTransformOn (ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank one_le_two
      (by omega) (hT.memWkpLoc i a)) le_rfl (D.potential i)
  -- For fixed `a` it does not depend on `i`, as `A i = O i j · A j` and `T i a * O i j = T j a`.
  have hBB (a : Q.ι) (i j : P.ι) : ∀ᵐ x ∂μ, x ∈ P.cover i ⊓ Q.cover a → x ∈ P.cover j ⊓ Q.cover a →
      B i a x = B j a x := by
    let V : Opens E := (P.cover i ⊓ Q.cover a) ⊓ (P.cover j ⊓ Q.cover a)
    have hV : V ≤ P.cover i ⊓ P.cover j := inf_le_inf inf_le_left inf_le_left
    have h := ((hB i a).mono (inf_le_left : V ≤ _)).mul_of_finrank
      ((D.isGaugeTransformOn i j).mono hV) ((hT.memWkpLoc i a).mono inf_le_left)
      ((P.memWkpLoc_transition i j).mono hV) hd
    have hTT : T i a * P.transition i j =ᵐ[μ.restrict V] T j a := by
      refine (ae_restrict_iff' V.isOpen.measurableSet).2 ?_
      filter_upwards [hT.ae_mul_transition i j a a, Q.ae_transition_self a] with x hx hQ hxV
      rw [Pi.mul_apply, hx hxV.1.1 hxV.2.1 hxV.1.2 hxV.1.2, hQ hxV.1.2, one_mul]
    have := (h.congr_ae hTT .rfl .rfl).ae_eq ((hB j a).mono inf_le_right)
    exact ((ae_restrict_iff' V.isOpen.measurableSet).1 this).mono fun x hx hi hj => hx ⟨hi, hj⟩
  choose A' hA' using fun a => exists_forall_ae_mem_eq (fun i => P.cover i ⊓ Q.cover a)
    (fun i => B i a) (hBB a)
  have hcov (a : Q.ι) : ⨆ i, P.cover i ⊓ Q.cover a = Q.cover a := by
    rw [← iSup_inf_eq, P.iSup_cover, inf_eq_right.2 (Q.cover_le a)]
  have hTA (i : P.ι) (a : Q.ι) :
      S.IsGaugeTransformOn (P.cover i ⊓ Q.cover a) (T i a) (D.potential i) (A' a) μ :=
    (hB i a).congr_ae .rfl .rfl <| (ae_restrict_iff' (Opens.isOpen _).measurableSet).2 <|
      (hA' a i).mono fun x hx h => (hx h).symm
  refine ⟨⟨A', fun a => ?_, fun a b => ?_⟩, isTransport_toIsomorphism_iff.2 hTA⟩
  · rw [← hcov a, isRoughPotential_iff, memW1pLoc_iSup_iff]
    exact fun i => isRoughPotential_iff.1 <| (hTA i a).isRoughPotential (hT.memWkpLoc i a) hd
      ((D.isRoughPotential i).mono inf_le_left)
  · -- On `U i`, `A' a = T i a · A i`, `A i = (T i b)⁻¹ · A' b` and `T i a * (T i b)⁻¹ = O' a b`.
    have hcov' : ⨆ i, P.cover i ⊓ (Q.cover a ⊓ Q.cover b) = Q.cover a ⊓ Q.cover b := by
      rw [← iSup_inf_eq, P.iSup_cover, inf_eq_right.2 (inf_le_left.trans (Q.cover_le a))]
    rw [← hcov', isGaugeTransformOn_iSup_iff]
    intro i
    have ha : P.cover i ⊓ (Q.cover a ⊓ Q.cover b) ≤ P.cover i ⊓ Q.cover a :=
      inf_le_inf_left _ inf_le_left
    have hb : P.cover i ⊓ (Q.cover a ⊓ Q.cover b) ≤ P.cover i ⊓ Q.cover b :=
      inf_le_inf_left _ inf_le_right
    have hTb := (hT.memWkpLoc i b).mono hb
    refine (((hTA i a).mono ha).mul_of_finrank (((hTA i b).mono hb).inv_of_finrank hTb hd)
      ((hT.memWkpLoc i a).mono ha) hTb.inv hd).congr_ae ?_ .rfl .rfl
    refine (ae_restrict_iff' (Opens.isOpen _).measurableSet).2 ?_
    filter_upwards [hT.ae_mul_transition i i a b, P.ae_transition_self i,
      (ae_restrict_iff' (Opens.isOpen _).measurableSet).1 hTb.ae_mem] with x hx hP hG hxV
    have h := hx hxV.1 hxV.1 hxV.2.1 hxV.2.2
    rw [hP hxV.1, mul_one] at h
    rw [Pi.mul_apply, Pi.inv_apply, h,
      Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_det_of_mem_image_coe_matrix (hG hxV))]

/-- **Connections transport along isomorphisms of rough bundles**, in dimension `d ≥ 3`. -/
theorem exists_isTransport (D : S.ConnectionOn P) (f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q)
    (hd : 3 ≤ finrank ℝ E) : ∃ D' : S.ConnectionOn Q, D.IsTransport f D' := by
  obtain ⟨T, hT, hfT⟩ := f.exists_isIntertwiner hd
  obtain ⟨D', hD'⟩ := D.exists_isTransport_toIsomorphism hT hd
  exact ⟨D', (isTransport_iff_isTransport_toIsomorphism hT hd hfT).2 hD'⟩

/-- **The transport of a connection is unique** almost everywhere, in dimension `d ≥ 3`. -/
theorem IsTransport.ae_potential_eq {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    (h : D.IsTransport f D') (h₁ : D.IsTransport f D₁) (hd : 3 ≤ finrank ℝ E) (a : Q.ι) :
    ∀ᵐ x ∂μ, x ∈ Q.cover a → D'.potential a x = D₁.potential a x := by
  obtain ⟨T, hT, hfT⟩ := f.exists_isIntertwiner hd
  rw [isTransport_iff_isTransport_toIsomorphism hT hd hfT, isTransport_toIsomorphism_iff] at h h₁
  have key : ∀ᵐ x ∂μ, x ∈ ⨆ i, P.cover i → x ∈ Q.cover a →
      D'.potential a x = D₁.potential a x := by
    refine ae_mem_iSup_iff.2 fun i => ?_
    exact ((ae_restrict_iff' (Opens.isOpen _).measurableSet).1 ((h i a).ae_eq (h₁ i a))).mono
      fun x hx hi ha => hx ⟨hi, ha⟩
  exact key.mono fun x hx ha => hx (P.iSup_cover.symm ▸ Q.cover_le a ha) ha

/-- **Transport preserves the curvature norm** `|F|`, almost everywhere on `X`, in dimension
`d ≥ 3`. -/
theorem IsTransport.ae_curvatureNorm_eq {f : RoughBundle.Isomorphism.{w₁, w₂, w} P Q}
    (h : D.IsTransport f D') (hd : 3 ≤ finrank ℝ E) :
    ∀ᵐ x ∂μ, x ∈ X → D'.curvatureNorm hd x = D.curvatureNorm hd x := by
  choose F hF using fun k => (D.isRoughPotential (f.left k)).exists_hasCurvatureOn
  refine D.ae_eq_curvatureNorm hd f.cover_le_left f.iSup_cover
    (fun k => (hF k).mono (f.cover_le_left k)) fun k => ?_
  obtain ⟨F', hF'⟩ := (D'.isRoughPotential (f.right k)).exists_hasCurvatureOn
  filter_upwards [D'.ae_curvatureNorm_eq hd hF', (ae_restrict_iff'
    (f.cover k).isOpen.measurableSet).1 ((h k).ae_bilinearHilbertSchmidtEnergy_curvature_eq
      (f.memWkpLoc_gauge k) hd ((D.isRoughPotential _).mono (f.cover_le_left k))
      ((hF k).mono (f.cover_le_left k)) (hF'.mono (f.cover_le_right k)))] with x hx hx' hk
  rw [hx (f.cover_le_right k hk), hx' hk]

end ConnectionOn

/-! ### The class of rough connections -/

variable (S X μ) in
/-- A **rough connection on the open set `X`**: a bundle of class `G^{2,d/2}_loc` on `X`, by
transition data, with a connection of class `W^{1,d/2}_loc` on it. These are the elements of the
class `A^{1,d/2}_loc(X)` of Oh and Tataru. -/
structure RoughConnection where
  /-- The underlying rough bundle. -/
  bundle : RoughBundle.{w} S.group X μ
  /-- The connection on the bundle. -/
  connection : S.ConnectionOn bundle

namespace RoughConnection

/-- Two rough connections on `X` are **equivalent** when one is a transport of the other along an
isomorphism of their bundles. In dimension `d ≥ 3` the common refinement may be indexed in any
universe (`TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsTransport.isEquivalent`). -/
def IsEquivalent (D : S.RoughConnection X μ) (D' : S.RoughConnection X μ) : Prop :=
  ∃ f : RoughBundle.Isomorphism.{w₁, w₂, max w₁ w₂} D.bundle D'.bundle,
    D.connection.IsTransport f D'.connection

variable {D : RoughConnection.{w₁} S X μ} {D' : RoughConnection.{w₂} S X μ}
  {D'' : RoughConnection.{w₃} S X μ}

/-- The constructor-and-eliminator form of
`TauCeti.CompactMatrixStructureGroup.RoughConnection.IsEquivalent`. -/
theorem isEquivalent_iff : D.IsEquivalent D' ↔
    ∃ f : RoughBundle.Isomorphism.{w₁, w₂, max w₁ w₂} D.bundle D'.bundle,
      D.connection.IsTransport f D'.connection :=
  Iff.rfl

/-- Equivalent connections live on equivalent bundles. -/
theorem IsEquivalent.isEquivalent_bundle (h : D.IsEquivalent D') :
    D.bundle.IsEquivalent D'.bundle :=
  let ⟨f, _⟩ := h
  RoughBundle.isEquivalent_iff_nonempty_isomorphism.2 ⟨f⟩

/-- The restriction of a rough connection to a smaller open set. -/
@[expose, simps]
def restrict (D : RoughConnection.{w₁} S X μ) (hY : Y ≤ X) : RoughConnection.{w₁} S Y μ :=
  ⟨D.bundle.restrict hY, D.connection.restrict hY⟩

/-- Equivalent rough connections have equivalent restrictions. -/
theorem IsEquivalent.restrict (h : D.IsEquivalent D') (hY : Y ≤ X) :
    (D.restrict hY).IsEquivalent (D'.restrict hY) :=
  let ⟨f, hf⟩ := h
  ⟨f.restrict hY, hf.restrict hY⟩

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- In dimension `d ≥ 3`, a transport along an isomorphism over a common refinement indexed in any
universe is an equivalence of rough connections. -/
theorem _root_.TauCeti.CompactMatrixStructureGroup.ConnectionOn.IsTransport.isEquivalent
    {f : RoughBundle.Isomorphism.{w₁, w₂, w} D.bundle D'.bundle}
    (h : D.connection.IsTransport f D'.connection) (hd : 3 ≤ finrank ℝ E) : D.IsEquivalent D' :=
  let ⟨_, hT, hfT⟩ := f.exists_isIntertwiner hd
  ⟨hT.toIsomorphism, (ConnectionOn.isTransport_iff_isTransport_toIsomorphism hT hd hfT).1 h⟩

/-- In dimension `d ≥ 3`, rough connections are equivalent exactly when they are related by gauge
transformations `T i a` on all the intersections `U i ∩ V a` of the two covers, which intertwine the
transition maps. -/
theorem isEquivalent_iff_exists_isIntertwiner (hd : 3 ≤ finrank ℝ E) :
    D.IsEquivalent D' ↔ ∃ T, D.bundle.IsIntertwiner D'.bundle T ∧
      ∀ i a, S.IsGaugeTransformOn (D.bundle.cover i ⊓ D'.bundle.cover a) (T i a)
        (D.connection.potential i) (D'.connection.potential a) μ := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨T, hT, hfT⟩ := f.exists_isIntertwiner hd
    exact ⟨T, hT, ConnectionOn.isTransport_toIsomorphism_iff.1
      ((ConnectionOn.isTransport_iff_isTransport_toIsomorphism hT hd hfT).1 hf)⟩
  · rintro ⟨T, hT, h⟩
    exact ⟨hT.toIsomorphism, ConnectionOn.isTransport_toIsomorphism_iff.2 h⟩

/-- Every rough connection is equivalent to itself. -/
@[refl]
theorem IsEquivalent.refl (D : RoughConnection.{w₁} S X μ) : D.IsEquivalent D :=
  ⟨.refl _, D.connection.isTransport_refl⟩

/-- Two connections on the same bundle whose potentials agree almost everywhere are equivalent. -/
theorem isEquivalent_of_ae_potential_eq {P : RoughBundle.{w₁} S.group X μ}
    {D D₁ : S.ConnectionOn P}
    (h : ∀ i, ∀ᵐ x ∂μ, x ∈ P.cover i → D.potential i x = D₁.potential i x) :
    (⟨P, D⟩ : RoughConnection.{w₁} S X μ).IsEquivalent ⟨P, D₁⟩ :=
  ⟨.refl P, D.isTransport_refl.congr_ae h⟩

/-- Equivalence of rough connections is symmetric, in dimension `d ≥ 3`. -/
theorem IsEquivalent.symm (h : D.IsEquivalent D') (hd : 3 ≤ finrank ℝ E) : D'.IsEquivalent D :=
  let ⟨f, hf⟩ := h
  ⟨f.symm, hf.symm hd⟩

/-- Equivalence of rough connections is transitive, in dimension `d ≥ 3`. -/
theorem IsEquivalent.trans (h : D.IsEquivalent D') (h' : D'.IsEquivalent D'')
    (hd : 3 ≤ finrank ℝ E) : D.IsEquivalent D'' :=
  let ⟨_, hf⟩ := h
  let ⟨_, hg⟩ := h'
  (hf.trans hg hd).isEquivalent hd

/-- **Equivalence of rough connections is an equivalence relation**, in dimension `d ≥ 3`. -/
theorem equivalence_isEquivalent (hd : 3 ≤ finrank ℝ E) :
    Equivalence (IsEquivalent (S := S) (X := X) (μ := μ) : RoughConnection.{w₁} S X μ → _ → Prop) :=
  ⟨.refl, fun h => h.symm hd, fun h h' => h.trans h' hd⟩

/-- **Equivalent rough connections have the same `|F|`** almost everywhere on `X`, in dimension
`d ≥ 3`. -/
theorem IsEquivalent.ae_curvatureNorm_eq (h : D.IsEquivalent D') (hd : 3 ≤ finrank ℝ E) :
    ∀ᵐ x ∂μ, x ∈ X → D'.connection.curvatureNorm hd x = D.connection.curvatureNorm hd x :=
  let ⟨_, hf⟩ := h
  hf.ae_curvatureNorm_eq hd

/-! ### Global potentials -/

/-- **Global potentials.** A potential of class `W^{1,d/2}_loc` on `X` is a connection on the
trivial bundle, whose cover has the single member `X`. -/
@[expose, simps]
def ofPotential {A : E → E →L[ℝ] S.NormedLieAlgebra} (hA : S.IsRoughPotential X A μ) :
    RoughConnection.{w} S X μ where
  bundle := RoughBundle.trivial S.group X μ
  connection :=
    { potential := fun _ => A
      isRoughPotential := fun _ => hA
      isGaugeTransformOn := fun _ _ => isGaugeTransformOn_one }

variable {A A' : E → E →L[ℝ] S.NormedLieAlgebra}

/-- The curvature norm of a global potential is the size of its curvature. -/
theorem ae_curvatureNorm_ofPotential (hA : S.IsRoughPotential X A μ) (hd : 3 ≤ finrank ℝ E)
    {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hF : S.HasCurvatureOn X A F μ) :
    ∀ᵐ x ∂μ, x ∈ X → (ofPotential.{w} hA).connection.curvatureNorm hd x =
      √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) :=
  (ofPotential.{w} hA).connection.ae_curvatureNorm_eq hd (i := PUnit.unit) hF

/-- **Rough connections with a given global potential.** In dimension `d ≥ 3`, a rough connection
with transition maps `O i j` and local potentials `A i` is equivalent to the one of the global
potential `A` exactly when there are `T i ∈ G^{2,d/2}_loc(U i)` with `T i * O i j = T j` almost
everywhere on `U i ∩ U j` and `A = T i · A i` on every `U i`. -/
theorem isEquivalent_ofPotential_iff_exists (hA : S.IsRoughPotential X A μ)
    (hd : 3 ≤ finrank ℝ E) :
    D.IsEquivalent (ofPotential.{w₂} hA) ↔ ∃ T : D.bundle.ι → E → Matrix n n ℂ,
      (∀ i, S.group.MemWkpLoc 2 (finrank ℝ E / 2) (D.bundle.cover i) (T i) μ) ∧
      (∀ i j, ∀ᵐ x ∂μ, x ∈ D.bundle.cover i → x ∈ D.bundle.cover j →
        T i x * D.bundle.transition i j x = T j x) ∧
      ∀ i, S.IsGaugeTransformOn (D.bundle.cover i) (T i) (D.connection.potential i) A μ := by
  rw [isEquivalent_iff_exists_isIntertwiner hd]
  constructor
  · rintro ⟨T, hT, h⟩
    obtain ⟨hT₁, hT₂⟩ :=
      (RoughBundle.isIntertwiner_trivial_iff (T := fun i => T i PUnit.unit)).1 hT
    exact ⟨fun i => T i PUnit.unit, hT₁, hT₂, fun i =>
      (h i PUnit.unit).mono (le_inf le_rfl (D.bundle.cover_le i))⟩
  · rintro ⟨T, hT₁, hT₂, h⟩
    exact ⟨fun i _ => T i, RoughBundle.isIntertwiner_trivial_iff.2 ⟨hT₁, hT₂⟩,
      fun i _ => (h i).mono inf_le_left⟩

/-- **Global potentials exist exactly on trivial bundles.** In dimension `d ≥ 3`, the bundle of a
rough connection is equivalent to the trivial one exactly when the connection is equivalent to the
one of a global potential of class `W^{1,d/2}_loc(X)`. -/
theorem isEquivalent_bundle_trivial_iff (hd : 3 ≤ finrank ℝ E) :
    D.bundle.IsEquivalent (RoughBundle.trivial.{w₂} S.group X μ) ↔
      ∃ (A : E → E →L[ℝ] S.NormedLieAlgebra) (hA : S.IsRoughPotential X A μ),
        D.IsEquivalent (ofPotential.{w₂} hA) := by
  refine ⟨fun h => ?_, fun ⟨_, _, h⟩ => h.isEquivalent_bundle⟩
  obtain ⟨f⟩ := RoughBundle.isEquivalent_iff_nonempty_isomorphism.1 h
  obtain ⟨D', hD'⟩ := D.connection.exists_isTransport f hd
  exact ⟨D'.potential PUnit.unit, D'.isRoughPotential PUnit.unit, f, hD'⟩

/-- **Equivalence of global potentials is gauge equivalence**: in dimension `d ≥ 3`, two potentials
of class `W^{1,d/2}_loc` on `X` define equivalent rough connections exactly when `A' = O · A` for a
gauge transformation `O ∈ G^{2,d/2}_loc(X)`. -/
theorem isEquivalent_ofPotential_iff (hA : S.IsRoughPotential X A μ)
    (hA' : S.IsRoughPotential X A' μ) (hd : 3 ≤ finrank ℝ E) :
    (ofPotential.{w₁} hA).IsEquivalent (ofPotential.{w₂} hA') ↔
      ∃ O, S.group.MemWkpLoc 2 (finrank ℝ E / 2) X O μ ∧ S.IsGaugeTransformOn X O A A' μ := by
  rw [isEquivalent_iff_exists_isIntertwiner hd]
  constructor
  · rintro ⟨T, hT, h⟩
    exact ⟨T PUnit.unit PUnit.unit, (hT.memWkpLoc _ _).mono (le_inf le_rfl le_rfl),
      (h _ _).mono (le_inf le_rfl le_rfl)⟩
  · rintro ⟨O, hO, h⟩
    exact ⟨fun _ _ => O, RoughBundle.isIntertwiner_trivial hO, fun _ _ => h.mono inf_le_left⟩

end RoughConnection

end TauCeti.CompactMatrixStructureGroup
