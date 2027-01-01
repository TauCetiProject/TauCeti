/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.Gauge
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Critical
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Equivalence of rough principal bundles

Let `P` and `Q` be rough bundles on `X` with structure group `G` (`ClosedSubgroup.RoughBundle`),
with covers `(U i)`, `(V a)` and transition maps `O i j`, `O' a b`. An isomorphism from `P` to `Q`
is given on a common refinement `(W k)` of the two covers, `W k ⊆ U (l k) ∩ V (r k)`, by maps
`T k ∈ G^{2,d/2}_loc(W k)` which intertwine the cocycles:

`T k * O (l k) (l m) = O' (r k) (r m) * T m` almost everywhere on `W k ∩ W m`.

`P` and `Q` are equivalent if there is an isomorphism between them.

In dimension `d ≥ 3`, where `G^{2,d/2}_loc` is closed under products, an isomorphism over any common
refinement determines maps `T i a` on all the `U i ∩ V a`, with `T i a * O i j = O' a b * T j b`, by
gluing the maps `O' a (r k) * T k * O (l k) i` along the `W k`
(`ClosedSubgroup.RoughBundle.Isomorphism.exists_isIntertwiner`). So the refinement can always be
taken to be the one by the `U i ∩ V a`, and the size of its index type does not matter. This is what
makes the relation transitive across bundles whose covers are indexed in different universes.

Hence, in dimension `d ≥ 3`, equivalence is an equivalence relation, compatible with refinement. In
every dimension it is reflexive, symmetric and compatible with restriction.

## Main declarations

* `ClosedSubgroup.RoughBundle.Isomorphism`: isomorphisms over a common refinement, with
  `refl`, `symm`, `trans`, `refine` and `restrict`.
* `ClosedSubgroup.RoughBundle.IsIntertwiner`: families `T i a` on the `U i ∩ V a` intertwining the
  cocycles, with `ClosedSubgroup.RoughBundle.isIntertwiner_trivial_iff`.
* `ClosedSubgroup.RoughBundle.IsEquivalent`: equivalence of rough bundles, with
  `ClosedSubgroup.RoughBundle.isEquivalent_iff_exists_isIntertwiner` and
  `ClosedSubgroup.RoughBundle.equivalence_isEquivalent`.
* `ClosedSubgroup.RoughBundle.isEquivalent_trivial_iff`: a bundle is equivalent to the trivial one
  exactly when it has a gauge over `X` (`ClosedSubgroup.RoughBundle.IsGaugeOn`), so that its cocycle
  is a coboundary, `O i j = (T i)⁻¹ * T j`. For restrictions, see
  `ClosedSubgroup.RoughBundle.isEquivalent_restrict_trivial_iff`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace ClosedSubgroup.RoughBundle

universe w₁ w₂ w₃ w₄ w

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [MeasurableSpace E] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {X Y : Opens E}
  {μ : Measure E}

section NormedSpace

variable [NormedSpace ℝ E]

/-- An **isomorphism of rough bundles** `P` and `Q` over a common refinement of their covers: maps
`T k ∈ G^{2,d/2}_loc(W k)` on an open cover `(W k)` of `X` with `W k ⊆ U (l k) ∩ V (r k)`, which
intertwine the transition maps almost everywhere on the overlaps. -/
structure Isomorphism (P : RoughBundle.{w₁} G X μ) (Q : RoughBundle.{w₂} G X μ) where
  /-- The index type of the common refinement. -/
  κ : Type w
  /-- The members of the common refinement. -/
  cover : κ → Opens E
  /-- The common refinement covers `X`. -/
  iSup_cover : ⨆ k, cover k = X
  /-- A member of the cover of `P` containing `cover k`. -/
  left : κ → P.ι
  /-- A member of the cover of `Q` containing `cover k`. -/
  right : κ → Q.ι
  /-- `cover k` is contained in the chosen member of the cover of `P`. -/
  cover_le_left (k : κ) : cover k ≤ P.cover (left k)
  /-- `cover k` is contained in the chosen member of the cover of `Q`. -/
  cover_le_right (k : κ) : cover k ≤ Q.cover (right k)
  /-- The maps `T k`, meaningful on `cover k`. -/
  gauge : κ → E → Matrix n n 𝕜
  /-- The maps `T k` are of class `G^{2,d/2}_loc`. -/
  memWkpLoc_gauge (k : κ) : G.MemWkpLoc 2 (finrank ℝ E / 2) (cover k) (gauge k) μ
  /-- The maps `T k` intertwine the transition maps. -/
  ae_gauge_mul (k m : κ) : ∀ᵐ x ∂μ, x ∈ cover k → x ∈ cover m →
    gauge k x * P.transition (left k) (left m) x = Q.transition (right k) (right m) x * gauge m x

/-- `P.IsIntertwiner Q T` says that the maps `T i a ∈ G^{2,d/2}_loc(U i ∩ V a)`, for `U i` and `V a`
in the covers of `P` and `Q`, intertwine the transition maps almost everywhere:
`T i a * O i j = O' a b * T j b`. Such a family is an isomorphism from `P` to `Q` over the common
refinement by the `U i ∩ V a` (`ClosedSubgroup.RoughBundle.IsIntertwiner.toIsomorphism`). -/
structure IsIntertwiner (P : RoughBundle.{w₁} G X μ) (Q : RoughBundle.{w₂} G X μ)
    (T : P.ι → Q.ι → E → Matrix n n 𝕜) : Prop where
  /-- The maps `T i a` are of class `G^{2,d/2}_loc`. -/
  memWkpLoc (i : P.ι) (a : Q.ι) :
    G.MemWkpLoc 2 (finrank ℝ E / 2) (P.cover i ⊓ Q.cover a) (T i a) μ
  /-- The maps `T i a` intertwine the transition maps. -/
  ae_mul_transition (i j : P.ι) (a b : Q.ι) : ∀ᵐ x ∂μ, x ∈ P.cover i → x ∈ P.cover j →
    x ∈ Q.cover a → x ∈ Q.cover b →
      T i a x * P.transition i j x = Q.transition a b x * T j b x

/-- `P.IsEquivalent Q` says that the rough bundles `P` and `Q` on `X` are **equivalent**: there is
an isomorphism between them over a common refinement of their covers. In dimension `d ≥ 3` the
refinement may be indexed in any universe
(`ClosedSubgroup.RoughBundle.Isomorphism.isEquivalent`). -/
def IsEquivalent (P : RoughBundle.{w₁} G X μ) (Q : RoughBundle.{w₂} G X μ) : Prop :=
  Nonempty (Isomorphism.{w₁, w₂, max w₁ w₂} P Q)

variable {P : RoughBundle.{w₁} G X μ} {Q : RoughBundle.{w₂} G X μ}

/-- The constructor-and-eliminator form of `ClosedSubgroup.RoughBundle.IsEquivalent`. -/
theorem isEquivalent_iff_nonempty_isomorphism :
    P.IsEquivalent Q ↔ Nonempty (Isomorphism.{w₁, w₂, max w₁ w₂} P Q) :=
  Iff.rfl

/-- The isomorphism over the common refinement by the `U i ∩ V a` defined by intertwining maps. -/
@[expose, simps]
def IsIntertwiner.toIsomorphism {T : P.ι → Q.ι → E → Matrix n n 𝕜} (hT : P.IsIntertwiner Q T) :
    Isomorphism.{w₁, w₂, max w₁ w₂} P Q where
  κ := P.ι × Q.ι
  cover p := P.cover p.1 ⊓ Q.cover p.2
  iSup_cover := by rw [← iSup_inf_iSup, P.iSup_cover, Q.iSup_cover, inf_idem]
  left := Prod.fst
  right := Prod.snd
  cover_le_left _ := inf_le_left
  cover_le_right _ := inf_le_right
  gauge p := T p.1 p.2
  memWkpLoc_gauge p := hT.memWkpLoc p.1 p.2
  ae_gauge_mul p q := (hT.ae_mul_transition p.1 q.1 p.2 q.2).mono fun _ hx hp hq =>
    hx hp.1 hq.1 hp.2 hq.2

namespace Isomorphism

section Cover

variable (f : Isomorphism.{w₁, w₂, w} P Q) (i : P.ι) (a : Q.ι) (k : f.κ)

/-- The `U i ∩ V a ∩ W k` cover `U i ∩ V a`. -/
theorem iSup_inf_cover : ⨆ k, P.cover i ⊓ Q.cover a ⊓ f.cover k = P.cover i ⊓ Q.cover a := by
  rw [← inf_iSup_eq, f.iSup_cover, inf_eq_left.2 (inf_le_left.trans (P.cover_le i))]

/-- `U i ∩ V a ∩ W k` lies in the overlap `U (l k) ∩ U i` of members of the cover of `P`. -/
theorem inf_cover_le_left :
    P.cover i ⊓ Q.cover a ⊓ f.cover k ≤ P.cover (f.left k) ⊓ P.cover i :=
  le_inf (inf_le_right.trans (f.cover_le_left k)) (inf_le_left.trans inf_le_left)

/-- `U i ∩ V a ∩ W k` lies in the overlap `V a ∩ V (r k)` of members of the cover of `Q`. -/
theorem inf_cover_le_right :
    P.cover i ⊓ Q.cover a ⊓ f.cover k ≤ Q.cover a ⊓ Q.cover (f.right k) :=
  le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans (f.cover_le_right k))

end Cover

/-- The maps `T k` have invertible values almost everywhere. -/
theorem ae_isUnit_det_gauge [OpensMeasurableSpace E] (f : Isomorphism.{w₁, w₂, w} P Q) (k : f.κ) :
    ∀ᵐ x ∂μ, x ∈ f.cover k → IsUnit (f.gauge k x).det :=
  ((ae_restrict_iff' (f.cover k).isOpen.measurableSet).1 (f.memWkpLoc_gauge k).ae_mem).mono
    fun _ hx hk => isUnit_det_of_mem_image_coe_matrix (hx hk)

/-- An isomorphism of rough bundles restricts to a smaller open set. -/
@[expose, simps]
def restrict (f : Isomorphism.{w₁, w₂, w} P Q) (hY : Y ≤ X) :
    Isomorphism.{w₁, w₂, w} (P.restrict hY) (Q.restrict hY) where
  κ := f.κ
  cover k := f.cover k ⊓ Y
  iSup_cover := by rw [← iSup_inf_eq, f.iSup_cover, inf_eq_right.2 hY]
  left := f.left
  right := f.right
  cover_le_left k := inf_le_inf_right Y (f.cover_le_left k)
  cover_le_right k := inf_le_inf_right Y (f.cover_le_right k)
  gauge := f.gauge
  memWkpLoc_gauge k := (f.memWkpLoc_gauge k).mono inf_le_left
  ae_gauge_mul k m := (f.ae_gauge_mul k m).mono fun _ hx hk hm => hx hk.1 hm.1

/-- The inverse isomorphism, given by the maps `(T k)⁻¹`. -/
@[expose, simps]
def symm [OpensMeasurableSpace E] (f : Isomorphism.{w₁, w₂, w} P Q) :
    Isomorphism.{w₂, w₁, w} Q P where
  κ := f.κ
  cover := f.cover
  iSup_cover := f.iSup_cover
  left := f.right
  right := f.left
  cover_le_left := f.cover_le_right
  cover_le_right := f.cover_le_left
  gauge k := (f.gauge k)⁻¹
  memWkpLoc_gauge k := (f.memWkpLoc_gauge k).inv
  ae_gauge_mul k m := by
    filter_upwards [f.ae_gauge_mul k m, f.ae_isUnit_det_gauge k, f.ae_isUnit_det_gauge m]
      with x h hk hm hxk hxm
    -- Cancel `T k` on the left and `T m` on the right in the intertwining relation.
    rw [Pi.inv_apply, Pi.inv_apply, ← Matrix.mul_nonsing_inv_cancel_right _
      ((f.gauge k x)⁻¹ * Q.transition (f.right k) (f.right m) x) (hm hxm), Matrix.mul_assoc _ _
      (f.gauge m x), ← h hxk hxm, Matrix.nonsing_inv_mul_cancel_left _ _ (hk hxk)]

end Isomorphism

/-- Equivalence of rough bundles is symmetric. -/
@[symm]
theorem IsEquivalent.symm [OpensMeasurableSpace E] : P.IsEquivalent Q → Q.IsEquivalent P :=
  fun ⟨f⟩ => ⟨f.symm⟩

/-- Equivalent rough bundles have equivalent restrictions. -/
theorem IsEquivalent.restrict (h : P.IsEquivalent Q) (hY : Y ≤ X) :
    (P.restrict hY).IsEquivalent (Q.restrict hY) :=
  h.map fun f => f.restrict hY

namespace Isomorphism

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

/-- The isomorphism from a rough bundle to the same bundle on a refinement of its cover, given by
the identity maps. -/
@[expose, simps]
def refine (P : RoughBundle.{w₁} G X μ) {κ : Type w} (r : κ → P.ι) (W : κ → Opens E)
    (hW : ∀ k, W k ≤ P.cover (r k)) (hX : ⨆ k, W k = X) :
    Isomorphism.{w₁, w, w} P (P.refine r W hW hX) where
  κ := κ
  cover := W
  iSup_cover := hX
  left := r
  right := id
  cover_le_left := hW
  cover_le_right _ := le_rfl
  gauge _ := 1
  memWkpLoc_gauge _ := (memWkpLoc_const (1 : G)).congr_ae (.of_forall fun _ => by simp)
  ae_gauge_mul _ _ := .of_forall fun _ _ _ => by simp

/-- The identity isomorphism of a rough bundle. -/
@[expose, simps]
def refl (P : RoughBundle.{w₁} G X μ) : Isomorphism.{w₁, w₁, w₁} P P where
  κ := P.ι
  cover := P.cover
  iSup_cover := P.iSup_cover
  left := id
  right := id
  cover_le_left _ := le_rfl
  cover_le_right _ := le_rfl
  gauge _ := 1
  memWkpLoc_gauge _ := (memWkpLoc_const (1 : G)).congr_ae (.of_forall fun _ => by simp)
  ae_gauge_mul _ _ := .of_forall fun _ _ _ => by simp

end Isomorphism

end NormedSpace

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  {P : RoughBundle.{w₁} G X μ} {Q : RoughBundle.{w₂} G X μ} {R : RoughBundle.{w₃} G X μ}

namespace Isomorphism

/-- The composite of two isomorphisms of rough bundles, in dimension `d ≥ 3`. It is defined over the
common refinement by the intersections `W k ∩ W' m`, by the maps `T' m * O' (l' m) (r k) * T k`,
where `O'` are the transition maps of the bundle in the middle. -/
@[expose, simps]
def trans (f : Isomorphism.{w₁, w₂, w} P Q) (g : Isomorphism.{w₂, w₃, w₄} Q R)
    (hd : 3 ≤ finrank ℝ E) : Isomorphism.{w₁, w₃, max w w₄} P R where
  κ := f.κ × g.κ
  cover p := f.cover p.1 ⊓ g.cover p.2
  iSup_cover := by rw [← iSup_inf_iSup, f.iSup_cover, g.iSup_cover, inf_idem]
  left p := f.left p.1
  right p := g.right p.2
  cover_le_left p := inf_le_left.trans (f.cover_le_left p.1)
  cover_le_right p := inf_le_right.trans (g.cover_le_right p.2)
  gauge p := g.gauge p.2 * Q.transition (g.left p.2) (f.right p.1) * f.gauge p.1
  memWkpLoc_gauge p := .mul_of_critical one_le_two hd
    (.mul_of_critical one_le_two hd ((g.memWkpLoc_gauge p.2).mono inf_le_right)
      ((Q.memWkpLoc_transition _ _).mono (le_inf (inf_le_right.trans (g.cover_le_left p.2))
        (inf_le_left.trans (f.cover_le_right p.1)))))
    ((f.memWkpLoc_gauge p.1).mono inf_le_left)
  ae_gauge_mul p q := by
    filter_upwards [f.ae_gauge_mul p.1 q.1, g.ae_gauge_mul p.2 q.2,
      Q.ae_transition_mul (g.left p.2) (f.right p.1) (f.right q.1),
      Q.ae_transition_mul (g.left p.2) (g.left q.2) (f.right q.1)] with x hf hg h₁ h₂ hp hq
    have hp₁ := f.cover_le_right _ hp.1
    have hq₁ := f.cover_le_right _ hq.1
    have hp₂ := g.cover_le_left _ hp.2
    have hq₂ := g.cover_le_left _ hq.2
    simp only [Pi.mul_apply, Matrix.mul_assoc]
    rw [hf hp.1 hq.1, ← Matrix.mul_assoc (Q.transition _ _ x), h₁ hp₂ hp₁ hq₁, ← h₂ hp₂ hq₂ hq₁,
      Matrix.mul_assoc, ← Matrix.mul_assoc, hg hp.2 hq.2, Matrix.mul_assoc]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- On `U i ∩ V a ∩ W k`, the map `O' a (r k) * T k * O (l k) i` does not depend on `k`. -/
private theorem ae_transition_mul_gauge_mul_transition (f : Isomorphism.{w₁, w₂, w} P Q)
    (i : P.ι) (a : Q.ι) (k m : f.κ) : ∀ᵐ x ∂μ, x ∈ P.cover i → x ∈ Q.cover a →
      x ∈ f.cover k → x ∈ f.cover m →
      Q.transition a (f.right k) x * f.gauge k x * P.transition (f.left k) i x =
        Q.transition a (f.right m) x * f.gauge m x * P.transition (f.left m) i x := by
  filter_upwards [f.ae_gauge_mul k m, Q.ae_transition_mul a (f.right k) (f.right m),
    P.ae_transition_mul (f.left k) (f.left m) i] with x hf hQ hP hi ha hk hm
  rw [← hP (f.cover_le_left k hk) (f.cover_le_left m hm) hi, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (f.gauge k x), hf hk hm, ← Matrix.mul_assoc,
    hQ ha (f.cover_le_right k hk) (f.cover_le_right m hm)]

/-- **An isomorphism over any common refinement gives intertwining maps on all the intersections
`U i ∩ V a`** of the two covers, in dimension `d ≥ 3`. On `W k` they are
`T i a = O' a (r k) * T k * O (l k) i`. -/
theorem exists_isIntertwiner (f : Isomorphism.{w₁, w₂, w} P Q) (hd : 3 ≤ finrank ℝ E) :
    ∃ T, P.IsIntertwiner Q T ∧ ∀ i a k, ∀ᵐ x ∂μ, x ∈ P.cover i → x ∈ Q.cover a → x ∈ f.cover k →
      T i a x =
        Q.transition a (f.right k) x * f.gauge k x * P.transition (f.left k) i x := by
  have hglue (i : P.ι) (a : Q.ι) := TauCeti.exists_forall_ae_mem_eq (μ := μ)
    (fun k => P.cover i ⊓ Q.cover a ⊓ f.cover k)
    (fun k x => Q.transition a (f.right k) x * f.gauge k x * P.transition (f.left k) i x)
    fun k m => (f.ae_transition_mul_gauge_mul_transition i a k m).mono fun x hx hk hm =>
      hx hk.1.1 hk.1.2 hk.2 hm.2
  choose T hT using hglue
  refine ⟨T, ⟨fun i a => ?_, fun i j a b => ?_⟩, fun i a k => (hT i a k).mono
    fun x hx hi ha hk => hx ⟨⟨hi, ha⟩, hk⟩⟩
  · rw [← f.iSup_inf_cover i a, memWkpLoc_iSup_iff]
    intro k
    have hQ := (Q.memWkpLoc_transition a (f.right k)).mono (f.inf_cover_le_right i a k)
    have hP := (P.memWkpLoc_transition (f.left k) i).mono (f.inf_cover_le_left i a k)
    refine (MemWkpLoc.mul_of_critical one_le_two hd (.mul_of_critical one_le_two hd hQ
      ((f.memWkpLoc_gauge k).mono inf_le_right)) hP).congr_ae
        ((ae_restrict_iff' (Opens.isOpen _).measurableSet).2 ?_)
    exact (hT i a k).mono fun x hx h => (hx h).symm
  · have h : ∀ᵐ x ∂μ, x ∈ ⨆ k, f.cover k → x ∈ P.cover i → x ∈ P.cover j → x ∈ Q.cover a →
        x ∈ Q.cover b → T i a x * P.transition i j x = Q.transition a b x * T j b x := by
      refine TauCeti.ae_mem_iSup_iff.2 fun k => ?_
      filter_upwards [hT i a k, hT j b k, P.ae_transition_mul (f.left k) i j,
        Q.ae_transition_mul a b (f.right k)] with x hi hj hP hQ hk hxi hxj hxa hxb
      rw [hi ⟨⟨hxi, hxa⟩, hk⟩, hj ⟨⟨hxj, hxb⟩, hk⟩, Matrix.mul_assoc,
        hP (f.cover_le_left k hk) hxi hxj, ← hQ hxa hxb (f.cover_le_right k hk)]
      simp only [Matrix.mul_assoc]
    filter_upwards [h] with x hx hi
    exact hx (f.iSup_cover.symm ▸ P.cover_le i hi) hi

/-- In dimension `d ≥ 3`, bundles with an isomorphism over a common refinement indexed in any
universe are equivalent. -/
theorem isEquivalent (f : Isomorphism.{w₁, w₂, w} P Q) (hd : 3 ≤ finrank ℝ E) :
    P.IsEquivalent Q :=
  let ⟨_, hT, _⟩ := f.exists_isIntertwiner hd
  ⟨hT.toIsomorphism⟩

end Isomorphism

/-- In dimension `d ≥ 3`, rough bundles are equivalent exactly when there are intertwining maps on
all the intersections `U i ∩ V a` of their covers. -/
theorem isEquivalent_iff_exists_isIntertwiner (hd : 3 ≤ finrank ℝ E) :
    P.IsEquivalent Q ↔ ∃ T, P.IsIntertwiner Q T :=
  ⟨fun ⟨f⟩ => let ⟨T, hT, _⟩ := f.exists_isIntertwiner hd; ⟨T, hT⟩,
    fun ⟨_, hT⟩ => ⟨hT.toIsomorphism⟩⟩

/-! ### Equivalence is an equivalence relation -/

/-- Every rough bundle is equivalent to itself. -/
@[refl]
theorem IsEquivalent.refl (P : RoughBundle.{w₁} G X μ) : P.IsEquivalent P :=
  ⟨.refl P⟩

/-- Equivalence of rough bundles is transitive, in dimension `d ≥ 3`. The three covers may be
indexed in different universes. -/
theorem IsEquivalent.trans (hPQ : P.IsEquivalent Q) (hQR : Q.IsEquivalent R)
    (hd : 3 ≤ finrank ℝ E) : P.IsEquivalent R :=
  let ⟨f⟩ := hPQ
  let ⟨g⟩ := hQR
  (f.trans g hd).isEquivalent hd

/-- **Equivalence of rough bundles is an equivalence relation**, in dimension `d ≥ 3`. -/
theorem equivalence_isEquivalent (hd : 3 ≤ finrank ℝ E) :
    Equivalence (IsEquivalent (G := G) (X := X) (μ := μ) : RoughBundle.{w₁} G X μ → _ → Prop) :=
  ⟨.refl, .symm, fun h h' => h.trans h' hd⟩

/-- In dimension `d ≥ 3`, a rough bundle is equivalent to the same bundle on a refinement of its
cover. -/
theorem isEquivalent_refine (hd : 3 ≤ finrank ℝ E) (P : RoughBundle.{w₁} G X μ) {κ : Type w}
    (r : κ → P.ι) (W : κ → Opens E) (hW : ∀ k, W k ≤ P.cover (r k)) (hX : ⨆ k, W k = X) :
    P.IsEquivalent (P.refine r W hW hX) :=
  (Isomorphism.refine P r W hW hX).isEquivalent hd

/-- Every `O ∈ G^{2,d/2}_loc(X)` is an automorphism of the trivial bundle. -/
theorem isIntertwiner_trivial {O : E → Matrix n n 𝕜}
    (hO : G.MemWkpLoc 2 (finrank ℝ E / 2) X O μ) :
    (RoughBundle.trivial.{w₁} G X μ).IsIntertwiner (RoughBundle.trivial.{w₂} G X μ)
      fun _ _ => O :=
  ⟨fun _ _ => hO.mono inf_le_left,
    fun (_ _ _ _ : PUnit) => .of_forall fun _ _ _ _ _ => by simp⟩

/-- **Gauges over `X` are the isomorphisms with the trivial bundle.** Maps `T i` on the members
`U i` of the cover of `P` intertwine its cocycle with the trivial one exactly when they are a gauge
of `P` over `X`: `T i ∈ G^{2,d/2}_loc(U i)` and `T i * O i j = T j` almost everywhere on
`U i ∩ U j`. -/
theorem isIntertwiner_trivial_iff {T : P.ι → E → Matrix n n 𝕜} :
    P.IsIntertwiner (RoughBundle.trivial.{w₂} G X μ) (fun i _ => T i) ↔ P.IsGaugeOn X T := by
  refine ⟨fun hT => ⟨fun i => hT.memWkpLoc i PUnit.unit, fun i j => ?_⟩, fun hT =>
    ⟨fun i _ => hT.memWkpLoc i, fun i j (_ _ : PUnit) => ?_⟩⟩
  · filter_upwards [hT.ae_mul_transition i j PUnit.unit PUnit.unit] with x hx hX hi hj
    simpa using hx hi hj hX hX
  · filter_upwards [hT.ae_mul_transition i j] with x hx hi hj hX _
    simpa using hx hX hi hj

/-- **Global gauges.** In dimension `d ≥ 3`, a rough bundle is equivalent to the trivial one
exactly when it has a gauge over `X`, that is, when its cocycle is a coboundary: there are
`T i ∈ G^{2,d/2}_loc(U i)` with `T i * O i j = T j` almost everywhere on `U i ∩ U j`. -/
theorem isEquivalent_trivial_iff (hd : 3 ≤ finrank ℝ E) :
    P.IsEquivalent (RoughBundle.trivial.{w₂} G X μ) ↔ ∃ T, P.IsGaugeOn X T := by
  rw [isEquivalent_iff_exists_isIntertwiner hd]
  exact ⟨fun ⟨T, hT⟩ => ⟨fun i => T i PUnit.unit, isIntertwiner_trivial_iff.1 hT⟩,
    fun ⟨T, hT⟩ => ⟨fun i _ => T i, isIntertwiner_trivial_iff.2 hT⟩⟩

/-- **The restriction of a rough bundle to `Y ⊆ X` is trivial exactly when the bundle has a gauge
over `Y`**, in dimension `d ≥ 3`. -/
theorem isEquivalent_restrict_trivial_iff (hd : 3 ≤ finrank ℝ E) (hY : Y ≤ X) :
    (P.restrict hY).IsEquivalent (RoughBundle.trivial.{w₂} G Y μ) ↔ ∃ T, P.IsGaugeOn Y T := by
  rw [isEquivalent_trivial_iff hd]
  exact exists_congr fun (T : P.ι → E → Matrix n n 𝕜) =>
    (isGaugeOn_restrict_iff (T := T) hY).trans (by rw [inf_idem])

end ClosedSubgroup.RoughBundle
