/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.Bundle.Equivalence
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Gauges of rough principal bundles over open subsets

Let `P` be a rough bundle on `X` with structure group `G` (`ClosedSubgroup.RoughBundle`), with cover
`(U i)` and transition maps `O i j`. A gauge of `P` over the open set `W` is a family of maps
`T i ∈ G^{2,d/2}_loc(U i ∩ W)` with

`T i * O i j = T j` almost everywhere on `U i ∩ U j ∩ W`.

It trivializes the bundle over `W`: a gauge over `X` is an isomorphism with the trivial bundle, and
a gauge over `W ⊆ X` is one of the restriction to `W`. The bundle has the gauge `T i = O a i` over
the member `U a` of its cover.

In dimension `d ≥ 3`, two gauges `T`, `T'` over `W` differ by a gauge transformation: `T' i = g T i`
for one `g ∈ G^{2,d/2}_loc(X ∩ W)`. Suppose that `T` is a gauge over `W₁` and `T'` one over `W₂`.
On `W₁ ∩ W₂` we have `T i = g T' i`, and the two patch to a gauge over `W₁ ∪ W₂` if `g` extends to
`W₂`. Here `g` is only `G^{2,d/2}_loc`, so it need not be continuous, and cannot be cut off, as `G`
is not a linear space. Instead, let `Φ` be a `C²` map of `W₂` into `W₁ ∩ W₂` with invertible
derivative, which is the identity on `V ∩ W₂` for an open `V ⊆ W₁`. Then `g ∘ Φ` is in
`G^{2,d/2}_loc(W₂)` and equals `g` on `V ∩ W₂`. So `T` on `V` and `(g ∘ Φ) T'` on `W₂` patch to a
gauge over `V ∪ W₂` (`ClosedSubgroup.RoughBundle.IsGaugeOn.exists_sup`).

## Main declarations

* `ClosedSubgroup.RoughBundle.IsGaugeOn`: gauges over an open set, with
  `ClosedSubgroup.RoughBundle.isGaugeOn_transition`, the sheaf property
  `ClosedSubgroup.RoughBundle.isGaugeOn_iSup_iff`, and the gauges of a restriction,
  `ClosedSubgroup.RoughBundle.isGaugeOn_restrict_iff`.
* `ClosedSubgroup.RoughBundle.exists_isGaugeOn_iSup`: gauges which agree on overlaps glue.
* `ClosedSubgroup.RoughBundle.IsGaugeOn.exists_ae_eq_mul`: two gauges differ by a gauge
  transformation.
* `ClosedSubgroup.RoughBundle.IsGaugeOn.exists_sup`: patching two gauges.
* `ClosedSubgroup.RoughBundle.exists_isGaugeOn_iSup_of_mapsTo`: patching along an exhaustion.
* `ClosedSubgroup.RoughBundle.isGaugeOn_iff_isIntertwiner_trivial`: a gauge over `X` is an
  isomorphism with the trivial bundle.
* `ClosedSubgroup.RoughBundle.isEquivalent_trivial_iff_exists_isGaugeOn`,
  `ClosedSubgroup.RoughBundle.isEquivalent_restrict_trivial_iff`: gauges and triviality.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3. There the gauge
  transformation is extended by smoothing it, not by a change of variables.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace ClosedSubgroup.RoughBundle

universe w₁ w₂

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [MeasurableSpace E] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {X V W W₁ W₂ : Opens E}
  {μ : Measure E}

section NormedSpace

variable [NormedSpace ℝ E]

/-- `P.IsGaugeOn W T` says that `T` is a **gauge** of the rough bundle `P` over the open set `W`:
the maps `T i ∈ G^{2,d/2}_loc(U i ∩ W)`, for `U i` in the cover of `P`, satisfy `T i * O i j = T j`
almost everywhere on `U i ∩ U j ∩ W`. -/
structure IsGaugeOn (P : RoughBundle.{w₁} G X μ) (W : Opens E) (T : P.ι → E → Matrix n n 𝕜) :
    Prop where
  /-- The maps `T i` are of class `G^{2,d/2}_loc`. -/
  memWkpLoc (i : P.ι) : G.MemWkpLoc 2 (finrank ℝ E / 2) (P.cover i ⊓ W) (T i) μ
  /-- The maps `T i` trivialize the cocycle. -/
  ae_mul_transition (i j : P.ι) : ∀ᵐ x ∂μ, x ∈ W → x ∈ P.cover i → x ∈ P.cover j →
    T i x * P.transition i j x = T j x

variable {P : RoughBundle.{w₁} G X μ} {T T' T₁ T₂ : P.ι → E → Matrix n n 𝕜}

/-- A gauge over `W` is a gauge over every smaller open set. -/
theorem IsGaugeOn.mono (h : P.IsGaugeOn W T) (hV : V ≤ W) : P.IsGaugeOn V T :=
  ⟨fun i => (h.memWkpLoc i).mono (inf_le_inf_left _ hV),
    fun i j => (h.ae_mul_transition i j).mono fun _ hx hxV => hx (hV hxV)⟩

/-- **A bundle has a gauge over each member of its cover**, given by the transition maps. -/
theorem isGaugeOn_transition (P : RoughBundle.{w₁} G X μ) (a : P.ι) :
    P.IsGaugeOn (P.cover a) (P.transition a) :=
  ⟨fun i => inf_comm (P.cover a) (P.cover i) ▸ P.memWkpLoc_transition a i,
    fun i j => P.ae_transition_mul a i j⟩

/-- **Gauges of a restriction.** The gauges over `W` of the restriction of `P` to `Y ⊆ X` are the
gauges of `P` over `Y ∩ W`. -/
theorem isGaugeOn_restrict_iff {Y : Opens E} (hY : Y ≤ X) :
    (P.restrict hY).IsGaugeOn W T ↔ P.IsGaugeOn (Y ⊓ W) T := by
  refine ⟨fun h => ⟨fun i => inf_assoc (P.cover i) Y W ▸ h.memWkpLoc i, fun i j =>
    (h.ae_mul_transition i j).mono fun _ hx hW hi hj => hx hW.2 ⟨hi, hW.1⟩ ⟨hj, hW.1⟩⟩,
    fun h => ⟨fun i => (inf_assoc (P.cover i) Y W).symm ▸ h.memWkpLoc i, fun i j =>
      (h.ae_mul_transition i j).mono fun _ hx hW hi hj => hx ⟨hi.2, hW⟩ hi.1 hj.1⟩⟩

/-- The maps of a gauge have invertible values almost everywhere. -/
theorem IsGaugeOn.ae_isUnit_det [OpensMeasurableSpace E] (h : P.IsGaugeOn W T) (i : P.ι) :
    ∀ᵐ x ∂μ, x ∈ W → x ∈ P.cover i → IsUnit (T i x).det :=
  ((ae_restrict_iff' (Opens.isOpen _).measurableSet).1 (h.memWkpLoc i).ae_mem).mono
    fun _ hx hW hi => isUnit_det_of_mem_image_coe_matrix (hx ⟨hi, hW⟩)

/-- Being a gauge over `W` only depends on the almost-everywhere classes on the `U i ∩ W`. -/
theorem IsGaugeOn.congr_ae [OpensMeasurableSpace E] (h : P.IsGaugeOn W T)
    (hT : ∀ i, ∀ᵐ x ∂μ, x ∈ W → x ∈ P.cover i → T i x = T' i x) : P.IsGaugeOn W T' := by
  refine ⟨fun i => (h.memWkpLoc i).congr_ae
    ((ae_restrict_iff' (Opens.isOpen _).measurableSet).2 ((hT i).mono fun x hx hxi =>
      hx hxi.2 hxi.1)), fun i j => ?_⟩
  filter_upwards [h.ae_mul_transition i j, hT i, hT j] with x hx hi hj hW hxi hxj
  rw [← hi hW hxi, ← hj hW hxj, hx hW hxi hxj]

/-! ### Gluing -/

section Gluing

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- **The sheaf property of gauges.** A family of maps is a gauge over the union of a family of open
sets exactly when it is a gauge over each of them. -/
theorem isGaugeOn_iSup_iff {κ : Type*} (V : κ → Opens E) :
    P.IsGaugeOn (⨆ k, V k) T ↔ ∀ k, P.IsGaugeOn (V k) T := by
  refine ⟨fun h k => h.mono (le_iSup V k), fun h => ⟨fun i => ?_, fun i j => ?_⟩⟩
  · rw [inf_iSup_eq, memWkpLoc_iSup_iff]
    exact fun k => (h k).memWkpLoc i
  · exact TauCeti.ae_mem_iSup_iff.2 fun k => (h k).ae_mul_transition i j

/-- Every bundle has a gauge over the empty set. -/
@[simp]
theorem isGaugeOn_bot (P : RoughBundle.{w₁} G X μ) (T : P.ι → E → Matrix n n 𝕜) :
    P.IsGaugeOn ⊥ T := by
  rw [← iSup_of_empty (fun k : Empty => (k.elim : Opens E)), isGaugeOn_iSup_iff]
  exact fun k => k.elim

/-- **Gauges which agree on the overlaps glue.** -/
theorem exists_isGaugeOn_iSup {κ : Type*} (V : κ → Opens E) {T : κ → P.ι → E → Matrix n n 𝕜}
    (hT : ∀ k, P.IsGaugeOn (V k) (T k))
    (h : ∀ k l i, ∀ᵐ x ∂μ, x ∈ V k → x ∈ V l → x ∈ P.cover i → T k i x = T l i x) :
    ∃ T', P.IsGaugeOn (⨆ k, V k) T' ∧
      ∀ k i, ∀ᵐ x ∂μ, x ∈ V k → x ∈ P.cover i → T' i x = T k i x := by
  have hglue (i : P.ι) := TauCeti.exists_forall_ae_mem_eq (μ := μ) (fun k => P.cover i ⊓ V k)
    (fun k => T k i) fun k l => (h k l i).mono fun x hx hk hl => hx hk.2 hl.2 hk.1
  choose T' hT' using hglue
  have hT'' (k : κ) (i : P.ι) : ∀ᵐ x ∂μ, x ∈ V k → x ∈ P.cover i → T' i x = T k i x :=
    (hT' i k).mono fun x hx hk hi => hx ⟨hi, hk⟩
  exact ⟨T', (isGaugeOn_iSup_iff V).2 fun k => (hT k).congr_ae fun i =>
    (hT'' k i).mono fun x hx hk hi => (hx hk hi).symm, hT''⟩

end Gluing

end NormedSpace

/-! ### Gauge transformations -/

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  {P : RoughBundle.{w₁} G X μ} {T T' T₁ T₂ : P.ι → E → Matrix n n 𝕜}

/-- **Gauge transformations act on gauges**, in dimension `d ≥ 3`: if `T` is a gauge over `W` and
`g ∈ G^{2,d/2}_loc(X ∩ W)`, then `g * T i` is a gauge over `W`. -/
theorem IsGaugeOn.mul_left (h : P.IsGaugeOn W T) (hd : 3 ≤ finrank ℝ E) {g : E → Matrix n n 𝕜}
    (hg : G.MemWkpLoc 2 (finrank ℝ E / 2) (X ⊓ W) g μ) : P.IsGaugeOn W fun i => g * T i := by
  refine ⟨fun i => .mul_of_critical one_le_two hd
    (hg.mono (inf_le_inf_right _ (P.cover_le i))) (h.memWkpLoc i), fun i j => ?_⟩
  filter_upwards [h.ae_mul_transition i j] with x hx hW hi hj
  rw [Pi.mul_apply, Pi.mul_apply, Matrix.mul_assoc, hx hW hi hj]

/-- **Two gauges differ by a gauge transformation**, in dimension `d ≥ 3`: if `T` and `T'` are
gauges over `W`, then `T' i = g * T i` for one `g ∈ G^{2,d/2}_loc(X ∩ W)`. -/
theorem IsGaugeOn.exists_ae_eq_mul (h : P.IsGaugeOn W T) (h' : P.IsGaugeOn W T')
    (hd : 3 ≤ finrank ℝ E) : ∃ g, G.MemWkpLoc 2 (finrank ℝ E / 2) (X ⊓ W) g μ ∧
      ∀ i, ∀ᵐ x ∂μ, x ∈ W → x ∈ P.cover i → T' i x = g x * T i x := by
  -- The map `T' i * (T i)⁻¹` does not depend on `i`.
  obtain ⟨g, hg⟩ := TauCeti.exists_forall_ae_mem_eq (μ := μ) (fun i => P.cover i ⊓ W)
    (fun i => T' i * (T i)⁻¹) fun i j => by
      filter_upwards [h.ae_mul_transition i j, h'.ae_mul_transition i j,
        h.ae_isUnit_det j] with x hx hx' hj hxi hxj
      have hj' := hj hxi.2 hxj.1
      rw [← hx hxi.2 hxi.1 hxj.1, Matrix.det_mul] at hj'
      rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Pi.inv_apply, ← hx hxi.2 hxi.1 hxj.1,
        ← hx' hxi.2 hxi.1 hxj.1, Matrix.mul_inv_rev, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_of_mul_isUnit_right hj')]
  refine ⟨g, ?_, fun i => ?_⟩
  · rw [← P.iSup_cover, iSup_inf_eq, memWkpLoc_iSup_iff]
    exact fun i => (MemWkpLoc.mul_of_critical one_le_two hd (h'.memWkpLoc i)
      (h.memWkpLoc i).inv).congr_ae ((ae_restrict_iff' (Opens.isOpen _).measurableSet).2
        ((hg i).mono fun x hx hxi => (hx hxi).symm))
  · filter_upwards [hg i, h.ae_isUnit_det i] with x hx hi hW hxi
    rw [hx ⟨hxi, hW⟩, Pi.mul_apply, Pi.inv_apply,
      Matrix.nonsing_inv_mul_cancel_right _ _ (hi hW hxi)]

/-! ### Patching -/

/-- **Patching two gauges.** In dimension `d ≥ 3`, let `T₁` and `T₂` be gauges over `W₁` and
`W₂ ⊆ X`, and let `V ⊆ W₁`. Suppose that some `C²` map `Φ` of `W₂` into `W₁ ∩ W₂` with invertible
derivative is the identity on `V ∩ W₂`. Then there is a gauge over `V ∪ W₂` which equals `T₁`
on `V`. -/
theorem IsGaugeOn.exists_sup (h₁ : P.IsGaugeOn W₁ T₁) (h₂ : P.IsGaugeOn W₂ T₂)
    (hd : 3 ≤ finrank ℝ E) (hV : V ≤ W₁) (hW₂ : W₂ ≤ X) {Φ : E → E} (hΦ : ContDiffOn ℝ 2 Φ W₂)
    (hdet : ∀ x ∈ W₂, (fderiv ℝ Φ x).det ≠ 0) (hmaps : MapsTo Φ W₂ (W₁ ⊓ W₂ : Opens E))
    (hid : ∀ x ∈ V, x ∈ W₂ → Φ x = x) :
    ∃ T, P.IsGaugeOn (V ⊔ W₂) T ∧ ∀ i, ∀ᵐ x ∂μ, x ∈ V → x ∈ P.cover i → T i x = T₁ i x := by
  obtain ⟨g, hg, hgT⟩ := (h₂.mono inf_le_right).exists_ae_eq_mul (h₁.mono inf_le_left) hd
  -- The gauge transformation `g` from `T₂` to `T₁` extends to `W₂` as `g ∘ Φ`.
  have hgΦ : G.MemWkpLoc 2 (finrank ℝ E / 2) (X ⊓ W₂) (fun x => g (Φ x)) μ :=
    (hg.comp_contDiffOn_diffeo (hΦ.of_le one_le_two) hΦ hdet
      fun x hx => ⟨hW₂ (hmaps hx).2, hmaps hx⟩).mono inf_le_right
  have hagree (i : P.ι) : ∀ᵐ x ∂μ, x ∈ V → x ∈ W₂ → x ∈ P.cover i →
      T₁ i x = ((fun x => g (Φ x)) * T₂ i) x := by
    filter_upwards [hgT i] with x hx hxV hxW hi
    rw [Pi.mul_apply, hid x hxV hxW]
    exact hx ⟨hV hxV, hxW⟩ hi
  obtain ⟨T, hT, hT₁⟩ := exists_isGaugeOn_iSup (P := P) (fun b : Bool => cond b V W₂)
    (T := fun b => cond b T₁ fun i => (fun x => g (Φ x)) * T₂ i)
    (Bool.forall_bool.2 ⟨h₂.mul_left hd hgΦ, h₁.mono hV⟩) fun k l i => by
      cases k <;> cases l
      · exact .of_forall fun _ _ _ _ => rfl
      · exact (hagree i).mono fun x hx hW hV hi => (hx hV hW hi).symm
      · exact hagree i
      · exact .of_forall fun _ _ _ _ => rfl
  exact ⟨T, sup_eq_iSup V W₂ ▸ hT, hT₁ true⟩

/-- **Patching gauges along an exhaustion.** In dimension `d ≥ 3`, let `V 0 ⊆ V 1 ⊆ ⋯` be open sets
with `V m ⊆ W m ⊆ X`, such that `P` has a gauge over each `W m`. Suppose that, for every `m`, some
`C²` map of `W (m + 1)` into `W m ∩ W (m + 1)` with invertible derivative is the identity on
`V m ∩ W (m + 1)`. Then `P` has a gauge over the union of the `V m`. -/
theorem exists_isGaugeOn_iSup_of_mapsTo (hd : 3 ≤ finrank ℝ E) {V W : ℕ → Opens E}
    (hVm : Monotone V) (hVW : ∀ m, V m ≤ W m) (hW : ∀ m, W m ≤ X)
    (hT : ∀ m, ∃ T, P.IsGaugeOn (W m) T) {Φ : ℕ → E → E}
    (hΦ : ∀ m, ContDiffOn ℝ 2 (Φ m) (W (m + 1)))
    (hdet : ∀ m, ∀ x ∈ W (m + 1), (fderiv ℝ (Φ m) x).det ≠ 0)
    (hmaps : ∀ m, MapsTo (Φ m) (W (m + 1)) (W m ⊓ W (m + 1) : Opens E))
    (hid : ∀ m, ∀ x ∈ V m, x ∈ W (m + 1) → Φ m x = x) : ∃ T, P.IsGaugeOn (⨆ m, V m) T := by
  -- Correct the gauge over `W (m + 1)` to agree over `V m` with the one chosen over `W m`.
  have hstep (m : ℕ) (T : {T // P.IsGaugeOn (W m) T}) : ∃ T' : {T // P.IsGaugeOn (W (m + 1)) T},
      ∀ i, ∀ᵐ x ∂μ, x ∈ V m → x ∈ P.cover i → T'.val i x = T.val i x := by
    obtain ⟨T₂, hT₂⟩ := hT (m + 1)
    obtain ⟨T', hT', h⟩ :=
      T.property.exists_sup hT₂ hd (hVW m) (hW _) (hΦ m) (hdet m) (hmaps m) (hid m)
    exact ⟨⟨T', hT'.mono le_sup_right⟩, h⟩
  choose next hnext using hstep
  obtain ⟨T₀, hT₀⟩ := hT 0
  let S (m : ℕ) : {T // P.IsGaugeOn (W m) T} := Nat.rec ⟨T₀, hT₀⟩ next m
  have hS {k l : ℕ} (hkl : k ≤ l) (i : P.ι) :
      ∀ᵐ x ∂μ, x ∈ V k → x ∈ P.cover i → (S l).val i x = (S k).val i x := by
    induction l, hkl using Nat.le_induction with
    | base => exact .of_forall fun _ _ _ => rfl
    | succ l hkl ih =>
      filter_upwards [ih, hnext l (S l) i] with x hx hx' hk hi
      exact (hx' (hVm hkl hk) hi).trans (hx hk hi)
  obtain ⟨T, hT, -⟩ := exists_isGaugeOn_iSup V (fun m => (S m).property.mono (hVW m))
    fun k l i => by
    rcases le_total k l with hkl | hkl
    · exact (hS hkl i).mono fun x hx hk _ hi => (hx hk hi).symm
    · exact (hS hkl i).mono fun x hx _ hl hi => hx hl hi
  exact ⟨T, hT⟩

/-! ### Triviality -/

/-- **Gauges over `X` are the isomorphisms with the trivial bundle.** The maps `T i` are a gauge of
`P` over `X` exactly when they intertwine the cocycle of `P` with the trivial one. -/
theorem isGaugeOn_iff_isIntertwiner_trivial :
    P.IsGaugeOn X T ↔ P.IsIntertwiner (trivial.{w₂} G X μ) fun i _ => T i := by
  rw [isIntertwiner_trivial_iff]
  exact ⟨fun h => ⟨fun i => (h.memWkpLoc i).mono (le_inf le_rfl (P.cover_le i)), fun i j =>
    (h.ae_mul_transition i j).mono fun _ hx hi => hx (P.cover_le i hi) hi⟩,
    fun h => ⟨fun i => (h.1 i).mono inf_le_left, fun i j => (h.2 i j).mono fun _ hx _ => hx⟩⟩

/-- **A rough bundle is trivial exactly when it has a gauge over `X`**, in dimension `d ≥ 3`. -/
theorem isEquivalent_trivial_iff_exists_isGaugeOn (hd : 3 ≤ finrank ℝ E) :
    P.IsEquivalent (trivial.{w₂} G X μ) ↔ ∃ T, P.IsGaugeOn X T := by
  rw [isEquivalent_trivial_iff hd]
  exact exists_congr fun _ =>
    isIntertwiner_trivial_iff.symm.trans isGaugeOn_iff_isIntertwiner_trivial.{w₁, w₂}.symm

/-- **The restriction of a rough bundle to `W ⊆ X` is trivial exactly when the bundle has a gauge
over `W`**, in dimension `d ≥ 3`. -/
theorem isEquivalent_restrict_trivial_iff (hd : 3 ≤ finrank ℝ E) (hW : W ≤ X) :
    (P.restrict hW).IsEquivalent (trivial.{w₂} G W μ) ↔ ∃ T, P.IsGaugeOn W T := by
  rw [isEquivalent_trivial_iff_exists_isGaugeOn hd]
  exact exists_congr fun (T : P.ι → E → Matrix n n 𝕜) =>
    (isGaugeOn_restrict_iff (T := T) hW).trans (by rw [inf_idem])

end ClosedSubgroup.RoughBundle
