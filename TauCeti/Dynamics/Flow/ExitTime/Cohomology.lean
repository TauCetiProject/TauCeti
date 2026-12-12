/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.AlexanderSpanier.Cup.Relative
public import TauCeti.Dynamics.Flow.ExitTime
import TauCeti.AlgebraicTopology.AlexanderSpanier.Continuity
import TauCeti.AlgebraicTopology.AlexanderSpanier.Homotopy
import TauCeti.Dynamics.Flow.OmegaLimit

/-!
# The injectivity lemma of Conley and Zehnder

Let `ϕ` be a flow of `ℝ` on a space `α` and `P` a compact subset of `α` on which the exit time
(`Flow.exitTime`) is continuous, and let `L` be the set of points of `P` leaving `P` immediately,
that is, of exit time zero. Write `S = Inv(P) = {x | ∀ t, ϕ t x ∈ P}` for the maximal invariant
subset of `P`. Conley and Zehnder detect `S` by Alexander–Spanier cohomology: suppose that cup
product with a relative class `u ∈ H^K(P, L; Λ)` is injective on `Hⁿ(P; Λ)`. Then restriction
`Hⁿ(P; Λ) → Hⁿ(S; Λ)` is injective
(`Flow.injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem`). For instance, a nonzero class
of `Hⁿ(P; Λ)` survives on `S`, which is then nonempty.

The argument runs through the sets `N_t = {x ∈ P | t ≤ exitTime x}` of points staying in `P` for
time `t`, and `E_t = {x ∈ P | exitTime x ≤ t}` of points leaving `P` by time `t`.

* The flow stopped at the exit after time `t` (`Flow.stopAtExitMap`) is homotopic to the identity
  of `P` relative to `L`, and it carries `E_t` into `L`. So the identity map of pairs
  `(P, L) → (P, E_t)` induces a surjection `H^K(P, E_t; M) → H^K(P, L; M)`, split by pulling back
  along the stopped flow (`Flow.surjective_homologyMap_relativeCochainComplexMap_id`).
* Let `v ∈ Hⁿ(P; Λ)` vanish on `N_t`, and write `u` as the image of a class `w` of
  `H^K(P, E_{t+1}; Λ)`. By naturality `v ⌣ u` is the image of `v ⌣ w ∈ H^{n+K}(P, E_{t+1}; Λ)`. The
  interiors of `E_{t+1}` and `N_t` cover `P`, so `v ⌣ w` vanishes by excision to
  `(N_t, N_t ∩ E_{t+1})`
  (`TauCeti.AlexanderSpanier.relativeCohomologyCup_eq_zero_of_cohomologyMap_subtypeVal_eq_zero`).
  Hence `v ⌣ u = 0`, and `v = 0` by the hypothesis on `u`. So restriction to each `N_t` is
  injective (`Flow.injective_cohomologyMap_subtypeVal_setOf_le_exitTime`).
* The forward-trapped set `S⁺ = {x | exitTime x = ∞}` is the intersection of the decreasing compact
  sets `N_t`. By the continuity of Alexander–Spanier cohomology, a class vanishing on `S⁺` vanishes
  on some `N_t`, so restriction to `S⁺` is injective
  (`Flow.injective_cohomologyMap_subtypeVal_setOf_exitTime_eq_top`).
* A class vanishing on `S` vanishes on a neighbourhood `U` of `S`, again by continuity. The flow
  eventually carries `S⁺` into `U` (`Flow.eventually_mapsTo_setOf_exitTime_eq_top`), and on the
  forward invariant set `S⁺` its time-`T` map is homotopic to the identity. So the class vanishes
  on `S⁺` (`Flow.cohomologyMap_subtypeVal_setOf_exitTime_eq_top_apply_eq_zero`), hence is zero.
  This step uses neither the exit time nor cup products.

The first two steps need no metric: they hold for a closed compact set `P` in any topological
space. The continuity steps use a uniform structure on `α`, and the last step uses that `α` is
Hausdorff, as for a compact metric index pair.

## Main results

* `Flow.surjective_homologyMap_relativeCochainComplexMap_id`: the identity map of pairs
  `(P, L) → (P, E_t)` induces a surjection in relative cohomology.
* `Flow.subsingleton_relativeCohomology_of_exitTime_le`: if every point of `P` leaves `P` by some
  fixed time, then `H^K(P, L)` vanishes.
* `Flow.injective_cohomologyMap_subtypeVal_setOf_le_exitTime`: restriction to the points staying
  in `P` for time `t` is injective.
* `Flow.injective_cohomologyMap_subtypeVal_setOf_exitTime_eq_top`: restriction to the points whose
  forward orbit stays in `P` is injective.
* `Flow.cohomologyMap_subtypeVal_setOf_exitTime_eq_top_apply_eq_zero`: a class vanishing on the
  maximal invariant subset of a compact set `P` vanishes on the forward-trapped points.
* `Flow.injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem`: **the injectivity lemma**,
  restriction to the maximal invariant subset of `P` is injective.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Inventiones Mathematicae 73 (1983), 33–49.
-/

public section

open CategoryTheory Filter HomologicalComplex Set TauCeti.AlexanderSpanier
open scoped ENNReal NNReal Set.Notation

universe w u v

namespace Flow

variable {α : Type u}

section Topological

variable [TopologicalSpace α] {ϕ : Flow ℝ α} {P : Set α}

/-- **The stopped flow deforms the points leaving by time `t` into the exit set.** Let `P` be a
closed compact set on which the exit time is continuous, `L` the set of points of `P` of exit
time zero, and `E` the set of points of `P` leaving `P` by time `t`. Then the identity map of pairs
`(P, L) → (P, E)` induces a surjection `H^K(P, E; M) → H^K(P, L; M)`. The flow stopped at the exit
after time `t` is a map of pairs `(P, E) → (P, L)` homotopic to the identity of `(P, L)` through
maps of pairs. -/
theorem surjective_homologyMap_relativeCochainComplexMap_id {R : Type w} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (hPc : IsClosed P) (hPk : IsCompact P)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    (t : ℝ≥0) (hLE : MapsTo (ContinuousMap.id P) L {x : P | ϕ.exitTime P x ≤ t}) (K : ℕ) :
    Function.Surjective
      (homologyMap (relativeCochainComplexMap R M _ L (ContinuousMap.id P) hLE) K).hom := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPk
  have hLc : IsClosed L := by
    rw [show L = {x : P | ϕ.exitTime P x = 0} from Set.ext hL]
    exact isClosed_eq hτ.domRestrict continuous_const
  -- The flow stopped at the exit after time `t` is a self-map of the pair `(P, L)`, homotopic to
  -- the identity through maps of pairs, which carries `E` into `L`.
  set r := ϕ.stopAtExitMap hPc hτ t with hr
  have hrE : MapsTo r {x : P | ϕ.exitTime P x ≤ t} L := fun x hx ↦ (hL _).2 (by
    rw [hr, coe_stopAtExitMap_apply]
    exact (mapsTo_stopAtExit_setOf_exitTime_le hPc t ⟨x.property, hx⟩).2)
  have hrL : MapsTo r L L := fun x hx ↦ by
    rwa [show r x = x from Subtype.ext (by
      rw [hr, coe_stopAtExitMap_apply]
      exact stopAtExit_of_exitTime_eq_zero ((hL x).1 hx))]
  have hhom : (ContinuousMap.id P).HomotopicWith r fun f ↦ MapsTo f L L := by
    obtain ⟨F⟩ := ϕ.homotopicRel_stopAtExitMap hPc hτ t (L := {x | ϕ.exitTime P x = 0})
      fun _ h ↦ h
    refine ⟨⟨F.toHomotopy, fun s x hx ↦ ?_⟩⟩
    convert hx using 1
    exact F.eq_fst s ((hL x).1 hx)
  -- Pulling back along the stopped flow is a section.
  refine fun u ↦ ⟨(homologyMap (relativeCochainComplexMap R M L _ r hrE) K).hom u, ?_⟩
  -- The composite `(P, L) → (P, E) → (P, L)` is the stopped flow, as `r ∘ id = r`.
  have hfac : relativeCochainComplexMap R M L L r hrL =
      relativeCochainComplexMap R M L _ r hrE ≫
        relativeCochainComplexMap R M _ L (ContinuousMap.id P) hLE := by
    rw [← relativeCochainComplexMap_comp]
    simp only [ContinuousMap.comp_id]
  have hid : MapsTo (ContinuousMap.id P) L L := fun _ h ↦ h
  rw [← ConcreteCategory.comp_apply, ← homologyMap_comp, ← hfac,
    ← homologyMap_relativeCochainComplexMap_eq_of_homotopicWith R M hLc hid _ hhom K,
    relativeCochainComplexMap_id, homologyMap_id, ConcreteCategory.id_apply]

/-- **Bounded exit time kills the relative cohomology of the exit pair.** Let `P` be a closed
compact set on which the exit time is continuous, and `L` the set of points of `P` of exit time
zero. If every point of `P` leaves `P` by time `t`, then `H^K(P, L; M) = 0`: it is a quotient of
`H^K(P, P; M) = 0` (`Flow.surjective_homologyMap_relativeCochainComplexMap_id`). -/
theorem subsingleton_relativeCohomology_of_exitTime_le {R : Type w} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] (hPc : IsClosed P) (hPk : IsCompact P)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    (t : ℝ≥0) (ht : ∀ x : P, ϕ.exitTime P x ≤ t) (K : ℕ) :
    Subsingleton (relativeCohomology R M L K) := by
  have hE : {x : P | ϕ.exitTime P x ≤ t} = univ := eq_univ_of_forall ht
  have hsurj := surjective_homologyMap_relativeCochainComplexMap_id (R := R) (M := M) hPc hPk hτ
    hL t (hE ▸ mapsTo_univ _ _) K
  -- The set of points leaving by time `t` is `univ` only propositionally; generalize it to
  -- substitute `univ` in the dependent type of `hsurj`.
  revert hsurj
  generalize {x : P | ϕ.exitTime P x ≤ t} = E at hE ⊢
  subst hE
  exact fun hsurj ↦ hsurj.subsingleton

/-- **Restriction to the points staying for time `t` is injective.** Let `P` be a closed compact
set on which the exit time is continuous, and `L` the set of points of `P` of exit time zero.
If cup product with a class `u ∈ H^K(P, L; Λ)` is injective on `Hⁿ(P; Λ)`, then restriction from
`P` to the points staying in `P` during `[0, t]` is injective on `Hⁿ(P; Λ)`. -/
theorem injective_cohomologyMap_subtypeVal_setOf_le_exitTime {R : Type w} [CommRing R]
    {Λ : Type v} [Ring Λ] [Algebra R Λ] (hPc : IsClosed P) (hPk : IsCompact P)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    {n K : ℕ} (u : relativeCohomology R Λ L K)
    (hu : Function.Injective fun v : cohomology R P Λ n ↦
      relativeCohomologyCup R Λ L n K (n + K) rfl v u)
    (t : ℝ≥0) :
    Function.Injective
      (cohomologyMap R Λ (ContinuousMap.subtypeVal {x : P | (t : ℝ≥0∞) ≤ ϕ.exitTime P x})
        n).hom := by
  have hτ' : Continuous fun x : P ↦ ϕ.exitTime P x := hτ.domRestrict
  set N : Set P := {x | (t : ℝ≥0∞) ≤ ϕ.exitTime P x}
  -- The points leaving `P` by time `t + 1`. The interiors of `E` and `N` cover `P`.
  set E : Set P := {x | ϕ.exitTime P x ≤ ((t + 1 : ℝ≥0) : ℝ≥0∞)}
  have htt : (t : ℝ≥0∞) < ((t + 1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 (lt_add_one t)
  have hcover : interior E ∪ interior N = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases lt_or_ge (t : ℝ≥0∞) (ϕ.exitTime P x) with h | h
    · exact Or.inr (interior_maximal (t := {y : P | (t : ℝ≥0∞) < ϕ.exitTime P y})
        (fun y (hy : (t : ℝ≥0∞) < ϕ.exitTime P y) ↦ (hy.le : y ∈ N))
        (isOpen_lt continuous_const hτ') h)
    · exact Or.inl (interior_maximal (t := {y : P | ϕ.exitTime P y < ((t + 1 : ℝ≥0) : ℝ≥0∞)})
        (fun y (hy : ϕ.exitTime P y < ((t + 1 : ℝ≥0) : ℝ≥0∞)) ↦ (hy.le : y ∈ E))
        (isOpen_lt hτ' continuous_const) (h.trans_lt htt))
  have hNE : IsClosed (N ↓∩ E) :=
    (isClosed_le hτ' continuous_const).preimage continuous_subtypeVal
  -- `u` comes from a class `w` of `H^K(P, E)` along the identity map of pairs `(P, L) → (P, E)`.
  have hLE : MapsTo (ContinuousMap.id P) L E := fun x hx ↦ ((hL x).1 hx).le.trans zero_le
  obtain ⟨w, rfl⟩ := surjective_homologyMap_relativeCochainComplexMap_id hPc hPk hτ hL (t + 1)
    hLE K u
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hu ?_
  -- By naturality, `v ⌣ u` is the image of `v ⌣ w`, which vanishes by excision.
  have key := homologyMap_relativeCochainComplexMap_relativeCohomologyCup E L
    (ContinuousMap.id P) hLE rfl v w
  rw [relativeCohomologyCup_eq_zero_of_cohomologyMap_subtypeVal_eq_zero E hNE hcover rfl hv,
    _root_.map_zero, cohomologyMap_id, ModuleCat.hom_id, LinearMap.id_apply] at key
  exact key.symm.trans (LinearMap.map_zero₂ _ _).symm

end Topological

section Uniform

variable [UniformSpace α] {ϕ : Flow ℝ α} {P : Set α}

/-- **Restriction to the forward-trapped points is injective.** Let `P` be a closed compact subset
of a uniform space on which the exit time is continuous, and `L` the set of points of `P` of exit
time zero. If cup product with a class `u ∈ H^K(P, L; Λ)` is injective on `Hⁿ(P; Λ)`, then
restriction from `P` to the points whose forward orbit stays in `P` is injective on `Hⁿ(P; Λ)`. -/
theorem injective_cohomologyMap_subtypeVal_setOf_exitTime_eq_top {R : Type w} [CommRing R]
    {Λ : Type v} [Ring Λ] [Algebra R Λ] (hPc : IsClosed P) (hPk : IsCompact P)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    {n K : ℕ} (u : relativeCohomology R Λ L K)
    (hu : Function.Injective fun v : cohomology R P Λ n ↦
      relativeCohomologyCup R Λ L n K (n + K) rfl v u) :
    Function.Injective
      (cohomologyMap R Λ (ContinuousMap.subtypeVal {x : P | ϕ.exitTime P x = ∞}) n).hom := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hPk
  have hτ' : Continuous fun x : P ↦ ϕ.exitTime P x := hτ.domRestrict
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  -- The forward-trapped points are the intersection of the decreasing closed sets `N_t`, so `v`
  -- vanishes on one of them by continuity.
  set N : ℝ≥0 → Set P := fun t ↦ {x | (t : ℝ≥0∞) ≤ ϕ.exitTime P x}
  have hNc (t : ℝ≥0) : IsClosed (N t) := isClosed_le continuous_const hτ'
  have hN : Antitone N := fun _ _ hst _ hx ↦ (ENNReal.coe_le_coe.2 hst).trans hx
  have hNtop : ⋂ t, N t ⊆ {x : P | ϕ.exitTime P x = ∞} := fun _ hx ↦
    ENNReal.eq_top_of_forall_nnreal_le fun t ↦ mem_iInter.1 hx t
  obtain ⟨t, ht⟩ := exists_cohomologyMap_subtypeVal_apply_eq_zero_of_directed R Λ hN.directed_ge
    (fun t ↦ (hNc t).isCompact) hNc v
    (cohomologyMap_subtypeVal_apply_eq_zero_of_subset R Λ hNtop hv)
  exact (injective_iff_map_eq_zero _).1
    (injective_cohomologyMap_subtypeVal_setOf_le_exitTime hPc hPk hτ hL u hu t) v ht

/-- **Vanishing passes from the maximal invariant subset to the forward-trapped points.** Let `P`
be a compact subset of a Hausdorff uniform space. A class of `Hⁿ(P; M)` that restricts to zero on
the maximal invariant subset `{x | ∀ t, ϕ t x ∈ P}` restricts to zero on the points whose forward
orbit stays in `P`. -/
theorem cohomologyMap_subtypeVal_setOf_exitTime_eq_top_apply_eq_zero [T2Space α] {R : Type w}
    [Ring R] {M : Type v} [AddCommGroup M] [Module R M] (hP : IsCompact P) {n : ℕ}
    {v : cohomology R P M n}
    (hv : (cohomologyMap R M (ContinuousMap.subtypeVal {x : P | ∀ t, ϕ t x ∈ P}) n).hom v = 0) :
    (cohomologyMap R M (ContinuousMap.subtypeVal {x : P | ϕ.exitTime P x = ∞}) n).hom v = 0 := by
  have hPc := hP.isClosed
  -- The class `v` vanishes on a neighbourhood `U` of the maximal invariant subset `S` by
  -- continuity, and `U` contains the trace on `P` of an open set `V` of `α` containing `S`.
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have hS : IsClosed {x : P | ∀ t, ϕ t x ∈ P} :=
    (isClosed_setOf_forall_apply_mem hPc).preimage continuous_subtypeVal
  obtain ⟨U, hU, hvU⟩ := exists_mem_nhdsSet_cohomologyMap_subtypeVal_apply_eq_zero R M
    hS.isCompact v hv
  obtain ⟨_, hU'o, hSU', hU'U⟩ := mem_nhdsSet_iff_exists.1 hU
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hU'o
  have hInvV : {x | ∀ t, ϕ t x ∈ P} ⊆ V := fun x hx ↦
    hSU' (a := ⟨x, by simpa using hx 0⟩) (by simpa using hx)
  -- The flow carries the forward-trapped set `S⁺` into `V` at some time `T ≥ 0`.
  obtain ⟨T, hT, hTV⟩ := ((eventually_ge_atTop 0).and
    (eventually_mapsTo_setOf_exitTime_eq_top (ϕ := ϕ) hP hVo hInvV)).exists
  set Sp : Set P := {x | ϕ.exitTime P x = ∞}
  have : CompactSpace Sp := isCompact_iff_compactSpace.1
    ((isClosed_setOf_exitTime_eq_top hPc).preimage continuous_subtypeVal).isCompact
  -- The forward-trapped points stay in `P`, and stay forward-trapped, at nonnegative times.
  have hmem (x : Sp) {s : ℝ} (hs : 0 ≤ s) : ϕ s x ∈ P ∧ ϕ.exitTime P (ϕ s x) = ∞ :=
    ⟨exitTime_eq_top_iff.1 x.property s hs,
      isForwardInvariant_setOf_exitTime_eq_top (ϕ := ϕ) (P := P) hs x.property⟩
  -- On `S⁺` the time-`T` map `Φ` is homotopic to the identity, and it factors through `U`.
  let Φ : C(Sp, Sp) := ⟨fun x ↦ ⟨⟨ϕ T x, (hmem x hT).1⟩, (hmem x hT).2⟩,
    ((ϕ.continuous continuous_const
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _).subtype_mk _⟩
  have hΦ : (ContinuousMap.id Sp).Homotopic Φ := by
    refine ϕ.homotopic_of_eq_apply (ι := fun x : Sp ↦ (x : α))
      (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
      (continuous_subtypeVal.comp continuous_subtypeVal) continuous_const continuous_const
      (τ₀ := fun _ ↦ 0) (τ₁ := fun _ ↦ T) (fun x ↦ by simp) (fun _ ↦ rfl) fun x s hs ↦ ?_
    have hsT : 0 ≤ (1 - s) * 0 + s * T := by simpa using mul_nonneg hs.1 hT
    exact ⟨⟨⟨_, (hmem x hsT).1⟩, (hmem x hsT).2⟩, rfl⟩
  let g : C(Sp, U) := ⟨fun x ↦ ⟨(Φ x : P), hU'U (hTV x.property)⟩,
    (continuous_subtypeVal.comp Φ.continuous).subtype_mk _⟩
  -- `g` is `Φ` with its codomain restricted to `U`, so both composites send `x` to `Φ x`.
  have hfac : (ContinuousMap.subtypeVal Sp).comp Φ = (ContinuousMap.subtypeVal U).comp g :=
    ContinuousMap.ext fun _ ↦ rfl
  calc (cohomologyMap R M (ContinuousMap.subtypeVal Sp) n).hom v
      = (cohomologyMap R M Φ n).hom
          ((cohomologyMap R M (ContinuousMap.subtypeVal Sp) n).hom v) := by
        rw [← cohomologyMap_eq_of_homotopic R M hΦ n, cohomologyMap_id, ModuleCat.hom_id,
          LinearMap.id_apply]
    _ = (cohomologyMap R M g n).hom ((cohomologyMap R M (ContinuousMap.subtypeVal U) n).hom v) := by
        rw [← ConcreteCategory.comp_apply, ← cohomologyMap_comp, hfac, cohomologyMap_comp,
          ConcreteCategory.comp_apply]
    _ = 0 := by rw [hvU, _root_.map_zero]

/-- **The injectivity lemma of Conley and Zehnder.** Let `P` be a compact subset of a Hausdorff
uniform space, for instance of a metric space, on which the exit time of a flow is continuous, and
let `L` be the set of points of `P` of exit time zero. If cup product with a class
`u ∈ H^K(P, L; Λ)` is injective on `Hⁿ(P; Λ)`, then restriction from `P` to its maximal invariant
subset `{x | ∀ t, ϕ t x ∈ P}` is injective on `Hⁿ(P; Λ)`. -/
theorem injective_cohomologyMap_subtypeVal_setOf_forall_apply_mem [T2Space α] {R : Type w}
    [CommRing R] {Λ : Type v} [Ring Λ] [Algebra R Λ] (hP : IsCompact P)
    (hτ : ContinuousOn (ϕ.exitTime P) P) {L : Set P} (hL : ∀ x : P, x ∈ L ↔ ϕ.exitTime P x = 0)
    {n K : ℕ} (u : relativeCohomology R Λ L K)
    (hu : Function.Injective fun v : cohomology R P Λ n ↦
      relativeCohomologyCup R Λ L n K (n + K) rfl v u) :
    Function.Injective
      (cohomologyMap R Λ (ContinuousMap.subtypeVal {x : P | ∀ t, ϕ t x ∈ P}) n).hom :=
  (injective_iff_map_eq_zero _).2 fun v hv ↦ (injective_iff_map_eq_zero _).1
    (injective_cohomologyMap_subtypeVal_setOf_exitTime_eq_top hP.isClosed hP hτ hL u hu) v
    (cohomologyMap_subtypeVal_setOf_exitTime_eq_top_apply_eq_zero hP hv)

end Uniform

end Flow
