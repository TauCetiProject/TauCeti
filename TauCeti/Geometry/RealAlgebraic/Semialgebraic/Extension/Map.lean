/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Extension.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

/-!
# Extension of semialgebraic maps

Let `f : R →+* S` be a homomorphism of ordered real closed fields. The extension along `f` of the
graph of a semialgebraic map `φ` on a set `s ⊆ R ^ σ`, with values in `R ^ τ`, is again a graph:
that of a semialgebraic map on the extension of `s`. This file defines the extended map
`RingHom.semialgebraicMapExtension` by its graph and proves its basic properties. As for
semialgebraic functions, graphs are subsets of the coordinate space indexed by `σ ⊕ τ`.

The extended map is defined on all of `S ^ σ`, with the value `0` at points over which the
extended graph is empty. Only its values on the extension of `s` are of interest, and the
identities between extended maps below are stated there.

## Main definitions

* `RingHom.semialgebraicMapExtension`: the extension of a map on a set.

## Main results

* `RingHom.sumElim_semialgebraicMapExtension_mem`, `RingHom.semialgebraicMapExtension_eq_zero`:
  the values of the extended map where the extended graph is not empty and where it is empty;
  `RingHom.semialgebraicMapExtension_eq_zero_of_not_isSemialgebraic`: it is `0` if the graph is
  not semialgebraic. `RingHom.semialgebraicMapExtension_zero`: the extension of `0` is `0`.
* `RingHom.semialgebraicExtension_preimage_graphOn`: **the extension of the graph of a
  semialgebraic map is the graph of the extended map**, on the extension of the domain;
  `RingHom.sumElim_mem_semialgebraicExtension_preimage_graphOn_iff` is the form for points, and
  `RingHom.semialgebraicMapExtension_eq_of_mem` one direction over any ordered field `S`.
* `RingHom.isSemialgebraicOn_semialgebraicMapExtension`: the extended map is semialgebraic.
* `RingHom.eqOn_semialgebraicMapExtension`: a map whose graph is the extended graph agrees with
  the extended map.
* `RingHom.semialgebraicMapExtension_comp_apply`: the extended map extends the original one.
* `RingHom.semialgebraicMapExtension_congr`, `RingHom.semialgebraicMapExtension_eqOn_of_subset`:
  dependence on the map and on the domain.
* `RingHom.semialgebraicExtension_image`, `RingHom.mapsTo_semialgebraicMapExtension_iff`,
  `RingHom.injOn_semialgebraicMapExtension_iff`: images, targets and injectivity.
* `RingHom.semialgebraicMapExtension_comp_eqOn`,
  `RingHom.semialgebraicMapExtension_ringHom_comp`,
  `RingHom.semialgebraicMapExtension_eval_eqOn`: composites of maps, composites of homomorphisms,
  and polynomial maps.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998,
  Proposition 5.3.1, p. 100.
* S. Basu, R. Pollack and M.-F. Roy, *Algorithms in Real Algebraic Geometry*, second edition,
  Springer, 2006, Propositions 2.89–2.90, p. 73.
-/

public section

namespace RingHom

open TauCeti MvPolynomial Set

universe u v

variable {σ τ υ : Type*} {R : Type u} {S : Type v}

section CommRing

variable [CommRing R] [LinearOrder R] [CommRing S] [LinearOrder S] (f : R →+* S)
  {φ ψ : (σ → R) → (τ → R)} {s : Set (σ → R)}

open Classical in
/-- The extension along `f : R →+* S` of a map `φ` on `s ⊆ R ^ σ` with values in `R ^ τ`: it takes
`y` to a point `z` for which `(y, z)` lies in the extension of the graph of `φ` over `s`, and to
`0` if there is none. -/
noncomputable def semialgebraicMapExtension (φ : (σ → R) → (τ → R)) (s : Set (σ → R)) :
    (σ → S) → (τ → S) := fun y ↦
  if h : ∃ z, Sum.elim y z ∈
    f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ)
  then h.choose else 0

/-- Over a point `y` over which the extended graph is not empty, the extended map takes a value in
the extended graph. -/
theorem sumElim_semialgebraicMapExtension_mem {y : σ → S}
    (h : ∃ z, Sum.elim y z ∈
      f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ)) :
    Sum.elim y (f.semialgebraicMapExtension φ s y) ∈
      f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ) := by
  rw [semialgebraicMapExtension, dite_eq_left h]
  exact h.choose_spec

/-- Over a point `y` over which the extended graph is empty, the extended map is `0`. -/
theorem semialgebraicMapExtension_eq_zero {y : σ → S}
    (h : ∀ z, Sum.elim y z ∉
      f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ)) :
    f.semialgebraicMapExtension φ s y = 0 := by
  rw [semialgebraicMapExtension, dite_eq_right (not_exists.mpr h)]

/-- A map on `s` whose graph is not semialgebraic has extended map `0`. -/
theorem semialgebraicMapExtension_eq_zero_of_not_isSemialgebraic
    (h : ¬ IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ)) :
    f.semialgebraicMapExtension φ s = 0 :=
  funext fun _ ↦ f.semialgebraicMapExtension_eq_zero fun _ ↦ by
    rw [f.semialgebraicExtension_eq_empty_of_not_isSemialgebraic h]
    exact notMem_empty _

/-- The extended map depends only on the extended graph, even for maps over different rings. -/
private theorem semialgebraicMapExtension_eq_of_semialgebraicExtension_eq {R' : Type*}
    [CommRing R'] [LinearOrder R'] (f' : R' →+* S) {φ' : (σ → R') → (τ → R')}
    {s' : Set (σ → R')}
    (h : f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ) =
      f'.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R' ⁻¹' s'.graphOn φ')) :
    f.semialgebraicMapExtension φ s = f'.semialgebraicMapExtension φ' s' := by
  unfold semialgebraicMapExtension
  rw [h]

/-- **Uniqueness of the extended map.** If the extension of the graph of `φ` over `s` is the graph
of a map `g` over a set `t`, then the extended map agrees with `g` on `t`. -/
theorem eqOn_semialgebraicMapExtension {g : (σ → S) → (τ → S)} {t : Set (σ → S)}
    (h : f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ) =
      Equiv.sumArrowEquivProdArrow σ τ S ⁻¹' t.graphOn g) :
    t.EqOn (f.semialgebraicMapExtension φ s) g := by
  intro y hy
  have := f.sumElim_semialgebraicMapExtension_mem (φ := φ) (s := s) (y := y)
    ⟨g y, h ▸ sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn.mpr ⟨hy, rfl⟩⟩
  rw [h, sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn] at this
  exact this.2.symm

/-- The extension of a map on `s` depends only on its values on `s`. -/
theorem semialgebraicMapExtension_congr (h : s.EqOn φ ψ) :
    f.semialgebraicMapExtension φ s = f.semialgebraicMapExtension ψ s :=
  f.semialgebraicMapExtension_eq_of_semialgebraicExtension_eq f (by rw [graphOn_inj.mpr h])

end CommRing

/-- The graph of a composite, as a projection of the set of all `(x, v, w)` with `(x, w)` in the
first graph and `(w, v)` in the second. -/
private theorem preimage_graphOn_comp_eq {K : Type*} {φ : (σ → K) → (τ → K)}
    {ψ : (τ → K) → (υ → K)} {s : Set (σ → K)} {t : Set (τ → K)} (h : MapsTo φ s t) :
    Equiv.sumArrowEquivProdArrow σ υ K ⁻¹' s.graphOn (ψ ∘ φ) =
      {z | ∃ w : τ → K, Sum.elim z w ∈
        (fun z : (σ ⊕ υ) ⊕ τ → K ↦ z ∘ Sum.map Sum.inl _root_.id) ⁻¹'
            (Equiv.sumArrowEquivProdArrow σ τ K ⁻¹' s.graphOn φ) ∩
          (fun z : (σ ⊕ υ) ⊕ τ → K ↦ z ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) ⁻¹'
            (Equiv.sumArrowEquivProdArrow τ υ K ⁻¹' t.graphOn ψ)} := by
  ext z
  obtain ⟨x, v, rfl⟩ : ∃ x v, Sum.elim x v = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
  have h₁ (w : τ → K) :
      Sum.elim (Sum.elim x v) w ∘ Sum.map Sum.inl _root_.id = Sum.elim x w := by
    rw [Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]
  have h₂ (w : τ → K) :
      Sum.elim (Sum.elim x v) w ∘ Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) = Sum.elim w v := by
    rw [Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Sum.elim_comp_inr]
  rw [sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn, mem_ofPred_eq]
  simp_rw [mem_inter_iff]
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨φ x, ?_, ?_⟩
    · rw [mem_preimage, h₁, sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn]
      exact ⟨hx, rfl⟩
    · rw [mem_preimage, h₂, sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn]
      exact ⟨h hx, rfl⟩
  · rintro ⟨w, hw, hv⟩
    rw [mem_preimage, h₁, sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn] at hw
    rw [mem_preimage, h₂, sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn] at hv
    obtain ⟨hx, rfl⟩ := hw
    exact ⟨hx, hv.2⟩

/-- The image of a set, as a projection of the graph. -/
private theorem image_eq_setOf_exists_sumElim {K : Type*} (φ : (σ → K) → (τ → K))
    (s : Set (σ → K)) :
    φ '' s = {y | ∃ x : σ → K, Sum.elim y x ∈ (fun z : τ ⊕ σ → K ↦ z ∘ Sum.swap) ⁻¹'
      (Equiv.sumArrowEquivProdArrow σ τ K ⁻¹' s.graphOn φ)} := by
  ext y
  rw [mem_image, mem_ofPred_eq]
  refine exists_congr fun x ↦ ?_
  rw [mem_preimage, Sum.elim_swap, sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn]

section OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Field S] [LinearOrder S] [IsStrictOrderedRing S] (f : R →+* S)
  {φ : (σ → R) → (τ → R)} {s : Set (σ → R)}

/-- If a point `(y, z)` lies in the extended graph, then the extended map takes `y` to `z`. -/
theorem semialgebraicMapExtension_eq_of_mem {y : σ → S} {z : τ → S}
    (h : Sum.elim y z ∈
      f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ)) :
    f.semialgebraicMapExtension φ s y = z := by
  refine f.eq_of_sumElim_mem_semialgebraicExtension (fun x y y' h h' ↦ ?_)
    (f.sumElim_semialgebraicMapExtension_mem ⟨z, h⟩) h
  rw [sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn] at h h'
  exact h.2.symm.trans h'.2

/-- The extended map extends the original one: at the image under `f` of a point `x` of `s` it
takes the image of the value `φ x`. -/
theorem semialgebraicMapExtension_comp_apply (hφ : IsSemialgebraicOn φ s) {x : σ → R}
    (hx : x ∈ s) : f.semialgebraicMapExtension φ s (f ∘ x) = f ∘ φ x := by
  refine f.semialgebraicMapExtension_eq_of_mem ?_
  rw [← Sum.comp_elim, f.comp_mem_semialgebraicExtension_iff hφ.graph]
  exact sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn.mpr ⟨hx, rfl⟩

/-- The extension of the map `0` on any set is the map `0`. -/
@[simp]
theorem semialgebraicMapExtension_zero (s : Set (σ → R)) :
    f.semialgebraicMapExtension (0 : (σ → R) → (τ → R)) s = 0 := by
  ext y j
  by_cases h : ∃ z, Sum.elim y z ∈
      f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn 0)
  · -- The graph satisfies the equation `z j = 0`, and so does its extension.
    let p : Unit → MvPolynomial (σ ⊕ τ) R := fun _ ↦ X (Sum.inr j)
    let Φ : (Unit → SignType) → Prop := fun ε ↦ ε () = 0
    have hsub : Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn 0 ⊆
        {z | Φ fun i ↦ SignType.sign (eval z (p i))} := by
      intro z hz
      rw [mem_preimage_sumArrowEquivProdArrow_graphOn] at hz
      simpa [Φ, p] using (congrFun hz.2 j).symm
    have := f.semialgebraicExtension_mono (isSemialgebraic_setOf_sign_eval p Φ) hsub
      (f.sumElim_semialgebraicMapExtension_mem h)
    rw [f.semialgebraicExtension_setOf_sign_eval p Φ] at this
    simpa [Φ, p] using this
  · simp [f.semialgebraicMapExtension_eq_zero (not_exists.mp h)]

/-- The extension of a semialgebraic map to a smaller set agrees with its extension there. -/
theorem semialgebraicMapExtension_eqOn_of_subset (hφ : IsSemialgebraicOn φ s)
    {t : Set (σ → R)} (h : t ⊆ s) :
    (f.semialgebraicExtension t).EqOn (f.semialgebraicMapExtension φ t)
      (f.semialgebraicMapExtension φ s) := by
  intro y hy
  have ht := f.isSemialgebraic_of_mem_semialgebraicExtension hy
  have hmem (z : τ → S) : Sum.elim y z ∈
        f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' t.graphOn φ) ↔
      Sum.elim y z ∈
        f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ) := by
    rw [preimage_sumArrowEquivProdArrow_graphOn_eq_inter h,
      f.semialgebraicExtension_inter hφ.graph (ht.preimage_comp _),
      f.semialgebraicExtension_preimage_comp _ ht, mem_inter_iff, mem_preimage, Sum.elim_comp_inl,
      and_iff_left hy]
  by_cases hz : ∃ z, Sum.elim y z ∈
      f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ)
  · obtain ⟨z, hz⟩ := hz
    rw [f.semialgebraicMapExtension_eq_of_mem hz,
      f.semialgebraicMapExtension_eq_of_mem ((hmem z).mpr hz)]
  · rw [not_exists] at hz
    rw [f.semialgebraicMapExtension_eq_zero hz,
      f.semialgebraicMapExtension_eq_zero fun z ↦ (hmem z).not.mpr (hz z)]

/-- The extension of a polynomial map with finitely many output coordinates is, on the extension of
its domain, the polynomial map with mapped coefficients. -/
theorem semialgebraicMapExtension_eval_eqOn [_root_.Finite τ] (p : τ → MvPolynomial σ R)
    (s : Set (σ → R)) :
    (f.semialgebraicExtension s).EqOn
      (f.semialgebraicMapExtension (fun x i ↦ eval x (p i)) s)
      (fun y i ↦ eval y ((p i).map f)) := by
  intro y hy
  have hs := f.isSemialgebraic_of_mem_semialgebraicExtension hy
  -- The graph over `s` is cut out by the equations `p i = z i`.
  let q : τ → MvPolynomial (σ ⊕ τ) R := fun i ↦ rename Sum.inl (p i) - X (Sum.inr i)
  let Φ : (τ → SignType) → Prop := fun ε ↦ ∀ i, ε i = 0
  have hG : Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn (fun x i ↦ eval x (p i)) =
      (fun z ↦ z ∘ Sum.inl) ⁻¹' s ∩ {z | Φ fun i ↦ SignType.sign (eval z (q i))} := by
    ext z
    rw [mem_preimage_sumArrowEquivProdArrow_graphOn]
    simp [Φ, q, eval_rename, sub_eq_zero, funext_iff]
  refine f.semialgebraicMapExtension_eq_of_mem ?_
  rw [hG, f.semialgebraicExtension_inter (hs.preimage_comp _)
    (isSemialgebraic_setOf_sign_eval q Φ), f.semialgebraicExtension_preimage_comp _ hs,
    f.semialgebraicExtension_setOf_sign_eval q Φ]
  refine ⟨by rwa [mem_preimage, Sum.elim_comp_inl], ?_⟩
  simp [Φ, q, map_rename, eval_rename]

end OrderedField

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
  [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S] (f : R →+* S)
  {φ : (σ → R) → (τ → R)} {s : Set (σ → R)}

/-- The statement of `semialgebraicExtension_preimage_graphOn` for a map with semialgebraic graph,
without the hypothesis that its domain is semialgebraic. -/
private theorem semialgebraicExtension_preimage_graphOn_of_graph
    (hG : IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ)) :
    f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ) =
      Equiv.sumArrowEquivProdArrow σ τ S ⁻¹'
        (f.semialgebraicExtension s).graphOn (f.semialgebraicMapExtension φ s) := by
  -- The set `s` is the projection of the graph, so the extension of `s` is that of the extension.
  have hs : s = {x | ∃ y : τ → R, Sum.elim x y ∈
      Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ} := by
    ext x
    simp only [mem_ofPred_eq, sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn,
      exists_and_left, exists_eq', and_true]
  have hS (x : σ → S) : x ∈ f.semialgebraicExtension s ↔ ∃ y : τ → S, Sum.elim x y ∈
      f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ) := by
    conv_lhs => rw [hs, f.semialgebraicExtension_setOf_exists_sumElim hG, mem_ofPred_eq]
  ext z
  obtain ⟨x, y, rfl⟩ : ∃ x y, Sum.elim x y = z := ⟨_, _, Sum.elim_comp_inl_inr z⟩
  rw [sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn]
  exact ⟨fun h ↦ ⟨(hS x).mpr ⟨y, h⟩, f.semialgebraicMapExtension_eq_of_mem h⟩,
    fun ⟨hx, h⟩ ↦ h ▸ f.sumElim_semialgebraicMapExtension_mem ((hS x).mp hx)⟩

/-- **Extension of semialgebraic maps** (Bochnak–Coste–Roy, Proposition 5.3.1). Along a
homomorphism of ordered real closed fields, the extension of the graph of a semialgebraic map `φ`
on `s` is the graph of the extended map on the extension of `s`. -/
theorem semialgebraicExtension_preimage_graphOn (hφ : IsSemialgebraicOn φ s) :
    f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ) =
      Equiv.sumArrowEquivProdArrow σ τ S ⁻¹'
        (f.semialgebraicExtension s).graphOn (f.semialgebraicMapExtension φ s) :=
  f.semialgebraicExtension_preimage_graphOn_of_graph hφ.graph

/-- The extension of a semialgebraic map is semialgebraic on the extension of its domain. -/
theorem isSemialgebraicOn_semialgebraicMapExtension (hφ : IsSemialgebraicOn φ s) :
    IsSemialgebraicOn (f.semialgebraicMapExtension φ s) (f.semialgebraicExtension s) := by
  refine isSemialgebraicOn_def.mpr ⟨f.isSemialgebraic_semialgebraicExtension s, ?_⟩
  rw [← f.semialgebraicExtension_preimage_graphOn hφ]
  exact f.isSemialgebraic_semialgebraicExtension _

/-- A point `(y, z)` lies in the extended graph if and only if `y` lies in the extended domain and
the extended map takes `y` to `z`. -/
theorem sumElim_mem_semialgebraicExtension_preimage_graphOn_iff (hφ : IsSemialgebraicOn φ s)
    {y : σ → S} {z : τ → S} :
    Sum.elim y z ∈
        f.semialgebraicExtension (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ) ↔
      y ∈ f.semialgebraicExtension s ∧ f.semialgebraicMapExtension φ s y = z := by
  rw [f.semialgebraicExtension_preimage_graphOn hφ,
    sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn]

/-- The extension of the image of `s` under a semialgebraic map is the image of the extension
of `s` under the extended map. -/
theorem semialgebraicExtension_image (hφ : IsSemialgebraicOn φ s) :
    f.semialgebraicExtension (φ '' s) =
      f.semialgebraicMapExtension φ s '' f.semialgebraicExtension s := by
  rw [image_eq_setOf_exists_sumElim, image_eq_setOf_exists_sumElim,
    f.semialgebraicExtension_setOf_exists_sumElim (hφ.graph.preimage_comp _),
    f.semialgebraicExtension_preimage_comp _ hφ.graph,
    f.semialgebraicExtension_preimage_graphOn hφ]

/-- A semialgebraic map takes `s` into a semialgebraic set `t` if and only if the extended map
takes the extension of `s` into the extension of `t`. -/
theorem mapsTo_semialgebraicMapExtension_iff (hφ : IsSemialgebraicOn φ s) {t : Set (τ → R)}
    (ht : IsSemialgebraic t) :
    MapsTo (f.semialgebraicMapExtension φ s) (f.semialgebraicExtension s)
      (f.semialgebraicExtension t) ↔ MapsTo φ s t := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have := h ((f.comp_mem_semialgebraicExtension_iff hφ.isSemialgebraic).mpr hx)
    rwa [f.semialgebraicMapExtension_comp_apply hφ hx,
      f.comp_mem_semialgebraicExtension_iff ht] at this
  · rw [mapsTo_iff_image_subset] at h ⊢
    rw [← f.semialgebraicExtension_image hφ]
    exact f.semialgebraicExtension_mono ht h

/-- A semialgebraic map is injective on `s` if and only if the extended map is injective on the
extension of `s`. -/
theorem injOn_semialgebraicMapExtension_iff (hφ : IsSemialgebraicOn φ s) :
    InjOn (f.semialgebraicMapExtension φ s) (f.semialgebraicExtension s) ↔ InjOn φ s := by
  refine ⟨fun h x hx x' hx' he ↦ ?_, fun h y hy y' hy' he ↦ ?_⟩
  · have hmem {x} (hx : x ∈ s) : f ∘ x ∈ f.semialgebraicExtension s :=
      (f.comp_mem_semialgebraicExtension_iff hφ.isSemialgebraic).mpr hx
    refine f.injective.comp_left (h (hmem hx) (hmem hx') ?_)
    rw [f.semialgebraicMapExtension_comp_apply hφ hx,
      f.semialgebraicMapExtension_comp_apply hφ hx', he]
  · -- The inverse relation of the graph relates every value to at most one point of `s`.
    have hswap {y} (hy : y ∈ f.semialgebraicExtension s) :
        Sum.elim (f.semialgebraicMapExtension φ s y) y ∈ f.semialgebraicExtension
          ((fun z ↦ z ∘ Sum.swap) ⁻¹'
            (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ)) := by
      rw [f.semialgebraicExtension_preimage_comp _ hφ.graph, mem_preimage, Sum.elim_swap,
        f.sumElim_mem_semialgebraicExtension_preimage_graphOn_iff hφ]
      exact ⟨hy, rfl⟩
    refine f.eq_of_sumElim_mem_semialgebraicExtension (fun v x x' hx hx' ↦ ?_)
      (hswap hy) (he ▸ hswap hy')
    rw [mem_preimage, Sum.elim_swap, sumElim_mem_preimage_sumArrowEquivProdArrow_graphOn]
      at hx hx'
    exact h hx.1 hx'.1 (hx.2.trans hx'.2.symm)

/-- Extension commutes with composition of semialgebraic maps: on the extension of `s`, the
extension of `ψ ∘ φ` is the composite of the extensions. -/
theorem semialgebraicMapExtension_comp_eqOn {ψ : (τ → R) → (υ → R)} {t : Set (τ → R)}
    (hψ : IsSemialgebraicOn ψ t) (hφ : IsSemialgebraicOn φ s) (h : MapsTo φ s t) :
    (f.semialgebraicExtension s).EqOn (f.semialgebraicMapExtension (ψ ∘ φ) s)
      (f.semialgebraicMapExtension ψ t ∘ f.semialgebraicMapExtension φ s) := by
  have h' := (f.mapsTo_semialgebraicMapExtension_iff hφ hψ.isSemialgebraic).mpr h
  refine f.eqOn_semialgebraicMapExtension ?_
  rw [preimage_graphOn_comp_eq h, preimage_graphOn_comp_eq h',
    f.semialgebraicExtension_setOf_exists_sumElim
      ((hφ.graph.preimage_comp _).inter (hψ.graph.preimage_comp _)),
    f.semialgebraicExtension_inter (hφ.graph.preimage_comp _) (hψ.graph.preimage_comp _),
    f.semialgebraicExtension_preimage_comp _ hφ.graph,
    f.semialgebraicExtension_preimage_comp _ hψ.graph,
    f.semialgebraicExtension_preimage_graphOn hφ, f.semialgebraicExtension_preimage_graphOn hψ]

/-- Extension of a map along a composite of homomorphisms is the extension along the second of the
extension along the first. This holds for every map: if its graph is not semialgebraic, both
sides are `0`. -/
theorem semialgebraicMapExtension_ringHom_comp {T : Type*} [Field T] [LinearOrder T]
    [IsStrictOrderedRing T] (g : S →+* T) (φ : (σ → R) → (τ → R)) (s : Set (σ → R)) :
    (g.comp f).semialgebraicMapExtension φ s =
      g.semialgebraicMapExtension (f.semialgebraicMapExtension φ s)
        (f.semialgebraicExtension s) := by
  by_cases hG : IsSemialgebraic (Equiv.sumArrowEquivProdArrow σ τ R ⁻¹' s.graphOn φ)
  · refine (g.comp f).semialgebraicMapExtension_eq_of_semialgebraicExtension_eq g ?_
    rw [f.semialgebraicExtension_comp, f.semialgebraicExtension_preimage_graphOn_of_graph hG]
  rw [(g.comp f).semialgebraicMapExtension_eq_zero_of_not_isSemialgebraic hG,
    f.semialgebraicMapExtension_eq_zero_of_not_isSemialgebraic hG,
    g.semialgebraicMapExtension_zero]

end RingHom
