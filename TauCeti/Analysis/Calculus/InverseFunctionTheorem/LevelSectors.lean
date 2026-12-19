/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.Analysis.Normed.Module.Dual.Coordinates
public import TauCeti.Topology.OpenPartialHomeomorph.Rectangle
import TauCeti.Topology.ConnectedComponents

/-!
# Local sectors at regular and transverse level curves

A regular scalar level provides the first local coordinate and two open path-connected sectors.
Two transverse regular levels provide both coordinates and four sectors. In both cases,
arbitrarily small open neighborhoods have finitely many complementary connected components.

Adapted from [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
(revision `381ba51aca2ed7fbee89c3849cf635e6177b2298`): the regular and transverse
coordinate and sector constructions of `TransverseLevels`.
-/

public section


open Set
open scoped ContDiff Topology

namespace TauCeti

variable {n : WithTop ℕ∞}

/-- For transverse scalar functions of positive differentiability order,
the pair of values is a local coordinate map. -/
theorem exists_local_coordinates_of_transverse_levels
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {p v : EuclideanSpace ℝ (Fin 2)}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p)
    (hdf : fderiv ℝ f p ≠ 0)
    (hvf : fderiv ℝ f p v = 0) (hvg : fderiv ℝ g p v ≠ 0) :
    ∃ F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ),
      p ∈ F.source ∧ (∀ z, F z = (f z, g z)) ∧
      ContDiffAt ℝ n F p ∧ ContDiffAt ℝ n F.symm (f p, g p) := by
  obtain ⟨L, hL⟩ := exists_equiv_of_transverse_functionals
    (by simp [finrank_euclideanSpace]) hdf hvf hvg
  let H : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun z => (f z, g z)
  have hH : ContDiffAt ℝ n H p := hf.prodMk hg
  have hdH : HasStrictFDerivAt H (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (ℝ × ℝ)) p := by
    convert! (hf.hasStrictFDerivAt_fderiv hn).prodMk
      (hg.hasStrictFDerivAt_fderiv hn) using 1
    exact ContinuousLinearMap.ext hL
  let F := hdH.toOpenPartialHomeomorph H
  have hp : p ∈ F.source := hdH.mem_toOpenPartialHomeomorph_source
  have hF (z : EuclideanSpace ℝ (Fin 2)) : F z = (f z, g z) := by
    rw [hdH.toOpenPartialHomeomorph_coe]
  have hsymm : F.symm (f p, g p) = p := hF p ▸ F.left_inv hp
  refine ⟨F, hp, hF, hH, ?_⟩
  apply F.contDiffAt_symm (hF p ▸ F.map_source hp)
  · rw [hsymm]
    exact hdH.hasFDerivAt
  · rw [hsymm]
    exact hH

private def intervalSide (a x b : ℝ) (i : Bool) : Set ℝ :=
  if i then Ioo x b else Ioo a x

private theorem intervalSide_subset {a x b : ℝ} (hx : x ∈ Ioo a b) (i : Bool) :
    intervalSide a x b i ⊆ Ioo a b := by
  cases i <;> simp only [intervalSide, Bool.false_eq_true, ↓reduceIte]
  · exact fun _ h => ⟨h.1, h.2.trans hx.2⟩
  · exact fun _ h => ⟨hx.1.trans h.1, h.2⟩

private theorem intervalSide_open (a x b : ℝ) (i : Bool) :
    IsOpen (intervalSide a x b i) := by
  cases i <;> exact isOpen_Ioo

private theorem intervalSide_connected {a x b : ℝ} (hx : x ∈ Ioo a b) (i : Bool) :
    IsPathConnected (intervalSide a x b i) := by
  cases i
  · exact (convex_Ioo a x).isPathConnected (nonempty_Ioo.mpr hx.1)
  · exact (convex_Ioo x b).isPathConnected (nonempty_Ioo.mpr hx.2)

private theorem intervalSide_ne {a x b y : ℝ} {i : Bool}
    (hy : y ∈ intervalSide a x b i) : y ≠ x := by
  cases i
  · exact ne_of_lt hy.2
  · exact ne_of_gt hy.1

private theorem mem_intervalSide {a x b y : ℝ} (hy : y ∈ Ioo a b) (hne : y ≠ x) :
    ∃ i : Bool, y ∈ intervalSide a x b i := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨false, hy.1, h⟩
  · exact ⟨true, h, hy.2⟩

private theorem exists_sectors_of_coordinate_box
    {X I : Type*} [TopologicalSpace X] (F : OpenPartialHomeomorph X (ℝ × ℝ))
    {p : X} (hp : p ∈ F.source) {s A : Set X} (hs : s ∈ 𝓝 p) {B : Set (ℝ × ℝ)}
    (hlocal : ∀ z ∈ F.target, F.symm z ∈ A ↔ z ∈ B)
    (hsectors : ∀ a b c d : ℝ, (F p).1 ∈ Ioo a b → (F p).2 ∈ Ioo c d →
      ∃ Q : I → Set (ℝ × ℝ), (∀ i, IsOpen (Q i) ∧ IsPathConnected (Q i)) ∧
        (∀ i, Q i ⊆ Ioo a b ×ˢ Ioo c d) ∧
        ∀ z ∈ Ioo a b ×ˢ Ioo c d, z ∉ B ↔ ∃ i, z ∈ Q i) :
    ∃ (W : Set X) (U : I → Set X), IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      (∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) ∧ (⋃ i, U i) = W \ A := by
  obtain ⟨a, b, c, d, hab, hcd, hbox, hsbox⟩ :=
    F.exists_Ioo_prod_Ioo_subset_target_image_subset hp hs
  obtain ⟨Q, hQ, hsub, hcover⟩ := hsectors a b c d hab hcd
  refine ⟨F.symm '' (Ioo a b ×ˢ Ioo c d), fun i => F.symm '' Q i,
    F.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hbox,
    ⟨F p, ⟨hab, hcd⟩, F.left_inv hp⟩, hsbox, ?_, ?_⟩
  · intro i
    have hi := (hsub i).trans hbox
    exact ⟨F.symm.isOpen_image_of_subset_source (hQ i).1 hi,
      (hQ i).2.image' (F.symm.continuousOn.mono hi)⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩
      exact ⟨⟨z, hsub i hz, rfl⟩, fun h =>
        ((hcover z (hsub i hz)).mpr ⟨i, hz⟩) ((hlocal z (hbox (hsub i hz))).mp h)⟩
    · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
      obtain ⟨i, hi⟩ := (hcover z hz).mp fun h => hnot ((hlocal z (hbox hz)).mpr h)
      exact mem_iUnion.mpr ⟨i, z, hi, rfl⟩

private theorem finite_connectedComponents_of_sectors {X I : Type*} [TopologicalSpace X]
    [Finite I] {p : X} {s A : Set X}
    (h : ∃ (W : Set X) (U : I → Set X), IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      (∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) ∧ (⋃ i, U i) = W \ A) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧ Finite (ConnectedComponents (W \ A : Set X)) := by
  obtain ⟨W, U, hopen, hp, hsub, hU, hcover⟩ := h
  exact ⟨W, hopen, hp, hsub, finite_connectedComponents_of_finite_preconnected_cover_set U
    (fun i => (hU i).2.isConnected.isPreconnected) hcover⟩

/-- Near a transverse crossing, the complement of both level curves is the
union of four open path-connected sectors, inside any prescribed neighborhood. -/
theorem exists_four_sectors_of_transverse_levels
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {p v : EuclideanSpace ℝ (Fin 2)}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p)
    (hdf : fderiv ℝ f p ≠ 0)
    (hvf : fderiv ℝ f p v = 0) (hvg : fderiv ℝ g p v ≠ 0)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : s ∈ 𝓝 p) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 2)))
      (U : Bool × Bool → Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      (∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) ∧
      (⋃ i, U i) = W \ ({z | f z = f p} ∪ {z | g z = g p}) := by
  obtain ⟨F, hp, hF, _, _⟩ :=
    exists_local_coordinates_of_transverse_levels hn hf hg hdf hvf hvg
  apply exists_sectors_of_coordinate_box F hp hs
    (B := {z : ℝ × ℝ | z.1 = f p ∨ z.2 = g p})
  · intro z hz
    have h := F.right_inv hz
    rw [hF] at h
    obtain ⟨hfz, hgz⟩ := Prod.mk.inj h
    simp only [mem_union, mem_ofPred_eq, hfz, hgz]
  · intro a b c d hab hcd
    rw [hF] at hab hcd
    refine ⟨fun i => intervalSide a (f p) b i.1 ×ˢ intervalSide c (g p) d i.2,
      fun i => ⟨(intervalSide_open a (f p) b i.1).prod (intervalSide_open c (g p) d i.2),
        (intervalSide_connected hab i.1).prod (intervalSide_connected hcd i.2)⟩,
      fun i => prod_mono (intervalSide_subset hab i.1) (intervalSide_subset hcd i.2), ?_⟩
    intro z hz
    simp only [mem_ofPred_eq, not_or]
    constructor
    · rintro ⟨hfz, hgz⟩
      obtain ⟨i, hi⟩ := mem_intervalSide hz.1 hfz
      obtain ⟨j, hj⟩ := mem_intervalSide hz.2 hgz
      exact ⟨(i, j), hi, hj⟩
    · rintro ⟨i, hi⟩
      exact ⟨intervalSide_ne hi.1, intervalSide_ne hi.2⟩

/-- Transverse differentiable level curves have locally finitely many complementary
components, with no assumed coordinate map. -/
theorem exists_finite_connectedComponents_sdiff_of_transverse_levels
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {p v : EuclideanSpace ℝ (Fin 2)}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f p) (hg : ContDiffAt ℝ n g p)
    (hdf : fderiv ℝ f p ≠ 0)
    (hvf : fderiv ℝ f p v = 0) (hvg : fderiv ℝ g p v ≠ 0)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : s ∈ 𝓝 p) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      Finite (ConnectedComponents
        (W \ ({z | f z = f p} ∪ {z | g z = g p}) : Set (EuclideanSpace ℝ (Fin 2)))) := by
  exact finite_connectedComponents_of_sectors
    (exists_four_sectors_of_transverse_levels hn hf hg hdf hvf hvg hs)

/-- A regular scalar function of positive differentiability order is the first coordinate of
a local coordinate map of the same order on the plane. -/
theorem exists_local_coordinates_of_regular_level
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f p) (hdf : fderiv ℝ f p ≠ 0) :
    ∃ F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ),
      p ∈ F.source ∧ (∀ z, (F z).1 = f z) ∧
      ContDiffAt ℝ n F p ∧ ContDiffAt ℝ n F.symm (F p) := by
  have hlin : (fderiv ℝ f p).toLinearMap ≠ 0 := by
    intro h
    apply hdf
    ext x
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ => L x) h
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hlin
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (fderiv ℝ f p).toLinearMap) := by
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hdim
    omega
  have : Nontrivial (LinearMap.ker (fderiv ℝ f p).toLinearMap) :=
    Module.finrank_pos_iff.mp hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.ker (fderiv ℝ f p).toLinearMap)
  have hvne : (v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h => hv (Subtype.ext h)
  let g : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (v : EuclideanSpace ℝ (Fin 2))
  have hvg : fderiv ℝ g p v ≠ 0 := by
    rw [g.fderiv]
    exact inner_self_ne_zero.mpr hvne
  obtain ⟨F, hp, hF, hcont, hinv⟩ :=
    exists_local_coordinates_of_transverse_levels hn hf g.contDiff.contDiffAt
      hdf v.property hvg
  refine ⟨F, hp, fun z => congrArg Prod.fst (hF z), hcont, ?_⟩
  simpa only [hF] using hinv

/-- A regular scalar level curve has arbitrarily small neighborhoods with two
open path-connected complementary sectors. -/
theorem exists_two_sectors_of_regular_level
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f p) (hdf : fderiv ℝ f p ≠ 0)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : s ∈ 𝓝 p) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin 2)))
      (U : Bool → Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      (∀ i, IsOpen (U i) ∧ IsPathConnected (U i)) ∧
      (⋃ i, U i) = W \ {z | f z = f p} := by
  obtain ⟨F, hp, hF, _, _⟩ := exists_local_coordinates_of_regular_level hn hf hdf
  apply exists_sectors_of_coordinate_box F hp hs (B := {z : ℝ × ℝ | z.1 = f p})
  · intro z hz
    simp only [mem_ofPred_eq, ← hF, F.right_inv hz]
  · intro a b c d hab hcd
    rw [hF] at hab
    refine ⟨fun i => intervalSide a (f p) b i ×ˢ Ioo c d,
      fun i => ⟨(intervalSide_open a (f p) b i).prod isOpen_Ioo,
        (intervalSide_connected hab i).prod
          ((convex_Ioo c d).isPathConnected ⟨(F p).2, hcd⟩)⟩,
      fun i => prod_mono (intervalSide_subset hab i) (Subset.refl _), ?_⟩
    intro z hz
    simp only [mem_ofPred_eq]
    constructor
    · intro hne
      obtain ⟨i, hi⟩ := mem_intervalSide hz.1 hne
      exact ⟨i, hi, hz.2⟩
    · rintro ⟨i, hi⟩
      exact intervalSide_ne hi.1

/-- A regular differentiable scalar level has locally finitely many complementary
components. -/
theorem exists_finite_connectedComponents_sdiff_of_regular_level
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hn : n ≠ 0) (hf : ContDiffAt ℝ n f p) (hdf : fderiv ℝ f p ≠ 0)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : s ∈ 𝓝 p) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen W ∧ p ∈ W ∧ W ⊆ s ∧
      Finite (ConnectedComponents
        (W \ {z | f z = f p} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  exact finite_connectedComponents_of_sectors (exists_two_sectors_of_regular_level hn hf hdf hs)

end TauCeti
