/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Transverse bands in cylindrical coordinates

A scalar function with a unique transverse crossing on each axial line gives
coordinates on a band of levels. The new axial coordinate is the function value.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 46.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable {E H P E' H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace P] [ChartedSpace H P]
  [TopologicalSpace M] [ChartedSpace H' M]
  {n : ℕ∞ω}

private theorem existsUnique_axial_preimage
    (Φ : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (P × ℝ) M n)
    {f : M → ℝ} {a b : ℝ} {V : Opens ℝ}
    (hslab : (univ ×ˢ Ioo a b) ⊆ Φ.source)
    (hroots : ∀ q (v : V), ∃! t, t ∈ Ioo a b ∧ f (Φ (q, t)) = v)
    (q : P) (v : V) :
    ∃! x, (x ∈ Φ '' (univ ×ˢ Ioo a b) ∧ f x = v) ∧ (Φ.symm x).1 = q := by
  obtain ⟨t, ⟨ht, hv⟩, hu⟩ := hroots q v
  have hqt : (q, t) ∈ univ ×ˢ Ioo a b := ⟨mem_univ _, ht⟩
  refine ⟨Φ (q, t), ⟨⟨mem_image_of_mem _ hqt, hv⟩, ?_⟩, ?_⟩
  · exact congrArg Prod.fst (Φ.toPartialEquiv.left_inv (hslab hqt))
  · rintro _ ⟨⟨⟨⟨p, s⟩, hps, rfl⟩, hf⟩, hp⟩
    have hpq : p = q := (congrArg Prod.fst (Φ.left_inv (hslab hps))).symm.trans hp
    subst p
    rw [hu s ⟨hps.2, hf⟩]

variable [CompleteSpace E] [BoundarylessManifold I P] [IsManifold I n P]

private theorem isLocalDiffeomorphAt_axialValue
    (Φ : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (P × ℝ) M n) {f : M → ℝ}
    {a b : ℝ} (hn : 1 ≤ n) (hslab : (univ ×ˢ Ioo a b) ⊆ Φ.source)
    (hf : ContMDiffOn J 𝓘(ℝ) n f (Φ '' (univ ×ˢ Ioo a b)))
    {x : M} (hx : x ∈ Φ '' (univ ×ˢ Ioo a b))
    (hd : ∀ q t, t ∈ Ioo a b → f (Φ (q, t)) = f x →
      deriv (fun s ↦ f (Φ (q, s))) t ≠ 0) :
    IsLocalDiffeomorphAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) n
      (fun y : P × ℝ ↦ (y.1, f (Φ y))) (Φ.symm x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hinv : Φ.symm (Φ y) = y := Φ.left_inv (hslab hy)
  have hφ : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) n (f ∘ Φ) (univ ×ˢ Ioo a b) :=
    hf.comp (Φ.contMDiffOn_toFun.mono hslab) (fun z hz ↦ mem_image_of_mem Φ hz)
  have hy' : deriv (fun s ↦ f (Φ (y.1, s))) y.2 ≠ 0 := hd _ _ hy.2 rfl
  rw [hinv]
  exact TauCeti.isLocalDiffeomorphAt_fst_prodMk hφ (isOpen_univ.prod isOpen_Ioo) hy
    BoundarylessManifold.isInteriorPoint hn
    ((differentiableAt_of_deriv_ne_zero hy').hasDerivAt.isInvertible_mfderiv hy')

/-- A unique transverse axial crossing for each specified level puts product coordinates on
the corresponding part of the slab. The inverse parametrization recovers the original
cross-section coordinate and takes its scalar value from the band parameter. -/
theorem exists_diffeomorph_levelBand
    (Φ : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (P × ℝ) M n) {f : M → ℝ}
    {a b : ℝ} (V : Opens ℝ) (hn : 1 ≤ n) (hslab : (univ ×ˢ Ioo a b) ⊆ Φ.source)
    (hf : ContMDiffOn J 𝓘(ℝ) n f (Φ '' (univ ×ˢ Ioo a b)))
    (hroots : ∀ q (v : V), ∃! t, t ∈ Ioo a b ∧ f (Φ (q, t)) = v)
    (htransverse : ∀ q t, t ∈ Ioo a b → f (Φ (q, t)) ∈ V →
      deriv (fun s ↦ f (Φ (q, s))) t ≠ 0) :
    ∃ (U : Opens M), (U : Set M) = Φ '' (univ ×ˢ Ioo a b) ∩ f ⁻¹' V ∧
      ∃ e : U ≃ₘ^n⟮J, I.prod 𝓘(ℝ)⟯ P × V,
        ∀ x, (e x).1 = (Φ.symm x).1 ∧ ((e x).2 : ℝ) = f x := by
  let S : Set (P × ℝ) := univ ×ˢ Ioo a b
  have hopen : IsOpen (Φ '' S) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo) hslab
  let U : Opens M :=
    ⟨Φ '' S ∩ f ⁻¹' V, hf.continuousOn.isOpen_inter_preimage hopen V.isOpen⟩
  let F : U → P × V := fun x ↦ ((Φ.symm x).1, ⟨f x, x.property.2⟩)
  let G : P × ℝ → P × ℝ := fun y ↦ (y.1, f (Φ y))
  have htarget (x : U) : (x : M) ∈ Φ.target :=
    Φ.toPartialEquiv.image_source_subset (Set.image_mono hslab x.property.1)
  have hF : IsLocalDiffeomorph J (I.prod 𝓘(ℝ)) n F := by
    intro x
    have hG : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) n G (Φ.symm x) :=
      Φ.isLocalDiffeomorphAt_axialValue hn hslab hf x.property.1
        (fun q t ht hvalue ↦ by
          apply htransverse q t ht
          rw [hvalue]
          exact x.property.2)
    have hcomp := ((TauCeti.isLocalDiffeomorph_subtype_val (U := U) x).comp
      (hg := Φ.symm.isLocalDiffeomorphAt _ _ _ (htarget x))).comp (hg := hG)
    have hout : IsLocalDiffeomorph (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) n
        (fun y : P × V ↦ (y.1, (y.2 : ℝ))) :=
      (Diffeomorph.refl I P n).isLocalDiffeomorph.prodMap TauCeti.isLocalDiffeomorph_subtype_val
    have heq : (G ∘ (Φ.symm ∘ Subtype.val) : U → P × ℝ) =
        (fun y : P × V ↦ (y.1, (y.2 : ℝ))) ∘ F := by
      funext z
      exact Prod.ext rfl (congrArg f (Φ.right_inv (htarget z)))
    rw [heq] at hcomp
    exact hcomp.of_comp_left (hout (F x))
      ((Topology.IsInducing.id.prodMap .subtypeVal).continuousAt_iff.mpr
        hcomp.contMDiffAt.continuousAt)
  have hBij : Bijective F := by
    rw [bijective_iff_existsUnique]
    rintro ⟨q, v⟩
    obtain ⟨x, hx, hxuniq⟩ := Φ.existsUnique_axial_preimage hslab hroots q v
    have hval : f x ∈ V := by simpa only [hx.1.2] using v.property
    refine ⟨⟨x, hx.1.1, hval⟩, Prod.ext hx.2 (Subtype.ext hx.1.2), ?_⟩
    intro y hy
    exact Subtype.ext (hxuniq y ⟨⟨y.property.1, congrArg (fun p : P × V ↦ (p.2 : ℝ)) hy⟩,
      congrArg Prod.fst hy⟩)
  refine ⟨U, rfl, hF.diffeomorphOfBijective hBij, fun x ↦ ?_⟩
  rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  exact ⟨rfl, rfl⟩

/-- Uniform axial crossing bounds give product coordinates over the entire set `V` of
specified values. Both signs of the axial derivative are allowed. -/
theorem exists_diffeomorph_levelBand_of_le_abs_deriv
    (Φ : PartialDiffeomorph (I.prod 𝓘(ℝ)) J (P × ℝ) M n) {f : M → ℝ}
    {a b x₀ m : ℝ} (V : Opens ℝ) (hn : 1 ≤ n) (hm : 0 < m)
    (hslab : (univ ×ˢ Ioo a b) ⊆ Φ.source)
    (hf : ContMDiffOn J 𝓘(ℝ) n f (Φ '' (univ ×ˢ Ioo a b)))
    (hderiv : ∀ q t, t ∈ Ioo a b → m ≤ |deriv (fun s ↦ f (Φ (q, s))) t|)
    (hcenter : ∀ q (v : V), |f (Φ (q, x₀)) - v| < m * min (x₀ - a) (b - x₀)) :
    ∃ (U : Opens M), (U : Set M) = Φ '' (univ ×ˢ Ioo a b) ∩ f ⁻¹' V ∧
      ∃ e : U ≃ₘ^n⟮J, I.prod 𝓘(ℝ)⟯ P × V,
        ∀ x, (e x).1 = (Φ.symm x).1 ∧ ((e x).2 : ℝ) = f x :=
  Φ.exists_diffeomorph_levelBand V hn hslab hf
    (fun q v ↦ TauCeti.existsUnique_level_of_le_abs_deriv hm (hderiv q) (hcenter q v))
    (fun q t ht _ ↦ abs_pos.mp (hm.trans_le (hderiv q t ht)))

end PartialDiffeomorph
