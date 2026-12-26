/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Finite differentiable spanning families

For `n ≤ ∞`, a finite-rank `C^n` real vector bundle over a compact Hausdorff
finite-dimensional `C^n` manifold
has finitely many global `C^n` sections spanning every fiber. The base may have corners.
The construction cuts off local frames and takes a finite subcover. It does not require a
metric, orientability, connectedness, a nonempty base, or positive rank.

This is the finite-dimensional perturbation space for generic differentiable sections.

Finitely many `C^n` sections `t j` of any vector bundle `W` define the `C^n` bundle map
`(x, c) ↦ ∑ j, c j • t j x` from the trivial bundle with fibre `ℝᵐ` to `W`
(`TauCeti.contMDiff_hom_sum_smulRight`). For a spanning family, it is surjective on every fibre,
and over a σ-compact base it has a `C^k` right inverse: a family spanning a finite-rank `C^k` bundle
admits `C^k` coefficient maps `d` with `∑ j, d x v j • t j x = v`
(`TauCeti.exists_contMDiff_coeff_of_span`). Over a compact base, this gives finitely many `C^k`
sections `t j` and `C^k` sections `c j` of the dual bundle with `∑ j, c j x v • t j x = v`
(`TauCeti.exists_fin_contMDiffSection_sum_smul_eq`).

## References

* M. W. Hirsch, *Differential Topology*, Chapter 2, for smooth local frames and partitions
  of unity; Chapter 3, for finite-dimensional perturbations of sections.
-/

public section

open Bundle Filter Module Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {X H M F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  {n : ℕ∞ω} [IsManifold I n M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle n F V I]

/-- For `n ≤ ∞`, a compact `C^n` real vector bundle admits a finite family of global `C^n` sections
spanning each fiber. This includes rank zero and the empty base. -/
theorem exists_fin_spanning_contMDiffSection [ENat.LEInfty n] :
    ∃ (m : ℕ) (s : Fin m → ContMDiffSection I F n V),
      ∀ x, Submodule.span ℝ (range fun i ↦ s i x) = ⊤ := by
  classical
  let b := Module.finBasis ℝ F
  let e (x : M) := trivializationAt F V x
  have hlocal (x : M) : ∃ s : Fin (finrank ℝ F) → ContMDiffSection I F n V,
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, Submodule.span ℝ (range fun i ↦ s i y) = ⊤ := by
    obtain ⟨f, hf, heq⟩ :=
      (e x).exists_contMDiff_eventuallyEq_localFrame (I := I) (n := n) b ENat.LEInfty.out
        (mem_baseSet_trivializationAt F V x)
    obtain ⟨U, hU, hUopen, hxU⟩ := eventually_nhds_iff.mp heq
    refine ⟨fun i ↦ ⟨f i, hf i⟩, U ∩ (e x).baseSet,
      hUopen.inter (e x).open_baseSet, ⟨hxU, mem_baseSet_trivializationAt F V x⟩, ?_⟩
    intro y hy
    have hfun : (fun i ↦ f i y) = (e x).basisAt b hy.2 := by
      funext i
      rw [hU y hy.1 i, (e x).localFrame_apply_of_mem_baseSet b hy.2]
    exact hfun ▸ ((e x).basisAt b hy.2).span_eq
  choose s U hU hxU hspan using hlocal
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ ↦
    mem_iUnion.mpr ⟨x, hxU x⟩
  let J := ↥t × Fin (finrank ℝ F)
  let f : J → ContMDiffSection I F n V := fun i ↦ s i.1.val i.2
  let q := Fintype.equivFin J
  refine ⟨Fintype.card J, f ∘ q.symm, fun x ↦ ?_⟩
  obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  apply top_unique
  rw [← hspan a x hx]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨q (⟨a, ha⟩, i), ?_⟩
  simp [f]

omit [FiniteDimensional ℝ X] [T2Space M] [CompactSpace M] [IsManifold I n M] in
/-- **The bundle map defined by finitely many sections.** `C^n` sections `t j` of a vector bundle
`W` define a `C^n` bundle map `(x, c) ↦ ∑ j, c j • t j x` from the trivial bundle with fibre `ℝᵐ`
to `W`. -/
theorem contMDiff_hom_sum_smulRight {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
    [∀ x, ContinuousSMul ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W] {m : ℕ}
    {t : Fin m → ∀ x, W x}
    (ht : ∀ j, ContMDiff I (I.prod 𝓘(ℝ, G)) n fun x ↦ TotalSpace.mk' G x (t j x)) :
    ContMDiff I (I.prod 𝓘(ℝ, (Fin m → ℝ) →L[ℝ] G)) n fun x ↦
      TotalSpace.mk' ((Fin m → ℝ) →L[ℝ] G) (E := fun x ↦ Trivial M (Fin m → ℝ) x →L[ℝ] W x) x
        (∑ j,
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).smulRight (t j x)) := by
  refine ContMDiff.sum_section
    (V := fun x ↦ Trivial M (Fin m → ℝ) x →L[ℝ] W x) fun j _ ↦ (contMDiff_hom_bundle_iff _).2 ?_
  have hj : ContMDiff (I.prod 𝓘(ℝ, Fin m → ℝ)) 𝓘(ℝ, ℝ) n
      fun p : TotalSpace (Fin m → ℝ) (Trivial M (Fin m → ℝ)) ↦ p.snd j :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contMDiff.comp
      Bundle.Trivial.contMDiff_snd
  exact ContMDiff.smul_totalSpace hj ((ht j).comp (contMDiff_proj _))

omit [CompactSpace M] [IsManifold I n M] [ContMDiffVectorBundle n F V I] in
/-- **Smooth coefficients for a spanning family.** If finitely many `C^k` sections `t j` span every
fibre of a finite-rank `C^k` bundle `V` over a σ-compact manifold, then there is a `C^k` bundle map
`d` from `V` to the trivial bundle with fibre `ℝᵐ` such that `∑ j, d x v j • t j x = v` for every
`v : V x`. -/
theorem exists_contMDiff_coeff_of_span [IsManifold I ∞ M] [SigmaCompactSpace M] {k : ℕ∞}
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
    [ContMDiffVectorBundle k F V I] {m : ℕ} {t : Fin m → ∀ x, V x}
    (ht : ∀ j, ContMDiff I (I.prod 𝓘(ℝ, F)) k fun x ↦ TotalSpace.mk' F x (t j x))
    (hspan : ∀ x v, ∃ a : Fin m → ℝ, ∑ j, a j • t j x = v) :
    ∃ d : ∀ x, V x →L[ℝ] Trivial M (Fin m → ℝ) x,
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] (Fin m → ℝ))) k (fun x ↦
        TotalSpace.mk' (F →L[ℝ] (Fin m → ℝ))
          (E := fun x ↦ V x →L[ℝ] Trivial M (Fin m → ℝ) x) x (d x)) ∧
      ∀ x v, ∑ j, d x v j • t j x = v := by
  have hT2 (x : M) : T2Space (V x) := FiberBundle.t2Space F V x
  have := VectorBundle.finiteDimensional ℝ F V
  obtain ⟨d, hd, hdR⟩ := ContMDiff.exists_contMDiff_clm_bundle_rightInverse
    (contMDiff_hom_sum_smulRight ht) fun x ↦ .of_surjective_of_finiteDimensional fun v ↦ by
      obtain ⟨a, ha⟩ := hspan x v
      exact ⟨a, by simpa using ha⟩
  exact ⟨d, hd, fun x v ↦ by simpa using DFunLike.congr_fun (hdR x) v⟩

omit [IsManifold I n M] [ContMDiffVectorBundle n F V I] in
/-- **Finitely many sections with coefficient functionals.** A finite-rank `C^k` real vector bundle
`V` over a compact manifold has finitely many global `C^k` sections `t j` and `C^k` sections `c j`
of its dual such that `∑ j, c j x v • t j x = v` for every `v : V x`. -/
theorem exists_fin_contMDiffSection_sum_smul_eq [IsManifold I ∞ M] {k : ℕ∞}
    [ContMDiffVectorBundle k F V I] :
    ∃ (m : ℕ) (t : Fin m → ContMDiffSection I F k V)
      (c : Fin m → ContMDiffSection I (F →L[ℝ] ℝ) k fun x ↦ V x →L[ℝ] Trivial M ℝ x),
        ∀ x v, ∑ j, (c j x v : ℝ) • t j x = v := by
  have := VectorBundle.isTopologicalAddGroup ℝ F V
  have := VectorBundle.continuousSMul ℝ F V
  have : IsManifold I (k : ℕ∞ω) M := .of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨m, t, ht⟩ := exists_fin_spanning_contMDiffSection (I := I) (n := (k : ℕ∞ω)) (F := F)
    (V := V)
  obtain ⟨d, hd, hdt⟩ := exists_contMDiff_coeff_of_span (k := k) (fun j ↦ (t j).contMDiff)
    fun x v ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).1 (ht x ▸ Submodule.mem_top)
  exact ⟨m, t, fun j ↦ ⟨fun x ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
      (d x), fun x ↦ (contMDiff_const_trivialHom
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x).clm_bundle_comp (hd x)⟩,
    hdt⟩

end TauCeti
