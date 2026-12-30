/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Continuity
public import TauCeti.Geometry.Manifold.VectorBundle.IsometricAction
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Localization
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Geometry.Diffeomorphism.Action
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.HaarAverage
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.VectorBundle.Dual

/-!
# Conjugation and averaging over a compact group are continuous on pseudodifferential operators

Let `M` be a `σ`-compact manifold of positive dimension, `E` and `F` smooth complex vector bundles
of finite rank over `M`, and let a compact Lie group `G` act smoothly on `M`, `E` and `F`. Give the
classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m` the topology in which the symbols
of all matrix entries in all charts converge in every coefficient and remainder seminorm. This file
proves that the conjugate `g ∘ P ∘ g⁻¹` depends continuously on the pair `(g, P)`, that every
continuous seminorm of it is bounded, uniformly over `g ∈ G`, by a continuous seminorm of `P`, and
that averaging the conjugates over a finite measure on `G` is a continuous linear map.

## Main results

The first three results are for actions given by diffeomorphisms `ρ g` of `M` and fibre maps, as in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HaarAverage.Continuity`. All results are
in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `exists_continuousLinearMap_forall_apply_eq`: conjugation by `g` is a continuous linear map `T g`,
  and `(g, P) ↦ T g P` is continuous;
* `exists_continuous_seminorm_forall_le_of_forall_apply_eq`: for every continuous seminorm `p` there
  is a continuous seminorm `q` with `p (g ∘ P ∘ g⁻¹) ≤ q P` for all `g` and `P`;
* `exists_continuousLinearMap_forall_apply_eq_integral`: averaging the conjugates over a finite
  measure on `G` is a continuous linear map.

The others are for smooth isometric actions on `E` and `F` (`TauCeti.IsometricBundleAction`).

* `exists_continuousLinearMap_of_isContMDiff` and
  `exists_continuous_seminorm_forall_le_of_isContMDiff`: joint continuity of conjugation, and the
  uniform seminorm bounds;
* `exists_continuousLinearMap_haarAverage_of_isContMDiff`: averaging over a left-invariant
  probability measure is a continuous linear projection onto the equivariant operators.

## The argument

For fixed `P` the conjugate depends continuously on `g`
(`TauCeti.exists_continuousMap_sectionClassicalPseudodifferentialOperators_forall_apply_eq`). To
vary `P`, the statement is localized over compact subsets of `M`. There `P` can be replaced by
`S (L P)`, where `L` is a continuous linear map to a finite power `A` of the Fréchet space of
classical symbols and `S` is one from `A` to the operators
(`TauCeti.sectionClassicalPseudodifferentialOperators.exists_forall_apply_eq_smul_comp_smul`); the
compact subsets can be taken invariant because `G` is compact. By the closed graph theorem
`a ↦ g ∘ S a ∘ g⁻¹` is continuous on `A` for every `g`, and by the Banach–Steinhaus theorem it is
continuous jointly in `g` and `a`. The seminorm bounds follow by taking the supremum over the
compact group, and continuity of the average follows from the closed graph theorem on `A` in the
same way.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (conjugating and averaging operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

universe u

namespace TauCeti.sectionClassicalPseudodifferentialOperators

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] {m : ℝ}

section FibreMaps

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- Let `S a` be operators depending continuously on `a` that vanish on the sections vanishing on a
fixed compact set. Then `(S a) u (x)` depends continuously on `a` for every smooth section `u`,
compactly supported or not. -/
private theorem continuous_apply_of_forall_eq_zero [NeZero n] {A : Type*} [TopologicalSpace A]
    {S : A → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m} (hS : Continuous S) {K : Set M} (hK : IsCompact K)
    (hSK : ∀ a u, (∀ x ∈ K, u x = 0) → (S a).val u = 0)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) : Continuous fun a ↦ (S a).val u x := by
  obtain ⟨k, hk, hk1⟩ :=
    hK.exists_contMDiffMap_complex_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  refine ((continuous_coe_apply_of_isCompact_tsupport
    (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hk u)
      x).comp hS).congr fun a ↦ ?_
  have h := hSK a (k • u - u) fun y hy ↦ by simp [hk1.self_of_nhdsSet y hy]
  rw [map_sub, sub_eq_zero] at h
  exact congr($h x)

variable [CompactSpace G]
  {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)}
  {Ψ : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)}
  {σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

variable (m F W) in
/-- **Moved operators factor locally through finitely many symbols.** Let a compact group act on `M`
by diffeomorphisms `ρ g`, and move sections of `E` by `(σ_g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. For
compact sets `K` and `K'` there are continuous linear maps `L`, from the operators of order `m` to a
finite power of the classical symbols, and `S`, in the other direction, such that for all `g` the
operators `P` and `S (L P)` agree at the points `(ρ g)⁻¹ x`, `x ∈ K'`, on the moved sections `σ_g s`
with `s` supported in `K`. The operators `S a` vanish on the sections vanishing on a compact set
which contains with a point `(ρ g)⁻¹ y` also `y`. -/
private theorem exists_forall_moved_apply_eq [NeZero n]
    (hρ : Continuous fun p : G × M ↦ (ρ p.1).symm p.2)
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) {K K' : Set M} (hK : IsCompact K)
    (hK' : IsCompact K') :
    ∃ (α : Type u) (_ : Fintype α)
      (L : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m →L[ℂ] (α → ClassicalSymbol n ℂ ℂ m))
      (S : (α → ClassicalSymbol n ℂ ℂ m) →L[ℂ]
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
          (F := F) m) (K₁ : Set M),
      IsCompact K₁ ∧ (∀ g x, ρ g x ∈ K₁ ↔ x ∈ K₁) ∧
      (∀ a u, (∀ x ∈ K₁, u x = 0) → (S a).val u = 0) ∧
      ∀ P g (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), s.tsupport ⊆ K → ∀ x ∈ K',
        (S (L P)).val (σ g s) ((ρ g).symm x) = P.val (σ g s) ((ρ g).symm x) := by
  obtain ⟨K₀, hK₀, hKK₀, hK₀ρ⟩ :=
    Diffeomorph.exists_isCompact_superset_forall_apply_mem_iff hρ (hK.union hK')
  obtain ⟨f, hf, hf1⟩ :=
    hK₀.exists_contMDiffMap_complex_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨α, hα, L, S, hSL, -, hS0⟩ :=
    exists_forall_apply_eq_smul_comp_smul (V := V) (E := E) (W := W) (F := F) (m := m) hf hf
  obtain ⟨K₁, hK₁, hfK₁, hK₁ρ⟩ :=
    Diffeomorph.exists_isCompact_superset_forall_apply_mem_iff hρ hf.isCompact
  refine ⟨α, hα, L, S, K₁, hK₁, hK₁ρ, fun a u hu ↦ hS0 a u fun x hx ↦ hu x (hfK₁ hx),
    fun P g s hs x hx ↦ ?_⟩
  -- `f = 1` at `(ρ g)⁻¹ x` and on the support of `σ_g s`.
  have hx₀ : (ρ g).symm x ∈ K₀ := (hK₀ρ g _).1 (by simpa using hKK₀ (.inr hx))
  have hfs : f • σ g s = σ g s := ContMDiffSection.ext fun z ↦ by
    by_cases hz : z ∈ K₀
    · simp [hf1.self_of_nhdsSet z hz]
    · have h0 : s (ρ g z) = 0 := s.eq_zero_of_notMem_tsupport fun h ↦
        hz ((hK₀ρ g z).1 (hKK₀ (.inl (hs h))))
      have := hσ g s (ρ g z)
      rw [h0, map_zero, (ρ g).symm_apply_apply] at this
      simp [this]
  simp [hSL, hfs, hf1.self_of_nhdsSet _ hx₀]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [TopologicalSpace G] [CompactSpace G] in
/-- An operator `P` that vanishes on the sections vanishing on an invariant set `K` does not see the
difference of the moved sections `σ_g s` and `σ_g (k s)`, for a function `k` equal to `1` on `K`. -/
private theorem apply_moved_eq_apply_moved_smul
    (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y)) {K : Set M}
    (hK : ∀ g x, ρ g x ∈ K ↔ x ∈ K)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ u, (∀ x ∈ K, u x = 0) → P u = 0) {k : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hk : ∀ x ∈ K, k x = 1) (g : G) (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    P (σ g s) = P (σ g (k • s)) := by
  refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hP _ fun z hz ↦ ?_))
  obtain ⟨y, rfl⟩ : ∃ y, (ρ g).symm y = z := (ρ g).symm.surjective z
  have hy : y ∈ K := by simpa using (hK g _).2 hz
  simp [hσ, hk y hy]

variable [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [SigmaCompactSpace M]
  [NeZero n] [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G] [ChartedSpace HG G]
  [LieGroup IG ∞ G] {Φ : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x}
  (hρ : ContMDiff (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, CoordinateSpace n) ∞
    fun p : G × M ↦ (ρ p.1).symm p.2)
  (hΦ : ∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
          (Φ p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
        {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet})
  (hΨ : ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
      ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
        (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
          (Ψ p.1 p.2 (t.symmL ℂ p.2 v)))
        {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet})
  (hσ : ∀ g s y, σ g s ((ρ g).symm y) = Ψ g y (s y))

include hρ hΦ hΨ hσ in
/-- **Conjugation is jointly continuous.** Let `M` be a `σ`-compact manifold of positive dimension,
`E` and `F` smooth complex vector bundles of finite rank over `M`, and let a compact Lie group `G`
act on `M` by diffeomorphisms `ρ g`, with fibre maps `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}`, all smooth jointly in `g` and the point. Let `σ g s` be the section
of `E` with `(σ g s) ((ρ g)⁻¹ y) = Ψ_g(y) (s y)`. On the classical pseudodifferential operators
`Γ(E) → Γ(F)` of order `m`, conjugation by `g`,

`(T g P) s (x) = Φ_g(x) (P (σ g s) ((ρ g)⁻¹ x))`,

is a continuous linear map `T g`, and `(g, P) ↦ T g P` is continuous. -/
theorem exists_continuousLinearMap_forall_apply_eq :
    ∃ T : G → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m →L[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
          (W := W) (F := F) m,
      (Continuous fun p : G × sectionClassicalPseudodifferentialOperators (n := n) (V := V)
        (E := E) (W := W) (F := F) m ↦ T p.1 p.2) ∧
      ∀ g P s x, (T g P).val s x = Φ g x (P.val (σ g s) ((ρ g).symm x)) := by
  -- The conjugates `Q P g` of a single operator depend continuously on `g`.
  choose Q hQ using fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m ↦
    exists_continuousMap_sectionClassicalPseudodifferentialOperators_forall_apply_eq hρ hΦ hΨ σ hσ
      P.property
  let T (g : G) : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m →ₗ[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m :=
    { toFun P := Q P g
      map_add' P P' := by ext s x; simp [hQ]
      map_smul' c P := by ext s x; simp [hQ] }
  have hT (g P s x) : (T g P).val s x = Φ g x (P.val (σ g s) ((ρ g).symm x)) := hQ P g s x
  have hTc : Continuous fun p : G × sectionClassicalPseudodifferentialOperators (n := n) (V := V)
      (E := E) (W := W) (F := F) m ↦ T p.1 p.2 := by
    -- Over compact sets, replace `P` by `S (L P)`, which factors through a Fréchet space.
    refine continuous_of_forall_isCompact fun K K' hK hK' ↦ ?_
    obtain ⟨α, _, L, S, K₁, hK₁, -, hS0, hSL⟩ :=
      exists_forall_moved_apply_eq (m := m) W F hρ.continuous hσ hK hK'
    -- By the closed graph theorem `a ↦ T g (S a)` is continuous for every `g`.
    let R (g : G) : (α → ClassicalSymbol n ℂ ℂ m) →L[ℂ]
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
          (F := F) m :=
      ⟨T g ∘ₗ S, continuous_of_forall_continuous_apply _ fun s x φ ↦ by
        simp only [LinearMap.comp_apply, hT]
        exact φ.continuous.comp ((Φ g x).continuous.comp
          (continuous_apply_of_forall_eq_zero S.continuous hK₁ hS0 _ _))⟩
    -- By the Banach–Steinhaus theorem `(g, a) ↦ T g (S a)` is continuous.
    have : BaireSpace (α → ClassicalSymbol n ℂ ℂ m) := baireSpace_of_complete_isUniformAddGroup
    have hR : Continuous fun p : G × (α → ClassicalSymbol n ℂ ℂ m) ↦ R p.1 p.2 :=
      ContinuousLinearMap.continuous_uncurry_of_barrelledSpace fun a ↦ (Q (S a)).continuous
    refine ⟨fun p ↦ R p.1 (L p.2), hR.comp (continuous_fst.prodMk (L.continuous.comp
      continuous_snd)), fun p s hs x hx ↦ ?_⟩
    exact (hT _ _ _ _).trans
      ((congrArg (Φ p.1 x) (hSL p.2 p.1 s hs x hx)).symm.trans (hT p.1 (S (L p.2)) s x).symm)
  exact ⟨fun g ↦ ⟨T g, hTc.comp (.prodMk_right g)⟩, hTc, hT⟩

include hρ hΦ hΨ hσ in
/-- **Averaging is continuous.** Let a compact Lie group `G` act on `M` by diffeomorphisms `ρ g`,
with fibre maps `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and `Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}`, all smooth
jointly in `g` and the point, and let `ν` be a finite measure on `G`, such as a Haar measure. There
is a continuous linear map `A` from the classical pseudodifferential operators `Γ(E) → Γ(F)` of
order `m` to themselves such that `A P` is the average of the conjugates of `P`:

`(A P) s (x) = ∫ Φ_g(x) (P (σ g s) ((ρ g)⁻¹ x)) dν(g)`,

read through every continuous linear functional on `F_x`. In particular every continuous seminorm of
the average is bounded by a continuous seminorm of `P`. -/
theorem exists_continuousLinearMap_forall_apply_eq_integral [MeasurableSpace G]
    [OpensMeasurableSpace G] (ν : Measure G) [IsFiniteMeasure ν] :
    ∃ A : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m →L[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
          (W := W) (F := F) m, ∀ P s x (φ : F x →L[ℂ] ℂ),
      Integrable (fun g ↦ φ (Φ g x (P.val (σ g s) ((ρ g).symm x)))) ν ∧
        φ ((A P).val s x) = ∫ g, φ (Φ g x (P.val (σ g s) ((ρ g).symm x))) ∂ν := by
  choose Q hQm hQ using fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V)
      (E := E) (W := W) (F := F) m ↦
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_apply_eq_integral ν hρ hΦ hΨ σ hσ
      P.property
  have hext {x : M} {v w : F x} (h : ∀ φ : F x →L[ℂ] ℂ, φ v = φ w) : v = w :=
    have := separatingDual_fiber (𝕜 := ℂ) (F := W) F x
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 h
  let A : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m →ₗ[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m :=
    { toFun P := ⟨Q P, hQm P⟩
      map_add' P P' := Subtype.ext <| LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦
        hext fun φ ↦ by
          simpa [(hQ _ _ _ _).2] using integral_add (hQ P s x φ).1 (hQ P' s x φ).1
      map_smul' c P := Subtype.ext <| LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦
        hext fun φ ↦ by simp [(hQ _ _ _ _).2, integral_const_mul] }
  have hA (P s x) (φ : F x →L[ℂ] ℂ) :
      φ ((A P).val s x) = ∫ g, φ (Φ g x (P.val (σ g s) ((ρ g).symm x))) ∂ν := (hQ P s x φ).2
  refine ⟨⟨A, ?_⟩, hQ⟩
  obtain ⟨T, hTc, hT⟩ :=
    exists_continuousLinearMap_forall_apply_eq (m := m) hρ hΦ hΨ hσ
  refine continuous_of_forall_isCompact fun K K' hK hK' ↦ ?_
  obtain ⟨α, _, L, S, K₁, hK₁, hK₁ρ, hS0, hSL⟩ :=
    exists_forall_moved_apply_eq (m := m) W F hρ.continuous hσ hK hK'
  refine ⟨fun P ↦ A (S (L P)), Continuous.comp (g := A ∘ₗ S.toLinearMap)
    (continuous_of_forall_continuous_apply _ fun s x φ ↦ ?_) L.continuous, fun P s hs x hx ↦
      hext fun φ ↦ (hA P s x φ).trans (by simp only [hA, hSL P _ s hs x hx])⟩
  obtain ⟨k, hk, hk1⟩ :=
    hK₁.exists_contMDiffMap_complex_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  have hks (a g) : (S a).val (σ g s) = (S a).val (σ g (k • s)) :=
    apply_moved_eq_apply_moved_smul hσ hK₁ρ (hS0 a) (fun y hy ↦ hk1.self_of_nhdsSet y hy) g s
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hA, hks, ← hT]
  exact continuous_integral_of_compact_support ν isCompact_univ (φ.continuous.comp
    ((continuous_coe_apply_of_isCompact_tsupport
      (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hk s)
        x).comp (hTc.comp (continuous_snd.prodMk (S.continuous.comp continuous_fst)))))
    fun _ _ _ ↦ mem_univ _

include hρ hΦ hΨ hσ in
/-- **Uniform seminorm bounds for conjugation.** Let a compact Lie group `G` act on `M` by
diffeomorphisms `ρ g`, with fibre maps `Φ_g(x) : F_{(ρ g)⁻¹ x} → F_x` and
`Ψ_g(y) : E_y → E_{(ρ g)⁻¹ y}`, all smooth jointly in `g` and the point. For every continuous
seminorm `p` on the classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m`, such as a
coefficient or remainder seminorm of the symbol of a matrix entry, there is a continuous seminorm
`q` such that `p Q ≤ q P` for every `g ∈ G`, every `P` and its conjugate `Q` by `g`. -/
theorem exists_continuous_seminorm_forall_le_of_forall_apply_eq
    {p : Seminorm ℂ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m)} (hp : Continuous p) :
    ∃ q : Seminorm ℂ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m), Continuous q ∧
      ∀ g P Q, (∀ s x, Q.val s x = Φ g x (P.val (σ g s) ((ρ g).symm x))) → p Q ≤ q P := by
  obtain ⟨T, hTc, hT⟩ :=
    exists_continuousLinearMap_forall_apply_eq (m := m) hρ hΦ hΨ hσ
  obtain ⟨q, hq, hpq⟩ := Seminorm.exists_continuous_forall_comp_le (isCompact_univ (X := G))
    (T := fun g ↦ (T g).toLinearMap) hTc.continuousOn hp
  refine ⟨q, hq, fun g P Q hQ ↦ ?_⟩
  have : Q = T g P := Subtype.ext <| LinearMap.ext fun s ↦ ContMDiffSection.ext fun x ↦
    (hQ s x).trans (hT g P s x).symm
  exact this ▸ hpq g (mem_univ g) P

end FibreMaps

section IsometricAction

variable [SigmaCompactSpace M] [NeZero n] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [FiniteDimensional ℝ EG] [IG.Boundaryless] [T2Space G] [CompactSpace G]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [MulAction G M] [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
  (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)

include hΦ hΨ in
omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] [SigmaCompactSpace M] [NeZero n] [FiniteDimensional ℝ EG]
  [IG.Boundaryless] [T2Space G] [CompactSpace G] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- Smooth isometric actions as fibre maps over the diffeomorphisms `ρ g = g • ·`, where
`ρ = Diffeomorph.smulMonoidHom _ ∞ G M`: the maps `Φ' g x : F_{(ρ g)⁻¹ x} → F_x`, given by the
action of `g` on `F`, and `Ψ' g y : E_y → E_{(ρ g)⁻¹ y}`, given by the action of `g⁻¹` on `E`, are
smooth in trivializations. -/
private theorem exists_fibreMaps_of_isContMDiff [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M] :
    let ρ := Diffeomorph.smulMonoidHom 𝓘(ℝ, CoordinateSpace n) ∞ G M
    ∃ (Φ' : ∀ (g : G) (x : M), F ((ρ g).symm x) →L[ℂ] F x)
      (Ψ' : ∀ (g : G) (y : M), E y →L[ℂ] E ((ρ g).symm y)),
      (∀ (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (w : W),
          ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
            (fun p : G × M ↦ t'.continuousLinearMapAt ℂ p.2
              (Φ' p.1 p.2 (t.symmL ℂ ((ρ p.1).symm p.2) w)))
            {p | p.2 ∈ t'.baseSet ∧ (ρ p.1).symm p.2 ∈ t.baseSet}) ∧
      (∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (t' : Trivialization V (π V E)) [MemTrivializationAtlas t'] (v : V),
          ContMDiffOn (IG.prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, V) ∞
            (fun p : G × M ↦ t'.continuousLinearMapAt ℂ ((ρ p.1).symm p.2)
              (Ψ' p.1 p.2 (t.symmL ℂ p.2 v)))
            {p | p.2 ∈ t.baseSet ∧ (ρ p.1).symm p.2 ∈ t'.baseSet}) ∧
      (∀ g x (s : ∀ y, F y), Φ' g x (s ((ρ g).symm x)) = Ψ g x (s (g⁻¹ • x))) ∧
      ∀ g y (s u : ∀ z, E z), (∀ z, u z = Φ g⁻¹ z (s (g⁻¹⁻¹ • z))) →
        u ((ρ g).symm y) = Ψ' g y (s y) :=
  -- `Diffeomorph.smulMonoidHom_symm_apply` cannot rewrite the fibre over `(ρ g).symm x` into the
  -- fibre over `g⁻¹ • x`, since the types of the vectors depend on it. The bodies of
  -- `Diffeomorph.smulMonoidHom` and `Diffeomorph.constSmul` are exposed so that the two fibres
  -- agree by definition, which is used here and nowhere else in this file.
  ⟨fun g x ↦ (Ψ g x).toContinuousLinearMap,
    fun g x ↦ ((Φ.linearIsometryEquiv g x).symm.toContinuousLinearEquiv : E x →L[ℂ] E (g⁻¹ • x)),
    IsometricBundleAction.isContMDiff_iff.1 hΨ, hΦ.contMDiffOn_linearIsometryEquiv_symm,
    fun _ _ _ ↦ rfl,
    fun g y s _ hu ↦ (hu _).trans (Φ.linearIsometryEquiv_symm_apply_section g s y).symm⟩

include hΦ hΨ in
/-- **Conjugation is jointly continuous, for smooth isometric actions.** Let a compact Lie group `G`
act smoothly on a `σ`-compact manifold `M` of positive dimension, and by smooth isometric actions
`Φ` on `E` and `Ψ` on `F`. On the classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m`,
conjugation `T g P = g ∘ P ∘ g⁻¹` is a continuous linear map `T g` for every `g`, and
`(g, P) ↦ T g P` is continuous. Conjugation is expressed as follows: if `v = g · u` for smooth
sections `u`, `v` of `E`, then `(T g P) v = g · P u`. -/
theorem exists_continuousLinearMap_of_isContMDiff :
    ∃ T : G → sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m →L[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
          (W := W) (F := F) m,
      (Continuous fun p : G × sectionClassicalPseudodifferentialOperators (n := n) (V := V)
        (E := E) (W := W) (F := F) m ↦ T p.1 p.2) ∧
      ∀ g P (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), (∀ x, v x = Φ g x (u (g⁻¹ • x))) →
        ∀ x, (T g P).val v x = Ψ g x (P.val u (g⁻¹ • x)) := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  -- Move smooth sections of `E` by `g⁻¹`.
  choose σ hσ using fun g u ↦ hΦ.exists_contMDiffSection_apply_eq g⁻¹ u
  obtain ⟨Φ', Ψ', hΦ', hΨ', hΦΨ, hσ'⟩ := exists_fibreMaps_of_isContMDiff hΦ hΨ
  obtain ⟨T, hTc, hT⟩ := exists_continuousLinearMap_forall_apply_eq (m := m) (σ := σ)
    (by simpa using contMDiff_inv_smul IG 𝓘(ℝ, CoordinateSpace n) ∞) hΦ' hΨ'
    fun g u y ↦ hσ' g y u _ (hσ g u)
  refine ⟨T, hTc, fun g P u v hv x ↦ ?_⟩
  -- Moving `v = g · u` back by `g⁻¹` gives `u`.
  have huv : σ g v = u := ContMDiffSection.ext fun y ↦ by
    rw [hσ, hv]
    exact Φ.inv_apply_apply g u y
  rw [hT, hΦΨ g x (P.val (σ g v)), huv]

include hΦ hΨ in
/-- **Uniform seminorm bounds for conjugation, for smooth isometric actions.** Let a compact Lie
group `G` act smoothly on a `σ`-compact manifold `M` of positive dimension, and by smooth isometric
actions `Φ` on `E` and `Ψ` on `F`. For every continuous seminorm `p` on the classical
pseudodifferential operators `Γ(E) → Γ(F)` of order `m` there is a continuous seminorm `q` such that
`p Q ≤ q P` whenever `Q = g ∘ P ∘ g⁻¹` for some `g ∈ G`, that is, whenever `Q v = g · P u` for all
smooth sections `u` and `v = g · u` of `E`. -/
theorem exists_continuous_seminorm_forall_le_of_isContMDiff
    {p : Seminorm ℂ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m)} (hp : Continuous p) :
    ∃ q : Seminorm ℂ (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m), Continuous q ∧
      ∀ g P Q, (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, (∀ x, v x = Φ g x (u (g⁻¹ • x))) →
        ∀ x, Q.val v x = Ψ g x (P.val u (g⁻¹ • x))) → p Q ≤ q P := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  obtain ⟨T, hTc, hT⟩ :=
    exists_continuousLinearMap_of_isContMDiff (m := m) hΦ hΨ
  obtain ⟨q, hq, hpq⟩ := Seminorm.exists_continuous_forall_comp_le (isCompact_univ (X := G))
    (T := fun g ↦ (T g).toLinearMap) hTc.continuousOn hp
  refine ⟨q, hq, fun g P Q hQ ↦ ?_⟩
  have : Q = T g P := Subtype.ext <| LinearMap.ext fun v ↦ ContMDiffSection.ext fun x ↦ by
    -- `v` is `g · u` for `u = g⁻¹ · v`.
    obtain ⟨u, hu⟩ := hΦ.exists_contMDiffSection_apply_eq g⁻¹ v
    have hv (y : M) : v y = Φ g y (u (g⁻¹ • y)) := by rw [hu, Φ.apply_inv_apply]
    exact (hQ u v hv x).trans (hT g P u v hv x).symm
  exact this ▸ hpq g (mem_univ g) P

include hΦ hΨ in
/-- **Haar averaging is a continuous projection onto the equivariant operators.** Let a compact Lie
group `G` act smoothly on a `σ`-compact manifold `M` of positive dimension, and by smooth isometric
actions `Φ` on `E` and `Ψ` on `F`, and let `ν` be a left-invariant probability measure on `G`. There
is a continuous linear map `A` from the classical pseudodifferential operators `Γ(E) → Γ(F)` of
order `m` to themselves such that

* `A P` is the average of the conjugates `g ∘ P ∘ g⁻¹` over `ν`, read through every continuous
  linear functional on the fibres of `F`, where `σ g` moves sections of `E` by `g⁻¹`;
* `A P` is equivariant: `(A P) (h · u) = h · (A P) u`;
* `A P = P` if `P` is equivariant. -/
theorem exists_continuousLinearMap_haarAverage_of_isContMDiff [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
    ∃ A : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m →L[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
          (W := W) (F := F) m,
      (∀ P (σ : G → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y))) → ∀ s x (φ : F x →L[ℂ] ℂ),
          Integrable (fun g ↦ φ (Ψ g x (P.val (σ g s) (g⁻¹ • x)))) ν ∧
            φ ((A P).val s x) = ∫ g, φ (Ψ g x (P.val (σ g s) (g⁻¹ • x))) ∂ν) ∧
      (∀ P h (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), (∀ y, v y = Φ h y (u (h⁻¹ • y))) →
        ∀ y, (A P).val v y = Ψ h y ((A P).val u (h⁻¹ • y))) ∧
      ∀ P, (∀ h (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), (∀ y, v y = Φ h y (u (h⁻¹ • y))) →
        ∀ y, P.val v y = Ψ h y (P.val u (h⁻¹ • y))) → A P = P := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M := ContMDiffSMul.contMDiffConstSMul IG
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  choose σ hσ using fun g u ↦ hΦ.exists_contMDiffSection_apply_eq g⁻¹ u
  obtain ⟨Φ', Ψ', hΦ', hΨ', hΦΨ, hσ'⟩ := exists_fibreMaps_of_isContMDiff hΦ hΨ
  obtain ⟨A, hA⟩ := exists_continuousLinearMap_forall_apply_eq_integral (m := m) (σ := σ)
    (by simpa using contMDiff_inv_smul IG 𝓘(ℝ, CoordinateSpace n) ∞) hΦ' hΨ'
    (fun g u y ↦ hσ' g y u _ (hσ g u)) ν
  replace hA P s x (φ : F x →L[ℂ] ℂ) :
      Integrable (fun g ↦ φ (Ψ g x (P.val (σ g s) (g⁻¹ • x)))) ν ∧
        φ ((A P).val s x) = ∫ g, φ (Ψ g x (P.val (σ g s) (g⁻¹ • x))) ∂ν := by
    simpa only [fun g ↦ hΦΨ g x (P.val (σ g s))] using hA P s x φ
  refine ⟨A, fun P σ' hσ' ↦ ?_, fun P h u v hv ↦
    IsometricBundleAction.apply_eq_apply_inv_smul_of_forall_apply_eq_integral hσ
      (fun s x φ ↦ (hA P s x φ).2) h hv, fun P hP ↦ Subtype.ext <| DFunLike.coe_injective <|
    IsometricBundleAction.eq_of_forall_apply_eq_integral_of_isProbabilityMeasure hσ hP
      fun s x φ ↦ (hA P s x φ).2⟩
  obtain rfl : σ' = σ := funext₂ fun g s ↦ ContMDiffSection.ext fun y ↦
    (hσ' g s y).trans (hσ g s y).symm
  exact hA P

end IsometricAction

end TauCeti.sectionClassicalPseudodifferentialOperators
