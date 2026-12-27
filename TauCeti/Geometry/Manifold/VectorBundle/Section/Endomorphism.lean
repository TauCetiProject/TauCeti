/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Prod
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Continuity of fibrewise operations on bundle endomorphisms

Let `V` be a smooth real vector bundle with model fibre `F` over a manifold `M`, and let `g` be an
operation on pairs of endomorphisms `F →L[ℝ] F` of the model fibre, depending on a parameter in a
normed space `Y`, which is `Cⁿ` on an open set `O`. Algebraic expressions in endomorphisms commute
with conjugation by linear automorphisms, and through any linear isomorphism `V x ≃L[ℝ] F` such
an operation acts on the endomorphisms of each fibre `V x`. Applied in every fibre of the
endomorphism bundle `End(V)`, it sends a parameter `c` and two `Cⁿ` sections `A` and `B` to the
section `x ↦ g (c, A x, B x)`. This file proves that this section depends continuously on `c`,
`A` and `B` for the compact derivative topology `ContMDiffSection.frameTopology` of any covering
frame system, when the model space of `M` is locally compact
(`ContMDiffSection.continuous_frameTopology_of_apply_eq_hom_param`): the operation is a Nemytskii
operator on sections. The parameter carries, for instance, the time along a path of operations.
For the tangent bundle `V = TM` these are the fibrewise operations on tangent endomorphisms, such
as the Cayley charts of almost complex structures.

In the frames of the trivializations of `End(V)` at the points of `M`, the coefficients of a
section are the conjugates of its values by the trivializations of `V`, so the coefficients of
`x ↦ g (c, A x, B x)` are `g` applied to `c` and to those of `A` and `B`. The continuity then
follows from the continuity of superposition operators in the weak Whitney topology
(`ContMDiffMap.continuous_manifoldWeakWhitney_of_apply_eq_of_contDiffOn`), and the independence of
the topology from the covering frames (`ContMDiffSection.frameTopology_eq_of_covers`).

Pointwise conditions invariant under conjugation are read in the same way on the total space of
`End(V)`. Invertibility of `1 + A` is one: it is an open condition on the total space
(`ContinuousLinearMap.isOpen_setOf_isUnit_one_add_snd`, from
`TauCeti.Topology.VectorBundle.Coordinates`), so on a compact set of base points it
is an open condition on sections, since evaluation is jointly continuous in the section and the
base point (`ContMDiffSection.isOpen_setOf_forall_mem_isUnit_one_add_frameTopology`). This is
the domain of the Cayley parametrization of almost complex structures.

A `Cʳ` diffeomorphism `h : M → N` with `n + 1 ≤ r` conjugates `Cⁿ` sections `S` of `End(TN)` to
`Cⁿ` sections `x ↦ (dh_x)⁻¹ ∘ S (h x) ∘ dh_x` of `End(TM)`, and this is continuous
(`ContMDiffSection.continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp`). Read in the frame
of `End(TM)` at `x` and the frame of `End(TN)` at `h x`, the coefficients of the conjugate at `y`
are `C(y) ∘ c(h y) ∘ B(y)`, where `c` are the coefficients of `S` and `B(y)`, `C(y)` are the
differentials of `h` at `y` and of `h⁻¹` at `h y` read in the tangent charts at `x` and `h x`
(`Diffeomorph.inCoordinates_inverse_mfderiv_comp`). These form a `Cⁿ` family of linear maps on the
overlap of the charts (`Diffeomorph.contMDiffOn_compL_inTangentCoordinates`), so the coefficients
of the conjugate are obtained from those of `S` by composing with `h` and applying a fixed `Cⁿ`
family of linear maps, two continuous operations on the weak Whitney spaces of coefficients
(`ContMDiffMap.continuous_comp_manifoldWeakWhitney`, `ContMDiffMap.continuous_clmApplyLinearMap`).

## Main results

* `ContMDiffSection.continuous_frameTopology_of_apply_eq_hom_param`: a fibrewise operation with a
  continuous parameter on two continuous families of `Cⁿ` sections of `End(V)` gives a continuous
  family.
* `ContMDiffSection.continuous_frameTopology_of_apply_eq_hom`: the same without a parameter.
* `ContMDiffSection.isOpen_setOf_forall_mem_isUnit_one_add_frameTopology`: invertibility of
  `1 + s` over a compact set is an open condition on `Cⁿ` sections `s` of `End(V)`.
* `ContMDiffSection.continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp`: conjugating
  `Cⁿ` sections of `End(TN)` by the differential of a `Cⁿ⁺¹` diffeomorphism is continuous.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1 (continuity of composition in the
  compact-open `Cⁿ` topologies).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {n : ℕ∞}
  {ι : Type*}
  (e : ι → Trivialization (F →L[ℝ] F) (π (F →L[ℝ] F) (fun x : M ↦ V x →L[ℝ] V x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **Fibrewise operations on bundle endomorphisms are continuous, jointly in a parameter.** Let
`g : Y × (F →L[ℝ] F) × (F →L[ℝ] F) → F →L[ℝ] F` be `Cⁿ` on an open set `O`, and let the model
space of the base be locally compact. Let `c p` be parameters and `A p`, `B p` and `S p` families
of `Cⁿ` sections of `End(V)` such that, read in the model fibre through any linear isomorphism
`L : V x ≃L[ℝ] F`, the triple `(c p, A p x, B p x)` lies in `O` and `S p x` is `g` of that
triple. If `c`, `A` and `B` are continuous, the sections for the compact derivative topology of a
covering frame system, then so is `S`. -/
theorem continuous_frameTopology_of_apply_eq_hom_param [LocallyCompactSpace E]
    (hcover : ∀ x, ∃ i, x ∈ U i) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : Y × (F →L[ℝ] F) × (F →L[ℝ] F) → F →L[ℝ] F}
    {O : Set (Y × (F →L[ℝ] F) × (F →L[ℝ] F))} (hO : IsOpen O) (hg : ContDiffOn ℝ n g O)
    {X : Type*} [TopologicalSpace X] {c : X → Y}
    {A B S : X → ContMDiffSection I (F →L[ℝ] F) n (fun x : M ↦ V x →L[ℝ] V x)} :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous c → Continuous A → Continuous B →
      (∀ p x (L : V x ≃L[ℝ] F),
        (c p, L.conjContinuousAlgEquiv (A p x), L.conjContinuousAlgEquiv (B p x)) ∈ O) →
      (∀ p x (L : V x ≃L[ℝ] F), L.conjContinuousAlgEquiv (S p x) =
        g (c p, L.conjContinuousAlgEquiv (A p x), L.conjContinuousAlgEquiv (B p x))) →
      Continuous S := by
  intro _ hc hA hB hAB hS
  -- Pass to the frames of the trivializations at the points of `M`.
  let T (x : M) := trivializationAt (F →L[ℝ] F) (fun x : M ↦ V x →L[ℝ] V x) x
  let U' (x : M) : Opens M := ⟨(T x).baseSet, (T x).open_baseSet⟩
  have hU' : ∀ x, (U' x : Set M) ⊆ (T x).baseSet := fun _ ↦ subset_rfl
  have htop : frameTopology (I := I) (n := n) e U hU = frameTopology (I := I) (n := n) T U' hU' :=
    frameTopology_eq_of_covers e U hU hcover T U' hU'
      fun x ↦ ⟨x, Opens.mem_mk.mpr (FiberBundle.mem_baseSet_trivializationAt' x)⟩
  have hA' : @Continuous _ _ _ (frameTopology (I := I) (n := n) T U' hU') A := htop ▸ hA
  have hB' : @Continuous _ _ _ (frameTopology (I := I) (n := n) T U' hU') B := htop ▸ hB
  -- The local instance is the frame topology of `e`; replace it by that of `T`.
  change @Continuous _ _ _ (frameTopology (I := I) (n := n) e U hU) S
  rw [htop]
  let _ := frameTopology (I := I) (n := n) T U' hU'
  refine (continuous_frameTopology_iff_frameCoordinates T U' hU').mpr fun x₀ ↦ ?_
  have hbase (y : U' x₀) : (y : M) ∈ (trivializationAt F V x₀).baseSet := by
    have hy := hU' x₀ y.property
    simp only [T, hom_trivializationAt_baseSet, Set.mem_inter_iff, and_self] at hy
    exact hy
  have hconj (y : U' x₀) (C : V y →L[ℝ] V y) :=
    ContinuousLinearMap.hom_trivializationAt_apply_snd_eq_conjContinuousAlgEquiv (hbase y) C
  -- The coefficients of `S p` are `g` applied to `c p` and to those of `A p` and `B p`.
  refine ContMDiffMap.continuous_manifoldWeakWhitney_of_apply_eq_of_contDiffOn hO hg
    (f := fun p ↦ (ContMDiffMap.const (c p)).prodMkSpace
      (((T x₀).frameCoordinates (hU' x₀) (A p)).prodMkSpace
        ((T x₀).frameCoordinates (hU' x₀) (B p))))
    ((ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney I (U' x₀)).comp
      ((ContMDiffMap.continuous_const_manifoldWeakWhitney.comp hc).prodMk
        ((ContMDiffMap.continuous_prodMkSpace_manifoldWeakWhitney I (U' x₀)).comp
          (((continuous_frameCoordinates T U' hU' x₀).comp hA').prodMk
            ((continuous_frameCoordinates T U' hU' x₀).comp hB')))))
    (fun p y ↦ ?_) (fun p y ↦ ?_)
  · simp only [ContMDiffMap.prodMkSpace_apply, ContMDiffMap.const_apply,
      Bundle.Trivialization.frameCoordinates_apply, T, hconj y]
    exact hAB p y _
  · simp only [ContMDiffMap.prodMkSpace_apply, ContMDiffMap.const_apply,
      Bundle.Trivialization.frameCoordinates_apply, T, hconj y]
    exact hS p y _

/-- **Fibrewise operations on bundle endomorphisms are continuous.** Let
`g : (F →L[ℝ] F) × (F →L[ℝ] F) → F →L[ℝ] F` be `Cⁿ` on an open set `O`, and let the model space of
the base be locally compact. Let `A p`, `B p` and `S p` be families of `Cⁿ` sections of `End(V)`
such that, read in the model fibre through any linear isomorphism `L : V x ≃L[ℝ] F`, the pair
`(A p x, B p x)` lies in `O` and `S p x` is `g` of that pair. If `A` and `B` are continuous for the
compact derivative topology of a covering frame system, then so is `S`. -/
theorem continuous_frameTopology_of_apply_eq_hom [LocallyCompactSpace E]
    (hcover : ∀ x, ∃ i, x ∈ U i)
    {g : (F →L[ℝ] F) × (F →L[ℝ] F) → F →L[ℝ] F} {O : Set ((F →L[ℝ] F) × (F →L[ℝ] F))}
    (hO : IsOpen O) (hg : ContDiffOn ℝ n g O)
    {X : Type*} [TopologicalSpace X]
    {A B S : X → ContMDiffSection I (F →L[ℝ] F) n (fun x : M ↦ V x →L[ℝ] V x)} :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous A → Continuous B →
      (∀ p x (L : V x ≃L[ℝ] F),
        (L.conjContinuousAlgEquiv (A p x), L.conjContinuousAlgEquiv (B p x)) ∈ O) →
      (∀ p x (L : V x ≃L[ℝ] F), L.conjContinuousAlgEquiv (S p x) =
        g (L.conjContinuousAlgEquiv (A p x), L.conjContinuousAlgEquiv (B p x))) →
      Continuous S := fun hA hB hAB hS ↦
  -- This is the case of the trivial parameter space `Unit`.
  continuous_frameTopology_of_apply_eq_hom_param e U hU hcover (c := fun _ ↦ ())
    (hO.preimage continuous_snd) (hg.comp contDiff_snd.contDiffOn fun _ h ↦ h)
    continuous_const hA hB hAB hS

/-- **Invertibility of `1 + s` over a compact set is an open condition.** For a covering frame
system and a locally compact model space, the `Cⁿ` sections `s` of `End(V)` for which `1 + s x` is
invertible at every point `x` of a compact set `K` form an open set in the compact derivative
topology. -/
theorem isOpen_setOf_forall_mem_isUnit_one_add_frameTopology [LocallyCompactSpace E]
    [CompleteSpace F] (hcover : ∀ x, ∃ i, x ∈ U i) {K : Set M} (hK : IsCompact K) :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsOpen {s : ContMDiffSection I (F →L[ℝ] F) n (fun x : M ↦ V x →L[ℝ] V x) |
      ∀ x ∈ K, IsUnit (1 + s x)} := by
  let _ := frameTopology (I := I) (n := n) e U hU
  have hf := continuous_totalSpace_eval (I := I) (n := n) e U hU hcover
  refine isOpen_iff_eventually.mpr fun s hs ↦ hK.eventually_forall_of_forall_eventually
    fun x hx ↦ ?_
  exact (hf.continuousAt (x := (s, x))).preimage_mem_nhds
    ((ContinuousLinearMap.isOpen_setOf_isUnit_one_add_snd (V := V)).mem_nhds (hs x hx))

end ContMDiffSection

namespace ContMDiffSection

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {n r : ℕ∞} {ι κ : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (e' : κ → Trivialization (E' →L[ℝ] E')
    (π (E' →L[ℝ] E') (fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)))
  [∀ j, MemTrivializationAtlas (e' j)]
  (U' : κ → Opens N) (hU' : ∀ j, (U' j : Set N) ⊆ (e' j).baseSet)

variable [LocallyCompactSpace E] [LocallyCompactSpace E']

/-- **Conjugating endomorphism sections by a differential is continuous.** Let `h : M → N` be a
`Cʳ` diffeomorphism with `n + 1 ≤ r`, on manifolds with locally compact models. If `t p` is the
`Cⁿ` section `x ↦ (dh_x)⁻¹ ∘ S p (h x) ∘ dh_x` of `End(TM)` for a family `S p` of `Cⁿ` sections of
`End(TN)` which is continuous for the compact derivative topology of a covering frame system, then
`t` is continuous for that of any frame system of `End(TM)`. -/
theorem continuous_frameTopology_of_apply_eq_inverse_mfderiv_comp
    (hcover' : ∀ y, ∃ j, y ∈ U' j) (h : M ≃ₘ^r⟮I, I'⟯ N) (hnr : n + 1 ≤ r)
    {P : Type*} [TopologicalSpace P]
    {s : P → Cₛ^n⟮I'; E' →L[ℝ] E', fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯}
    {t : P → Cₛ^n⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯}
    (hst : ∀ p x, t p x = (mfderiv I I' h x).inverse ∘L s p (h x) ∘L mfderiv I I' h x) :
    let _ := frameTopology (I := I') (n := n) e' U' hU'
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous s → Continuous t := by
  have hnr' : (n : ℕ∞ω) + 1 ≤ r := by exact_mod_cast hnr
  have hr : (r : ℕ∞ω) ≠ 0 := (lt_of_lt_of_le (by simp) hnr').ne'
  -- Read both topologies in the frames of the atlas trivializations. On `M` the frame at `x` is
  -- used on the part of its domain that `h` maps into the domain of the frame at `h x`.
  let eM (x : M) := trivializationAt (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x
  let UM (x : M) : Opens M := ⟨(chartAt H x).source ∩ h ⁻¹' (chartAt H' (h x)).source,
    (chartAt H x).open_source.inter ((chartAt H' (h x)).open_source.preimage h.continuous)⟩
  have hUM : ∀ x, (UM x : Set M) ⊆ (eM x).baseSet := fun x y hy ↦ by simpa [eM] using hy.1
  let eN (y : N) := trivializationAt (E' →L[ℝ] E')
    (fun y : N ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) y
  let UN (y : N) : Opens N := ⟨(eN y).baseSet, (eN y).open_baseSet⟩
  rw [frameTopology_eq_of_covers e' U' hU' hcover' eN UN (fun _ ↦ subset_rfl)
    fun y ↦ ⟨y, mem_baseSet_trivializationAt _ _ _⟩]
  intro _ _ hs
  -- The frames at the points of `M` cover it, so their topology is finer than that of `e`.
  refine continuous_le_rng
    (frameTopology_le_of_cover eM UM hUM (fun x ↦ ⟨x, by simp [UM]⟩) e U hU) ?_
  let _ := frameTopology (I := I) (n := n) eM UM hUM
  refine (continuous_frameTopology_iff_frameCoordinates eM UM hUM).2 fun x ↦ ?_
  -- The coefficients of `t p` in the frame at `x` are those of `s p` in the frame at `h x`,
  -- composed with `h`, to which a fixed `Cⁿ` family `A` of linear maps is applied.
  let j : C^n⟮I, UM x; I', UN (h x)⟯ :=
    ⟨fun y ↦ ⟨h y, by simpa [UN, eN] using y.property.2⟩,
      (TauCeti.ContMDiff.subtypeVal_comp_iff (UN (h x)) _).mp
        ((h.contMDiff.of_le (le_self_add.trans hnr')).comp contMDiff_subtypeVal)⟩
  let A : C^n⟮I, UM x; 𝓘(ℝ, (E' →L[ℝ] E') →L[ℝ] (E →L[ℝ] E)), (E' →L[ℝ] E') →L[ℝ] (E →L[ℝ] E)⟯ :=
    ⟨_, (h.contMDiffOn_compL_inTangentCoordinates hnr' x).comp_contMDiff contMDiff_subtypeVal
      fun y ↦ y.property⟩
  have key (p : P) : (eM x).frameCoordinates (hUM x) (t p) =
      ContMDiffMap.clmApplyLinearMap A
        (((eN (h x)).frameCoordinates (U := UN (h x)) subset_rfl (s p)).comp j) := by
    refine ContMDiffMap.ext fun y ↦ ?_
    have hy : h y ∈ (trivializationAt E' (TangentSpace I') (h x)).baseSet := by
      simpa using y.property.2
    simp only [Bundle.Trivialization.frameCoordinates_apply, ContMDiffMap.clmApplyLinearMap_apply,
      ContMDiffMap.comp_apply, eM, hom_trivializationAt_apply, hst,
      h.inCoordinates_inverse_mfderiv_comp hr hy]
    ext v
    simp [A, j, eN, hom_trivializationAt_apply]
  exact ((ContMDiffMap.continuous_clmApplyLinearMap A).comp
    (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (((continuous_frameCoordinates eN UN (fun _ ↦ subset_rfl) (h x)).comp hs).prodMk
        (continuous_const (y := j))))).congr fun p ↦ (key p).symm

end ContMDiffSection
