/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Persistence
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Evaluation
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Geometry.Manifold.ExtChartAt.CompactCover
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support.FiniteAtlas
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Topology.FiberBundle.Separation

/-!
# Nondegenerate closed orbits are an open and `Gδ` condition on `C^k` vector fields

Let `M` be a Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real space,
which need not be compact, and `k ≥ 1`. The `C^k` vector fields on `M` are the `C^k` sections
`Cₛ^k⟮I; E, TangentSpace I⟯` of the tangent bundle, with the frame topology
`ContMDiffSection.frameTopology` of any covering system of smooth frames: the topology of compact
convergence of all coordinate derivatives up to order `k`, the `C^k` compact-open topology.

A closed orbit of `X` through `x` with return time `t` is *nondegenerate* when, for some local
section `{g = g x}` transverse to `X` at `x`, `1` is not an eigenvalue of the linearized return map
`TauCeti.returnDerivative X g t x`; by `TauCeti.hasEigenvalue_returnDerivative_iff` this does not
depend on the section or on the point of the orbit. A zero of `X` solves `Φ_t(x) = x` for every `t`
and has no transverse section, so it is never nondegenerate.

* **Windows contained in a compact set.** For every compact set `K`, every closed set `L` of
  tangent vectors and every `A`, the `C^k` vector fields all of whose closed orbits with return time
  `t ∈ (0, A]`, contained in `K` on `[0, t]` and through a point with velocity in `L`, are
  nondegenerate form an open set
  (`TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`). The
  closed orbits contained in `K` only see the field near `K`. So a field `X` near `X₀` agrees near
  `K` with `X₀ + χ (X - X₀)`, where `χ` is a cutoff equal to `1` near `K` with compact support `C`.
  The perturbations `χ (X - X₀)` lie in the Banach space of `C^k` fields supported in `C`
  (`ContMDiffSection.supportedInFiniteAtlasNormedAddCommGroup`), depend continuously on `X`, and
  over this space the fields `X₀ + s` form a jointly `C^k` family
  (`ContMDiffSection.contMDiff_totalSpace_eval_supportedInFiniteAtlas`), to which the persistence
  of closed orbits in families applies
  (`TauCeti.eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`).
* **The `Gδ` set of closed-return nondegenerate fields.** On a σ-compact manifold, the `C^k` vector
  fields all of whose nonstationary closed orbits are nondegenerate at every positive return time
  in the flow domain, multiple covers included, form a `Gδ` set
  (`TauCeti.isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`): every closed orbit is
  compact, so it lies in one of countably many compact windows
  (`TauCeti.exists_isCompact_forall_ne_zero_iff_forall_mapsTo`).
* **Reduction to density.** Since the space of `C^k` vector fields on a σ-compact manifold is a
  Baire space (`ContMDiffSection.baireSpace_frameTopology`), that set is residual if and only if
  every window contained in a compact set is dense
  (`TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff`). This
  density is the perturbation half of the Kupka–Smale theorem for closed orbits, proved in
  `TauCeti.Geometry.Manifold.Flow.GenericNondegeneracy`.

On a compact manifold every `C¹` field is complete, and the space of `C^k` fields is itself a Banach
space for a finite-atlas `C^k` norm (`ContMDiffSection.finiteAtlasNormedAddCommGroup`). There the
closed-orbit solutions `Φ_t(x) = x` in any compact window `S` of pairs `(t, x)`, which need not stay
in a compact subset of `M` for other fields, are nondegenerate on an open set of fields
(`TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative`), and so are the closed orbits
through a compact set with return time at most `A`
(`TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative_period_le`).

## Main results

* `TauCeti.isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative`: the `C^k`
  vector fields whose closed orbits contained in a compact set, with return time at most `A` and
  velocity in a closed set, are nondegenerate form an open set.
* `TauCeti.isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative`: on a σ-compact manifold,
  the `C^k` vector fields whose nonstationary closed orbits are all nondegenerate form a `Gδ` set.
* `TauCeti.setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff`: that set is
  residual if and only if every window contained in a compact set is dense.
* `TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative`,
  `TauCeti.isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative` and
  `TauCeti.isOpen_setOf_forall_not_hasEigenvalue_returnDerivative_period_le`: the windows of
  closed-orbit solutions on a compact manifold.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (persistence of closed orbits and the Kupka–Smale theorem).
-/

public section

noncomputable section

open Bundle Manifold Set Filter TopologicalSpace ContMDiffSection
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section CompactWindow

/-- **Closed orbits contained in `K` only see the field near `K`.** If `Y` agrees with `X` on an
open neighbourhood `W` of the compact set `K`, and the closed orbits of `Y` contained in `K`, with
return time in `(0, A]` and velocity in `L`, are nondegenerate, then so are those of `X`. -/
private theorem forall_mapsTo_velocity_mem_of_eqOn {X Y : (x : M) → TangentSpace I x}
    (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)))
    {K W : Set M} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) (hYX : EqOn Y X W)
    {L : Set (TangentBundle I M)} {A : ℝ}
    (hYwin : ∀ x, ∀ t ∈ Ioc 0 A, flowOf Y t x = x → MapsTo (fun s ↦ flowOf Y s x) (Icc 0 t) K →
      (⟨x, Y x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (Y x) ≠ 0 ∧ ¬(returnDerivative Y g t x).HasEigenvalue 1) :
    ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x → MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K →
      (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1 := by
  intro x t ht hper hmaps hxL
  have hD := mem_flowDomain_of_mapsTo hX hK ht.1.le hmaps
  -- The closed orbit of `X` through `x` runs in `K ⊆ W`, where `Y = X`, so it is that of `Y`.
  have hagree (s : ℝ) (hs : s ∈ Icc 0 t) : Y (flowOf X s x) = X (flowOf X s x) :=
    hYX (hKW (hmaps hs))
  have hflow (u : ℝ) := flowOf_eq_of_forall_mem_Icc_eq hX hY ht.1 hD hper hagree u
  have hx : Y x = X x := by
    have h0 := hagree 0 ⟨le_rfl, ht.1.le⟩
    rwa [flowOf_zero] at h0
  have hmapsW : MapsTo (fun s ↦ flowOf X s x) (uIcc 0 t) W := by
    rw [uIcc_of_le ht.1.le]
    exact fun s hs ↦ hKW (hmaps hs)
  obtain ⟨g, hg, hgv, hnd⟩ := hYwin x t ht ((hflow t).2.trans hper)
    (fun s hs ↦ by simpa only [(hflow s).2] using hmaps hs) (by rwa [hx])
  refine ⟨g, hg, by rwa [← hx], ?_⟩
  rwa [← returnDerivative_eq_of_eqOn hX hY hW hYX hD hmapsW]

variable (k : ℕ)

/-- **Persistence under perturbations supported in a closed set.** Give the `C^k` vector fields
supported in a closed set `C` the topology induced by the frame topology of a finite chart-frame
atlas whose compact pieces have relative interiors covering `C`, the topology of its finite-atlas
`C^k` norm. If the closed orbits of a `C^k` field `X₀` contained in a compact set `K`, with return
time in `(0, A]` and velocity in a closed set `L`, are nondegenerate, then so are those of `X₀ + s`
for every such field `s` near `0`. -/
private theorem eventually_forall_mapsTo_velocity_mem_add_supportedIn (hk : 1 ≤ k) {ι : Type*}
    [Finite ι] (e : ι → Trivialization E (π E (TangentSpace (M := M) I)))
    [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M)
    (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) {c : ∀ i, U i}
    {Kc : ∀ i, Compacts (extChartAt I (c i)).target} {C : Set M} (hC : IsClosed C)
    (hKC : ∀ y ∈ C, ∃ i, ∃ hyU : y ∈ U i,
      ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
        (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
          (extChartAt I (c i)).target) ∈ interior (Kc i : Set (extChartAt I (c i)).target))
    {K : Set M} (hK : IsCompact K) {L : Set (TangentBundle I M)} (hL : IsClosed L) {A : ℝ}
    {X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX₀ : ∀ x, ∀ t ∈ Ioc 0 A, flowOf X₀ t x = x → MapsTo (fun s ↦ flowOf X₀ s x) (Icc 0 t) K →
      (⟨x, X₀ x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X₀ x) ≠ 0 ∧ ¬(returnDerivative X₀ g t x).HasEigenvalue 1) :
    ∀ᶠ s : supportedIn I E k (TangentSpace (M := M) I) C in
        @nhds _ (.induced Subtype.val (frameTopology (I := I) (n := k) e U hU)) 0,
      ∀ x, ∀ t ∈ Ioc 0 A,
        flowOf (fun y ↦ X₀ y + (s : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) y) t x = x →
        MapsTo (fun r ↦ flowOf (fun y ↦ X₀ y + (s : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) y) r x)
          (Icc 0 t) K →
        (⟨x, X₀ x + (s : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x⟩ : TangentBundle I M) ∈ L →
        ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
          mvfderiv I g x (X₀ x + (s : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x) ≠ 0 ∧
          ¬(returnDerivative (fun y ↦ X₀ y + (s : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) y) g t
            x).HasEigenvalue 1 := by
  -- The fields supported in `C` form a Banach space `B`, whose norm has the stated topology.
  have := Fintype.ofFinite ι
  let B := supportedIn I E k (TangentSpace (M := M) I) C
  let _ := supportedInFiniteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hC hKC
  let _ := supportedInFiniteAtlasNormedSpace (𝕜 := ℝ) k e U hU hC hKC
  have := completeSpace_supportedInFiniteAtlas (𝕜 := ℝ) k e U hU hC hKC
  -- The fields `X₀ + s`, `s ∈ B`, form a jointly `C¹` family, whose windows persist near `0`.
  have hv : ContMDiff (𝓘(ℝ, B).prod I) I.tangent 1 (fun z : B × M ↦
      (⟨z.2, X₀ z.2 + (z.1 : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) z.2⟩ : TangentBundle I M)) :=
    ((X₀.contMDiff.comp contMDiff_snd).add_sectionAlong
      (contMDiff_totalSpace_eval_supportedInFiniteAtlas (𝕜 := ℝ) k e U hU hC hKC)).of_le
        (by exact_mod_cast hk)
  exact eventually_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative hv hK hL
    (a₀ := (0 : B)) fun x t ht _ hper hmaps hxL ↦ by
      simp only [ZeroMemClass.coe_zero, coe_zero, Pi.zero_apply, add_zero] at hper hmaps hxL ⊢
      exact hX₀ x t ht hper hmaps hxL

variable {κ : Type*} (e : κ → Trivialization E (π E (TangentSpace (M := M) I)))
  [∀ j, MemTrivializationAtlas (e j)]
  (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)

/-- **Nondegeneracy of the closed orbits contained in a compact set is open in the space of `C^k`
vector fields.** Let `M` be a Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, which need not be compact, `k ≥ 1`, and give the `C^k` vector fields
on `M` the frame topology of any covering system of smooth frames. For every compact set `K`, every
closed set `L` of tangent vectors and every `A`, the `C^k` vector fields `X` all of whose closed
orbits with return time `t ∈ (0, A]`, multiple covers included, contained in `K` on `[0, t]` and
through a point with velocity in `L`, are nondegenerate form an open set. -/
theorem isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) {K : Set M} (hK : IsCompact K)
    {L : Set (TangentBundle I M)} (hL : IsClosed L) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K → (⟨x, X x⟩ : TangentBundle I M) ∈ L →
        ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
          ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have hk' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  refine (@isOpen_iff_mem_nhds _ (frameTopology (I := I) (n := k) e U hU) _).2 fun X₀ hX₀ ↦ ?_
  -- A smooth cutoff `χ` equal to `1` near `K`, with compact support, covered by finitely many
  -- compact chart pieces drawn from the frame system.
  obtain ⟨χ, hχc, hχ1⟩ := hK.exists_contMDiffMap_one_nhds_hasCompactSupport I
  let χk : C^k⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨χ, χ.contMDiff.of_le (by exact_mod_cast le_top)⟩
  obtain ⟨N, r, c, Kc, hKC⟩ :=
    exists_finite_compact_chart_cover_of_isCompact (I := I) hχc U fun y _ ↦ hcover y
  -- The perturbation `χ (X - X₀)` is supported in `tsupport χ` and depends continuously on `X`.
  let Ψ (X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) :
      supportedIn I E k (TangentSpace (M := M) I) (_root_.tsupport χ) :=
    ⟨χk • (X - X₀), mem_supportedIn.2 ((tsupport_smul_function_subset χk _).trans
      inter_subset_left)⟩
  have h₁ : @Continuous _ _ (frameTopology (I := I) (n := k) e U hU)
      (frameTopology (I := I) (n := k) e U hU) fun X ↦ χk • (X - X₀) := by
    let _ := frameTopology (I := I) (n := k) e U hU
    have := isTopologicalAddGroup_frameTopology (I := I) (n := k) e U hU
    exact (continuous_smul_function_frameTopology e U hU χk).comp
      (continuous_id.sub continuous_const)
  have hΨ : @Continuous _ _ (frameTopology (I := I) (n := k) e U hU) (.induced Subtype.val
      (frameTopology (I := I) (n := k) (fun i ↦ e (r i)) (fun i ↦ U (r i)) fun i ↦ hU (r i))) Ψ :=
    continuous_induced_rng.2 <| @Continuous.comp _ _ _ (frameTopology (I := I) (n := k) e U hU)
      (frameTopology (I := I) (n := k) e U hU)
      (frameTopology (I := I) (n := k) (fun i ↦ e (r i)) (fun i ↦ U (r i)) fun i ↦ hU (r i))
      (fun X ↦ χk • (X - X₀)) id (continuous_id_of_le (frameTopology_le_of_cover e U hU hcover
        (fun i ↦ e (r i)) (fun i ↦ U (r i)) fun i ↦ hU (r i))) h₁
  have hΨ0 : Ψ X₀ = 0 := Subtype.ext (by simp [Ψ])
  have hev := eventually_forall_mapsTo_velocity_mem_add_supportedIn k hk (fun i ↦ e (r i))
    (fun i ↦ U (r i)) (fun i ↦ hU (r i)) (isClosed_tsupport χ) hKC hK hL hX₀
  have hlim := (@Continuous.tendsto _ _ (frameTopology (I := I) (n := k) e U hU) (.induced
    Subtype.val (frameTopology (I := I) (n := k) (fun i ↦ e (r i)) (fun i ↦ U (r i))
      fun i ↦ hU (r i))) Ψ hΨ X₀).mono_right (congrArg (@nhds _ (.induced Subtype.val
        (frameTopology (I := I) (n := k) (fun i ↦ e (r i)) (fun i ↦ U (r i))
          fun i ↦ hU (r i)))) hΨ0).le
  filter_upwards [hlim.eventually hev] with X hX
  -- Near `K`, where `χ = 1`, the field `X₀ + χ (X - X₀)` is `X`.
  refine forall_mapsTo_velocity_mem_of_eqOn
    (Y := fun y ↦ X₀ y + (Ψ X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) y) (X.contMDiff.of_le hk')
    ((X₀ + (Ψ X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯)).contMDiff.of_le hk') hK
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hχ1) (fun y hy ↦ ?_) hX
  have hy1 : χ y = 1 := interior_subset hy
  simp only [Ψ, ContMDiffSection.smul_apply, coe_sub, Pi.sub_apply]
  rw [show (χk : M → ℝ) y = 1 from hy1, one_smul, add_sub_cancel]

end CompactWindow

section SigmaCompact

variable [SigmaCompactSpace M] (k : ℕ) {κ : Type*}
  (e : κ → Trivialization E (π E (TangentSpace (M := M) I))) [∀ j, MemTrivializationAtlas (e j)]
  (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)

/-- The vector fields all of whose nonstationary closed orbits are nondegenerate are those whose
closed orbits contained in `K n`, with return time at most `A` and velocity in `L m`, are
nondegenerate, for all `n`, `A` and `m`, for some compact sets `K n` and some compact sets `L m` of
nonzero tangent vectors. -/
private theorem exists_isCompact_setOf_forall_ne_zero_eq_iInter (hk : 1 ≤ k) :
    ∃ (K : ℕ → Set M) (L : ℕ → Set (TangentBundle I M)), (∀ n, IsCompact (K n)) ∧
      (∀ m, IsCompact (L m)) ∧ (∀ m, L m ⊆ zeroSectionCompl E (TangentSpace (M := M) I)) ∧
      {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0,
        (t, x) ∈ flowDomain X → flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
          mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} =
        ⋂ p : ℕ × ℕ × ℕ, {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x,
          ∀ t ∈ Ioc 0 (p.2.1 : ℝ), flowOf X t x = x →
            MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) (K p.1) →
            (⟨x, X x⟩ : TangentBundle I M) ∈ L p.2.2 → ∃ g : M → ℝ,
              ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
                ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  obtain ⟨K, L, hK, hLc, hL0, hiff⟩ := exists_isCompact_forall_ne_zero_iff_forall_mapsTo (I := I)
    (M := M)
  refine ⟨K, L, hK, hLc, hL0, ?_⟩
  ext X
  simp only [mem_ofPred_eq, mem_iInter]
  exact hiff X (X.contMDiff.of_le (by exact_mod_cast hk)) fun t x ↦ ∃ g : M → ℝ,
    ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
      ¬(returnDerivative X g t x).HasEigenvalue 1

/-- **Nondegeneracy of all nonstationary closed orbits is a `Gδ` condition on `C^k` vector
fields.** Let `M` be a σ-compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, which need not be compact, `k ≥ 1`, and give the `C^k` vector fields
on `M` the frame topology of any covering system of smooth frames. The `C^k` vector fields `X` such
that every closed orbit of `X` through a point `x` with `X x ≠ 0`, at every positive return time in
the flow domain, so with all its multiple covers, is nondegenerate form a `Gδ` set. The zeros of
`X` are unrestricted. -/
theorem isGδ_setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsGδ {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0,
      (t, x) ∈ flowDomain X → flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  obtain ⟨K, L, hK, hLc, -, hset⟩ :=
    exists_isCompact_setOf_forall_ne_zero_eq_iInter (I := I) (M := M) k hk
  rw [hset]
  exact IsGδ.iInter_of_isOpen fun p ↦
    isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk hcover
      (hK p.1) (hLc p.2.2).isClosed p.2.1

/-- **The closed-return genericity theorem reduces to the density of compact windows.** Let `M` be
a σ-compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real space,
which need not be compact, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology of
any covering system of smooth frames. The `C^k` vector fields all of whose nonstationary closed
orbits, multiple covers included, are nondegenerate form a residual set if and only if, for every
compact set `K`, every closed set `L` of nonzero tangent vectors and every `A`, the vector fields
whose closed orbits contained in `K`, with return time in `(0, A]` and velocity in `L`, are
nondegenerate form a dense set. -/
theorem setOf_forall_ne_zero_not_hasEigenvalue_returnDerivative_mem_residual_iff (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    letI := frameTopology (I := I) (n := k) e U hU
    {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, X x ≠ 0 → ∀ t > 0,
      (t, x) ∈ flowDomain X → flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} ∈
        residual Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ ↔
      ∀ K : Set M, IsCompact K → ∀ L : Set (TangentBundle I M), IsClosed L →
        L ⊆ zeroSectionCompl E (TangentSpace (M := M) I) → ∀ A : ℝ,
          Dense {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A,
            flowOf X t x = x → MapsTo (fun s ↦ flowOf X s x) (Icc 0 t) K →
              (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
                mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  let := frameTopology (I := I) (n := k) e U hU
  have hk' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  constructor
  · -- Each window contains the residual set, and the space of sections is a Baire space.
    intro h K hK L _ hL0 A
    have := baireSpace_frameTopology (I := I) (n := k) e U hU hcover
    refine dense_of_mem_residual (mem_of_superset h fun X hX x t ht hper hmaps hxL ↦ ?_)
    exact hX x ((mem_zeroSectionCompl (F := E) (E := TangentSpace (M := M) I)).1 (hL0 hxL)) t
      ht.1 (mem_flowDomain_of_mapsTo (X.contMDiff.of_le hk') hK ht.1.le hmaps) hper
  · -- Countably many open dense windows cut out the set.
    intro h
    obtain ⟨K, L, hK, hLc, hL0, hset⟩ :=
      exists_isCompact_setOf_forall_ne_zero_eq_iInter (I := I) (M := M) k hk
    rw [hset]
    exact countable_iInter_mem.2 fun p ↦ residual_of_dense_open
      (isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk
        hcover (hK p.1) (hLc p.2.2).isClosed p.2.1)
      (h _ (hK p.1) _ (hLc p.2.2).isClosed (hL0 p.2.2) p.2.1)

end SigmaCompact

section Compact

variable [CompactSpace M]

section FiniteAtlas

variable {k : ℕ} {ι : Type*} [Fintype ι]
  {e : ι → Trivialization E (π E (TangentSpace (M := M) I))}
  [∀ i, MemTrivializationAtlas (e i)]
  {U : ι → Opens M} {hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet}
  {c : ∀ i, U i} {K : ∀ i, Compacts (extChartAt I (c i)).target}
  (hK : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
    ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))

include hK

/-- The closed-orbit solutions of `X₀` in a compact window `S` that are all nondegenerate stay
nondegenerate for every `C^k` vector field `X` near `X₀` (`k ≥ 1`) in a finite-atlas `C^k`
norm. -/
private theorem eventually_forall_not_hasEigenvalue_returnDerivative_finiteAtlas (hk : 1 ≤ k)
    {S : Set (ℝ × M)} (hS : IsCompact S) {X₀ : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯}
    (hX₀ : ∀ x ∈ S, flowOf X₀ x.1 x.2 = x.2 → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧
      mvfderiv I g x.2 (X₀ x.2) ≠ 0 ∧ ¬(returnDerivative X₀ g x.1 x.2).HasEigenvalue 1) :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
    ∀ᶠ X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ in 𝓝 X₀, ∀ x ∈ S, flowOf X x.1 x.2 = x.2 →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧ mvfderiv I g x.2 (X x.2) ≠ 0 ∧
        ¬(returnDerivative X g x.1 x.2).HasEigenvalue 1 := by
  let := finiteAtlasNormedAddCommGroup (𝕜 := ℝ) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := ℝ) k e U hU hK
  have := completeSpace_finiteAtlas (𝕜 := ℝ) k e U hU hK
  filter_upwards [eventually_subset_flowDomain_and_forall_not_hasEigenvalue_returnDerivative
    (v := fun (X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯) x ↦ X x)
    ((contMDiff_totalSpace_eval_finiteAtlas k e U hU hK).of_le (by exact_mod_cast hk)) hS
    (fun z _ ↦ (isCompleteVectorField_of_compactSpace
      (X₀.contMDiff.of_le (by exact_mod_cast hk))).mem_flowDomain z.1 z.2) hX₀] with X hX
  exact hX.2

end FiniteAtlas

variable (k : ℕ) {κ : Type*} (e : κ → Trivialization E (π E (TangentSpace (M := M) I)))
  [∀ j, MemTrivializationAtlas (e j)]
  (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)

/-- **Nondegeneracy of the closed orbits in a compact window is open in the space of `C^k` vector
fields.** Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology
of any covering system of smooth frames, which is the topology of every finite-atlas `C^k` norm.
For every compact set `S` of pairs `(t, x)`, the `C^k` vector fields `X` such that every
closed-orbit solution `flowOf X t x = x` with `(t, x) ∈ S` is nondegenerate at return time `t` for
some transverse section form an open set. -/
theorem isOpen_setOf_forall_not_hasEigenvalue_returnDerivative (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) {S : Set (ℝ × M)} (hS : IsCompact S) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x ∈ S, flowOf X x.1 x.2 = x.2 →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧ mvfderiv I g x.2 (X x.2) ≠ 0 ∧
        ¬(returnDerivative X g x.1 x.2).HasEigenvalue 1} := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  -- The frame topology is that of the norm of a finite chart-frame atlas.
  obtain ⟨N, r, c, K, hK⟩ := exists_finite_compact_chart_cover_of_opens_cover (I := I) U hcover
  rw [← frameTopology_eq_of_extChartAt_interior_cover (n := k) (fun i ↦ e (r i))
    (fun i ↦ U (r i)) (fun i ↦ hU (r i)) hK e U hU hcover, @isOpen_iff_mem_nhds]
  exact fun _ hX₀ ↦ eventually_forall_not_hasEigenvalue_returnDerivative_finiteAtlas hK hk hS hX₀

/-- **Nondegeneracy of the closed orbits with velocity in a closed set is open in the space of
`C^k` vector fields.** Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology
of any covering system of smooth frames. For every closed set `L` of tangent vectors and every `A`,
the `C^k` vector fields `X` such that every closed orbit of `X` with return time in `(0, A]`,
multiple covers included, through a point `x` with velocity `X x ∈ L` is nondegenerate form an open
set. No condition on the zeros of `X` is imposed. -/
theorem isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) {L : Set (TangentBundle I M)} (hL : IsClosed L) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x, ∀ t ∈ Ioc 0 A, flowOf X t x = x →
      (⟨x, X x⟩ : TangentBundle I M) ∈ L → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
        mvfderiv I g x (X x) ≠ 0 ∧ ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  -- This is the window of the closed orbits contained in `M`.
  convert isOpen_setOf_forall_mapsTo_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk
    hcover isCompact_univ hL A using 1
  ext X
  exact ⟨fun h x t ht hper _ hxL ↦ h x t ht hper hxL,
    fun h x t ht hper hxL ↦ h x t ht hper (mapsTo_univ _ _) hxL⟩

/-- **Nondegeneracy of the closed orbits of bounded period is open in the space of `C^k` vector
fields.** Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a
finite-dimensional real space, `k ≥ 1`, and give the `C^k` vector fields on `M` the frame topology
of any covering system of smooth frames. For every compact set `K ⊆ M` and every `A`, the `C^k`
vector fields `X` such that every closed orbit through a point of `K` with return time in `(0, A]`,
multiple covers included, is nondegenerate form an open set. For `A > 0` such a field has no zero
on `K`. -/
theorem isOpen_setOf_forall_not_hasEigenvalue_returnDerivative_period_le (hk : 1 ≤ k)
    (hcover : ∀ y : M, ∃ j, y ∈ U j) {K : Set M} (hK : IsCompact K) (A : ℝ) :
    letI := frameTopology (I := I) (n := k) e U hU
    IsOpen {X : Cₛ^k⟮I; E, TangentSpace (M := M) I⟯ | ∀ x ∈ K, ∀ t ∈ Ioc 0 A,
      flowOf X t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧ mvfderiv I g x (X x) ≠ 0 ∧
        ¬(returnDerivative X g t x).HasEigenvalue 1} := by
  -- This is the velocity window of the tangent vectors based in `K`.
  convert isOpen_setOf_forall_velocity_mem_not_hasEigenvalue_returnDerivative k e U hU hk hcover
    (hK.isClosed.preimage (FiberBundle.continuous_proj E (TangentSpace (M := M) I))) A using 1
  ext X
  exact ⟨fun h x t ht hper hxK ↦ h x hxK t ht hper, fun h x hxK t ht hper ↦ h x t ht hper hxK⟩

end Compact

end TauCeti
