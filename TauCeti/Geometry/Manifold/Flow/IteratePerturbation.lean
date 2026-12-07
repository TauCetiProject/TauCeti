/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.DilationPerturbation
public import TauCeti.Geometry.Manifold.Flow.Locality
public import TauCeti.Geometry.Manifold.Flow.NondegenerateOrbit
import TauCeti.Dynamics.Flow.PeriodBound
import TauCeti.Geometry.Manifold.Flow.LeastPeriod
import TauCeti.Geometry.Manifold.Flow.RestPoint

/-!
# Making the closed orbits of bounded period near a closed orbit nondegenerate

Let `v` be a smooth vector field on a smooth manifold with finite-dimensional boundaryless model,
and let `p` lie on a closed orbit of `v` of least period `T₀ > 0`. This file shows that a generic
flow-box dilation of `v` near `p` makes every closed orbit near `p` of period at most `B`
nondegenerate, for every bound `B`: the iterates of the orbit through `p` included, and the
closed orbits through points near `p` included. This is the finite-iterate perturbation step of
the Kupka–Smale theorem for nondegenerate closed orbits. It then treats finitely many closed
orbits at once, and all the closed orbits of bounded period through a compact set.

Nondegeneracy of a closed orbit, the absence of the eigenvalue `1` from its linearized return map,
does not pass to its covers: for the linearized return map `-1`, the orbit is nondegenerate but its
double cover is not. Neither does making the orbit through `p` nondegenerate control the closed
orbits near it of period near a multiple of `T₀`, which need not be covers of nearby orbits. The
argument therefore treats every iterate at once.

**Returns of a point of least period.** If `p` returns to itself at time `T₀ > 0` and not before,
its returns to itself at positive times are at the multiples `k T₀`, `k ≠ 0`
(`TauCeti.exists_natCast_mul_eq_of_flowOf_eq`), and a field `w` agreeing with `v` on
`{Φ_t(p) : 0 ≤ t ≤ T₀}` has the same trajectory through `p`
(`TauCeti.flowOf_eq_of_forall_mem_Icc_eq`), so `p` has least period `T₀` for `w` as well.

**The perturbation.** The flow-box dilation `W` of
`TauCeti.exists_contMDiff_countable_setOf_hasEigenvalue_one_pow` vanishes along the orbit of `p`,
so `p` has least period `T₀` for every `v + a • W`, while the linearized return map of `v + a • W`
at time `T₀` is `exp a` times that of `v`. For all but countably many `a`, no positive power of it
has the eigenvalue `1`. For such `a`, the returns of `p` under `v + a • W` are at the times `k T₀`,
where the linearized return map is the `k`-th power of the one at time `T₀`
(`TauCeti.returnDerivative_natCast_mul`), so every return of `p` is nondegenerate. By
`TauCeti.eventually_forall_mem_Ioc_not_hasEigenvalue_returnDerivative`, every closed orbit of
`v + a • W` of period at most `B` through a point near `p` is then nondegenerate
(`TauCeti.exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul`).

**Finitely many orbits.** For finitely many pairwise distinct closed orbits of least periods
`T i`, through points `p i`, the dilations `W i` at the points `p i` can be chosen with supports
avoiding the other orbits, which are compact. Their sum `W` vanishes along every orbit, and near
the orbit of `p j` the field `v + a • W` is `v + a • W j`, so the linearized return maps of the two
fields at `p j` agree (`TauCeti.returnDerivative_eq_of_eqOn`). The bad parameters of the sum are
the countable union of those of the `W i`. The returns of a point `q` of the orbit of `p j` are
returns of `p j`, with conjugate linearized return maps
(`TauCeti.hasEigenvalue_returnDerivative_iff`), so the closed orbits of period at most `B` near
every point of every orbit become nondegenerate
(`TauCeti.exists_contMDiff_forall_eventually_not_hasEigenvalue_returnDerivative_add_smul`).

**A compact window.** Let `K` be a compact set such that every return of a point of `K` to itself
at a time in `(0, A]` is nondegenerate. The field has no zero on `K`, so these return times are at
least some `ε > 0`, and the closed orbits through `K` of period at most `A` are those of the
compact window `[ε, A] × K`. There they are finitely many
(`TauCeti.exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd`), each with a least period, and
the previous step applies to them
(`TauCeti.exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul_of_isCompact`).
The perturbed field keeps these orbits, and makes all their covers up to any period `B`
nondegenerate, which the hypothesis does not give beyond the period `A`. In the induction of the
Kupka–Smale theorem on the period bound, this is the step that treats the covers of the orbits
already known to be nondegenerate, before the remaining closed orbits, of least period, are treated
by `TauCeti.exists_ae_not_hasEigenvalue_returnDerivative_flowOf_add_of_isCompact`.

## Main results

* `TauCeti.exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul`: a smooth field
  `W`, vanishing outside a compact subset of any prescribed neighbourhood of `p` and along the
  orbit, such that for all but countably many `a` and every `B`, the closed orbits of `v + a • W`
  of period at most `B` through the points near `p` are nondegenerate.
* `TauCeti.exists_contMDiff_forall_eventually_not_hasEigenvalue_returnDerivative_add_smul`: the
  same for finitely many distinct closed orbits at once, near every point of each orbit.
* `TauCeti.exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul_of_isCompact`:
  if the closed orbits through a compact set `K` of period at most `A` are nondegenerate, a single
  generic dilation keeps them and makes the closed orbits of period at most `B` near them
  nondegenerate, for every `B`.

## References

* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3, §§3–4
  (the Kupka–Smale theorem).
-/

public section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M]

section Perturbation

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] {T₀ : ℝ}

/-- **The closed orbits of bounded period near a closed orbit become nondegenerate under a generic
flow-box dilation.** Let `v` be a smooth vector field on a smooth manifold with finite-dimensional
boundaryless model, with a closed orbit through `p` of least period `T₀ > 0`. For every
neighbourhood `N` of `p` there are a smooth vector field `W`, vanishing outside a compact subset of
`N` and along the orbit, and a countable set `C` of reals, such that for every `a ∉ C` and every
bound `B`: for `z` near `p`, every return of `z` to itself under `v + a • W` at a time
`t ∈ (0, B]` is nondegenerate, for every section transverse to `v + a • W` at `z`. This includes
the covers of the orbit through `p`, of period `k * T₀ ≤ B`. -/
theorem exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul
    {v : (x : M) → TangentSpace I x} {p : M}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT₀ : 0 < T₀) (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧ (∀ t ∈ Icc 0 T₀, W (flowOf v t p) = 0) ∧
      ∃ C : Set ℝ, C.Countable ∧ ∀ a ∉ C, ∀ B : ℝ, ∀ᶠ z in 𝓝 p, ∀ t ∈ Ioc 0 B,
        (t, z) ∈ flowDomain (v + a • W) → flowOf (v + a • W) t z = z →
        ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g z → mvfderiv I g z ((v + a • W) z) ≠ 0 →
          ¬(returnDerivative (v + a • W) g t z).HasEigenvalue 1 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  obtain ⟨W, hW, hWK, hWorb, hWa, hcount⟩ :=
    exists_contMDiff_countable_setOf_hasEigenvalue_one_pow hv hT₀ hP hp hmin hN
  have hvp : v p ≠ 0 := apply_ne_zero_of_forall_flowOf_ne hv1 hT₀ hmin
  obtain ⟨g, hg, hgv⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) hvp 1
  refine ⟨W, hW, hWK, hWorb, _, hcount g hg hgv, fun a ha B ↦ ?_⟩
  have hV : CMDiff 1 (fun x ↦ (⟨x, (v + a • W) x⟩ : TangentBundle I M)) :=
    (hv.add_section hW.const_smul_section).of_le (by simp)
  obtain ⟨hPV, hpV⟩ := hWa a
  -- Since `W` vanishes along the orbit, `p` has the same trajectory, of least period `T₀`.
  have hVorb : ∀ s ∈ Icc 0 T₀, (v + a • W) (flowOf v s p) = v (flowOf v s p) := fun s hs ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, hWorb s hs, smul_zero, add_zero]
  have hWp : W p = 0 := by
    have h := hWorb 0 ⟨le_rfl, hT₀.le⟩
    rwa [flowOf_zero] at h
  have hVp : (v + a • W) p = v p := by
    simp only [Pi.add_apply, Pi.smul_apply, hWp, smul_zero, add_zero]
  have hminV : ∀ t ∈ Ioo 0 T₀, flowOf (v + a • W) t p ≠ p := fun t ht ↦ by
    rw [(flowOf_eq_of_forall_mem_Icc_eq hv1 hV hT₀ hP hp hVorb t).2]
    exact hmin t ht
  have hgV : mvfderiv I g p ((v + a • W) p) ≠ 0 := by rwa [hVp]
  -- Every return of `p` is at a time `k * T₀`, where the linearized return map is the `k`-th power
  -- of the one at time `T₀`, which has no eigenvalue `1` since `a ∉ C`.
  refine eventually_forall_mem_Ioc_not_hasEigenvalue_returnDerivative hV
    (fun t _ ↦ mem_flowDomain_of_flowOf_eq_of_ne_zero hV hPV hpV hT₀.ne' t)
    fun t ht htp ↦ ⟨g, hg, hgV, ?_⟩
  obtain ⟨k, hk, rfl⟩ := exists_natCast_mul_eq_of_flowOf_eq hV hT₀ hPV hpV hminV ht.1 htp
  rw [returnDerivative_natCast_mul hV hPV hpV hg hgV hk]
  exact fun h ↦ ha ⟨k, hk, h⟩

omit [IsManifold I ∞ M] in
/-- **Nondegeneracy near an orbit from a field agreeing with the given one near it.** Let `p` lie
on a closed orbit of `V` of least period `T > 0`, and let `w` agree with `V` on an open set
containing the orbit. If no positive power of the linearized return map of `w` at `p` at time `T`
has the eigenvalue `1`, then for every point `q` of the orbit, every closed orbit of `V` of period
at most `B` through a point near `q` is nondegenerate. -/
private theorem eventually_not_hasEigenvalue_returnDerivative_of_eqOn [IsManifold I 1 M]
    {V w : (x : M) → TangentSpace I x} (hV : CMDiff 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
    (hw : CMDiff 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M))) {U : Set M} (hU : IsOpen U)
    (hVw : EqOn w V U) {T : ℝ} {p : M} (hT : 0 < T) (hP : (T, p) ∈ flowDomain V)
    (hp : flowOf V T p = p) (hmin : ∀ t ∈ Ioo 0 T, flowOf V t p ≠ p) (hpU : ∀ t, flowOf V t p ∈ U)
    {g : M → ℝ} (hg : ContMDiffAt I 𝓘(ℝ) 1 g p) (hgV : mvfderiv I g p (V p) ≠ 0)
    (hpow : ∀ m ≠ 0, ¬(returnDerivative w g T p ^ m).HasEigenvalue 1) (B s : ℝ) :
    ∀ᶠ z in 𝓝 (flowOf V s p), ∀ t ∈ Ioc 0 B, (t, z) ∈ flowDomain V → flowOf V t z = z →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g z → mvfderiv I g z (V z) ≠ 0 →
        ¬(returnDerivative V g t z).HasEigenvalue 1 := by
  have hdom := mem_flowDomain_of_flowOf_eq_of_ne_zero hV hP hp hT.ne'
  have hret : returnDerivative w g T p = returnDerivative V g T p :=
    returnDerivative_eq_of_eqOn hV hw hU hVw hP (fun t _ ↦ hpU t) (by rwa [hp]) (by rwa [hp])
  -- Every return of a point of the orbit is a return of `p`, at a multiple `k * T` of the least
  -- period, where the linearized return map is a power of the one at time `T`.
  refine eventually_forall_mem_Ioc_not_hasEigenvalue_returnDerivative hV
    (fun t _ ↦ (mem_flowDomain_flowOf_iff hV (hdom s)).2 (hdom _)) fun t ht hqt ↦ ?_
  have hpt := flowOf_eq_self_of_flowOf_flowOf_eq hV hP hp hT.ne' hqt
  have hVq : V (flowOf V s p) ≠ 0 := apply_ne_zero_of_forall_flowOf_ne hV hT
    fun r hr hr' ↦ hmin r hr (flowOf_eq_self_of_flowOf_flowOf_eq hV hP hp hT.ne' hr')
  obtain ⟨g', hg', hg'v⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) hVq 1
  refine ⟨g', hg', hg'v, ?_⟩
  rw [← hasEigenvalue_returnDerivative_iff hV (hdom s) rfl (hdom t) hpt hg hgV hg' hg'v]
  obtain ⟨k, hk, rfl⟩ := exists_natCast_mul_eq_of_flowOf_eq hV hT hP hp hmin ht.1 hpt
  rw [returnDerivative_natCast_mul hV hP hp hg hgV hk, ← hret]
  exact hpow k hk

omit [IsManifold I ∞ M] in
/-- A neighbourhood of a point `p i` of one of finitely many pairwise distinct closed orbits
contains a neighbourhood avoiding all the other orbits. -/
private theorem inter_mem_nhds_forall_ne_flowOf [IsManifold I 1 M] {ι : Type*} [Finite ι]
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {p : ι → M} {T : ι → ℝ} (hT : ∀ i, 0 < T i) (hP : ∀ i, (T i, p i) ∈ flowDomain v)
    (hp : ∀ i, flowOf v (T i) (p i) = p i) (hdisj : Pairwise fun i j ↦ ∀ s, flowOf v s (p i) ≠ p j)
    {N : Set M} {i : ι} (hN : N ∈ 𝓝 (p i)) :
    N ∩ {x | ∀ j, j ≠ i → ∀ s, flowOf v s (p j) ≠ x} ∈ 𝓝 (p i) := by
  refine inter_mem hN (eventually_all.2 fun j ↦ ?_)
  by_cases hji : j = i
  · exact Eventually.of_forall fun _ h ↦ absurd hji h
  -- The orbit of `p j` is the compact image of a period, and does not contain `p i`.
  have hdom := mem_flowDomain_of_flowOf_eq_of_ne_zero hv (hP j) (hp j) (hT j).ne'
  have hO : IsClosed ((fun t ↦ flowOf v t (p j)) '' Icc 0 (T j)) :=
    (isCompact_Icc.image <| continuous_iff_continuousAt.2 fun t ↦
      (mdifferentiableAt_flowOf_prod hv (hdom t)).continuousAt.comp
        (f := fun s : ℝ ↦ (s, p j)) (continuous_id.prodMk continuous_const).continuousAt).isClosed
  refine mem_of_superset (hO.isOpen_compl.mem_nhds fun ⟨t, _, ht⟩ ↦ hdisj hji t ht)
    fun x hx _ s hs ↦ hx ?_
  obtain ⟨r, hr, hrs⟩ := exists_mem_Icc_flowOf_eq hv (hT j) (hP j) (hp j) s
  exact ⟨r, hr, hrs.trans hs⟩

/-- **The closed orbits of bounded period near finitely many closed orbits become nondegenerate
under one generic flow-box dilation.** Let `v` be a smooth vector field on a smooth manifold with
finite-dimensional boundaryless model, and let `p i`, for `i` in a finite type, lie on pairwise
distinct closed orbits of `v` of least periods `T i > 0`. For every neighbourhood `N` of the points
`p i` there are a smooth vector field `W`, vanishing outside a compact subset of `N` and along each
of the orbits, and a countable set `C` of reals, such that for every `a ∉ C` and every bound `B`:
for each point `q` of each of the orbits and for `z` near `q`, every return of `z` to itself under
`v + a • W` at a time `t ∈ (0, B]` is nondegenerate, for every section transverse to `v + a • W` at
`z`. This includes the covers of the orbits, of periods `k * T i ≤ B`. -/
theorem exists_contMDiff_forall_eventually_not_hasEigenvalue_returnDerivative_add_smul
    {ι : Type*} [Finite ι] {v : (x : M) → TangentSpace I x} {p : ι → M} {T : ι → ℝ}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hT : ∀ i, 0 < T i) (hP : ∀ i, (T i, p i) ∈ flowDomain v)
    (hp : ∀ i, flowOf v (T i) (p i) = p i)
    (hmin : ∀ i, ∀ t ∈ Ioo 0 (T i), flowOf v t (p i) ≠ p i)
    (hdisj : Pairwise fun i j ↦ ∀ s, flowOf v s (p i) ≠ p j) {N : Set M}
    (hN : ∀ i, N ∈ 𝓝 (p i)) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) ∧
      (∃ K ⊆ N, IsCompact K ∧ ∀ x ∉ K, W x = 0) ∧ (∀ i s, W (flowOf v s (p i)) = 0) ∧
      ∃ C : Set ℝ, C.Countable ∧ ∀ a ∉ C, ∀ B : ℝ, ∀ i s,
        ∀ᶠ z in 𝓝 (flowOf v s (p i)), ∀ t ∈ Ioc 0 B,
          (t, z) ∈ flowDomain (v + a • W) → flowOf (v + a • W) t z = z →
          ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g z → mvfderiv I g z ((v + a • W) z) ≠ 0 →
            ¬(returnDerivative (v + a • W) g t z).HasEigenvalue 1 := by
  classical
  have := Fintype.ofFinite ι
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  -- Each point `p i` has a neighbourhood avoiding the other orbits, which carries a dilation.
  choose W hW hKex hWorb _hWa hcount using fun i ↦
    exists_contMDiff_countable_setOf_hasEigenvalue_one_pow hv (hT i) (hP i) (hp i) (hmin i)
      (inter_mem_nhds_forall_ne_flowOf hv1 hT hP hp hdisj (hN i))
  choose K hKN hK hWK using hKex
  choose g hg hgv using fun i ↦ exists_contMDiffAt_mvfderiv_ne_zero (I := I)
    (apply_ne_zero_of_forall_flowOf_ne hv1 (hT i) (hmin i)) 1
  -- Each `W i` vanishes along its own orbit by construction, and along the others since its
  -- support avoids them.
  have hWorb' i j s : W i (flowOf v s (p j)) = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨r, hr, hrs⟩ := exists_mem_Icc_flowOf_eq hv1 (hT i) (hP i) (hp i) s
      exact hrs ▸ hWorb i r hr
    · exact hWK i _ fun h ↦ (hKN i h).2 j hij.symm s rfl
  have hW' : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, ∑ i, W i x⟩ : TangentBundle I M)) :=
    ContMDiff.sum_section fun i _ ↦ hW i
  refine ⟨fun x ↦ ∑ i, W i x, hW', ⟨⋃ i, K i, iUnion_subset fun i ↦ (hKN i).trans
    inter_subset_left, isCompact_iUnion hK, fun x hx ↦ Finset.sum_eq_zero fun i _ ↦
      hWK i x fun h ↦ hx (mem_iUnion_of_mem i h)⟩, fun j s ↦ Finset.sum_eq_zero fun i _ ↦
      hWorb' i j s, ⋃ i, {a : ℝ | ∃ m ≠ 0,
      (returnDerivative (v + a • W i) (g i) (T i) (p i) ^ m).HasEigenvalue 1},
    countable_iUnion fun i ↦ hcount i (g i) (hg i) (hgv i), fun a ha B j s ↦ ?_⟩
  set V : (x : M) → TangentSpace I x := v + a • fun x ↦ ∑ i, W i x
  have hV : CMDiff 1 (fun x ↦ (⟨x, V x⟩ : TangentBundle I M)) :=
    (hv.add_section hW'.const_smul_section).of_le (by simp)
  -- `V` agrees with `v` along the orbit of `p j`, so it has the same trajectory there.
  have htraj := flowOf_eq_of_forall_mem_Icc_eq hv1 hV (hT j) (hP j) (hp j) fun t _ ↦ by
    simp only [V, Pi.add_apply, Pi.smul_apply, Finset.sum_eq_zero fun i _ ↦ hWorb' i j t,
      smul_zero, add_zero]
  -- Near the orbit of `p j`, outside the supports of the other `W i`, the field is `v + a • W j`.
  have hVU : EqOn (v + a • W j) V (⋃ i ∈ ({j}ᶜ : Set ι), K i)ᶜ := fun x hx ↦ by
    have h0 : ∀ i ∈ Finset.univ, i ≠ j → W i x = 0 := fun i _ hij ↦
      hWK i x fun h ↦ hx (mem_biUnion (mem_compl_singleton_iff.2 hij) h)
    -- Unfold the local definition `V` and beta-reduce the summed field at `x`.
    change v x + a • W j x = v x + a • (∑ i, W i x)
    rw [Finset.sum_eq_single j h0 (fun h ↦ absurd (Finset.mem_univ j) h)]
  have hWp i : W i (p j) = 0 := (flowOf_zero v (p j)) ▸ hWorb' i j 0
  rw [show flowOf v s (p j) = flowOf V s (p j) from ((htraj s).2).symm]
  refine eventually_not_hasEigenvalue_returnDerivative_of_eqOn hV
    ((hv.add_section (hW j).const_smul_section).of_le (by simp))
    ((toFinite _).isCompact_biUnion fun i _ ↦ hK i).isClosed.isOpen_compl hVU (hT j) (htraj _).1
    ((htraj _).2.trans (hp j)) (fun t ht ↦ by rw [(htraj t).2]; exact hmin j t ht) (fun t h ↦ ?_)
    (hg j) (by simpa [V, hWp] using hgv j) (fun m hm h ↦ ha (mem_iUnion.2 ⟨j, m, hm, h⟩)) B s
  obtain ⟨i, hij, hi⟩ := mem_iUnion₂.1 h
  exact (hKN i hi).2 j (mem_compl_singleton_iff.1 hij).symm t (htraj t).2.symm

omit [IsManifold I ∞ M] in
/-- **Finitely many closed orbits of bounded period through a compact set.** If every return of a
point of the compact set `K` to itself at a time in `(0, A]`, with `A > 0`, is nondegenerate,
there are finitely many points `p` of `K` with least periods `T ∈ (0, A]`, on pairwise distinct
orbits, such that every point of `K` returning to itself at a time in `(0, A]` lies on one of
their orbits. -/
private theorem exists_finset_forall_flowOf_eq_of_isCompact [IsManifold I 1 M]
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) {A : ℝ} (hA : 0 < A)
    (hdom : ∀ x ∈ K, ∀ t ∈ Icc 0 A, (t, x) ∈ flowDomain v)
    (hnd : ∀ x ∈ K, ∀ t ∈ Ioc 0 A, flowOf v t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
      mvfderiv I g x (v x) ≠ 0 ∧ ¬(returnDerivative v g t x).HasEigenvalue 1) :
    ∃ F : Finset (ℝ × M), (∀ y ∈ F, y.1 ∈ Ioc 0 A ∧ y.2 ∈ K ∧ flowOf v y.1 y.2 = y.2 ∧
      ∀ t ∈ Ioo 0 y.1, flowOf v t y.2 ≠ y.2) ∧
      (∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → ∀ s, flowOf v s y.2 ≠ y'.2) ∧
      ∀ x ∈ K, ∀ t ∈ Ioc 0 A, flowOf v t x = x → ∃ y ∈ F, ∃ r, flowOf v r y.2 = x := by
  classical
  -- A zero of `v` returns to itself at every time, with no transverse section.
  have hK0 : ∀ x ∈ K, v x ≠ 0 := fun x hx h0 ↦ by
    obtain ⟨g, -, hgv, -⟩ := hnd x hx A ⟨hA, le_rfl⟩ (flowOf_eq_self_of_eq_zero hv h0 A)
    exact hgv (by rw [h0, map_zero])
  -- The return times through `K` are at least some `ε > 0`, so the closed orbits through `K` of
  -- period at most `A` are those of the compact window `[ε, A] × K`, where they are finitely many.
  obtain ⟨ε, hε, hεK⟩ := exists_pos_eventually_period_le_of_isCompact_of_locally hK
    (P := fun x T ↦ (T, x) ∈ flowDomain v ∧ flowOf v T x = x) fun x hx ↦ by
      obtain ⟨ε, hε, U, hU, h⟩ := exists_pos_period_le_nhds_flowOf hv (hK0 x hx)
      exact ⟨ε, hε, U, hU, fun y hy T hT hyT ↦ h y hy T hT hyT.1 hyT.2⟩
  replace hεK x hx T hT hd hp := hεK.self_of_nhdsSet x hx T hT ⟨hd, hp⟩
  have hSD : Icc ε A ×ˢ K ⊆ flowDomain v := fun z hz ↦
    hdom z.2 hz.2 z.1 ⟨hε.le.trans hz.1.1, hz.1.2⟩
  obtain ⟨F, hFS, hF⟩ := exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd hv
    (isCompact_Icc.prod hK) hSD fun z hz hzz ↦ hnd z.2 hz.2 z.1 ⟨hε.trans_le hz.1.1, hz.1.2⟩ hzz
  -- Choose one representative, with its least period, for each orbit image.
  have hrep (y : ℝ × M) (hy : y ∈ F) : ∃ T ∈ Ioc 0 A, flowOf v T y.2 = y.2 ∧
      ∀ t ∈ Ioo 0 T, flowOf v t y.2 ≠ y.2 := by
    obtain ⟨T, hT, hTy, hmin⟩ := exists_mem_Ioc_forall_mem_Ioo_flowOf_ne hv
      (hε.trans_le (hFS y hy).1.1.1) (hSD (hFS y hy).1) (hFS y hy).2 (hK0 _ (hFS y hy).1.2)
    exact ⟨T, ⟨hT.1, hT.2.trans (hFS y hy).1.1.2⟩, hTy, hmin⟩
  let ι := ↥(F.image fun y : ℝ × M ↦ range fun r ↦ flowOf v r y.2)
  choose y hyF hyo using fun o : ι ↦ Finset.mem_image.1 o.property
  choose T hT hTp hTmin using fun o ↦ hrep (y o) (hyF o)
  refine ⟨Finset.univ.image fun o ↦ (T o, (y o).2), ?_, ?_, fun x hx t ht hxx ↦ ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ o rfl
    exact ⟨hT o, (hFS _ (hyF o)).1.2, hTp o, hTmin o⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ o rfl _ o' rfl hoo' s hs
    refine hoo' (congrArg (fun o : ι ↦ (T o, (y o).2)) (Subtype.ext ?_))
    exact (hyo o).symm.trans ((range_flowOf_eq_of_flowOf_eq hv (hSD (hFS _ (hyF o)).1)
      (hFS _ (hyF o)).2 (hε.trans_le (hFS _ (hyF o)).1.1.1).ne' hs).symm.trans (hyo o'))
  · obtain ⟨y', hy'F, -, s, -, hsx⟩ := hF (t, x)
      ⟨⟨hεK x hx t ht.1 (hdom x hx t (Ioc_subset_Icc_self ht)) hxx, ht.2⟩, hx⟩ hxx
    let o : ι := ⟨_, Finset.mem_image_of_mem _ hy'F⟩
    have hxo : x ∈ range fun r ↦ flowOf v r (y o).2 := by
      rw [hyo o]
      exact ⟨s, hsx⟩
    obtain ⟨r, hr⟩ := hxo
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ o), r, hr⟩

/-- **The covers of the short closed orbits through a compact set become nondegenerate under one
generic flow-box dilation.** Let `v` be a smooth vector field on a smooth manifold with
finite-dimensional boundaryless model, let `K` be a compact set and `A` a time such that the
trajectories of the points of `K` are defined on `[0, A]`, and suppose that every return of a
point of `K` to itself at a time in `(0, A]` is nondegenerate. Let `N` be a neighbourhood of each
point of `K` returning to itself at a time in `(0, A]`. Then there are a smooth vector field `W`,
vanishing outside a compact subset of `N` and along each of these closed orbits, and a countable
set `C` of reals, such that for every `a ∉ C` and every bound `B`: for each point `x` of `K`
returning to itself at a time in `(0, A]` and for `z` near `x`, every return of `z` to itself under
`v + a • W` at a time `t ∈ (0, B]` is nondegenerate, for every section transverse to `v + a • W` at
`z`. So the closed orbits through `K` of period at most `A` stay closed orbits of `v + a • W`, now
with all their covers up to period `B` nondegenerate, and no other closed orbit of period at most
`B` passes near them. -/
theorem exists_contMDiff_eventually_not_hasEigenvalue_returnDerivative_add_smul_of_isCompact
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {K : Set M} (hK : IsCompact K) {A : ℝ}
    (hdom : ∀ x ∈ K, ∀ t ∈ Icc 0 A, (t, x) ∈ flowDomain v)
    (hnd : ∀ x ∈ K, ∀ t ∈ Ioc 0 A, flowOf v t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
      mvfderiv I g x (v x) ≠ 0 ∧ ¬(returnDerivative v g t x).HasEigenvalue 1)
    {N : Set M} (hN : ∀ x ∈ K, ∀ t ∈ Ioc 0 A, flowOf v t x = x → N ∈ 𝓝 x) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, W x⟩ : TangentBundle I M)) ∧
      (∃ K' ⊆ N, IsCompact K' ∧ ∀ x ∉ K', W x = 0) ∧
      (∀ x ∈ K, ∀ t ∈ Ioc 0 A, flowOf v t x = x → ∀ s, W (flowOf v s x) = 0) ∧
      ∃ C : Set ℝ, C.Countable ∧ ∀ a ∉ C, ∀ B : ℝ, ∀ x ∈ K, ∀ t ∈ Ioc 0 A, flowOf v t x = x →
        ∀ᶠ z in 𝓝 x, ∀ t' ∈ Ioc 0 B, (t', z) ∈ flowDomain (v + a • W) →
          flowOf (v + a • W) t' z = z → ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g z →
            mvfderiv I g z ((v + a • W) z) ≠ 0 →
              ¬(returnDerivative (v + a • W) g t' z).HasEigenvalue 1 := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le (by simp)
  rcases le_or_gt A 0 with hA | hA
  · -- No return time lies in `(0, A]`, and the field of the empty family of orbits does.
    obtain ⟨W, hW, hWK, -⟩ :=
      exists_contMDiff_forall_eventually_not_hasEigenvalue_returnDerivative_add_smul
        (ι := Empty) (p := Empty.elim) (T := Empty.elim) hv (fun i ↦ i.elim) (fun i ↦ i.elim)
        (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (N := N) fun i ↦ i.elim
    exact ⟨W, hW, hWK, fun x _ t ht ↦ absurd (ht.1.trans_le ht.2) hA.not_gt, ∅,
      countable_empty, fun a _ B x _ t ht ↦ absurd (ht.1.trans_le ht.2) hA.not_gt⟩
  obtain ⟨F, hF, hdisj, hrep⟩ := exists_finset_forall_flowOf_eq_of_isCompact hv1 hK hA hdom hnd
  have hdomy (y : F) := mem_flowDomain_of_flowOf_eq_of_ne_zero hv1
    (hdom _ (hF _ y.property).2.1 _ (Ioc_subset_Icc_self (hF _ y.property).1))
    (hF _ y.property).2.2.1 (hF _ y.property).1.1.ne'
  obtain ⟨W, hW, hWK, hWorb, C, hC, hgood⟩ :=
    exists_contMDiff_forall_eventually_not_hasEigenvalue_returnDerivative_add_smul
      (p := fun y : F ↦ y.val.2) (T := fun y : F ↦ y.val.1) hv (fun y ↦ (hF _ y.property).1.1)
      (fun y ↦ hdomy y _) (fun y ↦ (hF _ y.property).2.2.1) (fun y ↦ (hF _ y.property).2.2.2)
      (fun y y' hyy' ↦ hdisj _ y.property _ y'.property (Subtype.coe_ne_coe.2 hyy'))
      fun y ↦ hN _ (hF _ y.property).2.1 _ (hF _ y.property).1 (hF _ y.property).2.2.1
  refine ⟨W, hW, hWK, fun x hx t ht hxx s ↦ ?_, C, hC, fun a ha B x hx t ht hxx ↦ ?_⟩
  · obtain ⟨y, hy, r, rfl⟩ := hrep x hx t ht hxx
    rw [(flowOf_add hv1 (hdomy ⟨y, hy⟩ r) ((mem_flowDomain_flowOf_iff hv1 (hdomy ⟨y, hy⟩ r)).2
      (hdomy ⟨y, hy⟩ _))).2]
    exact hWorb ⟨y, hy⟩ _
  · obtain ⟨y, hy, r, rfl⟩ := hrep x hx t ht hxx
    exact hgood a ha B ⟨y, hy⟩ r

end Perturbation

end TauCeti
