/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.GroupTheory.CrossedCocycle.Splitting
import TauCeti.Topology.Algebra.Group.DenseExtension
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Separation
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Separation.Connected

/-!
# Extending crossed cocycles from a dense domain

Let `ι : D →* G` be a homomorphism with dense image into a topological group, and let `G` act on a
group `H` through `β : G →* MulAut H` with open kernel. A crossed cocycle on `D` for the action
`β ∘ ι` extends to a locally constant crossed cocycle on `G` as soon as it is trivial on the
preimage of a neighbourhood of `1`. No topology on `H` is used.

Now let `G` be compact, let `H` be a Hausdorff group, and let `D` have a topology of its own such
that every open subgroup of finite index in `D` contains the preimage of a neighbourhood of `1`. The
main example is the Weil group `D` of a field, with its Galois group `G`. Then a continuous crossed
cocycle on `D` extends to a continuous one on `G` if its values lie in a compact totally
disconnected set. So if `H` is totally disconnected, for example a group over an extension of `ℚ_p`,
then the condition for an extension is that the values lie in a compact set. If `H` has no small
subgroups, for example for a group over `ℂ`, and `G` is profinite and acts through a finite
quotient, then it is that there are finitely many values. For the trivial action the crossed
cocycles are homomorphisms, and every continuous homomorphism from `D` to a profinite group extends
to `G`, even if `G` is not compact.

## Main results

* `TauCeti.CrossedCocycle.exists_isLocallyConstant_comap_eq_of_denseRange`: the extension.
* `TauCeti.CrossedCocycle.eq_of_comap_eq_of_denseRange`: a locally constant extension is unique, for
  every action.
* `TauCeti.CrossedCocycle.exists_continuous_comap_eq_of_tendsto`: the extension of a crossed cocycle
  with relatively compact values that is continuous at `1` for the topology induced from `G`.
* `TauCeti.CrossedCocycle.exists_continuous_comap_eq_of_denseRange`: the extension of a crossed
  cocycle with values in a compact totally disconnected set.
* `TauCeti.CrossedCocycle.exists_continuous_comap_eq_iff_isCompact` and
  `TauCeti.CrossedCocycle.exists_continuous_comap_eq_iff_finite`: the criteria for totally
  disconnected coefficients and for coefficients with no small subgroups.
* `DenseRange.exists_continuous_comp_eq`: the extension of a continuous homomorphism to a profinite
  group.
-/

public section

open Filter SemidirectProduct Topology

namespace TauCeti.CrossedCocycle

variable {D G H : Type*} [TopologicalSpace G] [Group H]

/-- Two locally constant crossed cocycles that agree on a dense image are equal. -/
theorem eq_of_comap_eq_of_denseRange [Monoid D] [Monoid G] {β : G →* MulAut H} {ι : D →* G}
    (hι : DenseRange ι) {c c' : CrossedCocycle β} (hc : IsLocallyConstant c)
    (hc' : IsLocallyConstant c') (h : c.comap ι = c'.comap ι) : c = c' :=
  DFunLike.coe_injective <| hc.ext_on hc' hι <| Set.forall_mem_range.2 fun d ↦ by
    simpa using DFunLike.congr_fun h d

/-- **Extension of a crossed cocycle from a dense domain.** Let `ι : D →* G` have dense image, let
`β : G →* MulAut H` have open kernel and let `c` be a crossed cocycle on `D` for `β ∘ ι` which is
trivial on the preimage of a neighbourhood `U` of `1`. Then `c` is the restriction of a locally
constant crossed cocycle on `G`. -/
theorem exists_isLocallyConstant_comap_eq_of_denseRange [Group D] [Group G] [IsTopologicalGroup G]
    {β : G →* MulAut H} {ι : D →* G} (hι : DenseRange ι) (hβ : IsOpen (β.ker : Set G))
    (c : CrossedCocycle (β.comp ι)) {U : Set G} (hU : U ∈ 𝓝 (1 : G))
    (h : ∀ d, ι d ∈ U → c d = 1) :
    ∃ c' : CrossedCocycle β, IsLocallyConstant c' ∧ c'.comap ι = c := by
  -- Extend the lift `d ↦ (c d, β (ι d))` to `H ⋊ MulAut H`. Here `β` is read as `id ∘ β`, which is
  -- `β` by definition, because `toSemidirectHom` and `ofSemidirectHom` ask for a composite.
  let φ : D →* H ⋊[MonoidHom.id (MulAut H)] MulAut H :=
    toSemidirectHom (β := MonoidHom.id (MulAut H)) (η := β.comp ι) c
  obtain ⟨Φ, hΦ, hΦφ⟩ := hι.exists_isOpen_ker_comp_eq φ
    (Filter.inter_mem hU (hβ.mem_nhds (one_mem _))) fun d hd ↦
      SemidirectProduct.ext (by simpa [φ] using h d hd.1) (by simpa [φ] using hd.2)
  have hright : SemidirectProduct.rightHom.comp Φ = β := by
    refine hι.monoidHom_eq_of_comp_eq ?_ hβ ?_
    · exact Subgroup.isOpen_mono (H₁ := Φ.ker)
        (fun x hx ↦ by simp [MonoidHom.mem_ker.1 hx]) hΦ
    · rw [MonoidHom.comp_assoc, hΦφ, rightHom_comp_toSemidirectHom]
  let c' : CrossedCocycle β := ofSemidirectHom Φ hright
  have hc' (g : G) : c' g = (Φ g).left := ofSemidirectHom_apply Φ hright g
  refine ⟨c', ?_, ext fun d ↦ ?_⟩
  · rw [funext hc']
    exact (Φ.isLocallyConstant_of_isOpen_ker hΦ).comp SemidirectProduct.left
  · rw [comap_apply, hc', ← MonoidHom.comp_apply, hΦφ, left_toSemidirectHom]

/-- **Extension of a crossed cocycle with relatively compact values.** Let `ι : D →* G` have dense
image and let `G` act on a Hausdorff group `H` such that `H ⋊ G` is a topological group. A crossed
cocycle on `D` that is continuous at `1` for the topology induced by `ι`, and whose values lie in a
compact set, is the restriction of a continuous crossed cocycle on `G`. -/
theorem exists_continuous_comap_eq_of_tendsto [Group D] [Group G] [TopologicalSpace H] [T2Space H]
    {β : G →* MulAut H} [IsTopologicalGroup (H ⋊[β] G)] {ι : D →* G} (hι : DenseRange ι)
    {c : CrossedCocycle (β.comp ι)} (hc : Tendsto c (Filter.comap ι (𝓝 1)) (𝓝 1)) {K : Set H}
    (hK : IsCompact K) (hcK : ∀ d, c d ∈ K) :
    ∃ c' : CrossedCocycle β, Continuous c' ∧ c'.comap ι = c := by
  have := isEmbedding_inl.isInducing.isTopologicalGroup (inl : H →* H ⋊[β] G)
  have := isEmbedding_inr.isInducing.isTopologicalGroup (inr : G →* H ⋊[β] G)
  have hβ : Continuous fun p : G × H ↦ β p.1 p.2 := continuous_action
  let _ : TopologicalSpace D := .induced ι inferInstance
  have hi : IsDenseInducing ι := ⟨⟨rfl⟩, hι⟩
  -- The values of `c` converge along the preimages of the neighbourhoods of each point `g` of `G`.
  have hlim (g : G) : ∃ h, Tendsto c (Filter.comap ι (𝓝 g)) (𝓝 h) := by
    set l := Filter.comap ι (𝓝 g)
    have : l.NeBot := hi.comap_nhds_neBot g
    have h₁ : Tendsto (fun p : D × D ↦ ι p.1) (l ×ˢ l) (𝓝 g) :=
      tendsto_comap.comp tendsto_fst
    have h₂ : Tendsto (fun p : D × D ↦ ι p.2) (l ×ˢ l) (𝓝 g) :=
      tendsto_comap.comp tendsto_snd
    have h₃ : Tendsto (fun p : D × D ↦ c (p.1⁻¹ * p.2)) (l ×ˢ l) (𝓝 1) :=
      hc.comp (tendsto_comap_iff.2 (by simpa [Function.comp_def] using h₁.inv.mul h₂))
    have h₄ : Tendsto (fun p : D × D ↦ (c p.1)⁻¹ * c p.2) (l ×ˢ l) (𝓝 1) := by
      have h : Tendsto (fun p : D × D ↦ β (ι p.1) (c (p.1⁻¹ * p.2))) (l ×ˢ l) (𝓝 1) := by
        simpa [Function.comp_def] using (hβ.tendsto (g, 1)).comp (h₁.prodMk_nhds h₃)
      refine h.congr fun p ↦ ?_
      rw [eq_inv_mul_iff_mul_eq]
      simpa using (c.apply_mul p.1 (p.1⁻¹ * p.2)).symm
    -- So `c` is Cauchy along `l` for the left uniformity, and compact sets are complete.
    let _ : UniformSpace H := IsTopologicalGroup.leftUniformSpace H
    have hcl : Cauchy (Filter.map c l) := cauchy_map_iff'.2 <| by
      rw [uniformity_eq_comap_nhds_one_left]
      exact tendsto_comap_iff.2 h₄
    obtain ⟨h, -, hh⟩ := hK.isComplete _ hcl (tendsto_principal.2 (.of_forall hcK))
    exact ⟨h, hh⟩
  have hx : Continuous (hi.extend c) := hi.continuous_extend hlim
  have he (d : D) : hi.extend c (ι d) = c d := hi.extend_eq' hlim d
  refine ⟨⟨hi.extend c, fun x y ↦ ?_⟩, hx, ext fun d ↦ by simpa using he d⟩
  exact hι.induction_on₂
    (p := fun x y ↦ hi.extend c (x * y) = hi.extend c x * β x (hi.extend c y))
    (isClosed_eq (hx.comp continuous_mul) ((hx.comp continuous_fst).mul
      (hβ.comp (continuous_fst.prodMk (hx.comp continuous_snd)))))
    (fun a b ↦ by simp only [← map_mul, he, c.apply_mul, MonoidHom.comp_apply]) x y

/-! ### Extension to a compact group -/

section Compact

variable [Group D] [TopologicalSpace D] [Group G] [CompactSpace G] [TopologicalSpace H]
  {β : G →* MulAut H} [IsTopologicalGroup (H ⋊[β] G)] {ι : D →* G} {c : CrossedCocycle (β.comp ι)}

omit [TopologicalSpace D] in
/-- Let `G` be compact and let `H ⋊ G` be a topological group. Let `c` be a crossed cocycle with
values in the disjoint union of two closed compact sets `B` and `B'`. Whether `c (d * u)` lies in
`B` is determined, for all `d` at the same time, by a point `h₀` close to `c u`. -/
private theorem eventually_forall_mem_iff {B B' : Set H} (hB : IsCompact B ∧ IsClosed B)
    (hB' : IsCompact B' ∧ IsClosed B') (hBB' : Disjoint B B') (hcB : ∀ d, c d ∈ B ∪ B') {h₀ : H}
    (h₀c : h₀ ∈ closure (Set.range c)) :
    ∀ᶠ h in 𝓝 h₀, ∀ u, c u = h → ∀ d, (c (d * u) ∈ B ↔ c d * β (ι d) h₀ ∈ B) := by
  have := isEmbedding_inl.isInducing.isTopologicalGroup (inl : H →* H ⋊[β] G)
  have hβ : Continuous fun p : G × H ↦ β p.1 p.2 := continuous_action
  have hm : Continuous fun p : H × H × G ↦ p.2.1 * β p.2.2 p.1 :=
    (continuous_fst.comp continuous_snd).mul
      (hβ.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))
  have hm₀ : Continuous fun q : H × G ↦ q.1 * β q.2 h₀ := hm.comp (Continuous.prodMk_right h₀)
  have hm₁ (d : D) : Continuous fun h ↦ c d * β (ι d) h :=
    hm.comp (Continuous.prodMk_left (c d, ι d))
  -- On the compact set of `q` with `q.1 * β q.2 h₀ ∈ S`, the product stays outside `S'` near `h₀`.
  have key {S S' : Set H} (hS : IsClosed S) (hS' : IsClosed S') (hSS' : Disjoint S S') :
      ∀ᶠ h in 𝓝 h₀, ∀ q ∈ ((B ∪ B') ×ˢ Set.univ) ∩ (fun q : H × G ↦ q.1 * β q.2 h₀) ⁻¹' S,
        q.1 * β q.2 h ∉ S' :=
    (((hB.1.union hB'.1).prod isCompact_univ).inter_right
      (hS.preimage hm₀)).eventually_forall_of_forall_eventually fun q hq ↦
        (hS'.isOpen_compl.preimage hm).mem_nhds (x := (h₀, q))
          (Set.disjoint_left.1 hSS' hq.2)
  have h₀K (d : D) : c d * β (ι d) h₀ ∈ B ∪ B' :=
    closure_minimal (t := (fun h ↦ c d * β (ι d) h) ⁻¹' (B ∪ B'))
      (Set.range_subset_iff.2 fun u ↦ by simpa [c.apply_mul] using hcB (d * u))
      ((hB.2.union hB'.2).preimage (hm₁ d)) h₀c
  filter_upwards [key hB.2 hB'.2 hBB', key hB'.2 hB.2 hBB'.symm] with h h₁ h₂ u hu d
  have hdu : c (d * u) = c d * β (ι d) h := by simp [c.apply_mul, hu]
  have hK := hcB (d * u)
  rw [hdu] at hK ⊢
  exact ⟨fun hd ↦ (h₀K d).resolve_right fun h' ↦ h₂ (c d, ι d) ⟨⟨hcB d, trivial⟩, h'⟩ hd,
    fun hd ↦ hK.resolve_right (h₁ (c d, ι d) ⟨⟨hcB d, trivial⟩, hd⟩)⟩

/-- **Continuity for the coarser topology.** Let `D` map to a compact group `G` that acts on a group
`H` such that `H ⋊ G` is a topological group, and suppose that every open subgroup of finite index
in `D` contains the preimage of a neighbourhood of `1`. A continuous crossed cocycle on `D` whose
values lie in a compact totally disconnected subset of `H` is continuous at `1` for the topology
induced from `G`. -/
theorem tendsto_comap_nhds_one_of_isTotallyDisconnected
    (hfi : ∀ U : Subgroup D, IsOpen (U : Set D) → U.FiniteIndex → ∃ V ∈ 𝓝 (1 : G), ι ⁻¹' V ⊆ U)
    (hc : Continuous c) {K : Set H} (hK : IsCompact K) (hKd : IsTotallyDisconnected K)
    (hcK : ∀ d, c d ∈ K) : Tendsto c (Filter.comap ι (𝓝 1)) (𝓝 1) := by
  have := isEmbedding_inl.isInducing.isTopologicalGroup (inl : H →* H ⋊[β] G)
  refine fun A hA ↦ ?_
  obtain ⟨B, B', hB, hB', hBB', hKB, h1B, hBA⟩ :=
    hKd.exists_isCompact_isClosed_disjoint hK (c.apply_one ▸ hcK 1) hA
  have hev {h₀ : H} (h₀c : h₀ ∈ closure (Set.range c)) :=
    eventually_forall_mem_iff hB hB' hBB' (fun d ↦ hKB (hcK d)) h₀c
  -- The elements whose right translation preserves `c ⁻¹ B` form an open subgroup of finite index.
  let U : Subgroup D := rightTranslationStabilizer fun d ↦ c d ∈ B
  have hU {u : D} : u ∈ U ↔ ∀ d, (c (d * u) ∈ B ↔ c d ∈ B) := by simp [U]
  have hUo : IsOpen (U : Set D) := isOpen_iff_mem_nhds.2 fun u₀ hu₀ ↦ by
    filter_upwards [hc.continuousAt.eventually (hev (subset_closure ⟨u₀, rfl⟩))] with u hu
    refine hU.2 fun d ↦ ?_
    rw [hu u rfl d, ← hU.1 hu₀ d, c.apply_mul, MonoidHom.comp_apply]
  have hUf : U.FiniteIndex := by
    obtain ⟨t, hcov⟩ := (hK.closure_of_subset (Set.range_subset_iff.2 hcK)).elim_nhds_subcover' _
      fun _ h ↦ hev h
    choose p hp hpc using fun u ↦ Set.mem_iUnion₂.1 (hcov (subset_closure ⟨u, rfl⟩))
    have : Finite (D ⧸ U) := .of_injective (fun x ↦ (⟨p x.out, hp _⟩ : t)) fun x y hxy ↦ by
      rw [← x.out_eq', ← y.out_eq']
      refine QuotientGroup.eq.2 (hU.2 fun d ↦ ?_)
      have hxy' : p x.out = p y.out := congrArg Subtype.val hxy
      have h₁ := hpc x.out x.out rfl (d * x.out⁻¹)
      have h₂ := hpc y.out y.out rfl (d * x.out⁻¹)
      rw [← hxy'] at h₂
      simpa [mul_assoc] using h₂.trans h₁.symm
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨V, hV, hVU⟩ := hfi U hUo hUf
  refine mem_map.2 ⟨V, hV, fun u hu ↦ ?_⟩
  have h := (hU.1 (hVU hu) 1).2 (c.apply_one.symm ▸ h1B)
  rw [one_mul] at h
  exact hBA h

/-- **Extension of a crossed cocycle with values in a compact totally disconnected set.** Let
`ι : D →* G` be a homomorphism with dense image to a compact group, and suppose that every open
subgroup of finite index in `D` contains the preimage of a neighbourhood of `1`. Let `G` act on a
Hausdorff group `H` such that `H ⋊ G` is a topological group. A continuous crossed cocycle on `D`
whose values lie in a compact totally disconnected subset of `H` is the restriction of a continuous
crossed cocycle on `G`. -/
theorem exists_continuous_comap_eq_of_denseRange [T2Space H] (hι : DenseRange ι)
    (hfi : ∀ U : Subgroup D, IsOpen (U : Set D) → U.FiniteIndex → ∃ V ∈ 𝓝 (1 : G), ι ⁻¹' V ⊆ U)
    (hc : Continuous c) {K : Set H} (hK : IsCompact K) (hKd : IsTotallyDisconnected K)
    (hcK : ∀ d, c d ∈ K) : ∃ c' : CrossedCocycle β, Continuous c' ∧ c'.comap ι = c :=
  exists_continuous_comap_eq_of_tendsto hι
    (tendsto_comap_nhds_one_of_isTotallyDisconnected hfi hc hK hKd hcK) hK hcK

/-- **Extension of a crossed cocycle with totally disconnected coefficients.** In the situation of
`TauCeti.CrossedCocycle.exists_continuous_comap_eq_of_denseRange`, let `H` be totally disconnected.
A continuous crossed cocycle on `D` is the restriction of a continuous one on `G` if and only if its
values lie in a compact set. -/
theorem exists_continuous_comap_eq_iff_isCompact [TotallyDisconnectedSpace H] (hι : DenseRange ι)
    (hfi : ∀ U : Subgroup D, IsOpen (U : Set D) → U.FiniteIndex → ∃ V ∈ 𝓝 (1 : G), ι ⁻¹' V ⊆ U)
    (hc : Continuous c) :
    (∃ c' : CrossedCocycle β, Continuous c' ∧ c'.comap ι = c) ↔
      ∃ K : Set H, IsCompact K ∧ ∀ d, c d ∈ K := by
  have := isEmbedding_inl.isInducing.isTopologicalGroup (inl : H →* H ⋊[β] G)
  refine ⟨fun ⟨c', hc', h⟩ ↦ ⟨_, isCompact_range hc', fun d ↦ ⟨ι d, ?_⟩⟩, fun ⟨K, hK, h⟩ ↦
    exists_continuous_comap_eq_of_denseRange hι hfi hc hK
      (isTotallyDisconnected_of_totallyDisconnectedSpace K) h⟩
  rw [← h, comap_apply]

/-- **Extension of a crossed cocycle with coefficients that have no small subgroups.** In the
situation of `TauCeti.CrossedCocycle.exists_continuous_comap_eq_of_denseRange`, let `H` have no
small subgroups, let `G` be profinite and let it act through a finite quotient. A continuous crossed
cocycle on `D` is the restriction of a continuous one on `G` if and only if it takes finitely many
values. It is not enough that the values lie in a compact set: the homomorphisms `ℤ → Circle` extend
to the profinite completion of `ℤ` only if they have finite order. -/
theorem exists_continuous_comap_eq_iff_finite [TotallyDisconnectedSpace G] [β.ker.FiniteIndex]
    (hH : HasNoSmallSubgroups H) (hι : DenseRange ι)
    (hfi : ∀ U : Subgroup D, IsOpen (U : Set D) → U.FiniteIndex → ∃ V ∈ 𝓝 (1 : G), ι ⁻¹' V ⊆ U)
    (hc : Continuous c) :
    (∃ c' : CrossedCocycle β, Continuous c' ∧ c'.comap ι = c) ↔ (Set.range c).Finite := by
  have := isEmbedding_inl.isInducing.isTopologicalGroup (inl : H →* H ⋊[β] G)
  have := isEmbedding_inr.isInducing.isTopologicalGroup (inr : G →* H ⋊[β] G)
  have := hH.t2Space
  refine ⟨fun ⟨c', hc', h⟩ ↦ ?_, fun h ↦ exists_continuous_comap_eq_of_denseRange hι hfi hc
    h.isCompact h.isDiscrete.isTotallyDisconnected Set.mem_range_self⟩
  refine (isLocallyConstant_of_hasNoSmallSubgroups hc' hH).range_finite.subset ?_
  rintro _ ⟨d, rfl⟩
  exact ⟨ι d, by rw [← h, comap_apply]⟩

end Compact

end TauCeti.CrossedCocycle

open TauCeti in
/-- **Extension of a homomorphism to a profinite group.** Let `ι : D →* G` be a homomorphism with
dense image to a topological group, and suppose that every open subgroup of finite index in `D`
contains the preimage of a neighbourhood of `1`. Then a continuous homomorphism from `D` to a
profinite group is the restriction of a continuous homomorphism from `G`. -/
theorem DenseRange.exists_continuous_comp_eq {D G P : Type*} [Group D] [TopologicalSpace D]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {ι : D →* G}
    (hι : DenseRange ι)
    (hfi : ∀ U : Subgroup D, IsOpen (U : Set D) → U.FiniteIndex → ∃ V ∈ 𝓝 (1 : G), ι ⁻¹' V ⊆ U)
    {φ : D →* P} (hφ : Continuous φ) : ∃ Φ : G →* P, Continuous Φ ∧ Φ.comp ι = φ := by
  -- Homomorphisms are crossed cocycles for the trivial action.
  have : IsTopologicalGroup (P ⋊[(1 : G →* MulAut P)] G) :=
    isTopologicalGroup_of_continuous_action continuous_snd
  let c : CrossedCocycle ((1 : G →* MulAut P).comp ι) :=
    (CrossedCocycle.equivMonoidHom.symm φ).comapOfEq (.id _) (by simp)
  have hc (d : D) : c d = φ d := by simp [c]
  have ht : Tendsto c (Filter.comap ι (𝓝 1)) (𝓝 1) := fun A hA ↦ by
    obtain ⟨N, hN⟩ := NonarchimedeanGroup.is_nonarchimedean A hA
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨V, hV, hVN⟩ := hfi (N.toSubgroup.comap φ) (N.isOpen.preimage hφ) inferInstance
    exact mem_map.2 ⟨V, hV, fun d hd ↦ hN (by simpa [hc] using hVN hd)⟩
  obtain ⟨c', hc', h⟩ := CrossedCocycle.exists_continuous_comap_eq_of_tendsto hι ht isCompact_univ
    fun _ ↦ Set.mem_univ _
  refine ⟨CrossedCocycle.equivMonoidHom c', hc'.congr fun g ↦ by simp, MonoidHom.ext fun d ↦ ?_⟩
  have hd := DFunLike.congr_fun h d
  rw [CrossedCocycle.comap_apply, hc] at hd
  simpa using hd
