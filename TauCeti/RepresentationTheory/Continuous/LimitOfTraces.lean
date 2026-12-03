/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.Character.OfGL
public import TauCeti.Topology.Algebra.ApproximatingMonoid
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.UniformMulAction
import TauCeti.RepresentationTheory.Character.TraceIdentities
import TauCeti.RepresentationTheory.Continuous.FromCharacter

/-!
# Limits of traces along an approximating monoid

Let `K` be an algebraically closed topological field of characteristic zero with a compatible
uniform structure, `G` a group with continuous right translations, and `N` an approximating
submonoid of `K × ((Σ η, ι η) → K)` along a nontrivial filter `l` with coefficients `c η i`.
Given a family of `n`-dimensional representations `r x` of `G` with continuous characters and, for
each `g : G`, a nontrivial filter `F g` eventually supported in `N` whose first component
eventually lies in a complete subset `L ⊆ K` and whose `x`-th coordinate tends to the character of
`r x` at `g`, the first components converge to a continuous function `T : G → K` satisfying every
polynomial trace identity of `GL_n(K)`. Realization from trace identities and continuity from
characters then produce a continuous semisimple representation `R` whose character pairs with the
characters of `r x` inside `N` at every `g : G`.

## Main results

* `Submonoid.IsApproximating.continuous_fst_comp`: for a family `v : G → K × ((Σ η, ι η) → K)`
  taking values in `N`, continuity of each coordinate `g ↦ (v g).snd x` implies continuity of
  `g ↦ (v g).fst`.
* `Submonoid.IsApproximating.cauchy_map_fst`: if every coordinate `p ↦ p.snd x` is Cauchy along a
  nontrivial filter `F` eventually in `N`, then `Prod.fst` is Cauchy along `F`.
* `Submonoid.IsApproximating.exists_tendsto_fst_and_mem`: if `p.fst` eventually lies in a complete
  set `L` and each `p.snd x` tends to `φ x`, then `p.fst` tends to some `t ∈ L` with `(t, φ) ∈ N`.
* `Submonoid.IsApproximating.eval_eq_zero_of_forall_eval_eq_zero`: polynomial identities holding on
  every coordinate `g ↦ (v g).snd x` pass to `g ↦ (v g).fst`.
* `TauCeti.exists_continuous_isSemisimpleRepresentation_of_tendsto_character`: native
  representation form of the limit-of-traces theorem.
* `TauCeti.exists_continuous_gl_of_tendsto_trace`: matrix (`GL n K`) form of the limit-of-traces
  theorem.

## Provenance

Adapted and generalized (from normed fields, `Set.Ioi (0 : ℝ)` with `atBot`, `IsTopologicalGroup`,
and full continuity of `r x` to arbitrary uniform topological rings/fields, general filters `l`,
`ContinuousConstSMul Gᵐᵒᵖ G`, and continuity of characters) from
`New.GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace` in
`src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. 63 (1991), 281–332.
-/

public section

open Filter Topology

namespace Submonoid.IsApproximating

section

variable {K Λ : Type*} {ι : Λ → Type*} [∀ η, Fintype (ι η)] [Semiring K] [UniformSpace K]
  [IsTopologicalSemiring K] {N : Submonoid (K × ((Σ η, ι η) → K))}
  {l : Filter Λ} {c : ∀ η, ι η → K}

/-- If a family `v : G → K × ((Σ η, ι η) → K)` takes values in an approximating monoid `N` and
every coordinate `g ↦ (v g).snd x` is continuous, then `g ↦ (v g).fst` is continuous. -/
theorem continuous_fst_comp [l.NeBot] (hN : N.IsApproximating l c) {G : Type*}
    [TopologicalSpace G] {v : G → K × ((Σ η, ι η) → K)} (hv : ∀ g, v g ∈ N)
    (hcont : ∀ x, Continuous fun g ↦ (v g).snd x) :
    Continuous fun g ↦ (v g).fst := by
  have hunif : TendstoUniformly (fun η g ↦ ∑ i, c η i * (v g).snd ⟨η, i⟩)
      (fun g ↦ (v g).fst) l := by
    rw [← tendstoUniformlyOn_univ]
    exact (hN.tendstoUniformlyOn.comp v).mono fun g _ ↦ hv g
  refine hunif.continuous (.of_forall fun η ↦ ?_)
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hcont ⟨η, i⟩)

end

section

variable {K Λ : Type*} {ι : Λ → Type*} [∀ η, Fintype (ι η)] [Ring K] [UniformSpace K]
  [IsUniformAddGroup K] [IsTopologicalRing K] {N : Submonoid (K × ((Σ η, ι η) → K))}
  {l : Filter Λ} {c : ∀ η, ι η → K}

/-- If a nontrivial filter `F` is eventually supported in an approximating monoid `N` and every
coordinate `p ↦ p.snd x` is Cauchy along `F`, then `Prod.fst` is Cauchy along `F`. -/
theorem cauchy_map_fst [l.NeBot] (hN : N.IsApproximating l c)
    {F : Filter (K × ((Σ η, ι η) → K))} [F.NeBot] (hFN : ∀ᶠ p in F, p ∈ N)
    (h_cauchy : ∀ x, Cauchy (F.map fun p ↦ p.snd x)) :
    Cauchy (F.map Prod.fst) := by
  let F' : Filter N := F.comap Subtype.val
  have hmap : F'.map Subtype.val = F := map_comap_of_mem (by rw [Subtype.range_coe]; exact hFN)
  have hF'_ne : F'.NeBot := by
    rw [← map_neBot_iff Subtype.val, hmap]
    infer_instance
  have hsum_diff (η : Λ) :
      Tendsto
        (fun q : N × N ↦ ∑ i, c η i * q.fst.val.snd ⟨η, i⟩ - ∑ i, c η i * q.snd.val.snd ⟨η, i⟩)
        (F' ×ˢ F') (nhds 0) := by
    have hterm (i : ι η) :
        Tendsto (fun q : N × N ↦ c η i * q.fst.val.snd ⟨η, i⟩ - c η i * q.snd.val.snd ⟨η, i⟩)
          (F' ×ˢ F') (nhds 0) := by
      have hmul : Cauchy (F'.map fun p : N ↦ c η i * p.val.snd ⟨η, i⟩) := by
        have hc : Cauchy (F'.map fun p : N ↦ p.val.snd ⟨η, i⟩) := by
          simpa only [← hmap, Filter.map_map, Function.comp_def] using h_cauchy ⟨η, i⟩
        simpa only [Filter.map_map, Function.comp_def] using
          hc.map (uniformContinuous_mul_left' (c η i))
      exact ((IsUniformAddGroup.cauchy_map_iff_tendsto F' _).mp hmul).right
    simpa [Finset.sum_sub_distrib] using
      tendsto_finsetSum (Finset.univ : Finset (ι η)) fun i _ ↦ hterm i
  have hN' : TendstoUniformly (fun η (p : N) ↦ ∑ i, c η i * p.val.snd ⟨η, i⟩)
      (fun p : N ↦ p.val.fst) l := by
    rw [← tendstoUniformlyOn_univ]
    exact (hN.tendstoUniformlyOn.comp Subtype.val).mono fun p _ ↦ p.property
  have hdiff : Tendsto (fun q : N × N ↦ q.fst.val.fst - q.snd.val.fst) (F' ×ˢ F') (nhds 0) :=
    ((hN'.comp Prod.fst).sub (hN'.comp Prod.snd)).tendsto_of_eventually_tendsto
      (.of_forall hsum_diff) tendsto_const_nhds
  have hF'_cauchy : Cauchy (F'.map fun p : N ↦ p.val.fst) :=
    (IsUniformAddGroup.cauchy_map_iff_tendsto F' fun p : N ↦ p.val.fst).mpr ⟨hF'_ne, hdiff⟩
  simpa only [← hmap, Filter.map_map, Function.comp_def] using hF'_cauchy

/-- If `F` is a nontrivial filter eventually in an approximating monoid `N` whose first component
eventually lies in a complete set `L` and whose coordinates `p.snd x` tend to `φ x`, then `p.fst`
converges to some `t ∈ L` with `(t, φ) ∈ N`. -/
theorem exists_tendsto_fst_and_mem [l.NeBot] (hN : N.IsApproximating l c)
    {F : Filter (K × ((Σ η, ι η) → K))} [F.NeBot] (hFN : ∀ᶠ p in F, p ∈ N)
    {L : Set K} (hL : IsComplete L) (hFL : ∀ᶠ p in F, p.fst ∈ L)
    {φ : (Σ η, ι η) → K} (hφ : ∀ x, Tendsto (fun p ↦ p.snd x) F (nhds (φ x))) :
    ∃ t ∈ L, Tendsto Prod.fst F (nhds t) ∧ (t, φ) ∈ N := by
  have hcauchy : Cauchy (F.map Prod.fst) :=
    hN.cauchy_map_fst hFN fun x ↦ (hφ x).cauchy_map
  obtain ⟨t, htL, ht⟩ := hL (F.map Prod.fst) hcauchy (tendsto_principal.mpr hFL)
  refine ⟨t, htL, ht, hN.isClosed.mem_of_tendsto ?_ hFN⟩
  exact Filter.Tendsto.prodMk_nhds ht (tendsto_pi_nhds.mpr hφ)

end

section

variable {K Λ : Type*} {ι : Λ → Type*} [∀ η, Fintype (ι η)] [CommRing K] [UniformSpace K]
  [IsUniformAddGroup K] [IsTopologicalRing K] {N : Submonoid (K × ((Σ η, ι η) → K))}
  {l : Filter Λ} {c : ∀ η, ι η → K}

/-- A polynomial identity satisfied by every coordinate `g ↦ (v g).snd x` of a family taking values
in an approximating monoid `N` also holds for the first component `g ↦ (v g).fst`. -/
theorem eval_eq_zero_of_forall_eval_eq_zero [l.NeBot] [T2Space K] (hN : N.IsApproximating l c)
    {σ : Type*} {v : σ → K × ((Σ η, ι η) → K)} (hv : ∀ g, v g ∈ N)
    (B : MvPolynomial σ K) (hB : ∀ x, MvPolynomial.eval (fun g ↦ (v g).snd x) B = 0) :
    MvPolynomial.eval (fun g ↦ (v g).fst) B = 0 := by
  have hlim : Tendsto (fun η ↦ ∑ i, c η i * MvPolynomial.eval (fun g ↦ (v g).snd ⟨η, i⟩) B) l
      (nhds (MvPolynomial.eval (fun g ↦ (v g).fst) B)) :=
    (hN.tendstoUniformlyOn_eval B).tendsto_at (Set.mem_univ_pi.mpr hv)
  have hzero : Tendsto (fun η ↦ ∑ i, c η i * MvPolynomial.eval (fun g ↦ (v g).snd ⟨η, i⟩) B) l
      (nhds 0) := by
    simp [hB]
  exact tendsto_nhds_unique hlim hzero

end

end Submonoid.IsApproximating

namespace TauCeti

variable {K G n Λ : Type*} {ι : Λ → Type*} [∀ η, Fintype (ι η)]
  [Field K] [UniformSpace K] [IsUniformAddGroup K] [IsTopologicalRing K] [T2Space K]
  [IsAlgClosed K] [CharZero K]
  [Group G] [TopologicalSpace G]

/-- **Limits of traces (representation form).** Let `N` be an approximating monoid along a
nontrivial filter `l`, and let `r x` be representations of `G` on `n → K` with continuous
characters. Suppose that for each `g : G` there is a nontrivial filter `F g` eventually in `N`
whose first component eventually lies in a complete set `L ⊆ K` and whose `x`-th coordinate tends
to `(r x).character g`. Then there exists a semisimple representation `ρ` of `G` on `n → K` acting
jointly continuously on `G × (n → K)` such that `(ρ.character g, fun x ↦ (r x).character g) ∈ N`
for every `g : G`. -/
theorem exists_continuous_isSemisimpleRepresentation_of_tendsto_character
    [Finite n] [ContinuousConstSMul Gᵐᵒᵖ G]
    {N : Submonoid (K × ((Σ η, ι η) → K))} {l : Filter Λ} [l.NeBot] {c : ∀ η, ι η → K}
    (hN : N.IsApproximating l c) (F : G → Filter (K × ((Σ η, ι η) → K))) [∀ g, (F g).NeBot]
    (hFN : ∀ g, ∀ᶠ p in F g, p ∈ N) {L : Set K} (hL : IsComplete L)
    (hFL : ∀ g, ∀ᶠ p in F g, p.fst ∈ L)
    {r : (Σ η, ι η) → Representation K G (n → K)}
    (hr_cont : ∀ x, Continuous (r x).character)
    (h_tendsto : ∀ g x, Tendsto (fun p ↦ p.snd x) (F g) (nhds ((r x).character g))) :
    ∃ ρ : Representation K G (n → K),
      ρ.IsSemisimpleRepresentation ∧
      Continuous (fun p : G × (n → K) ↦ ρ p.fst p.snd) ∧
      ∀ g, (ρ.character g, fun x ↦ (r x).character g) ∈ N := by
  classical
  have := Fintype.ofFinite n
  have hlim (g : G) := hN.exists_tendsto_fst_and_mem (hFN g) hL (hFL g) (h_tendsto g)
  choose T _ _ hmem using hlim
  have hT_cont : Continuous T := hN.continuous_fst_comp hmem hr_cont
  have hT_id (B : MvPolynomial G K)
      (hB : ∀ x : G →* Matrix.GeneralLinearGroup n K,
        MvPolynomial.eval (fun g ↦ (x g).val.trace) B = 0) :
      MvPolynomial.eval T B = 0 :=
    hN.eval_eq_zero_of_forall_eval_eq_zero hmem B fun x ↦ by
      let rx : G →* Matrix.GeneralLinearGroup n K :=
        Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp (r x).asGroupHom
      have hchar (g : G) : (rx g).val.trace = (r x).character g := by
        have hof : Representation.ofGL rx = r x := (r x).ofGL_mapEquiv_toMatrix_asGroupHom
        simpa only [← hof] using (Representation.character_ofGL_apply rx g).symm
      simpa only [← hchar] using hB rx
  obtain ⟨ρ, hρ_ss, hρ_char⟩ :=
    exists_isSemisimpleRepresentation_character_eq_of_trace_identities hT_id
  refine ⟨ρ, hρ_ss, ?_, fun g ↦ by simpa only [hρ_char] using hmem g⟩
  exact ρ.continuous_action_of_continuous_character (hρ_char.symm ▸ hT_cont)

/-- **Limits of traces (matrix form).** Under the hypotheses of
`exists_continuous_isSemisimpleRepresentation_of_tendsto_character` for a family of matrix
representations `r x : G →* GL n K` whose traces are continuous (with continuous inversion on `G`),
there exists a continuous homomorphism `R : G →* GL n K` whose associated representation on `n → K`
is semisimple and satisfies `((R g).val.trace, fun x ↦ (r x g).val.trace) ∈ N` for every `g : G`. -/
theorem exists_continuous_gl_of_tendsto_trace
    [Fintype n] [DecidableEq n] [ContinuousConstSMul Gᵐᵒᵖ G] [ContinuousInv G]
    {N : Submonoid (K × ((Σ η, ι η) → K))} {l : Filter Λ} [l.NeBot] {c : ∀ η, ι η → K}
    (hN : N.IsApproximating l c) (F : G → Filter (K × ((Σ η, ι η) → K))) [∀ g, (F g).NeBot]
    (hFN : ∀ g, ∀ᶠ p in F g, p ∈ N) {L : Set K} (hL : IsComplete L)
    (hFL : ∀ g, ∀ᶠ p in F g, p.fst ∈ L)
    {r : (Σ η, ι η) → G →* Matrix.GeneralLinearGroup n K}
    (hr_cont : ∀ x, Continuous fun g ↦ (r x g).val.trace)
    (h_tendsto : ∀ g x, Tendsto (fun p ↦ p.snd x) (F g) (nhds (r x g).val.trace)) :
    ∃ R : G →* Matrix.GeneralLinearGroup n K,
      Continuous R ∧
      (Representation.ofGL R).IsSemisimpleRepresentation ∧
      ∀ g, ((R g).val.trace, fun x ↦ (r x g).val.trace) ∈ N := by
  obtain ⟨ρ, hρ_ss, _, hmem⟩ := exists_continuous_isSemisimpleRepresentation_of_tendsto_character
    hN F hFN hL hFL (r := fun x ↦ Representation.ofGL (r x))
    (fun x ↦ (hr_cont x).congr fun g ↦ (Representation.character_ofGL_apply (r x) g).symm)
    (fun g x ↦ by simpa only [Representation.character_ofGL_apply] using h_tendsto g x)
  let R : G →* Matrix.GeneralLinearGroup n K :=
    Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp ρ.asGroupHom
  have hof : Representation.ofGL R = ρ := ρ.ofGL_mapEquiv_toMatrix_asGroupHom
  have htr (g : G) : (R g).val.trace = ρ.character g := by
    simpa only [← hof] using (Representation.character_ofGL_apply R g).symm
  have hR_mem (g : G) : ((R g).val.trace, fun x ↦ (r x g).val.trace) ∈ N := by
    simpa only [htr g, Representation.character_ofGL_apply] using hmem g
  have hof' : Representation.ofGL R =
      ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp R) :
        Representation K G (n → K)) := by
    ext g v i
    simp [Representation.ofGL_apply, Matrix.toLin'_apply']
  have : Representation.IsSemisimpleRepresentation
      ((Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp R) :
        Representation K G (n → K)) := hof' ▸ hof ▸ hρ_ss
  exact ⟨R, R.continuous_of_continuous_trace (hN.continuous_fst_comp hR_mem hr_cont), hof ▸ hρ_ss,
    hR_mem⟩

end TauCeti
