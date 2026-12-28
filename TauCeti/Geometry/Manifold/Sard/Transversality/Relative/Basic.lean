/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sard.Transversality.Strata
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Relative transversality through a retraction

Let `e : P → V` be a map from a manifold to a finite-dimensional real vector space and `r : V → P`
a retraction of it (`r ∘ e = id`) with surjective derivative on an open set `W`, as provided near
the image of an embedding by a tubular neighbourhood. A map `h : Q → P` is perturbed along the
family `s ↦ r (e (h q) + β q • s)`, where `β : Q → ℝ` is a nonnegative cutoff: the perturbation
leaves `h` unchanged wherever `β` vanishes. The parameters `s` range over an open set `U ⊆ V` with
`e (h q) + β q • s ∈ W` for every `q`, so that `r` is a submersion along the whole family.

At a point `(q, s)` with `β q ≠ 0` the family is a submersion in `s`, hence transverse to any map
`g : Z → P`. At a zero of `β` it is transverse to `g` provided that `h` is transverse to `g` at
`q` and the differential of `β` vanishes at `q`; for a nonnegative `β`, every zero is a minimum,
so the differential vanishes at zeros in the interior of `Q`, and in particular everywhere when `Q`
has no boundary. When moreover `Q`, `P` and `Z` are finite-dimensional, `Q` is Lindelöf, the maps
are `C^n` with `n ≥ dim Q + dim Z - dim P + 1` (so `n ≥ 1`), and `g` is a topological embedding,
the parametric transversality theorem makes the member for almost every `s ∈ U` transverse to `g`,
while it still agrees with `h` on the zero set of `β`. For a source with boundary or corners, the
hypotheses at the zeros of `β` are required on each stratum separately. This is the relative
transversality theorem with an abstract retraction.

The half-space versions follow the stratum-by-stratum reduction of
`ContMDiff.isNullSet_setOf_exists_not_transverse_halfSpace`, and the region versions that of
`ContMDiff.isNullSet_setOf_exists_not_transverse_of_range_eq`, in
`TauCeti.Geometry.Manifold.Sard.Transversality.Strata`. The quadrant versions are the case
`T = univ` of the region versions.

## Main results

* `TauCeti.sup_range_mfderiv_retractFamily_eq_top`: the family is transverse at a point `(q, s)`
  where `r` is a submersion, provided that, if `β q = 0`, also `dβ_q = 0` and `h` is transverse
  at `q`.
* `ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily`,
  `ContMDiff.dense_setOf_forall_transverse_retractFamily`: for a source without boundary, the
  parameters giving a non-transverse member form a null set; the transverse ones are dense.
* `ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily_halfSpace`,
  `ContMDiff.dense_setOf_forall_transverse_retractFamily_halfSpace`: the same for a source modelled
  on a half-space, stratum by stratum.
* `ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily_quadrant`,
  `ContMDiff.dense_setOf_forall_transverse_retractFamily_quadrant`: the same for a source modelled
  on a quadrant, depth stratum by depth stratum.
* `ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily_of_range_eq`,
  `ContMDiff.dense_setOf_forall_transverse_retractFamily_of_range_eq`: the same for a source over
  a model on `ℝᵈ` whose range is cut out by the nonnegativity of some coordinates.

## References

* V. Guillemin, A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 2, §3
  (the extension theorem).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.36 (transversality homotopy theorem).
-/

public section

noncomputable section

open Function Module Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {EQ HQ Q EP HP P EZ HZ Z V : Type*}
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {IQ : ModelWithCorners ℝ EQ HQ} {IP : ModelWithCorners ℝ EP HP} {IZ : ModelWithCorners ℝ EZ HZ}
  [TopologicalSpace Q] [ChartedSpace HQ Q] [TopologicalSpace P] [ChartedSpace HP P]
  [TopologicalSpace Z] [ChartedSpace HZ Z]

section Pointwise

variable {e : P → V} {r : V → P} {h : Q → P} {β : Q → ℝ} {U : Opens V} {q : Q} {s : U}

/-- Where `β q = 0` and `dβ_q = 0`, the slice of the family through `q` has the derivative of `h`,
so the tangent image of the family contains that of `h`. -/
private theorem range_mfderiv_le_range_mfderiv_retractFamily (hre : ∀ y, r (e y) = y)
    (hr : MDifferentiableAt 𝓘(ℝ, V) IP r (e (h q) + β q • (s : V)))
    (he : MDifferentiableAt IP 𝓘(ℝ, V) e (h q)) (hh : MDifferentiableAt IQ IP h q)
    (hβ : MDifferentiableAt IQ 𝓘(ℝ) β q) (hβq : β q = 0) (hdβ : mfderiv IQ 𝓘(ℝ) β q = 0)
    (hF : MDifferentiableAt (IQ.prod 𝓘(ℝ, V)) IP
      (fun p : Q × U ↦ r (e (h p.1) + β p.1 • (p.2 : V))) (q, s)) :
    (mfderiv IQ IP h q).range ≤ (mfderiv (IQ.prod 𝓘(ℝ, V)) IP
      (fun p : Q × U ↦ r (e (h p.1) + β p.1 • (p.2 : V))) (q, s)).range := by
  set F : Q × U → P := fun p ↦ r (e (h p.1) + β p.1 • (p.2 : V))
  have hle : (mfderiv IQ IP (F ∘ fun q' : Q ↦ (q', s)) q).range ≤
      (mfderiv (IQ.prod 𝓘(ℝ, V)) IP F (q, s)).range := by
    have hslice : MDifferentiableAt IQ (IQ.prod 𝓘(ℝ, V)) (fun q' : Q ↦ (q', s)) q :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    rw [mfderiv_comp q hF hslice]
    exact LinearMap.range_comp_le_range _ _
  -- The slice is `r ∘ G` with `G q' = e (h q') + β q' • s`, whose derivative at `q` is that of
  -- `e ∘ h`, since `dβ_q = 0`.
  let L : ℝ →L[ℝ] V := ContinuousLinearMap.toSpanSingleton ℝ (s : V)
  let D : TangentSpace IQ q →L[ℝ] V := mfderiv IQ 𝓘(ℝ, V) (e ∘ h) q
  let Dβ : TangentSpace IQ q →L[ℝ] ℝ := mfderiv IQ 𝓘(ℝ) β q
  have hDβ : Dβ = 0 := hdβ
  have hG : HasMFDerivAt IQ 𝓘(ℝ, V) (fun q' ↦ e (h q') + β q' • (s : V)) q (D + L.comp Dβ) :=
    (he.comp q hh).hasMFDerivAt.add (L.hasMFDerivAt.comp q hβ.hasMFDerivAt)
  rw [hDβ, ContinuousLinearMap.comp_zero, add_zero] at hG
  have hGq : e (h q) + β q • (s : V) = (e ∘ h) q := by rw [hβq, zero_smul, add_zero, comp_apply]
  have hreh : r ∘ (e ∘ h) =ᶠ[𝓝 q] h := Filter.Eventually.of_forall fun q' ↦ hre (h q')
  rintro _ ⟨v, rfl⟩
  refine hle ⟨v, ?_⟩
  -- `F ∘ (·, s)` is `r ∘ G` up to beta reduction.
  have hslice : F ∘ (fun q' : Q ↦ (q', s)) = r ∘ fun q' ↦ e (h q') + β q' • (s : V) := rfl
  rw [hslice, (hr.hasMFDerivAt.comp q hG).mfderiv]
  -- `D` is typed into `V` rather than into the tangent space at `e (h q) + β q • s`, so the
  -- composite is unfolded by `change` instead of `ContinuousLinearMap.comp_apply`.
  change mfderiv 𝓘(ℝ, V) IP r (e (h q) + β q • (s : V)) (D v) = _
  rw [hGq] at hr ⊢
  exact mfderiv_apply_mfderiv_of_eventuallyEq_comp hreh hr (he.comp q hh) v

/-- Where `β q ≠ 0` and `r` has surjective derivative, the slice of the family through `q`, the
map `t ↦ r (e (h q) + β q • t)`, has surjective derivative, hence so does the family. -/
private theorem range_mfderiv_retractFamily_eq_top
    (hrs : Surjective (mfderiv 𝓘(ℝ, V) IP r (e (h q) + β q • (s : V)))) (hβq : β q ≠ 0)
    (hF : MDifferentiableAt (IQ.prod 𝓘(ℝ, V)) IP
      (fun p : Q × U ↦ r (e (h p.1) + β p.1 • (p.2 : V))) (q, s)) :
    (mfderiv (IQ.prod 𝓘(ℝ, V)) IP
      (fun p : Q × U ↦ r (e (h p.1) + β p.1 • (p.2 : V))) (q, s)).range = ⊤ := by
  set F : Q × U → P := fun p ↦ r (e (h p.1) + β p.1 • (p.2 : V))
  have hle : (mfderiv 𝓘(ℝ, V) IP (F ∘ fun t : U ↦ (q, t)) s).range ≤
      (mfderiv (IQ.prod 𝓘(ℝ, V)) IP F (q, s)).range := by
    have hslice : MDifferentiableAt 𝓘(ℝ, V) (IQ.prod 𝓘(ℝ, V)) (fun t : U ↦ (q, t)) s :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    rw [mfderiv_comp s hF hslice]
    exact LinearMap.range_comp_le_range _ _
  refine top_unique (le_trans (le_of_eq ?_) hle)
  -- `F ∘ (q, ·)` is the restriction to `U` of `t ↦ r (e (h q) + β q • t)`.
  have hcomp : F ∘ (fun t : U ↦ (q, t)) =
      (fun t : V ↦ r (e (h q) + β q • t)) ∘ (Subtype.val : U → V) := rfl
  rw [hcomp, Manifold.range_mfderiv_comp_subtype_val, eq_comm, LinearMap.range_eq_top]
  intro w
  obtain ⟨u, hu⟩ := hrs ((β q)⁻¹ • w)
  refine ⟨(u : V), ?_⟩
  rw [ContinuousLinearMap.coe_coe]
  exact (mfderiv_comp_const_add_smul_apply r (e (h q)) (s : V) (β q) u).trans
    ((congrArg (β q • ·) hu).trans (smul_inv_smul₀ hβq w))

/-- **The retracted relative family is transverse.** Let `r : V → P` be a retraction of a map
`e : P → V` (`r ∘ e = id`), let `h : Q → P` and `β : Q → ℝ`, and consider the family
`(q, s) ↦ r (e (h q) + β q • s)` parametrized by an open subset `U` of `V`. At a point `(q, s)`
where `r` has surjective derivative, the family is transverse to any map `g : Z → P` at `z`,
provided that, if `β q = 0`, also `dβ_q = 0` and `h` is transverse to `g` at `q` and `z`. -/
theorem sup_range_mfderiv_retractFamily_eq_top (hre : ∀ y, r (e y) = y) {g : Z → P} {z : Z}
    (hr : MDifferentiableAt 𝓘(ℝ, V) IP r (e (h q) + β q • (s : V)))
    (hrs : Surjective (mfderiv 𝓘(ℝ, V) IP r (e (h q) + β q • (s : V))))
    (he : MDifferentiableAt IP 𝓘(ℝ, V) e (h q)) (hh : MDifferentiableAt IQ IP h q)
    (hβ : MDifferentiableAt IQ 𝓘(ℝ) β q)
    (hzero : β q = 0 → mfderiv IQ 𝓘(ℝ) β q = 0 ∧
      (mfderiv IQ IP h q).range ⊔
        (((tangentSpaceCast IP (g z) (h q)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤) :
    (mfderiv (IQ.prod 𝓘(ℝ, V)) IP (fun p : Q × U ↦ r (e (h p.1) + β p.1 • (p.2 : V)))
        (q, s)).range ⊔
      (((tangentSpaceCast IP (g z) (r (e (h q) + β q • (s : V)))).toContinuousLinearMap).comp
        (mfderiv IZ IP g z)).range = ⊤ := by
  have hF : MDifferentiableAt (IQ.prod 𝓘(ℝ, V)) IP
      (fun p : Q × U ↦ r (e (h p.1) + β p.1 • (p.2 : V))) (q, s) :=
    hr.comp (q, s) ((((he.comp q hh).comp (q, s) mdifferentiableAt_fst).add
      ((hβ.comp (q, s) mdifferentiableAt_fst).smul
        (((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero).comp (q, s)
          mdifferentiableAt_snd))))
  by_cases hβq : β q = 0
  · obtain ⟨hdβ, htr⟩ := hzero hβq
    -- At `β q = 0` the family passes through `h q`; move the cast of `dg` there.
    have hpt : r (e (h q) + β q • (s : V)) = h q := by rw [hβq, zero_smul, add_zero, hre]
    rw [hpt]
    exact eq_top_mono (sup_le_sup_right (range_mfderiv_le_range_mfderiv_retractFamily hre hr he
      hh hβ hβq hdβ hF) _) htr
  · rw [range_mfderiv_retractFamily_eq_top hrs hβq hF]
    exact top_sup_eq _

end Pointwise

section Boundaryless

variable [IQ.Boundaryless] [IP.Boundaryless] [IZ.Boundaryless] [FiniteDimensional ℝ EQ]
  [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EZ] [FiniteDimensional ℝ V] {n : ℕ∞ω}
  [IsManifold IQ n Q] [IsManifold IP n P] [IsManifold IZ n Z] [LindelofSpace Q]
  {e : P → V} {r : V → P} {W : Set V} {h : Q → P} {β : Q → ℝ} {U : Opens V} {g : Z → P}

/-- **Retracted relative perturbations are generically transverse.** Let `Q`, `P` and `Z` be
manifolds without boundary over finite-dimensional models, `Q` Lindelöf, and `g : Z → P` a `C^n`
topological embedding. Let `r : V → P` be `C^n` with surjective derivative on an open set `W`,
retracting a `C^n` map `e : P → V`, let `h : Q → P` be `C^n`, and let `β : Q → ℝ` be `C^n` and
nonnegative. If `h` is transverse to `g` at the zeros of `β`, and `e (h q) + β q • s ∈ W` for every
`q` and every `s` in an open set `U ⊆ V`, then the `s ∈ U` for which `q ↦ r (e (h q) + β q • s)`
fails to be transverse to `g` form a null set. Here `n > dim Q + dim Z - dim P`, `n ≥ 1`. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily [MeasurableSpace V]
    [BorelSpace V] (hh : ContMDiff IQ IP n h) (hW : IsOpen W) (hr : ContMDiffOn 𝓘(ℝ, V) IP n r W)
    (hrs : ∀ v ∈ W, Surjective (mfderiv 𝓘(ℝ, V) IP r v)) (hre : ∀ y, r (e y) = y)
    (he : ContMDiff IP 𝓘(ℝ, V) n e) (hβ : ContMDiff IQ 𝓘(ℝ) n β) (hβ0 : ∀ q, 0 ≤ β q)
    (hUW : ∀ q, ∀ s ∈ U, e (h q) + β q • s ∈ W) (hg : ContMDiff IZ IP n g) (hgi : IsEmbedding g)
    (hk : ((finrank ℝ EQ + finrank ℝ EZ - finrank ℝ EP + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htr : ∀ q z, β q = 0 → h q = g z →
      (mfderiv IQ IP h q).range ⊔
        (((tangentSpaceCast IP (g z) (h q)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤) :
    IsNullSet 𝓘(ℝ, V) {s : U | ∃ p : Q × Z, r (e (h p.1) + β p.1 • (s : V)) = g p.2 ∧
      (mfderiv IQ IP (fun q ↦ r (e (h q) + β q • (s : V))) p.1).range ⊔
        (((tangentSpaceCast IP (g p.2)
          (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
            (mfderiv IZ IP g p.2)).range ≠ ⊤} := by
  have hn : (1 : ℕ∞ω) ≤ n := le_trans (by exact_mod_cast Nat.le_add_left 1 _) hk
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hG : ContMDiff (IQ.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) n
      fun p : Q × U ↦ e (h p.1) + β p.1 • (p.2 : V) :=
    ((he.comp hh).comp contMDiff_fst).add
      ((hβ.comp contMDiff_fst).smul (contMDiff_subtypeVal.comp contMDiff_snd))
  have hF : ContMDiff (IQ.prod 𝓘(ℝ, V)) IP n
      fun p : Q × U ↦ r (e (h p.1) + β p.1 • (p.2 : V)) :=
    hr.comp_contMDiff hG fun ⟨q, s⟩ ↦ hUW q s s.prop
  refine hF.isNullSet_setOf_exists_not_transverse hg hgi hk ?_
  rintro ⟨⟨q, s⟩, z⟩ hqz
  have hv : e (h q) + β q • (s : V) ∈ W := hUW q s s.prop
  refine sup_range_mfderiv_retractFamily_eq_top hre
    ((hr.contMDiffAt (hW.mem_nhds hv)).mdifferentiableAt hn0) (hrs _ hv)
    ((he (h q)).mdifferentiableAt hn0) ((hh q).mdifferentiableAt hn0)
    ((hβ q).mdifferentiableAt hn0) fun hq ↦
    ⟨mfderiv_eq_zero_of_nonneg_of_eq_zero hβ0 hq BoundarylessManifold.isInteriorPoint, ?_⟩
  refine htr q z hq ?_
  simpa [hq, hre] using hqz

/-- **Retracted relative perturbations are generically transverse**, as a density statement: under
the hypotheses of `ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily`, without a
measurable structure on `V`, the `s ∈ U` for which `q ↦ r (e (h q) + β q • s)` is transverse to `g`
are dense in `U`. -/
theorem _root_.ContMDiff.dense_setOf_forall_transverse_retractFamily (hh : ContMDiff IQ IP n h)
    (hW : IsOpen W) (hr : ContMDiffOn 𝓘(ℝ, V) IP n r W)
    (hrs : ∀ v ∈ W, Surjective (mfderiv 𝓘(ℝ, V) IP r v)) (hre : ∀ y, r (e y) = y)
    (he : ContMDiff IP 𝓘(ℝ, V) n e) (hβ : ContMDiff IQ 𝓘(ℝ) n β) (hβ0 : ∀ q, 0 ≤ β q)
    (hUW : ∀ q, ∀ s ∈ U, e (h q) + β q • s ∈ W) (hg : ContMDiff IZ IP n g) (hgi : IsEmbedding g)
    (hk : ((finrank ℝ EQ + finrank ℝ EZ - finrank ℝ EP + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htr : ∀ q z, β q = 0 → h q = g z →
      (mfderiv IQ IP h q).range ⊔
        (((tangentSpaceCast IP (g z) (h q)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤) :
    Dense {s : U | ∀ p : Q × Z, r (e (h p.1) + β p.1 • (s : V)) = g p.2 →
      (mfderiv IQ IP (fun q ↦ r (e (h q) + β q • (s : V))) p.1).range ⊔
        (((tangentSpaceCast IP (g p.2)
          (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
            (mfderiv IZ IP g p.2)).range = ⊤} := by
  borelize V
  convert (hh.isNullSet_setOf_exists_not_transverse_retractFamily hW hr hrs hre he hβ hβ0 hUW hg
    hgi hk htr).dense_compl using 1
  ext s
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]

end Boundaryless

section HalfSpace

variable [IP.Boundaryless] [IZ.Boundaryless] [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EZ]
  [FiniteDimensional ℝ V] {n : ℕ∞ω} [IsManifold IP n P] [IsManifold IZ n Z] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d + 1)) M]
  [IsManifold (𝓡∂ (d + 1)) n M] [LindelofSpace M]
  {e : P → V} {r : V → P} {W : Set V} {h : M → P} {β : M → ℝ} {U : Opens V} {g : Z → P}

/-- **Retracted relative perturbations of a map on a manifold with boundary are generically
transverse.** The analogue of `ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily` for a
Lindelöf source `M` modelled on the half-space `𝓡∂ (d + 1)`: if the restrictions of `h` to the
interior and to the boundary of `M` are transverse to `g` at the zeros of `β`, then the `s ∈ U`
for which the restriction of `x ↦ r (e (h x) + β x • s)` to the interior or to the boundary of `M`
fails to be transverse to `g` form a null set. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily_halfSpace
    [MeasurableSpace V] [BorelSpace V] (hh : ContMDiff (𝓡∂ (d + 1)) IP n h) (hW : IsOpen W)
    (hr : ContMDiffOn 𝓘(ℝ, V) IP n r W) (hrs : ∀ v ∈ W, Surjective (mfderiv 𝓘(ℝ, V) IP r v))
    (hre : ∀ y, r (e y) = y) (he : ContMDiff IP 𝓘(ℝ, V) n e) (hβ : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ) n β)
    (hβ0 : ∀ x, 0 ≤ β x) (hUW : ∀ x, ∀ s ∈ U, e (h x) + β x • s ∈ W) (hg : ContMDiff IZ IP n g)
    (hgi : IsEmbedding g)
    (hk : ((d + 1 + finrank ℝ EZ - finrank ℝ EP + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hint : ∀ (x : (𝓡∂ (d + 1)).interior M) z, β x = 0 → h x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IP (fun x : (𝓡∂ (d + 1)).interior M ↦ h x)
          x).range ⊔
        (((tangentSpaceCast IP (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤)
    (hbd : ∀ (x : (𝓡∂ (d + 1)).boundary M) z, β x = 0 → h x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IP (fun x : (𝓡∂ (d + 1)).boundary M ↦ h x)
          x).range ⊔
        (((tangentSpaceCast IP (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤) :
    IsNullSet 𝓘(ℝ, V)
      ({s : U | ∃ p : (𝓡∂ (d + 1)).interior M × Z, r (e (h p.1) + β p.1 • (s : V)) = g p.2 ∧
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IP
            (fun x : (𝓡∂ (d + 1)).interior M ↦ r (e (h x) + β x • (s : V))) p.1).range ⊔
          (((tangentSpaceCast IP (g p.2)
            (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
              (mfderiv IZ IP g p.2)).range ≠ ⊤} ∪
      {s : U | ∃ p : (𝓡∂ (d + 1)).boundary M × Z, r (e (h p.1) + β p.1 • (s : V)) = g p.2 ∧
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IP
            (fun x : (𝓡∂ (d + 1)).boundary M ↦ r (e (h x) + β x • (s : V))) p.1).range ⊔
          (((tangentSpaceCast IP (g p.2)
            (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
              (mfderiv IZ IP g p.2)).range ≠ ⊤}) := by
  have := (𝓡∂ (d + 1)).secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof (EuclideanHalfSpace (d + 1)) M
  have := isManifold_boundary (n := d) (k := n) M
  have hι := (𝓡∂ (d + 1)).contMDiff_subtypeVal_interior (M := M) (n := n)
  have hκ := (isSmoothEmbedding_subtypeVal_boundary (n := d) (k := n) M).contMDiff
  refine ((hh.comp hι).isNullSet_setOf_exists_not_transverse_retractFamily hW hr hrs hre he
    (hβ.comp hι) (fun x ↦ hβ0 x) (fun x ↦ hUW x) hg hgi (le_trans ?_ hk) hint).union
    ((hh.comp hκ).isNullSet_setOf_exists_not_transverse_retractFamily hW hr hrs hre he
      (hβ.comp hκ) (fun x ↦ hβ0 x) (fun x ↦ hUW x) hg hgi (le_trans ?_ hk) hbd)
  · rw [finrank_euclideanSpace_fin]
  · rw [finrank_euclideanSpace_fin]
    gcongr
    omega

/-- **Retracted relative perturbations of a map on a manifold with boundary are generically
transverse**, as a density statement: under the hypotheses of
`ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily_halfSpace`, without a measurable
structure on `V`, the `s ∈ U` for which the
restrictions of `x ↦ r (e (h x) + β x • s)` to the interior and to the boundary of `M` are both
transverse to `g` are dense in `U`. -/
theorem _root_.ContMDiff.dense_setOf_forall_transverse_retractFamily_halfSpace
    (hh : ContMDiff (𝓡∂ (d + 1)) IP n h) (hW : IsOpen W) (hr : ContMDiffOn 𝓘(ℝ, V) IP n r W)
    (hrs : ∀ v ∈ W, Surjective (mfderiv 𝓘(ℝ, V) IP r v)) (hre : ∀ y, r (e y) = y)
    (he : ContMDiff IP 𝓘(ℝ, V) n e) (hβ : ContMDiff (𝓡∂ (d + 1)) 𝓘(ℝ) n β) (hβ0 : ∀ x, 0 ≤ β x)
    (hUW : ∀ x, ∀ s ∈ U, e (h x) + β x • s ∈ W) (hg : ContMDiff IZ IP n g) (hgi : IsEmbedding g)
    (hk : ((d + 1 + finrank ℝ EZ - finrank ℝ EP + 1 : ℕ) : ℕ∞ω) ≤ n)
    (hint : ∀ (x : (𝓡∂ (d + 1)).interior M) z, β x = 0 → h x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IP (fun x : (𝓡∂ (d + 1)).interior M ↦ h x)
          x).range ⊔
        (((tangentSpaceCast IP (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤)
    (hbd : ∀ (x : (𝓡∂ (d + 1)).boundary M) z, β x = 0 → h x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IP (fun x : (𝓡∂ (d + 1)).boundary M ↦ h x)
          x).range ⊔
        (((tangentSpaceCast IP (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤) :
    Dense {s : U |
      (∀ p : (𝓡∂ (d + 1)).interior M × Z, r (e (h p.1) + β p.1 • (s : V)) = g p.2 →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IP
            (fun x : (𝓡∂ (d + 1)).interior M ↦ r (e (h x) + β x • (s : V))) p.1).range ⊔
          (((tangentSpaceCast IP (g p.2)
            (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
              (mfderiv IZ IP g p.2)).range = ⊤) ∧
      ∀ p : (𝓡∂ (d + 1)).boundary M × Z, r (e (h p.1) + β p.1 • (s : V)) = g p.2 →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IP
            (fun x : (𝓡∂ (d + 1)).boundary M ↦ r (e (h x) + β x • (s : V))) p.1).range ⊔
          (((tangentSpaceCast IP (g p.2)
            (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
              (mfderiv IZ IP g p.2)).range = ⊤} := by
  borelize V
  convert (hh.isNullSet_setOf_exists_not_transverse_retractFamily_halfSpace hW hr hrs hre he hβ
    hβ0 hUW hg hgi hk hint hbd).dense_compl using 1
  ext s
  simp only [mem_ofPred_eq, mem_compl_iff, mem_union, not_or, not_exists, not_and, not_not]

end HalfSpace

section Region

variable [IP.Boundaryless] [IZ.Boundaryless] [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EZ]
  [FiniteDimensional ℝ V] {n : ℕ∞ω} [IsManifold IP n P] [IsManifold IZ n Z] {d : ℕ}
  {G : Type*} [TopologicalSpace G] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) G}
  {T : Set (Fin d)} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I 1 M] [IsManifold I n M] [LindelofSpace M]
  {e : P → V} {r : V → P} {W : Set V} {h : M → P} {β : M → ℝ} {U : Opens V} {g : Z → P}

/-- **Retracted relative perturbations of a map on a manifold over a region model are generically
transverse.** The analogue of `ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily` for a
Lindelöf source `M` over a model `I` on `ℝᵈ` whose range is cut out by the nonnegativity of the
coordinates of `T`. It keeps the hypotheses of that theorem on the retraction `r` of `W` with
section `e`, on the cut-off `β ≥ 0`, on `U` and on the regularity `n`. The transversality at the
zeros of `β` is now tested on each depth stratum: if for every `k` the restriction of `h` to
`I.depthStratum M k` is transverse to `g` at the zeros of `β`, then the `s ∈ U` for which the
restriction of `x ↦ r (e (h x) + β x • s)` to some depth stratum fails to be transverse to `g` form
a null set. The strata carry the charts of `TauCeti.depthStratumChartedSpaceOfRangeEq`. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily_of_range_eq
    [MeasurableSpace V] [BorelSpace V] (hh : ContMDiff I IP n h)
    (hI : range I = {z | ∀ i ∈ T, 0 ≤ z i}) (hW : IsOpen W)
    (hr : ContMDiffOn 𝓘(ℝ, V) IP n r W) (hrs : ∀ v ∈ W, Surjective (mfderiv 𝓘(ℝ, V) IP r v))
    (hre : ∀ y, r (e y) = y) (he : ContMDiff IP 𝓘(ℝ, V) n e) (hβ : ContMDiff I 𝓘(ℝ) n β)
    (hβ0 : ∀ x, 0 ≤ β x) (hUW : ∀ x, ∀ s ∈ U, e (h x) + β x • s ∈ W) (hg : ContMDiff IZ IP n g)
    (hgi : IsEmbedding g)
    (hk : ((d + finrank ℝ EZ - finrank ℝ EP + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htr : ∀ k, letI := depthStratumChartedSpaceOfRangeEq k M hI
      ∀ (x : I.depthStratum M k) z, β x = 0 → h x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
            (fun x : I.depthStratum M k ↦ h x) x).range ⊔
          (((tangentSpaceCast IP (g z) (h x)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤) :
    IsNullSet 𝓘(ℝ, V)
      {s : U | ∃ k, letI := depthStratumChartedSpaceOfRangeEq k M hI
        ∃ p : I.depthStratum M k × Z, r (e (h p.1) + β p.1 • (s : V)) = g p.2 ∧
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
              (fun x : I.depthStratum M k ↦ r (e (h x) + β x • (s : V))) p.1).range ⊔
            (((tangentSpaceCast IP (g p.2)
              (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
                (mfderiv IZ IP g p.2)).range ≠ ⊤} := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof G M
  rw [ofPred_exists]
  refine IsNullSet.iUnion fun k ↦ ?_
  let _ := depthStratumChartedSpaceOfRangeEq k M hI
  have := isManifold_depthStratum_of_range_eq (k := k) (M := M) hI (r := n)
  have hι := (isSmoothEmbedding_subtypeVal_depthStratum_of_range_eq (k := k) (M := M) hI
    (r := n)).contMDiff
  refine (hh.comp hι).isNullSet_setOf_exists_not_transverse_retractFamily hW hr hrs hre he
    (hβ.comp hι) (fun x ↦ hβ0 x) (fun x ↦ hUW x) hg hgi (le_trans ?_ hk) (htr k)
  rw [finrank_euclideanSpace_fin]
  gcongr
  omega

/-- **Retracted relative perturbations of a map on a manifold over a region model are generically
transverse**, as a density statement: under the hypotheses of
`ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily_of_range_eq`, without a measurable
structure on `V`, the `s ∈ U` for which the restriction of `x ↦ r (e (h x) + β x • s)` to every
depth stratum of `M` is transverse to `g` are dense in `U`. -/
theorem _root_.ContMDiff.dense_setOf_forall_transverse_retractFamily_of_range_eq
    (hh : ContMDiff I IP n h)
    (hI : range I = {z | ∀ i ∈ T, 0 ≤ z i}) (hW : IsOpen W) (hr : ContMDiffOn 𝓘(ℝ, V) IP n r W)
    (hrs : ∀ v ∈ W, Surjective (mfderiv 𝓘(ℝ, V) IP r v)) (hre : ∀ y, r (e y) = y)
    (he : ContMDiff IP 𝓘(ℝ, V) n e) (hβ : ContMDiff I 𝓘(ℝ) n β) (hβ0 : ∀ x, 0 ≤ β x)
    (hUW : ∀ x, ∀ s ∈ U, e (h x) + β x • s ∈ W) (hg : ContMDiff IZ IP n g) (hgi : IsEmbedding g)
    (hk : ((d + finrank ℝ EZ - finrank ℝ EP + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htr : ∀ k, letI := depthStratumChartedSpaceOfRangeEq k M hI
      ∀ (x : I.depthStratum M k) z, β x = 0 → h x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
            (fun x : I.depthStratum M k ↦ h x) x).range ⊔
          (((tangentSpaceCast IP (g z) (h x)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤) :
    Dense {s : U | ∀ k, letI := depthStratumChartedSpaceOfRangeEq k M hI
      ∀ p : I.depthStratum M k × Z, r (e (h p.1) + β p.1 • (s : V)) = g p.2 →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
            (fun x : I.depthStratum M k ↦ r (e (h x) + β x • (s : V))) p.1).range ⊔
          (((tangentSpaceCast IP (g p.2)
            (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
              (mfderiv IZ IP g p.2)).range = ⊤} := by
  borelize V
  convert (hh.isNullSet_setOf_exists_not_transverse_retractFamily_of_range_eq hI hW hr hrs hre he
    hβ hβ0 hUW hg hgi hk htr).dense_compl using 1
  ext s
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]

end Region

section Quadrant

variable [IP.Boundaryless] [IZ.Boundaryless] [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EZ]
  [FiniteDimensional ℝ V] {n : ℕ∞ω} [IsManifold IP n P] [IsManifold IZ n Z] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant d) M]
  [IsManifold (𝓡c d) 1 M] [IsManifold (𝓡c d) n M] [LindelofSpace M]
  {e : P → V} {r : V → P} {W : Set V} {h : M → P} {β : M → ℝ} {U : Opens V} {g : Z → P}

/-- **Retracted relative perturbations of a map on a manifold with corners are generically
transverse.** The analogue of `ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily` for a
Lindelöf source `M` modelled on the quadrant `𝓡c d`: if for every `k` the restriction of `h` to the
depth stratum `(𝓡c d).depthStratum M k` is transverse to `g` at the zeros of `β`, then the `s ∈ U`
for which the restriction of `x ↦ r (e (h x) + β x • s)` to some depth stratum fails to be
transverse to `g` form a null set. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily_quadrant
    [MeasurableSpace V] [BorelSpace V] (hh : ContMDiff (𝓡c d) IP n h) (hW : IsOpen W)
    (hr : ContMDiffOn 𝓘(ℝ, V) IP n r W) (hrs : ∀ v ∈ W, Surjective (mfderiv 𝓘(ℝ, V) IP r v))
    (hre : ∀ y, r (e y) = y) (he : ContMDiff IP 𝓘(ℝ, V) n e) (hβ : ContMDiff (𝓡c d) 𝓘(ℝ) n β)
    (hβ0 : ∀ x, 0 ≤ β x) (hUW : ∀ x, ∀ s ∈ U, e (h x) + β x • s ∈ W) (hg : ContMDiff IZ IP n g)
    (hgi : IsEmbedding g)
    (hk : ((d + finrank ℝ EZ - finrank ℝ EP + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htr : ∀ k, ∀ (x : (𝓡c d).depthStratum M k) z, β x = 0 → h x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
          (fun x : (𝓡c d).depthStratum M k ↦ h x) x).range ⊔
        (((tangentSpaceCast IP (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤) :
    IsNullSet 𝓘(ℝ, V)
      {s : U | ∃ k, ∃ p : (𝓡c d).depthStratum M k × Z, r (e (h p.1) + β p.1 • (s : V)) = g p.2 ∧
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
            (fun x : (𝓡c d).depthStratum M k ↦ r (e (h x) + β x • (s : V))) p.1).range ⊔
          (((tangentSpaceCast IP (g p.2)
            (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
              (mfderiv IZ IP g p.2)).range ≠ ⊤} := by
  -- The quadrant instance on each stratum is the region one, `TauCeti.depthStratumChartedSpace_eq`.
  have H := hh.isNullSet_setOf_exists_not_transverse_retractFamily_of_range_eq
    (ModelWithCorners.range_modelWithCornersEuclideanQuadrant_eq d) hW hr hrs hre he hβ hβ0 hUW hg
    hgi hk (fun k ↦ by rw [← depthStratumChartedSpace_eq k M]; exact htr k)
  refine H.mono fun s ⟨k, hk⟩ ↦ ⟨k, ?_⟩
  rw [← depthStratumChartedSpace_eq k M]
  exact hk

/-- **Retracted relative perturbations of a map on a manifold with corners are generically
transverse**, as a density statement: under the hypotheses of
`ContMDiff.isNullSet_setOf_exists_not_transverse_retractFamily_quadrant`, without a measurable
structure on `V`, the `s ∈ U` for which the
restriction of `x ↦ r (e (h x) + β x • s)` to every depth stratum of `M` is transverse to `g` are
dense in `U`. -/
theorem _root_.ContMDiff.dense_setOf_forall_transverse_retractFamily_quadrant
    (hh : ContMDiff (𝓡c d) IP n h) (hW : IsOpen W) (hr : ContMDiffOn 𝓘(ℝ, V) IP n r W)
    (hrs : ∀ v ∈ W, Surjective (mfderiv 𝓘(ℝ, V) IP r v)) (hre : ∀ y, r (e y) = y)
    (he : ContMDiff IP 𝓘(ℝ, V) n e) (hβ : ContMDiff (𝓡c d) 𝓘(ℝ) n β) (hβ0 : ∀ x, 0 ≤ β x)
    (hUW : ∀ x, ∀ s ∈ U, e (h x) + β x • s ∈ W) (hg : ContMDiff IZ IP n g) (hgi : IsEmbedding g)
    (hk : ((d + finrank ℝ EZ - finrank ℝ EP + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htr : ∀ k, ∀ (x : (𝓡c d).depthStratum M k) z, β x = 0 → h x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
          (fun x : (𝓡c d).depthStratum M k ↦ h x) x).range ⊔
        (((tangentSpaceCast IP (g z) (h x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤) :
    Dense {s : U | ∀ k, ∀ p : (𝓡c d).depthStratum M k × Z,
      r (e (h p.1) + β p.1 • (s : V)) = g p.2 →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
            (fun x : (𝓡c d).depthStratum M k ↦ r (e (h x) + β x • (s : V))) p.1).range ⊔
          (((tangentSpaceCast IP (g p.2)
            (r (e (h p.1) + β p.1 • (s : V)))).toContinuousLinearMap).comp
              (mfderiv IZ IP g p.2)).range = ⊤} := by
  borelize V
  convert (hh.isNullSet_setOf_exists_not_transverse_retractFamily_quadrant hW hr hrs hre he hβ
    hβ0 hUW hg hgi hk htr).dense_compl using 1
  ext s
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]

end Quadrant

end TauCeti
