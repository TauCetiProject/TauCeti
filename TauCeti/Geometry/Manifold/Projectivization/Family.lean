/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.Incidence
public import TauCeti.Geometry.Manifold.Projectivization.ZeroLocus
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue.LocalEquations
public import TauCeti.Topology.Algebra.Projectivization.Incidence
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Topology.PathComponent

/-!
# Holomorphic families of projective complete intersections

Let `c` be a holomorphic family of homogeneous equations on complex projective space. Suppose
that the cone Jacobian has full row rank at every projective zero in every fibre. Then the
incidence space `complexProjectiveFamily c` is an embedded complex submanifold of the product,
and its first projection is a proper holomorphic submersion. Empty fibres are allowed.

The parameter space can be any finite-dimensional complex manifold. Holomorphy of `c` is tested
in continuous linear coordinates `e` on the product of homogeneous submodules, for example the
product of the monomial coordinates `homogeneousCoeffEquiv`. This keeps the module topology
and the actual polynomials as parameters. The universal example takes the inclusion of
`fullRankParameters`, the open complement of the projection of the bad-rank locus.

The affine chart equations are those of `projectiveIncidenceChartEquations`. Their derivative
in the projective variable is onto by the cone Jacobian test, so the theorem on families
defined by local regular equations applies. Combining `isSubmersion_fst` with the properness
theorem `isProperMap_fst` shows that nonempty fibres stay nonempty along paths through
full-rank parameters (`nonempty_complexProjectiveZeroLocus_iff_of_joined`).

## References

* J. Harris, *Algebraic Geometry: A First Course*, Lecture 14, for incidence correspondences.
-/

public section

open MvPolynomial Projectivization Manifold Set Module
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveFamily

variable {ι : Type*} {N n : ℕ} {d : ι → ℕ}

variable {P H B V : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  [TopologicalSpace H] {J : ModelWithCorners ℂ P H}
  [TopologicalSpace B] [ChartedSpace H B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {c : B → ∀ k, homogeneousSubmodule (Fin (n + 1)) ℂ (d k)}
  (e : (∀ k, homogeneousSubmodule (Fin (n + 1)) ℂ (d k)) ≃L[ℂ] V)
  (hc : ContMDiff J 𝓘(ℂ, V) ω (e ∘ c))
  (hrank : ∀ b, c b ∈ fullRankParameters (n + 1) d)

variable [Fintype ι]

include hc in
/-- The equations of a holomorphic family are holomorphic jointly in the parameter and the
projective point on each standard affine open. -/
theorem contMDiffOn_projectiveIncidenceChartEquations (i : Fin (n + 1)) :
    ContMDiffOn (J.prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ, ι → ℂ) ω
      (fun x : B × ℙ ℂ (Fin (n + 1) → ℂ) ↦ projectiveIncidenceChartEquations i
        (affineChart i x.2) (c x.1)) (univ ×ˢ affineOpen i) := by
  have h : ContDiff ℂ ω (fun q : (Fin n → ℂ) × V ↦
      projectiveIncidenceChartEquations i q.1 (e.symm q.2)) :=
    AnalyticOnNhd.contDiff fun z _ ↦
      analyticAt_projectiveIncidenceChartEquations_comp e.symm.toContinuousLinearMap i z
  have ha : ContMDiffOn (J.prod 𝓘(ℂ, Fin n → ℂ)) 𝓘(ℂ, Fin n → ℂ) ω
      (affineChart i ∘ Prod.snd) ((univ : Set B) ×ˢ affineOpen i) :=
    (contMDiffOn_affineChart i ω).comp contMDiff_snd.contMDiffOn fun _ hx ↦ hx.2
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    h.contMDiff.comp_contMDiffOn (ha.prodMk_space (hc.comp contMDiff_fst).contMDiffOn)

variable [FiniteDimensional ℂ P] [J.Boundaryless] [IsManifold J ω B]

include hc hrank in
private theorem exists_chartedSpace :
    ∃ C : ChartedSpace (Fin (finrank ℂ P + n - Fintype.card ι) → ℂ) (complexProjectiveFamily c),
      letI := C
      IsManifold 𝓘(ℂ, Fin (finrank ℂ P + n - Fintype.card ι) → ℂ) ω (complexProjectiveFamily c) ∧
      IsSmoothEmbedding 𝓘(ℂ, Fin (finrank ℂ P + n - Fintype.card ι) → ℂ)
        (J.prod 𝓘(ℂ, Fin n → ℂ)) ω (Subtype.val : complexProjectiveFamily c → _) ∧
      IsSubmersion 𝓘(ℂ, Fin (finrank ℂ P + n - Fintype.card ι) → ℂ) J ω
        (fun x : complexProjectiveFamily c ↦ x.val.1) := by
  have hdim : finrank ℂ (P × (Fin n → ℂ)) - finrank ℂ (ι → ℂ) =
      finrank ℂ P + n - Fintype.card ι := by
    simp [finrank_prod, finrank_fintype_fun_eq_card]
  rw [← hdim]
  apply exists_isSubmersion_fst_of_local_regular_equations (F := ι → ℂ) (by simp)
  intro x hx
  obtain ⟨i, hi⟩ := exists_mem_affineOpen x.2
  refine ⟨univ ×ˢ affineOpen i,
    fun b L ↦ projectiveIncidenceChartEquations i (affineChart i L) (c b),
    isOpen_univ.prod (isOpen_affineOpen i), ⟨mem_univ _, hi⟩,
    contMDiffOn_projectiveIncidenceChartEquations e hc i, ?_, fun y hy ↦ ?_⟩
  · have hz := mem_complexProjectiveFamily.mp hx
    have hp := fun k ↦ (mem_homogeneousSubmodule _ _).mp (c x.1 k).property
    simp only [isRegularPoint_iff]
    rw [funext (fun L : ℙ ℂ (Fin (n + 1) → ℂ) ↦
      projectiveIncidenceChartEquations_apply i (affineChart i L) (c x.1))]
    exact (surjective_mfderiv_eval_dehomogenize_affineChart_iff i hp hz hi).mpr
      (mem_fullRankParameters_iff.mp (hrank x.1) x.2 hz)
  · simpa only [mem_complexProjectiveFamily, mem_complexProjectiveIncidence] using
      mem_complexProjectiveIncidence_iff_projectiveIncidenceChartEquations_eq_zero
        (c y.1) hy.2

/-- The complex atlas on the total space of a full-rank holomorphic projective family.
Its inclusion into the product is an embedding and its projection is a submersion.
Use this as a local instance. -/
@[instance_reducible]
noncomputable def chartedSpace :
    ChartedSpace (Fin (finrank ℂ P + n - Fintype.card ι) → ℂ) (complexProjectiveFamily c) :=
  (exists_chartedSpace e hc hrank).choose

/-- The atlas on the total space is independent of the linear coordinates used to
express holomorphy of the coefficients. -/
theorem chartedSpace_eq {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    (e' : (∀ k, homogeneousSubmodule (Fin (n + 1)) ℂ (d k)) ≃L[ℂ] V')
    (hc' : ContMDiff J 𝓘(ℂ, V') ω (e' ∘ c)) :
    chartedSpace e hc hrank = chartedSpace e' hc' hrank := by
  unfold chartedSpace
  rfl

/-- With the atlas `chartedSpace`, the total space of a full-rank holomorphic family is a
complex-analytic manifold of dimension `dim B + n - |ι|`. -/
theorem isManifold :
    letI := chartedSpace e hc hrank
    IsManifold 𝓘(ℂ, Fin (finrank ℂ P + n - Fintype.card ι) → ℂ) ω
      (complexProjectiveFamily c) :=
  (exists_chartedSpace e hc hrank).choose_spec.1

/-- The family is an embedded complex submanifold of the product with projective space. -/
theorem isSmoothEmbedding_subtypeVal :
    letI := chartedSpace e hc hrank
    IsSmoothEmbedding 𝓘(ℂ, Fin (finrank ℂ P + n - Fintype.card ι) → ℂ)
      (J.prod 𝓘(ℂ, Fin n → ℂ)) ω (Subtype.val : complexProjectiveFamily c → _) :=
  (exists_chartedSpace e hc hrank).choose_spec.2.1

/-- **Holomorphic submersion theorem for projective families.** When the cone Jacobian is
onto at every projective zero of each member, the projection to the base is locally a
holomorphic coordinate projection. -/
theorem isSubmersion_fst :
    letI := chartedSpace e hc hrank
    IsSubmersion 𝓘(ℂ, Fin (finrank ℂ P + n - Fintype.card ι) → ℂ) J ω
      (fun x : complexProjectiveFamily c ↦ x.val.1) :=
  (exists_chartedSpace e hc hrank).choose_spec.2.2

/-- The comparison map for a holomorphic change of base is holomorphic for the family
atlases. Its projective component is unchanged. -/
theorem contMDiff_baseChange {Q G A : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [FiniteDimensional ℂ Q] [TopologicalSpace G] {K : ModelWithCorners ℂ Q G} [K.Boundaryless]
    [TopologicalSpace A] [ChartedSpace G A] [IsManifold K ω A] {f : A → B}
    (hf : ContMDiff K J ω f) :
    letI := chartedSpace e hc hrank
    letI := chartedSpace (c := c ∘ f) e (hc.comp hf) (fun a ↦ hrank (f a))
    ContMDiff 𝓘(ℂ, Fin (finrank ℂ Q + n - Fintype.card ι) → ℂ)
      𝓘(ℂ, Fin (finrank ℂ P + n - Fintype.card ι) → ℂ) ω (baseChange c f) := by
  let := chartedSpace e hc hrank
  let := chartedSpace (c := c ∘ f) e (hc.comp hf) (fun a ↦ hrank (f a))
  have h := (isSmoothEmbedding_subtypeVal (c := c ∘ f) e (hc.comp hf)
    (fun a ↦ hrank (f a))).contMDiff
  apply (isSmoothEmbedding_subtypeVal e hc hrank).contMDiff_iff_comp.mpr
  simpa only [Function.comp_def, coe_baseChange] using (hf.comp h.fst).prodMk h.snd

/-- The canonical fibre identification followed by inclusion into the total space is a
holomorphic embedding of the zero locus with its projective slice atlas. -/
theorem isSmoothEmbedding_fiberHomeomorph_val (b : B) :
    letI := chartedSpace e hc hrank
    letI := complexProjectiveZeroLocusChartedSpace
      (fun k ↦ (mem_homogeneousSubmodule _ _).mp (c b k).property)
      isOpen_univ (inter_univ _).symm (mem_fullRankParameters_iff.mp (hrank b))
    IsSmoothEmbedding 𝓘(ℂ, Fin (n - Fintype.card ι) → ℂ)
      𝓘(ℂ, Fin (finrank ℂ P + n - Fintype.card ι) → ℂ) ω
      (fun L ↦ (fiberHomeomorph c b L).val) := by
  have hp := fun k ↦ (mem_homogeneousSubmodule _ _).mp (c b k).property
  have hb := mem_fullRankParameters_iff.mp (hrank b)
  let := chartedSpace e hc hrank
  have := isManifold e hc hrank
  let := complexProjectiveZeroLocusChartedSpace hp isOpen_univ (inter_univ _).symm hb
  have := isManifold_complexProjectiveZeroLocus hp isOpen_univ (inter_univ _).symm hb ω
  have hi := isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus hp isOpen_univ
    (inter_univ _).symm hb ω
  have he := isSmoothEmbedding_subtypeVal e hc hrank
  have hd : ContMDiff 𝓘(ℂ, Fin (n - Fintype.card ι) → ℂ)
      𝓘(ℂ, Fin (finrank ℂ P + n - Fintype.card ι) → ℂ) ω
      (fun L ↦ (fiberHomeomorph c b L).val) := by
    apply he.contMDiff_iff_comp.mpr
    simp only [Function.comp_def, coe_fiberHomeomorph_apply]
    exact contMDiff_const.prodMk hi.contMDiff
  refine ⟨hd.isImmersion_of_isImmersion_comp (by simp)
    (fun _ ↦ he.contMDiff.snd.mdifferentiableAt (by simp)) ?_,
    Topology.IsEmbedding.subtypeVal.comp (fiberHomeomorph c b).isEmbedding⟩
  simpa only [Function.comp_def, coe_fiberHomeomorph_apply] using hi.isImmersion

/-! ### The universal family -/

/-- The model space of monomial coefficients for systems of degrees `d` in `N` variables. -/
abbrev CoefficientModel (N : ℕ) (d : ι → ℕ) :=
  ∀ k, {s : Fin N →₀ ℕ // s.degree = d k} → ℂ

/-- Monomial coordinates on the product of homogeneous polynomial spaces. -/
noncomputable abbrev coefficientEquiv (N : ℕ) (d : ι → ℕ) :
    (∀ k, homogeneousSubmodule (Fin N) ℂ (d k)) ≃L[ℂ] CoefficientModel N d :=
  ContinuousLinearEquiv.piCongrRight fun k ↦ homogeneousCoeffEquiv (d k)

/-- The atlas on systems of homogeneous polynomials given by monomial coordinates.
Use this as a local instance. -/
@[instance_reducible]
noncomputable def coefficientChartedSpace (N : ℕ) (d : ι → ℕ) :
    ChartedSpace (CoefficientModel N d) (∀ k, homogeneousSubmodule (Fin N) ℂ (d k)) :=
  (coefficientEquiv N d).toHomeomorph.pullbackChartedSpace

attribute [local instance] coefficientChartedSpace

/-- Systems of homogeneous polynomials form a complex manifold in monomial coordinates. -/
theorem isManifold_coefficientChartedSpace (N : ℕ) (d : ι → ℕ) (r : ℕ∞ω) :
    IsManifold 𝓘(ℂ, CoefficientModel N d) r (∀ k, homogeneousSubmodule (Fin N) ℂ (d k)) :=
  (coefficientEquiv N d).toHomeomorph.pullback_isManifold 𝓘(ℂ, CoefficientModel N d) r

attribute [local instance] isManifold_coefficientChartedSpace

/-- The inclusion of the full-rank open set is holomorphic in monomial coordinates. -/
theorem contMDiff_coefficientEquiv_comp_subtypeVal (N : ℕ) (d : ι → ℕ) :
    ContMDiff 𝓘(ℂ, CoefficientModel N d) 𝓘(ℂ, CoefficientModel N d) ω
      (coefficientEquiv N d ∘ (Subtype.val : fullRankParameters N d → _)) := by
  have h := ((coefficientEquiv N d).toHomeomorph.pullbackDiffeomorph
    𝓘(ℂ, CoefficientModel N d) ω).contMDiff
  rw [Homeomorph.coe_pullbackDiffeomorph] at h
  exact h.comp contMDiff_subtypeVal

/-- The universal incidence projection over the full-rank parameter locus is a
holomorphic submersion. -/
theorem isSubmersion_fst_fullRankParameters (n : ℕ) (d : ι → ℕ) :
    let c := (Subtype.val : fullRankParameters (n + 1) d → _)
    letI := chartedSpace (c := c) (coefficientEquiv (n + 1) d)
      (contMDiff_coefficientEquiv_comp_subtypeVal (n + 1) d) (fun b ↦ b.property)
    IsSubmersion 𝓘(ℂ, Fin (finrank ℂ (CoefficientModel (n + 1) d) + n - Fintype.card ι) → ℂ)
      𝓘(ℂ, CoefficientModel (n + 1) d) ω (fun x : complexProjectiveFamily c ↦ x.val.1) :=
  isSubmersion_fst (coefficientEquiv (n + 1) d)
    (contMDiff_coefficientEquiv_comp_subtypeVal (n + 1) d) (fun b ↦ b.property)

omit [Fintype ι] in
/-- Among full-rank systems, those with a nonempty projective zero locus form an open
and closed set, hence a union of connected components. Empty zero loci are allowed. -/
theorem isClopen_setOf_nonempty_complexProjectiveZeroLocus [Finite ι] (N : ℕ) (d : ι → ℕ) :
    IsClopen {p : fullRankParameters N d |
      (complexProjectiveZeroLocus fun k ↦ (p.val k : MvPolynomial (Fin N) ℂ)).Nonempty} := by
  cases N with
  | zero => simp [isClopen_empty]
  | succ n =>
    let := Fintype.ofFinite ι
    let Φ := coefficientEquiv (n + 1) d
    let c := (Subtype.val : fullRankParameters (n + 1) d → _)
    have hc := contMDiff_coefficientEquiv_comp_subtypeVal (n + 1) d
    have hr : ∀ b, c b ∈ fullRankParameters (n + 1) d := fun b ↦ b.property
    let := chartedSpace Φ hc hr
    have := isManifold Φ hc hr
    have hπ := isSubmersion_fst_fullRankParameters n d
    have hclosed := (isProperMap_fst c continuous_subtypeVal).isClosedMap.isClosed_range
    have hrange : Set.range (fun x : complexProjectiveFamily c ↦ x.val.1) =
        {p : fullRankParameters (n + 1) d |
          (complexProjectiveZeroLocus fun k ↦
            (p.val k : MvPolynomial (Fin (n + 1)) ℂ)).Nonempty} := by
      ext b
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.val.2, mem_complexProjectiveFamily.mp x.property⟩
      · rintro ⟨L, hL⟩
        exact ⟨⟨(b, L), mem_complexProjectiveFamily.mpr hL⟩, rfl⟩
    rw [← hrange]
    exact ⟨hclosed, hπ.isOpenMap.isOpen_range⟩

omit [Fintype ι] in
/-- A path through full-rank systems preserves nonemptiness of the projective zero locus. -/
theorem nonempty_complexProjectiveZeroLocus_iff_of_joined [Finite ι]
    {p q : fullRankParameters N d} (h : Joined p q) :
    (complexProjectiveZeroLocus fun k ↦ (p.val k : MvPolynomial (Fin N) ℂ)).Nonempty ↔
      (complexProjectiveZeroLocus fun k ↦ (q.val k : MvPolynomial (Fin N) ℂ)).Nonempty := by
  have hc := isClopen_setOf_nonempty_complexProjectiveZeroLocus N d
  exact ⟨fun hp ↦ hc.pathComponent_subset p hp h, fun hq ↦ hc.pathComponent_subset q hq h.symm⟩

end TauCeti.ComplexProjectiveFamily
