/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.DenseRange
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Range

/-!
# Polar decomposition of adjointable maps between Hilbert C⋆-modules

Let `T : E → F` be an adjointable map between complete Hilbert C⋆-modules over `A`, with modulus
`|T| = √(T* T)`. Write `M` for the closure of the range of `T*` (which is also the closure of the
range of `|T|`) and `N` for the closure of the range of `T`. In a Hilbert space every operator
factors as `T = V |T|` with `V` a partial isometry with initial space `M` and final space `N`.
In a Hilbert C⋆-module such a factorization exists exactly when `M` and `N` are both orthogonally
complemented, and it is then unique.

When `M` and `N` are orthogonally complemented, the *polar factor*
`TauCeti.AdjointableMap.polarFactor T hM hN` is the adjointable map that sends `|T| x` to `T x`
and vanishes on `M⊥`, which is the kernel of `T`. On `M` it is the continuous extension of the
rule `|T| x ↦ T x`, which preserves `A`-valued inner products because
`⟪|T| x, |T| y⟫_A = ⟪T x, T y⟫_A`; it is adjointable because `N` is complemented. Its initial
projection `V* V` is the orthogonal projection onto `M`, and its final projection `V V*` is the
orthogonal projection onto `N`.

The complementation hypotheses are necessary: if `V` is a partial isometry with `V |T| = T`
whose initial and final projections are the projections onto `M` and `N`, then these projections
witness that `M` and `N` are complemented
(`TauCeti.AdjointableMap.exists_comp_abs_eq_iff_isOrthogonallyComplemented`). When `T*` has dense
range, `M` is the whole module and the polar factor is the isometry
`TauCeti.AdjointableMap.polarIsometry` (`TauCeti.AdjointableMap.coe_polarFactor_of_denseRange`).

## Main declarations

* `TauCeti.AdjointableMap.polarFactor`: the polar factor `V` of `T`, for complemented `M` and `N`.
* `TauCeti.AdjointableMap.polarFactor_comp_abs`: the polar decomposition `V |T| = T`.
* `TauCeti.AdjointableMap.adjoint_polarFactor_apply_polarFactor` and
  `TauCeti.AdjointableMap.polarFactor_apply_adjoint_polarFactor`: the initial and final
  projections `V* V` and `V V*` are the orthogonal projections onto `M` and `N`.
* `TauCeti.AdjointableMap.polarFactor_apply_eq_zero_iff`,
  `TauCeti.AdjointableMap.range_polarFactor`: `V` has the kernel of `T`, and its range is the
  closure of the range of `T`.
* `TauCeti.AdjointableMap.adjoint_polarFactor_comp`: `V* T = |T|`.
* `TauCeti.AdjointableMap.eq_polarFactor_iff`,
  `TauCeti.AdjointableMap.eq_polarFactor_of_range_adjoint_comp_self_subset`: uniqueness of the polar
  factor.
* `TauCeti.AdjointableMap.exists_comp_abs_eq_iff_isOrthogonallyComplemented`: `T` has a polar
  decomposition with the support projections onto `M` and `N` if and only if `M` and `N` are
  orthogonally complemented.

## References

* N. Liu, W. Luo and Q. Xu, *The polar decomposition for adjointable operators on Hilbert
  C⋆-modules and centered operators*, Adv. Oper. Theory 3 (2018), Theorem 3.8 and Remark 3.11.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 3.
-/

public section

namespace TauCeti.AdjointableMap

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F] [CompleteSpace F]

/-! ### The isometry `|T| x ↦ T x` on the closure of the range of `T*` -/

section Isometry

variable (T : AdjointableMap A E F)

omit [CompleteSpace F] in
private theorem abs_apply_mem (x : E) : T.abs x ∈ T.adjoint.rangeSubmodule.topologicalClosure := by
  rw [← topologicalClosure_rangeSubmodule_abs]
  exact CStarSubmodule.le_topologicalClosure _ (mem_rangeSubmodule.2 ⟨x, rfl⟩)

omit [CompleteSpace F] in
private theorem denseRange_codRestrict_abs :
    DenseRange (T.abs.codRestrict _ (abs_apply_mem T)) := by
  refine (Subtype.dense_iff (s := (T.adjoint.rangeSubmodule.topologicalClosure : Set E))).2
    fun y hy ↦ closure_mono (s := Set.range T.abs) ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, coe_codRestrict_apply _ _ _ x⟩
  · rwa [← coe_rangeSubmodule, ← CStarSubmodule.mem_topologicalClosure,
      topologicalClosure_rangeSubmodule_abs]

/-- The continuous extension of the norm-preserving rule `|T| x ↦ T x` from the range of `|T|` to
its closure, the closure of the range of `T*`. -/
private noncomputable def polarAux : T.adjoint.rangeSubmodule.topologicalClosure →ₗᵢ[ℂ] F :=
  T.toContinuousLinearMap.toLinearMap.extendOfIsometry
    (e := (T.abs.codRestrict _ (abs_apply_mem T)).toContinuousLinearMap.toLinearMap)
    (denseRange_codRestrict_abs T) fun x ↦ by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, toContinuousLinearMap_apply,
        toContinuousLinearMap_apply,
        ← (CStarSubmodule.subtypeₗᵢ T.adjoint.rangeSubmodule.topologicalClosure).norm_map,
        CStarSubmodule.subtypeₗᵢ_apply, coe_codRestrict_apply, norm_abs_apply]

private theorem polarAux_codRestrict (x : E) :
    polarAux T (T.abs.codRestrict _ (abs_apply_mem T) x) = T x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

private theorem inner_polarAux (m m' : T.adjoint.rangeSubmodule.topologicalClosure) :
    inner A (polarAux T m) (polarAux T m') = inner A (m : E) (m' : E) := by
  refine (denseRange_codRestrict_abs T).induction_on₂
    (p := fun m m' ↦ inner A (polarAux T m) (polarAux T m') = inner A (m : E) (m' : E))
    (isClosed_eq ?_ ?_) (fun x y ↦ ?_) m m'
  · exact CStarModule.continuous_inner.comp
      (((polarAux T).continuous.comp continuous_fst).prodMk
        ((polarAux T).continuous.comp continuous_snd))
  · exact CStarModule.continuous_inner.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))
  · rw [polarAux_codRestrict, polarAux_codRestrict, coe_codRestrict_apply, coe_codRestrict_apply,
      inner_abs_abs]

private theorem range_polarAux : Set.range (polarAux T) = closure (Set.range T) := by
  have : CompleteSpace T.adjoint.rangeSubmodule.topologicalClosure :=
    (CStarSubmodule.isClosed_topologicalClosure _).completeSpace_coe
  have hrange : Set.range T ⊆ Set.range (polarAux T) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, polarAux_codRestrict T x⟩
  refine subset_antisymm ?_ <| closure_minimal hrange <|
    ((polarAux T).isometry.isUniformInducing.isComplete_range).isClosed
  have h := (polarAux T).continuous.range_subset_closure_image_dense
    (denseRange_codRestrict_abs T)
  rwa [← Set.range_comp, show polarAux T ∘ T.abs.codRestrict _ (abs_apply_mem T) = T from
    funext (polarAux_codRestrict T)] at h

private theorem polarAux_mem (m : T.adjoint.rangeSubmodule.topologicalClosure) :
    polarAux T m ∈ T.rangeSubmodule.topologicalClosure := by
  rw [CStarSubmodule.mem_topologicalClosure, coe_rangeSubmodule, ← range_polarAux]
  exact Set.mem_range_self m

omit [CompleteSpace E] [CompleteSpace F] in
/-- `T` vanishes exactly on the orthogonal complement of the closure of the range of `T*`. -/
private theorem apply_eq_zero_iff_mem_orthogonal {x : E} :
    T x = 0 ↔ x ∈ T.adjoint.rangeSubmodule.topologicalClosure.orthogonal := by
  rw [CStarSubmodule.orthogonal_topologicalClosure,
    ← kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint, mem_kerSubmodule]

end Isometry

/-! ### The polar factor -/

section PolarFactor

variable {T : AdjointableMap A E F}
  (hM : T.adjoint.rangeSubmodule.topologicalClosure.IsOrthogonallyComplemented)
  (hN : T.rangeSubmodule.topologicalClosure.IsOrthogonallyComplemented)

private theorem exists_polarAux_eq_starProjection (y : F) :
    ∃ m, polarAux T m = hN.starProjection y := by
  have h := hN.starProjection_apply_mem y
  rwa [CStarSubmodule.mem_topologicalClosure, coe_rangeSubmodule, ← range_polarAux] at h

private theorem inner_polarAux_orthogonalProjectionOnto (x : E) (y : F) :
    inner A (polarAux T (hM.orthogonalProjectionOnto x)) y =
      inner A x ((exists_polarAux_eq_starProjection hN y).choose : E) := by
  set m := (exists_polarAux_eq_starProjection hN y).choose
  have hm : polarAux T m = hN.starProjection y :=
    (exists_polarAux_eq_starProjection hN y).choose_spec
  rw [← hN.starProjection_apply_of_mem (polarAux_mem T (hM.orthogonalProjectionOnto x)),
    hN.isAdjointPair_starProjection.inner_eq_cstarModule, ← hm, inner_polarAux,
    hM.coe_orthogonalProjectionOnto_apply, hM.isAdjointPair_starProjection.inner_eq_cstarModule,
    hM.starProjection_apply_of_mem m.property]

variable (T) in
/-- **The polar factor** of an adjointable map `T : E → F` for which the closures `M` of the range
of `T*` and `N` of the range of `T` are orthogonally complemented: the partial isometry `V` with
`V |T| = T` (`polarFactor_comp_abs`) that vanishes on the kernel of `T`
(`polarFactor_apply_eq_zero_iff`). Its initial projection `V* V` is the orthogonal projection onto
`M`, and its final projection `V V*` is the orthogonal projection onto `N`. -/
noncomputable def polarFactor : AdjointableMap A E F :=
  ofAdjointPair (fun x ↦ polarAux T (hM.orthogonalProjectionOnto x))
    (fun y ↦ ((exists_polarAux_eq_starProjection hN y).choose : E))
    (inner_polarAux_orthogonalProjectionOnto hM hN)

private theorem polarFactor_apply (x : E) :
    T.polarFactor hM hN x = polarAux T (hM.orthogonalProjectionOnto x) :=
  ofAdjointPair_apply _ _ _ x

private theorem polarFactor_apply_coe (m : T.adjoint.rangeSubmodule.topologicalClosure) :
    T.polarFactor hM hN m = polarAux T m := by
  rw [polarFactor_apply, hM.orthogonalProjectionOnto_apply_self]

private theorem polarAux_adjoint_polarFactor (y : F) :
    ∃ m : T.adjoint.rangeSubmodule.topologicalClosure,
      (T.polarFactor hM hN).adjoint y = m ∧ polarAux T m = hN.starProjection y :=
  ⟨_, adjoint_ofAdjointPair_apply _ _ _ y,
    (exists_polarAux_eq_starProjection hN y).choose_spec⟩

/-- The polar factor sends `|T| x` to `T x`. -/
@[simp]
theorem polarFactor_apply_abs (x : E) : T.polarFactor hM hN (T.abs x) = T x := by
  rw [← coe_codRestrict_apply T.abs _ (abs_apply_mem T) x, polarFactor_apply_coe,
    polarAux_codRestrict]

/-- **Polar decomposition** `T = V |T|` for the polar factor `V` of `T`. -/
@[simp]
theorem polarFactor_comp_abs : (T.polarFactor hM hN).comp T.abs = T :=
  ext fun x ↦ by rw [comp_apply, polarFactor_apply_abs]

/-- The polar factor vanishes exactly on the kernel of `T`. -/
@[simp]
theorem polarFactor_apply_eq_zero_iff {x : E} : T.polarFactor hM hN x = 0 ↔ T x = 0 := by
  rw [polarFactor_apply, map_eq_zero_iff _ (polarAux T).injective,
    hM.orthogonalProjectionOnto_apply_eq_zero_iff, apply_eq_zero_iff_mem_orthogonal]

/-- The initial projection `V* V` of the polar factor `V` of `T` is the orthogonal projection onto
the closure of the range of `T*`. -/
@[simp]
theorem adjoint_polarFactor_apply_polarFactor (x : E) :
    (T.polarFactor hM hN).adjoint (T.polarFactor hM hN x) = hM.starProjection x := by
  obtain ⟨m, hm, hm'⟩ := polarAux_adjoint_polarFactor hM hN (T.polarFactor hM hN x)
  rw [hm, ← hM.coe_orthogonalProjectionOnto_apply]
  refine congrArg Subtype.val ((polarAux T).injective ?_)
  rw [hm', polarFactor_apply, hN.starProjection_apply_of_mem (polarAux_mem T _)]

/-- The final projection `V V*` of the polar factor `V` of `T` is the orthogonal projection onto
the closure of the range of `T`. -/
@[simp]
theorem polarFactor_apply_adjoint_polarFactor (y : F) :
    T.polarFactor hM hN ((T.polarFactor hM hN).adjoint y) = hN.starProjection y := by
  obtain ⟨m, hm, hm'⟩ := polarAux_adjoint_polarFactor hM hN y
  rw [hm, polarFactor_apply_coe, hm']

/-- The adjoint of the polar factor `V` of `T` recovers the modulus: `V* T = |T|`. -/
@[simp]
theorem adjoint_polarFactor_comp : (T.polarFactor hM hN).adjoint.comp T = T.abs :=
  ext fun x ↦ by
    rw [comp_apply, ← polarFactor_apply_abs hM hN x, adjoint_polarFactor_apply_polarFactor,
      hM.starProjection_apply_of_mem (abs_apply_mem T x)]

/-- The range of the polar factor of `T` is the closure of the range of `T`. -/
theorem range_polarFactor : Set.range (T.polarFactor hM hN) = closure (Set.range T) := by
  rw [← range_polarAux]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (polarFactor_apply hM hN x).symm⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨m, polarFactor_apply_coe hM hN m⟩

/-- The initial projection `V* V` of the polar factor `V` of `T` is a star projection. -/
theorem isStarProjection_adjoint_polarFactor_comp_polarFactor :
    IsStarProjection ((T.polarFactor hM hN).adjoint.comp (T.polarFactor hM hN)) :=
  hM.isStarProjection_of_forall_apply_eq fun x ↦ by
    rw [comp_apply, adjoint_polarFactor_apply_polarFactor]

/-- The final projection `V V*` of the polar factor `V` of `T` is a star projection. -/
theorem isStarProjection_polarFactor_comp_adjoint_polarFactor :
    IsStarProjection ((T.polarFactor hM hN).comp (T.polarFactor hM hN).adjoint) :=
  hN.isStarProjection_of_forall_apply_eq fun y ↦ by
    rw [comp_apply, polarFactor_apply_adjoint_polarFactor]

/-- The initial space of the polar factor of `T`, the range of `V* V`, is the closure of the range
of `T*`. -/
theorem range_adjoint_polarFactor_comp_polarFactor :
    Set.range ((T.polarFactor hM hN).adjoint.comp (T.polarFactor hM hN)) =
      closure (Set.range T.adjoint) := by
  have h : ⇑((T.polarFactor hM hN).adjoint.comp (T.polarFactor hM hN)) = hM.starProjection :=
    funext fun x ↦ by rw [comp_apply, adjoint_polarFactor_apply_polarFactor]
  rw [h, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range, hM.range_starProjection,
    CStarSubmodule.coe_toSubmodule, CStarSubmodule.coe_topologicalClosure, coe_rangeSubmodule]

/-- The final space of the polar factor of `T`, the range of `V V*`, is the closure of the range
of `T`. -/
theorem range_polarFactor_comp_adjoint_polarFactor :
    Set.range ((T.polarFactor hM hN).comp (T.polarFactor hM hN).adjoint) =
      closure (Set.range T) := by
  have h : ⇑((T.polarFactor hM hN).comp (T.polarFactor hM hN).adjoint) = hN.starProjection :=
    funext fun y ↦ by rw [comp_apply, polarFactor_apply_adjoint_polarFactor]
  rw [h, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range, hN.range_starProjection,
    CStarSubmodule.coe_toSubmodule, CStarSubmodule.coe_topologicalClosure, coe_rangeSubmodule]

/-- When `T*` has dense range, the polar factor of `T` is the isometry
`TauCeti.AdjointableMap.polarIsometry`. -/
theorem coe_polarFactor_of_denseRange (hT : DenseRange T.adjoint) :
    ⇑(T.polarFactor hM hN) = T.polarIsometry hT :=
  (polarIsometry_unique T hT (T.polarFactor hM hN).continuous (polarFactor_apply_abs hM hN)).symm

/-! ### Uniqueness -/

/-- **Uniqueness of the polar factor.** An adjointable map `V` with `V |T| = T` that vanishes on
the kernel of `T` is the polar factor of `T`. -/
theorem eq_polarFactor {V : AdjointableMap A E F} (hV : V.comp T.abs = T)
    (hV₀ : ∀ x, T x = 0 → V x = 0) : V = T.polarFactor hM hN := by
  have hon : Set.EqOn V (T.polarFactor hM hN) (closure (Set.range T.abs)) := by
    refine Set.EqOn.closure ?_ V.continuous (T.polarFactor hM hN).continuous
    rintro _ ⟨x, rfl⟩
    rw [← comp_apply V, hV, polarFactor_apply_abs]
  refine ext fun x ↦ ?_
  have hp : hM.starProjection x ∈ closure (Set.range T.abs) := by
    rw [← coe_rangeSubmodule, ← CStarSubmodule.coe_topologicalClosure,
      topologicalClosure_rangeSubmodule_abs]
    exact hM.starProjection_apply_mem x
  have hk : T (x - hM.starProjection x) = 0 :=
    (apply_eq_zero_iff_mem_orthogonal T).2 (hM.sub_starProjection_mem_orthogonal x)
  have hx : x = hM.starProjection x + (x - hM.starProjection x) := (add_sub_cancel _ _).symm
  rw [hx, map_add, map_add, hV₀ _ hk, (polarFactor_apply_eq_zero_iff hM hN).2 hk, hon hp]

/-- **Uniqueness of the polar factor.** An adjointable map `V` is the polar factor of `T` if and
only if `V |T| = T` and `V` vanishes on the kernel of `T`. -/
theorem eq_polarFactor_iff {V : AdjointableMap A E F} :
    V = T.polarFactor hM hN ↔ V.comp T.abs = T ∧ ∀ x, T x = 0 → V x = 0 := by
  refine ⟨?_, fun ⟨hV, hV₀⟩ ↦ eq_polarFactor hM hN hV hV₀⟩
  rintro rfl
  exact ⟨polarFactor_comp_abs hM hN, fun x ↦ (polarFactor_apply_eq_zero_iff hM hN).2⟩

/-- **Uniqueness of the polar decomposition with prescribed initial space.** An adjointable map `V`
with `V |T| = T` whose initial projection `V* V` takes values in the closure of the range of `T*`
is the polar factor of `T`. -/
theorem eq_polarFactor_of_range_adjoint_comp_self_subset {V : AdjointableMap A E F}
    (hV : V.comp T.abs = T) (hr : Set.range (V.adjoint.comp V) ⊆ closure (Set.range T.adjoint)) :
    V = T.polarFactor hM hN := by
  refine eq_polarFactor hM hN hV fun x hx ↦ ?_
  have hmem : V.adjoint (V x) ∈ T.adjoint.rangeSubmodule.topologicalClosure := by
    rw [CStarSubmodule.mem_topologicalClosure, coe_rangeSubmodule]
    exact hr ⟨x, comp_apply _ _ _⟩
  rw [← CStarModule.inner_self (A := A), ← V.adjoint_inner_right]
  exact CStarSubmodule.inner_left_of_mem_orthogonal hmem
    ((apply_eq_zero_iff_mem_orthogonal T).1 hx)

end PolarFactor

/-! ### Existence of polar decompositions -/

omit [StarOrderedRing A] [CompleteSpace E] [CompleteSpace F] in
/-- A C⋆-submodule that is the range of an adjointable star projection is orthogonally
complemented. -/
private theorem isOrthogonallyComplemented_of_isStarProjection {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [SMul A G] [CStarModule A G] {P : AdjointableMap A G G}
    (hP : IsStarProjection P) {K : CStarSubmodule A G} (hK : Set.range P = K) :
    K.IsOrthogonallyComplemented := by
  refine CStarSubmodule.isOrthogonallyComplemented_iff_exists_selfAdjoint_idempotent.mpr
    ⟨P, ?_, fun x ↦ ?_, hK⟩
  · have h := P.isAdjointPair
    rwa [← star_eq_adjoint P, hP.isSelfAdjoint.star_eq] at h
  · simpa [mul_def] using DFunLike.congr_fun hP.isIdempotentElem.eq x

/-- **Polar decomposition in Hilbert C⋆-modules.** An adjointable map `T` factors as `T = V |T|`
for an adjointable `V` whose initial projection `V* V` and final projection `V V*` are star
projections onto the closures of the ranges of `T*` and of `T` if and only if these two closures
are orthogonally complemented. Such a `V` is the polar factor `TauCeti.AdjointableMap.polarFactor`
(`eq_polarFactor_of_range_adjoint_comp_self_subset`). -/
theorem exists_comp_abs_eq_iff_isOrthogonallyComplemented (T : AdjointableMap A E F) :
    (∃ V : AdjointableMap A E F, V.comp T.abs = T ∧
      IsStarProjection (V.adjoint.comp V) ∧
      Set.range (V.adjoint.comp V) = closure (Set.range T.adjoint) ∧
      IsStarProjection (V.comp V.adjoint) ∧
      Set.range (V.comp V.adjoint) = closure (Set.range T)) ↔
      T.adjoint.rangeSubmodule.topologicalClosure.IsOrthogonallyComplemented ∧
        T.rangeSubmodule.topologicalClosure.IsOrthogonallyComplemented := by
  constructor
  · rintro ⟨V, -, hP, hPr, hQ, hQr⟩
    refine ⟨isOrthogonallyComplemented_of_isStarProjection hP ?_,
      isOrthogonallyComplemented_of_isStarProjection hQ ?_⟩
    · rw [hPr, CStarSubmodule.coe_topologicalClosure, coe_rangeSubmodule]
    · rw [hQr, CStarSubmodule.coe_topologicalClosure, coe_rangeSubmodule]
  · rintro ⟨hM, hN⟩
    exact ⟨T.polarFactor hM hN, polarFactor_comp_abs hM hN,
      isStarProjection_adjoint_polarFactor_comp_polarFactor hM hN,
      range_adjoint_polarFactor_comp_polarFactor hM hN,
      isStarProjection_polarFactor_comp_adjoint_polarFactor hM hN,
      range_polarFactor_comp_adjoint_polarFactor hM hN⟩

end TauCeti.AdjointableMap
