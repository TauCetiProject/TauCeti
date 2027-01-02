/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.AlmostComplex
public import TauCeti.Analysis.Fredholm.Regularity
import TauCeti.Analysis.Fredholm.Stabilization

/-!
# Determinant lines of Fredholm operators on a scale of spaces

Let `T : E → F` be a Fredholm operator and `T' : E' → F'` the same operator on more regular
elements: `T (i x) = j (T' x)` for injective maps `i : E' → E` and `j : F' → F`, with `j` of dense
range and the *regularity property* that `T x = j y` only when `x = i x'` for some `x'`. The model
is an elliptic operator `P : W^{k+m,p} → W^{k,p}` and its restriction to a higher regularity or a
higher exponent. Then `i` identifies the kernels and `j` the cokernels
(`LinearMap.kerEquivOfRegularity`, `LinearMap.cokerEquivOfRegularity`), and so the determinant
lines `det (ker T') ⊗ (det (coker T'))^*` and `det (ker T) ⊗ (det (coker T))^*`
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`).

This file shows that these identifications are compatible with the way determinant lines of
families of Fredholm operators are oriented, so that an orientation obtained by transport along a
path does not depend on the regularity level at which the operators are realized.

* **Coherence.** For continuous families `T x` and `T' x` related by such squares at every `x`,
  the identifications carry a family coherent for `T'` to a family coherent for `T`
  (`TauCeti.IsDetLineCoherentWithinAt.detLineEquivOfRegularity`,
  `TauCeti.IsDetLineCoherentOn.detLineEquivOfRegularity`). A kernel chart of `T x₀` can be
  stabilized inside the dense range of `j`
  (`ContinuousLinearMap.IsFredholm.exists_stabilization_kernel_coordinates`); its stabilizing
  directions are then the images under `j` of directions in `F'`, which, with the kernel
  coordinate read through `i`, form a kernel chart of `T' x` reading corresponding elements of the
  determinant lines in the same way (`ContinuousLinearMap.detLineChartEquiv_detLineCongrKerCoker`).
* **Transport.** Consequently orientation transport along `T` is orientation transport along
  `T'`, conjugated by the identifications at the two ends
  (`TauCeti.detLineOrientationTransport_map_detLineEquivOfRegularity`).
* **Canonical orientations.** If moreover `i` and `j` intertwine almost complex structures, they
  identify complex orientations of complex-linear operators
  (`TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_complexDetLineOrientation`), and
  therefore the canonical
  orientations of compact perturbations of complex-linear Fredholm operators, transported from
  the complex orientation along the segment
  (`TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation`). This
  is the input for showing that canonical orientations of realizations of real Cauchy–Riemann
  operators do not depend on the exponent; see
  `TauCeti.IsRealCauchyRiemannOperator.map_detLineEquivOfRegularity_canonicalDetLineOrientation`.
* **The canonical orientation on regular elements.** Through a regularity square
  `B (i x) = j (T' x)` the canonical orientation of `B` is read on the determinant line of `T'`,
  although `E'` and `F'` carry no topology
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`). It is the unique
  orientation of `det T'` that the identification carries to the canonical orientation of `B`
  (`TauCeti.IsComplexLinearMap.eq_canonicalDetLineOrientationOfRegularity_iff`), and it does not
  depend on the regularity level through which it is read
  (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_of_comp`). When `B` is
  itself the complex-linear operator and `T'` is complex linear, it is the complex orientation of
  `T'` (`TauCeti.IsComplexLinearMap.`
  `canonicalDetLineOrientationOfRegularity_eq_complexDetLineOrientation`). Two realizations of an
  operator, on isomorphic Banach spaces and written on isomorphic spaces of regular elements, give
  the same orientation
  (`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientationOfRegularity`). For an
  elliptic operator on a closed manifold this orients the determinant line of the operator on
  smooth sections, which involves no Sobolev space; Taubes's canonical orientation of the
  deformation operator of the Seiberg–Witten equations on a symplectic four-manifold is read
  this way.

## Main definitions

* `ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`: the isomorphism of determinant lines
  induced by a commutative square with the regularity property.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity`: the canonical orientation
  of a compact perturbation of a complex-linear Fredholm operator, read on the determinant line
  of the operator on regular elements.

## Main results

* `ContinuousLinearMap.IsFredholm.detLineSign_map_detLineEquivOfRegularity`: the identifications
  preserve determinant signs.
* `ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_trans`: the identifications of two
  regularity squares compose to that of the composite square.
* `TauCeti.IsDetLineCoherentWithinAt.detLineEquivOfRegularity`: the identifications preserve
  coherence.
* `TauCeti.detLineOrientationTransport_map_detLineEquivOfRegularity`: orientation transport
  commutes with the identifications.
* `TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_complexDetLineOrientation`,
  `TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation`: the
  identifications carry complex orientations to complex orientations, and canonical orientations
  to canonical orientations.
* `TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity`,
  `TauCeti.IsComplexLinearMap.eq_canonicalDetLineOrientationOfRegularity_iff`: the canonical
  orientation on regular elements is the unique orientation carried to the canonical orientation.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_of_comp`: it does not
  depend on the regularity level.
* `TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientationOfRegularity`: conjugate
  operators with conjugate realizations have the same canonical orientation.
* `TauCeti.IsComplexLinearMap.canonicalDetLineOrientationOfRegularity_eq_complexDetLineOrientation`,
  `TauCeti.IsComplexLinearMap.map_detLineCongr_symm_canonicalDetLineOrientationOfRegularity`: if the
  perturbation is zero and `T'` is complex linear, it is the complex orientation of `T'`, and of
  any complex-linear map isomorphic to `T'`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles) and Theorem C.1.10
  (regularity of kernel and cokernel).
* C. H. Taubes, *GR = SW: Counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609: the canonical orientation through the complex-linear part.
-/

public section

noncomputable section

open Filter Set Topology Module

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E E' F F' : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [AddCommGroup E'] [Module 𝕜 E'] [AddCommGroup F'] [Module 𝕜 F']
  {T : E →L[𝕜] F} {T' : E' →ₗ[𝕜] F'} {i : E' →ₗ[𝕜] E} {j : F' →ₗ[𝕜] F}

/-- **The determinant lines of a regularity square.** Let `T` be Fredholm and
`T (i x) = j (T' x)` with `i` and `j` injective, `j` of dense range, and `T x = j y` only when `x`
is in the range of `i`. Then `i` identifies the kernels and `j` the cokernels of `T'` and `T`, and
so their determinant lines. Only `T` needs a topology: `T'` is any linear map, for instance an
elliptic operator acting on smooth sections. -/
def IsFredholm.detLineEquivOfRegularity (hT : IsFredholm T) (hcomm : ∀ x, T (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) :
    T'.detLine ≃ₗ[𝕜] (T : E →ₗ[𝕜] F).detLine :=
  LinearMap.detLineCongrKerCoker (LinearMap.kerEquivOfRegularity hcomm hi hj hreg)
    (LinearMap.cokerEquivOfRegularity hcomm hj hreg (hT.range_sup_range_eq_top hjd))

/-- The isomorphism of determinant lines of a regularity square is induced by the isomorphisms of
kernels and cokernels given by `i` and `j`. -/
theorem IsFredholm.detLineEquivOfRegularity_def (hT : IsFredholm T)
    (hcomm : ∀ x, T (i x) = j (T' x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjd : DenseRange j) (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) :
    hT.detLineEquivOfRegularity hcomm hi hj hjd hreg =
      LinearMap.detLineCongrKerCoker (LinearMap.kerEquivOfRegularity hcomm hi hj hreg)
        (LinearMap.cokerEquivOfRegularity hcomm hj hreg (hT.range_sup_range_eq_top hjd)) :=
  (rfl)

/-- **The identification of a regularity square preserves determinant signs.** It is induced by
isomorphisms of kernels and cokernels, so an orientation of the determinant line of `T'` and its
image in the determinant line of `T` have the same sign (`Module.Ray.detLineSign`). -/
@[simp]
theorem IsFredholm.detLineSign_map_detLineEquivOfRegularity [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (hT : IsFredholm T) (hcomm : ∀ x, T (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) (o : Module.Ray 𝕜 T'.detLine) :
    (Module.Ray.map (hT.detLineEquivOfRegularity hcomm hi hj hjd hreg) o).detLineSign =
      o.detLineSign := by
  rw [detLineEquivOfRegularity_def, Module.Ray.detLineSign_map_detLineCongrKerCoker]

/-- The isomorphisms of determinant lines of regularity squares of equal operators are related by
the identifications of the determinant lines of equal maps (`LinearMap.detLineCongrOfEq`). -/
theorem IsFredholm.detLineCongrOfEq_trans_detLineEquivOfRegularity {T₂ : E →L[𝕜] F}
    {T₂' : E' →ₗ[𝕜] F'} (h : T = T₂) (h' : T' = T₂') (hT : IsFredholm T) (hT₂ : IsFredholm T₂)
    (hcomm : ∀ x, T (i x) = j (T' x)) (hcomm₂ : ∀ x, T₂ (i x) = j (T₂' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, T x = j y → ∃ x', i x' = x) (hreg₂ : ∀ x y, T₂ x = j y → ∃ x', i x' = x) :
    (LinearMap.detLineCongrOfEq h').trans
        (hT₂.detLineEquivOfRegularity hcomm₂ hi hj hjd hreg₂) =
      (hT.detLineEquivOfRegularity hcomm hi hj hjd hreg).trans
        (LinearMap.detLineCongrOfEq (congrArg (fun S : E →L[𝕜] F ↦ (S : E →ₗ[𝕜] F)) h)) := by
  subst h h'
  simp only [LinearMap.detLineCongrOfEq_rfl, LinearEquiv.refl_trans, LinearEquiv.trans_refl]

/-- **Regularity squares compose.** Let `T : E → F` and `T₁ : E₁ → F₁` be Fredholm, related by a
regularity square `T ∘ i = j ∘ T₁`, and let `T₀ : E₀ → F₀` be related to `T₁` by a regularity
square `T₁ ∘ i₀ = j₀ ∘ T₀`. Then `i'' = i ∘ i₀` and `j'' = j ∘ j₀` form a regularity square
`T ∘ i'' = j'' ∘ T₀` as soon as `j''` has dense range, and its identification of the determinant
lines of `T₀` and `T` is the composite of the identifications of the two squares. -/
theorem IsFredholm.detLineEquivOfRegularity_trans {E₁ F₁ E₀ F₀ : Type*} [AddCommGroup E₁]
    [Module 𝕜 E₁] [TopologicalSpace E₁] [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
    [IsTopologicalAddGroup F₁] [ContinuousSMul 𝕜 F₁] [AddCommGroup E₀] [Module 𝕜 E₀]
    [AddCommGroup F₀] [Module 𝕜 F₀] {T₁ : E₁ →L[𝕜] F₁} {T₀ : E₀ →ₗ[𝕜] F₀} {i : E₁ →ₗ[𝕜] E}
    {j : F₁ →ₗ[𝕜] F} {i₀ : E₀ →ₗ[𝕜] E₁} {j₀ : F₀ →ₗ[𝕜] F₁} {i'' : E₀ →ₗ[𝕜] E}
    {j'' : F₀ →ₗ[𝕜] F} (hT : IsFredholm T) (hT₁ : IsFredholm T₁)
    (hcomm : ∀ x, T (i x) = j (T₁ x)) (hi : Function.Injective i)
    (hj : Function.Injective j) (hjd : DenseRange j) (hreg : ∀ x y, T x = j y → ∃ x', i x' = x)
    (hcomm₀ : ∀ x, T₁ (i₀ x) = j₀ (T₀ x)) (hi₀ : Function.Injective i₀)
    (hj₀ : Function.Injective j₀) (hjd₀ : DenseRange j₀)
    (hreg₀ : ∀ x y, T₁ x = j₀ y → ∃ x', i₀ x' = x) (hii : ∀ x, i (i₀ x) = i'' x)
    (hjj : ∀ y, j (j₀ y) = j'' y) (hjd'' : DenseRange j'') :
    (hT₁.detLineEquivOfRegularity hcomm₀ hi₀ hj₀ hjd₀ hreg₀).trans
        (hT.detLineEquivOfRegularity hcomm hi hj hjd hreg) =
      hT.detLineEquivOfRegularity (T' := T₀) (i := i'') (j := j'')
        (fun x ↦ by rw [← hii, ← hjj, hcomm, hcomm₀])
        (by simpa only [Function.comp_def, hii] using hi.comp hi₀)
        (by simpa only [Function.comp_def, hjj] using hj.comp hj₀) hjd'' (fun x y h ↦ by
          obtain ⟨x₁, rfl⟩ := hreg x (j₀ y) (by rw [h, hjj])
          obtain ⟨x', rfl⟩ := hreg₀ x₁ y (hj.eq_iff.1 (by rw [← hcomm, h, hjj]))
          exact ⟨x', (hii x').symm⟩) := by
  simp only [detLineEquivOfRegularity_def, ← LinearMap.detLineCongrKerCoker_trans]
  congr 1
  · exact LinearEquiv.ext fun x ↦ Subtype.ext (by simp [hii])
  · refine LinearEquiv.ext fun y ↦ ?_
    induction y using Submodule.Quotient.induction_on with
    | H y => simp [hjj]

end ContinuousLinearMap

namespace TauCeti

open ContinuousLinearMap

section Coherent

variable {E F E' F' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [TopologicalSpace X]
  {T : X → E →L[ℝ] F} {T' : X → E' →L[ℝ] F'} {i : E' →L[ℝ] E} {j : F' →ₗ[ℝ] F}
  (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
  {v : ∀ x, (T' x : E' →ₗ[ℝ] F').detLine} {w : ∀ x, (T x : E →ₗ[ℝ] F).detLine} {s : Set X}
  {x₀ : X}

omit [CompleteSpace E] [CompleteSpace F] [TopologicalSpace X] in
include hj in
/-- A kernel chart of `T x` stabilized by a subspace `S` of the range of `j` gives a kernel chart
of `T' x`: the stabilizer `D₂'` with `j ∘ D₂' = S.subtypeL` and the coordinate `q ∘ (i × 1)`. The
two charts read corresponding elements of the determinant lines in the same way. -/
private theorem isInvertible_and_detLineChartEquiv_eq {S : Submodule ℝ F} [FiniteDimensional ℝ S]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {q : E × S →L[ℝ] G} {D₂' : S →L[ℝ] F'} (hD₂' : ∀ l, j (D₂' l) = l) (x : X)
    (hcommx : ∀ u, T x (i u) = j (T' x u)) (hFx : IsFredholm (T x))
    (hregx : ∀ u y, T x u = j y → ∃ u', i u' = u)
    (h : (((T x).coprod S.subtypeL).prod q).IsInvertible) :
    ∃ h' : (((T' x).coprod D₂').prod (q ∘L (i.prodMap (ContinuousLinearMap.id ℝ S)))).IsInvertible,
      ∀ y, detLineChartEquiv (T x) S.subtypeL q h
          (hFx.detLineEquivOfRegularity (i := (i : E' →ₗ[ℝ] E)) hcommx hi hj hjd hregx y) =
        detLineChartEquiv (T' x) D₂' (q ∘L (i.prodMap (ContinuousLinearMap.id ℝ S))) h' y := by
  -- The map `i × 1` of stabilized domains carries the exact sequence of the stabilization of
  -- `T' x` by `D₂'` to that of `T x` by `S`, with the identity on `S` and on `G`.
  have hΦ (y : E' × S) (hy : (T' x).coprod D₂' y = 0) :
      (T x).coprod S.subtypeL ((i.prodMap (ContinuousLinearMap.id ℝ S)) y) = 0 := by
    obtain ⟨u, l⟩ := y
    have : T' x u + D₂' l = 0 := by simpa using hy
    simp [hcommx, ← hD₂' l, ← map_add, this]
  have hK (u : LinearMap.ker (T' x : E' →ₗ[ℝ] F')) :
      (i.prodMap (ContinuousLinearMap.id ℝ S) : E' × S →ₗ[ℝ] E × S) ((u : E'), 0) =
        ((LinearMap.kerEquivOfRegularity (i := (i : E' →ₗ[ℝ] E)) hcommx hi hj hregx u : E),
          0) := by
    simp
  have hC (l : S) :
      LinearMap.cokerEquivOfRegularity (i := (i : E' →ₗ[ℝ] E)) hcommx hj hregx
          ((hFx.range_sup_range_eq_top hjd))
          ((LinearMap.range (T' x : E' →ₗ[ℝ] F')).mkQ (D₂' l)) =
        (LinearMap.range (T x : E →ₗ[ℝ] F)).mkQ (S.subtypeL (LinearEquiv.refl ℝ S l)) := by
    simp [hD₂' l]
  have h' := isInvertible_prod_coprod_of_kerCokerEquiv
    (q := q ∘L (i.prodMap (ContinuousLinearMap.id ℝ S))) (q' := q) hΦ hK (fun y _ ↦ rfl) hC
    (LinearEquiv.refl ℝ G) (fun y _ ↦ rfl) h
  refine ⟨h', fun y ↦ ?_⟩
  have := detLineChartEquiv_detLineCongrKerCoker
    (q := q ∘L (i.prodMap (ContinuousLinearMap.id ℝ S))) (q' := q) hΦ hK (fun y _ ↦ rfl) hC
    (LinearEquiv.refl ℝ G) (fun y _ ↦ rfl) h' h y
  rw [IsFredholm.detLineEquivOfRegularity_def]
  simpa [LinearEquiv.detLineCongr_refl] using this

include hi hj hjd in
/-- **The identifications of a regularity square preserve coherence.** Let `T x` and `T' x` be
families of operators, continuous within `s` at `x₀`, related at `x₀` and at every point of `s`
by a regularity square `T x ∘ i = j ∘ T' x`, with `T x` Fredholm. If `v` is coherent for `T'`
within `s` at `x₀`, then a family `w` which is the image of `v` under the identifications of
determinant lines (`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`) at these points is
coherent for `T`. -/
theorem IsDetLineCoherentWithinAt.detLineEquivOfRegularity
    (hv : IsDetLineCoherentWithinAt T' v s x₀) (hT : ContinuousWithinAt T s x₀)
    (hT' : ContinuousWithinAt T' s x₀) (hF : ∀ x ∈ insert x₀ s, IsFredholm (T x))
    (hcomm : ∀ x ∈ insert x₀ s, ∀ u, T x (i u) = j (T' x u))
    (hreg : ∀ x ∈ insert x₀ s, ∀ u y, T x u = j y → ∃ u', i u' = u)
    (hw : ∀ x (hx : x ∈ insert x₀ s), w x = (hF x hx).detLineEquivOfRegularity
      (i := (i : E' →ₗ[ℝ] E)) (hcomm x hx) hi hj hjd (hreg x hx) (v x)) :
    IsDetLineCoherentWithinAt T w s x₀ := by
  have hx₀ : x₀ ∈ insert x₀ s := mem_insert x₀ s
  -- A kernel chart of `T x₀`, valid near `T x₀`, stabilized inside the range of `j`.
  obtain ⟨S, hSj, -, hS, q, U, hU, hxU, hinv⟩ :=
    (hF x₀ hx₀).exists_stabilization_kernel_coordinates (T := fun A : E →L[ℝ] F ↦ A)
      continuousAt_id (D := LinearMap.range j) (by rwa [LinearMap.coe_range])
  have := ((hF x₀ hx₀).coprod_of_finiteDimensional S.subtypeL).finite_ker
  -- The stabilizing directions come from `F'`.
  let D₂' : S →L[ℝ] F' := LinearMap.toContinuousLinearMap
    ((LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ Submodule.inclusion hSj)
  have hD₂' (l : S) : j (D₂' l) = l := by
    simp [D₂', LinearEquiv.ofInjective_symm_apply]
  obtain ⟨h₀', hρ₀⟩ := isInvertible_and_detLineChartEquiv_eq hi hj hjd hD₂' x₀ (hcomm x₀ hx₀)
    (hF x₀ hx₀) (hreg x₀ hx₀) (hinv _ hxU)
  refine isDetLineCoherentWithinAt_of_eventually_sameRay hT (hF x₀ hx₀)
    (by rw [hw x₀ hx₀]; exact (LinearEquiv.map_ne_zero_iff _).2 hv.ne_zero) (hinv _ hxU) ?_
  filter_upwards [hv.eventually_sameRay hT' h₀', hT.tendsto.eventually (hU.mem_nhds hxU),
    self_mem_nhdsWithin] with x hx hxU' hxs
  have hxs' : x ∈ insert x₀ s := mem_insert_of_mem x₀ hxs
  obtain ⟨_, hsr⟩ := hx
  obtain ⟨h', hρ⟩ := isInvertible_and_detLineChartEquiv_eq hi hj hjd hD₂' x (hcomm x hxs')
    (hF x hxs') (hreg x hxs') (hinv _ hxU')
  exact ⟨hinv _ hxU', by rwa [hw x hxs', hw x₀ hx₀, hρ, hρ₀]⟩

include hi hj hjd in
/-- **The identifications of a regularity square preserve continuous orientations.** For
families `T` and `T'` continuous on `s` and related by regularity squares at every point of `s`,
a family which is the image on `s` of a family coherent for `T'` on `s` under the
identifications of determinant lines is coherent for `T` on `s`. -/
theorem IsDetLineCoherentOn.detLineEquivOfRegularity (hv : IsDetLineCoherentOn T' v s)
    (hT : ContinuousOn T s) (hT' : ContinuousOn T' s) (hF : ∀ x ∈ s, IsFredholm (T x))
    (hcomm : ∀ x ∈ s, ∀ u, T x (i u) = j (T' x u))
    (hreg : ∀ x ∈ s, ∀ u y, T x u = j y → ∃ u', i u' = u)
    (hw : ∀ x (hx : x ∈ s), w x = (hF x hx).detLineEquivOfRegularity
      (i := (i : E' →ₗ[ℝ] E)) (hcomm x hx) hi hj hjd (hreg x hx) (v x)) :
    IsDetLineCoherentOn T w s :=
  isDetLineCoherentOn_iff.2 fun x hx ↦
    have hs (y : X) (hy : y ∈ insert x s) : y ∈ s := by rwa [insert_eq_of_mem hx] at hy
    (isDetLineCoherentOn_iff.1 hv x hx).detLineEquivOfRegularity hi hj hjd (hT x hx) (hT' x hx)
      (fun y hy ↦ hF y (hs y hy)) (fun y hy ↦ hcomm y (hs y hy)) (fun y hy ↦ hreg y (hs y hy))
      fun y hy ↦ hw y (hs y hy)

end Coherent

section Transport

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {T : ℝ → E →L[ℝ] F} {T' : ℝ → E' →L[ℝ] F'} {i : E' →L[ℝ] E} {j : F' →ₗ[ℝ] F} {a b : ℝ}

/-- **Orientation transport does not depend on the regularity level.** Let `T t` and `T' t` be
paths of operators, continuous between `a` and `b`, related at every `t` between `a` and `b` by a
regularity square `T t ∘ i = j ∘ T' t`, with `T t` Fredholm. Then transporting an orientation
along `T` from `a` to `b` is transporting it along `T'`, conjugated by the identifications of
determinant lines (`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`) at `a` and at
`b`. -/
theorem detLineOrientationTransport_map_detLineEquivOfRegularity (hT : ContinuousOn T (uIcc a b))
    (hT' : ContinuousOn T' (uIcc a b)) (hF : ∀ t ∈ uIcc a b, IsFredholm (T t))
    (hcomm : ∀ t ∈ uIcc a b, ∀ u, T t (i u) = j (T' t u)) (hi : Function.Injective i)
    (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ t ∈ uIcc a b, ∀ u y, T t u = j y → ∃ u', i u' = u)
    (o : Module.Ray ℝ (T' a : E' →ₗ[ℝ] F').detLine) :
    detLineOrientationTransport a b hT hF
        (Module.Ray.map ((hF a left_mem_uIcc).detLineEquivOfRegularity (i := (i : E' →ₗ[ℝ] E))
          (hcomm a left_mem_uIcc) hi hj hjd (hreg a left_mem_uIcc)) o) =
      Module.Ray.map ((hF b right_mem_uIcc).detLineEquivOfRegularity (i := (i : E' →ₗ[ℝ] E))
          (hcomm b right_mem_uIcc) hi hj hjd (hreg b right_mem_uIcc))
        (detLineOrientationTransport a b hT'
          (fun t ht ↦ (hF t ht).of_regularity (i := (i : E' →ₗ[ℝ] E)) (hcomm t ht) hi hj
            (hreg t ht))
          o) := by
  have hF' (t : ℝ) (ht : t ∈ uIcc a b) : IsFredholm (T' t) :=
    (hF t ht).of_regularity (i := (i : E' →ₗ[ℝ] E)) (hcomm t ht) hi hj (hreg t ht)
  induction o using Module.Ray.ind with | h v₀ hv₀ => ?_
  obtain ⟨v, rfl, hv⟩ := exists_isDetLineCoherentOn_Icc hT' hF' left_mem_uIcc hv₀
  -- The image of `v` on `[[a, b]]`, extended by `0`.
  classical
  obtain ⟨w, hw⟩ : ∃ w : ∀ t, (T t : E →ₗ[ℝ] F).detLine, ∀ t (ht : t ∈ uIcc a b),
      w t = (hF t ht).detLineEquivOfRegularity (i := (i : E' →ₗ[ℝ] E)) (hcomm t ht) hi hj hjd
        (hreg t ht) (v t) :=
    ⟨fun t ↦ if ht : t ∈ uIcc a b then (hF t ht).detLineEquivOfRegularity
      (i := (i : E' →ₗ[ℝ] E)) (hcomm t ht) hi hj hjd (hreg t ht) (v t) else 0,
      fun t ht ↦ dite_eq_left ht⟩
  rw [Module.Ray.map_apply, detLineOrientationTransport_rayOfNeZero hT' hF' hv,
    Module.Ray.map_apply]
  have key := detLineOrientationTransport_rayOfNeZero hT hF
    (hv.detLineEquivOfRegularity hi hj hjd hT hT' hF hcomm hreg hw)
  simp only [hw a left_mem_uIcc, hw b right_mem_uIcc] at key
  exact key

end Transport

section Canonical

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F}
  {J₁ : AlmostComplexStructure E'} {J₁' : AlmostComplexStructure F'}
  {A B : E →L[ℝ] F} {A' B' : E' →L[ℝ] F'} {i : E' →L[ℝ] E} {j : F' →ₗ[ℝ] F}

omit [CompleteSpace E] [CompleteSpace F] in
/-- **Complex orientations across regularity levels.** Let `A` be a Fredholm operator and `T'` a
linear map, both intertwining almost complex structures, related by a regularity square
`A ∘ i = j ∘ T'` whose maps `i` and `j` intertwine the almost complex structures. Then the
identification of their determinant lines
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`) carries the complex orientation of `T'`
to that of `A`. The spaces of `T'` need no topology: `T'` may be an elliptic operator acting on
smooth sections. -/
theorem IsComplexLinearMap.map_detLineEquivOfRegularity_complexDetLineOrientation
    {E₀ F₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup F₀] [Module ℝ F₀]
    {J₀ : AlmostComplexStructure E₀} {J₀' : AlmostComplexStructure F₀} {T' : E₀ →ₗ[ℝ] F₀}
    {i : E₀ →ₗ[ℝ] E} {j : F₀ →ₗ[ℝ] F}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hT' : IsComplexLinearMap J₀ J₀' T')
    [FiniteDimensional ℝ (LinearMap.ker (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker T')] [FiniteDimensional ℝ (F₀ ⧸ LinearMap.range T')]
    (hcomm : ∀ u, A (i u) = j (T' u)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjd : DenseRange j) (hreg : ∀ u y, A u = j y → ∃ u', i u' = u)
    (hiJ : ∀ u, i (J₀ u) = J (i u)) (hjJ : ∀ y, j (J₀' y) = J' (j y)) :
    Module.Ray.map (hAF.detLineEquivOfRegularity hcomm hi hj hjd hreg)
      hT'.complexDetLineOrientation = hA.complexDetLineOrientation := by
  rw [IsFredholm.detLineEquivOfRegularity_def]
  refine hT'.map_detLineCongrKerCoker_complexDetLineOrientation hA _ _
    (fun x y hxy ↦ by simp [hxy, hiJ]) fun y y' h ↦ ?_
  -- `A` commutes with the almost complex structures, so `J'` preserves its range.
  rw [LinearMap.cokerEquivOfRegularity_mk, Submodule.Quotient.eq] at h ⊢
  rw [hjJ, ← map_sub]
  exact hA.apply_mem_range h

/-- **The canonical orientation does not depend on the regularity level.** Let `A` be a Fredholm
operator intertwining almost complex structures `J` and `J'`, and `B` a compact perturbation of
`A`, and let `A'`, `B'` be such operators at a higher regularity level: `A ∘ i = j ∘ A'` and
`B ∘ i = j ∘ B'`, with `i` and `j` injective and intertwining the almost complex structures, `j`
of dense range, and the regularity property for every operator `A + t (B - A)`, `t ∈ [0, 1]`, of
the segment. Then the identification of the determinant lines of `B'` and `B`
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`) carries the canonical orientation of
`B'` to that of `B` (`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`). For instance,
`TauCeti.IsRealCauchyRiemannOperator.map_detLineEquivOfRegularity_canonicalDetLineOrientation`
applies this to realizations of real Cauchy–Riemann operators. -/
theorem IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA' : IsComplexLinearMap J₁ J₁' (A' : E' →ₗ[ℝ] F'))
    (hA'F : A'.IsFredholm) (hK' : IsCompactOperator ⇑(B' - A')) (hBF : B.IsFredholm)
    (hcommA : ∀ u, A (i u) = j (A' u)) (hcommB : ∀ u, B (i u) = j (B' u))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u y, (A + t • (B - A)) u = j y → ∃ u', i u' = u)
    (hiJ : ∀ u, i (J₁ u) = J (i u)) (hjJ : ∀ y, j (J₁' y) = J' (j y)) :
    Module.Ray.map (hBF.detLineEquivOfRegularity (i := (i : E' →ₗ[ℝ] E)) hcommB hi hj hjd
        (fun u y h ↦ hreg 1 (right_mem_Icc.2 zero_le_one) u y
          (by rwa [one_smul, add_sub_cancel])))
      (hA'.canonicalDetLineOrientation hA'F hK') = hA.canonicalDetLineOrientation hAF hK := by
  have := hAF.finite_ker
  have := hAF.finite_coker
  have := hA'F.finite_ker
  have := hA'F.finite_coker
  have hF (t : ℝ) : (A + t • (B - A)).IsFredholm :=
    hAF.add_of_isCompactOperator (by simpa using hK.smul t)
  have hcomm (t : ℝ) (u : E') : (A + t • (B - A)) (i u) = j ((A' + t • (B' - A')) u) := by
    simp [hcommA, hcommB]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hregA (u : E) (y : F') (h : A u = j y) : ∃ u', i u' = u := hreg 0 h0 u y (by simpa using h)
  -- The identification at `A` carries the complex orientation of `A'` to that of `A`.
  have hcx := hA.map_detLineEquivOfRegularity_complexDetLineOrientation (i := (i : E' →ₗ[ℝ] E))
    hAF hA' hcommA hi hj hjd hregA hiJ hjJ
  rw [canonicalDetLineOrientation_def, canonicalDetLineOrientation_def, ← hcx,
    ← Module.Ray.map_trans
      (hAF.detLineEquivOfRegularity (i := (i : E' →ₗ[ℝ] E)) hcommA hi hj hjd hregA)]
  -- Move the identification at `A` to `A + 0 • (B - A)`.
  rw [IsFredholm.detLineCongrOfEq_trans_detLineEquivOfRegularity (i := (i : E' →ₗ[ℝ] E))
    (T := A) (T' := A') (T₂ := A + (0 : ℝ) • (B - A)) (T₂' := A' + (0 : ℝ) • (B' - A'))
    (by simp) (by simp) hAF (hF 0) hcommA (hcomm 0) hi hj hjd hregA (hreg 0 h0) |>.symm,
    Module.Ray.map_trans]
  -- Transport along the segment commutes with the identifications.
  rw [detLineOrientationTransport_map_detLineEquivOfRegularity
    (T := fun t : ℝ ↦ A + t • (B - A)) (T' := fun t : ℝ ↦ A' + t • (B' - A'))
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun t _ ↦ hF t) (fun t _ ↦ hcomm t) hi hj hjd
    (fun t ht ↦ hreg t (by rwa [uIcc_of_le zero_le_one] at ht))]
  -- Move the identification at `A + 1 • (B - A)` to `B`.
  rw [← Module.Ray.map_trans, ← Module.Ray.map_trans,
    IsFredholm.detLineCongrOfEq_trans_detLineEquivOfRegularity (i := (i : E' →ₗ[ℝ] E))
      (T₂ := B) (T₂' := B') (by simp) (by simp) (hF 1) hBF (hcomm 1) hcommB hi hj hjd
      (hreg 1 h1) (fun u y h ↦ hreg 1 h1 u y (by rwa [one_smul, add_sub_cancel]))]

end Canonical

section CanonicalOfRegularity

variable {E F E₂ F₂ E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [AddCommGroup E'] [Module ℝ E'] [AddCommGroup F'] [Module ℝ F']
  {J : AlmostComplexStructure E} {J' : AlmostComplexStructure F}
  {J₂ : AlmostComplexStructure E₂} {J₂' : AlmostComplexStructure F₂}
  {A B : E →L[ℝ] F} {A₂ B₂ : E₂ →L[ℝ] F₂} {T' : E' →ₗ[ℝ] F'} {i : E' →ₗ[ℝ] E} {j : F' →ₗ[ℝ] F}

namespace IsComplexLinearMap

/-- **The canonical orientation of an operator on regular elements.** Let `B` differ by a
compact operator from a Fredholm operator `A` intertwining almost complex structures `J` and
`J'`, and let `B (i x) = j (T' x)` be a regularity square: `i` and `j` injective, `j` of dense
range, and `B x = j y` only when `x` is in the range of `i`. The canonical orientation of `B`
(`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`) read on the determinant line of `T'`
through the identification of the square
(`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). For an elliptic operator `T'` on
smooth sections and its Sobolev realization `B`, this orients
`det (ker T') ⊗ (det (coker T'))^*`, which involves no Sobolev space. -/
def canonicalDetLineOrientationOfRegularity (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F))
    (hAF : A.IsFredholm) (hK : IsCompactOperator ⇑(B - A)) (hcomm : ∀ x, B (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, B x = j y → ∃ x', i x' = x) : Module.Ray ℝ T'.detLine :=
  Module.Ray.map ((hAF.of_isCompactOperator_sub hK).detLineEquivOfRegularity hcomm hi
    hj hjd hreg).symm (hA.canonicalDetLineOrientation hAF hK)

/-- **The identification of the square carries the canonical orientation of `T'` to that of
`B`.** -/
theorem map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hBF : B.IsFredholm) (hcomm : ∀ x, B (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, B x = j y → ∃ x', i x' = x) :
    Module.Ray.map (hBF.detLineEquivOfRegularity hcomm hi hj hjd hreg)
        (hA.canonicalDetLineOrientationOfRegularity hAF hK hcomm hi hj hjd hreg) =
      hA.canonicalDetLineOrientation hAF hK := by
  rw [canonicalDetLineOrientationOfRegularity, ← Module.Ray.map_trans, LinearEquiv.symm_trans_self,
    Module.Ray.map_refl, Equiv.refl_apply]

/-- **Characterization of the canonical orientation of `T'`.** An orientation of the determinant
line of `T'` is the canonical orientation read through the regularity square exactly when the
identification of the square carries it to the canonical orientation of `B`. -/
theorem eq_canonicalDetLineOrientationOfRegularity_iff
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hBF : B.IsFredholm) (hcomm : ∀ x, B (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, B x = j y → ∃ x', i x' = x) (o : Module.Ray ℝ T'.detLine) :
    o = hA.canonicalDetLineOrientationOfRegularity hAF hK hcomm hi hj hjd hreg ↔
      Module.Ray.map (hBF.detLineEquivOfRegularity hcomm hi hj hjd hreg) o =
        hA.canonicalDetLineOrientation hAF hK := by
  rw [← hA.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity hAF hK hBF hcomm
    hi hj hjd hreg]
  exact (Module.Ray.map _).injective.eq_iff.symm

/-- **With no compact part, the canonical orientation of `T'` is its complex orientation.** If
`B = A` and the operator `T'` on regular elements itself intertwines almost complex structures,
which `i` and `j` carry to `J` and `J'`, then the canonical orientation read on the determinant line
of `T'` through the regularity square is the complex orientation of `T'`
(`TauCeti.IsComplexLinearMap.complexDetLineOrientation`), and it involves neither `A` nor the
square. This is the counterpart on regular elements of
`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation_self`. -/
theorem canonicalDetLineOrientationOfRegularity_eq_complexDetLineOrientation
    {J₀ : AlmostComplexStructure E'} {J₀' : AlmostComplexStructure F'}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hBA : B = A) (hT' : IsComplexLinearMap J₀ J₀' T')
    [FiniteDimensional ℝ (LinearMap.ker T')] [FiniteDimensional ℝ (F' ⧸ LinearMap.range T')]
    (hcomm : ∀ x, B (i x) = j (T' x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjd : DenseRange j) (hreg : ∀ x y, B x = j y → ∃ x', i x' = x)
    (hiJ : ∀ x, i (J₀ x) = J (i x)) (hjJ : ∀ y, j (J₀' y) = J' (j y)) :
    hA.canonicalDetLineOrientationOfRegularity hAF hK hcomm hi hj hjd hreg =
      hT'.complexDetLineOrientation := by
  subst hBA
  have := hAF.finite_ker
  have := hAF.finite_coker
  symm
  rw [hA.eq_canonicalDetLineOrientationOfRegularity_iff hAF hK hAF,
    hA.map_detLineEquivOfRegularity_complexDetLineOrientation hAF hT' hcomm hi hj hjd hreg hiJ hjJ,
    hA.canonicalDetLineOrientation_self]

/-- **With no compact part, the canonical orientation of `T'` is the complex orientation of any
complex-linear model of `T'`.** Let `B = A`, and let `T₀` be a map intertwining almost complex
structures which isomorphisms `e₁` and `e₂` conjugate to `T'`, such that `i ∘ e₁` and `j ∘ e₂`
intertwine the almost complex structures. Then the canonical orientation read on the determinant
line of `T'` through the regularity square, carried to that of `T₀`, is the complex orientation of
`T₀`. For an elliptic operator `T₀` on differential forms, `T'` may be `T₀` read on smooth sections
of the bundles of forms. -/
theorem map_detLineCongr_symm_canonicalDetLineOrientationOfRegularity
    {E₀ F₀ : Type*} [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup F₀] [Module ℝ F₀]
    {J₀ : AlmostComplexStructure E₀} {J₀' : AlmostComplexStructure F₀} {T₀ : E₀ →ₗ[ℝ] F₀}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hBA : B = A) (hT₀ : IsComplexLinearMap J₀ J₀' T₀)
    [FiniteDimensional ℝ (LinearMap.ker T₀)] [FiniteDimensional ℝ (F₀ ⧸ LinearMap.range T₀)]
    (e₁ : E₀ ≃ₗ[ℝ] E') (e₂ : F₀ ≃ₗ[ℝ] F') (h : T' ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ T₀)
    (hcomm : ∀ x, B (i x) = j (T' x)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjd : DenseRange j) (hreg : ∀ x y, B x = j y → ∃ x', i x' = x)
    (hiJ : ∀ x, i (e₁ (J₀ x)) = J (i (e₁ x))) (hjJ : ∀ y, j (e₂ (J₀' y)) = J' (j (e₂ y))) :
    Module.Ray.map (T₀.detLineCongr e₁ e₂ h).symm
        (hA.canonicalDetLineOrientationOfRegularity hAF hK hcomm hi hj hjd hreg) =
      hT₀.complexDetLineOrientation := by
  have : FiniteDimensional ℝ (LinearMap.ker T') :=
    (e₁.ofSubmodules _ _
      (T₀.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)).finiteDimensional
  have : FiniteDimensional ℝ (F' ⧸ LinearMap.range T') :=
    (Submodule.Quotient.equiv _ _ e₂
      (T₀.map_range_eq_range_of_comp_eq e₁.surjective h)).finiteDimensional
  -- Transport the almost complex structures of `T₀` along `e₁` and `e₂`.
  have hT' : IsComplexLinearMap (J₀.transport e₁) (J₀'.transport e₂) T' := by
    refine (isComplexLinearMap_iff_apply _ _ _).2 fun x ↦ ?_
    obtain ⟨x, rfl⟩ := e₁.surjective x
    have hx (x : E₀) : T' (e₁ x) = e₂ (T₀ x) := LinearMap.congr_fun h x
    simp [hx, (isComplexLinearMap_iff_apply _ _ _).1 hT₀ x]
  rw [hA.canonicalDetLineOrientationOfRegularity_eq_complexDetLineOrientation hAF hK hBA hT' hcomm
      hi hj hjd hreg
      (fun x ↦ by simpa using hiJ (e₁.symm x)) (fun y ↦ by simpa using hjJ (e₂.symm y)),
    ← hT₀.map_detLineCongr_complexDetLineOrientation e₁ e₂ h hT' (by simp) (by simp),
    ← Module.Ray.map_trans, LinearEquiv.self_trans_symm, Module.Ray.map_refl, Equiv.refl_apply]

/-- **The canonical orientation of `T'` does not depend on the regularity level.** Let `A`, `B` and
`A₂`, `B₂` be the data of the canonical orientation at two levels of regularity, related by a
regularity square `A (i₂₁ u) = j₂₁ (A₂ u)`, `B (i₂₁ u) = j₂₁ (B₂ u)` whose maps intertwine the
almost complex structures and which has the regularity property along the whole segment from `A`
to `B`, as for the inclusions of Sobolev spaces of higher into lower regularity. Let `T'` be the
operator on regular elements, with a regularity square `B₂ (i₂ x) = j₂ (T' x)` into the higher
level, and let `i`, `j` be maps into the lower level that factor as `i = i₂₁ ∘ i₂` and
`j = j₂₁ ∘ j₂`, with `j` of dense range, so that they form a regularity square
`B (i x) = j (T' x)` (`LinearMap.exists_comp_apply_eq_of_regularity`). Then reading the
canonical orientations of `B` through `i`, `j` and of `B₂` through `i₂`, `j₂` on the determinant
line of `T'` gives the same orientation. For the inclusions of smooth sections into Sobolev spaces,
`i` and `j` are the inclusions at the lower order, which factor through those at the higher
order. -/
theorem canonicalDetLineOrientationOfRegularity_eq_of_comp
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hA₂ : IsComplexLinearMap J₂ J₂' (A₂ : E₂ →ₗ[ℝ] F₂))
    (hA₂F : A₂.IsFredholm) (hK₂ : IsCompactOperator ⇑(B₂ - A₂))
    {i₂₁ : E₂ →L[ℝ] E} {j₂₁ : F₂ →ₗ[ℝ] F} (hcommA : ∀ u, A (i₂₁ u) = j₂₁ (A₂ u))
    (hcommB : ∀ u, B (i₂₁ u) = j₂₁ (B₂ u)) (hi₂₁ : Function.Injective i₂₁)
    (hj₂₁ : Function.Injective j₂₁) (hjd₂₁ : DenseRange j₂₁)
    (hreg₂₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u y, (A + t • (B - A)) u = j₂₁ y → ∃ u', i₂₁ u' = u)
    (hiJ : ∀ u, i₂₁ (J₂ u) = J (i₂₁ u)) (hjJ : ∀ y, j₂₁ (J₂' y) = J' (j₂₁ y))
    {i₂ : E' →ₗ[ℝ] E₂} {j₂ : F' →ₗ[ℝ] F₂} (hcomm₂ : ∀ x, B₂ (i₂ x) = j₂ (T' x))
    (hi₂ : Function.Injective i₂) (hj₂ : Function.Injective j₂) (hjd₂ : DenseRange j₂)
    (hreg₂ : ∀ x y, B₂ x = j₂ y → ∃ x', i₂ x' = x) (hii : ∀ x, i₂₁ (i₂ x) = i x)
    (hjj : ∀ y, j₂₁ (j₂ y) = j y) (hjd : DenseRange j) :
    hA.canonicalDetLineOrientationOfRegularity (T' := T') (i := i) (j := j) hAF hK
        (fun x ↦ by rw [← hii, ← hjj, hcommB, hcomm₂])
        (by simpa only [Function.comp_def, hii] using hi₂₁.comp hi₂)
        (by simpa only [Function.comp_def, hjj] using hj₂₁.comp hj₂) hjd
        (fun x y h ↦ by
          obtain ⟨x', rfl⟩ := LinearMap.exists_comp_apply_eq_of_regularity
            (f := (B : E →ₗ[ℝ] F)) (f' := (B₂ : E₂ →ₗ[ℝ] F₂)) hcommB hj₂₁
            (fun u y h ↦ hreg₂₁ 1 (right_mem_Icc.2 zero_le_one) u y
              (by rwa [one_smul, add_sub_cancel]))
            hreg₂ x y (by rwa [LinearMap.comp_apply, hjj])
          exact ⟨x', (hii x').symm⟩) =
      hA₂.canonicalDetLineOrientationOfRegularity hA₂F hK₂ hcomm₂ hi₂ hj₂ hjd₂ hreg₂ := by
  have hBF := hAF.of_isCompactOperator_sub hK
  have hB₂F := hA₂F.of_isCompactOperator_sub hK₂
  -- The identification at the lower level is the composite of those of the two squares, and the
  -- square between the levels carries the canonical orientation of `B₂` to that of `B`.
  symm
  rw [hA.eq_canonicalDetLineOrientationOfRegularity_iff hAF hK hBF,
    ← hBF.detLineEquivOfRegularity_trans hB₂F hcommB hi₂₁ hj₂₁ hjd₂₁
      (fun u y h ↦ hreg₂₁ 1 (right_mem_Icc.2 zero_le_one) u y (by rwa [one_smul, add_sub_cancel]))
      hcomm₂ hi₂ hj₂ hjd₂ hreg₂ hii hjj hjd,
    Module.Ray.map_trans,
    hA₂.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity hA₂F hK₂ hB₂F]
  exact hA.map_detLineEquivOfRegularity_canonicalDetLineOrientation hAF hK hA₂ hA₂F hK₂ hBF hcommA
    hcommB hi₂₁ hj₂₁ hjd₂₁ hreg₂₁ hiJ hjJ

/-- **The canonical orientations of two realizations of an operator agree.** Let `A`, `B` and `A₂`,
`B₂` be the data of the canonical orientation in two realizations: `B` extends `T'` and `B₂` extends
`T₂'`, each with a regularity square. Suppose that isomorphisms `e₁` and `e₂` conjugate `T₂'` to
`T'`, and that they extend to isomorphisms `u` and `v` of the Banach spaces which conjugate `A₂` to
`A` and `B₂` to `B` and intertwine the almost complex structures. Then the transport of determinant
lines along `e₁` and `e₂` carries the canonical orientation of `T₂'` to that of `T'`. For an
elliptic operator, `T₂'` and `T'` may be the operator written in two models of its bundles, realized
on two models of the Sobolev spaces. -/
theorem map_detLineCongr_canonicalDetLineOrientationOfRegularity
    {E₂' F₂' : Type*} [AddCommGroup E₂'] [Module ℝ E₂'] [AddCommGroup F₂'] [Module ℝ F₂']
    {T₂' : E₂' →ₗ[ℝ] F₂'} {i₂ : E₂' →ₗ[ℝ] E₂} {j₂ : F₂' →ₗ[ℝ] F₂}
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hK : IsCompactOperator ⇑(B - A)) (hcomm : ∀ x, B (i x) = j (T' x))
    (hi : Function.Injective i) (hj : Function.Injective j) (hjd : DenseRange j)
    (hreg : ∀ x y, B x = j y → ∃ x', i x' = x)
    (hA₂ : IsComplexLinearMap J₂ J₂' (A₂ : E₂ →ₗ[ℝ] F₂)) (hA₂F : A₂.IsFredholm)
    (hK₂ : IsCompactOperator ⇑(B₂ - A₂)) (hcomm₂ : ∀ x, B₂ (i₂ x) = j₂ (T₂' x))
    (hi₂ : Function.Injective i₂) (hj₂ : Function.Injective j₂) (hjd₂ : DenseRange j₂)
    (hreg₂ : ∀ x y, B₂ x = j₂ y → ∃ x', i₂ x' = x)
    (e₁ : E₂' ≃ₗ[ℝ] E') (e₂ : F₂' ≃ₗ[ℝ] F') (he : T' ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ T₂')
    (u : E₂ ≃L[ℝ] E) (v : F₂ ≃L[ℝ] F) (huA : ∀ x, A (u x) = v (A₂ x))
    (huB : ∀ x, B (u x) = v (B₂ x)) (huJ : ∀ x, u (J₂ x) = J (u x))
    (hvJ : ∀ y, v (J₂' y) = J' (v y)) (hui : ∀ x, u (i₂ x) = i (e₁ x))
    (hvj : ∀ y, v (j₂ y) = j (e₂ y)) :
    Module.Ray.map (T₂'.detLineCongr e₁ e₂ he)
        (hA₂.canonicalDetLineOrientationOfRegularity hA₂F hK₂ hcomm₂ hi₂ hj₂ hjd₂ hreg₂) =
      hA.canonicalDetLineOrientationOfRegularity hAF hK hcomm hi hj hjd hreg := by
  have hBF := hAF.of_isCompactOperator_sub hK
  have hB₂F := hA₂F.of_isCompactOperator_sub hK₂
  -- The isomorphisms `u` and `v` form a regularity square, which carries the canonical orientation
  -- of `B₂` to that of `B`.
  have huB' (x : E₂) : B ((u : E₂ →ₗ[ℝ] E) x) = (v : F₂ →ₗ[ℝ] F) ((B₂ : E₂ →ₗ[ℝ] F₂) x) := huB x
  have h : Module.Ray.map (hBF.detLineEquivOfRegularity huB' u.injective v.injective
      v.surjective.denseRange fun x _ _ ↦ u.surjective x)
        (hA₂.canonicalDetLineOrientation hA₂F hK₂) = hA.canonicalDetLineOrientation hAF hK :=
    hA.map_detLineEquivOfRegularity_canonicalDetLineOrientation hAF hK hA₂ hA₂F hK₂ hBF
      (i := (u : E₂ →L[ℝ] E)) (j := (v : F₂ →ₗ[ℝ] F)) huA huB u.injective v.injective
      v.surjective.denseRange (fun _ _ x _ _ ↦ u.surjective x) huJ hvJ
  rw [hA.eq_canonicalDetLineOrientationOfRegularity_iff hAF hK hBF, ← h,
    ← hA₂.map_detLineEquivOfRegularity_canonicalDetLineOrientationOfRegularity hA₂F hK₂ hB₂F
      hcomm₂ hi₂ hj₂ hjd₂ hreg₂,
    ← Module.Ray.map_trans, ← Module.Ray.map_trans]
  -- Both composites are induced by the same isomorphisms of kernels and cokernels.
  congr 2
  simp only [IsFredholm.detLineEquivOfRegularity_def,
    LinearMap.detLineCongr_eq_detLineCongrKerCoker, ← LinearMap.detLineCongrKerCoker_trans]
  congr 1
  · exact LinearEquiv.ext fun x ↦ Subtype.ext (by simp [hui])
  · refine LinearEquiv.ext fun y ↦ ?_
    induction y using Submodule.Quotient.induction_on with
    | H y => simp [hvj]

end IsComplexLinearMap

end CanonicalOfRegularity

end TauCeti
