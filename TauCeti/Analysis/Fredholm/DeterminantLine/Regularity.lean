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

## Main definitions

* `ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`: the isomorphism of determinant lines
  induced by a commutative square with the regularity property.

## Main results

* `ContinuousLinearMap.IsFredholm.detLineSign_map_detLineEquivOfRegularity`: the identifications
  preserve determinant signs.
* `LinearMap.exists_comp_apply_eq_of_regularity`,
  `ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_comp`: regularity squares compose, and
  so do their identifications of determinant lines.
* `TauCeti.IsDetLineCoherentWithinAt.detLineEquivOfRegularity`: the identifications preserve
  coherence.
* `TauCeti.detLineOrientationTransport_map_detLineEquivOfRegularity`: orientation transport
  commutes with the identifications.
* `TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_complexDetLineOrientation`,
  `TauCeti.IsComplexLinearMap.map_detLineEquivOfRegularity_canonicalDetLineOrientation`: the
  identifications carry complex orientations to complex orientations, and canonical orientations
  to canonical orientations.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles) and Theorem C.1.10
  (regularity of kernel and cokernel).
-/

public section

noncomputable section

open Filter Set Topology Module

namespace LinearMap

variable {R M N M' N' M'' N'' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
  [AddCommMonoid M''] [Module R M''] [AddCommMonoid N''] [Module R N''] {f : M →ₗ[R] N}
  {f' : M' →ₗ[R] N'} {i : M' →ₗ[R] M} {j : N' →ₗ[R] N} {i' : M'' →ₗ[R] M'} {j' : N'' →ₗ[R] N'}

/-- **Regularity squares compose.** If the squares `f (i x) = j (f' x)` and
`f' (i' x) = j' (f'' x)` have the regularity property and `j` is injective, then the composite
square `f ((i ∘ i') x) = (j ∘ j') (f'' x)` has the regularity property. Only the square of `f` and
`f'` needs to commute, so `f''` does not appear. -/
theorem exists_comp_apply_eq_of_regularity (hcomm : ∀ x, f (i x) = j (f' x))
    (hj : Function.Injective j) (hreg : ∀ x y, f x = j y → ∃ x', i x' = x)
    (hreg' : ∀ x y, f' x = j' y → ∃ x', i' x' = x) :
    ∀ x y, f x = (j ∘ₗ j') y → ∃ x', (i ∘ₗ i') x' = x := by
  intro x y h
  obtain ⟨x₁, rfl⟩ := hreg x (j' y) h
  obtain ⟨x', rfl⟩ := hreg' x₁ y (hj ((hcomm x₁).symm.trans h))
  exact ⟨x', rfl⟩

end LinearMap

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

variable {E₂ F₂ : Type*} [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂] [AddCommGroup F₂]
  [Module 𝕜 F₂] [TopologicalSpace F₂] [IsTopologicalAddGroup F₂] [ContinuousSMul 𝕜 F₂]
  {T₂ : E₂ →L[𝕜] F₂} {i₂ : E' →ₗ[𝕜] E₂} {j₂ : F' →ₗ[𝕜] F₂} {i₂₁ : E₂ →ₗ[𝕜] E} {j₂₁ : F₂ →ₗ[𝕜] F}

/-- **Identifications of regularity squares compose.** Let `T₂ (i₂ x) = j₂ (T' x)` and
`T (i₂₁ x) = j₂₁ (T₂ x)` be regularity squares, so that `T'`, `T₂` and `T` are the same operator at
three levels of regularity, and let `j₂₁ ∘ j₂` have dense range. Then the composite square
`T (i₂₁ (i₂ x)) = j₂₁ (j₂ (T' x))` is a regularity square
(`LinearMap.exists_comp_apply_eq_of_regularity`), and its identification of the determinant lines
of `T'` and `T` is the composite of the identifications by the two squares. -/
theorem IsFredholm.detLineEquivOfRegularity_comp (hT : IsFredholm T) (hT₂ : IsFredholm T₂)
    (hcomm₂ : ∀ x, T₂ (i₂ x) = j₂ (T' x)) (hi₂ : Function.Injective i₂)
    (hj₂ : Function.Injective j₂) (hjd₂ : DenseRange j₂)
    (hreg₂ : ∀ x y, T₂ x = j₂ y → ∃ x', i₂ x' = x)
    (hcomm₂₁ : ∀ x, T (i₂₁ x) = j₂₁ (T₂ x)) (hi₂₁ : Function.Injective i₂₁)
    (hj₂₁ : Function.Injective j₂₁) (hjd₂₁ : DenseRange j₂₁)
    (hreg₂₁ : ∀ x y, T x = j₂₁ y → ∃ x', i₂₁ x' = x) (hjd : DenseRange (j₂₁ ∘ₗ j₂)) :
    hT.detLineEquivOfRegularity (T' := T') (i := i₂₁ ∘ₗ i₂) (j := j₂₁ ∘ₗ j₂)
        (fun x ↦ (hcomm₂₁ (i₂ x)).trans (congrArg j₂₁ (hcomm₂ x))) (hi₂₁.comp hi₂)
        (hj₂₁.comp hj₂) hjd
        (LinearMap.exists_comp_apply_eq_of_regularity (f := (T : E →ₗ[𝕜] F))
          (f' := (T₂ : E₂ →ₗ[𝕜] F₂)) hcomm₂₁ hj₂₁ hreg₂₁ hreg₂) =
      (hT₂.detLineEquivOfRegularity hcomm₂ hi₂ hj₂ hjd₂ hreg₂).trans
        (hT.detLineEquivOfRegularity (T' := (T₂ : E₂ →ₗ[𝕜] F₂)) hcomm₂₁ hi₂₁ hj₂₁ hjd₂₁
          hreg₂₁) := by
  simp only [IsFredholm.detLineEquivOfRegularity_def, ← LinearMap.detLineCongrKerCoker_trans]
  congr 1
  · -- On kernels both identifications are given by `i₂₁ ∘ i₂`.
    ext x
    simp only [LinearMap.coe_kerEquivOfRegularity_apply, LinearEquiv.trans_apply,
      LinearMap.coe_comp, Function.comp_apply]
  · -- On cokernels both identifications are given by `j₂₁ ∘ j₂`.
    refine LinearEquiv.toLinearMap_injective (Submodule.linearMap_qext _ (LinearMap.ext fun y ↦ ?_))
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Submodule.mkQ_apply, LinearMap.cokerEquivOfRegularity_mk, LinearEquiv.trans_apply]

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
          (fun t ht ↦ (hF t ht).of_regularity (i := (i : E' →ₗ[ℝ] E)) (hcomm t ht) hi hj hjd
            (hreg t ht))
          o) := by
  have hF' (t : ℝ) (ht : t ∈ uIcc a b) : IsFredholm (T' t) :=
    (hF t ht).of_regularity (i := (i : E' →ₗ[ℝ] E)) (hcomm t ht) hi hj hjd (hreg t ht)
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

omit [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F'] in
/-- **Complex orientations across regularity levels.** Let `A` and `A'` be Fredholm operators
intertwining almost complex structures, related by a regularity square `A ∘ i = j ∘ A'` whose
maps `i` and `j` intertwine the almost complex structures. Then the identification of their
determinant lines (`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`) carries the complex
orientation of `A'` to that of `A`. -/
theorem IsComplexLinearMap.map_detLineEquivOfRegularity_complexDetLineOrientation
    (hA : IsComplexLinearMap J J' (A : E →ₗ[ℝ] F)) (hAF : A.IsFredholm)
    (hA' : IsComplexLinearMap J₁ J₁' (A' : E' →ₗ[ℝ] F'))
    [FiniteDimensional ℝ (LinearMap.ker (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (A : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (LinearMap.ker (A' : E' →ₗ[ℝ] F'))]
    [FiniteDimensional ℝ (F' ⧸ LinearMap.range (A' : E' →ₗ[ℝ] F'))]
    (hcomm : ∀ u, A (i u) = j (A' u)) (hi : Function.Injective i) (hj : Function.Injective j)
    (hjd : DenseRange j) (hreg : ∀ u y, A u = j y → ∃ u', i u' = u)
    (hiJ : ∀ u, i (J₁ u) = J (i u)) (hjJ : ∀ y, j (J₁' y) = J' (j y)) :
    Module.Ray.map (hAF.detLineEquivOfRegularity (i := (i : E' →ₗ[ℝ] E)) hcomm hi hj hjd hreg)
      hA'.complexDetLineOrientation = hA.complexDetLineOrientation := by
  rw [IsFredholm.detLineEquivOfRegularity_def]
  refine hA'.map_detLineCongrKerCoker_complexDetLineOrientation hA _ _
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
  have hcx := hA.map_detLineEquivOfRegularity_complexDetLineOrientation hAF hA' hcommA hi hj hjd
    hregA hiJ hjJ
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

end TauCeti
