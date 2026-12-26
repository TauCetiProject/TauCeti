/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.TangentSpace.FormalCurve.Affine
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Checks: curve spans of a fat point, a node and a reducible surface

Computations with the span of the derivatives of formal curves, over a field `k`.

* On an affine space the curve span is the whole tangent space, at every rational point.
* On the fat point `Spec k[ε]` the curve span is zero, because `ε` is nilpotent and `k⟦X⟧` is
  reduced, although the tangent space is not zero.
* At the origin of the node `x * y = 0` the curve span is the whole tangent plane, spanned by the
  derivatives of the two axes. The vector with coordinates `(1, 1)` is nevertheless not the
  derivative of a formal curve: a formal curve in the node lies on one of the axes. So the
  derivatives of formal curves do not form a subspace, and curve-spanned does not mean that each
  tangent vector is the derivative of a formal curve.
* At the origin of the surface `x ^ 2 + x * y * z = 0` the curve span is the plane `x = 0`. Every
  vector in this plane is the derivative of a line on the surface. The tangent space has dimension
  three and the curve span has dimension two. So the curve span can be too small on a reduced scheme
  as well.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Remark 4.1.5, for the surface.
-/

public section

open AlgebraicGeometry PowerSeries TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.FormalCurveExamples

/-! ### Affine space -/

/-- At a rational point of an affine space, the curve span is the whole tangent space. -/
example {k : Type u} [Field k] (σ : Type u) (ρ : MvPolynomial σ k →ₐ[k] k) :
    formalCurveSpan k (Spec (.of (MvPolynomial σ k))) ρ.kernelPoint = ⊤ :=
  formalCurveSpan_kernelPoint_eq_top ρ

/-! ### The fat point -/

section FatPoint

variable (k : Type u) [Field k]

/-- The rational point of `Spec k[ε]`. -/
noncomputable abbrev fatPoint : DualNumber k →ₐ[k] k :=
  TrivSqZeroExt.fstHom k k k

/-- The curve span of `Spec k[ε]` at its point is zero. -/
theorem formalCurveSpan_fatPoint :
    formalCurveSpan k (Spec (.of (DualNumber k))) (fatPoint k).kernelPoint = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦
    (fatPoint k).dual_ext_kernelPointDifferential (DualNumber.adjoin_eps k) ?_
  rintro _ rfl
  rw [AlgHom.kernelPointDifferential_apply, LinearMap.zero_apply]
  refine apply_toCotangent_eq_zero_of_mem_formalCurveSpan_of_isNilpotent hv (.map ?_ _)
  simpa using DualNumber.isNilpotent_eps

/-- The differential of `ε` is not zero, so the tangent space of `Spec k[ε]` is not zero. -/
theorem kernelPointDifferential_eps_ne_zero :
    (fatPoint k).kernelPointDifferential DualNumber.eps ≠ 0 :=
  AlgHom.kernelPointDifferential_ne_zero_of_dualNumber (AlgHom.id k _) (by simp) (by simp)

end FatPoint

/-! ### Hypersurfaces through the origin -/

section Hypersurface

variable {k : Type u} [Field k] {σ : Type} {f : MvPolynomial σ k}

/-- The coordinate ring of the hypersurface `f = 0` in affine space. -/
abbrev HypersurfaceRing (f : MvPolynomial σ k) : Type u :=
  MvPolynomial σ k ⧸ Ideal.span {f}

/-- The coordinate functions of a hypersurface. -/
noncomputable abbrev coord (f : MvPolynomial σ k) (i : σ) : HypersurfaceRing f :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The point of a hypersurface with values in `B` given by a solution of its equation. -/
noncomputable def solution {B : Type u} [CommRing B] [Algebra k B] (b : σ → B)
    (hb : MvPolynomial.aeval b f = 0) : HypersurfaceRing f →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval b) fun _ ha ↦ RingHom.mem_ker.mp <|
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hb) ha

@[simp]
theorem solution_coord {B : Type u} [CommRing B] [Algebra k B] (b : σ → B)
    (hb : MvPolynomial.aeval b f = 0) (i : σ) : solution b hb (coord f i) = b i := by
  rw [solution, coord, ← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply,
    Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]

/-- The origin, as a rational point of a hypersurface through it. -/
noncomputable abbrev origin (h0 : MvPolynomial.aeval (0 : σ → k) f = 0) :
    HypersurfaceRing f →ₐ[k] k :=
  solution 0 h0

/-- An algebra homomorphism from the coordinate ring to `k` that kills the coordinates is the
origin. -/
private theorem eq_origin (h0 : MvPolynomial.aeval (0 : σ → k) f = 0)
    {g : HypersurfaceRing f →ₐ[k] k} (hg : ∀ i, g (coord f i) = 0) : g = origin h0 :=
  AlgHom.ext_of_adjoin_eq_top (Ideal.span {f}).adjoin_range_quotient_mk_X_eq_top <|
    Set.forall_mem_range.mpr fun i ↦ by simp [hg]

/-- A line through the origin contained in the hypersurface realizes its direction
as the derivative of a formal curve. -/
theorem exists_mem_formalCurveDerivatives_line
    (h0 : MvPolynomial.aeval (0 : σ → k) f = 0) (b : σ → k)
    (hb : MvPolynomial.aeval (fun j ↦ C (b j) * X : σ → k⟦X⟧) f = 0) :
    ∃ v ∈ formalCurveDerivatives k (Spec (.of (HypersurfaceRing f))) (origin h0).kernelPoint,
      ∀ j, v ((origin h0).kernelPointDifferential (coord f j)) = b j := by
  have hg : (constantCoeffAlgHom k).comp (solution _ hb) = origin h0 :=
    eq_origin h0 fun j ↦ by simp
  obtain ⟨v, hv, h⟩ := exists_mem_formalCurveDerivatives_kernelPoint (ρ := origin h0)
    (solution _ hb) fun a ↦ by rw [← hg, AlgHom.comp_apply, constantCoeffAlgHom_apply]
  exact ⟨v, hv, fun j ↦ by simp [h]⟩

/-- If the axis of the coordinate `i` lies in the hypersurface, the vector with coordinate `1` in
the direction `i` and `0` in the others is the derivative of a formal curve. -/
theorem exists_mem_formalCurveDerivatives_axis [DecidableEq σ]
    (h0 : MvPolynomial.aeval (0 : σ → k) f = 0) (i : σ)
    (hi : MvPolynomial.aeval (Pi.single i X : σ → k⟦X⟧) f = 0) :
    ∃ v ∈ formalCurveDerivatives k (Spec (.of (HypersurfaceRing f))) (origin h0).kernelPoint,
      ∀ j, v ((origin h0).kernelPointDifferential (coord f j)) = (Pi.single i 1 : σ → k) j := by
  apply exists_mem_formalCurveDerivatives_line h0 (Pi.single i 1)
  have he : (fun j ↦ C ((Pi.single i 1 : σ → k) j) * X) = Pi.single i X := by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [he, hi]

/-- Tangent vectors at the origin of a hypersurface are determined by their coordinates. -/
theorem dual_ext_coord {h0 : MvPolynomial.aeval (0 : σ → k) f = 0}
    {v w : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing f)))
      (origin h0).kernelPoint)}
    (h : ∀ i, v ((origin h0).kernelPointDifferential (coord f i)) =
      w ((origin h0).kernelPointDifferential (coord f i))) : v = w :=
  (origin h0).dual_ext_kernelPointDifferential
    (Ideal.span {f}).adjoin_range_quotient_mk_X_eq_top (Set.forall_mem_range.mpr h)

/-- If every vector `w ε` with coordinates in `k[ε]` satisfies the equation of a hypersurface, that
is, if the equation has no constant and no linear terms, then the differentials at the origin of the
coordinate functions are linearly independent. -/
theorem linearIndependent_kernelPointDifferential_coord
    (h0 : MvPolynomial.aeval (0 : σ → k) f = 0)
    (hf : ∀ w : σ → k, MvPolynomial.aeval (fun i ↦ (.inr (w i) : DualNumber k)) f = 0) :
    LinearIndependent k fun i ↦ (origin h0).kernelPointDifferential (coord f i) := by
  classical
  refine linearIndependent_iff'.mpr fun s c hc i his ↦ by_contra fun hi ↦ ?_
  simp only [← map_smul, ← map_sum] at hc
  refine AlgHom.kernelPointDifferential_ne_zero_of_dualNumber (solution _ (hf (Pi.single i 1)))
    (fun a ↦ ?_) ?_ hc
  · have hg : (TrivSqZeroExt.fstHom k k k).comp (solution _ (hf (Pi.single i 1))) = origin h0 :=
      eq_origin h0 fun j ↦ by simp
    rw [← hg, AlgHom.comp_apply, TrivSqZeroExt.fstHom_apply]
  · simpa [map_sum, map_smul, Pi.single_apply, his] using hi

/-- If every vector `w ε` with coordinates in `k[ε]` satisfies the equation of a hypersurface in
affine `n`-space, the tangent space of the hypersurface at the origin has dimension `n`. -/
theorem finrank_dual_origin [Fintype σ] (h0 : MvPolynomial.aeval (0 : σ → k) f = 0)
    (hf : ∀ w : σ → k, MvPolynomial.aeval (fun i ↦ (.inr (w i) : DualNumber k)) f = 0) :
    Module.finrank k (Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing f)))
      (origin h0).kernelPoint)) = Fintype.card σ := by
  have hspan : Submodule.span k
      (Set.range fun i ↦ (origin h0).kernelPointDifferential (coord f i)) = ⊤ := by
    by_contra h
    obtain ⟨v, hv, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    exact hv (dual_ext_coord fun i ↦ hle (Submodule.subset_span (Set.mem_range_self i)))
  rw [Subspace.dual_finrank_eq, Module.finrank_eq_card_basis
    (.mk (linearIndependent_kernelPointDifferential_coord h0 hf) hspan.ge)]

end Hypersurface

/-! ### The node -/

section Node

variable (k : Type u) [Field k]

/-- The equation `x * y` of the node. -/
noncomputable abbrev node : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 * MvPolynomial.X 1

/-- The origin of the node. -/
noncomputable abbrev nodeOrigin : HypersurfaceRing (node k) →ₐ[k] k :=
  origin (by simp)

private theorem exists_mem_formalCurveDerivatives_node (i : Fin 2) :
    ∃ v ∈ formalCurveDerivatives k (Spec (.of (HypersurfaceRing (node k))))
        (nodeOrigin k).kernelPoint,
      ∀ j, v ((nodeOrigin k).kernelPointDifferential (coord _ j)) = (Pi.single i 1 : Fin 2 → k) j :=
  exists_mem_formalCurveDerivatives_axis _ i (by fin_cases i <;> simp)

/-- The curve span at the origin of the node is the whole tangent space. -/
theorem formalCurveSpan_node :
    formalCurveSpan k (Spec (.of (HypersurfaceRing (node k)))) (nodeOrigin k).kernelPoint = ⊤ := by
  refine (Submodule.eq_top_iff').mpr fun v ↦ ?_
  choose e he hej using exists_mem_formalCurveDerivatives_node k
  rw [show v = ∑ i, v ((nodeOrigin k).kernelPointDifferential (coord _ i)) • e i from
    dual_ext_coord fun j ↦ by fin_cases j <;> simp [hej]]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (formalCurveDerivatives_subset_formalCurveSpan (he i))

/-- The product of the two coordinates of the derivative of a formal curve through the origin of
the node is zero. -/
theorem mul_eq_zero_of_mem_formalCurveDerivatives_node
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (node k))))
      (nodeOrigin k).kernelPoint)}
    (hv : v ∈ formalCurveDerivatives k (Spec (.of (HypersurfaceRing (node k))))
      (nodeOrigin k).kernelPoint) :
    v ((nodeOrigin k).kernelPointDifferential (coord _ 0)) *
      v ((nodeOrigin k).kernelPointDifferential (coord _ 1)) = 0 := by
  obtain ⟨φ, -, hφ⟩ := mem_formalCurveDerivatives_kernelPoint_iff.mp hv
  have h : φ (coord _ 0) * φ (coord _ 1) = 0 := by
    rw [← map_mul, ← map_mul, Ideal.Quotient.mk_singleton_self, map_zero]
  rw [hφ, hφ]
  rcases mul_eq_zero.mp h with h | h <;> simp [h]

/-- The derivatives of formal curves at the origin of the node do not fill the curve span: the
vector with coordinates `(1, 1)` lies in the curve span and is not the derivative of a formal
curve. -/
theorem exists_mem_formalCurveSpan_notMem_formalCurveDerivatives_node :
    ∃ v ∈ formalCurveSpan k (Spec (.of (HypersurfaceRing (node k)))) (nodeOrigin k).kernelPoint,
      (∀ j, v ((nodeOrigin k).kernelPointDifferential (coord _ j)) = 1) ∧
        v ∉ formalCurveDerivatives k (Spec (.of (HypersurfaceRing (node k))))
          (nodeOrigin k).kernelPoint := by
  choose e he hej using exists_mem_formalCurveDerivatives_node k
  have h1 (j : Fin 2) : (e 0 + e 1) ((nodeOrigin k).kernelPointDifferential (coord _ j)) = 1 := by
    fin_cases j <;> simp [hej]
  refine ⟨e 0 + e 1, Submodule.add_mem _ (formalCurveDerivatives_subset_formalCurveSpan (he 0))
    (formalCurveDerivatives_subset_formalCurveSpan (he 1)), h1, fun h ↦ ?_⟩
  simpa [h1] using mul_eq_zero_of_mem_formalCurveDerivatives_node k h

end Node

/-! ### The surface `x ^ 2 + x * y * z = 0` -/

section Surface

variable (k : Type u) [Field k]

/-- The equation `x ^ 2 + x * y * z` of the surface. -/
noncomputable abbrev surface : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

/-- The origin of the surface. -/
noncomputable abbrev surfaceOrigin : HypersurfaceRing (surface k) →ₐ[k] k :=
  origin (by simp)

/-- The equation of the surface is the product of `x` and `x + y * z`. -/
theorem surface_eq_mul : surface k = MvPolynomial.X 0 *
    (MvPolynomial.X 0 + MvPolynomial.X 1 * MvPolynomial.X 2) := by ring

/-- On the surface the product of the functions `x` and `x + y * z` is zero. -/
theorem coord_mul_eq_zero_surface :
    coord (surface k) 0 * (coord _ 0 + coord _ 1 * coord _ 2) = 0 := by
  simp only [← map_mul, ← map_add, ← surface_eq_mul, Ideal.Quotient.mk_singleton_self]

/-- The derivative of a formal curve through the origin of the surface has first coordinate zero:
such a curve satisfies `x = 0` or `x = -(y * z)`, and `y * z` has no linear term. -/
private theorem apply_eq_zero_of_mem_formalCurveDerivatives_surface
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint)}
    (hv : v ∈ formalCurveDerivatives k (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint) :
    v ((surfaceOrigin k).kernelPointDifferential (coord _ 0)) = 0 := by
  obtain ⟨φ, hφ0, hφ⟩ := mem_formalCurveDerivatives_kernelPoint_iff.mp hv
  have h : φ (coord _ 0) * (φ (coord _ 0) + φ (coord _ 1) * φ (coord _ 2)) = 0 := by
    rw [← map_mul, ← map_add, ← map_mul, coord_mul_eq_zero_surface, map_zero]
  rw [hφ]
  rcases mul_eq_zero.mp h with h | h
  · rw [h, map_zero]
  · rw [eq_neg_of_add_eq_zero_left h]
    simp [coeff_one_mul, hφ0]

/-- The curve span at the origin of the surface `x ^ 2 + x * y * z = 0` is the plane of tangent
vectors with first coordinate zero. -/
theorem mem_formalCurveSpan_surface_iff
    {v : Module.Dual k (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint)} :
    v ∈ formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k))))
        (surfaceOrigin k).kernelPoint ↔
      v ((surfaceOrigin k).kernelPointDifferential (coord _ 0)) = 0 := by
  refine ⟨apply_eq_zero_of_mem_formalCurveSpan fun w ↦
    apply_eq_zero_of_mem_formalCurveDerivatives_surface k, fun hv ↦ ?_⟩
  obtain ⟨e₁, he₁, h₁⟩ := exists_mem_formalCurveDerivatives_axis (f := surface k)
    (by simp) 1 (by simp)
  obtain ⟨e₂, he₂, h₂⟩ := exists_mem_formalCurveDerivatives_axis (f := surface k)
    (by simp) 2 (by simp)
  rw [show v = v ((surfaceOrigin k).kernelPointDifferential (coord _ 1)) • e₁ +
      v ((surfaceOrigin k).kernelPointDifferential (coord _ 2)) • e₂ from
    dual_ext_coord fun j ↦ by fin_cases j <;> simp [h₁, h₂, hv]]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (formalCurveDerivatives_subset_formalCurveSpan he₁))
    (Submodule.smul_mem _ _ (formalCurveDerivatives_subset_formalCurveSpan he₂))

/-- Every vector `w ε` satisfies the equation of the surface. -/
private theorem aeval_inr_surface (w : Fin 3 → k) :
    MvPolynomial.aeval (fun i ↦ (.inr (w i) : DualNumber k)) (surface k) = 0 := by
  simp only [map_add, map_mul, MvPolynomial.aeval_X, pow_two, TrivSqZeroExt.inr_mul_inr,
    zero_mul, add_zero]

/-- The function `x` on the surface has a nonzero differential at the origin. -/
theorem kernelPointDifferential_coord_surface_ne_zero :
    (surfaceOrigin k).kernelPointDifferential (coord _ 0) ≠ 0 :=
  (linearIndependent_kernelPointDifferential_coord _ (aeval_inr_surface k)).ne_zero 0

/-- The tangent space at the origin of the surface has dimension three. -/
theorem finrank_dual_surface :
    Module.finrank k (Module.Dual k
      (ZariskiCotangentSpace (Spec (.of (HypersurfaceRing (surface k))))
        (surfaceOrigin k).kernelPoint)) = 3 :=
  finrank_dual_origin _ (aeval_inr_surface k)

/-- The surface `x ^ 2 + x * y * z = 0` is not curve-spanned at the origin. -/
theorem formalCurveSpan_surface_ne_top :
    formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint ≠ ⊤ := fun h ↦
  kernelPointDifferential_coord_surface_ne_zero k <|
    (Module.forall_dual_apply_eq_zero_iff k _).mp fun _ ↦
      (mem_formalCurveSpan_surface_iff k).mp (h ▸ Submodule.mem_top)

/-- The curve span at the origin of the surface has dimension two. -/
theorem finrank_formalCurveSpan_surface :
    Module.finrank k (formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint) = 2 := by
  have hx := kernelPointDifferential_coord_surface_ne_zero k
  have hker : formalCurveSpan k (Spec (.of (HypersurfaceRing (surface k))))
      (surfaceOrigin k).kernelPoint = LinearMap.ker (Module.Dual.eval k _
        ((surfaceOrigin k).kernelPointDifferential (coord _ 0))) :=
    Submodule.ext fun v ↦ mem_formalCurveSpan_surface_iff k
  have : FiniteDimensional k (Module.Dual k (ZariskiCotangentSpace
      (Spec (.of (HypersurfaceRing (surface k)))) (surfaceOrigin k).kernelPoint)) :=
    .of_finrank_pos (by rw [finrank_dual_surface]; exact three_pos)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero
    ((Module.eval_apply_eq_zero_iff k _).not.mpr hx)
  rw [finrank_dual_surface] at h
  rw [hker]
  omega

local notation "S" => Spec (CommRingCat.of (HypersurfaceRing (surface k)))
local notation "o" => AlgHom.kernelPoint (surfaceOrigin k)
local notation "d" => AlgHom.kernelPointDifferential (surfaceOrigin k)
local notation "T" => Module.Dual k (ZariskiCotangentSpace S o)

/-- Every vector in the plane `x = 0` is realized by a line in the first component. -/
private theorem exists_mem_formalCurveDerivatives_surface (b : Fin 2 → k) :
    ∃ v ∈ formalCurveDerivatives k S o, ∀ i : Fin 2, v (d (coord _ i.succ)) = b i := by
  obtain ⟨v, hv, h⟩ := exists_mem_formalCurveDerivatives_line (f := surface k)
    (by simp) (Fin.cons 0 b) (by simp [surface])
  exact ⟨v, hv, fun i ↦ by simpa using h i.succ⟩

/-- On this surface every vector in the curve span is itself a derivative. -/
theorem formalCurveDerivatives_surface_eq_formalCurveSpan :
    formalCurveDerivatives k S o = (formalCurveSpan k S o : Set T) := by
  refine Set.Subset.antisymm formalCurveDerivatives_subset_formalCurveSpan fun v hv ↦ ?_
  obtain ⟨w, hw, h⟩ := exists_mem_formalCurveDerivatives_surface k
    (fun i ↦ v (d (coord _ i.succ)))
  have h0 := (mem_formalCurveSpan_surface_iff k).mp hv
  have hw0 := (mem_formalCurveSpan_surface_iff k).mp
    (formalCurveDerivatives_subset_formalCurveSpan hw)
  have he : w = v := dual_ext_coord fun i ↦ Fin.cases (hw0.trans h0.symm) h i
  rwa [← he]

private noncomputable def surfaceTangentCoordinates : T →ₗ[k] Fin 3 → k :=
  LinearMap.pi fun i ↦ Module.Dual.eval k _ (d (coord _ i))

private theorem surfaceTangentCoordinates_injective :
    Function.Injective (surfaceTangentCoordinates k) :=
  fun _ _ h ↦ dual_ext_coord (congrFun h)

/-- The three coordinate differentials identify the tangent space at the origin with `k³`. -/
noncomputable def surfaceTangentEquiv : T ≃ₗ[k] Fin 3 → k :=
  have hp := surfaceTangentCoordinates_injective k
  have := Module.Finite.of_injective _ hp
  (surfaceTangentCoordinates k).linearEquivOfInjective hp
    (by rw [finrank_dual_surface, Module.finrank_fin_fun])

/-- The coordinates of a tangent vector are its values on `dx`, `dy` and `dz`. -/
@[simp]
theorem surfaceTangentEquiv_apply (v : T) (i : Fin 3) :
    surfaceTangentEquiv k v i = v (d (coord _ i)) := by
  simp [surfaceTangentEquiv, surfaceTangentCoordinates]

/-- The inverse sends a triple to the tangent vector with those coordinate values. -/
@[simp]
theorem surfaceTangentEquiv_symm_apply (b : Fin 3 → k) (i : Fin 3) :
    (surfaceTangentEquiv k).symm b (d (coord _ i)) = b i := by
  rw [← surfaceTangentEquiv_apply, LinearEquiv.apply_symm_apply]

/-- In the coordinate identification the curve span is the plane `x = 0`. -/
@[simp]
theorem surfaceTangentEquiv_symm_mem_formalCurveSpan_iff (b : Fin 3 → k) :
    (surfaceTangentEquiv k).symm b ∈ formalCurveSpan k S o ↔ b 0 = 0 := by
  rw [mem_formalCurveSpan_surface_iff, surfaceTangentEquiv_symm_apply]

end Surface

end TauCeti.FormalCurveExamples
