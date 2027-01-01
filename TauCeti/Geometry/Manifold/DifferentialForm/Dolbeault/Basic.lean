/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialForm.Nijenhuis
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType

/-!
# The operators `∂` and `∂bar` on an almost complex manifold

Let `J` be a smooth almost complex structure on a manifold `M` and let `F` be a complex normed
space. On a complex-valued smooth form `φ` of type `(p,q)`, the operators `∂` and `∂bar` of `J` are
the components of type `(p+1,q)` and `(p,q+1)` of the exterior derivative `dφ`; on an arbitrary
smooth form they are defined by additivity over its type decomposition. They are complex-linear,
raise the bidegree by `(1,0)` and `(0,1)`, are exchanged by complex conjugation of the
coefficients, and commute with pullback along smooth pseudoholomorphic maps.

On an almost complex manifold `d` has two further components, of bidegrees `(2,-1)` and
`(-1,2)`, so `d ≠ ∂ + ∂bar` in general and `∂`, `∂bar` need not square to zero. On functions
`d = ∂ + ∂bar` always holds, and the squares of `∂` and `∂bar` on functions are given by the
Nijenhuis tensor `N_J = TauCeti.SmoothAlmostComplexStructure.nijenhuis`:
`∂bar ∂bar f(v, w) = -∂f(N_J(v, w)) / 4` and `∂∂f(v, w) = -∂bar f(N_J(v, w)) / 4`. These are the
evaluations of the components `∂bar ∂bar f` and `∂∂f` of `d²f = 0`, by the formulas of
`TauCeti.Geometry.Manifold.DifferentialForm.Nijenhuis` for the components of bidegree `(-1,2)`
and `(2,-1)` of `d` on one-forms. The component of type `(1,1)` of `d²f = 0` gives
`∂ ∂bar f + ∂bar ∂f = 0` on every almost complex manifold. Wherever `d = ∂ + ∂bar` on the forms of
two consecutive degrees, the components of `d² = 0` give `∂² = 0`, `∂bar² = 0` and
`∂ ∂bar + ∂bar ∂ = 0`. When `N_J = 0`, the components of bidegrees `(2,-1)` and `(-1,2)` of `d`
vanish in every degree, so `d = ∂ + ∂bar`, `∂² = 0`, `∂bar² = 0` and `∂ ∂bar + ∂bar ∂ = 0` on all
smooth forms.

## Main declarations

* `TauCeti.SmoothAlmostComplexStructure.del`, `TauCeti.SmoothAlmostComplexStructure.delBar`: the
  operators `∂` and `∂bar` on complex-valued smooth forms.
* `TauCeti.SmoothForm.IsOfType.del_eq`, `TauCeti.SmoothForm.IsOfType.delBar_eq`: on a form of type
  `(p,q)`, they are the type-`(p+1,q)` and type-`(p,q+1)` components of `d`.
* `TauCeti.SmoothForm.IsOfType.mextDerivₗ_eq_add_del_add_delBar_add`: the four bidegrees of `d`.
* `TauCeti.SmoothAlmostComplexStructure.del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar`,
  `TauCeti.SmoothAlmostComplexStructure.del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar`:
  wherever `d = ∂ + ∂bar`, `∂² = 0`, `∂bar² = 0` and `∂ ∂bar + ∂bar ∂ = 0`.
* `TauCeti.SmoothAlmostComplexStructure.delBar_delBar_apply`,
  `TauCeti.SmoothAlmostComplexStructure.del_del_apply`: the squares of `∂bar` and `∂` on functions
  through the Nijenhuis tensor.
* `TauCeti.SmoothAlmostComplexStructure.del_delBar_add_delBar_del`: `∂ ∂bar f + ∂bar ∂f = 0`.
* `TauCeti.SmoothAlmostComplexStructure.del_apply_apply_eq_delFunction`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_apply_apply_eq_dbarFunction`: on functions, `∂`
  and `∂bar` are the operators `TauCeti.SmoothAlmostComplexStructure.delFunction` and
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction` on the underlying function.
* `TauCeti.SmoothAlmostComplexStructure.del_apply_apply`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_apply_apply`: on functions,
  `∂f(v) = (df(v) - i df(J v)) / 2` and `∂bar f(v) = (df(v) + i df(J v)) / 2`.
* `TauCeti.SmoothAlmostComplexStructure.delBar_ofFunction_ofReal_val_apply`: for a real function
  `f`, the form `∂bar f` at `x` is the `(0,1)`-part of the covector `df_x`.
* `TauCeti.SmoothAlmostComplexStructure.delBar_apply_eq_zero_iff`,
  `TauCeti.SmoothAlmostComplexStructure.del_apply_eq_zero_iff`: `∂bar f` (respectively `∂f`)
  vanishes at a point exactly when `df ∘ J = i df` (respectively `-i df`).
* `TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero`:
  `d = ∂ + ∂bar` when `N_J = 0`.
* `TauCeti.SmoothForm.IsOfType.exists_delBar_eq_of_leftInverse`: exactness for `∂bar` transfers to
  pseudoholomorphic retracts.
* `TauCeti.SmoothAlmostComplexStructure.delBarType_mpullbackTypeEquiv`,
  `TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeQuotientRangePullbackEquiv`: pullback along
  a pseudoholomorphic diffeomorphism commutes with `∂bar` on type forms and identifies the
  subquotients `ker ∂bar / (ker ∂bar ∩ range ∂bar)` in each bidegree; when `∂bar² = 0`, for
  instance when `N_J = 0`, these are the cohomology groups of `∂bar`.
* `TauCeti.SmoothAlmostComplexStructure.del_del_eq_zero_of_nijenhuis_eq_zero`,
  `TauCeti.SmoothAlmostComplexStructure.delBar_delBar_eq_zero_of_nijenhuis_eq_zero`,
  `TauCeti.SmoothAlmostComplexStructure.del_delBar_add_delBar_del_of_nijenhuis_eq_zero`:
  `∂² = 0`, `∂bar² = 0` and `∂ ∂bar + ∂bar ∂ = 0` when `N_J = 0`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.3 and 2.6.
-/

public section

noncomputable section

open scoped Manifold ContDiff ComplexConjugate

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

namespace TauCeti

/-! ### The operators `∂` and `∂bar` -/

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- The operator `∂` of an almost complex structure `J` on complex-valued smooth `k`-forms. On a
form of type `(p,q)` it is the type-`(p+1,q)` component of the exterior derivative, and it is
additive over the type decomposition. -/
def del : SmoothForm I M F k →ₗ[ℂ] SmoothForm I M F (k + 1) where
  toFun φ := ∑ pq ∈ Finset.antidiagonal k,
    J.typeProjection (pq.1 + 1) pq.2 (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ))
  map_add' φ ψ := by simp [Finset.sum_add_distrib]
  map_smul' c φ := by simp [Finset.smul_sum]

/-- The operator `∂bar` of an almost complex structure `J` on complex-valued smooth `k`-forms. On a
form of type `(p,q)` it is the type-`(p,q+1)` component of the exterior derivative, and it is
additive over the type decomposition. -/
def delBar : SmoothForm I M F k →ₗ[ℂ] SmoothForm I M F (k + 1) where
  toFun φ := ∑ pq ∈ Finset.antidiagonal k,
    J.typeProjection pq.1 (pq.2 + 1) (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ))
  map_add' φ ψ := by simp [Finset.sum_add_distrib]
  map_smul' c φ := by simp [Finset.smul_sum]

/-- `∂φ` is the sum over all types `(p,q)` of the type-`(p+1,q)` component of the exterior
derivative of the type-`(p,q)` component of `φ`. -/
theorem del_apply (φ : SmoothForm I M F k) :
    J.del φ = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjection (pq.1 + 1) pq.2 (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ)) :=
  (rfl)

/-- `∂bar φ` is the sum over all types `(p,q)` of the type-`(p,q+1)` component of the exterior
derivative of the type-`(p,q)` component of `φ`. -/
theorem delBar_apply (φ : SmoothForm I M F k) :
    J.delBar φ = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjection pq.1 (pq.2 + 1) (mextDerivₗ I k (J.typeProjection pq.1 pq.2 φ)) :=
  (rfl)

/-- The Dolbeault differential commutes with transport across an equality of total degrees. -/
theorem delBar_cast {l : ℕ} (h : k = l) (φ : SmoothForm I M F k) :
    J.delBar (LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n) h φ) =
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm I M F n)
        (congrArg (· + 1) h) (J.delBar φ) := by
  subst l
  rfl

end SmoothAlmostComplexStructure

namespace SmoothForm

open SmoothAlmostComplexStructure

variable {J : SmoothAlmostComplexStructure I M} {φ : SmoothForm I M F k} {p q : ℕ}

/-- On a smooth form of type `(p,q)`, `∂` is the type-`(p+1,q)` component of the exterior
derivative. -/
theorem IsOfType.del_eq (h : φ.IsOfType J p q) :
    J.del φ = J.typeProjection (p + 1) q (mextDerivₗ I k φ) := by
  rw [del_apply]
  exact h.sum_typeProjection_eq (fun pq ψ ↦ J.typeProjection (pq.1 + 1) pq.2 (mextDerivₗ I k ψ))
    fun _ ↦ by simp

/-- On a smooth form of type `(p,q)`, `∂bar` is the type-`(p,q+1)` component of the exterior
derivative. -/
theorem IsOfType.delBar_eq (h : φ.IsOfType J p q) :
    J.delBar φ = J.typeProjection p (q + 1) (mextDerivₗ I k φ) := by
  rw [delBar_apply]
  exact h.sum_typeProjection_eq (fun pq ψ ↦ J.typeProjection pq.1 (pq.2 + 1) (mextDerivₗ I k ψ))
    fun _ ↦ by simp

/-- `∂` maps smooth forms of type `(p,q)` to smooth forms of type `(p+1,q)`. -/
theorem IsOfType.del (h : φ.IsOfType J p q) : (J.del φ).IsOfType J (p + 1) q := by
  rw [h.del_eq]
  exact J.isOfType_typeProjection (by rw [← h.add_eq]; ring) _

/-- `∂bar` maps smooth forms of type `(p,q)` to smooth forms of type `(p,q+1)`. -/
theorem IsOfType.delBar (h : φ.IsOfType J p q) : (J.delBar φ).IsOfType J p (q + 1) := by
  rw [h.delBar_eq]
  exact J.isOfType_typeProjection (by rw [← h.add_eq]; ring) _

/-- **The four bidegrees of `d`.** The exterior derivative of a smooth form of type `(p,q)` is the
sum of its components of types `(p+2,q-1)` and `(p-1,q+2)` and of `∂φ` and `∂bar φ`. -/
theorem IsOfType.mextDerivₗ_eq_add_del_add_delBar_add (h : φ.IsOfType J p q) :
    mextDerivₗ I k φ =
      J.typeProjection (p + 2) (q - 1) (mextDerivₗ I k φ) + J.del φ + J.delBar φ +
        J.typeProjection (p - 1) (q + 2) (mextDerivₗ I k φ) := by
  rw [h.del_eq, h.delBar_eq]
  exact h.mextDerivₗ_eq_typeProjection_add

end SmoothForm

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- The restriction of `∂bar` to forms of type `(p,q)`, with codomain the forms of type
`(p,q+1)`. This restriction is available even without integrability. -/
def delBarType (p q : ℕ) :
    J.typeForms (F := F) p q →ₗ[ℂ] J.typeForms (F := F) p (q + 1) :=
  (J.delBar.comp (J.typeForms (F := F) p q).subtype).codRestrict _ fun φ ↦
    (J.mem_typeForms p (q + 1) _).mpr ((J.mem_typeForms p q _).mp φ.property).delBar

/-- The differential on type forms agrees with `∂bar` on the underlying smooth forms. -/
@[simp]
theorem coe_delBarType (p q : ℕ) (φ : J.typeForms (F := F) p q) :
    (J.delBarType p q φ : SmoothForm I M F (p + (q + 1))) = J.delBar φ.val := (rfl)

/-! ### Type components of `∂` and `∂bar` -/

/-- The type-`(p+1,q)` component of `∂φ` is `∂` of the type-`(p,q)` component of `φ`. -/
theorem typeProjection_del (p q : ℕ) (φ : SmoothForm I M F k) :
    J.typeProjection (p + 1) q (J.del φ) = J.del (J.typeProjection p q φ) := by
  by_cases hpq : p + q = k
  · conv_lhs => rw [← J.sum_typeProjection φ]
    rw [map_sum, map_sum, Finset.sum_eq_single (p, q)]
    · exact (J.isOfType_typeProjection hpq φ).del.typeProjection_self
    · intro pq hmem hne
      have h := J.isOfType_typeProjection (Finset.mem_antidiagonal.1 hmem) φ
      refine h.del.typeProjection_of_ne ?_
      simpa [Prod.ext_iff, eq_comm] using hne
    · exact fun h ↦ absurd (Finset.mem_antidiagonal.2 hpq) h
  · simp [J.typeProjection_eq_zero hpq,
      J.typeProjection_eq_zero (show p + 1 + q ≠ k + 1 by omega)]

/-- The type-`(p,q+1)` component of `∂bar φ` is `∂bar` of the type-`(p,q)` component of `φ`. -/
theorem typeProjection_delBar (p q : ℕ) (φ : SmoothForm I M F k) :
    J.typeProjection p (q + 1) (J.delBar φ) = J.delBar (J.typeProjection p q φ) := by
  by_cases hpq : p + q = k
  · conv_lhs => rw [← J.sum_typeProjection φ]
    rw [map_sum, map_sum, Finset.sum_eq_single (p, q)]
    · exact (J.isOfType_typeProjection hpq φ).delBar.typeProjection_self
    · intro pq hmem hne
      have h := J.isOfType_typeProjection (Finset.mem_antidiagonal.1 hmem) φ
      refine h.delBar.typeProjection_of_ne ?_
      simpa [Prod.ext_iff, eq_comm] using hne
    · exact fun h ↦ absurd (Finset.mem_antidiagonal.2 hpq) h
  · simp [J.typeProjection_eq_zero hpq,
      J.typeProjection_eq_zero (show p + (q + 1) ≠ k + 1 by omega)]

/-- `∂φ` has no component of type `(0,q)`. -/
@[simp]
theorem typeProjection_zero_left_del_eq_zero (q : ℕ) (φ : SmoothForm I M F k) :
    J.typeProjection 0 q (J.del φ) = 0 := by
  conv_lhs => rw [← J.sum_typeProjection φ]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun pq hmem ↦ ?_
  exact (J.isOfType_typeProjection (Finset.mem_antidiagonal.1 hmem) φ).del.typeProjection_of_ne
    (by simp)

/-- `∂bar φ` has no component of type `(p,0)`. -/
@[simp]
theorem typeProjection_zero_right_delBar_eq_zero (p : ℕ) (φ : SmoothForm I M F k) :
    J.typeProjection p 0 (J.delBar φ) = 0 := by
  conv_lhs => rw [← J.sum_typeProjection φ]
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun pq hmem ↦ ?_
  exact (J.isOfType_typeProjection (Finset.mem_antidiagonal.1 hmem) φ).delBar.typeProjection_of_ne
    (by simp)

/-! ### Coefficient maps and pullback -/

section MapCoeff

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {L : F →L[ℝ] G}

/-- A complex-linear coefficient map commutes with `∂`. -/
theorem mapCoeff_del (hL : ∀ (c : ℂ) v, L (c • v) = c • L v) (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.del φ) = J.del (SmoothForm.mapCoeff L φ) := by
  simp only [del_apply, map_sum, J.mapCoeff_typeProjection hL, ← SmoothForm.mextDerivₗ_mapCoeff]

/-- A complex-linear coefficient map commutes with `∂bar`. -/
theorem mapCoeff_delBar (hL : ∀ (c : ℂ) v, L (c • v) = c • L v) (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.delBar φ) = J.delBar (SmoothForm.mapCoeff L φ) := by
  simp only [delBar_apply, map_sum, J.mapCoeff_typeProjection hL, ← SmoothForm.mextDerivₗ_mapCoeff]

/-- A conjugate-linear coefficient map, such as complex conjugation, turns `∂` into `∂bar`. -/
theorem mapCoeff_del_of_map_smul_conj (hL : ∀ (c : ℂ) v, L (c • v) = conj c • L v)
    (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.del φ) = J.delBar (SmoothForm.mapCoeff L φ) := by
  simp only [del_apply, delBar_apply, map_sum, J.mapCoeff_typeProjection_of_map_smul_conj hL,
    ← SmoothForm.mextDerivₗ_mapCoeff]
  exact Finset.Nat.sum_antidiagonal_swap (f := fun pq ↦
    J.typeProjection pq.1 (pq.2 + 1)
      (mextDerivₗ I k (J.typeProjection pq.1 pq.2 (SmoothForm.mapCoeff L φ))))

/-- A conjugate-linear coefficient map, such as complex conjugation, turns `∂bar` into `∂`. -/
theorem mapCoeff_delBar_of_map_smul_conj (hL : ∀ (c : ℂ) v, L (c • v) = conj c • L v)
    (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (J.delBar φ) = J.del (SmoothForm.mapCoeff L φ) := by
  simp only [del_apply, delBar_apply, map_sum, J.mapCoeff_typeProjection_of_map_smul_conj hL,
    ← SmoothForm.mextDerivₗ_mapCoeff]
  exact Finset.Nat.sum_antidiagonal_swap (f := fun pq ↦
    J.typeProjection (pq.1 + 1) pq.2
      (mextDerivₗ I k (J.typeProjection pq.1 pq.2 (SmoothForm.mapCoeff L φ))))

end MapCoeff

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {J' : SmoothAlmostComplexStructure I' M'} {u : M → M'}

/-- Pullback along a smooth pseudoholomorphic map commutes with `∂`. -/
theorem mpullback_del (hu : ContMDiff I I' ∞ u) (hJ : IsPseudoholomorphic J J' u)
    (φ : SmoothForm I' M' F k) :
    SmoothForm.mpullback u hu (J'.del φ) = J.del (SmoothForm.mpullback u hu φ) := by
  simp only [del_apply, map_sum, mpullback_typeProjection hu hJ, ← SmoothForm.mextDerivₗ_mpullback]

/-- Pullback along a smooth pseudoholomorphic map commutes with `∂bar`. -/
theorem mpullback_delBar (hu : ContMDiff I I' ∞ u) (hJ : IsPseudoholomorphic J J' u)
    (φ : SmoothForm I' M' F k) :
    SmoothForm.mpullback u hu (J'.delBar φ) = J.delBar (SmoothForm.mpullback u hu φ) := by
  simp only [delBar_apply, map_sum, mpullback_typeProjection hu hJ,
    ← SmoothForm.mextDerivₗ_mpullback]

variable {J} in
/-- **Exactness for `∂bar` transfers to pseudoholomorphic retracts.** Let `f : M → M'` and
`g : M' → M` be smooth pseudoholomorphic maps with `g ∘ f = id`, for instance the two directions of
a pseudoholomorphic diffeomorphism. If every smooth `∂bar`-closed form of type `(p,q+1)` on `M'` is
`∂bar` of a smooth form of type `(p,q)`, then so is every such form on `M`. -/
theorem _root_.TauCeti.SmoothForm.IsOfType.exists_delBar_eq_of_leftInverse {f : M → M'} {g : M' → M}
    (hf : ContMDiff I I' ∞ f) (hfJ : IsPseudoholomorphic J J' f)
    (hg : ContMDiff I' I ∞ g) (hgJ : IsPseudoholomorphic J' J g)
    (hgf : Function.LeftInverse g f) {p q : ℕ}
    (h : ∀ η : SmoothForm I' M' F (k + 1), η.IsOfType J' p (q + 1) → J'.delBar η = 0 →
      ∃ ξ : SmoothForm I' M' F k, ξ.IsOfType J' p q ∧ J'.delBar ξ = η)
    {η : SmoothForm I M F (k + 1)} (hη : η.IsOfType J p (q + 1)) (hclosed : J.delBar η = 0) :
    ∃ ξ : SmoothForm I M F k, ξ.IsOfType J p q ∧ J.delBar ξ = η := by
  -- pull the form back along `g`, and a primitive back along `f`
  obtain ⟨ξ, hξ, hξη⟩ := h _ (hη.mpullback hg hgJ) (by
    rw [← mpullback_delBar _ hg hgJ, hclosed, map_zero])
  refine ⟨SmoothForm.mpullback f hf ξ, hξ.mpullback hf hfJ, ?_⟩
  rw [← mpullback_delBar _ hf hfJ, hξη, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr _ contMDiff_id hgf.comp_eq_id, SmoothForm.mpullback_id,
    LinearMap.id_apply]

/-- Pullback of type forms along a smooth pseudoholomorphic map commutes with `∂bar`. -/
theorem delBarType_mpullbackType (hu : ContMDiff I I' ∞ u) (hJ : IsPseudoholomorphic J J' u)
    (p q : ℕ) (φ : J'.typeForms (F := F) p q) :
    J.delBarType p q (mpullbackType hu hJ p q φ) =
      mpullbackType hu hJ p (q + 1) (J'.delBarType p q φ) :=
  Subtype.ext <| by
    simp only [coe_delBarType, coe_mpullbackType, mpullback_delBar _ hu hJ]

variable (Φ : M ≃ₘ⟮I, I'⟯ M') (hJ : IsPseudoholomorphic J J' Φ)

/-- Pullback of type forms along a pseudoholomorphic diffeomorphism commutes with `∂bar`. -/
theorem delBarType_mpullbackTypeEquiv (p q : ℕ) (φ : J'.typeForms (F := F) p q) :
    J.delBarType p q (mpullbackTypeEquiv Φ hJ p q φ) =
      mpullbackTypeEquiv Φ hJ p (q + 1) (J'.delBarType p q φ) := by
  simpa only [mpullbackTypeEquiv_apply] using J.delBarType_mpullbackType Φ.contMDiff hJ p q φ

/-- Pullback along a pseudoholomorphic diffeomorphism carries the `∂bar`-closed forms of type
`(p,q)` onto the `∂bar`-closed forms of type `(p,q)`. -/
theorem map_ker_delBarType_mpullbackTypeEquiv (p q : ℕ) :
    (LinearMap.ker (J'.delBarType (F := F) p q)).map
        (mpullbackTypeEquiv (F := F) Φ hJ p q).toLinearMap =
      LinearMap.ker (J.delBarType (F := F) p q) :=
  LinearMap.map_ker_eq_ker_of_comp_eq _ (mpullbackTypeEquiv Φ hJ p q).surjective
    (mpullbackTypeEquiv Φ hJ p (q + 1)).injective
    (LinearMap.ext (J.delBarType_mpullbackTypeEquiv Φ hJ p q))

/-- Pullback along a pseudoholomorphic diffeomorphism carries the `∂bar`-exact forms of type
`(p, q + 1)` onto the `∂bar`-exact forms of type `(p, q + 1)`. -/
theorem map_range_delBarType_mpullbackTypeEquiv (p q : ℕ) :
    (LinearMap.range (J'.delBarType (F := F) p q)).map
        (mpullbackTypeEquiv (F := F) Φ hJ p (q + 1)).toLinearMap =
      LinearMap.range (J.delBarType (F := F) p q) :=
  LinearMap.map_range_eq_range_of_comp_eq _ (mpullbackTypeEquiv Φ hJ p q).surjective
    (LinearMap.ext (J.delBarType_mpullbackTypeEquiv Φ hJ p q))

/-- Pullback along a pseudoholomorphic diffeomorphism identifies the subquotients
`ker ∂bar / (ker ∂bar ∩ range ∂bar)` in bidegree `(p, q + 1)`. When `∂bar² = 0`, for instance
when `N_J = 0`, the range lies in the kernel and these are the cohomology groups of `∂bar`. -/
noncomputable def kerDelBarTypeQuotientRangePullbackEquiv (p q : ℕ) :
    (LinearMap.ker (J'.delBarType (F := F) p (q + 1))).Subquotient
        (LinearMap.range (J'.delBarType (F := F) p q)) ≃ₗ[ℂ]
      (LinearMap.ker (J.delBarType (F := F) p (q + 1))).Subquotient
        (LinearMap.range (J.delBarType (F := F) p q)) :=
  Submodule.Subquotient.congr (mpullbackTypeEquiv Φ hJ p (q + 1))
    (J.map_ker_delBarType_mpullbackTypeEquiv Φ hJ p (q + 1))
    (J.map_range_delBarType_mpullbackTypeEquiv Φ hJ p q)

-- Fix the scalar ring before searching for the group structure on the kernel; otherwise synthesis
-- for the quotient exceeds the default instance budget.
/-- The additive group of `∂bar`-closed forms of type `(p,q)`, with complex scalars fixed. -/
local instance kerDelBarTypeAddCommGroup (p q : ℕ) :
    AddCommGroup (LinearMap.ker (J.delBarType (F := F) p q)) :=
  Submodule.addCommGroup (R := ℂ) _

/-- The identification of the subquotients `ker ∂bar / (ker ∂bar ∩ range ∂bar)` along a
pseudoholomorphic diffeomorphism sends the class of a closed form to the class of its
pullback. -/
@[simp]
theorem kerDelBarTypeQuotientRangePullbackEquiv_mk (p q : ℕ)
    (φ : LinearMap.ker (J'.delBarType (F := F) p (q + 1))) :
    J.kerDelBarTypeQuotientRangePullbackEquiv Φ hJ p q (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨mpullbackTypeEquiv Φ hJ p (q + 1) φ,
        J.map_ker_delBarType_mpullbackTypeEquiv (F := F) Φ hJ p (q + 1) ▸
          Submodule.mem_map_of_mem φ.property⟩ :=
  Submodule.Subquotient.congr_mk ..

end Pullback

/-! ### Squares when `d = ∂ + ∂bar` -/

section DelAddDelBar

variable {J}
  (hd : ∀ φ : SmoothForm I M F k, mextDerivₗ I k φ = J.del φ + J.delBar φ)
  (hd' : ∀ φ : SmoothForm I M F (k + 1), mextDerivₗ I (k + 1) φ = J.del φ + J.delBar φ)
include hd hd'

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then on a `k`-form `φ` of type `(p,q)`
the components of `d²φ = 0` of the types `(p+2,q)`, `(p+1,q+1)` and `(p,q+2)` are `∂∂φ`,
`∂ ∂bar φ + ∂bar ∂φ` and `∂bar ∂bar φ`, so these vanish. -/
private theorem del_del_and_delBar_delBar_of_isOfType {φ : SmoothForm I M F k} {p q : ℕ}
    (hφ : φ.IsOfType J p q) :
    J.del (J.del φ) = 0 ∧ J.del (J.delBar φ) + J.delBar (J.del φ) = 0 ∧
      J.delBar (J.delBar φ) = 0 := by
  have h : J.del (J.del φ) + J.delBar (J.del φ) + (J.del (J.delBar φ) + J.delBar (J.delBar φ)) =
      0 := by
    rw [← hd', ← hd', ← map_add, ← hd, ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ,
      LinearMap.zero_apply]
  have h₂₀ := congrArg (J.typeProjection (p + 1 + 1) q) h
  have h₀₂ := congrArg (J.typeProjection p (q + 1 + 1)) h
  simp only [map_add, map_zero, hφ.del.del.typeProjection_self,
    hφ.delBar.delBar.typeProjection_self,
    hφ.del.delBar.typeProjection_of_ne (p' := p + 1 + 1) (q' := q) (by grind),
    hφ.delBar.del.typeProjection_of_ne (p' := p + 1 + 1) (q' := q) (by grind),
    hφ.delBar.delBar.typeProjection_of_ne (p' := p + 1 + 1) (q' := q) (by grind),
    hφ.del.del.typeProjection_of_ne (p' := p) (q' := q + 1 + 1) (by grind),
    hφ.del.delBar.typeProjection_of_ne (p' := p) (q' := q + 1 + 1) (by grind),
    hφ.delBar.del.typeProjection_of_ne (p' := p) (q' := q + 1 + 1) (by grind),
    add_zero, zero_add] at h₂₀ h₀₂
  refine ⟨h₂₀, ?_, h₀₂⟩
  rw [h₂₀, h₀₂, zero_add, add_zero] at h
  exact (add_comm _ _).trans h

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then `∂∂φ = 0` for every `k`-form `φ`. -/
theorem del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar (φ : SmoothForm I M F k) :
    J.del (J.del φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType (f := J.del ∘ₗ J.del)
    (fun _ _ _ _ hψ ↦ (del_del_and_delBar_delBar_of_isOfType hd hd' hψ).1) φ

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then `∂bar ∂bar φ = 0` for every
`k`-form `φ`. -/
theorem delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar (φ : SmoothForm I M F k) :
    J.delBar (J.delBar φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType (f := J.delBar ∘ₗ J.delBar)
    (fun _ _ _ _ hψ ↦ (del_del_and_delBar_delBar_of_isOfType hd hd' hψ).2.2) φ

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then `∂ ∂bar φ + ∂bar ∂φ = 0` for every
`k`-form `φ`. -/
theorem del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar (φ : SmoothForm I M F k) :
    J.del (J.delBar φ) + J.delBar (J.del φ) = 0 :=
  J.map_eq_zero_of_forall_isOfType (f := J.del ∘ₗ J.delBar + J.delBar ∘ₗ J.del)
    (fun _ _ _ _ hψ ↦ (del_del_and_delBar_delBar_of_isOfType hd hd' hψ).2.1) φ

/-- If `d = ∂ + ∂bar` on `k`-forms and on `(k+1)`-forms, then
`∂bar ∂φ = -∂ ∂bar φ`. -/
theorem delBar_del_of_mextDerivₗ_eq_del_add_delBar (φ : SmoothForm I M F k) :
    J.delBar (J.del φ) = -J.del (J.delBar φ) :=
  eq_neg_of_add_eq_zero_right
    (del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar hd hd' φ)

end DelAddDelBar

/-! ### Functions -/

/-- On functions, `d = ∂ + ∂bar`. -/
theorem del_add_delBar_eq_mextDerivₗ (f : SmoothForm I M F 0) :
    J.del f + J.delBar f = mextDerivₗ I 0 f := by
  have hf := SmoothForm.isOfType_zero_zero f J
  rw [hf.del_eq, hf.delBar_eq]
  exact J.typeProjection_one_zero_add_zero_one _

/-- On functions, the exterior derivative of `∂bar f` is minus that of `∂f`. -/
private theorem mextDerivₗ_delBar (f : SmoothForm I M F 0) :
    mextDerivₗ I 1 (J.delBar f) = -mextDerivₗ I 1 (J.del f) := by
  rw [eq_neg_iff_add_eq_zero, ← map_add, add_comm (J.delBar f), del_add_delBar_eq_mextDerivₗ,
    ← LinearMap.comp_apply, mextDerivₗ_comp_mextDerivₗ, LinearMap.zero_apply]

/-- On every almost complex manifold, `∂ ∂bar f + ∂bar ∂f = 0` for functions `f`. This is the
type-`(1,1)` component of `d²f = 0`. -/
theorem del_delBar_add_delBar_del (f : SmoothForm I M F 0) :
    J.del (J.delBar f) + J.delBar (J.del f) = 0 := by
  have hf := SmoothForm.isOfType_zero_zero f J
  rw [hf.delBar.del_eq, hf.del.delBar_eq, mextDerivₗ_delBar, map_neg, neg_add_cancel]

/-- On functions, `∂` of the `0`-form `f` is the operator `∂` on the function `y ↦ f y`:
`∂f(v) = (J.delFunction f)(v)`. -/
theorem del_apply_apply_eq_delFunction (f : SmoothForm I M F 0) (x : M) (v : TangentSpace I x) :
    (J.del f).val x ![v] = J.delFunction (fun y ↦ f.val y 0) x v := by
  rw [(SmoothForm.isOfType_zero_zero f J).del_eq, delFunction_apply, ← Complex.coe_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [coe_typeProjection, zero_add, ContinuousLinearMap.typeProjection_one_zero,
    LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    _root_.smul_apply, _root_.sub_apply]
  rw [ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_one, mextDerivₗ_zero_apply,
    mextDerivₗ_zero_apply]

/-- On functions, `∂bar` of the `0`-form `f` is the operator `∂bar` on the function `y ↦ f y`:
`∂bar f(v) = (J.dbarFunction f)(v)`. -/
theorem delBar_apply_apply_eq_dbarFunction (f : SmoothForm I M F 0) (x : M)
    (v : TangentSpace I x) :
    (J.delBar f).val x ![v] = J.dbarFunction (fun y ↦ f.val y 0) x v := by
  rw [(SmoothForm.isOfType_zero_zero f J).delBar_eq, dbarFunction_apply, ← Complex.coe_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [coe_typeProjection, zero_add, ContinuousLinearMap.typeProjection_zero_one,
    LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    _root_.smul_apply, _root_.add_apply]
  rw [ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_one, mextDerivₗ_zero_apply,
    mextDerivₗ_zero_apply]

/-- **`∂` on functions.** For a smooth function `f`, `∂f(v) = (df(v) - i df(J v)) / 2`. -/
theorem del_apply_apply (f : SmoothForm I M F 0) (x : M) (v : TangentSpace I x) :
    (J.del f).val x ![v] = (2 : ℂ)⁻¹ • (mvfderiv I (fun y ↦ f.val y 0) x v -
      Complex.I • mvfderiv I (fun y ↦ f.val y 0) x (J x v)) := by
  rw [del_apply_apply_eq_delFunction, delFunction_apply, ← Complex.coe_smul, Complex.ofReal_inv,
    Complex.ofReal_ofNat]

/-- **`∂bar` on functions.** For a smooth function `f`, `∂bar f(v) = (df(v) + i df(J v)) / 2`. -/
theorem delBar_apply_apply (f : SmoothForm I M F 0) (x : M) (v : TangentSpace I x) :
    (J.delBar f).val x ![v] = (2 : ℂ)⁻¹ • (mvfderiv I (fun y ↦ f.val y 0) x v +
      Complex.I • mvfderiv I (fun y ↦ f.val y 0) x (J x v)) := by
  rw [delBar_apply_apply_eq_dbarFunction, dbarFunction_apply, ← Complex.coe_smul,
    Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- At a point `x`, `∂bar` of a real-valued smooth function `f` is the `(0,1)`-part of the covector
`df_x`. -/
theorem delBar_ofFunction_ofReal_val_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (J.delBar (SmoothForm.ofFunction (ContMDiffMap.ofReal f))).val x =
      (J.toEndomorphism x).typeProjection 0 1
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1)
          (Complex.ofRealCLM ∘L mvfderiv I f x)) := by
  ext v
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext (Fin.forall_fin_one.2 rfl)⟩
  rw [ContinuousLinearMap.typeProjection_zero_one_ofRealCLM_comp_apply, delBar_apply_apply,
    SmoothForm.ofFunction_apply_zero, smul_eq_mul, smul_eq_mul]
  have h : ⇑(ContMDiffMap.ofReal f) = Complex.ofRealCLM ∘ f :=
    funext (ContMDiffMap.ofReal_apply _)
  have hf := (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  rw [h, Complex.ofRealCLM.mvfderiv_comp_apply hf, Complex.ofRealCLM.mvfderiv_comp_apply hf,
    Complex.ofRealCLM_apply, Complex.ofRealCLM_apply]

/-- `∂bar f` vanishes at a point exactly when `∂bar` of the function `y ↦ f y` does. -/
theorem delBar_apply_eq_zero_iff_dbarFunction_eq_zero (f : SmoothForm I M F 0) (x : M) :
    (J.delBar f).val x = 0 ↔ J.dbarFunction (fun y ↦ f.val y 0) x = 0 := by
  rw [ContinuousAlternatingMap.eq_zero_iff_forall_apply_fin_one, ContinuousLinearMap.ext_iff]
  simp only [delBar_apply_apply_eq_dbarFunction, zero_apply]

/-- `∂bar f` vanishes at a point exactly when the differential of `f` there is complex linear
for `J`: `df(J v) = i df(v)`. -/
theorem delBar_apply_eq_zero_iff (f : SmoothForm I M F 0) (x : M) :
    (J.delBar f).val x = 0 ↔ ∀ v, mvfderiv I (fun y ↦ f.val y 0) x (J x v) =
      Complex.I • mvfderiv I (fun y ↦ f.val y 0) x v :=
  (J.delBar_apply_eq_zero_iff_dbarFunction_eq_zero f x).trans (J.dbarFunction_eq_zero_iff _ x)

/-- `∂f` vanishes at a point exactly when the differential of `f` there is conjugate linear for
`J`: `df(J v) = -i df(v)`. -/
theorem del_apply_eq_zero_iff (f : SmoothForm I M F 0) (x : M) :
    (J.del f).val x = 0 ↔ ∀ v, mvfderiv I (fun y ↦ f.val y 0) x (J x v) =
      -Complex.I • mvfderiv I (fun y ↦ f.val y 0) x v := by
  refine (ContinuousAlternatingMap.eq_zero_iff_forall_apply_fin_one _).trans
    (forall_congr' fun v ↦ ?_)
  rw [del_apply_apply, smul_eq_zero, or_iff_right (by norm_num)]
  constructor <;> intro h
  · rw [sub_eq_zero.1 h, neg_smul, smul_smul, Complex.I_mul_I, neg_one_smul, _root_.neg_neg]
  · rw [h, smul_smul, mul_neg, Complex.I_mul_I, _root_.neg_neg, one_smul, sub_self]

variable [FiniteDimensional ℝ E]

/-- **`∂bar²` on functions is the Nijenhuis tensor.** For a smooth function `f`,
`∂bar ∂bar f(v, w) = -∂f(N_J(v, w)) / 4`. -/
theorem delBar_delBar_apply (f : SmoothForm I M F 0) (x : M) (v w : TangentSpace I x) :
    (J.delBar (J.delBar f)).val x ![v, w] = -(4 : ℂ)⁻¹ • (J.del f).val x ![J.nijenhuis x v w] := by
  have hf := SmoothForm.isOfType_zero_zero f J
  rw [hf.delBar.delBar_eq, mextDerivₗ_delBar, map_neg, SmoothForm.neg_toRoughForm, Pi.neg_apply,
    _root_.neg_apply, neg_smul]
  exact congrArg Neg.neg (hf.del.typeProjection_zero_two_mextDerivₗ_apply x v w)

/-- **`∂²` on functions is the Nijenhuis tensor.** For a smooth function `f`,
`∂∂f(v, w) = -∂bar f(N_J(v, w)) / 4`. -/
theorem del_del_apply (f : SmoothForm I M F 0) (x : M) (v w : TangentSpace I x) :
    (J.del (J.del f)).val x ![v, w] = -(4 : ℂ)⁻¹ • (J.delBar f).val x ![J.nijenhuis x v w] := by
  have hf := SmoothForm.isOfType_zero_zero f J
  rw [hf.del.del_eq, ← neg_eq_iff_eq_neg.2 (mextDerivₗ_delBar J f), map_neg,
    SmoothForm.neg_toRoughForm, Pi.neg_apply, _root_.neg_apply, neg_smul]
  exact congrArg Neg.neg (hf.delBar.typeProjection_two_zero_mextDerivₗ_apply x v w)

/-! ### Vanishing Nijenhuis tensor -/

/-- If the Nijenhuis tensor vanishes, `d = ∂ + ∂bar` on smooth forms of every degree. -/
theorem mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero (hJ : J.nijenhuis = 0)
    (φ : SmoothForm I M F k) : mextDerivₗ I k φ = J.del φ + J.delBar φ :=
  J.map_eq_of_forall_isOfType (f := mextDerivₗ I k) (g := J.del + J.delBar)
    (fun p q hpq ψ hψ ↦ by
      have h₀₂ : J.typeProjection (p - 1) (q + 2) (mextDerivₗ I k ψ) = 0 := by
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · rw [J.typeProjection_eq_zero (by omega : 0 - 1 + (q + 2) ≠ k + 1), LinearMap.zero_apply]
        · exact hψ.typeProjection_mextDerivₗ_eq_zero_of_nijenhuis_eq_zero hJ (Or.inr (by omega))
      rw [LinearMap.add_apply, hψ.mextDerivₗ_eq_add_del_add_delBar_add,
        hψ.typeProjection_mextDerivₗ_eq_zero_of_nijenhuis_eq_zero hJ (Or.inl rfl), h₀₂, zero_add,
        add_zero]) φ

/-- If the Nijenhuis tensor vanishes, `∂∂φ = 0` for every smooth form `φ`. -/
theorem del_del_eq_zero_of_nijenhuis_eq_zero (hJ : J.nijenhuis = 0) (φ : SmoothForm I M F k) :
    J.del (J.del φ) = 0 :=
  del_del_eq_zero_of_mextDerivₗ_eq_del_add_delBar
    (J.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero hJ)
    (J.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero hJ) φ

/-- If the Nijenhuis tensor vanishes, `∂bar ∂bar φ = 0` for every smooth form `φ`. -/
theorem delBar_delBar_eq_zero_of_nijenhuis_eq_zero (hJ : J.nijenhuis = 0)
    (φ : SmoothForm I M F k) : J.delBar (J.delBar φ) = 0 :=
  delBar_delBar_eq_zero_of_mextDerivₗ_eq_del_add_delBar
    (J.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero hJ)
    (J.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero hJ) φ

/-- If the Nijenhuis tensor vanishes, `∂ ∂bar φ + ∂bar ∂φ = 0` for every smooth form `φ`. -/
theorem del_delBar_add_delBar_del_of_nijenhuis_eq_zero (hJ : J.nijenhuis = 0)
    (φ : SmoothForm I M F k) : J.del (J.delBar φ) + J.delBar (J.del φ) = 0 :=
  del_delBar_add_delBar_del_of_mextDerivₗ_eq_del_add_delBar
    (J.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero hJ)
    (J.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero hJ) φ

end SmoothAlmostComplexStructure

end TauCeti
