/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates

/-!
# The coordinates of an alternating form in an orthonormal frame

Let `(eᵢ)` be an orthonormal basis of a finite-dimensional real inner product space `V`, indexed by
a finite linearly ordered type `ι`. A `k`-form `α : V [⋀^Fin k]→L[ℝ] ℝ` is determined by its values
`α(e_{i₁}, …, e_{iₖ})` on the increasing frames `i₁ < ⋯ < iₖ`, which are its coefficients in the
basis `e^{i₁} ∧ ⋯ ∧ e^{iₖ}` of the dual coframe. Collecting them into one function on all index
sets, with value zero on the index sets of cardinality other than `k`, gives the **coordinates**
`OrthonormalBasis.alternatingFormCoeffs b k α : Finset ι → ℝ` of `α`. They are the coordinates, in
the exterior basis `b.toBasis.ExteriorAlgebra` of `⋀ V`, of the element of `⋀ᵏ V` representing `α`
through `TauCeti.alternatingFormEquiv`.

In these coordinates the operators on forms become the coordinate operators of
`TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates`, which only move coefficients between index
sets:

* exterior multiplication `ε_{eᵢ} = TauCeti.wedgeCovector (b i)` by the covector `eⁱ` becomes the
  coordinate creation operator `εᵢ` (`OrthonormalBasis.alternatingFormCoeffs_wedgeCovector`);
* the interior product `ι_{eᵢ} α = α.curryLeft (b i)` becomes the coordinate contraction operator
  `ιᵢ` (`OrthonormalBasis.alternatingFormCoeffs_curryLeft`);
* the pointwise inner product of forms `TauCeti.alternatingFormInner` becomes the standard pairing
  `∑ s, φ s * ψ s` of coordinate vectors (`OrthonormalBasis.sum_alternatingFormCoeffs_mul`).

So the coordinates are an isometric embedding of `k`-forms into `Finset ι → ℝ`, vanishing off the
index sets of cardinality `k`, that intertwines the exterior algebra operations on forms with their
coordinate versions. In particular the coordinate contraction operators kill the coordinates of
`0`-forms (`OrthonormalBasis.exteriorContraction_alternatingFormCoeffs_zero`). This is how
statements about differential forms written in coordinates, as functions with values in
`Finset ι → ℝ`, are read on the forms themselves.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §2.2 and §6.1.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace OrthonormalBasis

open TauCeti

/-- **The coordinates of a `k`-form in an orthonormal frame**: the coordinates, in the exterior
basis of `⋀ V` built from `b`, of the element of `⋀ᵏ V` representing the form. The coordinate at
an index set `s = {i₁ < ⋯ < iₖ}` is `α(e_{i₁}, …, e_{iₖ})`
(`OrthonormalBasis.alternatingFormCoeffs_apply`), and the coordinates at index sets of another
cardinality vanish (`OrthonormalBasis.alternatingFormCoeffs_apply_of_card_ne`). -/
def alternatingFormCoeffs (b : OrthonormalBasis ι ℝ V) (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] Finset ι → ℝ :=
  b.toBasis.ExteriorAlgebra.equivFun.toLinearMap ∘ₗ (⋀[ℝ]^k V).subtype ∘ₗ
    (alternatingFormEquiv V k).symm.toLinearMap

variable (b : OrthonormalBasis ι ℝ V)

/-- Unfolding `OrthonormalBasis.alternatingFormCoeffs`: the exterior-basis coordinates of the
element of `⋀ᵏ V` representing the form. -/
theorem alternatingFormCoeffs_def {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    b.alternatingFormCoeffs k α =
      b.toBasis.ExteriorAlgebra.equivFun
        ((alternatingFormEquiv V k).symm α : ExteriorAlgebra ℝ V) :=
  (rfl)

/-- The coordinates of the form of an element `x` of `⋀ᵏ V` are the exterior-basis coordinates of
`x`. -/
@[simp]
theorem alternatingFormCoeffs_alternatingFormEquiv {k : ℕ} (x : ⋀[ℝ]^k V) :
    b.alternatingFormCoeffs k (alternatingFormEquiv V k x) =
      b.toBasis.ExteriorAlgebra.equivFun (x : ExteriorAlgebra ℝ V) := by
  rw [alternatingFormCoeffs_def, LinearEquiv.symm_apply_apply]

/-- **The coordinates of a `k`-form at an index set `s = {i₁ < ⋯ < iₖ}` of cardinality `k`** are
its value `α(e_{i₁}, …, e_{iₖ})` on the increasing frame of `s`. -/
@[simp]
theorem alternatingFormCoeffs_apply {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ)
    (s : Set.powersetCard ι k) :
    b.alternatingFormCoeffs k α s = α (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
  rw [alternatingFormCoeffs_def, Basis.equivFun_apply, b.toBasis.exteriorAlgebra_repr_coe,
    ← OrthonormalBasis.toBasis_exteriorPower, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, b.exteriorPower_apply, real_inner_comm,
    inner_alternatingFormEquiv_symm_ιMulti]

/-- The coordinates of a `k`-form vanish at the index sets whose cardinality is not `k`. -/
theorem alternatingFormCoeffs_apply_of_card_ne {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ)
    {s : Finset ι} (hs : s.card ≠ k) : b.alternatingFormCoeffs k α s = 0 := by
  rw [alternatingFormCoeffs_def, Basis.equivFun_apply,
    b.toBasis.exteriorAlgebra_repr_coe_of_card_ne _ hs]

/-- A form is determined by its coordinates. -/
theorem alternatingFormCoeffs_injective (k : ℕ) :
    Function.Injective (b.alternatingFormCoeffs k) := by
  intro α β h
  rw [alternatingFormCoeffs_def, alternatingFormCoeffs_def] at h
  exact (alternatingFormEquiv V k).symm.injective
    (Subtype.ext (b.toBasis.ExteriorAlgebra.equivFun.injective h))

/-- Two forms are equal exactly when their coordinates are. -/
@[simp]
theorem alternatingFormCoeffs_inj {k : ℕ} {α β : V [⋀^Fin k]→L[ℝ] ℝ} :
    b.alternatingFormCoeffs k α = b.alternatingFormCoeffs k β ↔ α = β :=
  (b.alternatingFormCoeffs_injective k).eq_iff

/-- For an index set `s = {i₁ < ⋯ < iₖ}` of cardinality `k`, there is a `k`-form with the
coordinates `Pi.single s 1`, namely the wedge `e^{i₁} ∧ ⋯ ∧ e^{iₖ}` of the dual coframe. -/
theorem exists_alternatingFormCoeffs_eq_single {k : ℕ} {s : Finset ι} (hs : s.card = k) :
    ∃ α : V [⋀^Fin k]→L[ℝ] ℝ, b.alternatingFormCoeffs k α = Pi.single s 1 := by
  subst hs
  refine ⟨alternatingFormEquiv V s.card
    ⟨b.toBasis.ExteriorAlgebra s, ExteriorAlgebra.basis_mem_exteriorPower _ s⟩, ?_⟩
  rw [alternatingFormCoeffs_alternatingFormEquiv]
  funext s'
  simp only [Basis.equivFun_self, Pi.single_apply, eq_comm]

/-- The form with coordinates `Pi.single s 1`, the wedge of the dual coframe over `s`, does not
vanish on `k` vectors no nontrivial combination of which has vanishing coordinates in `s`. -/
theorem apply_ne_zero_of_alternatingFormCoeffs_eq_single {k : ℕ} {s : Finset ι}
    {η : V [⋀^Fin k]→L[ℝ] ℝ} (hη : b.alternatingFormCoeffs k η = Pi.single s 1) {v : Fin k → V}
    (hv : ∀ c : Fin k → ℝ, (∀ i ∈ s, ⟪b i, ∑ j, c j • v j⟫ = 0) → c = 0) : η v ≠ 0 := by
  have hs : s.card = k := by
    by_contra h
    simpa [hη] using b.alternatingFormCoeffs_apply_of_card_ne η h
  let S : Set.powersetCard ι k := ⟨s, hs⟩
  let u : Fin k → V := b ∘ Set.powersetCard.ofFinEmbEquiv.symm S
  -- The form is the determinant of the coordinates in `s`.
  have hη' : η = alternatingFormEquiv V k (ιMulti ℝ k u) := by
    have hu : (ιMulti ℝ k u : ExteriorAlgebra ℝ V) = b.toBasis.ExteriorAlgebra S := by
      rw [ExteriorAlgebra.basis_eq_coe_basis, basis_apply, ιMulti_family,
        OrthonormalBasis.coe_toBasis]
    refine b.alternatingFormCoeffs_injective k ?_
    rw [hη, alternatingFormCoeffs_alternatingFormEquiv, hu]
    funext s'
    simp only [Basis.equivFun_self, Pi.single_apply, eq_comm, S]
  rw [hη', alternatingFormEquiv_ιMulti_apply, ne_eq, ← Matrix.exists_vecMul_eq_zero_iff]
  rintro ⟨c, hc, h0⟩
  refine hc (hv c fun i hi ↦ ?_)
  obtain ⟨j, hj⟩ : i ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm S) := by
    rwa [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
  simpa [Matrix.vecMul, dotProduct, inner_sum, inner_smul_right, u, ← hj] using congrFun h0 j

/-- **Exterior multiplication in coordinates**: the coordinates of `eⁱ ∧ α` are the coordinate
creation operator `εᵢ` applied to the coordinates of `α`. -/
@[simp]
theorem alternatingFormCoeffs_wedgeCovector (i : ι) {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    b.alternatingFormCoeffs (k + 1) (wedgeCovector (b i) k α) =
      b.toBasis.exteriorCreation i (b.alternatingFormCoeffs k α) := by
  rw [alternatingFormCoeffs_def, alternatingFormCoeffs_def, Basis.exteriorCreation_equivFun,
    wedgeCovector_apply, LinearEquiv.symm_apply_apply, ExteriorAlgebra.coe_wedgeLeft_apply,
    OrthonormalBasis.coe_toBasis]

/-- **The interior product in coordinates**: the coordinates of `ι_{eᵢ} α` are the coordinate
contraction operator `ιᵢ` applied to the coordinates of `α`. -/
@[simp]
theorem alternatingFormCoeffs_curryLeft (i : ι) {k : ℕ} (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    b.alternatingFormCoeffs k (α.curryLeft (b i)) =
      b.toBasis.exteriorContraction i (b.alternatingFormCoeffs (k + 1) α) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv V (k + 1)).surjective α
  rw [← ContinuousAlternatingMap.curryLeftFlipL_apply_apply, curryLeftFlipL_alternatingFormEquiv,
    alternatingFormCoeffs_alternatingFormEquiv, alternatingFormCoeffs_alternatingFormEquiv,
    Basis.exteriorContraction_equivFun, coe_koszulDifferential_apply, b.toBasis_coord_real i]

/-- **Contraction kills `0`-forms in coordinates**: the coordinate contraction operator `ιᵢ`
vanishes on the coordinates of a `0`-form, which are supported on the empty index set. -/
@[simp]
theorem exteriorContraction_alternatingFormCoeffs_zero (i : ι) (α : V [⋀^Fin 0]→L[ℝ] ℝ) :
    b.toBasis.exteriorContraction i (b.alternatingFormCoeffs 0 α) = 0 := by
  classical
  funext s
  rw [Basis.exteriorContraction_apply, Pi.zero_apply,
    b.alternatingFormCoeffs_apply_of_card_ne α (Finset.insert_nonempty i s).card_ne_zero,
    smul_zero, ite_self]

/-- **The inner product of forms in coordinates**: the pointwise inner product
`TauCeti.alternatingFormInner` of two `k`-forms is the standard pairing of their coordinates. -/
theorem sum_alternatingFormCoeffs_mul {k : ℕ} (α β : V [⋀^Fin k]→L[ℝ] ℝ) :
    ∑ s, b.alternatingFormCoeffs k α s * b.alternatingFormCoeffs k β s =
      alternatingFormInner V k α β := by
  classical
  rw [alternatingFormInner_eq_sum b, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : Finset ι ↦ s.card = k)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun s : Finset ι ↦ ¬s.card = k) fun s hs ↦ by
    rw [b.alternatingFormCoeffs_apply_of_card_ne α (Finset.mem_filter.mp hs).2, zero_mul],
    add_zero]
  rw [Finset.sum_subtype (p := (· ∈ Set.powersetCard ι k)) _ fun s ↦ by
    simp [Set.powersetCard.mem_iff]]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [b.alternatingFormCoeffs_apply, b.alternatingFormCoeffs_apply]

/-- The squared norm of a form for the pointwise inner product `TauCeti.alternatingFormInner` is
the sum of the squares of its coordinates. -/
theorem sum_alternatingFormCoeffs_sq {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    ∑ s, b.alternatingFormCoeffs k α s ^ 2 = alternatingFormInner V k α α := by
  simp only [sq, sum_alternatingFormCoeffs_mul]

end OrthonormalBasis

namespace TauCeti

open Set

/-- A coordinate wedge containing `dxⁱ` vanishes on tuples tangent to the hyperplane
where the `i`-th coordinate is constant. -/
theorem alternatingFormEquiv_ιMulti_basisFun_apply_eq_zero_of_mem {k : ℕ} {I : powersetCard ι k}
    {i : ι} (hi : i ∈ I.val) {v : Fin k → EuclideanSpace ℝ ι} (hv : ∀ j, v j i = 0) :
    alternatingFormEquiv (EuclideanSpace ℝ ι) k
      (ιMulti ℝ k (EuclideanSpace.basisFun ι ℝ ∘ powersetCard.ofFinEmbEquiv.symm I)) v = 0 := by
  obtain ⟨a, ha⟩ := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I i).mpr hi
  apply alternatingFormEquiv_ιMulti_apply_eq_zero_of_forall_inner_eq_zero_left _ _ (j := a)
  intro j
  simp only [Function.comp_apply, ha, EuclideanSpace.basisFun_inner, hv]

end TauCeti
