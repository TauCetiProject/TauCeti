/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.FixingSubgroup
public import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.Orbit
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.TotallyIsotropic
public import TauCeti.LinearAlgebra.Span.Flag
import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Orthogonal Bessel data

Let `Q` be a quadratic form on `V` over a ring in which `2` is invertible, and write
`B = QuadraticMap.associated Q` for the symmetric bilinear form with `B v v = Q v` (so that
`polar Q = 2 B`). An *orthogonal Bessel datum of index `ℓ`* consists of

* vectors `e₁, …, e_ℓ` spanning the isotropic flag `⟨e₁⟩ ⊂ ⟨e₁, e₂⟩ ⊂ ⋯ ⊂ ⟨e₁, …, e_ℓ⟩`,
* dual isotropic vectors `e₋₁, …, e₋ℓ`, with `B eᵢ eⱼ = B e₋ᵢ e₋ⱼ = 0` and `B eᵢ e₋ⱼ = δᵢⱼ`,
* an anisotropic vector `w` of the middle space `V_ℓ = ⟨e₋ℓ, …, e₋₁, e₁, …, e_ℓ⟩^⊥`.

These are the data from which Bessel coefficients of automorphic forms on `SO(V)` are built: the
unipotent radical of the stabilizer of the flag carries a character read off from the adjacent
flag coordinates and the pairing with `w`, and the Bessel subgroup is the special orthogonal group
of the orthogonal complement of `w` in `V_ℓ`. The normalization `B eᵢ e₋ⱼ = δᵢⱼ` is that of
the Gram matrix of Jiang–Zhang.

## Main definitions

* `TauCeti.OrthogonalBesselDatum Q ℓ`: an orthogonal Bessel datum of index `ℓ` for `Q`.
* `TauCeti.OrthogonalBesselDatum.middleSpace`: the middle space `V_ℓ`.
* `TauCeti.OrthogonalBesselDatum.besselSpace`: the Bessel space `V_ℓ ∩ w^⊥`, on which the Bessel
  subgroup acts.
* `TauCeti.OrthogonalBesselDatum.besselSubgroup`: the Bessel subgroup, the special orthogonal
  transformations fixing every `eᵢ`, every `e₋ᵢ` and `w`.
* `TauCeti.OrthogonalBesselDatum.map`: transport along an isometry.
* `TauCeti.OrthogonalBesselDatum.baseChange`: extension of scalars.

## Main results

* `TauCeti.OrthogonalBesselDatum.linearIndependent`: the vectors `eᵢ`, `e₋ᵢ` and `w` are linearly
  independent.
* `TauCeti.OrthogonalBesselDatum.isCompl_span_middleSpace`: `V` is the direct sum of the span of
  the `e±ᵢ` and the middle space `V_ℓ`.
* `TauCeti.OrthogonalBesselDatum.nondegenerate_restrict_middleSpace`: in a regular quadratic
  space, the middle space `V_ℓ` is regular.
* `TauCeti.OrthogonalBesselDatum.finrank_spanFlag`,
  `TauCeti.OrthogonalBesselDatum.finrank_middleSpace`: the subspaces `spanFlag R D.e j` of the
  isotropic flag have the expected dimensions, and `V_ℓ` has codimension `2ℓ`.
* `TauCeti.OrthogonalBesselDatum.nonempty_iff`: over a field of characteristic not two, a regular
  quadratic space of dimension `d` and Witt index `r` carries a Bessel datum of index `ℓ` exactly
  when `ℓ ≤ r` and `2ℓ + 1 ≤ d`.
* `TauCeti.OrthogonalBesselDatum.isCompl_span_besselSpace`,
  `TauCeti.OrthogonalBesselDatum.finrank_besselSpace`: `V` is the direct sum of the span of the
  `e±ᵢ` and `w` and the Bessel space when `Q w` is a unit. Over an integral domain, the
  Bessel space has codimension `2ℓ + 1` whenever the ambient module has finite rank.
* `OrthogonalBesselDatum.formClass_eq_nsmul_hyperbolicClass_add_formClass_restrict_middleSpace`,
  `TauCeti.OrthogonalBesselDatum.formClass_restrict_middleSpace`: the isometry classes split as
  `V ≅ ℓ ℍ ⊥ V_ℓ` and `V_ℓ ≅ ⟨Q w⟩ ⊥ (V_ℓ ∩ w^⊥)`.
* `TauCeti.OrthogonalBesselDatum.add_wittIndex_formClass_restrict_besselSpace_eq_iff`,
  `TauCeti.OrthogonalBesselDatum.add_wittIndex_formClass_restrict_besselSpace_add_one_eq_iff`:
  in a regular space of Witt index `r`, the Witt index `b` of the Bessel space satisfies
  `ℓ + b = r` when the anisotropic part of `V` represents `Q w`, and `ℓ + b + 1 = r` otherwise.
* `TauCeti.OrthogonalBesselDatum.exists_specialOrthogonal_apply_w_eq`: when `2ℓ + 2 ≤ d`, any
  vector of the middle space with the same value as `w` is the image of `w` under a special
  orthogonal transformation fixing every `eᵢ` and `e₋ᵢ`.
* `TauCeti.OrthogonalBesselDatum.exists_specialOrthogonal_apply_w_eq_add_smul`: the normal form
  of the anisotropic vector. If the middle space contains a hyperbolic pair `x, y`, with
  `B x y = 1`, then such a transformation carries `w` to `y_κ = x + (κ / 2) y`, where `κ = Q w`.
* `TauCeti.OrthogonalBesselDatum.besselSubgroupEquiv`: when `Q w` is a unit and the Bessel space
  is free of finite rank, extension by the identity identifies the special orthogonal group of the
  Bessel space with the Bessel subgroup.

## References

* D. Jiang, L. Zhang, *Arthur parameters and cuspidal automorphic modules of classical groups*,
  Ann. of Math. 191 (2020), §2.1 (the basis (2.1) and Gram matrix (2.2)) and §2.4 (the normal
  form is Lemma 2.4; the Bessel subgroup (2.13)–(2.14) and its Witt index, Proposition 2.5).
* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter I, §4.
-/

public section

open Module QuadraticMap

open scoped TensorProduct

namespace TauCeti

universe u v w

/-- An *orthogonal Bessel datum of index `ℓ`* for a quadratic form `Q`. Writing
`B = QuadraticMap.associated Q`, it consists of vectors `e₁, …, e_ℓ` (the field `e`) and
`e₋₁, …, e₋ℓ` (the field `f`) with `B eᵢ eₖ = B e₋ᵢ e₋ₖ = 0` and `B eᵢ e₋ₖ = δᵢₖ`, and a vector
`w` orthogonal to all of them with `Q w ≠ 0`. The isotropic flag of the datum is
`⟨e₁⟩ ⊂ ⋯ ⊂ ⟨e₁, …, e_ℓ⟩`, whose `j`-th subspace is `TauCeti.spanFlag R D.e j`, and `w` is an
anisotropic vector of its middle space. -/
@[ext]
structure OrthogonalBesselDatum {R : Type u} {M : Type v} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] (Q : QuadraticForm R M) (ℓ : ℕ) where
  /-- The vectors `e₁, …, e_ℓ` spanning the isotropic flag. -/
  e : Fin ℓ → M
  /-- The dual isotropic vectors `e₋₁, …, e₋ℓ`. -/
  f : Fin ℓ → M
  /-- The anisotropic vector of the middle space. -/
  w : M
  associated_e_e : ∀ i k, associated Q (e i) (e k) = 0
  associated_f_f : ∀ i k, associated Q (f i) (f k) = 0
  associated_e_f : ∀ i k, associated Q (e i) (f k) = if i = k then 1 else 0
  associated_e_w : ∀ i, associated Q (e i) w = 0
  associated_f_w : ∀ i, associated Q (f i) w = 0
  apply_w_ne_zero : Q w ≠ 0

namespace OrthogonalBesselDatum

section CommRing

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {Q : QuadraticForm R M} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)

attribute [simp] associated_e_e associated_f_f associated_e_f associated_e_w associated_f_w

@[simp]
theorem associated_f_e (i k : Fin ℓ) :
    associated Q (D.f i) (D.e k) = if i = k then 1 else 0 := by
  rw [associated_isSymm, D.associated_e_f]
  exact if_congr eq_comm rfl rfl

@[simp]
theorem associated_w_e (i : Fin ℓ) : associated Q D.w (D.e i) = 0 := by
  rw [associated_isSymm, D.associated_e_w]

@[simp]
theorem associated_w_f (i : Fin ℓ) : associated Q D.w (D.f i) = 0 := by
  rw [associated_isSymm, D.associated_f_w]

@[simp]
theorem apply_e (i : Fin ℓ) : Q (D.e i) = 0 := by
  rw [← associated_eq_self_apply R, D.associated_e_e]

@[simp]
theorem apply_f (i : Fin ℓ) : Q (D.f i) = 0 := by
  rw [← associated_eq_self_apply R, D.associated_f_f]

theorem w_ne_zero : D.w ≠ 0 := fun h ↦ D.apply_w_ne_zero (by rw [h, map_zero])

/-! ### The flag and the middle space -/

/-- Every subspace `⟨e₁, …, e_j⟩` of the isotropic flag of a Bessel datum is totally isotropic. -/
theorem isTotallyIsotropic_spanFlag (j : ℕ) : Q.IsTotallyIsotropic (spanFlag R D.e j) := by
  -- Every vector of the flag is `associated Q`-orthogonal to every vector of the flag.
  have hle : spanFlag R D.e j ≤
      LinearMap.BilinForm.orthogonal (associated Q) (spanFlag R D.e j) := by
    refine spanFlag_le_iff.2 fun i _ ↦ ?_
    rw [spanFlag_def, LinearMap.BilinForm.orthogonal,
      Submodule.mem_orthogonalBilin_span]
    rintro _ ⟨k, -, rfl⟩
    exact D.associated_e_e k i
  rw [isTotallyIsotropic_iff]
  intro x hx
  rw [← associated_eq_self_apply R]
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (hle hx)) x hx

/-- The middle space `V_ℓ` of a Bessel datum: the orthogonal complement of the span of the
vectors `e₋ℓ, …, e₋₁, e₁, …, e_ℓ`. -/
def middleSpace : Submodule R M :=
  LinearMap.BilinForm.orthogonal (associated Q) (Submodule.span R (Set.range D.e ∪ Set.range D.f))

@[simp]
theorem mem_middleSpace_iff {x : M} :
    x ∈ D.middleSpace ↔ (∀ i, associated Q (D.e i) x = 0) ∧ ∀ i, associated Q (D.f i) x = 0 := by
  simp only [middleSpace, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
    Set.forall_mem_union, Set.forall_mem_range]

theorem w_mem_middleSpace : D.w ∈ D.middleSpace :=
  D.mem_middleSpace_iff.mpr ⟨D.associated_e_w, D.associated_f_w⟩

/-- The coordinates `v ↦ (B e₋ₖ v, B eₖ v)` dual to the vectors `eₖ` and `e₋ₖ`. -/
private def coords : M →ₗ[R] Fin ℓ ⊕ Fin ℓ → R :=
  LinearMap.pi (Sum.elim (fun k ↦ associated Q (D.f k)) fun k ↦ associated Q (D.e k))

/-- Pairing with `e₋ₖ` and `eₖ` sends the vectors `eᵢ`, `e₋ᵢ` to the standard basis vectors. -/
private theorem linearIndependent_coords_comp :
    LinearIndependent R (D.coords ∘ Sum.elim D.e D.f) := by
  classical
  convert Pi.linearIndependent_single_one (Fin ℓ ⊕ Fin ℓ) R using 1
  funext i k
  rcases i with i | i <;> rcases k with k | k <;> simp [coords, Pi.single_apply, eq_comm]

/-- The vectors `eᵢ` and `e₋ᵢ` of a Bessel datum are linearly independent. -/
theorem linearIndependent_e_f : LinearIndependent R (Sum.elim D.e D.f) :=
  D.linearIndependent_coords_comp.of_comp

theorem linearIndependent_e : LinearIndependent R D.e :=
  D.linearIndependent_e_f.comp _ Sum.inl_injective

theorem linearIndependent_f : LinearIndependent R D.f :=
  D.linearIndependent_e_f.comp _ Sum.inr_injective

/-- The vectors `e₋ℓ, …, e₋₁, e₁, …, e_ℓ` of a Bessel datum span a space of dimension `2ℓ`. -/
theorem finrank_span_e_f [Nontrivial R] :
    finrank R (Submodule.span R (Set.range D.e ∪ Set.range D.f)) = 2 * ℓ := by
  rw [← Set.Sum.elim_range, finrank_span_eq_card D.linearIndependent_e_f]
  simp [two_mul]

/-- The span of the vectors `e₋ℓ, …, e₋₁, e₁, …, e_ℓ` of a Bessel datum and its middle space are
complementary: `V = ⟨e₋ℓ, …, e_ℓ⟩ ⊕ V_ℓ`. -/
theorem isCompl_span_middleSpace :
    IsCompl (Submodule.span R (Set.range D.e ∪ Set.range D.f)) D.middleSpace := by
  classical
  -- The pairings with `e₋ₖ` and `eₖ` form a family of forms biorthogonal to the `eᵢ`, `e₋ᵢ`.
  have h := Submodule.isCompl_span_range_iInf_ker_of_apply_eq_ite (v := Sum.elim D.e D.f)
    (f := Sum.elim (fun k ↦ associated Q (D.f k)) fun k ↦ associated Q (D.e k))
    (by rintro (i | i) (k | k) <;> simp [eq_comm])
  rw [Set.Sum.elim_range] at h
  convert h using 1
  ext x
  simp [Submodule.mem_iInf, Sum.forall, and_comm]

/-- The middle space of a Bessel datum in a regular quadratic space is regular. -/
theorem nondegenerate_restrict_middleSpace (hQ : Q.Nondegenerate) :
    (Q.restrict D.middleSpace).Nondegenerate := by
  rw [← nondegenerate_associated_iff] at hQ ⊢
  -- `associated (Q.restrict W)` is definitionally `(associated Q).restrict W`.
  exact LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_sup_eq_top
    (QuadraticForm.associated_isSymm R Q).isRefl hQ.2 D.isCompl_span_middleSpace.sup_eq_top

/-- The middle space is also the orthogonal complement of the `e±ᵢ` for the polar form
`polar Q = 2 B`, since `2` is invertible. -/
theorem middleSpace_eq_orthogonal_polarBilin :
    D.middleSpace = LinearMap.BilinForm.orthogonal Q.polarBilin
      (Submodule.span R (Set.range D.e ∪ Set.range D.f)) := by
  rw [middleSpace, orthogonal_associated_eq_orthogonal_polarBilin]

/-- The *Bessel space* `V_ℓ ∩ w^⊥` of a Bessel datum: the orthogonal complement of the vectors
`e₋ℓ, …, e₋₁, e₁, …, e_ℓ` and `w`. When `Q w` is a unit and it is free of finite rank, its
special orthogonal group is the Bessel subgroup of the datum (`besselSubgroupEquiv`). -/
def besselSpace : Submodule R M :=
  LinearMap.BilinForm.orthogonal (associated Q)
    (Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w}))

/-- A vector lies in the Bessel space exactly when it lies in the middle space and is orthogonal
to `w`. -/
@[simp]
theorem mem_besselSpace_iff {x : M} :
    x ∈ D.besselSpace ↔ x ∈ D.middleSpace ∧ associated Q D.w x = 0 := by
  simp only [besselSpace, LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
    Set.forall_mem_union, Set.forall_mem_range, Set.mem_singleton_iff, forall_eq,
    mem_middleSpace_iff]

/-- The Bessel space lies in the middle space. -/
theorem besselSpace_le_middleSpace : D.besselSpace ≤ D.middleSpace :=
  fun _ hx ↦ (D.mem_besselSpace_iff.mp hx).1

/-- The Bessel space is also the orthogonal complement of the `e±ᵢ` and `w` for the polar form
`polar Q = 2 B`, since `2` is invertible. -/
theorem besselSpace_eq_orthogonal_polarBilin :
    D.besselSpace = LinearMap.BilinForm.orthogonal Q.polarBilin
      (Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w})) := by
  rw [besselSpace, orthogonal_associated_eq_orthogonal_polarBilin]

/-- The span of the vectors `e₋ℓ, …, e₋₁, e₁, …, e_ℓ` and `w` of a Bessel datum and its Bessel
space are complementary when `Q w` is a unit. -/
theorem isCompl_span_besselSpace (hw : IsUnit (Q D.w)) :
    IsCompl (Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w})) D.besselSpace := by
  classical
  obtain ⟨a, ha⟩ := hw
  -- Pairing with `e₋ₖ`, with `eₖ` and with `(Q w)⁻¹ • w` gives forms biorthogonal
  -- to `eᵢ`, `e₋ᵢ` and `w`.
  have h := Submodule.isCompl_span_range_iInf_ker_of_apply_eq_ite
    (v := Sum.elim (Sum.elim D.e D.f) fun _ : Unit ↦ D.w)
    (f := Sum.elim (Sum.elim (fun k ↦ associated Q (D.f k)) fun k ↦ associated Q (D.e k))
      fun _ ↦ (↑a⁻¹ : R) • associated Q D.w)
    (by
      rintro ((i | i) | -) ((k | k) | -) <;>
        simp [eq_comm, associated_isSymm R Q D.w, associated_eq_self_apply, ← ha])
  rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.range_const] at h
  convert h using 1
  ext x
  simp [Submodule.mem_iInf, Sum.forall, and_comm]

/-- The vectors `eᵢ`, `e₋ᵢ` and `w` of a Bessel datum are linearly independent when `Q w` is a
non-zero-divisor. -/
theorem linearIndependent_of_isRegular (hw : IsRegular (Q D.w)) :
    LinearIndependent R (Sum.elim (Sum.elim D.e D.f) fun _ : Unit ↦ D.w) := by
  -- Pairing with `w` detects multiples of `w`, and `w` lies in the middle space, which meets the
  -- span of the `e±ᵢ` trivially.
  refine D.linearIndependent_e_f.sum_type ?_ ?_
  · refine Fintype.linearIndependent_iff.mpr fun g hg _ ↦ ?_
    have h := congrArg (associated Q D.w) hg
    simp only [Finset.univ_unique, Finset.sum_singleton, map_smul, smul_eq_mul, map_zero,
      associated_eq_self_apply] at h
    simpa using hw.right.mul_right_eq_zero_iff.mp h
  rw [Set.Sum.elim_range]
  refine D.isCompl_span_middleSpace.disjoint.mono_right (Submodule.span_le.mpr ?_)
  rintro _ ⟨_, rfl⟩
  exact D.w_mem_middleSpace

/-- The Bessel space in a regular quadratic space is regular when `Q w` is a non-zero-divisor. -/
theorem nondegenerate_restrict_besselSpace (hQ : Q.Nondegenerate) (hw : IsRegular (Q D.w)) :
    (Q.restrict D.besselSpace).Nondegenerate := by
  rw [← nondegenerate_associated_iff] at hQ ⊢
  -- `associated (Q.restrict W)` is definitionally `(associated Q).restrict W`.
  refine LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal _
    (QuadraticForm.associated_isSymm R Q).isRefl (Submodule.disjoint_def.mpr fun x hx hxo ↦ ?_)
  obtain ⟨hxm, hxw⟩ := D.mem_besselSpace_iff.mp hx
  obtain ⟨hxe, hxf⟩ := D.mem_middleSpace_iff.mp hxm
  refine hQ.2 x fun v ↦ hw.left.mul_left_eq_zero_iff.mp ?_
  -- Removing from `Q w • v` its components along the `e±ᵢ` and `w` lands in the Bessel space.
  have hy : Q D.w • v - ∑ k, (Q D.w * associated Q (D.f k) v) • D.e k -
      ∑ k, (Q D.w * associated Q (D.e k) v) • D.f k - associated Q D.w v • D.w ∈
        D.besselSpace := by
    simp [mem_besselSpace_iff, Finset.sum_ite_eq, associated_eq_self_apply, mul_comm]
  have h := LinearMap.BilinForm.mem_orthogonal_iff.mp hxo _ hy
  simpa [hxe, hxf, hxw] using h

/-- The Bessel space of a Bessel datum of index `ℓ` over an integral domain has codimension
`2ℓ + 1` when the ambient module has finite rank. -/
theorem finrank_besselSpace [IsDomain R] (hM : Module.rank R M < Cardinal.aleph0) :
    finrank R D.besselSpace + (2 * ℓ + 1) = finrank R M := by
  -- The Bessel space is the kernel of the pairing with the `e∓ₖ` and `w`, whose range has rank
  -- `2ℓ + 1` since it contains the vectors `B(e∓ₖ, e±ᵢ) = δᵢₖ` and `B(w, w) = Q w ≠ 0`.
  let φ : M →ₗ[R] (Fin ℓ ⊕ Fin ℓ) ⊕ Unit → R := LinearMap.pi
    (Sum.elim (Sum.elim (fun k ↦ associated Q (D.f k)) fun k ↦ associated Q (D.e k))
      fun _ ↦ associated Q D.w)
  have hker : LinearMap.ker φ = D.besselSpace := by
    ext x
    simp only [φ, LinearMap.mem_ker, funext_iff, Sum.forall, LinearMap.pi_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, mem_besselSpace_iff, mem_middleSpace_iff]
    exact ⟨fun ⟨⟨hf, he⟩, hw⟩ ↦ ⟨⟨he, hf⟩, hw ()⟩, fun ⟨⟨he, hf⟩, hw⟩ ↦ ⟨⟨hf, he⟩, fun _ ↦ hw⟩⟩
  let v : (Fin ℓ ⊕ Fin ℓ) ⊕ Unit → M := Sum.elim (Sum.elim D.e D.f) fun _ ↦ D.w
  have hφ : (fun i ↦ φ (v i)) = fun i ↦ Pi.single i (Sum.elim (fun _ ↦ 1) (fun _ ↦ Q D.w) i) := by
    funext i k
    rcases i with (i | i) | - <;> rcases k with (k | k) | - <;>
      simp [φ, v, Pi.single_apply, eq_comm, associated_eq_self_apply]
  have hli : LinearIndependent R fun i ↦ (⟨φ (v i), φ.mem_range_self _⟩ : LinearMap.range φ) := by
    refine LinearIndependent.of_comp (LinearMap.range φ).subtype ?_
    -- Composing with the range subtype map definitionally sends each lifted vector to `φ (v i)`.
    change LinearIndependent R fun i ↦ φ (v i)
    rw [hφ]
    exact Pi.linearIndependent_single_of_ne_zero (by rintro (_ | -) <;> simp [D.apply_w_ne_zero])
  have hrange : Module.rank R (LinearMap.range φ) = ↑(2 * ℓ + 1) := by
    refine le_antisymm ((Submodule.rank_le _).trans_eq (by simp [two_mul])) ?_
    simpa [two_mul] using hli.cardinal_lift_le_rank
  have hker_finite := (Submodule.rank_le (LinearMap.ker φ)).trans_lt hM
  have hrange_finite : Module.rank R (LinearMap.range φ) < Cardinal.aleph0 := by
    rw [hrange]
    exact Cardinal.natCast_lt_aleph0
  have h := congrArg Cardinal.toNat φ.lift_rank_range_add_rank_ker
  rw [Cardinal.toNat_add (Cardinal.lift_lt_aleph0.mpr hrange_finite)
    (Cardinal.lift_lt_aleph0.mpr hker_finite)] at h
  simp only [Cardinal.toNat_lift, hrange, Cardinal.toNat_natCast] at h
  rw [← hker, add_comm]
  exact h

/-! ### Transport along isometries -/

/-- An isometry carries a Bessel datum of index `ℓ` to a Bessel datum of index `ℓ`. -/
def map {Q' : QuadraticForm R N} (φ : Q →qᵢ Q') : OrthogonalBesselDatum Q' ℓ where
  e i := φ (D.e i)
  f i := φ (D.f i)
  w := φ D.w
  associated_e_e i k := by rw [φ.associated_apply, D.associated_e_e]
  associated_f_f i k := by rw [φ.associated_apply, D.associated_f_f]
  associated_e_f i k := by rw [φ.associated_apply, D.associated_e_f]
  associated_e_w i := by rw [φ.associated_apply, D.associated_e_w]
  associated_f_w i := by rw [φ.associated_apply, D.associated_f_w]
  apply_w_ne_zero := by rw [φ.map_app]; exact D.apply_w_ne_zero

@[simp]
theorem map_e {Q' : QuadraticForm R N} (φ : Q →qᵢ Q') (i : Fin ℓ) :
    (D.map φ).e i = φ (D.e i) := (rfl)

@[simp]
theorem map_f {Q' : QuadraticForm R N} (φ : Q →qᵢ Q') (i : Fin ℓ) :
    (D.map φ).f i = φ (D.f i) := (rfl)

@[simp]
theorem map_w {Q' : QuadraticForm R N} (φ : Q →qᵢ Q') : (D.map φ).w = φ D.w := (rfl)

@[simp]
theorem map_id : D.map (Isometry.id Q) = D := (rfl)

theorem map_comp {P : Type*} [AddCommGroup P] [Module R P] {Q' : QuadraticForm R N}
    {Q'' : QuadraticForm R P} (ψ : Q' →qᵢ Q'') (φ : Q →qᵢ Q') :
    D.map (ψ.comp φ) = (D.map φ).map ψ := (rfl)

/-- The isotropic flag of the transported datum is the image of the flag. -/
theorem spanFlag_map_e {Q' : QuadraticForm R N} (φ : Q →qᵢ Q') (j : ℕ) :
    spanFlag R (D.map φ).e j = (spanFlag R D.e j).map φ.toLinearMap := by
  rw [map_spanFlag]
  exact congrArg (spanFlag R · j) (funext (D.map_e φ))

/-- Transporting a Bessel datum along an isometric equivalence `φ` carries its Bessel space onto
the Bessel space of the transported datum. -/
theorem besselSpace_map_isometryEquiv {Q' : QuadraticForm R N} (φ : Q.IsometryEquiv Q') :
    (D.map φ.toIsometry).besselSpace = D.besselSpace.map φ.toLinearEquiv.toLinearMap := by
  rw [besselSpace_eq_orthogonal_polarBilin, besselSpace_eq_orthogonal_polarBilin,
    φ.map_orthogonal_polarBilin, Submodule.map_span, Set.image_union, Set.image_union,
    ← Set.range_comp, ← Set.range_comp, Set.image_singleton]
  have he : (D.map φ.toIsometry).e = φ.toLinearEquiv.toLinearMap ∘ D.e :=
    funext fun k ↦ by simp
  have hf : (D.map φ.toIsometry).f = φ.toLinearEquiv.toLinearMap ∘ D.f :=
    funext fun k ↦ by simp
  simp only [he, hf, map_w, LinearEquiv.coe_toLinearMap, IsometryEquiv.coe_toLinearEquiv,
    IsometryEquiv.toIsometry_apply]

/-! ### Extension of scalars -/

/-- Extending scalars to an algebra `A` in which `Q w` stays nonzero carries a Bessel datum of
index `ℓ` for `Q` to a Bessel datum of index `ℓ` for the base change of `Q`, with vectors
`1 ⊗ₜ eᵢ`, `1 ⊗ₜ e₋ᵢ` and `1 ⊗ₜ w`. The condition on `Q w` holds when `A` is a faithful algebra,
and when `Q w` is a unit and `A` is nontrivial. -/
noncomputable def baseChange (A : Type*) [CommRing A] [Algebra R A] [Invertible (2 : A)]
    (hA : algebraMap R A (Q D.w) ≠ 0) : OrthogonalBesselDatum (Q.baseChange A) ℓ where
  e i := 1 ⊗ₜ D.e i
  f i := 1 ⊗ₜ D.f i
  w := 1 ⊗ₜ D.w
  associated_e_e i k := by simp [QuadraticForm.associated_baseChange]
  associated_f_f i k := by simp [QuadraticForm.associated_baseChange]
  associated_e_f i k := by split_ifs <;> simp [QuadraticForm.associated_baseChange, *]
  associated_e_w i := by simp [QuadraticForm.associated_baseChange]
  associated_f_w i := by simp [QuadraticForm.associated_baseChange]
  apply_w_ne_zero := by
    rwa [QuadraticForm.baseChange_one_tmul]

section BaseChange

variable (A : Type*) [CommRing A] [Algebra R A] [Invertible (2 : A)]
  (hA : algebraMap R A (Q D.w) ≠ 0)

@[simp]
theorem baseChange_e (i : Fin ℓ) : (D.baseChange A hA).e i = 1 ⊗ₜ D.e i := (rfl)

@[simp]
theorem baseChange_f (i : Fin ℓ) : (D.baseChange A hA).f i = 1 ⊗ₜ D.f i := (rfl)

@[simp]
theorem baseChange_w : (D.baseChange A hA).w = 1 ⊗ₜ D.w := (rfl)

/-- The isotropic flag of the base-changed datum is the base change of the flag. -/
theorem spanFlag_baseChange_e (j : ℕ) :
    spanFlag A (D.baseChange A hA).e j = (spanFlag R D.e j).baseChange A := by
  simp only [spanFlag_def, Submodule.baseChange_span, Set.image_image, baseChange_e,
    TensorProduct.mk_apply]

/-- When `Q w` is a unit, the Bessel space of the base-changed datum is the base change of the
Bessel space. -/
theorem besselSpace_baseChange (hw : IsUnit (Q D.w)) :
    (D.baseChange A hA).besselSpace = D.besselSpace.baseChange A := by
  set S := Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w})
  have hS : Submodule.span A (Set.range (D.baseChange A hA).e ∪ Set.range (D.baseChange A hA).f ∪
      {(D.baseChange A hA).w}) = S.baseChange A := by
    have he : (D.baseChange A hA).e = TensorProduct.mk R A M 1 ∘ D.e := funext fun k ↦ by simp
    have hf : (D.baseChange A hA).f = TensorProduct.mk R A M 1 ∘ D.f := funext fun k ↦ by simp
    simp only [S, Submodule.baseChange_span, Set.image_union, Set.image_singleton,
      ← Set.range_comp, he, hf, baseChange_w, TensorProduct.mk_apply]
  -- Both Bessel spaces are complements of `S.baseChange A`, and one contains the other.
  have hc := (D.baseChange A hA).isCompl_span_besselSpace
    (by rw [baseChange_w, QuadraticForm.baseChange_one_tmul]; exact hw.map (algebraMap R A))
  rw [hS] at hc
  have hle : D.besselSpace.baseChange A ≤ (D.baseChange A hA).besselSpace := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, mem_besselSpace_iff, mem_middleSpace_iff] at hx
    simp [mem_besselSpace_iff, mem_middleSpace_iff, QuadraticForm.associated_baseChange,
      hx.1.1, hx.1.2, hx.2]
  refine (eq_of_le_of_inf_le_of_sup_le (z := S.baseChange A) hle ?_ ?_).symm
  · rw [hc.symm.inf_eq_bot]
    exact bot_le
  · rw [hc.symm.sup_eq_top, ((D.isCompl_span_besselSpace hw).baseChange A).symm.sup_eq_top]

end BaseChange

end CommRing

/-! ### Linear independence and dimensions -/

section Field

variable {K : Type u} {V : Type v} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)

/-- The vectors `eᵢ`, `e₋ᵢ` and `w` of a Bessel datum are linearly independent. -/
theorem linearIndependent :
    LinearIndependent K (Sum.elim (Sum.elim D.e D.f) fun _ : Unit ↦ D.w) :=
  D.linearIndependent_of_isRegular (isUnit_iff_ne_zero.mpr D.apply_w_ne_zero).isRegular

/-- The `j`-th subspace `⟨e₁, …, e_j⟩` of the isotropic flag has dimension `j` for `j ≤ ℓ`. -/
theorem finrank_spanFlag {j : ℕ} (hj : j ≤ ℓ) : finrank K (spanFlag K D.e j) = j :=
  D.linearIndependent_e.finrank_spanFlag hj

include D in
/-- The index of a Bessel datum in a regular space is at most the Witt index. -/
theorem le_wittIndex [FiniteDimensional K V] (hQ : Q.Nondegenerate) :
    ℓ ≤ RegularFormClass.wittIndex (formClass Q hQ) :=
  D.finrank_spanFlag le_rfl ▸ (D.isTotallyIsotropic_spanFlag ℓ).finrank_le_wittIndex hQ

include D in
/-- A Bessel datum of index `ℓ` lives in a space of dimension at least `2ℓ + 1`. -/
theorem two_mul_add_one_le_finrank [FiniteDimensional K V] : 2 * ℓ + 1 ≤ finrank K V := by
  simpa [two_mul] using D.linearIndependent.fintype_card_le_finrank

/-- The middle space of a Bessel datum of index `ℓ` has codimension `2ℓ`. -/
theorem finrank_middleSpace [FiniteDimensional K V] :
    finrank K D.middleSpace + 2 * ℓ = finrank K V := by
  rw [← D.finrank_span_e_f, add_comm,
    Submodule.finrank_add_eq_of_isCompl D.isCompl_span_middleSpace]

end Field

/-! ### Existence -/

section Existence

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- Adjoin a hyperbolic pair `(x, y)`, normalized by `associated Q x y = 1`, to a Bessel datum all
of whose vectors are orthogonal to `x` and `y`, as the new first pair `(e₁, e₋₁)`. -/
private def cons {V : Type v} [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {ℓ : ℕ}
    (D : OrthogonalBesselDatum Q ℓ) {x y : V} (hx : Q x = 0) (hy : Q y = 0)
    (hxy : associated Q x y = 1)
    (hD : ∀ v ∈ Set.range D.e ∪ Set.range D.f ∪ {D.w},
      associated Q x v = 0 ∧ associated Q y v = 0) :
    OrthogonalBesselDatum Q (ℓ + 1) := by
  have he i := hD (D.e i) (Or.inl (Or.inl ⟨i, rfl⟩))
  have hf i := hD (D.f i) (Or.inl (Or.inr ⟨i, rfl⟩))
  have hw := hD D.w (Or.inr rfl)
  have hxx : associated Q x x = 0 := by rw [associated_eq_self_apply, hx]
  have hyy : associated Q y y = 0 := by rw [associated_eq_self_apply, hy]
  exact
  { e := Fin.cons x D.e
    f := Fin.cons y D.f
    w := D.w
    associated_e_e := fun i k ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun k ↦ ?_) k <;>
        simp [hxx, (he _).1, associated_isSymm K Q (D.e _) x]
    associated_f_f := fun i k ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun k ↦ ?_) k <;>
        simp [hyy, (hf _).2, associated_isSymm K Q (D.f _) y]
    associated_e_f := fun i k ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun k ↦ ?_) k <;>
        simp [hxy, (hf _).1, (he _).2, associated_isSymm K Q (D.e _) y,
          (Fin.succ_ne_zero _).symm]
    associated_e_w := fun i ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [hw.1]
    associated_f_w := fun i ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [hw.2]
    apply_w_ne_zero := D.apply_w_ne_zero }

/-- The converse direction of `nonempty_iff`, by splitting off hyperbolic planes one at a time. -/
private theorem nonempty_of_le : ∀ (ℓ : ℕ) {V : Type v} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (Q : QuadraticForm K V) (hQ : Q.Nondegenerate),
    ℓ ≤ RegularFormClass.wittIndex (formClass Q hQ) → 2 * ℓ + 1 ≤ finrank K V →
      Nonempty (OrthogonalBesselDatum Q ℓ)
  | 0, V, _, _, _, Q, hQ, _, hd => by
    have : Nontrivial V := (Module.finrank_pos_iff (R := K)).mp (by omega)
    obtain ⟨w, hw⟩ : ∃ w, Q w ≠ 0 := not_forall.mp fun h ↦ hQ.ne_zero (QuadraticMap.ext h)
    exact ⟨⟨Fin.elim0, Fin.elim0, w, nofun, nofun, nofun, nofun, nofun, hw⟩⟩
  | ℓ + 1, V, _, _, _, Q, hQ, hr, hd => by
    have hiso : ¬Q.Anisotropic := by
      rw [← QuadraticForm.anisotropic_formClass Q hQ, ← RegularFormClass.wittIndex_eq_zero_iff]
      omega
    obtain ⟨x, y, -, hx, hy, hxy⟩ := exists_isotropic_pair_of_radical_eq_bot hQ.radical_eq_bot hiso
    set U := LinearMap.BilinForm.orthogonal (polarBilin Q) (Submodule.span K {x, y})
    have hU := hQ.nondegenerate_restrict_orthogonal_span_pair hx hy hxy
    have hindex : RegularFormClass.wittIndex (formClass Q hQ) =
        RegularFormClass.wittIndex (formClass (Q.restrict U) hU) + 1 :=
      (Q.wittIndex_formClass_restrict_orthogonal_span_pair_add_one hQ hx hy hxy).symm
    have hdim : finrank K V = finrank K U + 2 :=
      (Q.finrank_orthogonal_span_pair_add_two hx hy hxy).symm
    obtain ⟨D⟩ := nonempty_of_le ℓ (Q.restrict U) hU (by omega) (by omega)
    -- Every vector of `U` is orthogonal to `x` and to `y`; rescale `y` to `B x y = 1`.
    have hUxy (u : U) : associated Q x u = 0 ∧ associated Q ((2 : K) • y) u = 0 := by
      have h := LinearMap.BilinForm.mem_orthogonal_iff.mp u.property
      have hx' := h x (Submodule.subset_span (by simp))
      have hy' := h y (Submodule.subset_span (by simp))
      simp only [polarBilin_apply_apply, polar_eq_two_nsmul_associated, two_nsmul, ← two_mul,
        (isUnit_of_invertible (2 : K)).mul_right_eq_zero] at hx' hy'
      simp [hx', hy']
    have hxy' : associated Q x ((2 : K) • y) = 1 := by
      rw [map_smul, smul_eq_mul, two_mul, ← two_nsmul, ← polar_eq_two_nsmul_associated, hxy]
    refine ⟨cons (D.map (Q.subtypeIsometry U)) (y := (2 : K) • y) hx
      (by rw [QuadraticMap.map_smul, hy, smul_zero]) hxy' ?_⟩
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl) <;>
      simp only [map_e, map_f, map_w, subtypeIsometry_apply] <;> exact hUxy _

/-- **Existence of Bessel data.** Over a field in which `2` is invertible, a regular quadratic
space of dimension `d` and Witt index `r` carries an orthogonal Bessel datum of index `ℓ` exactly
when `ℓ ≤ r` and `2ℓ + 1 ≤ d`. -/
theorem nonempty_iff {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hQ : Q.Nondegenerate) {ℓ : ℕ} :
    Nonempty (OrthogonalBesselDatum Q ℓ) ↔
      ℓ ≤ RegularFormClass.wittIndex (formClass Q hQ) ∧ 2 * ℓ + 1 ≤ finrank K V :=
  ⟨fun ⟨D⟩ ↦ ⟨D.le_wittIndex hQ, D.two_mul_add_one_le_finrank⟩,
    fun h ↦ nonempty_of_le ℓ Q hQ h.1 h.2⟩

end Existence

/-! ### The Witt index of the Bessel space -/

section WittIndex

open RegularFormClass

variable {K : Type u} {V : Type v} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)
  (hQ : Q.Nondegenerate)

/-- A Bessel datum of index `ℓ` splits `ℓ` hyperbolic planes off a regular space:
`V ≅ ℓ ℍ ⊥ V_ℓ`. -/
theorem formClass_eq_nsmul_hyperbolicClass_add_formClass_restrict_middleSpace :
    formClass Q hQ = ℓ • hyperbolicClass K +
      formClass (Q.restrict D.middleSpace) (D.nondegenerate_restrict_middleSpace hQ) := by
  set S := Submodule.span K (Set.range D.e ∪ Set.range D.f)
  have hS : (Q.restrict S).Nondegenerate := by
    rw [← nondegenerate_associated_iff]
    -- `associated (Q.restrict S)` is definitionally `(associated Q).restrict S`.
    exact (LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal
      (QuadraticForm.associated_isSymm K Q).isRefl).mpr D.isCompl_span_middleSpace
  -- The span `S` of the `e±ᵢ` has dimension `2ℓ` and contains the totally isotropic flag of
  -- dimension `ℓ`, so it is `ℓ` hyperbolic planes.
  have hle : spanFlag K D.e ℓ ≤ S := by
    rw [spanFlag_of_le le_rfl]
    exact Submodule.span_mono Set.subset_union_left
  have hdim : finrank K ((spanFlag K D.e ℓ).comap S.subtype) = ℓ :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.trans (D.finrank_spanFlag le_rfl)
  have hSclass : formClass (Q.restrict S) hS = ℓ • hyperbolicClass K := by
    rw [((D.isTotallyIsotropic_spanFlag ℓ).restrict S).formClass_eq_nsmul_hyperbolicClass hS
      (by rw [hdim, D.finrank_span_e_f]), hdim]
  -- `LinearEquiv.ofEq` is the identity on underlying vectors, so it preserves `Q`.
  have hmid : (Q.restrict D.middleSpace).Equivalent
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin S)) :=
    ⟨{ toLinearEquiv := LinearEquiv.ofEq _ _ D.middleSpace_eq_orthogonal_polarBilin
       map_app' := fun _ ↦ rfl }⟩
  rw [(formClass_eq_iff _ _ _ (hQ.nondegenerate_restrict_orthogonal hS)).mpr hmid, ← hSclass,
    QuadraticForm.formClass_restrict_add_formClass_restrict_orthogonal]

/-- The anisotropic vector `w` splits its line off the middle space: `V_ℓ ≅ ⟨Q w⟩ ⊥ (V_ℓ ∩ w^⊥)`,
where `V_ℓ ∩ w^⊥` is the Bessel space. -/
theorem formClass_restrict_middleSpace :
    formClass (Q.restrict D.middleSpace) (D.nondegenerate_restrict_middleSpace hQ) =
      Quotient.mk (regularFormSetoid K) ⟨1, fun _ => Units.mk0 (Q D.w) D.apply_w_ne_zero⟩ +
        formClass (Q.restrict D.besselSpace) (D.nondegenerate_restrict_besselSpace hQ
          (.of_ne_zero D.apply_w_ne_zero)) := by
  let w' : D.middleSpace := ⟨D.w, D.w_mem_middleSpace⟩
  rw [QuadraticForm.formClass_eq_mk_rankOne_add _ (D.nondegenerate_restrict_middleSpace hQ)
    (v := w') D.apply_w_ne_zero]
  congr 1
  rw [formClass_eq_iff]
  -- The orthogonal complement of `w` inside `V_ℓ`, viewed in `V`, is the Bessel space.
  -- As above, `LinearEquiv.ofEq` is the identity on underlying vectors.
  refine (Q.equivalent_restrict_restrict D.middleSpace _).trans
    ⟨{ toLinearEquiv := LinearEquiv.ofEq _ _ ?_, map_app' := fun _ ↦ rfl }⟩
  have key (y : D.middleSpace) : y ∈ LinearMap.BilinForm.orthogonal
      (Q.restrict D.middleSpace).polarBilin (K ∙ w') ↔ associated Q D.w y = 0 := by
    simp only [LinearMap.BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
      Set.mem_singleton_iff, forall_eq, polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
      polarBilin_apply_apply, polar_eq_two_nsmul_associated, two_nsmul, ← two_mul,
      (isUnit_of_invertible (2 : K)).mul_right_eq_zero, w']
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact D.mem_besselSpace_iff.mpr ⟨y.property, (key y).mp hy⟩
  · intro hx
    obtain ⟨hxM, hxw⟩ := D.mem_besselSpace_iff.mp hx
    exact ⟨⟨x, hxM⟩, (key _).mpr hxw, rfl⟩

/-- The middle space of a Bessel datum of index `ℓ` has Witt index `r - ℓ`, where `r` is the Witt
index of the ambient regular space. -/
theorem add_wittIndex_formClass_restrict_middleSpace :
    ℓ + wittIndex (formClass (Q.restrict D.middleSpace) (D.nondegenerate_restrict_middleSpace hQ)) =
      wittIndex (formClass Q hQ) := by
  rw [D.formClass_eq_nsmul_hyperbolicClass_add_formClass_restrict_middleSpace hQ,
    wittIndex_nsmul_hyperbolicClass_add]

/-- The middle space of a Bessel datum has the same anisotropic part as the ambient regular
space. -/
theorem anisotropicPart_formClass_restrict_middleSpace :
    anisotropicPart
        (formClass (Q.restrict D.middleSpace) (D.nondegenerate_restrict_middleSpace hQ)) =
      anisotropicPart (formClass Q hQ) := by
  rw [D.formClass_eq_nsmul_hyperbolicClass_add_formClass_restrict_middleSpace hQ,
    anisotropicPart_nsmul_hyperbolicClass_add]

/-- **Witt index of the Bessel space**, first case. For a Bessel datum of index `ℓ` in a regular
space of Witt index `r` and anisotropic part `V_an`, the Bessel space `V_ℓ ∩ w^⊥` has Witt index
`r - ℓ` exactly when `V_an` contains the line `⟨Q w⟩`, that is, represents `Q w`. -/
theorem add_wittIndex_formClass_restrict_besselSpace_eq_iff :
    ℓ + wittIndex
        (formClass (Q.restrict D.besselSpace) (D.nondegenerate_restrict_besselSpace hQ
          (.of_ne_zero D.apply_w_ne_zero))) =
      wittIndex (formClass Q hQ) ↔
      ∃ y, anisotropicPart (formClass Q hQ) =
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ => Units.mk0 (Q D.w) D.apply_w_ne_zero⟩ +
          y := by
  rw [← D.add_wittIndex_formClass_restrict_middleSpace hQ,
    ← D.anisotropicPart_formClass_restrict_middleSpace hQ, D.formClass_restrict_middleSpace hQ,
    Nat.add_left_cancel_iff, eq_comm, wittIndex_mk_rankOne_add_eq_wittIndex_iff]

/-- **Witt index of the Bessel space**, second case. For a Bessel datum of index `ℓ` in a regular
space of Witt index `r` and anisotropic part `V_an`, the Witt index `b` of the Bessel space
`V_ℓ ∩ w^⊥` satisfies `ℓ + b + 1 = r` exactly when `V_an` does not represent `Q w`. -/
theorem add_wittIndex_formClass_restrict_besselSpace_add_one_eq_iff :
    ℓ + wittIndex
        (formClass (Q.restrict D.besselSpace) (D.nondegenerate_restrict_besselSpace hQ
          (.of_ne_zero D.apply_w_ne_zero))) + 1 =
      wittIndex (formClass Q hQ) ↔
      ¬∃ y, anisotropicPart (formClass Q hQ) =
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ => Units.mk0 (Q D.w) D.apply_w_ne_zero⟩ +
          y := by
  rw [← D.add_wittIndex_formClass_restrict_besselSpace_eq_iff hQ]
  have h := D.add_wittIndex_formClass_restrict_middleSpace hQ
  rw [D.formClass_restrict_middleSpace hQ] at h
  -- Adjoining the line `⟨Q w⟩` to the Bessel class `B` raises its Witt index by at most one.
  generalize formClass (Q.restrict D.besselSpace) _ = B at h ⊢
  have h₁ := wittIndex_le_wittIndex_mk_rankOne_add (Units.mk0 (Q D.w) D.apply_w_ne_zero) B
  have h₂ := wittIndex_mk_rankOne_add_le_add_one (Units.mk0 (Q D.w) D.apply_w_ne_zero) B
  omega

end WittIndex

/-! ### Normal form of the anisotropic vector -/

section NormalForm

variable {K : Type u} {V : Type v} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)

/-- The vectors `eᵢ` and `e₋ᵢ` of a Bessel datum are orthogonal to its middle space. -/
private theorem mem_orthogonal_middleSpace {v : V} (hv : v ∈ Set.range D.e ∪ Set.range D.f) :
    v ∈ LinearMap.BilinForm.orthogonal Q.polarBilin D.middleSpace := fun u hu ↦ by
  have h : associated Q v u = 0 := by
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [(D.mem_middleSpace_iff.mp hu).1 i, (D.mem_middleSpace_iff.mp hu).2 i]
  rw [polarBilin_apply_apply, polar_comm, polar_eq_two_nsmul_associated, h, smul_zero]

/-- **Transitivity on anisotropic vectors of the middle space.** If the middle space of a Bessel
datum in a regular space of dimension `d ≥ 2ℓ + 2` contains a vector `w'` with `Q w' = Q w`, then
a special orthogonal transformation fixing every `eᵢ` and `e₋ᵢ` carries `w` to `w'`. In particular
it fixes the isotropic flag and carries the datum to the one with anisotropic vector `w'`. -/
theorem exists_specialOrthogonal_apply_w_eq (hQ : Q.Nondegenerate)
    (hd : 2 * ℓ + 2 ≤ finrank K V) {w' : V} (hw' : w' ∈ D.middleSpace) (hQw' : Q w' = Q D.w) :
    ∃ g : QuadraticMap.specialOrthogonalGroup Q, (∀ i, (g : V ≃ₗ[K] V) (D.e i) = D.e i) ∧
      (∀ i, (g : V ≃ₗ[K] V) (D.f i) = D.f i) ∧ (g : V ≃ₗ[K] V) D.w = w' := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨g, hgw, hg⟩ := QuadraticMap.exists_specialOrthogonal_map_eq_of_nondegenerate_restrict Q
    (D.nondegenerate_restrict_middleSpace hQ) (by have := D.finrank_middleSpace; omega)
    D.w_mem_middleSpace hw' hQw'.symm (hQw' ▸ D.apply_w_ne_zero)
  exact ⟨g, fun i ↦ hg _ (D.mem_orthogonal_middleSpace (.inl ⟨i, rfl⟩)),
    fun i ↦ hg _ (D.mem_orthogonal_middleSpace (.inr ⟨i, rfl⟩)), hgw⟩

/-- **Normal form of the anisotropic vector** (Jiang–Zhang, Lemma 2.4). Let `x, y` be a hyperbolic
pair in the middle space of a Bessel datum, normalized by `B x y = 1`, and let `κ = Q w`. Then a
special orthogonal transformation fixing every `eᵢ` and `e₋ᵢ` carries `w` to `y_κ = x + (κ / 2) y`,
the vector of the hyperbolic plane `⟨x, y⟩` with `Q y_κ = κ`. No square root of `κ` is needed, and
the ambient space need be neither regular nor finite-dimensional. When `ℓ` equals the Witt index
of a regular space the middle space is anisotropic, so it contains no such pair. -/
theorem exists_specialOrthogonal_apply_w_eq_add_smul {x y : V}
    (hx : x ∈ D.middleSpace) (hy : y ∈ D.middleSpace) (hQx : Q x = 0) (hQy : Q y = 0)
    (hxy : associated Q x y = 1) :
    ∃ g : QuadraticMap.specialOrthogonalGroup Q, (∀ i, (g : V ≃ₗ[K] V) (D.e i) = D.e i) ∧
      (∀ i, (g : V ≃ₗ[K] V) (D.f i) = D.f i) ∧
        (g : V ≃ₗ[K] V) D.w = x + (Q D.w / 2) • y := by
  have hQ' : Q (x + (Q D.w / 2) • y) = Q D.w := by
    simp only [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_eq_two_nsmul_associated,
      map_smul, smul_eq_mul, hQx, hQy, hxy]
    simpa using mul_div_cancel₀ (Q D.w) (two_ne_zero' K)
  -- `x - (κ / 2) y` is orthogonal to `y_κ` and has value `-κ`, so the reflection pair applies.
  obtain ⟨g, hgw, hg⟩ := QuadraticMap.exists_specialOrthogonal_map_eq_of_isOrtho Q
    D.w_mem_middleSpace (D.middleSpace.add_mem hx (D.middleSpace.smul_mem _ hy))
    (z := x - (Q D.w / 2) • y) (D.middleSpace.sub_mem hx (D.middleSpace.smul_mem _ hy))
    (associated_isOrtho.mp (by
      simp [associated_eq_self_apply, associated_isSymm (S := K) Q y x, hQx, hQy, hxy]))
    (by
      simp only [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul,
        polar_eq_two_nsmul_associated, map_smul, smul_eq_mul, hQx, hQy, hxy]
      simpa [mul_div_cancel₀ (Q D.w) (two_ne_zero' K)] using D.apply_w_ne_zero)
    hQ'.symm (by rw [hQ']; exact D.apply_w_ne_zero)
  exact ⟨g, fun i ↦ hg _ (D.mem_orthogonal_middleSpace (.inl ⟨i, rfl⟩)),
    fun i ↦ hg _ (D.mem_orthogonal_middleSpace (.inr ⟨i, rfl⟩)), hgw⟩

end NormalForm

/-! ### The Bessel subgroup -/

section BesselSubgroup

open QuadraticMap (specialOrthogonalGroup)

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {Q : QuadraticForm R M} {ℓ : ℕ} (D : OrthogonalBesselDatum Q ℓ)

/-- The *Bessel subgroup* of a Bessel datum: the special orthogonal transformations fixing every
`eᵢ`, every `e₋ᵢ` and `w`. In particular it fixes the isotropic flag pointwise. Fixing the dual
vectors `e₋ᵢ` as well, not only the `eᵢ` and `w`, is what makes it, when `Q w` is a unit and the
Bessel space is free of finite rank (for instance over a field), the special orthogonal group of
the Bessel space `V_ℓ ∩ w^⊥` extended by the identity (`besselSubgroupEquiv`). -/
noncomputable def besselSubgroup : Subgroup (specialOrthogonalGroup Q) :=
  fixingSubgroup (specialOrthogonalGroup Q) (Set.range D.e ∪ Set.range D.f ∪ {D.w})

@[simp]
theorem mem_besselSubgroup_iff {g : specialOrthogonalGroup Q} :
    g ∈ D.besselSubgroup ↔ (∀ i, (g : M ≃ₗ[R] M) (D.e i) = D.e i) ∧
      (∀ i, (g : M ≃ₗ[R] M) (D.f i) = D.f i) ∧ (g : M ≃ₗ[R] M) D.w = D.w := by
  simp only [besselSubgroup, mem_fixingSubgroup_iff, Set.forall_mem_union, Set.forall_mem_range,
    Set.mem_singleton_iff, forall_eq, Subgroup.smul_def, LinearEquiv.smul_def, and_assoc]

/-- An element of the Bessel subgroup fixes the span of the `e±ᵢ` and `w` pointwise. -/
theorem apply_eq_self_of_mem_besselSubgroup {g : specialOrthogonalGroup Q}
    (hg : g ∈ D.besselSubgroup) {x : M}
    (hx : x ∈ Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w})) :
    (g : M ≃ₗ[R] M) x = x := by
  obtain ⟨he, hf, hw⟩ := D.mem_besselSubgroup_iff.mp hg
  refine LinearMap.eqOn_span (f := (g : M ≃ₗ[R] M).toLinearMap) (g := LinearMap.id) ?_ hx
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
  exacts [he i, hf i, hw]

/-- The Bessel subgroup is the pointwise fixer of the span of the `e±ᵢ` and `w`. -/
theorem besselSubgroup_eq_fixingSubgroup_span :
    D.besselSubgroup = fixingSubgroup (specialOrthogonalGroup Q)
      (Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w}) : Set M) := by
  ext g
  rw [mem_fixingSubgroup_iff]
  refine ⟨fun hg x hx ↦ D.apply_eq_self_of_mem_besselSubgroup hg hx, fun hg ↦ ?_⟩
  exact mem_fixingSubgroup_iff _ |>.mpr fun x hx ↦ hg x (Submodule.subset_span hx)

/-- Transporting a Bessel datum along an isometric equivalence `φ` transports its Bessel subgroup
by conjugation with `φ`. -/
theorem besselSubgroup_map_isometryEquiv {Q' : QuadraticForm R N} (φ : Q.IsometryEquiv Q') :
    (D.map φ.toIsometry).besselSubgroup =
      D.besselSubgroup.map φ.specialOrthogonalGroupCongr.toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv]
  simp [φ.symm_apply_eq]

/-- **The Bessel subgroup is the special orthogonal group of the Bessel space.** When `Q w` is a
unit and the Bessel space is free of finite rank, extension by the identity of the span of the
`e±ᵢ` and `w` identifies `SO(V_ℓ ∩ w^⊥)` with the Bessel subgroup. -/
noncomputable def besselSubgroupEquiv (hw : IsUnit (Q D.w)) [Module.Free R D.besselSpace]
    [Module.Finite R D.besselSpace] :
    specialOrthogonalGroup (Q.restrict D.besselSpace) ≃* D.besselSubgroup :=
  -- The span of the `e±ᵢ` and `w` is free of finite rank, with basis the `e±ᵢ` and `w`.
  have hS : Submodule.span R (Set.range (Sum.elim (Sum.elim D.e D.f) fun _ : Unit ↦ D.w)) =
      Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w}) := by
    rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.range_const]
  haveI : Module.Free R (Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w})) :=
    hS ▸ Module.Free.of_basis (Basis.span (D.linearIndependent_of_isRegular hw.isRegular))
  haveI : Module.Finite R (Submodule.span R (Set.range D.e ∪ Set.range D.f ∪ {D.w})) :=
    hS ▸ Module.Finite.span_of_finite R (Set.finite_range _)
  (QuadraticMap.specialOrthogonalGroupEquivFixingSubgroup (D.isCompl_span_besselSpace hw).symm
    (fun u hu c hc ↦ by
      rw [D.besselSpace_eq_orthogonal_polarBilin, LinearMap.BilinForm.mem_orthogonal_iff] at hu
      rw [polar_comm, ← polarBilin_apply_apply]
      exact hu c hc)
    D.besselSpace_eq_orthogonal_polarBilin.ge).trans
    (MulEquiv.subgroupCongr D.besselSubgroup_eq_fixingSubgroup_span.symm)

section BesselSubgroupEquiv

variable (hw : IsUnit (Q D.w)) [Module.Free R D.besselSpace] [Module.Finite R D.besselSpace]

/-- The element of the Bessel subgroup attached to `g ∈ SO(V_ℓ ∩ w^⊥)` acts as `g` on the Bessel
space. -/
@[simp]
theorem besselSubgroupEquiv_apply_coe (g : specialOrthogonalGroup (Q.restrict D.besselSpace))
    (u : D.besselSpace) :
    ((D.besselSubgroupEquiv hw g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) u =
      ((g : D.besselSpace ≃ₗ[R] D.besselSpace) u : M) := by
  simp [besselSubgroupEquiv]

/-- The element of `SO(V_ℓ ∩ w^⊥)` attached to an element `g` of the Bessel subgroup is the
restriction of `g` to the Bessel space. -/
@[simp]
theorem coe_besselSubgroupEquiv_symm_apply (g : D.besselSubgroup) (u : D.besselSpace) :
    (((D.besselSubgroupEquiv hw).symm g : D.besselSpace ≃ₗ[R] D.besselSpace) u : M) =
      ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) u := by
  conv_rhs => rw [← (D.besselSubgroupEquiv hw).apply_symm_apply g]
  rw [besselSubgroupEquiv_apply_coe]

end BesselSubgroupEquiv

end BesselSubgroup

end OrthogonalBesselDatum

end TauCeti
