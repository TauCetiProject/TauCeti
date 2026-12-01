/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.PolarizationForm
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.SesquilinearForm.SymplecticNormal
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.QuotientDual
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Partial polarizations: coordinates adapted to an isotropic subspace

Let `B` be a nondegenerate alternating form on a finite-dimensional vector space `V` over a field
`K`, of any characteristic, and let `I ≤ V` be isotropic, `I ≤ I^⊥`. A **partial polarization**
of `B` relative to `I` (`LinearMap.BilinForm.IsPartialPolarization B I V₀ I'`) is a pair of
subspaces `V₀` and `I'` with

* `I'` isotropic and a complement of `I^⊥`,
* `I^⊥ = I ⊕ V₀`, and
* `V₀` orthogonal to `I'`,

so that `V = I ⊕ V₀ ⊕ I'`, `V₀` is orthogonal to `I ⊕ I'`, and `I` and `I'` are dual to each
other. Every isotropic subspace admits one
(`LinearMap.BilinForm.IsAlt.exists_isPartialPolarization`).

Such a decomposition gives coordinates on `V` adapted to `I`. The form restricted to `V₀` is
nondegenerate (`LinearMap.BilinForm.IsPartialPolarization.nondegenerate_restrict_middle`),
`j ↦ B(·, j)` identifies `I'` with the dual `I*`
(`LinearMap.BilinForm.IsPartialPolarization.oppositeEquivDual`), and
`(v₀, (x, y)) ↦ v₀ + x + j(y)` is an isometry from the orthogonal sum of `B|_{V₀}` with the
standard polarized form `TauCeti.polarizationForm K I` on `I × I*` onto `V`
(`LinearMap.BilinForm.IsPartialPolarization.isometryEquiv`). Under it `I^⊥` is the subspace where
the `I*`-coordinate vanishes, and `dim V = 2 dim I + dim V₀`. The middle summand `V₀` is a model
of the symplectic normal space `I^⊥ ⧸ I` (`LinearMap.SymplecticNormal`): the quotient map
restricts to an isometry `V₀ ≅ I^⊥ ⧸ I`
(`LinearMap.BilinForm.IsPartialPolarization.isometryEquivSymplecticNormal`). For `I` Lagrangian
the middle summand is zero and `I'` is a Lagrangian complement of `I`.

The complement `V₀` is a choice: an isometry stabilizing `I` need not preserve it, and only the
quotient `I^⊥ ⧸ I` is intrinsic. Partial polarizations are transported along isometries
(`LinearMap.BilinForm.IsPartialPolarization.map`), and an isometry carrying `I` onto another
isotropic subspace induces an isometry of symplectic normal spaces
(`LinearMap.symplecticNormalCongr`, `LinearMap.IsRefl.symplecticNormalForm_symplecticNormalCongr`).

These are the coordinates in which the Schrödinger and Weil representations of a finite
symplectic space are restricted to the stabilizer of an isotropic subspace: mixed models live on
functions on `I'` with values in a model for `V₀`.

The construction divides by nothing, so it holds in characteristic two. An isotropic complement
`I'` of `I^⊥` comes from a symplectic basis extending a basis of `I`
(`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_inl_inl_eq`): it is spanned by the partners
of the basis of `I`. Then `V₀ = I^⊥ ∩ I'^⊥`, and a vector of `I^⊥` is moved into `I'^⊥` by
subtracting the element of `I` with the same pairings against `I'`.

## Main definitions

* `LinearMap.BilinForm.IsPartialPolarization B I V₀ I'`: `V = I ⊕ V₀ ⊕ I'` is a partial
  polarization of `B` relative to `I`.
* `LinearMap.BilinForm.IsPartialPolarization.oppositeEquivDual`: the identification
  `I' ≃ I*`, `j ↦ B(·, j)`.
* `LinearMap.BilinForm.IsPartialPolarization.isometryEquiv`: the coordinate isometry
  `V₀ × (I × I*) ≃ V`.
* `LinearMap.BilinForm.IsPartialPolarization.isometryEquivSymplecticNormal`: the isometry
  `V₀ ≃ I^⊥ ⧸ I`.

## Main results

* `LinearMap.BilinForm.IsAlt.exists_isCompl_orthogonal_le_orthogonal`: the orthogonal of an
  isotropic subspace has an isotropic complement.
* `LinearMap.BilinForm.IsAlt.exists_isPartialPolarization`: every isotropic subspace of a
  nondegenerate alternating form has a partial polarization.
* `LinearMap.BilinForm.IsPartialPolarization.isometryEquiv_symm_apply_snd_snd`: the
  `I*`-coordinate of `v` is the functional `x ↦ B x v`.
* `LinearMap.BilinForm.IsPartialPolarization.isometryEquiv_apply_mem_orthogonal_iff`: under the
  coordinate isometry, `I^⊥` is the subspace `V₀ × (I × 0)`.
* `LinearMap.BilinForm.IsPartialPolarization.isometryEquiv_symm_apply_fst_of_mem_orthogonal`: the
  `V₀`-coordinate of `v ∈ I^⊥` is the class of `v` in `I^⊥ ⧸ I`, read in `V₀`.
* `LinearMap.BilinForm.IsPartialPolarization.finrank_eq`: `dim V = 2 dim I + dim V₀`.
* `LinearMap.BilinForm.IsPartialPolarization.middle_eq_bot_iff`,
  `LinearMap.BilinForm.IsPartialPolarization.opposite_eq_orthogonal`: for `I` Lagrangian, `V₀`
  is zero and `I'` is a Lagrangian complement.

## References

* J. Fintzen and D. Schwein, *Construction of tame supercuspidal representations in arbitrary
  residue characteristic*, arXiv:2501.18553 (2025), Appendix A (partial polarizations) and the
  paragraph before Lemma 3.3.4.
* E. Artin, *Geometric Algebra* (1957), Chapter III, for symplectic bases.
-/

public section

noncomputable section

open LinearMap (BilinForm)
open Module Submodule

namespace LinearMap.BilinForm

open TauCeti

section CommRing

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {B : BilinForm R M} {B' : BilinForm R M'} {I V₀ I' : Submodule R M}

/-- `V = I ⊕ V₀ ⊕ I'` is a **partial polarization** of the form `B` relative to the isotropic
subspace `I`: the subspace `I'` is isotropic and a complement of the orthogonal `I^⊥`, the
orthogonal `I^⊥` is the direct sum `I ⊕ V₀`, and `V₀` is orthogonal to `I'`. For a nondegenerate
alternating form on a finite-dimensional space, `V₀` is a nondegenerate model of `I^⊥ ⧸ I` and
`I'` is dual to `I`. -/
structure IsPartialPolarization (B : BilinForm R M) (I V₀ I' : Submodule R M) : Prop where
  /-- The opposite subspace `I'` is isotropic. -/
  opposite_le_orthogonal_opposite : I' ≤ B.orthogonal I'
  /-- The subspace `I` meets the middle summand `V₀` trivially. -/
  disjoint_middle : Disjoint I V₀
  /-- The subspace `I` and the middle summand `V₀` span the orthogonal `I^⊥`. -/
  sup_middle : I ⊔ V₀ = B.orthogonal I
  /-- The opposite subspace `I'` is a complement of the orthogonal `I^⊥`. -/
  isCompl_opposite : IsCompl (B.orthogonal I) I'
  /-- The middle summand `V₀` is orthogonal to the opposite subspace `I'`. -/
  middle_le_orthogonal_opposite : V₀ ≤ B.orthogonal I'

namespace IsPartialPolarization

/-- The subspace `I` is isotropic. -/
theorem le_orthogonal (hP : B.IsPartialPolarization I V₀ I') : I ≤ B.orthogonal I :=
  hP.sup_middle ▸ le_sup_left

/-- The middle summand is orthogonal to `I`. -/
theorem middle_le_orthogonal (hP : B.IsPartialPolarization I V₀ I') : V₀ ≤ B.orthogonal I :=
  hP.sup_middle ▸ le_sup_right

/-- The middle summand is zero exactly when `I` is Lagrangian. -/
theorem middle_eq_bot_iff (hP : B.IsPartialPolarization I V₀ I') :
    V₀ = ⊥ ↔ I = B.orthogonal I := by
  refine ⟨fun h ↦ by rw [← hP.sup_middle, h, sup_bot_eq], fun h ↦ ?_⟩
  exact hP.disjoint_middle.eq_bot_of_ge (hP.middle_le_orthogonal.trans h.ge)

/-- Every vector is a sum `x + w + j` of vectors `x ∈ I`, `w ∈ V₀` and `j ∈ I'`. -/
theorem exists_add_add_eq (hP : B.IsPartialPolarization I V₀ I') (v : M) :
    ∃ x ∈ I, ∃ w ∈ V₀, ∃ j ∈ I', x + w + j = v := by
  have hv : v ∈ B.orthogonal I ⊔ I' := hP.isCompl_opposite.sup_eq_top ▸ mem_top
  obtain ⟨a, ha, j, hj, rfl⟩ := mem_sup.mp hv
  rw [← hP.sup_middle] at ha
  obtain ⟨x, hx, w, hw, rfl⟩ := mem_sup.mp ha
  exact ⟨x, hx, w, hw, j, hj, rfl⟩

/-- **The middle summand is nondegenerate.** For a reflexive nondegenerate form, the restriction
to the middle summand `V₀` of a partial polarization is nondegenerate. -/
theorem nondegenerate_restrict_middle (hP : B.IsPartialPolarization I V₀ I') (hB : B.IsRefl)
    (hnd : B.Nondegenerate) : (B.restrict V₀).Nondegenerate := by
  refine B.nondegenerate_restrict_of_disjoint_orthogonal hB <|
    Submodule.disjoint_def.mpr fun v hv hv' ↦ hnd.1 v fun y ↦ ?_
  -- A vector of `V₀` orthogonal to `V₀` is orthogonal to `I`, `V₀` and `I'`, hence to everything.
  obtain ⟨x, hx, w, hw, j, hj, rfl⟩ := hP.exists_add_add_eq y
  rw [map_add, map_add, hB _ _ (mem_orthogonal_iff.mp (hP.middle_le_orthogonal hv) x hx),
    hB _ _ (mem_orthogonal_iff.mp hv' w hw),
    hB _ _ (mem_orthogonal_iff.mp (hP.middle_le_orthogonal_opposite hv) j hj), add_zero, add_zero]

/-- **Partial polarizations are transported by isometries.** An isometry `e` from `B` to `B'`
carries a partial polarization `I ⊕ V₀ ⊕ I'` of `B` to the partial polarization
`e(I) ⊕ e(V₀) ⊕ e(I')` of `B'`. -/
theorem map (hP : B.IsPartialPolarization I V₀ I') (e : B.IsometryEquiv B') :
    B'.IsPartialPolarization (I.map ((e : M ≃ₗ[R] M') : M →ₗ[R] M'))
      (V₀.map ((e : M ≃ₗ[R] M') : M →ₗ[R] M')) (I'.map ((e : M ≃ₗ[R] M') : M →ₗ[R] M')) := by
  have horth (W : Submodule R M) : (B.orthogonal W).map ((e : M ≃ₗ[R] M') : M →ₗ[R] M') =
      B'.orthogonal (W.map ((e : M ≃ₗ[R] M') : M →ₗ[R] M')) :=
    LinearEquiv.map_orthogonalBilin (e : M ≃ₗ[R] M') (eQ := LinearMap.id) Function.injective_id
      (fun u v ↦ e.map_app v u) W
  refine ⟨(map_mono hP.opposite_le_orthogonal_opposite).trans_eq (horth I'),
    disjoint_map (e : M ≃ₗ[R] M').injective hP.disjoint_middle,
    by rw [← Submodule.map_sup, hP.sup_middle, horth], ?_,
    (map_mono hP.middle_le_orthogonal_opposite).trans_eq (horth I')⟩
  rw [← horth]
  exact isCompl_map (e : M ≃ₗ[R] M') hP.isCompl_opposite

/-- The quotient map `I^⊥ → I^⊥ ⧸ I` restricted to the middle summand `V₀`. -/
private def toSymplecticNormal (hP : B.IsPartialPolarization I V₀ I') :
    V₀ →ₗ[R] SymplecticNormal B I :=
  (I.comap (I.orthogonalBilin B).subtype).mkQ ∘ₗ inclusion hP.middle_le_orthogonal

/-- The quotient map restricted to `V₀` sends `w` to its class in `I^⊥ ⧸ I`. This is the one
place that unfolds `toSymplecticNormal`: `mkQ ∘ₗ inclusion` applied to `w` is the class of `w`,
and `B.orthogonal I` is by definition `I.orthogonalBilin B`, the submodule `I^⊥ ⧸ I` is built
from. -/
private theorem toSymplecticNormal_apply (hP : B.IsPartialPolarization I V₀ I') (w : V₀) :
    hP.toSymplecticNormal w = Submodule.Quotient.mk ⟨w, hP.middle_le_orthogonal w.property⟩ :=
  rfl

/-- The middle summand maps isomorphically onto `I^⊥ ⧸ I`: it meets `I` trivially and spans
`I^⊥` together with `I`. -/
private theorem bijective_toSymplecticNormal (hP : B.IsPartialPolarization I V₀ I') :
    Function.Bijective hP.toSymplecticNormal := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw ↦ ?_, fun s ↦ ?_⟩
  · rw [toSymplecticNormal, LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero, mem_comap] at hw
    exact Subtype.ext (disjoint_def.mp hP.disjoint_middle _ hw w.property)
  · induction s using Submodule.Quotient.induction_on with
    | H a =>
      have ha : (a : M) ∈ I ⊔ V₀ := hP.sup_middle ▸ a.property
      obtain ⟨x, hx, w, hw, hxw⟩ := mem_sup.mp ha
      -- The representatives `w` and `a = x + w` differ by `-x ∈ I`.
      have hwa : w - (a : M) ∈ I := by
        rw [← hxw, show w - (x + w) = -x by abel]
        exact neg_mem hx
      exact ⟨⟨w, hw⟩, (Submodule.Quotient.eq _).mpr hwa⟩

/-- **The middle summand is a model of the symplectic normal space.** For a reflexive form, the
quotient map `I^⊥ → I^⊥ ⧸ I` restricts to an isometry from the middle summand `V₀` of a partial
polarization, with its restricted form, onto the symplectic normal space `I^⊥ ⧸ I`
(`LinearMap.SymplecticNormal`) with its induced form. -/
def isometryEquivSymplecticNormal (hP : B.IsPartialPolarization I V₀ I') (hB : B.IsRefl) :
    (B.restrict V₀).IsometryEquiv (LinearMap.IsRefl.symplecticNormalForm I hB) where
  toLinearEquiv := LinearEquiv.ofBijective _ hP.bijective_toSymplecticNormal
  map_app' u v := by
    rw [LinearEquiv.toFun_eq_coe, LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply,
      toSymplecticNormal_apply, toSymplecticNormal_apply, restrict_apply]
    exact IsRefl.symplecticNormalForm_mk hB _ _

@[simp]
theorem isometryEquivSymplecticNormal_apply (hP : B.IsPartialPolarization I V₀ I')
    (hB : B.IsRefl) (w : V₀) :
    hP.isometryEquivSymplecticNormal hB w =
      Submodule.Quotient.mk ⟨w, hP.middle_le_orthogonal w.property⟩ :=
  (LinearEquiv.ofBijective_apply hP.toSymplecticNormal
    (hf := hP.bijective_toSymplecticNormal) w).trans (hP.toSymplecticNormal_apply w)

/-- The inverse of `LinearMap.BilinForm.IsPartialPolarization.isometryEquivSymplecticNormal`
sends the class of `a ∈ I^⊥` to the vector of `V₀` congruent to `a` modulo `I`. -/
theorem isometryEquivSymplecticNormal_symm_mk_sub_mem (hP : B.IsPartialPolarization I V₀ I')
    (hB : B.IsRefl) (a : B.orthogonal I) :
    ((hP.isometryEquivSymplecticNormal hB).symm (Submodule.Quotient.mk a) : M) - a ∈ I := by
  have h : hP.isometryEquivSymplecticNormal hB ((hP.isometryEquivSymplecticNormal hB).symm
      (Submodule.Quotient.mk a)) = Submodule.Quotient.mk a :=
    (hP.isometryEquivSymplecticNormal hB).toLinearEquiv.apply_symm_apply _
  rw [isometryEquivSymplecticNormal_apply] at h
  exact (Submodule.Quotient.eq (I.comap (I.orthogonalBilin B).subtype)).mp h

end IsPartialPolarization

/-- The trivial partial polarization relative to `I = 0`: the middle summand is the whole space
and the opposite subspace is zero. -/
theorem isPartialPolarization_bot_top_bot : B.IsPartialPolarization ⊥ ⊤ ⊥ where
  opposite_le_orthogonal_opposite := bot_le
  disjoint_middle := disjoint_bot_left
  sup_middle := by rw [bot_sup_eq, orthogonal_bot]
  isCompl_opposite := by rw [orthogonal_bot]; exact isCompl_top_bot
  middle_le_orthogonal_opposite := by rw [orthogonal_bot]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V} {I V₀ I' : Submodule K V}

/-- **The orthogonal of an isotropic subspace has an isotropic complement.** For a nondegenerate
alternating form on a finite-dimensional space over any field, of any characteristic, the
orthogonal `I^⊥` of an isotropic subspace `I` has a complement `I'` which is itself isotropic. -/
theorem IsAlt.exists_isCompl_orthogonal_le_orthogonal (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hI : I ≤ B.orthogonal I) :
    ∃ I' : Submodule K V, IsCompl (B.orthogonal I) I' ∧ I' ≤ B.orthogonal I' := by
  obtain ⟨m, hm⟩ := hB.even_finrank hnd
  have hle := two_mul_finrank_le_finrank_of_le_orthogonal hnd hI
  -- A symplectic basis `b` whose first vectors `b (inl (inl i))` form a basis of `I`.
  obtain ⟨b, hbJ, hbe⟩ := hB.exists_basis_toMatrix_eq_J_inl_inl_eq hnd (κ := Fin (m - finrank K I))
    (finBasisOfFinrankEq K I rfl) hI (by simp only [Fintype.card_fin]; omega)
  have hbB (x y) : B (b x) (b y) = Matrix.J (Fin (finrank K I) ⊕ Fin (m - finrank K I)) K x y := by
    rw [← hbJ, toMatrix_apply]
  -- The partners of the basis of `I`.
  let f : Fin (finrank K I) → V := fun i ↦ b (Sum.inr (Sum.inl i))
  have hf : LinearIndependent K f :=
    b.linearIndependent.comp _ (Sum.inr_injective.comp Sum.inl_injective)
  refine ⟨span K (Set.range f), ?_, fun v hv ↦ mem_orthogonal_iff.mpr fun u hu ↦
    apply_eq_zero_of_mem_span ?_ hu hv⟩
  · rw [isCompl_iff_disjoint _ _ (by
      rw [finrank_orthogonal hnd, finrank_span_eq_card hf, Fintype.card_fin]; omega),
      disjoint_def]
    intro v hv hvf
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).mp hvf
    -- Pairing with the `i`-th basis vector of `I` reads off the coefficient `-c i`.
    have hc (i) : c i = 0 := by
      have h := mem_orthogonal_iff.mp hv _ (finBasisOfFinrankEq K I rfl i).property
      rw [← hbe i, map_sum] at h
      simpa [f, hbB, Matrix.J, Matrix.one_apply] using h
    simp [hc]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp [f, hbB, Matrix.J]

/-- **Isotropic subspaces have partial polarizations.** For a nondegenerate alternating form on a
finite-dimensional space over any field, of any characteristic, every isotropic subspace `I` is
the first summand of a partial polarization `V = I ⊕ V₀ ⊕ I'`. -/
theorem IsAlt.exists_isPartialPolarization (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hI : I ≤ B.orthogonal I) : ∃ V₀ I' : Submodule K V, B.IsPartialPolarization I V₀ I' := by
  obtain ⟨I', hc, hI'⟩ := hB.exists_isCompl_orthogonal_le_orthogonal hnd hI
  refine ⟨B.orthogonal I ⊓ B.orthogonal I', I', hI', disjoint_def.mpr ?_, ?_, hc,
    inf_le_right⟩
  · -- A vector of `I` orthogonal to `I'` is orthogonal to `I^⊥ ⊔ I' = V`.
    rintro x hx ⟨-, hx'⟩
    refine hnd.1 x fun v ↦ ?_
    have hv : v ∈ B.orthogonal I ⊔ I' := hc.sup_eq_top ▸ mem_top
    obtain ⟨a, ha, j, hj, rfl⟩ := mem_sup.mp hv
    rw [map_add, mem_orthogonal_iff.mp ha x hx,
      hB.isRefl _ _ (mem_orthogonal_iff.mp hx' j hj), add_zero]
  · -- Subtract from `v ∈ I^⊥` the element `i ∈ I` pairing with `I'` as `v` does.
    refine le_antisymm (sup_le hI inf_le_left) fun v hv ↦ ?_
    have := B.isPerfPair_domRestrict₁₂_of_isCompl_orthogonal hnd hc
    let i : I := (B.domRestrict₁₂ I I').toPerfPair.symm ((B v).domRestrict I')
    have hi (j : V) (hj : j ∈ I') : B i j = B v j := by
      simpa only [domRestrict₁₂_apply, domRestrict_apply] using LinearMap.congr_fun
        ((B.domRestrict₁₂ I I').apply_symm_toPerfPair_self ((B v).domRestrict I')) ⟨j, hj⟩
    refine mem_sup.mpr ⟨i, i.property, v - i, ⟨sub_mem hv (hI i.property), ?_⟩,
      add_sub_cancel _ _⟩
    refine mem_orthogonal_iff.mpr fun j hj ↦ ?_
    rw [map_sub, ← hB.neg_eq v j, ← hB.neg_eq (i : V) j, hi j hj, sub_self]

namespace IsPartialPolarization

/-- **The opposite subspace is dual to `I`.** For a nondegenerate form on a finite-dimensional
space, `j ↦ B(·, j)` identifies the opposite subspace `I'` of a partial polarization with the
dual of `I`. -/
def oppositeEquivDual (hP : B.IsPartialPolarization I V₀ I') (hnd : B.Nondegenerate) :
    I' ≃ₗ[K] Dual K I :=
  haveI := B.isPerfPair_domRestrict₁₂_of_isCompl_orthogonal hnd hP.isCompl_opposite
  (B.domRestrict₁₂ I I').flip.toPerfPair

@[simp]
theorem oppositeEquivDual_apply (hP : B.IsPartialPolarization I V₀ I') (hnd : B.Nondegenerate)
    (j : I') (x : I) : hP.oppositeEquivDual hnd j x = B x j := by
  simp only [oppositeEquivDual, toPerfPair_apply, LinearMap.flip_apply, domRestrict₁₂_apply]

/-- The vector of `I'` attached to a functional `y` on `I` pairs with `x ∈ I` to `y x`. -/
@[simp]
theorem apply_oppositeEquivDual_symm_apply (hP : B.IsPartialPolarization I V₀ I')
    (hnd : B.Nondegenerate) (y : Dual K I) (x : I) :
    B x ((hP.oppositeEquivDual hnd).symm y) = y x := by
  rw [← oppositeEquivDual_apply hP hnd, LinearEquiv.apply_symm_apply]

/-- **Dimension of a partial polarization**: `dim V = 2 dim I + dim V₀`. -/
theorem finrank_eq (hP : B.IsPartialPolarization I V₀ I') (hnd : B.Nondegenerate) :
    finrank K V = 2 * finrank K I + finrank K V₀ := by
  have h₁ := Submodule.finrank_add_eq_of_isCompl hP.isCompl_opposite
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq I V₀
  rw [hP.sup_middle, disjoint_iff.mp hP.disjoint_middle, finrank_bot] at h₂
  have h₃ := (hP.oppositeEquivDual hnd).finrank_eq
  rw [Subspace.dual_finrank_eq] at h₃
  omega

/-- **For `I` Lagrangian the opposite subspace is a Lagrangian complement of `I`.** -/
theorem opposite_eq_orthogonal (hP : B.IsPartialPolarization I V₀ I') (hnd : B.Nondegenerate)
    (hL : I = B.orthogonal I) : I' = B.orthogonal I' := by
  have hc := hP.isCompl_opposite
  rw [← hL] at hc
  exact eq_orthogonal_of_isCompl_of_le_orthogonal hnd hL hc hP.opposite_le_orthogonal_opposite

/-- The map `(v₀, (x, y)) ↦ v₀ + x + j(y)` of a partial polarization, with `j : I* ≃ I'` the
inverse of `LinearMap.BilinForm.IsPartialPolarization.oppositeEquivDual`. -/
private def coordMap (hP : B.IsPartialPolarization I V₀ I') (hnd : B.Nondegenerate) :
    V₀ × (I × Dual K I) →ₗ[K] V :=
  V₀.subtype.coprod (I.subtype.coprod (I'.subtype ∘ₗ (hP.oppositeEquivDual hnd).symm.toLinearMap))

private theorem coordMap_apply (hP : B.IsPartialPolarization I V₀ I') (hnd : B.Nondegenerate)
    (v : V₀ × (I × Dual K I)) :
    hP.coordMap hnd v = v.1 + v.2.1 + ((hP.oppositeEquivDual hnd).symm v.2.2 : V) := by
  simp [coordMap, add_assoc]

private theorem bijective_coordMap (hP : B.IsPartialPolarization I V₀ I')
    (hnd : B.Nondegenerate) : Function.Bijective (hP.coordMap hnd) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun ⟨w, x, y⟩ h ↦ ?_, fun v ↦ ?_⟩
  · rw [coordMap_apply] at h
    dsimp only at h
    set j := (hP.oppositeEquivDual hnd).symm y
    -- The `I'`-component `j = -(w + x)` lies in `I^⊥ = I ⊔ V₀`, so it vanishes.
    have hj : (j : V) ∈ B.orthogonal I := by
      rw [← hP.sup_middle, eq_neg_of_add_eq_zero_right h]
      exact neg_mem (add_mem (mem_sup_right w.property) (mem_sup_left x.property))
    have hj0 : j = 0 :=
      Subtype.ext (disjoint_def.mp hP.isCompl_opposite.disjoint _ hj j.property)
    -- Then `x = -w` lies in `I ⊓ V₀ = 0`.
    rw [hj0, ZeroMemClass.coe_zero, add_zero] at h
    have hx0 : x = 0 := Subtype.ext <| disjoint_def.mp hP.disjoint_middle _ x.property
      (by rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem w.property)
    rw [hx0, ZeroMemClass.coe_zero, add_zero, ZeroMemClass.coe_eq_zero] at h
    rw [LinearEquiv.map_eq_zero_iff] at hj0
    simp [h, hx0, hj0]
  · obtain ⟨x, hx, w, hw, j, hj, rfl⟩ := hP.exists_add_add_eq v
    refine ⟨(⟨w, hw⟩, ⟨x, hx⟩, hP.oppositeEquivDual hnd ⟨j, hj⟩), ?_⟩
    rw [coordMap_apply, LinearEquiv.symm_apply_apply]
    abel

/-- The map `(v₀, (x, y)) ↦ v₀ + x + j(y)` carries the orthogonal sum of `B|_{V₀}` with the
standard polarized form on `I × I*` to `B`. Of the nine pairings in the expansion of
`B(w + x + j, w' + x' + j')`, only `B w w'`, `B x j' = y' x` and `B j x' = -y x'` survive. -/
private theorem apply_coordMap_coordMap (hP : B.IsPartialPolarization I V₀ I') (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (u v : V₀ × (I × Dual K I)) :
    B (hP.coordMap hnd u) (hP.coordMap hnd v) =
      (B.restrict V₀).prod (polarizationForm K I) u v := by
  obtain ⟨w, x, y⟩ := u
  obtain ⟨w', x', y'⟩ := v
  simp only [coordMap_apply, prod_apply, restrict_apply, domRestrict_apply,
    polarizationForm_apply]
  set j := (hP.oppositeEquivDual hnd).symm y
  set j' := (hP.oppositeEquivDual hnd).symm y'
  have h₁ : B w x' = 0 := hB.isRefl _ _ (hP.middle_le_orthogonal w.property x' x'.property)
  have h₂ : B w j' = 0 :=
    hB.isRefl _ _ (hP.middle_le_orthogonal_opposite w.property j' j'.property)
  have h₃ : B x w' = 0 := hP.middle_le_orthogonal w'.property x x.property
  have h₄ : B x x' = 0 := hP.le_orthogonal x'.property x x.property
  have h₅ : B j w' = 0 := hP.middle_le_orthogonal_opposite w'.property j j.property
  have h₆ : B j x' = -y x' := by
    rw [← hB.neg_eq, apply_oppositeEquivDual_symm_apply]
  have h₇ : B j j' = 0 := hP.opposite_le_orthogonal_opposite j'.property j j.property
  have h₈ : B x j' = y' x := apply_oppositeEquivDual_symm_apply hP hnd y' x
  simp only [map_add, LinearMap.add_apply, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  ring

/-- **Coordinates adapted to an isotropic subspace.** For a nondegenerate alternating form `B`
on a finite-dimensional space, a partial polarization `V = I ⊕ V₀ ⊕ I'` gives the linear
isometry `(v₀, (x, y)) ↦ v₀ + x + j(y)` onto `V` from the orthogonal sum of the restriction of
`B` to `V₀` with the standard polarized form `((x, y), (x', y')) ↦ y' x - y x'` on `I × I*`.
Here `j : I* ≃ I'` is the inverse of `j ↦ B(·, j)`
(`LinearMap.BilinForm.IsPartialPolarization.oppositeEquivDual`). -/
def isometryEquiv (hP : B.IsPartialPolarization I V₀ I') (hB : B.IsAlt) (hnd : B.Nondegenerate) :
    ((B.restrict V₀).prod (polarizationForm K I)).IsometryEquiv B where
  toLinearEquiv := LinearEquiv.ofBijective _ (hP.bijective_coordMap hnd)
  map_app' := hP.apply_coordMap_coordMap hB hnd

@[simp]
theorem isometryEquiv_apply (hP : B.IsPartialPolarization I V₀ I') (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (v : V₀ × (I × Dual K I)) :
    hP.isometryEquiv hB hnd v = v.1 + v.2.1 + ((hP.oppositeEquivDual hnd).symm v.2.2 : V) :=
  hP.coordMap_apply hnd v

/-- **The `I*`-coordinate is the pairing with `I`.** In the coordinates of a partial
polarization, the `I*`-coordinate of a vector `v` is the functional `x ↦ B x v` on `I`; it does
not depend on the choice of `V₀` and `I'`. -/
@[simp]
theorem isometryEquiv_symm_apply_snd_snd (hP : B.IsPartialPolarization I V₀ I') (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (v : V) (x : I) :
    ((hP.isometryEquiv hB hnd).symm v).2.2 x = B x v := by
  obtain ⟨u, rfl⟩ := EquivLike.surjective (hP.isometryEquiv hB hnd) v
  have hu : (hP.isometryEquiv hB hnd).symm (hP.isometryEquiv hB hnd u) = u :=
    (hP.isometryEquiv hB hnd).toLinearEquiv.symm_apply_apply u
  rw [hu, isometryEquiv_apply]
  simp [hP.middle_le_orthogonal u.1.property x x.property,
    hP.le_orthogonal u.2.1.property x x.property]

/-- **The orthogonal of `I` in adapted coordinates.** Under the coordinate isometry of a partial
polarization, `I^⊥` corresponds to `V₀ × (I × 0)`: a vector lies in `I^⊥` exactly when its
`I*`-coordinate vanishes. -/
theorem isometryEquiv_apply_mem_orthogonal_iff (hP : B.IsPartialPolarization I V₀ I')
    (hB : B.IsAlt) (hnd : B.Nondegenerate) (v : V₀ × (I × Dual K I)) :
    hP.isometryEquiv hB hnd v ∈ B.orthogonal I ↔ v.2.2 = 0 := by
  have hv : (v.1 + v.2.1 : V) ∈ B.orthogonal I := by
    rw [← hP.sup_middle]
    exact add_mem (mem_sup_right v.1.property) (mem_sup_left v.2.1.property)
  rw [isometryEquiv_apply, add_mem_cancel_left hv]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 := disjoint_def.mp hP.isCompl_opposite.disjoint _ h (Subtype.prop _)
  rwa [ZeroMemClass.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at h0

/-- A vector lies in `I^⊥` exactly when its `I*`-coordinate in the coordinates of a partial
polarization vanishes. -/
theorem mem_orthogonal_iff_isometryEquiv_symm_apply_snd_snd_eq_zero
    (hP : B.IsPartialPolarization I V₀ I') (hB : B.IsAlt) (hnd : B.Nondegenerate) (v : V) :
    v ∈ B.orthogonal I ↔ ((hP.isometryEquiv hB hnd).symm v).2.2 = 0 := by
  have hv : hP.isometryEquiv hB hnd ((hP.isometryEquiv hB hnd).symm v) = v :=
    (hP.isometryEquiv hB hnd).toLinearEquiv.apply_symm_apply v
  rw [← hP.isometryEquiv_apply_mem_orthogonal_iff hB hnd, hv]

/-- For `v ∈ I^⊥`, the `I`-coordinate of `v` in the coordinates of a partial polarization is `v`
minus its `V₀`-coordinate. -/
theorem coe_isometryEquiv_symm_apply_snd_fst_of_mem_orthogonal
    (hP : B.IsPartialPolarization I V₀ I') (hB : B.IsAlt) (hnd : B.Nondegenerate) {v : V}
    (hv : v ∈ B.orthogonal I) :
    (((hP.isometryEquiv hB hnd).symm v).2.1 : V) = v - ((hP.isometryEquiv hB hnd).symm v).1 := by
  have hu : hP.isometryEquiv hB hnd ((hP.isometryEquiv hB hnd).symm v) = v :=
    (hP.isometryEquiv hB hnd).toLinearEquiv.apply_symm_apply v
  rw [isometryEquiv_apply,
    (hP.mem_orthogonal_iff_isometryEquiv_symm_apply_snd_snd_eq_zero hB hnd v).mp hv, map_zero,
    ZeroMemClass.coe_zero, add_zero] at hu
  exact eq_sub_of_add_eq' hu

/-- **The `V₀`-coordinate of a vector of `I^⊥` is its class in `I^⊥ ⧸ I`.** For `v ∈ I^⊥`, the
`V₀`-coordinate of `v` in the coordinates of a partial polarization is the image of the class of
`v` under the inverse of the isometry `V₀ ≅ I^⊥ ⧸ I`
(`LinearMap.BilinForm.IsPartialPolarization.isometryEquivSymplecticNormal`). -/
theorem isometryEquiv_symm_apply_fst_of_mem_orthogonal (hP : B.IsPartialPolarization I V₀ I')
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {v : V} (hv : v ∈ B.orthogonal I) :
    ((hP.isometryEquiv hB hnd).symm v).1 =
      (hP.isometryEquivSymplecticNormal hB.isRefl).symm (Submodule.Quotient.mk ⟨v, hv⟩) := by
  set u := (hP.isometryEquiv hB hnd).symm v
  -- The class of `u.1` is the class of `v`, since `u.1 - v = -u.2.1 ∈ I`.
  have h : hP.isometryEquivSymplecticNormal hB.isRefl u.1 = Submodule.Quotient.mk ⟨v, hv⟩ := by
    rw [isometryEquivSymplecticNormal_apply, Submodule.Quotient.eq, mem_comap, map_sub,
      subtype_apply, subtype_apply, ← sub_sub_cancel v (u.1 : V),
      ← hP.coe_isometryEquiv_symm_apply_snd_fst_of_mem_orthogonal hB hnd hv, sub_sub_cancel_left]
    exact neg_mem u.2.1.property
  rw [← h]
  exact ((hP.isometryEquivSymplecticNormal hB.isRefl).toLinearEquiv.symm_apply_apply u.1).symm

end IsPartialPolarization

end Field

end LinearMap.BilinForm

namespace TauCeti

variable (R X : Type*) [CommRing R] [AddCommGroup X] [Module R X]

/-- In the standard polarized space `X × X*`, the Lagrangian `X × {0}` has the partial
polarization with zero middle summand and opposite subspace `{0} × X*`. -/
theorem isPartialPolarization_polarizationForm :
    (polarizationForm R X).IsPartialPolarization (LinearMap.range (LinearMap.inl R X (Dual R X)))
      ⊥ (LinearMap.range (LinearMap.inr R X (Dual R X))) where
  opposite_le_orthogonal_opposite := by
    rintro _ ⟨y, rfl⟩
    simp [LinearMap.BilinForm.mem_orthogonal_iff]
  disjoint_middle := disjoint_bot_right
  sup_middle := by rw [sup_bot_eq, orthogonal_range_inl_polarizationForm]
  isCompl_opposite := by
    rw [orthogonal_range_inl_polarizationForm]
    exact LinearMap.isCompl_range_inl_inr
  middle_le_orthogonal_opposite := bot_le

end TauCeti
