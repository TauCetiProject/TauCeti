/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basis
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Isometry.WittExtension
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.SesquilinearForm.Isotropic

/-!
# Isotropic subspaces of an alternating form and the transitivity of its isometries

A submodule `U` is isotropic for a bilinear form `B` when `U ≤ B.orthogonal U`, and Lagrangian
when `U = B.orthogonal U`. This file shows that for an alternating form every isotropic subspace
lies in a Lagrangian one, and that the isometries of a nondegenerate alternating form on a
finite-dimensional vector space act transitively on the isotropic subspaces of each dimension.
Together with the bound `2 * dim U ≤ dim V`
(`LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal`) and the existence of isotropic
subspaces of every dimension up to half that of `V`, this says that the isotropic subspaces of
dimension `r` form a single nonempty orbit of the symplectic group when `2 * r ≤ dim V`, and that
there are none otherwise.

An isotropic `U` lies in a maximal isotropic subspace `L`, and `L` is self-orthogonal: a vector of
the orthogonal complement of `L` outside `L` could be added to it, since an alternating form pairs
every vector trivially with itself. A basis of `U` extends to a basis of `L`, which extends to a
symplectic basis of `V` with the basis of `L` as its isotropic half
(`LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_inl_eq`). Transitivity is the totally
isotropic case of Witt's extension theorem
(`LinearMap.BilinForm.IsAlt.exists_isometryEquiv_extend`): any linear isomorphism between two
isotropic subspaces preserves the form, which vanishes on both, so it extends to an isometry.
Nothing here divides by two, so all results hold in characteristic two.

## Main results

* `LinearMap.BilinForm.IsAlt.exists_le_eq_orthogonal`: every isotropic submodule of an alternating
  form lies in a self-orthogonal one.
* `LinearMap.BilinForm.eq_orthogonal_iff_two_mul_finrank_eq`: for a nondegenerate form, an
  isotropic subspace is Lagrangian exactly when it has half the ambient dimension.
* `LinearMap.BilinForm.IsAlt.span_singleton_le_orthogonal`: every cyclic submodule is isotropic.
* `LinearMap.BilinForm.IsAlt.le_orthogonal_of_rankAtStalk_le_one`: every finite flat submodule of
  rank at most one is isotropic.
* `LinearMap.BilinForm.range_eq_orthogonal_of_basis`: for a nondegenerate form an injective
  image of half the ambient dimension is Lagrangian if its basis images pair to zero.
* `LinearMap.BilinForm.IsAlt.orthogonal_span_singleton_eq`: for a nondegenerate alternating form
  on a two-dimensional space, every line is Lagrangian.
* `LinearMap.BilinForm.IsAlt.exists_le_orthogonal_finrank_eq_of_two_mul_le`: there are isotropic
  subspaces of every dimension `r` with `2 * r ≤ dim V`.
* `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_inl_inl_eq`: a basis of an isotropic
  subspace extends to a symplectic basis.
* `LinearMap.BilinForm.IsAlt.exists_isCompl_orthogonal_le_orthogonal`: the orthogonal of an
  isotropic subspace has an isotropic complement, spanned by the partners of a basis of it in a
  symplectic basis.
* `LinearMap.BilinForm.IsAlt.exists_isometryEquiv_map_eq`: two isotropic subspaces of the same
  dimension are related by an isometry.

## References

* E. Artin, *Geometric Algebra* (1957), Chapter III, for symplectic bases and Witt's theorem.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module Submodule

/-- Every cyclic submodule of an alternating form is isotropic. -/
theorem IsAlt.span_singleton_le_orthogonal {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {B : BilinForm R M} (hB : B.IsAlt) (v : M) :
    R ∙ v ≤ B.orthogonal (R ∙ v) := by
  rw [span_singleton_le_iff_mem, mem_orthogonal_iff]
  intro w hw
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hw
  rw [map_smul, LinearMap.smul_apply, hB.self_eq_zero, smul_zero]

/-- A free line is isotropic for an alternating pairing. -/
theorem IsAlt.le_orthogonal_of_linearEquiv_fin_one {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {B : BilinForm R M} (hB : B.IsAlt)
    {W : Submodule R M} (f : W ≃ₗ[R] (Fin 1 → R)) : W ≤ B.orthogonal W := by
  let g : R ≃ₗ[R] W := (LinearEquiv.funUnique (Fin 1) R R).symm.trans f.symm
  rw [Submodule.eq_span_singleton_of_surjective (f := g.toLinearMap) g.surjective]
  exact hB.span_singleton_le_orthogonal _

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

open TensorProduct in
/-- **Submodules of rank at most one are isotropic for an alternating form.** A finite flat
submodule whose rank at every prime is at most one is isotropic: locally it is cyclic, and every
cyclic submodule is isotropic. -/
theorem IsAlt.le_orthogonal_of_rankAtStalk_le_one (hB : B.IsAlt) {U : Submodule R M}
    [Module.Finite R U] [Module.Flat R U] (hU : ∀ p, rankAtStalk (R := R) U p ≤ 1) :
    U ≤ B.orthogonal U := by
  intro y hy
  rw [mem_orthogonal_iff]
  intro x hx
  -- the value of the form vanishes at every maximal ideal, where `U` becomes a free line
  refine eq_zero_of_localization (B x y) fun J hJ ↦ ?_
  let L := Localization.AtPrime J
  have : Module.Free L (L ⊗[R] U) := Module.free_of_flat_of_isLocalRing
  have hr : finrank L (L ⊗[R] U) ≤ 1 :=
    (rankAtStalk_eq_finrank_tensorProduct (R := R) (M := U) ⟨J, hJ.isPrime⟩) ▸ hU _
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hr
  obtain ⟨c, hc⟩ := hv ((1 : L) ⊗ₜ ⟨x, hx⟩)
  obtain ⟨d, hd⟩ := hv ((1 : L) ⊗ₜ ⟨y, hy⟩)
  have hB' : ((B.restrict U).baseChange L).IsAlt :=
    IsAlt.baseChange fun z ↦ by rw [restrict_apply, LinearMap.domRestrict_apply, hB]
  rw [show B x y = B.restrict U ⟨x, hx⟩ ⟨y, hy⟩ by simp, ← baseChange_one_tmul_one_tmul, ← hc,
    ← hd, map_smul, map_smul, LinearMap.smul_apply, hB'.self_eq_zero, smul_zero, smul_zero]

/-- Every isotropic submodule of an alternating form lies in a self-orthogonal submodule. A
maximal isotropic submodule containing it, which exists by Zorn's lemma, is self-orthogonal. No
finiteness or nondegeneracy is needed. This is the case of scalar values of
`LinearMap.IsAlt.exists_le_eq_orthogonalBilin`. -/
theorem IsAlt.exists_le_eq_orthogonal (hB : B.IsAlt) {U : Submodule R M}
    (hU : U ≤ B.orthogonal U) : ∃ L, U ≤ L ∧ L = B.orthogonal L := by
  simpa only [orthogonal] using LinearMap.IsAlt.exists_le_eq_orthogonalBilin hB hU

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : BilinForm K V}

/-- An isotropic subspace for a nondegenerate form is self-orthogonal exactly when it has half
the dimension of the ambient space. -/
theorem eq_orthogonal_iff_two_mul_finrank_eq (hnd : B.Nondegenerate) {U : Submodule K V}
    (hU : U ≤ B.orthogonal U) : U = B.orthogonal U ↔ 2 * finrank K U = finrank K V := by
  have horth := B.finrank_orthogonal hnd U
  have hle := Submodule.finrank_le U
  refine ⟨fun h ↦ ?_, fun h ↦ eq_of_le_of_finrank_le hU (by omega)⟩
  rw [← h] at horth
  omega

/-- A self-orthogonal subspace and its quotient both have half the ambient dimension. -/
theorem finrank_and_finrank_quotient_of_eq_orthogonal (hnd : B.Nondegenerate)
    {U : Submodule K V} (hU : U = B.orthogonal U) {d : ℕ} (hd : 2 * d = finrank K V) :
    finrank K U = d ∧ finrank K (V ⧸ U) = d := by
  have := (eq_orthogonal_iff_two_mul_finrank_eq hnd hU.le).mp hU
  have := U.finrank_quotient_add_finrank
  omega

/-- An injective image of half the ambient dimension is self-orthogonal if the pairing
vanishes on all pairs of images of basis vectors. -/
theorem range_eq_orthogonal_of_basis {U ι : Type*} [AddCommGroup U] [Module K U]
    (hnd : B.Nondegenerate)
    (p : Basis ι K U) {g : U →ₗ[K] V} (hg : Function.Injective g)
    (hd : 2 * finrank K U = finrank K V)
    (h : ∀ i j, B (g (p i)) (g (p j)) = 0) : range g = B.orthogonal (range g) := by
  have hz : B.comp g g = 0 := BilinForm.ext_basis p h
  have hle : range g ≤ B.orthogonal (range g) := by
    rintro _ ⟨x, rfl⟩
    rw [mem_orthogonal_iff]
    rintro _ ⟨y, rfl⟩
    rw [← BilinForm.comp_apply, hz, BilinForm.zero_apply]
  rw [eq_orthogonal_iff_two_mul_finrank_eq hnd hle, finrank_range_of_inj hg, hd]

/-- **Every line is Lagrangian in dimension two.** For a nondegenerate alternating form on a
two-dimensional space, the line spanned by a nonzero vector is its own orthogonal complement. -/
theorem IsAlt.orthogonal_span_singleton_eq (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hV : finrank K V = 2) {v : V} (hv : v ≠ 0) : B.orthogonal (K ∙ v) = K ∙ v := by
  refine ((eq_orthogonal_iff_two_mul_finrank_eq hnd
    (hB.span_singleton_le_orthogonal v)).mpr ?_).symm
  rw [finrank_span_singleton hv, hV]

/-- An isotropic complement of a self-orthogonal subspace is itself self-orthogonal. -/
theorem eq_orthogonal_of_isCompl_of_le_orthogonal (hnd : B.Nondegenerate)
    {L Y : Submodule K V} (hL : L = B.orthogonal L)
    (hc : IsCompl L Y) (hY : Y ≤ B.orthogonal Y) : Y = B.orthogonal Y := by
  apply (eq_orthogonal_iff_two_mul_finrank_eq hnd hY).2
  have := (eq_orthogonal_iff_two_mul_finrank_eq hnd hL.le).1 hL
  have := finrank_add_eq_of_isCompl hc
  omega

/-- For an alternating form on a finite-dimensional space, there are isotropic subspaces of every
dimension `r` with `2 * r ≤ dim V`; the form may be degenerate. For a nondegenerate form,
`LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal` shows that there are no others. -/
theorem IsAlt.exists_le_orthogonal_finrank_eq_of_two_mul_le (hB : B.IsAlt) {r : ℕ}
    (hr : 2 * r ≤ finrank K V) :
    ∃ U : Submodule K V, U ≤ B.orthogonal U ∧ finrank K U = r := by
  obtain ⟨L, -, hL⟩ := hB.exists_le_eq_orthogonal (bot_le : (⊥ : Submodule K V) ≤ _)
  have hLdim := finrank_le_two_mul_finrank_of_orthogonal_le hL.ge
  -- The span of the first `r` vectors of a basis of `L` is isotropic of dimension `r`.
  let b := finBasis K L
  let v : Fin r → V := fun i ↦ b (Fin.castLE (by omega) i)
  have hv : LinearIndependent K v :=
    (b.linearIndependent.comp _ (Fin.castLE_injective _)).map' L.subtype L.ker_subtype
  have hvL : span K (Set.range v) ≤ L := span_le.mpr (Set.range_subset_iff.mpr fun i ↦
      (b _).property)
  exact ⟨_, hvL.trans (hL.le.trans (orthogonal_le hvL)), by
    rw [finrank_span_eq_card hv, Fintype.card_fin]⟩

/-- **Isotropic bases extend to symplectic bases.** Let `B` be a nondegenerate alternating form on
a space of dimension `2 * (card ι + card κ)`. A basis `e` of an isotropic subspace, indexed by `ι`,
extends to a basis of the space indexed by `(ι ⊕ κ) ⊕ (ι ⊕ κ)` in which `B` has Gram matrix
`Matrix.J`; the vectors of `e` occupy the positions `Sum.inl (Sum.inl i)`. -/
theorem IsAlt.exists_basis_toMatrix_eq_J_inl_inl_eq (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {U : Submodule K V}
    (e : Basis ι K U) (hU : U ≤ B.orthogonal U)
    (hdim : 2 * (Fintype.card ι + Fintype.card κ) = finrank K V) :
    ∃ b : Basis ((ι ⊕ κ) ⊕ (ι ⊕ κ)) K V,
      toMatrix b B = Matrix.J (ι ⊕ κ) K ∧ ∀ i, b (Sum.inl (Sum.inl i)) = (e i : V) := by
  obtain ⟨L, hUL, hL⟩ := hB.exists_le_eq_orthogonal hU
  have hLdim := (eq_orthogonal_iff_two_mul_finrank_eq hnd hL.le).mp hL
  -- Read `U` inside `L` and choose a complement `C` of it there.
  let U' : Submodule K L := U.comap L.subtype
  let eU' : Basis ι K U' := e.map (comapSubtypeEquivOfLe hUL).symm
  obtain ⟨C, hC⟩ := U'.exists_isCompl
  have hCdim : finrank K C = Fintype.card κ := by
    have := finrank_add_eq_of_isCompl hC
    rw [finrank_eq_card_basis eU'] at this
    omega
  let c : Basis κ K C :=
    (finBasisOfFinrankEq K C hCdim).reindex (Fintype.equivFinOfCardEq rfl).symm
  -- A basis of `L` beginning with the basis of `U`, then the symplectic extension.
  let bL : Basis (ι ⊕ κ) K L := (eU'.prod c).map (prodEquivOfIsCompl U' C hC)
  obtain ⟨b, hbJ, hb⟩ := hB.exists_basis_toMatrix_eq_J_inl_eq hnd bL hL
  refine ⟨b, hbJ, fun i ↦ ?_⟩
  simp [hb, bL, eU', ← comapSubtypeEquivOfLe_apply_coe hUL]

/-- **The orthogonal of an isotropic subspace has an isotropic complement.** For a nondegenerate
alternating form on a finite-dimensional space over any field, of any characteristic, the
orthogonal `I^⊥` of an isotropic subspace `I` has a complement `I'` which is itself isotropic. -/
theorem IsAlt.exists_isCompl_orthogonal_le_orthogonal (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {I : Submodule K V} (hI : I ≤ B.orthogonal I) :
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

/-- **Isometries act transitively on isotropic subspaces of each dimension.** For a nondegenerate
alternating form on a finite-dimensional space, any two isotropic subspaces of the same dimension
are related by an isometry of the form. This is the totally isotropic case of Witt's extension
theorem; it holds in every characteristic, including two. -/
theorem IsAlt.exists_isometryEquiv_map_eq (hB : B.IsAlt) (hnd : B.Nondegenerate)
    {U₁ U₂ : Submodule K V} (h₁ : U₁ ≤ B.orthogonal U₁) (h₂ : U₂ ≤ B.orthogonal U₂)
    (h : finrank K U₁ = finrank K U₂) : ∃ g : B.IsometryEquiv B, U₁.map (g : V →ₗ[K] V) = U₂ := by
  -- Any linear isomorphism `U₁ ≃ U₂` preserves the form, which vanishes on both.
  let f := LinearEquiv.ofFinrankEq U₁ U₂ h
  obtain ⟨g, hg⟩ := hB.exists_isometryEquiv_extend hnd hB hnd rfl (U₂.subtype ∘ₗ f.toLinearMap)
    (U₂.injective_subtype.comp f.injective) fun x y => by
      simp [mem_orthogonal_iff.1 (h₂ (f y).property) _ (f x).property,
        mem_orthogonal_iff.1 (h₁ y.property) _ x.property]
  refine ⟨g, le_antisymm ?_ fun y hy => ⟨f.symm ⟨y, hy⟩, (f.symm ⟨y, hy⟩).property, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    simp [hg ⟨x, hx⟩]
  · simpa using hg (f.symm ⟨y, hy⟩)

end Field

end LinearMap.BilinForm
