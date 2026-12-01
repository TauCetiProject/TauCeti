/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete

/-!
# Short isotropic subspaces of adelically framed Hermitian spaces

The Hermitian pairing of lattice vectors is integral at the finite places. At each infinite
place its norm is bounded by the product of their Euclidean lengths, even for indefinite
signs. Thus two sufficiently short lattice vectors are orthogonal. Applied to initial segments
of a short basis, this produces an isotropic subspace and a short spanning family of its
orthogonal complement, as needed to estimate unipotent radicals in the cusp.

The short-frame step is that of `New.Space.exists_cuspFrame` in
[`Lib/Adelic/AutomorphicForms/Cuspidality.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/Cuspidality.lean
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- In a chosen complex embedding, the Hermitian pairing is the signed dot product of the
coordinates in the inverse archimedean frame. -/
theorem embedding_star_dotProduct_gram_mulVec (w : InfinitePlace E) (x y : ι → E) :
    w.embedding (star x ⬝ᵥ (V.gram *ᵥ y)) =
      ∑ i, star (V.archCoords x (i, w)) * ((s i : ℤ) : ℂ) * V.archCoords y (i, w) := by
  let f := algebraMap E (InfiniteAdeleRing E)
  let A := V.frame.1
  let u (z : ι → E) := (↑A⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (f ∘ z)
  have hu (z : ι → E) : (A : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ u z = f ∘ z := by
    dsimp only [u]
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hpair : f (star x ⬝ᵥ (V.gram *ᵥ y)) =
      star (u x) ⬝ᵥ ((diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) *ᵥ u y) := by
    have hstar : f ∘ star x = star (f ∘ x) := funext fun i ↦ algebraMap_star_comm (x i)
    have hmap : f ∘ (V.gram *ᵥ y) = V.gram.map f *ᵥ (f ∘ y) :=
      funext fun i ↦ f.map_mulVec _ _ i
    rw [RingHom.map_dotProduct, hstar, hmap, ← hu x, ← hu y,
      ← star_dotProduct_conjTranspose_mul_mul_mulVec, ← star_eq_conjTranspose]
    exact congrArg (fun G : Matrix ι ι (InfiniteAdeleRing E) ↦ star (u x) ⬝ᵥ (G *ᵥ u y))
      V.star_mul_gram_mul_fst
  let φ := (InfinitePlace.Completion.extensionEmbedding w).comp (Pi.evalRingHom _ w)
  have hφ (z : InfiniteAdeleRing E) : φ z = InfinitePlace.Completion.extensionEmbedding w (z w) :=
    (rfl)
  have hemb (a : E) : φ (f a) = w.embedding a := by
    simp [hφ, f]
  rw [← hemb, hpair, RingHom.map_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, mulVec_diagonal, map_mul, map_intCast]
  simp only [hφ, Pi.star_apply, InfiniteAdeleRing.extensionEmbedding_star_apply,
    starRingEnd_apply, archCoords_apply, u, f, A, mul_assoc]

/-- The absolute value of a Hermitian pairing at any infinite place is at most the product of
both Euclidean lengths in the adelic frame. No definiteness assumption is required. -/
theorem norm_embedding_star_dotProduct_gram_mulVec_le (w : InfinitePlace E) (x y : ι → E) :
    ‖w.embedding (star x ⬝ᵥ (V.gram *ᵥ y))‖ ≤ V.vectorLength x * V.vectorLength y := by
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦
    star ((s i : ℤ) : ℂ) * V.archCoords x (i, w)
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ V.archCoords y (i, w)
  have hsign (i : ι) : ‖((s i : ℤ) : ℂ)‖ = 1 := by
    simpa [Complex.norm_intCast, Int.norm_eq_abs] using Int.norm_coe_units (s i)
  classical
  have hslice (z : ι → E) :
      Real.sqrt (∑ i, ‖V.archCoords z (i, w)‖ ^ 2) ≤ V.vectorLength z := by
    rw [V.vectorLength_def, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum_of_injOn (fun i ↦ (i, w))
      (fun _ _ _ _ e ↦ congrArg Prod.fst e) (Finset.subset_univ _) (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ sq_nonneg _)
  have hu : ‖u‖ ≤ V.vectorLength x := by
    simpa only [EuclideanSpace.norm_eq, u, norm_mul, norm_star, hsign, one_mul] using hslice x
  have hv : ‖v‖ ≤ V.vectorLength y := by
    simpa only [EuclideanSpace.norm_eq, v] using hslice y
  rw [V.embedding_star_dotProduct_gram_mulVec]
  have hinner : inner ℂ u v =
      ∑ i, star (V.archCoords x (i, w)) * ((s i : ℤ) : ℂ) * V.archCoords y (i, w) := by
    simp only [PiLp.inner_apply, u, v, RCLike.inner_apply, starRingEnd_apply, star_mul, star_star]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← hinner]
  exact (norm_inner_le_norm u v).trans
    (mul_le_mul hu hv (norm_nonneg _) (V.vectorLength_nonneg _))

/-- Two lattice vectors whose lengths have product strictly less than one are orthogonal. -/
theorem star_dotProduct_gram_mulVec_eq_zero_of_vectorLength_mul_lt_one {x y : ι → E}
    (hx : x ∈ V.lattice) (hy : y ∈ V.lattice) (hxy : V.vectorLength x * V.vectorLength y < 1) :
    star x ⬝ᵥ (V.gram *ᵥ y) = 0 := by
  apply GlobalNumberFields.eq_zero_of_forall_norm_lt_one_of_mem_integralAdeles
  · intro w
    have he := (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero (InfinitePlace.Completion.extensionEmbedding w))
    rw [← he, AdeleRing.algebraMap_fst_apply, InfinitePlace.Completion.extensionEmbedding_coe]
    exact (V.norm_embedding_star_dotProduct_gram_mulVec_le w x y).trans_lt hxy
  · rw [AdeleRing.algebraMap_snd_def, ← V.finiteForm_algebraMap]
    exact V.finiteForm_mem_integralAdeles 1 ((V.mem_finiteLattice_one_iff x).2 hx)
      ((V.mem_finiteLattice_one_iff y).2 hy)

/-- The conjugate-linear-in-the-first-variable form of the rational Gram matrix. -/
noncomputable def gramForm : (ι → E) →ₗ⋆[E] (ι → E) →ₗ[E] E :=
  LinearMap.comp V.gram.toBilin' (starLinearEquiv E).toLinearMap

/-- The rational pairing is computed using the Gram matrix. -/
@[simp] theorem gramForm_apply (x y : ι → E) :
    V.gramForm x y = star x ⬝ᵥ (V.gram *ᵥ y) := by
  simp [gramForm, Matrix.toBilin'_apply']

/-- Swapping the two vectors conjugates the pairing. -/
theorem star_gramForm (x y : ι → E) : star (V.gramForm x y) = V.gramForm y x := by
  simp only [gramForm_apply]
  exact V.isHermitian_gram.star_dotProduct_mulVec_comm x y

/-- The second span is the orthogonal complement of the first if the two independent families have
complementary sizes and all cross-products of lengths are less than one. The families may share
vectors. -/
theorem span_range_eq_orthogonalBilin_of_short {a c : Type*} [Fintype a] [Fintype c]
    {x : a → ι → E} {y : c → ι → E} (hx : LinearIndependent E x) (hy : LinearIndependent E y)
    (hcard : Fintype.card a + Fintype.card c = Fintype.card ι)
    (hxL : ∀ i, x i ∈ V.lattice) (hyL : ∀ j, y j ∈ V.lattice)
    (hlen : ∀ i j, V.vectorLength (x i) * V.vectorLength (y j) < 1) :
    Submodule.span E (Set.range y) =
      (Submodule.span E (Set.range x)).orthogonalBilin V.gramForm := by
  have hle : Submodule.span E (Set.range y) ≤
      (Submodule.span E (Set.range x)).orthogonalBilin V.gramForm := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    apply (Submodule.mem_orthogonalBilin_span (B := V.gramForm)).2
    rintro _ ⟨i, rfl⟩
    rw [V.gramForm_apply]
    exact V.star_dotProduct_gram_mulVec_eq_zero_of_vectorLength_mul_lt_one
      (hxL i) (hyL j) (hlen i j)
  apply Submodule.eq_of_le_of_finrank_le hle
  let e : (ι → E) ≃ₗ⋆[E] (ι → E) := starLinearEquiv E
  let A := Submodule.span E (Set.range x)
  have heq : A.orthogonalBilin V.gramForm = V.gram.toBilin'.orthogonal (A.map e.toLinearMap) := by
    simpa only [gramForm, e, LinearMap.BilinForm.orthogonal] using
      (Submodule.orthogonalBilin_map (B := V.gram.toBilin') A e.toLinearMap).symm
  have hdim := (Submodule.equivMapOfInjective e.toLinearMap e.injective A).finrank_eqₛₗ
  have hnd : V.gram.toBilin'.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr
      ((V.gram.isUnit_iff_isUnit_det.mp V.isUnit_gram).ne_zero)
  have hperp := (congrArg (fun S : Submodule E (ι → E) ↦ Module.finrank E S) heq).trans
    (LinearMap.BilinForm.finrank_orthogonal hnd _)
  rw [hperp, ← hdim, finrank_span_eq_card hx, finrank_span_eq_card hy]
  simp [← hcard]

/-- Pair the first `n + 1` lengths in reverse order. If all paired products exceed `δ`, then
multiplying them and the product of the shortest and longest lengths bounds the smallness
parameter from below. -/
private theorem exists_short_complementary_prefix {n : ℕ} (b : Module.Basis (Fin (n + 2)) E (ι → E))
    (hs : Monotone (V.vectorLength ∘ b)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < δ ^ (n + 3)) :
    ∃ i : Fin (n + 1), i ≤ i.rev ∧
      V.vectorLength (b i.castSucc) * V.vectorLength (b i.rev.castSucc) < δ := by
  let a := V.vectorLength ∘ b
  by_contra! h
  have hpair (i : Fin (n + 1)) : δ ≤ a i.castSucc * a i.rev.castSucc := by
    rcases le_total i i.rev with hi | hi
    · exact h i hi
    · simpa only [a, Function.comp_apply, Fin.rev_rev, mul_comm] using
        h i.rev (by simpa only [Fin.rev_rev] using hi)
  have hp : δ ^ (n + 1) ≤ (∏ i : Fin (n + 1), a i.castSucc) ^ 2 := by
    have H := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hδ) (fun i _ ↦ hpair i)
    have hr : (∏ i : Fin (n + 1), a i.rev.castSucc) = ∏ i : Fin (n + 1), a i.castSucc :=
      Equiv.prod_comp Fin.revPerm (fun i : Fin (n + 1) ↦ a i.castSucc)
    simpa [Finset.prod_mul_distrib, hr, pow_two] using H
  have hends : δ ≤ a 0 * a (Fin.last (n + 1)) := by
    refine (hpair 0).trans ?_
    simpa only [a, Function.comp_apply, Fin.castSucc_zero] using
      mul_le_mul_of_nonneg_left (hs (Fin.castSucc_lt_last (0 : Fin (n + 1)).rev).le)
        (V.vectorLength_nonneg (b 0))
  apply hsmall.not_ge
  calc
    δ ^ (n + 3) = δ ^ 2 * δ ^ (n + 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ (a 0 * a (Fin.last (n + 1))) ^ 2 * (∏ i : Fin (n + 1), a i.castSucc) ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ hδ hends _) hp (by positivity) (sq_nonneg _)
    _ = (a 0 * ∏ i, a i) ^ 2 := by rw [Fin.prod_univ_castSucc a, ← mul_pow]; ring

/-- The two short prefixes span a nonzero isotropic subspace and its orthogonal complement. -/
private theorem exists_short_isotropic_prefix {n : ℕ} (b : Module.Basis (Fin (n + 2)) E (ι → E))
    (hb : ∀ i, b i ∈ V.lattice) (hs : Monotone (V.vectorLength ∘ b))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < δ ^ (n + 3)) :
    ∃ i : Fin (n + 1), i ≤ i.rev ∧
      V.vectorLength (b i.castSucc) * V.vectorLength (b i.rev.castSucc) < δ ∧
      (Submodule.span E (b '' Set.Iic i.castSucc)).orthogonalBilin V.gramForm =
        Submodule.span E (b '' Set.Iic i.rev.castSucc) := by
  obtain ⟨i, hi, hshort⟩ := V.exists_short_complementary_prefix b hs hδ hsmall
  refine ⟨i, hi, hshort, ?_⟩
  let e (j : Fin (n + 1)) : Fin (j.val + 1) ↪ Fin (n + 2) := Fin.castLEEmb (by omega)
  have he (j : Fin (n + 1)) : Set.range (e j) = Set.Iic j.castSucc := by
    ext k
    constructor
    · rintro ⟨l, rfl⟩
      exact Nat.le_of_lt_succ l.isLt
    · intro hk
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, Fin.ext rfl⟩
  simp_rw [← he, ← Set.range_comp]
  have hcard : Fintype.card (Fin (i.val + 1)) + Fintype.card (Fin (i.rev.val + 1)) =
      Fintype.card ι := by
    have hn : Fintype.card ι = n + 2 := by simpa using Module.finrank_eq_card_basis b
    rw [Fintype.card_fin, Fintype.card_fin, hn, Fin.val_rev]
    omega
  refine (V.span_range_eq_orthogonalBilin_of_short
    (b.linearIndependent.comp _ (e i).injective) (b.linearIndependent.comp _ (e i.rev).injective)
    hcard (fun j ↦ hb _) (fun j ↦ hb _) fun j k ↦ ?_).symm
  exact (mul_le_mul (hs (Nat.le_of_lt_succ j.isLt)) (hs (Nat.le_of_lt_succ k.isLt))
    (V.vectorLength_nonneg _) (V.vectorLength_nonneg _)).trans_lt (hshort.trans_le hδ₁)

/-- If a rational lattice basis is ordered by length and its first length times the product of
all its lengths is sufficiently small, there is a nonzero totally isotropic subspace `A`.
Both `A` and its orthogonal complement are spanned by lattice vectors, with length bounds
whose product is strictly less than `δ`. -/
theorem exists_short_isotropic_subspace {n : ℕ} (b : Module.Basis (Fin (n + 2)) E (ι → E))
    (hb : ∀ i, b i ∈ V.lattice) (hs : Monotone (V.vectorLength ∘ b))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : (V.vectorLength (b 0) * ∏ j, V.vectorLength (b j)) ^ 2 < δ ^ (n + 3)) :
    ∃ (A : Submodule E (ι → E)) (r R : ℝ), A ≠ ⊥ ∧ A ≤ A.orthogonalBilin V.gramForm ∧
      r * R < δ ∧
      Submodule.span E {x ∈ A | x ∈ V.lattice ∧ V.vectorLength x ≤ r} = A ∧
      Submodule.span E {x ∈ A.orthogonalBilin V.gramForm | x ∈ V.lattice ∧ V.vectorLength x ≤ R} =
        A.orthogonalBilin V.gramForm := by
  obtain ⟨i, hi, hshort, hperp⟩ := V.exists_short_isotropic_prefix b hb hs hδ hδ₁ hsmall
  let A (j : Fin (n + 1)) := Submodule.span E (b '' Set.Iic j.castSucc)
  have hspan (j : Fin (n + 1)) :
      Submodule.span E
        {x ∈ A j | x ∈ V.lattice ∧ V.vectorLength x ≤ V.vectorLength (b j.castSucc)} = A j := by
    refine le_antisymm (Submodule.span_le.mpr fun _ h ↦ h.1) (Submodule.span_mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨Submodule.subset_span ⟨k, hk, rfl⟩, hb k, hs hk⟩
  refine ⟨A i, _, _, ?_, ?_, hshort, hspan i, ?_⟩
  · intro hn
    have hmem : b 0 ∈ A i := Submodule.subset_span ⟨0, Fin.zero_le _, rfl⟩
    rw [hn] at hmem
    exact b.ne_zero 0 (by simpa using hmem)
  · rw [hperp]
    exact Submodule.span_mono
      (Set.image_mono (Set.Iic_subset_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr hi)))
  · rw [hperp]
    exact hspan i.rev

end TauCeti.FramedHermitianSpace
