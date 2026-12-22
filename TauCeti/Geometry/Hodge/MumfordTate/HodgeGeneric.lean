/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.GeneralLinear
public import TauCeti.Geometry.Hodge.MumfordTate.ComplexPoints
public import TauCeti.Geometry.Hodge.Polarization
public import TauCeti.Geometry.Hodge.Prod
import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.Alternating

/-!
# Hodge-generic polarized Hodge structures

A polarization of a pure rational Hodge structure `V` is preserved up to a scalar by the Deligne
torus, so the Mumford–Tate group `MT(V) ⊆ GL_V` is contained in the group of similitudes of the
polarization. The polarized Hodge structure is *Hodge generic* when the two are equal, as algebraic
groups over `ℚ`. In weight one, for `V = H¹(A, ℚ)`, this is the notion of a Hodge-generic polarized
complex abelian variety `A`: `MT(H¹(A, ℚ))` is the full group of symplectic similitudes.

The notion belongs to odd weight, where the polarization is alternating and its group of similitudes
is connected, and `TauCeti.Hodge.Polarization.IsHodgeGeneric` includes the condition that the weight
is odd. In even weight the group of similitudes of the symmetric form is too large to be a
Mumford–Tate group in general: in weight zero, for instance, `MT(V)` preserves the polarization, so
it contains no nontrivial scalars.

## Main declarations

* `TauCeti.Hodge.Polarization.gramMatrix`: the Gram matrix of the rational form of a polarization in
  a rational basis.
* `TauCeti.Hodge.Polarization.similitudeHopfIdeal_le_mumfordTateHopfIdeal`: the Mumford–Tate group
  consists of similitudes of the polarization.
* `TauCeti.Hodge.Polarization.IsHodgeGeneric`: Hodge-generic polarized Hodge structures.
* `TauCeti.Hodge.Polarization.isHodgeGeneric_iff` and
  `TauCeti.Hodge.Polarization.isHodgeGeneric_iff_of_Qint_eq_smul`: independence of the rational
  basis and of the scaling of the polarization.
* `TauCeti.Hodge.Polarization.isHodgeGeneric_iff_of_linearEquiv`: invariance under every rational
  Hodge isomorphism, whatever the two polarizations.
* `TauCeti.Hodge.Polarization.IsHodgeGeneric.exists_eq_smul_id`: rational Hodge endomorphisms of a
  Hodge-generic structure are scalars.
* `TauCeti.Hodge.Polarization.not_isHodgeGeneric_prod`: direct sums of nonzero structures are not
  Hodge generic.
* `TauCeti.Hodge.Polarization.isHodgeGeneric_iff_mumfordTateHopfIdeal_eq_bot`: in rank two,
  Hodge generic means `MT(V) = GL₂`.

## References

* D. Masser, U. Zannier, *Abelian varieties isogenous to no Jacobian*, §1, p. 637, the paragraph
  preceding Theorem 1.1.
* J. S. Milne, *Introduction to Shimura varieties*, §2, the aside after Definition 2.16, p. 31.
-/

public section

open CategoryTheory WithConv TauCeti.DeligneTorus TauCeti.GeneralLinear
open scoped TensorProduct Matrix

namespace TauCeti.Hodge

variable {Vℤ Vℚ Vℂ : Type*} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {n : ℤ} {d : ℕ}
variable {hℂ : IsBaseChange ℂ ιℂ} {hs : HodgeStructure hℂ n}

namespace Polarization

variable (P : Polarization hℂ hs) (hℚ : IsBaseChange ℚ ιℚ) (b : Module.Basis (Fin d) ℚ Vℚ)

/-- The **Gram matrix** of the rational form of a polarization in a rational basis. -/
noncomputable def gramMatrix : Matrix (Fin d) (Fin d) ℚ :=
  LinearMap.BilinForm.toMatrix b (hℚ.bilinForm P.Qint)

/-- The entries of the Gram matrix are the values of the rational form on basis vectors. -/
theorem gramMatrix_apply (i j : Fin d) :
    P.gramMatrix hℚ b i j = hℚ.bilinForm P.Qint (b i) (b j) := by
  rw [gramMatrix, LinearMap.BilinForm.toMatrix_apply]

/-- The Gram matrix is the matrix of the rational form. -/
theorem gramMatrix_def :
    P.gramMatrix hℚ b = LinearMap.BilinForm.toMatrix b (hℚ.bilinForm P.Qint) :=
  (rfl)

/-- The rational form of a polarization is nondegenerate, so its Gram matrix is invertible. -/
theorem isUnit_det_gramMatrix : IsUnit (P.gramMatrix hℚ b).det := by
  have h : (hℚ.bilinForm P.Qint).Nondegenerate := by
    rw [IsBaseChange.bilinForm_def]
    exact LinearMap.BilinForm.Nondegenerate.congr hℚ.equiv
      (P.isPolarization.nondegenerate.baseChange_of_isLocalization ℚ (nonZeroDivisors ℤ))
  exact isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp h)

/-- The Gram matrix of a polarization of odd weight is antisymmetric. -/
theorem transpose_gramMatrix_of_odd (hn : Odd n) :
    (P.gramMatrix hℚ b)ᵀ = -P.gramMatrix hℚ b := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, gramMatrix_apply, gramMatrix_apply]
  simpa using hℚ.bilinForm_apply_symm P.Qint (r := -1)
    (by simpa using P.isPolarization.eq_neg_of_odd hn) (b i) (b j)

/-- The Gram matrix of a polarization of odd weight is that of an alternating form. -/
theorem isAlt_toBilin'_gramMatrix (hn : Odd n) :
    (Matrix.toBilin' (P.gramMatrix hℚ b)).IsAlt := by
  intro x
  have h : x ⬝ᵥ P.gramMatrix hℚ b *ᵥ x = -(x ⬝ᵥ P.gramMatrix hℚ b *ᵥ x) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      P.transpose_gramMatrix_of_odd hℚ b hn, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  rw [Matrix.toBilin'_apply']
  exact self_eq_neg.mp h

/-- The complexification of the Gram matrix is the matrix of the complex form of the polarization
in the induced basis. -/
theorem map_gramMatrix : (P.gramMatrix hℚ b).map (algebraMap ℚ ℂ) =
    LinearMap.BilinForm.toMatrix (rationalBasis hℚ hℂ b) P.Q := by
  ext i j
  rw [Matrix.map_apply, gramMatrix_apply, LinearMap.BilinForm.toMatrix_apply, rationalBasis_apply,
    rationalBasis_apply, ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ,
    ← rationalToComplexLinearEquiv_one_tmul hℚ hℂ, P.Q_def,
    bilinForm_rationalToComplexLinearEquiv_one_tmul, eq_ratCast]

/-- **The Deligne torus acts by similitudes of a polarization**: a complex point `g` scales the
form by the character `(-n, -n)`, the `n`-th power of the inverse norm. -/
theorem Q_complexDeligneAction (g : WithConv (S →ₐ[ℝ] ℂ)) (x y : Vℂ) :
    P.Q (hs.complexDeligneAction g x) (hs.complexDeligneAction g y) =
      characterGroup ℂ (.ofAdd (-n, -n)) g * P.Q x y := by
  suffices h : P.Q.comp (hs.complexDeligneAction g) (hs.complexDeligneAction g) =
      (characterGroup ℂ (.ofAdd (-n, -n)) g : ℂ) • P.Q from LinearMap.congr_fun₂ h x y
  refine hs.addHom_ext_of_piece fun p x hx ↦ hs.addHom_ext_of_piece fun q y hy ↦ ?_
  rw [LinearMap.BilinForm.comp_apply, hs.complexDeligneAction_apply_of_mem g hx,
    hs.complexDeligneAction_apply_of_mem g hy, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, map_smul, LinearMap.smul_apply]
  by_cases hpq : p + q = n
  · have hpair : ((-n, -n) : ℤ × ℤ) = (-p, p - n) + (-q, q - n) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    rw [hpair, characterGroup_add_apply, Units.val_mul, smul_smul, mul_comm]
  · rw [P.Q_def, P.isPolarization.orthogonal_piece hpq hx hy, smul_zero, smul_zero, smul_zero]

/-- **The Mumford–Tate group of a polarized Hodge structure consists of similitudes** of the
polarization. -/
theorem similitudeHopfIdeal_le_mumfordTateHopfIdeal :
    similitudeHopfIdeal (P.gramMatrix hℚ b) ≤ hs.mumfordTateHopfIdeal hℚ b := by
  refine (hs.le_mumfordTateHopfIdeal_iff_forall_complexDelignePoint hℚ b).mpr fun g ↦ ?_
  refine (similitudeHopfIdeal_toIdeal_le_ker_iff (P.isUnit_det_gramMatrix hℚ b) _).mpr
    ⟨characterGroup ℂ (.ofAdd (-n, -n)) g, ?_⟩
  rw [HodgeStructureOn.map_genericMatrix_complexDelignePoint, map_gramMatrix,
    ← LinearMap.BilinForm.toMatrix_comp, ← map_smul]
  exact congrArg _ (LinearMap.ext₂ fun x y ↦ P.Q_complexDeligneAction g x y)

variable {V'ℤ V'ℚ V'ℂ : Type*} [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ]
  [AddCommGroup V'ℂ] [Module ℂ V'ℂ] {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
  {h'ℂ : IsBaseChange ℂ ι'ℂ} {hs' : HodgeStructure h'ℂ n}

/-! ### Hodge-generic polarized Hodge structures -/

/-- **Hodge-generic polarized Hodge structures.** A polarized rational Hodge structure `V` of odd
weight is Hodge generic when its Mumford–Tate group is the full group of similitudes of the rational
polarization: in some rational basis of `V`, equivalently in every one
(`TauCeti.Hodge.Polarization.isHodgeGeneric_iff`), the Mumford–Tate ideal is the ideal of the group
of similitudes of the Gram matrix. This is an equality of algebraic subgroups of `GL_V` over `ℚ`,
and it implies that every rational Hodge endomorphism of `V` is a scalar
(`TauCeti.Hodge.Polarization.IsHodgeGeneric.exists_eq_smul_id`).

In odd weight the polarization is alternating, and the group is that of symplectic similitudes. In
even weight the predicate is false by definition; the group of similitudes of a symmetric form is
not the right one to compare with there. In weight one, a polarized complex abelian variety `A` is
Hodge generic when `H¹(A)` is. The zero Hodge structure of odd weight is Hodge generic; for abelian
varieties one asks for positive dimension. -/
def IsHodgeGeneric : Prop :=
  Odd n ∧ ∃ (d : ℕ) (b : Module.Basis (Fin d) ℚ Vℚ),
    hs.mumfordTateHopfIdeal hℚ b = similitudeHopfIdeal (P.gramMatrix hℚ b)

variable {P hℚ}

/-- **Change of basis for Gram matrices.** -/
theorem transpose_toMatrix_mul_gramMatrix_mul_toMatrix {d' : ℕ}
    (b' : Module.Basis (Fin d') ℚ Vℚ) :
    (LinearMap.toMatrix b b' LinearMap.id)ᵀ * P.gramMatrix hℚ b' *
      LinearMap.toMatrix b b' LinearMap.id = P.gramMatrix hℚ b := by
  rw [gramMatrix_def, gramMatrix_def, ← LinearMap.BilinForm.toMatrix_comp,
    LinearMap.BilinForm.comp_id_id]

/-- A Hodge-generic structure has odd weight. -/
theorem IsHodgeGeneric.odd (h : P.IsHodgeGeneric hℚ) : Odd n :=
  h.1

/-- **Hodge genericity does not depend on the rational basis**: it can be tested in any one. -/
theorem isHodgeGeneric_iff : P.IsHodgeGeneric hℚ ↔
    Odd n ∧ hs.mumfordTateHopfIdeal hℚ b = similitudeHopfIdeal (P.gramMatrix hℚ b) := by
  refine ⟨fun ⟨hn, d', b', h⟩ ↦ ⟨hn, ?_⟩, fun ⟨hn, h⟩ ↦ ⟨hn, d, b, h⟩⟩
  obtain rfl : d' = d := by
    rw [← Module.finrank_eq_card_basis b' |>.trans (Fintype.card_fin d'),
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  let M : GL (Fin d') ℚ := ⟨LinearMap.toMatrix b b' LinearMap.id,
    LinearMap.toMatrix b' b LinearMap.id, by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id], by
      rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]⟩
  have hMT := HodgeStructureOn.mumfordTateHopfIdeal_eq_conjugate hℚ b hℚ b' (hs := hs) (hs' := hs)
    (LinearEquiv.refl ℚ Vℚ) (by
      rw [LinearEquiv.refl_toLinearMap, rationalMapToComplex_id]
      exact HodgeStructureOn.IsMorphism.id hs) M rfl
  have hG := similitudeHopfIdeal_conjugate (P.isUnit_det_gramMatrix hℚ b') M
  rw [show M.val = LinearMap.toMatrix b b' LinearMap.id from rfl,
    transpose_toMatrix_mul_gramMatrix_mul_toMatrix b b'] at hG
  rw [hMT, ← hG] at h
  exact le_antisymm ((HopfIdeal.conjugate_le_conjugate_iff _ _ _).mp h.le)
    ((HopfIdeal.conjugate_le_conjugate_iff _ _ _).mp h.ge)

/-- Hodge genericity depends on the polarization only up to a nonzero rational scalar. -/
theorem IsHodgeGeneric.of_bilinForm_eq_smul {P' : Polarization hℂ hs} (h : P.IsHodgeGeneric hℚ)
    {c : ℚ} (hc : c ≠ 0) (hP : hℚ.bilinForm P'.Qint = c • hℚ.bilinForm P.Qint) :
    P'.IsHodgeGeneric hℚ := by
  obtain ⟨hn, d, b, h⟩ := h
  refine ⟨hn, d, b, ?_⟩
  rw [h, gramMatrix_def P', hP, map_smul, ← gramMatrix_def,
    similitudeHopfIdeal_smul (P.isUnit_det_gramMatrix hℚ b) hc]

/-- **Scaling a polarization by a nonzero integer does not affect Hodge genericity.** -/
theorem isHodgeGeneric_iff_of_Qint_eq_smul {P' : Polarization hℂ hs} {a : ℤ} (ha : a ≠ 0)
    (hP : P'.Qint = a • P.Qint) : P'.IsHodgeGeneric hℚ ↔ P.IsHodgeGeneric hℚ := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have h : hℚ.bilinForm P'.Qint = (a : ℚ) • hℚ.bilinForm P.Qint := by
    rw [hP, IsBaseChange.bilinForm_smul, eq_intCast]
  exact ⟨fun hg ↦ hg.of_bilinForm_eq_smul (inv_ne_zero ha') (by rw [h, inv_smul_smul₀ ha']),
    fun hg ↦ hg.of_bilinForm_eq_smul ha' h⟩

/-- One direction of `TauCeti.Hodge.Polarization.isHodgeGeneric_iff_of_linearEquiv`, for bases with
the same Mumford–Tate ideal: a polarization whose similitudes contain the full group of symplectic
similitudes of another one is proportional to it. -/
private theorem IsHodgeGeneric.of_mumfordTateHopfIdeal_eq (h : P.IsHodgeGeneric hℚ)
    {P' : Polarization h'ℂ hs'} {h'ℚ : IsBaseChange ℚ ι'ℚ} (b' : Module.Basis (Fin d) ℚ V'ℚ)
    (hMT : hs'.mumfordTateHopfIdeal h'ℚ b' = hs.mumfordTateHopfIdeal hℚ b) :
    P'.IsHodgeGeneric h'ℚ := by
  obtain ⟨hn, h⟩ := (isHodgeGeneric_iff b).mp h
  have hle := P'.similitudeHopfIdeal_le_mumfordTateHopfIdeal h'ℚ b'
  rw [hMT, h] at hle
  obtain ⟨c, hc, hcG⟩ := exists_eq_smul_of_similitudeHopfIdeal_le (P.isUnit_det_gramMatrix hℚ b)
    (P.isAlt_toBilin'_gramMatrix hℚ b hn) (P'.isUnit_det_gramMatrix h'ℚ b') hle
  exact ⟨hn, d, b', by rw [hMT, h, hcG, similitudeHopfIdeal_smul (P.isUnit_det_gramMatrix hℚ b) hc]⟩

/-- **Hodge genericity is invariant under rational Hodge isomorphisms**, with no compatibility
between the two polarizations. In weight one this is the invariance of Hodge genericity of polarized
abelian varieties under isogeny, including a change of polarization: an isogeny induces a rational
Hodge isomorphism on `H¹`. The full group of symplectic similitudes has a single invariant line of
similitude forms, so the two polarizations are automatically proportional. -/
theorem isHodgeGeneric_iff_of_linearEquiv (P : Polarization hℂ hs) (P' : Polarization h'ℂ hs')
    (hℚ : IsBaseChange ℚ ιℚ) (h'ℚ : IsBaseChange ℚ ι'ℚ) (f : Vℚ ≃ₗ[ℚ] V'ℚ)
    (hf : HodgeStructureOn.IsMorphism hs hs' (rationalMapToComplex hℚ hℂ h'ℚ h'ℂ f.toLinearMap)) :
    P.IsHodgeGeneric hℚ ↔ P'.IsHodgeGeneric h'ℚ := by
  have hMT {d : ℕ} (b : Module.Basis (Fin d) ℚ Vℚ) :
      hs'.mumfordTateHopfIdeal h'ℚ (b.map f) = hs.mumfordTateHopfIdeal hℚ b := by
    rw [HodgeStructureOn.mumfordTateHopfIdeal_eq_conjugate hℚ b h'ℚ (b.map f) f hf 1 (by
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply]), map_one,
      HopfIdeal.conjugate_one]
  refine ⟨fun ⟨hn, d, b, h⟩ ↦ ?_, fun ⟨hn, d, b', h⟩ ↦ ?_⟩
  · exact IsHodgeGeneric.of_mumfordTateHopfIdeal_eq b ⟨hn, d, b, h⟩ _ (hMT b)
  · have hb' : (b'.map f.symm).map f = b' := Module.Basis.eq_of_apply_eq fun i ↦ by simp
    exact IsHodgeGeneric.of_mumfordTateHopfIdeal_eq b' ⟨hn, d, b', h⟩ (b'.map f.symm)
      (by rw [← hMT, hb'])

/-- **Hodge genericity does not depend on the polarization**: it is a property of the underlying
polarizable rational Hodge structure. -/
theorem isHodgeGeneric_iff_isHodgeGeneric (P P' : Polarization hℂ hs) (hℚ : IsBaseChange ℚ ιℚ) :
    P.IsHodgeGeneric hℚ ↔ P'.IsHodgeGeneric hℚ :=
  isHodgeGeneric_iff_of_linearEquiv P P' hℚ hℚ (LinearEquiv.refl ℚ Vℚ) (by
    rw [LinearEquiv.refl_toLinearMap, rationalMapToComplex_id]
    exact HodgeStructureOn.IsMorphism.id hs)

/-- **A Hodge-generic structure has only scalar rational Hodge endomorphisms.** -/
theorem IsHodgeGeneric.exists_eq_smul_id (h : P.IsHodgeGeneric hℚ) (f : Vℚ →ₗ[ℚ] Vℚ)
    (hf : HodgeStructureOn.IsMorphism hs hs (rationalMapToComplex hℚ hℂ hℚ hℂ f)) :
    ∃ c : ℚ, f = c • LinearMap.id := by
  obtain ⟨hn, d, b, h⟩ := h
  have hle := HodgeStructureOn.centralizerHopfIdeal_le_mumfordTateHopfIdeal hℚ b hs f hf
  rw [h] at hle
  obtain ⟨c, hc⟩ := mem_range_scalar_of_centralizerHopfIdeal_le (P.isUnit_det_gramMatrix hℚ b)
    (P.isAlt_toBilin'_gramMatrix hℚ b hn) hle
  refine ⟨c, (LinearMap.toMatrix b b).injective ?_⟩
  rw [← hc, map_smul, LinearMap.toMatrix_id, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- **A direct sum of two nonzero polarized Hodge structures is never Hodge generic**: the
projection onto a summand is a rational Hodge endomorphism which is not scalar. In weight one, a
product of two nonzero polarized abelian varieties is not Hodge generic. -/
theorem not_isHodgeGeneric_prod [Nontrivial Vℚ] [Nontrivial V'ℚ]
    (P : Polarization hℂ hs) (P' : Polarization h'ℂ hs') (hℚ : IsBaseChange ℚ ιℚ)
    (h'ℚ : IsBaseChange ℚ ι'ℚ) :
    ¬ (P.prod P').IsHodgeGeneric (IsBaseChange.prodMap ιℚ ι'ℚ hℚ h'ℚ) := by
  intro h
  obtain ⟨c, hc⟩ := h.exists_eq_smul_id (LinearMap.inl ℚ Vℚ V'ℚ ∘ₗ LinearMap.fst ℚ Vℚ V'ℚ) (by
    rw [rationalMapToComplex_comp _ _ hℚ hℂ _ _, rationalMapToComplex_fst hℚ hℂ h'ℚ h'ℂ,
      rationalMapToComplex_inl hℚ hℂ h'ℚ h'ℂ]
    refine ⟨fun x ↦ ?_, fun p ↦ ?_⟩
    · simp [latticeConjugation_prodMap_toEquiv_apply hℂ h'ℂ]
    · rintro _ ⟨x, hx, rfl⟩
      rw [HodgeStructureOn.prod_F] at hx ⊢
      exact Submodule.mem_prod.mpr ⟨(Submodule.mem_prod.mp hx).1, zero_mem _⟩)
  obtain ⟨x, hx⟩ := exists_ne (0 : Vℚ)
  obtain ⟨y, hy⟩ := exists_ne (0 : V'ℚ)
  have h1 := LinearMap.congr_fun hc (x, 0)
  have h2 := LinearMap.congr_fun hc (0, y)
  simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.inl_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Prod.smul_mk, Prod.mk.injEq, smul_zero, true_and] at h1 h2
  rcases smul_eq_zero.mp h2.symm with rfl | h0
  · exact hx (by simpa using h1)
  · exact hy h0

/-- **Rank two.** Every invertible matrix of size two is a similitude of an alternating form, but
not of a symmetric one, so a polarized Hodge structure of rank two is Hodge generic exactly when its
Mumford–Tate group is all of `GL₂`. -/
theorem isHodgeGeneric_iff_mumfordTateHopfIdeal_eq_bot (b : Module.Basis (Fin 2) ℚ Vℚ) :
    P.IsHodgeGeneric hℚ ↔ hs.mumfordTateHopfIdeal hℚ b = ⊥ := by
  have hG := P.isUnit_det_gramMatrix hℚ b
  rw [isHodgeGeneric_iff b]
  refine ⟨fun ⟨hn, h⟩ ↦ h.trans
    ((similitudeHopfIdeal_eq_bot_iff hG).mpr (P.transpose_gramMatrix_of_odd hℚ b hn)), fun h ↦ ?_⟩
  have hbot : similitudeHopfIdeal (P.gramMatrix hℚ b) = ⊥ :=
    le_bot_iff.mp (h ▸ P.similitudeHopfIdeal_le_mumfordTateHopfIdeal hℚ b)
  refine ⟨Int.not_even_iff_odd.mp fun hn ↦ hG.ne_zero ?_, h.trans hbot.symm⟩
  -- in even weight the Gram matrix is symmetric, and it would be antisymmetric as well
  have hsymm : (P.gramMatrix hℚ b)ᵀ = P.gramMatrix hℚ b := by
    ext i j
    rw [Matrix.transpose_apply, gramMatrix_apply, gramMatrix_apply]
    simpa using hℚ.bilinForm_apply_symm P.Qint (r := 1)
      (by simpa using P.isPolarization.symm_of_even hn) (b i) (b j)
  have hneg := hsymm.symm.trans ((similitudeHopfIdeal_eq_bot_iff hG).mp hbot)
  have hzero : P.gramMatrix hℚ b = 0 := by
    ext i j
    exact self_eq_neg.mp (congrFun₂ hneg i j)
  rw [hzero, Matrix.det_zero]

end Polarization

end TauCeti.Hodge
