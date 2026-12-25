/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
import TauCeti.Data.Matrix.Block
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact

/-!
# The coefficient along a frame with one more column

Let `V` be a hermitian space over a CM field `E` with an adelic frame, `D` a rational isotropic
splitting of `V` with frame `k`, and `u` a column of the core of `D`. Let `A` and `C` be splittings
of `V` with frames `ι u` and `(ι u, k)`; so `u` is isotropic. For `f` continuous and left invariant
under the rational points, this file computes the Fourier coefficient of `f` along `C` at the block
diagonal matrix `0 ⊕ T`: it is the mean, over the centre of the unipotent radical of `A`, of the
partial mean `f⁺` along `u`. The coefficient is also invariant under the rational points of that
radical.

## Main results

* `TauCeti.IsotropicSplitting.centerCoeff_fromBlocks_eq_quotientMean_partialMean`:
  `f_{C, 0 ⊕ T}(g) = mean over z ∈ 𝔸 / E of f⁺(z_A(z) g)`.
* `TauCeti.IsotropicSplitting.centerCoeff_fromBlocks_adelicUnipotent_map_mul`:
  `f_{C, 0 ⊕ T}(n g) = f_{C, 0 ⊕ T}(g)` for the rational unipotent elements `n` of `A`.

## Attribution

The formula is `New.Space.Splitting.borderedCentreCoeff_eq_quotMean` in
`src/Lib/SiegelWeil/SingularForms/CentreCoefficients.lean` of
leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0), which descends from
grh-lean (https://github.com/lsernau/grh-lean).
There `C` is the composite of `A` with a splitting of its core. The invariance under rational
unipotent elements is a step of `New.Space.Splitting.borderedCentreCoeff_radicalElement_mul` in the
same file.
-/

public section

noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ n₁ n₂ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {V₁ : FramedHermitianSpace E s₁} {V₂ : FramedHermitianSpace E s₂}

/-! ### The coefficient along a frame with one more column

The mean over `M` of the coefficient along the frame `(ι u, k)` is an iterated mean over the blocks
`M₁₁`, `M₂₁* - M₁₂` and `M₂₂` of `M`. -/

/-- Adelic matrices, given by their archimedean and finite components. -/
private abbrev AdelicMatrix (E : Type*) [Field E] [NumberField E] (m k : Type*) :=
  Matrix m k (InfiniteAdeleRing E) × Matrix m k 𝔸ᶠ[E]

variable (E p) in
/-- The blocks `M₁₁`, `M₂₁* - M₁₂` and `M₂₂` of an adelic matrix `M`. -/
private def skewBlocks : AdelicMatrix E (Unit ⊕ p) (Unit ⊕ p) →+
    AdelicMatrix E Unit Unit × AdelicMatrix E Unit p × AdelicMatrix E p p :=
  AddMonoidHom.mk' (fun M ↦ ((M.1.toBlocks₁₁, M.2.toBlocks₁₁),
    (M.1.toBlocks₂₁ᴴ - M.1.toBlocks₁₂, M.2.toBlocks₂₁ᴴ - M.2.toBlocks₁₂),
    (M.1.toBlocks₂₂, M.2.toBlocks₂₂))) fun M N ↦ by
      ext <;> simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, add_sub_add_comm]

omit [Fintype p] [DecidableEq p] in
private theorem skewBlocks_apply (M : AdelicMatrix E (Unit ⊕ p) (Unit ⊕ p)) :
    skewBlocks E p M = ((M.1.toBlocks₁₁, M.2.toBlocks₁₁),
      (M.1.toBlocks₂₁ᴴ - M.1.toBlocks₁₂, M.2.toBlocks₂₁ᴴ - M.2.toBlocks₁₂),
      (M.1.toBlocks₂₂, M.2.toBlocks₂₂)) := by
  rw [skewBlocks, AddMonoidHom.mk'_apply]

omit [Fintype p] [DecidableEq p] in
private theorem continuous_skewBlocks : Continuous (skewBlocks E p) := by
  simp only [funext skewBlocks_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
  fun_prop

omit [Fintype p] [DecidableEq p] in
private theorem skewBlocks_fromBlocks
    (x : AdelicMatrix E Unit Unit × AdelicMatrix E Unit p × AdelicMatrix E p p) :
    skewBlocks E p (fromBlocks x.1.1 (-x.2.1.1) 0 x.2.2.1, fromBlocks x.1.2 (-x.2.1.2) 0 x.2.2.2) =
      x := by
  simp [skewBlocks_apply]

omit [NumberField E] [IsCMField E] [Fintype p] [DecidableEq p] in
/-- The block `q₂₁* - q₁₂` commutes with extension of scalars. -/
private theorem map_skew_toBlocks [StarRing E] {R : Type*} [CommRing R] [StarRing R] [Algebra E R]
    [StarModule E R] (q : Matrix (Unit ⊕ p) (Unit ⊕ p) E) :
    (q.toBlocks₂₁ᴴ - q.toBlocks₁₂).map (algebraMap E R) =
      (q.map (algebraMap E R)).toBlocks₂₁ᴴ - (q.map (algebraMap E R)).toBlocks₁₂ := by
  rw [Matrix.map_sub _ (map_sub _), conjTranspose_map _ fun x ↦ algebraMap_star_comm x,
    toBlocks₂₁_map, toBlocks₁₂_map]

omit [Fintype p] [DecidableEq p] in
/-- The blocks of the matrices over `E` are the triples of matrices over `E`. -/
private theorem map_skewBlocks_principalMatrixProdSubgroup :
    (principalMatrixProdSubgroup E (Unit ⊕ p) (Unit ⊕ p)).map (skewBlocks E p) =
      (principalMatrixProdSubgroup E Unit Unit).prod
        ((principalMatrixProdSubgroup E Unit p).prod (principalMatrixProdSubgroup E p p)) := by
  refine le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun M hM ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hM
    rw [AddSubgroup.mem_comap, skewBlocks_apply, AddSubgroup.mem_prod, AddSubgroup.mem_prod]
    exact ⟨(mem_principalMatrixProdSubgroup E).mpr
        ⟨q.toBlocks₁₁, by simp only [toBlocks₁₁_map]⟩,
      (mem_principalMatrixProdSubgroup E).mpr
        ⟨q.toBlocks₂₁ᴴ - q.toBlocks₁₂, by simp only [map_skew_toBlocks]⟩,
      (mem_principalMatrixProdSubgroup E).mpr
        ⟨q.toBlocks₂₂, by simp only [toBlocks₂₂_map]⟩⟩
  · obtain ⟨x₁, x₂, x₃⟩ := x
    simp only [AddSubgroup.mem_prod, mem_principalMatrixProdSubgroup] at hx
    obtain ⟨⟨z, rfl⟩, ⟨β, rfl⟩, N, rfl⟩ := hx
    refine ⟨_, (mem_principalMatrixProdSubgroup E).mpr ⟨fromBlocks z (-β) 0 N, rfl⟩, ?_⟩
    rw [← skewBlocks_fromBlocks (E := E) (p := p) ((z.map _, z.map _), (β.map _, β.map _),
      (N.map _, N.map _))]
    simp [fromBlocks_map, Matrix.map_neg]

variable (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ} (hj : star (j : E) = -j)
  {u : Matrix n₀ Unit E} {A : IsotropicSplitting V.gram V₁.gram Unit}
  {C : IsotropicSplitting V.gram V₂.gram (Unit ⊕ p)} (hA : A.k = D.ι * u)
  (hC : C.k = fromCols (D.ι * u) D.k) {f : adelicUnitaryGroup E s → ℂ}
  (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) (hf : Continuous f)
include hA hC hΓ hf

/-- **The coefficient at `0 ⊕ T` is a mean of partial means.** Let `u` be a column of the core of
`D`, and let `A` and `C` be splittings of the same space with frames `ι u` and `(ι u, k)`. For `f`
continuous and left invariant under the rational points, the coefficient of `f` along `C` at the
block diagonal matrix `0 ⊕ T` is the mean over `z ∈ 𝔸 / E` of `f⁺(z_A(z) g)`, where `f⁺` is the
partial mean along `u`. -/
theorem centerCoeff_fromBlocks_eq_quotientMean_partialMean (T : Matrix p p E)
    (g : adelicUnitaryGroup E s) :
    C.centerCoeff (fromBlocks 0 0 0 T) f g =
      (principalMatrixProdSubgroup E Unit Unit).quotientMean fun z ↦
        D.partialMean hj u T f (A.adelicCenter z * g) := by
  -- the integrand, as a function of the three blocks
  let F (x : AdelicMatrix E Unit Unit × AdelicMatrix E Unit p × AdelicMatrix E p p) : ℂ :=
    (adeleAddChar E (matrixProdTracePairing T x.2.2) : ℂ) *
      f (D.adelicCenter x.2.2 * (D.adelicLineShift hj u x.2.1 * (A.adelicCenter x.1 * g)))
  have hF (M : AdelicMatrix E (Unit ⊕ p) (Unit ⊕ p)) :
      (adeleAddChar E (matrixProdTracePairing (fromBlocks 0 0 0 T) M) : ℂ) *
        f (C.adelicCenter M * g) = F (skewBlocks E p M) := by
    simp only [F, skewBlocks_apply, matrixProdTracePairing_fromBlocks_zero_zero_zero,
      D.adelicCenter_eq_mul_adelicLineShift_mul hj hA hC M, mul_assoc]
  have hcont : Continuous F := by
    refine ((continuous_coe_adeleAddChar_matrixProdTracePairing T).comp
      (continuous_snd.comp continuous_snd)).mul (hf.comp ?_)
    exact (D.continuous_adelicCenter.comp (continuous_snd.comp continuous_snd)).mul
      (((D.continuous_adelicLineShift hj u).comp (continuous_fst.comp continuous_snd)).mul
        ((A.continuous_adelicCenter.comp continuous_fst).mul continuous_const))
  have hper (x) (h) (hh : h ∈ (principalMatrixProdSubgroup E Unit Unit).prod
      ((principalMatrixProdSubgroup E Unit p).prod (principalMatrixProdSubgroup E p p))) :
      F (x + h) = F x := by
    rw [← map_skewBlocks_principalMatrixProdSubgroup] at hh
    obtain ⟨N, hN, rfl⟩ := hh
    rw [← skewBlocks_fromBlocks x, ← map_add, ← hF, ← hF,
      adeleAddChar_matrixProdTracePairing_add_of_mem _ _ hN, C.apply_adelicCenter_add_mul hΓ _ _ hN]
  simp only [centerCoeff_def, ← matrixProdTracePairing_apply, hF]
  -- take the mean over `M₂₂`, then over `M₂₁* - M₁₂`, then over `M₁₁`
  rw [AddSubgroup.quotientMean_comp_of_surjective _ _ continuous_skewBlocks
      (AddSubgroup.map_le_iff_le_comap.1 map_skewBlocks_principalMatrixProdSubgroup.le)
      (QuotientAddGroup.map_surjective_of_surjective _ _ _ (QuotientAddGroup.mk_surjective.comp
        fun x ↦ ⟨_, skewBlocks_fromBlocks x⟩) _) hper hcont,
    AddSubgroup.quotientMean_prod _ _ hper hcont]
  congr with z
  rw [AddSubgroup.quotientMean_prod _ _ (F := fun y ↦ F (z, y)) (fun y h hh ↦ by
    simpa using hper (z, y) (0, h) (AddSubgroup.mem_prod.mpr ⟨zero_mem _, hh⟩))
    (hcont.comp (continuous_const.prodMk continuous_id))]
  simp only [F, partialMean_def, centerCoeff_def, ← matrixProdTracePairing_apply]

/-- **Invariance under rational unipotent elements.** Let `A` and `C` be splittings of the same
space with frames `ι u` and `(ι u, k)`. For `f` continuous and left invariant under the rational
points, the coefficient of `f` along `C` at `0 ⊕ T` is left invariant under the rational unipotent
elements of `A`, since they act on the frame `(ι u, k)` by unipotent matrices fixing `0 ⊕ T`. -/
theorem centerCoeff_fromBlocks_adelicUnipotent_map_mul (T : Matrix p p E) (ξ : Matrix n₁ Unit E)
    (β : Matrix Unit Unit E) (g : adelicUnitaryGroup E s) :
    C.centerCoeff (fromBlocks 0 0 0 T) f (A.adelicUnipotent hj
      ((V₁.frame.1 : Matrix n₁ n₁ (InfiniteAdeleRing E))⁻¹ * ξ.map (algebraMap E _),
        (V₁.frame.2 : Matrix n₁ n₁ 𝔸ᶠ[E])⁻¹ * ξ.map (algebraMap E _))
      (β.map (algebraMap E _), β.map (algebraMap E _)) * g) =
        C.centerCoeff (fromBlocks 0 0 0 T) f g := by
  have hk := D.unipotent_mul_fromCols_of_k_eq hj hA ξ β
  rw [← hC] at hk
  rw [A.adelicUnipotent_eq_rationalEmbedding, C.centerCoeff_rationalEmbedding_mul hΓ hf hk]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply]

end IsotropicSplitting

end TauCeti
