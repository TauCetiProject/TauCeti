/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Line
public import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Prod
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Submodule

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The determinant of a hermitian vector bundle along a saturated sub-bundle

Let `Ē` be a hermitian vector bundle over `Spec 𝓞 K` and `F ⊂ E` a saturated submodule
(`E ⧸ F` torsion-free), with the restricted metric on `F` and the quotient metric on `E ⧸ F`. For
the short exact sequence `0 → F → Ē → Ē ⧸ F → 0` the determinants satisfy

`det F ⊗ det (Ē ⧸ F) ≅ det Ē`

isometrically. The map sends `(x₁ ∧ ⋯ ∧ x_p) ⊗ (y₁ ∧ ⋯ ∧ y_q)` to
`x₁ ∧ ⋯ ∧ x_p ∧ s y₁ ∧ ⋯ ∧ s y_q` for a section `s` of `E → E ⧸ F`, which exists because
`E ⧸ F` is projective. Through the splitting `F × E ⧸ F ≃ E`, `(x, y) ↦ x + s y`
(`TauCeti.prodEquivOfSection`), it is the wedge product
`TauCeti.exteriorPower.wedgeTensorEquivOfFinrank` (the map of
`TauCeti.HermitianBundle.isometryEquivDetProd`) followed by the induced map of top exterior
powers.

It is an isometry by a Gram determinant computation at each embedding `σ`. Write
`s yⱼ = Lⱼ + wⱼ` in `E_σ` with `Lⱼ` orthogonal to `F_σ` (the lift defining the quotient metric)
and `wⱼ ∈ F_σ`. If `x₁, …, x_p` are linearly dependent, both sides vanish. Otherwise they span
`F_σ`, which has dimension `p`, so each `wⱼ` is a combination of the `xᵢ`, and the Gram matrix of
`x₁, …, x_p, s y₁, …, s y_q` factors as a block unitriangular matrix times the block triangular
matrix with diagonal blocks the Gram matrices of the `xᵢ` and of the `Lⱼ`.

The Arakelov degree of the determinant is then additive along the sequence
(`TauCeti.HermitianBundle.lineDegree_det_eq_add`), the reduction to rank one of the additivity of
the Arakelov degree on exact sequences.

## Main definitions

* `TauCeti.prodEquivOfSection`: the splitting `F × M ⧸ F ≃ M` given by a section of the quotient
  map.
* `TauCeti.HermitianMetric.isometryEquivWedgeQuotient`: for `F` and `E ⧸ F` finitely generated
  projective of ranks `p` and `q`, the isometry `⋀ᵖ h|_F ⊗ ⋀^q (h on E ⧸ F) ≅ ⋀ⁿ h`, `n = p + q`.
* `TauCeti.HermitianBundle.isometryEquivDetQuotient`: the isometry
  `det F ⊗ det (Ē ⧸ F) ≅ det Ē`.

## Main results

* `TauCeti.HermitianMetric.exteriorPower_form_wedgeQuotient`: the map multiplies the exterior
  power forms.
* `TauCeti.HermitianBundle.rank_ofSubmodule_add_rank_quotient`: ranks add along the sequence.
* `TauCeti.HermitianBundle.lineDegree_det_eq_add`:
  `deg^(det Ē) = deg^(det F) + deg^(det (Ē ⧸ F))`.

## References

* [Bost](https://www.numdam.org/item/SB_1994-1995__37__115_0/), Appendice A.2–A.3, p. 147
* [Deligne](https://www.numdam.org/item/SB_1983-1984__26__25_0/), §2.1, p. 36
-/

public noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TauCeti

open NumberField NumberField.ComplexEmbedding

section Split

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (F : Submodule R M)
  (s : M ⧸ F →ₗ[R] M) (hs : F.mkQ ∘ₗ s = LinearMap.id)

/-- The splitting `F × M ⧸ F ≃ M`, `(x, y) ↦ x + s y`, given by a section `s` of the quotient map
`M → M ⧸ F`. -/
def prodEquivOfSection : (F × (M ⧸ F)) ≃ₗ[R] M :=
  LinearEquiv.ofBijective (F.subtype.coprod s) <| by
    have hs' : ∀ y, (Submodule.Quotient.mk (s y) : M ⧸ F) = y := LinearMap.congr_fun hs
    refine ⟨fun a b hab ↦ ?_, fun m ↦ ?_⟩
    · have h2 : a.2 = b.2 := by
        simpa [hs', (Submodule.Quotient.mk_eq_zero F).2 a.1.property,
          (Submodule.Quotient.mk_eq_zero F).2 b.1.property] using congrArg F.mkQ hab
      refine Prod.ext (Subtype.ext ?_) h2
      simpa [h2] using hab
    · have hm : m - s (F.mkQ m) ∈ F := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hs', Submodule.mkQ_apply,
          sub_self]
      exact ⟨(⟨_, hm⟩, F.mkQ m), by simp⟩

@[simp]
theorem prodEquivOfSection_apply (a : F × (M ⧸ F)) :
    prodEquivOfSection F s hs a = a.1 + s a.2 :=
  (rfl)

end Split

namespace HermitianMetric

variable {K : Type*} [Field K]
variable {E : Type*} [AddCommGroup E] [Module (𝓞 K) E]
variable (h : HermitianMetric K E) (F : Submodule (𝓞 K) E)

/-- The complex fibre of a finitely generated projective `𝓞 K`-module has dimension its rank. -/
private theorem finrank_fiber {G : Type*} [AddCommGroup G] [Module (𝓞 K) G]
    [Module.Finite (𝓞 K) G] [Module.Projective (𝓞 K) G] (σ : K →+* ℂ) :
    Module.finrank ℂ (Codomain σ ⊗[𝓞 K] G) = Module.finrank (𝓞 K) G := by
  rw [← (TensorProduct.isBaseChange (𝓞 K) G (Codomain σ)).finrank_eq,
    ← Module.finrank_mul_finrank ℂ (Codomain σ) (Codomain σ ⊗[𝓞 K] G),
    (Codomain.equiv σ).toLinearEquiv.finrank_eq, Module.finrank_self, one_mul]

/-- The rows of a Gram matrix indexed by linearly dependent vectors of `F_σ` are dependent. -/
private theorem sum_star_mul_form_eq_zero (σ : K →+* ℂ) {p : ℕ}
    (u : Fin p → Codomain σ ⊗[𝓞 K] F) (c : Fin p → ℂ) (hc : ∑ k, c k • u k = 0)
    (y : Codomain σ ⊗[𝓞 K] E) :
    ∑ k, star (c k) * h.form σ (F.subtype.baseChange (Codomain σ) (u k)) y = 0 := by
  have := congrArg (fun v ↦ h.form σ (F.subtype.baseChange (Codomain σ) v) y) hc
  simpa [map_sum, LinearMap.map_smul_of_tower, LinearMap.sum_apply, LinearMap.map_smulₛₗ₂] using
    this

/-- Expanding a vector `L + ∑ cₖ xₖ` in the first argument of the form, with `L` orthogonal to
`F_σ` and the `xₖ` in `F_σ`. -/
private theorem form_quotientLift_add_sum [Module.Finite (𝓞 K) E] (σ : K →+* ℂ) {p : ℕ}
    (u : Fin p → Codomain σ ⊗[𝓞 K] F) (c : Fin p → ℂ) (y : Codomain σ ⊗[𝓞 K] (E ⧸ F))
    (b : Codomain σ ⊗[𝓞 K] E) :
    h.form σ (h.quotientLift F σ y + ∑ k, c k • F.subtype.baseChange (Codomain σ) (u k)) b =
      h.form σ (h.quotientLift F σ y) b +
        ∑ k, star (c k) * h.form σ (F.subtype.baseChange (Codomain σ) (u k)) b := by
  simp [map_sum, LinearMap.sum_apply]

/-- **The Gram determinant along a saturated submodule.** For `p = dim F_σ`, vectors
`u, u'` of `F_σ` and `a, a'` of `E_σ`, the Gram determinant of the concatenated families is the
Gram determinant of `u, u'` times that of the classes of `a, a'` for the quotient metric. -/
private theorem det_form_append [NumberField K] [Module.Finite (𝓞 K) E] (σ : K →+* ℂ) {p q : ℕ}
    (hp : Module.finrank ℂ (Codomain σ ⊗[𝓞 K] F) = p)
    (u u' : Fin p → Codomain σ ⊗[𝓞 K] F) (a a' : Fin q → Codomain σ ⊗[𝓞 K] E) :
    (Matrix.of fun i j ↦ h.form σ (Fin.append (F.subtype.baseChange (Codomain σ) ∘ u) a i)
        (Fin.append (F.subtype.baseChange (Codomain σ) ∘ u') a' j)).det =
      (Matrix.of fun i j ↦ h.form σ (F.subtype.baseChange (Codomain σ) (u i))
          (F.subtype.baseChange (Codomain σ) (u' j))).det *
        (Matrix.of fun i j ↦ (h.quotient F).form σ (F.mkQ.baseChange (Codomain σ) (a i))
          (F.mkQ.baseChange (Codomain σ) (a' j))).det := by
  set g := F.subtype.baseChange (Codomain σ)
  set π := F.mkQ.baseChange (Codomain σ)
  set L := h.quotientLift F σ
  set A := Matrix.of fun i j ↦ h.form σ (g (u i)) (g (u' j))
  set B := Matrix.of fun i j ↦ h.form σ (g (u i)) (a' j)
  set C := Matrix.of fun i j ↦ h.form σ (a i) (g (u' j))
  set D := Matrix.of fun i j ↦ h.form σ (a i) (a' j)
  set G := Matrix.of fun i j ↦ (h.quotient F).form σ (π (a i)) (π (a' j))
  have hmat : (Matrix.of fun i j ↦ h.form σ (Fin.append (g ∘ u) a i) (Fin.append (g ∘ u') a' j)) =
      (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j <;>
      simp [A, B, C, D]
  rw [hmat, Matrix.det_submatrix_equiv_self]
  by_cases hu : LinearIndependent ℂ u
  · -- `u` spans `F_σ`: write the `F_σ`-component of each `a i` in terms of `u`.
    have : Module.Finite (𝓞 K) F := Module.Finite.of_injective F.subtype F.injective_subtype
    have : FiniteDimensional ℂ (Codomain σ ⊗[𝓞 K] F) := Module.Finite.trans (Codomain σ) _
    have hspan : Submodule.span ℂ (Set.range u) = ⊤ :=
      hu.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hp])
    have hc : ∀ i, ∃ c : Fin p → ℂ, a i = L (π (a i)) + ∑ k, c k • g (u k) := fun i ↦ by
      obtain ⟨z, hz⟩ := h.exists_eq_quotientLift_add F σ (a i)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
        (hspan ▸ Submodule.mem_top : z ∈ Submodule.span ℂ (Set.range u))
      refine ⟨c, hz.trans ?_⟩
      rw [← hc, map_sum]
      simp [g, L, π, LinearMap.map_smul_of_tower]
    choose c hc using hc
    have horth : ∀ i (w : Codomain σ ⊗[𝓞 K] F), h.form σ (L (π (a i))) (g w) = 0 := fun i w ↦
      h.form_eq_zero_symm.mp
        ((h.isOrthogonalFiber_iff F).1 (h.isOrthogonalFiber_quotientLift F σ _) w)
    set Γ : Matrix (Fin q) (Fin p) ℂ := Matrix.of fun i k ↦ star (c i k)
    have hblocks : Matrix.fromBlocks A B C D =
        Matrix.fromBlocks 1 0 Γ 1 * Matrix.fromBlocks A B 0 G := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero]
      congr 1
      · ext i j
        simp only [C, Γ, A, Matrix.of_apply, Matrix.mul_apply]
        rw [hc i, form_quotientLift_add_sum, horth, zero_add]
      · ext i j
        obtain ⟨z', hz'⟩ := h.exists_eq_quotientLift_add F σ (a' j)
        simp only [D, Γ, B, G, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
          quotient_form_apply]
        conv_lhs => rw [hc i]
        rw [form_quotientLift_add_sum, add_comm]
        congr 1
        conv_lhs => rw [hz']
        rw [map_add, horth, add_zero]
    rw [hblocks, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_one, one_mul, one_mul]
  · -- `u` is dependent: both sides vanish.
    obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hu
    have hrow := h.sum_star_mul_form_eq_zero F σ u c hc
    have hA : A.det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨star c, fun h0 ↦ hi₀ ?_, ?_⟩
      · simpa using congrFun h0 i₀
      · ext j
        simpa [A, Matrix.vecMul, dotProduct] using hrow (g (u' j))
    have hM : (Matrix.fromBlocks A B C D).det = 0 := by
      refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨Sum.elim (star c) 0, fun h0 ↦ hi₀ ?_, ?_⟩
      · simpa using congrFun h0 (Sum.inl i₀)
      · rw [Matrix.vecMul_fromBlocks]
        ext (j | j)
        · simpa [A, Matrix.vecMul, dotProduct] using hrow (g (u' j))
        · simpa [B, Matrix.vecMul, dotProduct] using hrow (a' j)
    rw [hM, hA, zero_mul]

variable [NumberField K] [Module.Finite (𝓞 K) E] [Module.Projective (𝓞 K) F]
  [Module.Projective (𝓞 K) (E ⧸ F)]
variable (s : E ⧸ F →ₗ[𝓞 K] E) (hs : F.mkQ ∘ₗ s = LinearMap.id)

omit [Module.Projective (𝓞 K) (E ⧸ F)] in
/-- **The wedge product along a saturated submodule multiplies the exterior power forms**: for a
section `s` of `E → E ⧸ F` and `p` the rank of `F`, the map
`x ⊗ y ↦ x ∧ s y`, `⋀ᵖ F ⊗ ⋀^q (E ⧸ F) → ⋀ⁿ E`, `p + q = n`, satisfies
`(⋀ⁿ h)_σ(x ∧ s y, x' ∧ s y') = (⋀ᵖ h|_F)_σ(x, x') (⋀^q (h on E ⧸ F))_σ(y, y')`. -/
theorem exteriorPower_form_wedgeQuotient (σ : K →+* ℂ) {p q n : ℕ}
    (hp : Module.finrank (𝓞 K) F = p) (hpq : p + q = n) (x x' : ⋀[𝓞 K]^p F)
    (y y' : ⋀[𝓞 K]^q (E ⧸ F)) :
    (h.exteriorPower n).form σ
        (1 ⊗ₜ (prodEquivOfSection F s hs).exteriorPower n
          (exteriorPower.wedgeTensor (𝓞 K) F (E ⧸ F) p q n hpq (x ⊗ₜ y)))
        (1 ⊗ₜ (prodEquivOfSection F s hs).exteriorPower n
          (exteriorPower.wedgeTensor (𝓞 K) F (E ⧸ F) p q n hpq (x' ⊗ₜ y'))) =
      ((h.comap F.subtype F.injective_subtype).exteriorPower p).form σ (1 ⊗ₜ x) (1 ⊗ₜ x') *
        ((h.quotient F).exteriorPower q).form σ (1 ⊗ₜ y) (1 ⊗ₜ y') := by
  subst hpq
  let w := ((prodEquivOfSection F s hs).exteriorPower (p + q)).toLinearMap ∘ₗ
    exteriorPower.wedgeTensor (𝓞 K) F (E ⧸ F) p q (p + q) rfl
  change (h.exteriorPower (p + q)).form σ (1 ⊗ₜ w (x ⊗ₜ y)) (1 ⊗ₜ w (x' ⊗ₜ y')) = _
  rw [mul_comm]
  refine form_tmul_map_tmul_map_eq_mul_of_ιMulti (w ∘ₗ (TensorProduct.mk _ _ _).flip y)
    (w ∘ₗ (TensorProduct.mk _ _ _).flip y') σ _ (fun u u' ↦ ?_) x x'
  rw [mul_comm]
  refine form_tmul_map_tmul_map_eq_mul_of_ιMulti
    (w ∘ₗ TensorProduct.mk _ _ _ (_root_.exteriorPower.ιMulti (𝓞 K) p u))
    (w ∘ₗ TensorProduct.mk _ _ _ (_root_.exteriorPower.ιMulti (𝓞 K) p u')) σ _
    (fun v v' ↦ ?_) y y'
  have happ : ∀ (u : Fin p → F) (v : Fin q → E ⧸ F),
      (fun i ↦ (1 : Codomain σ) ⊗ₜ[𝓞 K] (prodEquivOfSection F s hs ∘
        Fin.append (LinearMap.inl (𝓞 K) F (E ⧸ F) ∘ u) (LinearMap.inr (𝓞 K) F (E ⧸ F) ∘ v)) i) =
        Fin.append (F.subtype.baseChange (Codomain σ) ∘ fun i ↦ 1 ⊗ₜ u i)
          (fun i ↦ 1 ⊗ₜ s (v i)) := by
    intro u v
    ext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i <;> simp
  have hπ : ∀ v : Fin q → E ⧸ F, ∀ i,
      F.mkQ.baseChange (Codomain σ) (1 ⊗ₜ s (v i)) = 1 ⊗ₜ v i := fun v i ↦ by
    rw [LinearMap.baseChange_tmul, ← LinearMap.comp_apply, hs, LinearMap.id_apply]
  simp only [w, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
    exteriorPower.wedgeTensor_tmul_ιMulti, Fin.cast_refl, Function.comp_id,
    LinearEquiv.exteriorPower_apply_ιMulti, exteriorPower_form_tmul_ιMulti, comap_form_tmul]
  rw [show (fun i j ↦ h.form σ (1 ⊗ₜ (prodEquivOfSection F s hs ∘
        Fin.append (LinearMap.inl (𝓞 K) F (E ⧸ F) ∘ u) (LinearMap.inr (𝓞 K) F (E ⧸ F) ∘ v)) i)
        (1 ⊗ₜ (prodEquivOfSection F s hs ∘
        Fin.append (LinearMap.inl (𝓞 K) F (E ⧸ F) ∘ u') (LinearMap.inr (𝓞 K) F (E ⧸ F) ∘ v')) j))
      = fun i j ↦ h.form σ (Fin.append (F.subtype.baseChange (Codomain σ) ∘ fun i ↦ 1 ⊗ₜ u i)
          (fun i ↦ 1 ⊗ₜ s (v i)) i)
          (Fin.append (F.subtype.baseChange (Codomain σ) ∘ fun i ↦ 1 ⊗ₜ u' i)
          (fun i ↦ 1 ⊗ₜ s (v' i)) j) by
      rw [← happ u v, ← happ u' v']]
  rw [h.det_form_append F σ ((finrank_fiber σ).trans hp)]
  simp only [hπ, LinearMap.baseChange_tmul, Submodule.subtype_apply]

variable [Module.Projective (𝓞 K) E]

/-- For a submodule `F` with `F` and `E ⧸ F` finitely generated projective of ranks `p` and `q`,
and a section `s` of `E → E ⧸ F`, the map `x ⊗ y ↦ x ∧ s y` is an isometry
`⋀ᵖ h|_F ⊗ ⋀^q (h on E ⧸ F) ≅ ⋀ⁿ h`, `n = p + q`, for the restricted and quotient metrics. -/
def isometryEquivWedgeQuotient {p q n : ℕ} (hp : Module.finrank (𝓞 K) F = p)
    (hq : Module.finrank (𝓞 K) (E ⧸ F) = q) (hpq : p + q = n) :
    IsometryEquiv (((h.comap F.subtype F.injective_subtype).exteriorPower p).tmul
      ((h.quotient F).exteriorPower q)) (h.exteriorPower n) where
  toLinearEquiv := (exteriorPower.wedgeTensorEquivOfFinrank (𝓞 K) F (E ⧸ F) hp hq hpq).trans
    ((prodEquivOfSection F s hs).exteriorPower n)
  form_tmul σ := form_tmul_map_eq_of_tmul_tmul _ σ fun x x' y y' ↦ by
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      exteriorPower.wedgeTensorEquivOfFinrank_apply, tmul_form_tmul_tmul]
    exact h.exteriorPower_form_wedgeQuotient F s hs σ hp hpq x x' y y'

omit [Module.Projective (𝓞 K) E] in
@[simp]
theorem isometryEquivWedgeQuotient_apply {p q n : ℕ} (hp : Module.finrank (𝓞 K) F = p)
    (hq : Module.finrank (𝓞 K) (E ⧸ F) = q) (hpq : p + q = n)
    (t : ⋀[𝓞 K]^p F ⊗[𝓞 K] ⋀[𝓞 K]^q (E ⧸ F)) :
    h.isometryEquivWedgeQuotient F s hs hp hq hpq t =
      (prodEquivOfSection F s hs).exteriorPower n
        (exteriorPower.wedgeTensor (𝓞 K) F (E ⧸ F) p q n hpq t) :=
  congrArg ((prodEquivOfSection F s hs).exteriorPower n)
    (exteriorPower.wedgeTensorEquivOfFinrank_apply hp hq hpq t)

end HermitianMetric

namespace HermitianBundle

universe u v

variable {K : Type u} [Field K] [NumberField K] (Ē : HermitianBundle.{u, v} K)
  (F : Submodule (𝓞 K) Ē) [Module.IsTorsionFree (𝓞 K) (Ē ⧸ F)]

/-- **Ranks add along a saturated sub-bundle**: `rank F + rank (Ē ⧸ F) = rank Ē`. -/
theorem rank_ofSubmodule_add_rank_quotient :
    (Ē.ofSubmodule F).rank + (Ē.quotient F).rank = Ē.rank := by
  rw [rank_def, rank_def, rank_def, add_comm]
  exact Submodule.finrank_quotient_add_finrank F

/-- A section of the quotient map `Ē → Ē ⧸ F` of a saturated submodule, which exists because
`Ē ⧸ F` is projective. -/
def quotientSection : (Ē ⧸ F) →ₗ[𝓞 K] Ē :=
  have : Module.Projective (𝓞 K) (Ē ⧸ F) := (Ē.quotient F).isProjective
  (Module.projective_lifting_property F.mkQ LinearMap.id (Submodule.mkQ_surjective F)).choose

theorem mkQ_comp_quotientSection : F.mkQ ∘ₗ Ē.quotientSection F = LinearMap.id :=
  have : Module.Projective (𝓞 K) (Ē ⧸ F) := (Ē.quotient F).isProjective
  (Module.projective_lifting_property F.mkQ LinearMap.id (Submodule.mkQ_surjective F)).choose_spec

/-- **The determinant along a saturated sub-bundle**: for `F ⊂ E` saturated, with the restricted
metric on `F` and the quotient metric on `E ⧸ F`, the map
`(x₁ ∧ ⋯ ∧ x_p) ⊗ (y₁ ∧ ⋯ ∧ y_q) ↦ x₁ ∧ ⋯ ∧ x_p ∧ s y₁ ∧ ⋯ ∧ s y_q`, for the section
`s = quotientSection Ē F`, is an isometry `det F ⊗ det (Ē ⧸ F) ≅ det Ē`. -/
def isometryEquivDetQuotient :
    HermitianMetric.IsometryEquiv ((Ē.ofSubmodule F).det.tmul (Ē.quotient F).det).metric
      Ē.det.metric :=
  have : Module.Projective (𝓞 K) F := (Ē.ofSubmodule F).isProjective
  have : Module.Projective (𝓞 K) (Ē ⧸ F) := (Ē.quotient F).isProjective
  Ē.metric.isometryEquivWedgeQuotient F (Ē.quotientSection F) (Ē.mkQ_comp_quotientSection F)
    (rank_def (Ē.ofSubmodule F)).symm (rank_def (Ē.quotient F)).symm
    (Ē.rank_ofSubmodule_add_rank_quotient F)

/-- **Additivity of the degree of the determinant along a saturated sub-bundle**:
`deg^(det Ē) = deg^(det F) + deg^(det (Ē ⧸ F))`. -/
theorem lineDegree_det_eq_add :
    Ē.det.metric.lineDegree =
      (Ē.ofSubmodule F).det.metric.lineDegree + (Ē.quotient F).det.metric.lineDegree := by
  rw [← HermitianMetric.lineDegree_tmul]
  exact (HermitianMetric.IsometryEquiv.lineDegree_eq
    (Module.Invertible.finrank_eq_one K
      (K ⊗[𝓞 K] ((Ē.ofSubmodule F).det ⊗[𝓞 K] (Ē.quotient F).det)))
    (Ē.isometryEquivDetQuotient F)).symm

end HermitianBundle

end TauCeti
