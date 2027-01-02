/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.TotallyReal.Frame
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

/-!
# Real-linear complex structures are conjugate to multiplication by `i`

On a finite-dimensional complex normed space `V`, every real-linear `A` with `A² = -1` is
conjugate to multiplication by `i` through a real-linear automorphism: it sends an adapted basis
`(v₁, i v₁, …, vₙ, i vₙ)` of `i` (`TauCeti.AlmostComplexStructure.exists_basis_apply_one_eq`) to
one `(w₁, A w₁, …, wₙ, A wₙ)` of `A`. This is the pointwise normal form behind the reduction of a
variable complex structure to the standard one in the vector similarity principle.

On a finite-dimensional real normed space `E` the same normal form holds with a complex
coordinate space as the model: every real-linear `A` with `A² = -1` is multiplication by `i` in
some real-linear frame `ℂⁿ → E`. Such frames turn an equation involving a variable complex
structure near one point into an equation on a complex inner product space whose structure is
close to `i`.

## Main declarations

* `ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_comp_I_smul`: `A Φ₁ = Φ₁ i` for some
  real-linear automorphism `Φ₁`.
* `ContinuousLinearMap.exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul`:
  `A Φ = Φ i` for some real-linear isomorphism `Φ : ℂⁿ → E`, on a real normed space `E`.
* `ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_comp_I_smul_of_finrank_eq`:
  `A Φ = Φ i` for some real-linear isomorphism `Φ : V → E`, for any complex normed space `V` of
  the real dimension of `E`.
* `ContinuousLinearEquiv.symm_apply_eq_I_smul_symm_of_comp_eq`: in such a frame,
  `Φ⁻¹ A = i Φ⁻¹`.
* `ContinuousLinearEquiv.apply_smul_symm_apply_one`: in such a frame, a real-linear `D : ℂ → E`
  with `D 1 + A (D i) = 0` is `w ↦ w v` for the vector `v = Φ⁻¹ (D 1)`, which is nonzero if `D` is
  (`ContinuousLinearEquiv.symm_apply_one_ne_zero`).
* `TauCeti.exists_euclideanSpace_bijective_coprod`: complex frames of a complement of a complex
  line `D (ℂ)`, for `D : ℂ → E` real-linear with `D 1 + A (D i) = 0`.
* `TauCeti.exists_continuousLinearEquiv_prod_apply_zero_mk`: in real dimension `4`, complex
  coordinates `P : ℂ × ℂ → E`, with `A P = P i`, whose second factor is such a line `D`.
* `TauCeti.IsMaximalTotallyReal.exists_continuousLinearEquiv_pi_comp_eq_comp_I_smul_and_mem_iff`:
  for a maximal totally real subspace `L` of `A`, a frame `Φ : ℂⁿ → E` with `A Φ = Φ i` carrying
  the real vectors `ℝⁿ` onto `L`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.3 (proof of Theorem 2.3.5).
-/

public section

open Complex TauCeti

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Adapted frames at a point.** A real-linear `A` with `A² = -1` on a finite-dimensional complex
vector space is conjugate to multiplication by `i`: some real-linear automorphism `Φ₁` satisfies
`A Φ₁ = Φ₁ i`. It sends an adapted basis `(v₁, i v₁, …, vₙ, i vₙ)` to an adapted basis
`(w₁, A w₁, …, wₙ, A wₙ)`. -/
theorem exists_continuousLinearEquiv_comp_eq_comp_I_smul (A : V →L[ℝ] V)
    (hA : A ∘L A = -ContinuousLinearMap.id ℝ V) :
    ∃ Φ₁ : V ≃L[ℝ] V,
      A ∘L (Φ₁ : V →L[ℝ] V) = (Φ₁ : V →L[ℝ] V) ∘L (I • ContinuousLinearMap.id ℝ V) := by
  have hA' (v : V) : A (A v) = -v := congr($hA v)
  let JA : AlmostComplexStructure V := ⟨A.toLinearMap, by ext v; exact hA' v⟩
  obtain ⟨n, bA, hbA⟩ := JA.exists_basis_apply_one_eq
  obtain ⟨m, bI, hbI⟩ := (AlmostComplexStructure.ofComplexModule V).exists_basis_apply_one_eq
  obtain rfl : n = m := by
    have h := (Module.finrank_eq_card_basis bA).symm.trans (Module.finrank_eq_card_basis bI)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    omega
  have hbA' (i : Fin n) : bA (i, 1) = A (bA (i, 0)) := hbA i
  have hbI₀ (i : Fin n) : I • bI (i, 0) = bI (i, 1) := by
    rw [hbI i]
    exact (AlmostComplexStructure.ofComplexModule_apply _).symm
  have hbI₁ (i : Fin n) : I • bI (i, 1) = -bI (i, 0) := by
    rw [← hbI₀, smul_smul, I_mul_I, neg_one_smul]
  let e := (bI.equiv bA (Equiv.refl _)).toContinuousLinearEquiv
  have he (x) : e (bI x) = bA x := bI.equiv_apply x bA (Equiv.refl _)
  refine ⟨e, coe_injective (bI.ext fun ⟨i, k⟩ => ?_)⟩
  -- Both sides send `bI (i, 0)` to `bA (i, 1)` and `bI (i, 1)` to `-bA (i, 0)`.
  fin_cases k <;> simp [he, hbI₀, hbI₁, hbA', hA']

/-- **Complex frames of a complex structure.** A real-linear `A` with `A² = -1` on a
finite-dimensional real normed space `E` is multiplication by `i` in a complex coordinate frame:
some real-linear isomorphism `Φ : ℂⁿ → E` satisfies `A Φ = Φ i`. -/
theorem exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (hA : A ∘L A = -ContinuousLinearMap.id ℝ E) :
    ∃ (n : ℕ) (Φ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E),
      A ∘L (Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) =
        (Φ : EuclideanSpace ℂ (Fin n) →L[ℝ] E) ∘L
          (I • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n))) := by
  have hA' (v : E) : A (A v) = -v := congr($hA v)
  obtain ⟨n, b, -⟩ := (⟨A.toLinearMap, by ext v; exact hA' v⟩ : AlmostComplexStructure E)
    |>.exists_basis_apply_one_eq
  -- Any real-linear isomorphism `Ψ : ℂⁿ → E` carries `A` to a complex structure on `ℂⁿ`, which is
  -- conjugate to `i` there.
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = Module.finrank ℝ E := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin, Module.finrank_eq_card_basis b]
    simp [mul_comm]
  let Ψ := ContinuousLinearEquiv.ofFinrankEq hdim
  let B : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) := Ψ.symm.arrowCongr Ψ.symm A
  obtain ⟨Φ₁, hΦ₁⟩ := B.exists_continuousLinearEquiv_comp_eq_comp_I_smul (by ext v; simp [B, hA'])
  refine ⟨n, Φ₁.trans Ψ, ContinuousLinearMap.ext fun v ↦ ?_⟩
  have h := congr(Ψ ($hΦ₁ v))
  simpa [B] using h

/-- **Complex frames modelled on a given complex space.** A real-linear `A` with `A² = -1` on a
finite-dimensional real normed space `E` is multiplication by `i` in a frame modelled on any
finite-dimensional complex normed space `V` of the same real dimension: some real-linear
isomorphism `Φ : V → E` satisfies `A Φ = Φ i`. -/
theorem exists_continuousLinearEquiv_comp_eq_comp_I_smul_of_finrank_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E)
    (hA : A ∘L A = -ContinuousLinearMap.id ℝ E)
    (hV : Module.finrank ℝ V = Module.finrank ℝ E) :
    ∃ Φ : V ≃L[ℝ] E,
      A ∘L (Φ : V →L[ℝ] E) = (Φ : V →L[ℝ] E) ∘L (I • ContinuousLinearMap.id ℝ V) := by
  obtain ⟨n, Ψ, hΨ⟩ := A.exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul hA
  -- `V` and `ℂⁿ` have the same complex dimension, so they are complex-linearly isomorphic.
  have hn : Module.finrank ℂ V = Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    have h := hV.trans Ψ.toLinearEquiv.finrank_eq.symm
    rw [finrank_real_of_complex, finrank_real_of_complex] at h
    omega
  let Θ : V ≃L[ℂ] EuclideanSpace ℂ (Fin n) := ContinuousLinearEquiv.ofFinrankEq hn
  refine ⟨(Θ.restrictScalars' ℝ).trans Ψ, ContinuousLinearMap.ext fun v ↦ ?_⟩
  simpa using congr($hΨ (Θ v))

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Coordinates in a complex frame.** If a real-linear isomorphism `Φ : V → E` turns `A` into
multiplication by `i`, that is `A Φ = Φ i`, then `Φ⁻¹ A = i Φ⁻¹`. -/
theorem symm_apply_eq_I_smul_symm_of_comp_eq (Φ : V ≃L[ℝ] E) {A : E →L[ℝ] E}
    (hA : A ∘L (Φ : V →L[ℝ] E) = (Φ : V →L[ℝ] E) ∘L (I • ContinuousLinearMap.id ℝ V)) (w : E) :
    Φ.symm (A w) = I • Φ.symm w := by
  have h := congr($hA (Φ.symm w))
  simp only [ContinuousLinearMap.comp_apply, coe_coe, apply_symm_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply] at h
  rw [h, symm_apply_apply]

variable {A : E →L[ℝ] E} {D : ℂ →L[ℝ] E}

/-- **Complex-linear maps `ℂ → E` in a complex frame.** Let the real-linear isomorphism `Φ : V → E`
turn `A` into multiplication by `i`. A real-linear `D : ℂ → E` satisfying the Cauchy–Riemann
equation `D 1 + A (D i) = 0` is, in the frame `Φ`, the map `w ↦ w v` for the vector
`v = Φ⁻¹ (D 1)`. -/
theorem apply_smul_symm_apply_one (Φ : V ≃L[ℝ] E) (hΦ : ∀ v, Φ (I • v) = A (Φ v))
    (hD : D 1 + A (D I) = 0) (w : ℂ) : Φ (w • Φ.symm (D 1)) = D w := by
  have hA (x : E) : A (A x) = -x := by
    obtain ⟨v, rfl⟩ := Φ.surjective x
    rw [← hΦ, ← hΦ, smul_smul, I_mul_I, neg_one_smul, _root_.map_neg]
  have hDI : D I = A (D 1) := by rw [eq_neg_of_add_eq_zero_left hD, _root_.map_neg, hA, neg_neg]
  rw [← re_smul_add_im_smul, map_add, map_smul, map_smul, hΦ, apply_symm_apply, ← hDI]
  exact (LinearMap.apply_eq_re_smul_one_add_im_smul_I (D : ℂ →ₗ[ℝ] E) w).symm

/-- In a complex frame `Φ`, the vector `Φ⁻¹ (D 1)` that represents a nonzero solution `D : ℂ → E` of
the Cauchy–Riemann equation `D 1 + A (D i) = 0` is nonzero. -/
theorem symm_apply_one_ne_zero (Φ : V ≃L[ℝ] E) (hΦ : ∀ v, Φ (I • v) = A (Φ v))
    (hD : D 1 + A (D I) = 0) (hD0 : D ≠ 0) : Φ.symm (D 1) ≠ 0 := fun h ↦
  hD0 (ContinuousLinearMap.ext fun w ↦ by
    rw [← Φ.apply_smul_symm_apply_one hΦ hD, h, smul_zero, map_zero, zero_apply])

end ContinuousLinearEquiv

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Complex normal frames.** Let `A` be a complex structure on a finite-dimensional real normed
space `V`, `A² = -1`, and `D : ℂ → V` a nonzero real-linear map satisfying the Cauchy–Riemann
equation `D 1 + A (D i) = 0`. Then some real-linear `W : ℂⁿ → V` intertwines `i` with `A` and
spans a complement of the line `D (ℂ)`: the map `(α, w) ↦ D α + W w` is bijective. This is the
frame consumed by `TauCeti.exists_holomorphicAdaptedChart`, for `D` the derivative of a
pseudoholomorphic disc at an immersed point. -/
theorem exists_euclideanSpace_bijective_coprod {A : V →L[ℝ] V}
    (hA : A ∘L A = -ContinuousLinearMap.id ℝ V) {D : ℂ →L[ℝ] V} (hD : D 1 + A (D I) = 0)
    (hD0 : D ≠ 0) :
    ∃ (n : ℕ) (W : EuclideanSpace ℂ (Fin n) →L[ℝ] V),
      (∀ w, A (W w) = W (I • w)) ∧ Function.Bijective (D.coprod W) := by
  obtain ⟨m, Ψ, hΨ⟩ := A.exists_continuousLinearEquiv_euclideanSpace_comp_eq_comp_I_smul hA
  have hΨI (x : EuclideanSpace ℂ (Fin m)) : A (Ψ x) = Ψ (I • x) := by simpa using congr($hΨ x)
  -- in the frame `Ψ`, the map `D` is `α ↦ α v`
  set v := Ψ.symm (D 1)
  have hDα (α : ℂ) : D α = Ψ (α • v) :=
    (Ψ.apply_smul_symm_apply_one (fun x ↦ (hΨI x).symm) hD α).symm
  have hv0 : v ≠ 0 := Ψ.symm_apply_one_ne_zero (fun x ↦ (hΨI x).symm) hD hD0
  -- the frame is an orthonormal frame of the orthogonal complement of the line `ℂ v`, and
  -- `(α, w) ↦ α v + w` is the decomposition of `ℂᵐ` as that line plus its complement
  set P := ℂ ∙ v
  let b := stdOrthonormalBasis ℂ Pᗮ
  let φ : (ℂ × EuclideanSpace ℂ (Fin (Module.finrank ℂ Pᗮ))) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
    (LinearEquiv.prodCongr (LinearEquiv.toSpanNonzeroSingleton ℂ _ v hv0)
      b.repr.symm.toLinearEquiv).trans (P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal)
  refine ⟨Module.finrank ℂ Pᗮ, (Ψ : EuclideanSpace ℂ (Fin m) →L[ℝ] V) ∘L
    (Pᗮ.subtypeL ∘L (b.repr.symm : _ →L[ℂ] Pᗮ)).restrictScalars ℝ, fun w ↦ by simp [hΨI], ?_⟩
  have hcoprod : ⇑(D.coprod ((Ψ : EuclideanSpace ℂ (Fin m) →L[ℝ] V) ∘L
      (Pᗮ.subtypeL ∘L (b.repr.symm : _ →L[ℂ] Pᗮ)).restrictScalars ℝ)) = Ψ ∘ ⇑φ := by
    ext p
    simp [φ, hDα, Submodule.coe_prodEquivOfIsCompl']
  rw [hcoprod]
  exact Ψ.bijective.comp φ.bijective

/-- **Complex coordinates extending a complex line.** On a real vector space `E` of dimension `4`
with a complex structure `A`, a nonzero real-linear map `D : ℂ → E` satisfying the Cauchy–Riemann
equation `D 1 + A (D i) = 0` is the restriction to the second factor of a real-linear isomorphism
`P : ℂ × ℂ → E` which intertwines `i` with `A`. -/
theorem exists_continuousLinearEquiv_prod_apply_zero_mk {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 4) {A : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v)
    {D : ℂ →L[ℝ] E} (h : D 1 + A (D I) = 0) (hD : D ≠ 0) :
    ∃ P : (ℂ × ℂ) ≃L[ℝ] E, (∀ p, A (P p) = P (I • p)) ∧ ∀ b, P (0, b) = D b := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  obtain ⟨n, W, hW, hbij⟩ :=
    exists_euclideanSpace_bijective_coprod (ContinuousLinearMap.ext hA) h hD
  let e := LinearEquiv.ofBijective (D.coprod W : ℂ × EuclideanSpace ℂ (Fin n) →ₗ[ℝ] E) hbij
  have he (p : ℂ × EuclideanSpace ℂ (Fin n)) : e p = D p.1 + W p.2 := by
    rw [LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coprod_apply]
  -- The complement has complex dimension `1`, so it is a copy of `ℂ`.
  have hn : Module.finrank ℂ ℂ = Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
    have h4 := e.finrank_eq.trans hE
    rw [Module.finrank_prod, finrank_real_of_complex, finrank_real_of_complex] at h4
    rw [Module.finrank_self] at h4 ⊢
    omega
  let Θ : ℂ ≃L[ℂ] EuclideanSpace ℂ (Fin n) := ContinuousLinearEquiv.ofFinrankEq hn
  let P := ((LinearEquiv.prodComm ℝ ℂ ℂ).trans
    ((LinearEquiv.refl ℝ ℂ).prodCongr (Θ.toLinearEquiv.restrictScalars ℝ))).trans e
  have hP (p : ℂ × ℂ) : P.toContinuousLinearEquiv p = D p.2 + W (Θ p.1) := by simp [P, he]
  have hAD (b : ℂ) : A (D b) = D (I • b) := by
    have hDI : D I = A (D 1) := by rw [eq_neg_of_add_eq_zero_left h, _root_.map_neg, hA, neg_neg]
    have hDb (w : ℂ) : D w = w.re • D 1 + w.im • D I :=
      LinearMap.apply_eq_re_smul_one_add_im_smul_I (D : ℂ →ₗ[ℝ] E) w
    rw [hDb b, hDb (I • b)]
    simp [hDI, hA, add_comm]
  exact ⟨P.toContinuousLinearEquiv, fun p ↦ by
    simp only [hP, map_add, hAD, hW, Prod.smul_fst, Prod.smul_snd, map_smul], fun b ↦ by simp [hP]⟩

namespace IsMaximalTotallyReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E →L[ℝ] E} {L : Submodule ℝ E}

/-- **Complex frames adapted to a totally real subspace.** Let `A` be a complex structure on a
finite-dimensional real normed space `E`, `A² = -1`, and `L` a maximal totally real subspace for
`A`, so that `E = L ⊕ A L`. Some real-linear isomorphism `Φ : ℂⁿ → E` turns `A` into
multiplication by `i`, `A Φ = Φ i`, and carries the real vectors of `ℂⁿ`, those fixed by the
coordinatewise conjugation `star`, exactly onto `L`. It sends the complex basis `(eᵢ, i eᵢ)` of
`ℂⁿ` to the doubled basis `(bᵢ, A bᵢ)` of a basis `b` of `L`
(`TauCeti.IsMaximalTotallyReal.doubledBasis`), so `v` goes to `x + A y`, where `x` and `y` are the
vectors of `L` with coordinates the real and imaginary parts of `v` in `b`. -/
theorem exists_continuousLinearEquiv_pi_comp_eq_comp_I_smul_and_mem_iff
    (hL : IsMaximalTotallyReal (A : E →ₗ[ℝ] E) L) (hA : A ∘L A = -ContinuousLinearMap.id ℝ E) :
    ∃ (n : ℕ) (Φ : (Fin n → ℂ) ≃L[ℝ] E),
      A ∘L (Φ : (Fin n → ℂ) →L[ℝ] E) =
          (Φ : (Fin n → ℂ) →L[ℝ] E) ∘L (I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) ∧
        ∀ v, Φ v ∈ L ↔ star v = v := by
  have hA' (v : E) : A (A v) = -v := congr($hA v)
  have hAinj : Function.Injective A := fun x y h ↦ by simpa [hA'] using congr(A $h)
  let b := Module.finBasis ℝ L
  -- the frame sending the complex basis `(eᵢ, i eᵢ)` of `ℂⁿ` to the doubled basis `(bᵢ, A bᵢ)`
  let c := (Pi.basis fun _ : Fin (Module.finrank ℝ L) ↦ Complex.basisOneI).reindex
    (Equiv.sigmaEquivProd _ _)
  let d := hL.doubledBasis (hAinj.comp L.injective_subtype) b
  let Φ := c.equiv d (Equiv.refl _)
  have hΦ (i : Fin (Module.finrank ℝ L)) (k : Fin 2) :
      Φ (Pi.single i (Complex.basisOneI k)) = d (i, k) := by
    simpa [c] using c.equiv_apply (i, k) d (Equiv.refl _)
  have hΦ0 (i : Fin (Module.finrank ℝ L)) : Φ (Pi.single i 1) = b i := by
    simpa using (hΦ i 0).trans (doubledBasis_apply_zero ..)
  have hΦ1 (i : Fin (Module.finrank ℝ L)) : Φ (Pi.single i I) = A (b i) := by
    simpa using (hΦ i 1).trans (doubledBasis_apply_one ..)
  have hΦI (w : Fin (Module.finrank ℝ L) → ℂ) : Φ (I • w) = A (Φ w) := by
    refine LinearMap.congr_fun (c.ext (f₁ := Φ.toLinearMap ∘ₗ (I • LinearMap.id))
      (f₂ := (A : E →ₗ[ℝ] E) ∘ₗ Φ.toLinearMap) fun ⟨i, k⟩ ↦ ?_) w
    fin_cases k <;> simp [c, hΦ0, hΦ1, hA', ← Pi.single_smul, Pi.single_neg]
  -- `Φ` carries the real vector with coordinates `x` to the vector of `L` with coordinates `x`
  have hre (x : Fin (Module.finrank ℝ L) → ℝ) :
      Φ (fun i ↦ (x i : ℂ)) = b.equivFun.symm x := by
    have : (fun i ↦ (x i : ℂ)) = ∑ i, x i • Pi.single i 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    simp [this, hΦ0, Module.Basis.equivFun_symm_apply]
  refine ⟨Module.finrank ℝ L, Φ.toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun w ↦ by simpa using (hΦI w).symm, fun v ↦ ?_⟩
  -- `Φ v = x + A y` for the vectors `x`, `y` of `L` with coordinates the real and imaginary
  -- parts of `v`; `x + A y ∈ L` forces `A y ∈ L ∩ A L = 0`, that is `y = 0`
  have hΦv : Φ v =
      b.equivFun.symm (fun i ↦ (v i).re) + A (b.equivFun.symm fun i ↦ (v i).im) := by
    rw [← hre, ← hre, ← hΦI, ← map_add]
    congr 1
    funext i
    simp [mul_comm I]
  have hstar : star v = v ↔ b.equivFun.symm (fun i ↦ (v i).im) = 0 := by
    rw [LinearEquiv.map_eq_zero_iff, funext_iff, funext_iff]
    simp [Complex.conj_eq_iff_im]
  simp only [LinearEquiv.coe_toContinuousLinearEquiv', hΦv, hstar]
  rw [Submodule.add_mem_iff_right _ (Submodule.coe_mem _)]
  refine ⟨fun hmem ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 := Submodule.disjoint_def.1 hL.disjoint _ hmem
    (Submodule.mem_map_of_mem (b.equivFun.symm fun i ↦ (v i).im).property)
  exact Subtype.ext (hAinj (by simpa using h0))

end IsMaximalTotallyReal

end TauCeti
