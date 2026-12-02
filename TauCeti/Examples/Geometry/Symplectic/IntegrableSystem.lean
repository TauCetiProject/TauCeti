/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Symplectic.HamiltonianVectorField
public import TauCeti.Geometry.Symplectic.Hamiltonian.DarbouxChart
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable

/-!
# Examples: the coordinates of `ℝ⁴` as integrals

On `ℝ⁴ = (ℝ × ℝ) × (ℝ × ℝ)`, with coordinates `((q₁, p₁), (q₂, p₂))` and the symplectic form
`ω = dq₁ ∧ dp₁ + dq₂ ∧ dp₂`
(`TauCeti.Examples.HamiltonianVectorField.prodStdSymplecticForm`), the Hamiltonian vector fields
of the first coordinates are `X_{q₁} = -∂_{p₁}` and `X_{p₁} = ∂_{q₁}`
(`hamiltonianVectorField_prodStdSymplecticForm_fst_comp_fst`,
`hamiltonianVectorField_prodStdSymplecticForm_snd_comp_fst`), and `{q₁, p₁} = 1`
(`poissonBracket_prodStdSymplecticForm_fst_comp_fst_snd_comp_fst`). These coordinates show that
two hypotheses of the theory of integrable systems cannot be dropped. All declarations are in the
namespace `TauCeti.Examples.IntegrableSystem`.

* **The dimension clause of an integrable system.** The single function `F = q₁`
  (`firstPosition`) is smooth, Poisson-commutes with itself and is regular at every point
  (`isRegularPoint_firstPosition`). So it satisfies every condition of
  `TauCeti.SmoothTwoForm.IsIntegrableSystem` except the count of integrals, `2 · 1 ≠ 4`, and it is
  not an integrable system (`not_isIntegrableSystem_firstPosition`). The tangent space `ker dq₁`
  of its three-dimensional levels is coisotropic (`isCoisotropic_ker_mfderiv_firstPosition`): its
  symplectic complement is the line spanned by `X_{q₁}` (`orthogonal_ker_mfderiv_firstPosition`),
  which is tangent to the levels (`hamiltonianVectorField_firstPosition_mem_ker_mfderiv`). It is
  not Lagrangian (`not_isLagrangian_ker_mfderiv_firstPosition`). Without the dimension clause, a
  single integral in two degrees of freedom would count as integrable.
* **The commuting hypothesis of the Carathéodory–Jacobi–Lie theorem.** The functions `q₁` and
  `p₁` (`firstPair`) have independent differentials at every point (`isRegularPoint_firstPair`),
  but they do not Poisson-commute. Momenta of a Darboux chart Poisson-commute
  (`TauCeti.SmoothTwoForm.IsDarbouxChart.poissonBracket_eq_zero_of_eqOn_snd`), so `q₁` and `p₁`
  are never both momenta of a Darboux chart (`not_eqOn_snd_fst_of_eqOn_fst_fst`). In particular no
  Darboux chart has momenta `(q₁, p₁)` (`not_exists_isDarbouxChart_snd_eq_firstPair`): the
  hypothesis of `TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart_snd_castAdd_eq` that the
  functions Poisson-commute is not removable.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49.
* P. Libermann and C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, Mathematics and
  its Applications 35, D. Reidel, 1987, Chapter III.
-/

public section

noncomputable section

open ContinuousLinearMap Module Set
open scoped ContDiff Manifold

namespace TauCeti.Examples.IntegrableSystem

open HamiltonianVectorField

/-- The phase space `ℝ⁴ = (ℝ × ℝ) × (ℝ × ℝ)`, with coordinates `((q₁, p₁), (q₂, p₂))`. -/
local notation "ℝ⁴" => (ℝ × ℝ) × (ℝ × ℝ)

/-! ### The Hamiltonian vector fields of the first coordinates -/

/-- The form `dq₁ ∧ dp₁ + dq₂ ∧ dp₂` on `ℝ⁴` is nondegenerate. -/
theorem isNondegenerate_prodStdSymplecticForm : prodStdSymplecticForm.IsNondegenerate :=
  SymplecticForm.isNondegenerate_constSmooth _

/-- The Hamiltonian vector field of the position `q₁` on `ℝ⁴` is `X_{q₁} = -∂_{p₁}`. -/
theorem hamiltonianVectorField_prodStdSymplecticForm_fst_comp_fst :
    prodStdSymplecticForm.hamiltonianVectorField (fun y : ℝ⁴ ↦ y.1.1) =
      fun _ ↦ (((0 : ℝ), (-1 : ℝ)), ((0 : ℝ), (0 : ℝ))) := by
  -- The position `q₁` is the linear function `ω(-∂_{p₁}, ·)`.
  have h : (fun y : ℝ⁴ ↦ y.1.1) = fun y ↦ (stdSymplecticForm (V := ℝ)).prod stdSymplecticForm
      (((0 : ℝ), (-1 : ℝ)), ((0 : ℝ), (0 : ℝ))) y := by
    funext y
    simp
  rw [SymplecticForm.hamiltonianVectorField_constSmooth, h]
  exact funext fun x ↦ SymplecticForm.hamiltonianVectorField_apply_left _ _ x

/-- The Hamiltonian vector field of the momentum `p₁` on `ℝ⁴` is `X_{p₁} = ∂_{q₁}`. -/
theorem hamiltonianVectorField_prodStdSymplecticForm_snd_comp_fst :
    prodStdSymplecticForm.hamiltonianVectorField (fun y : ℝ⁴ ↦ y.1.2) =
      fun _ ↦ (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) := by
  -- The momentum `p₁` is the linear function `ω(∂_{q₁}, ·)`.
  have h : (fun y : ℝ⁴ ↦ y.1.2) = fun y ↦ (stdSymplecticForm (V := ℝ)).prod stdSymplecticForm
      (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) y := by
    funext y
    simp
  rw [SymplecticForm.hamiltonianVectorField_constSmooth, h]
  exact funext fun x ↦ SymplecticForm.hamiltonianVectorField_apply_left _ _ x

/-- **The canonical relation on `ℝ⁴`.** The Poisson bracket of the first position and momentum is
`{q₁, p₁} = 1`. -/
theorem poissonBracket_prodStdSymplecticForm_fst_comp_fst_snd_comp_fst (x : ℝ⁴) :
    prodStdSymplecticForm.poissonBracket (fun y : ℝ⁴ ↦ y.1.1) (fun y ↦ y.1.2) x = 1 := by
  have hd : fderiv ℝ (fun y : ℝ⁴ ↦ y.1.1) x = (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
    ((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))).fderiv
  rw [SmoothTwoForm.poissonBracket_eq_mvfderiv,
    hamiltonianVectorField_prodStdSymplecticForm_snd_comp_fst]
  -- `{q₁, p₁} = dq₁(X_{p₁}) = dq₁(∂_{q₁})`.
  refine (mvfderiv_eq_fderiv_apply (fun y : ℝ⁴ ↦ y.1.1) x _).trans ?_
  rw [hd]
  simp

/-! ### One integral in two degrees of freedom -/

/-- The position `q₁` on `ℝ⁴`, as a family of one function. -/
def firstPosition (y : ℝ⁴) : Fin 1 → ℝ :=
  fun _ ↦ y.1.1

@[simp]
theorem firstPosition_apply (y : ℝ⁴) (i : Fin 1) : firstPosition y i = y.1.1 :=
  (rfl)

/-- The derivative of `F = q₁` is the projection to the coordinate `q₁`. -/
theorem fderiv_firstPosition (x : ℝ⁴) :
    fderiv ℝ firstPosition x =
      ContinuousLinearMap.pi fun _ ↦ (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
  -- `firstPosition` is this continuous linear map, by definition.
  (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))).fderiv

/-- The position `q₁` is smooth. -/
theorem contMDiff_firstPosition : ContMDiff 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) ∞ firstPosition :=
  -- `firstPosition` is a continuous linear map, by definition.
  (ContinuousLinearMap.pi fun _ : Fin 1 ↦
    (fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))).contDiff.contMDiff

/-- The single integral `q₁` Poisson-commutes with itself. -/
theorem poissonBracket_firstPosition (i j : Fin 1) (x : ℝ⁴) :
    prodStdSymplecticForm.poissonBracket (firstPosition · i) (firstPosition · j) x = 0 :=
  prodStdSymplecticForm.poissonBracket_self _ x

/-- **The position `q₁` is regular everywhere**: its differential never vanishes. -/
theorem isRegularPoint_firstPosition (x : ℝ⁴) :
    IsRegularPoint 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x := by
  rw [isRegularPoint_iff_surjective_fderiv, fderiv_firstPosition]
  intro w
  exact ⟨((w 0, 0), (0, 0)), funext fun i ↦ by simp [Subsingleton.elim i 0]⟩

/-- **One integral in two degrees of freedom is not an integrable system.** The function `q₁` on
`ℝ⁴` is smooth, involutive and regular everywhere, but an integrable system on `ℝ⁴` needs two
integrals. -/
theorem not_isIntegrableSystem_firstPosition :
    ¬ prodStdSymplecticForm.IsIntegrableSystem firstPosition := fun h ↦ by
  have := h.two_mul_card_eq_finrank
  simp at this

/-- The Hamiltonian vector field `X_{q₁} = -∂_{p₁}` is tangent to the levels of `q₁`. -/
theorem hamiltonianVectorField_firstPosition_mem_ker_mfderiv (x : ℝ⁴) :
    prodStdSymplecticForm.hamiltonianVectorField (firstPosition · 0) x ∈
      (mfderiv 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x).ker :=
  (SmoothTwoForm.hamiltonianVectorField_mem_ker_mfderiv_iff
    (contMDiff_firstPosition.mdifferentiableAt (by simp)) (σ := prodStdSymplecticForm) 0).2
    fun i ↦ poissonBracket_firstPosition i 0 x

/-- **The symplectic complement of the levels of `q₁`** is the line spanned by
`X_{q₁} = -∂_{p₁}`. -/
theorem orthogonal_ker_mfderiv_firstPosition (x : ℝ⁴) :
    (isNondegenerate_prodStdSymplecticForm.symplecticFormAt x).orthogonal
        (mfderiv 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x).ker =
      ℝ ∙ (((0 : ℝ), (-1 : ℝ)), ((0 : ℝ), (0 : ℝ))) := by
  rw [isNondegenerate_prodStdSymplecticForm.orthogonal_ker_mfderiv
    (contMDiff_firstPosition.mdifferentiableAt (by simp)), Set.range_unique]
  simp only [firstPosition_apply]
  rw [hamiltonianVectorField_prodStdSymplecticForm_fst_comp_fst]
  rfl

/-- **The levels of `q₁` are coisotropic.** -/
theorem isCoisotropic_ker_mfderiv_firstPosition (x : ℝ⁴) :
    (isNondegenerate_prodStdSymplecticForm.symplecticFormAt x).IsCoisotropic
      (mfderiv 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x).ker :=
  (isNondegenerate_prodStdSymplecticForm.isCoisotropic_ker_mfderiv_iff
    (contMDiff_firstPosition.mdifferentiableAt (by simp))).2
    fun i j ↦ poissonBracket_firstPosition i j x

/-- **The levels of `q₁` are not Lagrangian**: they are three-dimensional in `ℝ⁴`. -/
theorem not_isLagrangian_ker_mfderiv_firstPosition (x : ℝ⁴) :
    ¬ (isNondegenerate_prodStdSymplecticForm.symplecticFormAt x).IsLagrangian
      (mfderiv 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 1 → ℝ) firstPosition x).ker := by
  rw [isNondegenerate_prodStdSymplecticForm.isLagrangian_ker_mfderiv_iff
    (isRegularPoint_firstPosition x) fun i j ↦ poissonBracket_firstPosition i j x]
  simp

/-! ### Noncommuting functions are not momenta of a Darboux chart -/

/-- The first position and momentum `(q₁, p₁)` on `ℝ⁴`, as a family of two functions. -/
def firstPair (y : ℝ⁴) : Fin 2 → ℝ :=
  ![y.1.1, y.1.2]

@[simp]
theorem firstPair_zero (y : ℝ⁴) : firstPair y 0 = y.1.1 :=
  (rfl)

@[simp]
theorem firstPair_one (y : ℝ⁴) : firstPair y 1 = y.1.2 :=
  (rfl)

/-- The derivative of `(q₁, p₁)` is the projection to the first phase plane. -/
theorem fderiv_firstPair (x : ℝ⁴) :
    fderiv ℝ firstPair x =
      ContinuousLinearMap.pi ![(fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)),
        (snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))] := by
  convert (ContinuousLinearMap.pi ![(fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ)),
    (snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) (ℝ × ℝ))]).fderiv using 2
  funext y i
  fin_cases i <;> rfl

/-- The pair `(q₁, p₁)` is smooth. -/
theorem contMDiff_firstPair : ContMDiff 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 2 → ℝ) ∞ firstPair := by
  refine contMDiff_iff_contDiff.2 (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, firstPair_zero, firstPair_one] <;>
    fun_prop

/-- **The functions `q₁` and `p₁` are independent at every point of `ℝ⁴`.** -/
theorem isRegularPoint_firstPair (x : ℝ⁴) :
    IsRegularPoint 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, Fin 2 → ℝ) firstPair x := by
  rw [isRegularPoint_iff_surjective_fderiv, fderiv_firstPair]
  intro w
  refine ⟨((w 0, w 1), (0, 0)), funext fun i ↦ ?_⟩
  fin_cases i <;> simp

/-- **`q₁` and `p₁` are never both momenta of a Darboux chart.** If, on the source of a Darboux
chart of `ℝ⁴` containing a point, `q₁` is the momentum `pᵢ`, then `p₁` is not the momentum `pⱼ`:
momenta Poisson-commute, while `{q₁, p₁} = 1`. -/
theorem not_eqOn_snd_fst_of_eqOn_fst_fst {ι : Type*} [Fintype ι]
    {chart : PartialDiffeomorph 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) ℝ⁴ ((ι → ℝ) × (ι → ℝ)) ∞}
    (hform : prodStdSymplecticForm.IsDarbouxChart chart) {x : ℝ⁴} (hx : x ∈ chart.source)
    {i j : ι} (hq : EqOn (fun y : ℝ⁴ ↦ y.1.1) (fun z ↦ (chart z).2 i) chart.source) :
    ¬ EqOn (fun y : ℝ⁴ ↦ y.1.2) (fun z ↦ (chart z).2 j) chart.source := fun hp ↦ by
  have h := hform.poissonBracket_eq_zero_of_eqOn_snd hq hp hx
  rw [poissonBracket_prodStdSymplecticForm_fst_comp_fst_snd_comp_fst] at h
  exact one_ne_zero h

/-- **The commuting hypothesis of the Carathéodory–Jacobi–Lie theorem is not removable.** The
functions `(q₁, p₁)` on `ℝ⁴` are smooth with independent differentials everywhere
(`isRegularPoint_firstPair`), but no Darboux chart of `ℝ⁴` near a point has them as its momenta. -/
theorem not_exists_isDarbouxChart_snd_eq_firstPair (x : ℝ⁴) :
    ¬ ∃ chart : PartialDiffeomorph 𝓘(ℝ, ℝ⁴) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ℝ⁴
        ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞,
      x ∈ chart.source ∧ (∀ y ∈ chart.source, ∀ i, (chart y).2 i = firstPair y i) ∧
        prodStdSymplecticForm.IsDarbouxChart chart := by
  rintro ⟨chart, hx, hsnd, hform⟩
  exact not_eqOn_snd_fst_of_eqOn_fst_fst hform hx (i := 0) (j := 1)
    (fun y hy ↦ ((hsnd y hy 0).trans (firstPair_zero y)).symm)
    (fun y hy ↦ ((hsnd y hy 1).trans (firstPair_one y)).symm)

end TauCeti.Examples.IntegrableSystem
