/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Invariance
public import TauCeti.Geometry.Symplectic.Floer.Plane.ModelKernel
public import TauCeti.Geometry.Symplectic.Floer.Plane.Quadratic
import TauCeti.Analysis.InnerProductSpace.Calculus

/-!
# The index of PSS planes with the quadratic model end

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, a symplectic
vector space for `ω = Im ⟪·, ·⟫` (`TauCeti.imInnerSymplecticForm`) with the compatible complex
structure `i`, and let `0 < c < 2π`. The constant map `0` is a finite-energy solution of the
Floer equation of the positive PSS plane for the quadratic Hamiltonian `(c / 2) ‖y‖²`
(`TauCeti.Floer.PSSPlane.perturbation`), asymptotic to the constant orbit at the origin, which is
nondegenerate of Conley–Zehnder index `-n`
(`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo`). This file computes the index of the
realization `D : W^{1,2}(ℂ, F) → L²(ℂ, F)` of its linearized operator
(`TauCeti.SymplecticForm.floerConformalSobolevOperator` for the cylindrical weight
`TauCeti.Floer.PSSPlane.cylindricalWeight`), and of every operator of a PSS plane that agrees with
this model far out on the end. These are the reference values of the index of PSS planes: the
index along a plane asymptotic to another orbit differs from them by the index of a cylinder
operator glued into the end.

* **The model operator is bijective.** It is injective for `c ≥ 0`
  (`TauCeti.SymplecticForm.injective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`)
  and onto for `c < 2π` off `2πℤ`
  (`TauCeti.SymplecticForm.surjective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`),
  so for `0 < c < 2π` it is bijective
  (`TauCeti.SymplecticForm.bijective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`)
  and has index `0`
  (`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`).
  Since the origin has Conley–Zehnder index `-n`, this index is `n + CZ(0)`.
* **Operators with the model end.** Let `p` be the positive or the negative PSS plane, with end
  sign `ε = ±1`, and let `0 < ε c < 2π`. Let `(J, K_s, K_t, u)` be data of the plane that agree with
  the model on the end `‖w‖ > r`: there `J = i`, `u = 0`, and `(K_s, K_t)` is the perturbation of
  `p` given by `(c / 2) ‖y‖²`. If `J` tames `ω`, is `C³` along `u` and compatible with `ω` along
  `u` over the disc `‖w‖ ≤ r`, `u` is `C³` and `(K_s, K_t)` is `C²` along `u`, then the
  realization of the linearized operator of `(J, K_s, K_t)` along `u` is Fredholm of index `0`
  (`isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq`, in the
  namespace `TauCeti.SymplecticForm`). Neither `u` nor the structure nor the perturbation need
  solve or match anything over the disc. For the negative plane the origin has Conley–Zehnder
  index `n`, since `-2π < c < 0`, and the index `0` is `n - CZ(0)`.

For the positive plane the second statement transports the first along the invariance of the
index of a PSS plane under the data over the disc, applied three times: first to the map, from
`0` to `u` with the standard structure
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pssPlane_map`), then to the
almost complex structure along `u`, from `i` to `J`
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_pssPlane_almostComplex`), and
last to the perturbation
(`isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation`, in the
namespace `TauCeti.SymplecticForm`). On the end every intermediate operator is that of the model,
along a map equal to `0` near each point of the end, so it inherits the Floer equation and the
zero energy of the model there. The negative plane given by `(c / 2) ‖y‖²` is the positive plane
given by `(-c / 2) ‖y‖²` (`TauCeti.Floer.PSSPlane.perturbation_negative`).

## Main results

* `TauCeti.SymplecticForm.bijective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`:
  for `0 < c < 2π` the model operator is bijective.
* `TauCeti.SymplecticForm.index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq`: for
  `0 < c < 2π` the model operator has index `0`.
* `isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq`, in the
  namespace `TauCeti.SymplecticForm`: every operator of a PSS plane whose data agree with the
  model on the end is Fredholm of index `0`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and their Fredholm theory.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the index of `∂s + J ∂t + S` and its dependence on
  the asymptotic operators.
-/

public section

noncomputable section

open Complex Real Function Set Filter MeasureTheory
open scoped Topology ENNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- No `c` with `0 < c < 2π` is an integer multiple of `2π`. -/
private theorem ne_two_mul_pi_mul_intCast {c : ℝ} (hc₀ : 0 < c) (hc : c < 2 * π) (k : ℤ) :
    c ≠ 2 * π * k := by
  rintro rfl
  have h₀ : (0 : ℝ) < k := pos_of_mul_pos_right hc₀ (by positivity)
  have h₁ : (k : ℝ) < 1 := by nlinarith [pi_pos]
  have : 0 < k := by exact_mod_cast h₀
  have : k < 1 := by exact_mod_cast h₁
  omega

/-- **The quadratic model plane is bijective.** Let `F` be a finite-dimensional complex inner
product space with the symplectic form `Im ⟪·, ·⟫` and the complex structure `i`, and let
`0 < c < 2π`. Along the constant map `0`, the realization `D : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the
linearized operator of the positive PSS plane of `(c / 2) ‖y‖²` is bijective. -/
theorem bijective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq {c : ℝ} (hc₀ : 0 < c)
    (hc : c < 2 * π) :
    Bijective ((imInnerSymplecticForm F).floerConformalSobolevOperator univ
      PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)) :=
  ⟨injective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc₀.le,
    surjective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc
      (ne_two_mul_pi_mul_intCast hc₀ hc)⟩

/-- **The quadratic model plane has index zero.** For `0 < c < 2π`, the realization
`D : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized operator of the positive PSS plane of
`(c / 2) ‖y‖²` along the constant map `0` has index `0`. Its asymptotic orbit, the origin, has
Conley–Zehnder index `-n` (`TauCeti.orbitConleyZehnderIndex_mul_norm_sq_of_mem_Ioo`), so this is
the value `n + CZ(0)`. -/
theorem index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq {c : ℝ} (hc₀ : 0 < c)
    (hc : c < 2 * π) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ
      PSSPlane.cylindricalWeight
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
      (fun _ ↦ 0)).index = 0 :=
  ContinuousLinearMap.index_eq_zero_of_bijective _
    (bijective_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc₀ hc)

omit [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] in
/-- A map of the plane that vanishes on the end `‖w‖ > r` vanishes near every point of the end,
which is open. -/
private theorem eventuallyEq_zero_of_end {u : ℝ × ℝ → F} {r : ℝ}
    (hur : ∀ z, r < ‖equivRealProdCLM.symm z‖ → u z = 0) {z : ℝ × ℝ}
    (hz : r < ‖equivRealProdCLM.symm z‖) : u =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have hEo : IsOpen {z : ℝ × ℝ | r < ‖equivRealProdCLM.symm z‖} :=
    isOpen_lt continuous_const (by fun_prop)
  exact Filter.eventuallyEq_of_mem (hEo.mem_nhds hz) hur

/-- A map of the plane that vanishes near a point solves there the Floer equation of the positive
PSS plane of `(c / 2) ‖y‖²` for the standard complex structure, as the constant map `0` does. -/
private theorem isComplexLinearMap_perturbedFDeriv_of_eventuallyEq_zero (c : ℝ) {u : ℝ × ℝ → F}
    {z : ℝ × ℝ} (h : u =ᶠ[𝓝 z] fun _ ↦ 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.ofComplexModule F)
      ((imInnerSymplecticForm F).perturbedFDeriv
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
        u z : ℝ × ℝ →ₗ[ℝ] F) := by
  rw [perturbedFDeriv_congr_of_eventuallyEq _ _ _ h, perturbedFDeriv_positive_div_two_mul_norm_sq,
    ContinuousLinearMap.toLinearMap_zero]
  exact isComplexLinearMap_zero _ _

/-- A map of the plane that vanishes on the end `‖w‖ > r` has zero energy there for the positive
PSS plane of `(c / 2) ‖y‖²`. -/
private theorem setLIntegral_floerEnergyDensity_eq_zero_of_end (c : ℝ) {u : ℝ × ℝ → F} {r : ℝ}
    (hur : ∀ z, r < ‖equivRealProdCLM.symm z‖ → u z = 0) :
    ∫⁻ z in {z | r < ‖equivRealProdCLM.symm z‖},
      ENNReal.ofReal ((imInnerSymplecticForm F).floerEnergyDensity
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
        u z) = 0 := by
  have hEo : IsOpen {z : ℝ × ℝ | r < ‖equivRealProdCLM.symm z‖} :=
    isOpen_lt continuous_const (by fun_prop)
  rw [setLIntegral_congr_fun hEo.measurableSet (g := fun _ ↦ 0) fun z hz ↦ ?_, lintegral_zero]
  rw [floerEnergyDensity_congr_of_eventuallyEq _ _ _ (eventuallyEq_zero_of_end hur hz),
    floerEnergyDensity_def, perturbedFDeriv_positive_div_two_mul_norm_sq]
  simp

/-- The case of the positive plane of
`isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq`: its
operator is joined to the model operator by changing, over the disc, first the map, then the
almost complex structure, then the perturbation. -/
private theorem isFredholm_and_index_eq_zero_of_end_positive_div_two_mul_norm_sq
    {c : ℝ} (hc₀ : 0 < c) (hc : c < 2 * π) {J : ℝ × ℝ → F → AlmostComplexStructure F} {r : ℝ}
    {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z, ‖equivRealProdCLM.symm z‖ ≤ r → (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiff ℝ 3 u) (hur : ∀ z, r < ‖equivRealProdCLM.symm z‖ → u z = 0)
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKsr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦
        positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
    (hKtr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦
        positive.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index = 0 := by
  -- The data of the model: the Hamiltonian, its orbit `0` in `K = {0}`, and the standard
  -- structure, which is compatible with `ω`.
  have hH : Periodic (fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2) 1 := fun _ ↦ rfl
  have hHs : ContDiff ℝ 4 (uncurry fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2) :=
    (contDiff_div_two_mul_norm_sq ℂ c).comp contDiff_snd
  have hL := lipschitzWith_timeDependentHamiltonianSuspension_mul_norm_sq (G := F) (c / 2)
  have hi : (imInnerSymplecticForm F).Compatible (AlmostComplexStructure.ofComplexModule F) :=
    imInnerSymplecticForm_compatible
  have hnd (x : ℝ → F) (_ : Periodic x 1) (_ : ∀ t, HasDerivAt x
      ((imInnerSymplecticForm F).hamiltonianVectorField (c / 2 * ‖·‖ ^ 2) (x t)) t)
      (hx : ∀ t, x t ∈ ({0} : Set F)) :
      IsNondegenerateFixedPt 𝓘(ℝ, F)
        ((imInnerSymplecticForm F).timeDependentHamiltonianFlow _ hL 0 1) (x 0) := by
    rw [show x 0 = 0 from hx 0]
    exact isNondegenerateFixedPt_timeDependentHamiltonianFlow_mul_norm_sq_zero (c / 2) _
      fun k hk ↦ ne_two_mul_pi_mul_intCast hc₀ hc k (by linarith)
  have huK (z : ℝ × ℝ) (hz : r < ‖equivRealProdCLM.symm z‖) : u z ∈ ({0} : Set F) := hur z hz
  have hF (z : ℝ × ℝ) (hz : r < ‖equivRealProdCLM.symm z‖) :=
    isComplexLinearMap_perturbedFDeriv_of_eventuallyEq_zero c (eventuallyEq_zero_of_end hur hz)
  -- `u` has zero, hence finite, energy on the end, as `0` does.
  have hE := (setLIntegral_floerEnergyDensity_eq_zero_of_end c hur).trans_ne ENNReal.zero_ne_top
  -- The map, from `0` to `u`, for the standard structure.
  have hmap := index_floerConformalSobolevOperator_eq_of_pssPlane_map _ hH hHs hL
    isCompact_singleton (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const
    (fun _ ↦ rfl) (fun _ _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (u := fun _ ↦ 0) (fun _ _ _ ↦ contDiffAt_const) (fun _ _ ↦ rfl) contDiff_const hu hur
    (fun _ _ _ _ ↦ hi) (fun _ _ ↦ rfl)
    (fun _ _ ↦ isComplexLinearMap_perturbedFDeriv_of_eventuallyEq_zero c (by rfl))
    ((setLIntegral_floerEnergyDensity_eq_zero_of_end c fun _ _ ↦ rfl).trans_ne
      ENNReal.zero_ne_top) hnd
  -- The structure, from `i` to `J`, along `u`.
  have hJ' := index_floerConformalSobolevOperator_eq_of_pssPlane_almostComplex _ hH hHs hL
    isCompact_singleton (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) contDiff_const
    (fun _ ↦ rfl) (fun _ _ _ ↦ hi) (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ ↦ contDiffAt_const) hJ (fun _ _ ↦ hi.tames) hJt (fun _ _ ↦ rfl) hJr hu (fun _ _ ↦ hi)
    hJc huK hF hE hnd
  -- The perturbation, for `J` along `u`.
  have hK := isFredholm_floerConformalSobolevOperator_and_index_eq_of_pssPlane_perturbation _ hH
    hHs hL isCompact_singleton (Jq := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    contDiff_const (fun _ ↦ rfl) (fun _ _ _ ↦ hi) hJ hJr hu hJc huK
    (fun z hz ↦ by rw [hJr z hz]; exact hF z hz) hE hnd hKs hKt hKsr hKtr
  refine ⟨hK.1, ?_⟩
  rw [hK.2, hJ', hmap]
  exact index_floerConformalSobolevOperator_positive_div_two_mul_norm_sq hc₀ hc

/-- **PSS planes with the quadratic model end have index zero.** Let `F` be a finite-dimensional
complex inner product space with the symplectic form `ω = Im ⟪·, ·⟫`, let `p` be the positive or
the negative PSS plane, with end sign `ε = ±1`, and let `0 < ε c < 2π`. Let `(J, K_s, K_t, u)` be
data of the plane that agree on the end `‖w‖ > r` with the quadratic model: there `J` is the
complex structure `i`, `u = 0`, and `(K_s, K_t)` is the perturbation of the PSS plane `p` given by
`(c / 2) ‖y‖²`. Let `J` tame `ω`, be `C³` along `u` and compatible with `ω` along `u` over the disc
`‖w‖ ≤ r`, let `u` be `C³` and `(K_s, K_t)` be `C²` along `u`. Then the realization
`D_u : W^{1,2}(ℂ, F) → L²(ℂ, F)` of the linearized Floer operator of `(J, K_s, K_t)` along `u` is
Fredholm of index `0`.

The negative plane given by `(c / 2) ‖y‖²` is the positive plane given by `(-c / 2) ‖y‖²`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), which is why the condition is on `ε c`. -/
theorem isFredholm_floerConformalSobolevOperator_and_index_eq_zero_of_end_div_two_mul_norm_sq
    (p : PSSPlane) {c : ℝ} (hc₀ : 0 < p.endSign * c) (hc : p.endSign * c < 2 * π)
    {J : ℝ × ℝ → F → AlmostComplexStructure F} {r : ℝ} {u : ℝ × ℝ → F} {Ks Kt : ℝ × ℝ → F → ℝ}
    (hJ : ∀ z, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × F ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      J z = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJc : ∀ z, ‖equivRealProdCLM.symm z‖ ≤ r → (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hu : ContDiff ℝ 3 u) (hur : ∀ z, r < ‖equivRealProdCLM.symm z‖ → u z = 0)
    (hKs : ∀ z, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z, ContDiffAt ℝ 2 (uncurry Kt) (z, u z))
    (hKsr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦ p.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
    (hKtr : ∀ z, r < ‖equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦ p.perturbation (fun _ y ↦ c / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ∧
    ((imInnerSymplecticForm F).floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index = 0 := by
  cases p with
  | positive =>
    rw [endSign_positive, one_mul] at hc₀ hc
    exact isFredholm_and_index_eq_zero_of_end_positive_div_two_mul_norm_sq hc₀ hc hJ hJt hJr hJc
      hu hur hKs hKt hKsr hKtr
  | negative =>
    rw [endSign_negative, neg_one_mul] at hc₀ hc
    have h : negative.perturbation (fun (_ : ℝ) (y : F) ↦ c / 2 * ‖y‖ ^ 2) =
        positive.perturbation fun _ y ↦ -c / 2 * ‖y‖ ^ 2 := by
      rw [perturbation_negative]
      congr 1
      funext _ y
      ring
    rw [h] at hKsr hKtr
    exact isFredholm_and_index_eq_zero_of_end_positive_div_two_mul_norm_sq hc₀ hc hJ hJt hJr hJc
      hu hur hKs hKt hKsr hKtr

end TauCeti.SymplecticForm
