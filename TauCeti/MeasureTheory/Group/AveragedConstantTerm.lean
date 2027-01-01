/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitalIntegral
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-!
# Averaged constant terms and orbital integrals

Let `N` and `K` be subgroups of a group `G` with measures `dn` and `dk`. The **averaged constant
term** of a function `f` on `G` is

`F(a) = ∫_K ∫_N f(k⁻¹ a n k) dn dk`.

In the applications `G = N M K` is an Iwasawa decomposition, `N` is the unipotent radical of a
parabolic subgroup with Levi subgroup `M`, and `a ∈ M`. The averaged constant term determines the
orbital integrals of `f` at the elements `γ` centralized by `M` for which `n ↦ γ⁻¹ n⁻¹ γ n` is a
bijection of `N`, for instance at the regular elements of a split torus `M`
(`MeasureTheory.Measure.smul_orbitalMeasure_eq_smul_map`): the invariant measure on the conjugacy
class of `γ` is a multiple of the image of `dn dk` under `(n, k) ↦ k⁻¹ γ n k`. So these orbital
integrals vanish if `F = 0`.

A function `f` is **strongly cuspidal** along `N` if `∫_N f(x n y) dn = 0` for all `x, y ∈ G`. This
implies `F = 0`.

## Main definitions

* `MeasureTheory.Measure.averagedConstantTerm`: the averaged constant term.
* `MeasureTheory.Measure.IsStronglyCuspidal`: strongly cuspidal functions.

## Main results

* `MeasureTheory.Measure.averagedConstantTerm_smul_of_forall`: the averaged constant term of the
  product with a function which is constant on the elements `k⁻¹ a n k`.
* `MeasureTheory.Measure.averagedConstantTerm_smul_of_charpoly`: on the diagonal torus of `GL_n`,
  the averaged constant term of the product with a function of the characteristic polynomial.
* `MeasureTheory.Measure.smul_orbitalMeasure_eq_smul_map`: the measure on the conjugacy class of `γ`
  in Iwasawa coordinates.
* `MeasureTheory.Measure.integral_orbitalMeasure_eq_smul_averagedConstantTerm`: the orbital integral
  as a multiple of the averaged constant term.
* `MeasureTheory.Measure.IsStronglyCuspidal.averagedConstantTerm_eq_zero`: the averaged constant
  term of a strongly cuspidal function is zero.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
-/

public section

open MeasureTheory Set Function
open scoped ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] {N K : Subgroup G}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The averaged constant term -/

section AveragedConstantTerm

/-- The **averaged constant term** `F(a) = ∫_K ∫_N f(k⁻¹ a n k) dn dk` of a function `f` on `G`, for
measures `lam` on `N` and `κ` on `K`. -/
noncomputable def averagedConstantTerm (lam : Measure N) (κ : Measure K) (f : G → E) (a : G) : E :=
  ∫ k : K, ∫ n : N, f ((k : G)⁻¹ * (a * n) * k) ∂lam ∂κ

variable (lam : Measure N) (κ : Measure K)

theorem averagedConstantTerm_def (f : G → E) (a : G) :
    lam.averagedConstantTerm κ f a = ∫ k : K, ∫ n : N, f ((k : G)⁻¹ * (a * n) * k) ∂lam ∂κ :=
  (rfl)

@[simp]
theorem averagedConstantTerm_zero : lam.averagedConstantTerm κ (0 : G → E) = 0 := by
  ext a
  simp [averagedConstantTerm_def]

@[simp]
theorem averagedConstantTerm_neg (f : G → E) :
    lam.averagedConstantTerm κ (-f) = -lam.averagedConstantTerm κ f := by
  ext a
  simp [averagedConstantTerm_def, integral_neg]

@[simp]
theorem averagedConstantTerm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : G → E) :
    lam.averagedConstantTerm κ (c • f) = c • lam.averagedConstantTerm κ f := by
  ext a
  simp [averagedConstantTerm_def, integral_smul]

/-- If `f` transforms by the scalar `c` under translation by the central element `z`, then so does
its averaged constant term. -/
theorem averagedConstantTerm_mul_of_mem_center {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] {f : G → E} {z : G} (hz : z ∈ Subgroup.center G)
    {c : 𝕜} (hf : ∀ g, f (z * g) = c • f g) (a : G) :
    lam.averagedConstantTerm κ f (z * a) = c • lam.averagedConstantTerm κ f a := by
  have h (k : K) (n : N) : (k : G)⁻¹ * (z * a * n) * k = z * ((k : G)⁻¹ * (a * n) * k) := by
    simp only [← mul_assoc, Subgroup.mem_center_iff.1 hz (k : G)⁻¹]
  simp [averagedConstantTerm_def, h, hf, integral_smul]

/-- If `Φ` is constant on the elements `k⁻¹ a n k`, multiplication by `Φ` multiplies the averaged
constant term at `a` by `Φ a`. -/
theorem averagedConstantTerm_smul_of_forall {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    [CompleteSpace E] (f : G → 𝕜) {Φ : G → E} {a : G}
    (hΦ : ∀ (k : K) (n : N), Φ ((k : G)⁻¹ * (a * n) * k) = Φ a) :
    lam.averagedConstantTerm κ (fun g ↦ f g • Φ g) a = lam.averagedConstantTerm κ f a • Φ a := by
  simp [averagedConstantTerm_def, hΦ, integral_smul_const]

open Matrix TauCeti in
/-- Let `N` be the group of upper unitriangular matrices in `GL_n`. If `Φ g` depends only on the
characteristic polynomial of `g`, multiplication by `Φ` multiplies the averaged constant term at a
diagonal matrix by the value of `Φ` there. -/
theorem averagedConstantTerm_smul_of_charpoly {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] [MeasurableSpace (GL ι R)] {K : Subgroup (GL ι R)} {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [CompleteSpace E] (lam : Measure (upperUnitriangularGroup ι R))
    (κ : Measure K) (f : GL ι R → 𝕜) {Φ : GL ι R → E}
    (hΦ : ∀ g h : GL ι R, g.val.charpoly = h.val.charpoly → Φ g = Φ h) (t : ι → Rˣ) :
    lam.averagedConstantTerm κ (fun g ↦ f g • Φ g) (GeneralLinearGroup.diagonal t) =
      lam.averagedConstantTerm κ f (GeneralLinearGroup.diagonal t) •
        Φ (GeneralLinearGroup.diagonal t) := by
  refine averagedConstantTerm_smul_of_forall lam κ f fun k n ↦ hΦ _ _ ?_
  rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj', Units.val_mul,
    GeneralLinearGroup.coe_diagonal_apply]
  exact (UpperUnitriangularGroup.mem_iff.1 n.property).charpoly_diagonal_mul _

variable {lam κ}

/-- The averaged constant term is additive, for functions integrable over `N × K`. -/
theorem averagedConstantTerm_add [SFinite lam] [SFinite κ] {f g : G → E} {a : G}
    (hf : Integrable (fun p : N × K ↦ f ((p.2 : G)⁻¹ * (a * p.1) * p.2)) (lam.prod κ))
    (hg : Integrable (fun p : N × K ↦ g ((p.2 : G)⁻¹ * (a * p.1) * p.2)) (lam.prod κ)) :
    lam.averagedConstantTerm κ (f + g) a =
      lam.averagedConstantTerm κ f a + lam.averagedConstantTerm κ g a := by
  have h := integral_add hf hg
  rw [integral_prod_symm _ hf, integral_prod_symm _ hg, integral_prod_symm _ (by exact hf.add hg)]
    at h
  simpa only [averagedConstantTerm_def, Pi.add_apply] using h

/-- The averaged constant term at `a` is the integral of `f` for the image of `dn dk` under
`(n, k) ↦ k⁻¹ a n k`. -/
theorem integral_map_eq_averagedConstantTerm [MeasurableMul₂ G] [MeasurableInv G] [SFinite lam]
    [SFinite κ] {f : G → E} {a : G}
    (hf : AEStronglyMeasurable f ((lam.prod κ).map fun p ↦ (p.2 : G)⁻¹ * (a * p.1) * p.2))
    (hi : Integrable (fun p : N × K ↦ f ((p.2 : G)⁻¹ * (a * p.1) * p.2)) (lam.prod κ)) :
    ∫ g, f g ∂(lam.prod κ).map (fun p ↦ (p.2 : G)⁻¹ * (a * p.1) * p.2) =
      lam.averagedConstantTerm κ f a := by
  rw [integral_map (by fun_prop) hf, integral_prod_symm _ hi, averagedConstantTerm_def]

end AveragedConstantTerm

/-! ### Orbital integrals -/

section Orbital

variable [MeasurableMul₂ G] [MeasurableInv G] {H : Subgroup G}
  {lam : Measure N} [SFinite lam] {κ : Measure K} [SFinite κ]
  {ν : Measure H} [SFinite ν] [HasOrbitCutoff ν G] {μ : Measure G} {γ : G} {c J : ℝ≥0∞}

/-- **The orbital measure in Iwasawa coordinates.** Let `γ` be centralized by `H`. Suppose that
`dm dn dk` is `c μ` in the coordinates `m n k` of `G = H N K`, and that the substitution
`n⁻¹ γ n = γ n'` multiplies integrals over `N` by `J`. Then `c` times the orbital measure of `γ`,
for the measures `μ` on `G` and `ν` on `H`, is `J` times the image of `dn dk` under
`(n, k) ↦ k⁻¹ γ n k`. -/
theorem smul_orbitalMeasure_eq_smul_map (hH : H ≤ Subgroup.centralizer {γ})
    (h_iwa : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ k : K, ∫⁻ m : H, ∫⁻ n : N, f (m * n * k) ∂lam ∂ν ∂κ = c * ∫⁻ g, f g ∂μ)
    (h_comm : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ n : N, f ((n : G)⁻¹ * γ * n) ∂lam = J * ∫⁻ n : N, f (γ * n) ∂lam) :
    c • μ.orbitalMeasure ν hH =
      J • (lam.prod κ).map fun p ↦ (p.2 : G)⁻¹ * (γ * p.1) * p.2 := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  have hβ := ν.isOrbitCutoff_orbitCutoff (X := G)
  have hβm := hβ.measurable
  rw [lintegral_smul_measure, lintegral_smul_measure,
    lintegral_orbitalMeasure _ _ _ hf.aemeasurable, lintegral_map hf (by fun_prop),
    lintegral_prod_symm _ (by fun_prop), cutoffMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ hβm (by fun_prop), smul_eq_mul, smul_eq_mul,
    ← h_iwa _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun k ↦ ?_
  rw [← h_comm (fun g ↦ f ((k : G)⁻¹ * g * k)) (by fun_prop),
    lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun n ↦ ?_
  -- The integrand depends on `m` only through the cutoff, whose integral over `H` is `1`.
  have h (m : H) : (m * n * k : G)⁻¹ * γ * (m * n * k) = (k : G)⁻¹ * ((n : G)⁻¹ * γ * n) * k := by
    have hm := Subgroup.mem_centralizer_singleton_iff.1 (hH m.property)
    calc _ = (k : G)⁻¹ * (n : G)⁻¹ * ((m : G)⁻¹ * (γ * m)) * n * k := by group
      _ = _ := by rw [← hm]; group
  have h_one := hβ.lintegral_smul ((n : G) * k)
  simp only [Subgroup.smul_def, smul_eq_mul, ← mul_assoc] at h_one
  simp only [Pi.mul_apply, h]
  rw [lintegral_mul_const _ (by fun_prop), h_one, one_mul]

/-- **Orbital integrals are multiples of averaged constant terms.** In the setting of
`MeasureTheory.Measure.smul_orbitalMeasure_eq_smul_map`, with `0 < c < ∞`, the orbital integral of
`f` at `γ` is `J / c` times the averaged constant term of `f` at `γ`. -/
theorem integral_orbitalMeasure_eq_smul_averagedConstantTerm (hH : H ≤ Subgroup.centralizer {γ})
    (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (h_iwa : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ k : K, ∫⁻ m : H, ∫⁻ n : N, f (m * n * k) ∂lam ∂ν ∂κ = c * ∫⁻ g, f g ∂μ)
    (h_comm : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ n : N, f ((n : G)⁻¹ * γ * n) ∂lam = J * ∫⁻ n : N, f (γ * n) ∂lam)
    {f : G → E}
    (hf : AEStronglyMeasurable f ((lam.prod κ).map fun p ↦ (p.2 : G)⁻¹ * (γ * p.1) * p.2))
    (hi : Integrable (fun p : N × K ↦ f ((p.2 : G)⁻¹ * (γ * p.1) * p.2)) (lam.prod κ)) :
    ∫ g, f g ∂μ.orbitalMeasure ν hH = (J / c).toReal • lam.averagedConstantTerm κ f γ := by
  have h : μ.orbitalMeasure ν hH =
      (J / c) • (lam.prod κ).map fun p ↦ (p.2 : G)⁻¹ * (γ * p.1) * p.2 := by
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← smul_orbitalMeasure_eq_smul_map hH h_iwa h_comm,
      smul_smul, ENNReal.inv_mul_cancel hc₀ hc, one_smul]
  rw [h, integral_smul_measure, integral_map_eq_averagedConstantTerm hf hi]

end Orbital

/-! ### Strongly cuspidal functions -/

section StronglyCuspidal

/-- A function `f` on `G` is **strongly cuspidal** along the subgroup `N` with measure `lam` if
`∫_N f(x n y) dn = 0` for all `x, y ∈ G`. -/
def IsStronglyCuspidal (lam : Measure N) (f : G → E) : Prop :=
  ∀ x y : G, ∫ n : N, f (x * n * y) ∂lam = 0

variable {lam : Measure N} {f g : G → E}

theorem isStronglyCuspidal_iff :
    lam.IsStronglyCuspidal f ↔ ∀ x y : G, ∫ n : N, f (x * n * y) ∂lam = 0 :=
  Iff.rfl

namespace IsStronglyCuspidal

theorem integral_eq_zero (hf : lam.IsStronglyCuspidal f) (x y : G) :
    ∫ n : N, f (x * n * y) ∂lam = 0 :=
  hf x y

variable (lam) in
@[simp]
theorem zero : lam.IsStronglyCuspidal (0 : G → E) := fun _ _ ↦ by simp

theorem neg (hf : lam.IsStronglyCuspidal f) : lam.IsStronglyCuspidal (-f) := fun x y ↦ by
  simp [integral_neg, hf.integral_eq_zero]

theorem add (hf : lam.IsStronglyCuspidal f) (hg : lam.IsStronglyCuspidal g)
    (hfi : ∀ x y : G, Integrable (fun n : N ↦ f (x * n * y)) lam)
    (hgi : ∀ x y : G, Integrable (fun n : N ↦ g (x * n * y)) lam) :
    lam.IsStronglyCuspidal (f + g) := fun x y ↦ by
  simp only [Pi.add_apply]
  rw [integral_add (hfi x y) (hgi x y), hf.integral_eq_zero, hg.integral_eq_zero, add_zero]

theorem const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (hf : lam.IsStronglyCuspidal f) (c : 𝕜) :
    lam.IsStronglyCuspidal (c • f) := fun x y ↦ by
  simp [integral_smul, hf.integral_eq_zero]

/-- Two-sided translates of strongly cuspidal functions are strongly cuspidal. -/
theorem comp_mul_mul (hf : lam.IsStronglyCuspidal f) (a b : G) :
    lam.IsStronglyCuspidal fun g ↦ f (a * g * b) := fun x y ↦ by
  simpa only [mul_assoc] using hf.integral_eq_zero (a * x) (y * b)

/-- **The averaged constant term of a strongly cuspidal function is zero.** -/
theorem averagedConstantTerm_eq_zero (hf : lam.IsStronglyCuspidal f) (κ : Measure K) :
    lam.averagedConstantTerm κ f = 0 := by
  ext a
  simp [averagedConstantTerm_def, ← mul_assoc, hf.integral_eq_zero]

end IsStronglyCuspidal

end StronglyCuspidal

end MeasureTheory.Measure
