/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.Lattice.Complexification.Space
public import TauCeti.Analysis.Normed.Order.PrincipalIdeal.ContinuousMap
public import TauCeti.Topology.ContinuousMap.Complexification
import TauCeti.Algebra.Order.Module.Lattice
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Order.Lattice.Basic
import TauCeti.Topology.ContinuousMap.PiLp

/-!
# Complex principal ideals as continuous functions

The representation of a real principal order ideal by a lattice homomorphism
`J : C(K, ℝ) →L[ℝ] E` extends to a complex representation in any lattice complexification
`L` of `E`. The operator `L.complexifyContinuousMap J` acts by `J` on both coordinates
and sends pointwise complex modulus to lattice modulus. Consequently its ambient operator
norm is that of `J` and is attained at the constant function one, while the order-unit norm
associated with `J 1` is the uniform norm.

Taking the generator to be the lattice power sum of the moduli of a finite family gives
continuous representatives with pointwise sequence norm one. This permits estimates on
the family using a single operator on complex continuous functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Appendix F and Corollary 7.2.13 (real principal ideals and lattice concavity).
-/

public noncomputable section

namespace TauCeti.LatticeComplexification

open Complexification

universe v

variable {E : Type v} {Z K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [HasSolidNorm E] [IsOrderedModule ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [TopologicalSpace K] [CompactSpace K]
  (L : LatticeComplexification E Z)

/-- Extend a real operator on continuous functions to complex functions by applying it
to the real and imaginary parts, with values in the given lattice complexification. -/
def complexifyContinuousMap (J : C(K, ℝ) →L[ℝ] E) : C(K, ℂ) →L[ℂ] Z :=
  L.coordsCLE.symm.toContinuousLinearMap.comp
    (J.complexify.comp (equivContinuousMap K).symm.toContinuousLinearEquiv.toContinuousLinearMap)

variable {J : C(K, ℝ) →L[ℝ] E}

/-- The coordinates of the extension are given by the ordinary complexification of `J`. -/
@[simp]
theorem coords_complexifyContinuousMap (J : C(K, ℝ) →L[ℝ] E) (f : C(K, ℂ)) :
    L.coords (L.complexifyContinuousMap J f) = J.complexify ((equivContinuousMap K).symm f) := by
  simp [complexifyContinuousMap]

/-- On real-valued functions the extension agrees with `J` in the real copy of `E`. -/
@[simp]
theorem complexifyContinuousMap_ofReal (J : C(K, ℝ) →L[ℝ] E) (g : C(K, ℝ)) :
    L.complexifyContinuousMap J (equivContinuousMap K (ofReal g)) =
      L.coords.symm (ofReal (J g)) := by
  apply L.coords.injective
  simp

/-- The extension sends the constant function one to `J 1` in the real copy of `E`. -/
@[simp]
theorem complexifyContinuousMap_one (J : C(K, ℝ) →L[ℝ] E) :
    L.complexifyContinuousMap J 1 = L.coords.symm (ofReal (J 1)) := by
  rw [← L.complexifyContinuousMap_ofReal]
  congr 1
  ext t
  rw [equivContinuousMap_ofReal]
  simp

/-- Agreement on real-valued functions characterizes the complex-linear extension of `J`. -/
theorem eq_complexifyContinuousMap_iff (J : C(K, ℝ) →L[ℝ] E) (T : C(K, ℂ) →L[ℂ] Z) :
    T = L.complexifyContinuousMap J ↔
      ∀ g, T (equivContinuousMap K (ofReal g)) = L.coords.symm (ofReal (J g)) := by
  constructor
  · rintro rfl
    exact L.complexifyContinuousMap_ofReal J
  · intro h
    rw [← ContinuousLinearMap.coe_inj]
    apply (LinearMap.cancel_right (g := (equivContinuousMap K).toLinearEquiv.toLinearMap)
      (equivContinuousMap K).surjective).mp
    exact ext_ofReal fun g ↦ (h g).trans (L.complexifyContinuousMap_ofReal J g).symm

/-- Passing to the complex representation preserves and reflects injectivity. -/
@[simp]
theorem injective_complexifyContinuousMap_iff :
    Function.Injective (L.complexifyContinuousMap J) ↔ Function.Injective J := by
  simp only [complexifyContinuousMap, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, EquivLike.comp_injective,
    EquivLike.injective_comp, ContinuousLinearMap.injective_complexify_iff]

/-- A real lattice homomorphism carries the pointwise modulus to the lattice modulus
of the complex extension. -/
@[simp]
theorem modulus_complexifyContinuousMap (hJ : ∀ g, J |g| = |J g|) (f : C(K, ℂ)) :
    L.modulus (L.complexifyContinuousMap J f) = J ⟨fun t ↦ ‖f t‖, f.continuous.norm⟩ := by
  rw [L.modulus_eq_iff, coords_complexifyContinuousMap, ContinuousLinearMap.complexify_apply_re,
    ContinuousLinearMap.complexify_apply_im]
  let w := (equivContinuousMap K).symm f
  have h := continuousMap_latticePower (by norm_num : (1 : ENNReal) ≤ 2) J.toLinearMap hJ
    ![w.re, w.im] ⟨fun t ↦ ‖f t‖, f.continuous.norm⟩ (fun t ↦ by
      rw [norm_toLp_two_fin_two]
      simp [w, Complex.re_add_im])
  have he : (fun i ↦ J (![w.re, w.im] i)) = ![J w.re, J w.im] := by
    funext i
    fin_cases i <;> rfl
  simpa only [ContinuousLinearMap.coe_coe, he] using h

/-- Complexifying a positive operator on continuous functions preserves its
operator norm for the ambient lattice norms. -/
@[simp]
theorem norm_complexifyContinuousMap (hJ : Monotone J) :
    ‖L.complexifyContinuousMap J‖ = ‖J‖ := by
  refine le_antisymm ((L.complexifyContinuousMap J).opNorm_le_bound J.opNorm_nonneg fun f ↦ ?_) ?_
  · let g : C(K, ℝ) := ⟨fun t ↦ ‖f t‖, f.continuous.norm⟩
    have hle : L.modulus (L.complexifyContinuousMap J f) ≤ J g := by
      refine L.modulus_le_iff.mpr fun c hc ↦ ?_
      rw [coords_complexifyContinuousMap, ← map_smul, ContinuousLinearMap.complexify_apply_re,
        ← map_smul]
      refine hJ (ContinuousMap.le_def.mpr fun t ↦ ?_)
      rw [equivContinuousMap_symm_apply_re, smul_apply]
      exact (Complex.re_le_norm _).trans ((norm_smul_le c (f t)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hc))
    rw [← L.norm_modulus]
    refine (norm_le_norm_of_le_of_nonneg hle (L.modulus_nonneg _)).trans ?_
    refine (J.le_opNorm g).trans (mul_le_mul_of_nonneg_left ?_ J.opNorm_nonneg)
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ by
      simpa [g] using f.norm_coe_le_norm t
  · rw [← J.norm_complexify]
    refine J.complexify.opNorm_le_bound (L.complexifyContinuousMap J).opNorm_nonneg fun w ↦ ?_
    have h := (L.norm_coords_le _).trans
      ((L.complexifyContinuousMap J).le_opNorm (equivContinuousMap K w))
    simpa only [coords_complexifyContinuousMap, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.norm_map] using h

/-- The complex extension of a positive operator attains its operator norm at the constant
function one. In particular its norm is `‖u‖` when `J 1 = u`. -/
theorem norm_complexifyContinuousMap_eq_norm_apply_one (hJ : Monotone J) :
    ‖L.complexifyContinuousMap J‖ = ‖L.complexifyContinuousMap J 1‖ := by
  rw [L.norm_complexifyContinuousMap hJ, J.opNorm_eq_norm_apply_one_of_monotone hJ,
    complexifyContinuousMap_one, norm_coords_symm_ofReal]

/-- The order-unit bound on the image of a function is exactly its uniform norm bound. -/
theorem modulus_complexifyContinuousMap_le_smul_iff (hi : Function.Injective J)
    (hJ : ∀ g, J |g| = |J g|) (f : C(K, ℂ)) {r : ℝ} (hr : 0 ≤ r) :
    L.modulus (L.complexifyContinuousMap J f) ≤ r • J 1 ↔ ‖f‖ ≤ r := by
  have hsup (a b : C(K, ℝ)) : J (a ⊔ b) = J a ⊔ J b :=
    J.toLinearMap.map_sup_of_map_abs hJ a b
  have hle (a b : C(K, ℝ)) : J a ≤ J b ↔ a ≤ b := by
    rw [← sup_eq_right, ← hsup, hi.eq_iff, sup_eq_right]
  rw [L.modulus_complexifyContinuousMap hJ, ← map_smul, hle, ContinuousMap.le_def,
    ContinuousMap.norm_le _ hr]
  simp

/-- If the range of the real representation is the principal ideal of `u`, the complex
representation has range precisely the vectors with modulus bounded by a multiple of `u`. -/
theorem mem_range_complexifyContinuousMap_iff {u : E}
    [hu : Fact (0 ≤ u)] (hr : Set.range J = (principalOrderIdealSubmodule u : Set E)) {z : Z} :
    z ∈ Set.range (L.complexifyContinuousMap J) ↔ ∃ r : ℝ, 0 ≤ r ∧ L.modulus z ≤ r • u := by
  constructor
  · rintro ⟨f, rfl⟩
    have hmem (g : C(K, ℝ)) : J g ∈ principalOrderIdealSubmodule u := by
      rw [← SetLike.mem_coe, ← hr]
      exact Set.mem_range_self _
    have hm : L.modulus (L.complexifyContinuousMap J f) ∈ principalOrderIdealSubmodule u := by
      let w := (equivContinuousMap K).symm f
      refine mem_principalOrderIdealSubmodule_of_abs_le_add_abs ?_ (hmem w.re) (hmem w.im)
      rw [abs_of_nonneg (L.modulus_nonneg _)]
      simpa only [coords_complexifyContinuousMap, ContinuousLinearMap.complexify_apply_re,
        ContinuousLinearMap.complexify_apply_im] using
          L.modulus_le_abs_re_add_abs_im (L.complexifyContinuousMap J f)
    obtain ⟨r, hr'⟩ := (mem_principalOrderIdealSubmodule u).mp hm
    exact ⟨max r 0, le_max_right _ _, (le_abs_self _).trans
      (hr'.trans (smul_le_smul_of_nonneg_right (le_max_left _ _) hu.out))⟩
  · rintro ⟨r, -, hz⟩
    have h (x : E) (hx : |x| ≤ L.modulus z) : x ∈ Set.range J := by
      rw [hr]
      exact (mem_principalOrderIdealSubmodule u).mpr ⟨r, hx.trans hz⟩
    obtain ⟨a, ha⟩ := h _ (L.abs_re_le_modulus z)
    obtain ⟨b, hb⟩ := h _ (L.abs_im_le_modulus z)
    refine ⟨equivContinuousMap K ⟨a, b⟩, L.coords.injective ?_⟩
    rw [coords_complexifyContinuousMap, LinearIsometryEquiv.symm_apply_apply,
      ContinuousLinearMap.complexify_apply]
    simp [ha, hb]

open scoped ENNReal

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞}

/-- For an injective lattice representation, the lattice power sum of the moduli is
represented by the pointwise sequence norm, including the supremum at `p = ∞`. -/
theorem latticePower_modulus_complexifyContinuousMap_iff (hi : Function.Injective J)
    (hJ : ∀ g, J |g| = |J g|) (hp : 1 ≤ p) (f : ι → C(K, ℂ)) (g : C(K, ℝ)) :
    LatticePower p (fun i ↦ L.modulus (L.complexifyContinuousMap J (f i))) (J g) ↔
      ∀ t, g t = ‖WithLp.toLp p fun i ↦ f i t‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let a : ι → C(K, ℝ) := fun i ↦ ⟨fun t ↦ ‖f i t‖, (f i).continuous.norm⟩
  let b : C(K, ℝ) := ⟨fun t ↦ ‖WithLp.toLp p fun i ↦ f i t‖,
    by simpa only [ContinuousMap.piLp_apply] using (ContinuousMap.piLp p f).continuous.norm⟩
  have hb : LatticePower p (fun i ↦ L.modulus (L.complexifyContinuousMap J (f i))) (J b) := by
    simp_rw [L.modulus_complexifyContinuousMap hJ]
    exact continuousMap_latticePower hp J.toLinearMap hJ a b fun t ↦
      PiLp.norm_eq_of_forall_norm_eq fun i ↦ by simp [a]
  constructor
  · intro h
    exact fun t ↦ DFunLike.congr_fun (hi (h.unique hb)) t
  · intro h
    exact (ContinuousMap.ext h : g = b).symm ▸ hb

/-- Lift a finite complex family with nonzero lattice power sum of its moduli to functions
of pointwise sequence norm one. The real lattice homomorphism sends one to the power sum,
so it can also be used to integrate pointwise norm estimates on the lifts. -/
theorem exists_complexifyContinuousMap_norm_toLp_eq_one [CompleteSpace E] (hp : 1 ≤ p)
    {x : ι → Z} {u : E} (h : LatticePower p (fun i ↦ L.modulus (x i)) u) (hu : u ≠ 0) :
    ∃ (K : Type v) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (J : C(K, ℝ) →L[ℝ] E) (f : ι → C(K, ℂ)),
      Function.Injective J ∧ (∀ g, J |g| = |J g|) ∧ J 1 = u ∧ ‖J‖ = ‖u‖ ∧
        (∀ z, z ∈ Set.range (L.complexifyContinuousMap J) ↔ ∃ r : ℝ, 0 ≤ r ∧ L.modulus z ≤ r • u) ∧
        (∀ i, L.complexifyContinuousMap J (f i) = x i) ∧
        ∀ t, ‖WithLp.toLp p (fun i ↦ f i t)‖ = 1 := by
  have : Fact (0 ≤ u) := ⟨h.nonneg⟩
  obtain ⟨K, tK, cK, hK, nK, J, hi, hJ, h₁, hnorm, hr⟩ :=
    exists_continuousMap_principalOrderIdeal hu
  have hx (i : ι) : x i ∈ Set.range (L.complexifyContinuousMap J) := by
    rw [L.mem_range_complexifyContinuousMap_iff hr]
    exact ⟨1, zero_le_one, by rw [one_smul]; exact (le_abs_self _).trans (h.abs_le i)⟩
  choose f hf using hx
  have hb := (L.latticePower_modulus_complexifyContinuousMap_iff hi hJ hp f 1).mp
    (by simpa only [hf, h₁] using h)
  exact ⟨K, tK, cK, hK, nK, J, f, hi, hJ, h₁, hnorm,
    fun _ ↦ L.mem_range_complexifyContinuousMap_iff hr, hf, fun t ↦ (hb t).symm⟩

/-- **Normalized representation in a complex principal ideal.** If the moduli of a
finite family have nonzero lattice power sum `u`, the family lifts to continuous complex
functions whose pointwise sequence norm is one. The representing operator has norm
`‖u‖` in the ambient space and is isometric for the order-unit norm of the ideal. -/
theorem exists_continuousMap_norm_toLp_eq_one [CompleteSpace E] (hp : 1 ≤ p)
    {x : ι → Z} {u : E} (h : LatticePower p (fun i ↦ L.modulus (x i)) u) (hu : u ≠ 0) :
    ∃ (K : Type v) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (T : C(K, ℂ) →L[ℂ] Z) (f : ι → C(K, ℂ)),
      Function.Injective T ∧ ‖T‖ = ‖u‖ ∧
        (∀ g (r : ℝ), 0 ≤ r → (L.modulus (T g) ≤ r • u ↔ ‖g‖ ≤ r)) ∧
        (∀ z, z ∈ Set.range T ↔ ∃ r : ℝ, 0 ≤ r ∧ L.modulus z ≤ r • u) ∧
        (∀ i, T (f i) = x i) ∧ ∀ t, ‖WithLp.toLp p (fun i ↦ f i t)‖ = 1 := by
  obtain ⟨K, tK, cK, hK, nK, J, f, hi, hJ, h₁, hnorm, hr, hf, hfnorm⟩ :=
    L.exists_complexifyContinuousMap_norm_toLp_eq_one hp h hu
  have hmono : Monotone J := (monotone_iff_map_nonneg J).mpr fun g hg ↦ by
    simpa only [← hJ, abs_of_nonneg hg] using abs_nonneg (J g)
  refine ⟨K, tK, cK, hK, nK, L.complexifyContinuousMap J, f,
    L.injective_complexifyContinuousMap_iff.mpr hi,
    (L.norm_complexifyContinuousMap hmono).trans hnorm,
    fun g r hr ↦ ?_, hr, hf, hfnorm⟩
  rw [← h₁]
  exact L.modulus_complexifyContinuousMap_le_smul_iff hi hJ g hr

end TauCeti.LatticeComplexification
