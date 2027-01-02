/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Family
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Residual
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Fredholm.LevelSet.GlobalParametric

/-!
# Generic regularity of families of conformal Floer data

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` a connected open set with
a conformal weight `ρ` of bounded geometry, such as the pair of pants with its cylindrical weight,
and `(J_q, K_{s,q}, K_{t,q})` a family of Floer data on `U` with parameter `q` in an open subset `O`
of a finite-dimensional space `P`, varying only over a compact subset of `U`. For `P = ℝ` this is a
homotopy of data with fixed ends, such as those that compare the operations defined by two choices
of data. The solutions of the family are the pairs `(q, u)` of a parameter and a solution `u` of the
Floer equation at `q`. A pair is regular when the extended operator

`(η, μ) ↦ D_{q,u} η + S μ : W^{1,p}_0(U, V) × P → Lᵖ(U, ρ ds dt; V)`, `2 < p < ∞`,

is onto, for the linearized operator `D_{q,u}` and the derivative `S` of the Floer operator in the
parameter. This is weaker than the regularity of `u` for the data at `q`: a generic homotopy can
have solutions of index `-1` at some parameters.

This file proves that a generic perturbation makes all the pairs of a class regular at once. The
solutions are those of `TauCeti.SymplecticForm.IsConformalFloerSolution`: `u` is `C²` on `U` with
`ρ^(-1/2) ∂t u` bounded, and `u - w` is in `W^{1,p}_0(U, V)` for a reference map `w`. Among these
the result covers the pairs `(q, u)` whose graph of `u` meets the interior of the compact set `C`
below and whose operator `D_{q,u}` is Fredholm. The data are perturbed to
`(J_q, K_{s,q} + χ(q) h, K_{t,q})`, for one smooth Hamiltonian `h` supported in a compact set
`C ⊆ U × V` and a fixed smooth function `χ` of the parameter. Where `χ` vanishes the data are not
changed, so data prescribed on a part of the parameter space, such as the two ends of a homotopy,
are kept.

* **The perturbed data are a family over `P × B`,** for the separable Banach carrier `B` of the
  smooth Hamiltonians supported in `C`. Its section
  (`TauCeti.SymplecticForm.floerConformalFamilySection`) is jointly `C^(n+1)` if the section of the
  base data is, which is assumed.
* **The universal operator is onto.** The derivative of the section in `h` is `χ(q)` times the
  Hamiltonian variation along `u`. Where `χ(q) ≠ 0` and the graph of `u` meets the interior of `C`,
  these variations and the range of the Fredholm operator `D_{q,u}` span `Lᵖ`.
* **Sard–Smale,** for the pairs of a jet and a parameter in `P` as unknowns and `h ∈ B` as
  parameter, gives a residual set of perturbations `h` for which the derivative in the unknowns,
  which is the extended operator of the perturbed family, is onto at every zero given by a solution
  `(q, u)` as above with `χ(q) ≠ 0`, whose graph of `u` meets the interior of `C` and whose operator
  `D_{q,u}` is Fredholm with `ind D_{q,u} + dim P ≤ n`.
* **Prescribed data.** Where `χ(q) = 0` the extended operator is onto as soon as `D_{q,u}` is. If
  the prescribed data are regular, the perturbed family is regular at all the pairs of a class,
  whatever the value of `χ(q)`.

## Main results

In the namespace `TauCeti.SymplecticForm`, for solutions in the sense of `IsConformalFloerSolution`:

* `IsCompactlyVaryingFloerFamily.perturbed`: the perturbed data are a family over `P × B`.
* `mem_residual_setOf_forall_surjective_floerConformalExtendedOperator`: for residually many `h`,
  every pair `(q, u)` with `χ(q) ≠ 0`, whose graph of `u` meets the interior of `C` and whose
  operator `D_{q,u}` is Fredholm with `ind D_{q,u} + dim P ≤ n`, is regular.
* `frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_ne_zero`: arbitrarily
  `C^∞`-small perturbations make a family regular, where `χ` does not vanish, for countably many
  classes of solutions.
* `frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator`: arbitrarily `C^∞`-small
  perturbations make a family regular for countably many classes of solutions, if the data
  prescribed where `χ` vanishes are regular.
* `frequently_nhds_zero_forall_bijective_floerConformalExtendedOperator`: they make the pairs of
  extended index at most `0` nondegenerate.

## References

* A. Floer, *Symplectic fixed points and holomorphic spheres*, Comm. Math. Phys. 120 (1989),
  575–611, on one-parameter families of Floer data.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS Colloquium
  Publications 52 (2012), Theorem 3.1.8 on regular homotopies, Section 3.2 on the universal moduli
  space, and Appendix A.5 on the Sard–Smale theorem.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on homotopies of the data on a surface.
-/

public section

open MeasureTheory Set Function Filter Topology TopologicalSpace TauCeti.ConformalSobolev
open scoped ENNReal NNReal BoundedContinuousFunction Distributions

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {Z : Set (ℝ × ℝ)} {O : Set P} {a q : P}
  {m n : ℕ} {J : P → ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : P → ℝ × ℝ → V → ℝ} {u w : ℝ × ℝ → V}
  {p : ℝ≥0∞} {C : Compacts ((ℝ × ℝ) × V)} {χ : P → ℝ}

/-! ### The perturbed family -/

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ V] in
/-- The perturbed Hamiltonian at the perturbation `0` is the unperturbed one. -/
private theorem add_mul_supportedInCarrierMap_zero (q : P) :
    (fun z y ↦ Ks q z y + χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C 0 (z, y)) = Ks q := by
  ext z y
  simp

/-- **The perturbed data are a family over the parameters and the perturbations.** Let the data vary
over the compact set `Z ⊆ U`, let `C ⊆ U × V` be compact, and let `χ` be a function of the parameter
of class `C^(n+2)` on `O`. Then the data `(J_q, K_{s,q} + χ(q) h, K_{t,q})`, with parameter the pair
of `q ∈ O` and of an element `h` of the separable Banach carrier of smooth Hamiltonians supported in
`C`, are a family that varies over the union of `Z` and the projection of `C` to `U`, with base
parameter `(a, 0)`. -/
theorem IsCompactlyVaryingFloerFamily.perturbed
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ContDiffOn ℝ (n + 2) χ O) :
    IsCompactlyVaryingFloerFamily ω U ρ (Z ∪ Prod.fst '' (C : Set ((ℝ × ℝ) × V)))
      (O ×ˢ (univ : Set (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C))) (a, 0) n (fun r ↦ J r.1)
      (fun r z y ↦ Ks r.1 z y + χ r.1 * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C r.2 (z, y))
      (fun r ↦ Kt r.1) where
  isOpen := h.isOpen.prod isOpen_univ
  base_mem := ⟨h.base_mem, mem_univ _⟩
  isCompact := h.isCompact.union (C.isCompact.image continuous_fst)
  subset := union_subset h.subset (image_subset_iff.2 fun _ hz ↦ (hCU hz).1)
  contDiffOn_structure := h.contDiffOn_structure.comp_prodMap_prodMap_fst univ
  contDiffOn_ds := (h.contDiffOn_ds.comp_prodMap_prodMap_fst univ).add
    ((hχ.comp (s := ((O ×ˢ univ) ×ˢ U) ×ˢ univ) contDiff_fst.fst.fst.contDiffOn
      fun _ hr ↦ hr.1.1.1).mul
      (((contDiff_supportedInCarrierMap_apply ((ℝ × ℝ) × V) ℝ ⊤ C).of_le
        (WithTop.coe_le_coe.2 (le_top (a := ((n + 2 : ℕ) : ℕ∞))))).comp
        (contDiff_fst.fst.snd.prodMk (contDiff_fst.snd.prodMk contDiff_snd))).contDiffOn)
  contDiffOn_dt := h.contDiffOn_dt.comp_prodMap_prodMap_fst univ
  eq_base := fun r hr z hz hzZ ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := h.eq_base r.1 hr.1 z hz fun hz' ↦ hzZ (.inl hz')
    have h₀ (k : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) (y : V) : k (z, y) = 0 :=
      k.zero_on_compl fun hy ↦ hzZ (.inr ⟨_, hy, rfl⟩)
    refine ⟨h₁, funext fun y ↦ ?_, h₃⟩
    simp only [h₀, mul_zero, add_zero, h₂]
  exists_norm_le := h.exists_norm_le
  exists_lipschitzWith_structure := h.exists_lipschitzWith_structure
  exists_lipschitzWith_zerothOrder := by
    simp only [add_mul_supportedInCarrierMap_zero]
    exact h.exists_lipschitzWith_zerothOrder

/-- The derivative of the Floer operator of the perturbed family in the perturbation: in the
direction `k` it is `-χ(q) X_k(u)`. -/
private theorem IsCompactlyVaryingFloerFamily.floerParameterDeriv_perturbed_inr
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hU : IsOpen U)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ContDiffOn ℝ (n + 2) χ O)
    (hq : q ∈ O) {z : ℝ × ℝ} (hz : z ∈ U) (b k : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    ω.floerParameterDeriv (fun r : P × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C ↦ J r.1)
      (fun r z y ↦ Ks r.1 z y + χ r.1 * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C r.2 (z, y))
      (fun r ↦ Kt r.1) u (q, b) z (0, k) =
    -(χ q • ω.hamiltonianVectorField
      (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k (z, y)) (u z)) := by
  have hd := (h.perturbed hCU hχ).hasFDerivAt_floerOperator (u := u) hU
    (q := (q, b)) ⟨hq, mem_univ _⟩ hz
  have hk : DifferentiableAt ℝ
      (fun y ↦ χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k (z, y)) (u z) :=
    (((supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k).differentiable (by simp) (z, u z)).comp (u z)
      ((differentiableAt_const z).prodMk differentiableAt_id)).const_mul _
  have hKs : DifferentiableAt ℝ
      (fun y ↦ Ks q z y + χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) (u z) :=
    DifferentiableAt.comp (g := uncurry fun z y ↦ Ks q z y +
        χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) (u z)
      ((((h.perturbed hCU hχ).contDiffOn_apply (q := (q, b)) ⟨hq, mem_univ _⟩).2.1.contDiffAt
        ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)).differentiableAt
          (by exact_mod_cast (n + 1).succ_ne_zero))
      ((differentiableAt_const z).prodMk differentiableAt_id)
  -- The Floer operator is an affine function of the perturbation.
  have h₂ : HasDerivAt (fun s : ℝ ↦ ω.floerOperator (J q)
      (fun z y ↦ Ks q z y + χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) (Kt q) u z -
        s • ω.hamiltonianVectorField
          (fun y ↦ χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k (z, y)) (u z))
      (-ω.hamiltonianVectorField
          (fun y ↦ χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k (z, y)) (u z)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_sub _
  rw [← hamiltonianVectorField_const_mul]
  refine HasDerivAt.unique (hd.hasLineDerivAt (0, k))
    (h₂.congr_of_eventuallyEq (.of_forall fun s ↦ ?_))
  refine Eq.trans ?_ (ω.floerOperator_add_const_mul_left (J q) _ (Kt q)
    (fun z y ↦ χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k (z, y)) u z hKs hk s)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, map_add, map_smul]
  congr 1
  ext z y
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The derivative of the Floer operator of the perturbed family in the parameters is that of the
family perturbed by a fixed Hamiltonian. -/
private theorem IsCompactlyVaryingFloerFamily.floerParameterDeriv_perturbed_inl
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hU : IsOpen U)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ContDiffOn ℝ (n + 2) χ O)
    (hq : q ∈ O) {z : ℝ × ℝ} (hz : z ∈ U) (b : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    ω.floerParameterDeriv J
        (fun q z y ↦ Ks q z y + χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) Kt u q z =
      (ω.floerParameterDeriv (fun r : P × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C ↦ J r.1)
        (fun r z y ↦ Ks r.1 z y + χ r.1 * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C r.2 (z, y))
        (fun r ↦ Kt r.1) u (q, b) z).comp (ContinuousLinearMap.inl ℝ P _) := by
  have hd := (h.perturbed hCU hχ).hasFDerivAt_floerOperator (u := u) hU
    (q := (q, b)) ⟨hq, mem_univ _⟩ hz
  rw [floerParameterDeriv_def, fderiv_slice_left hd.differentiableAt, hd.fderiv]

variable [Fact (1 ≤ p)]

/-- **The extended operator of the perturbed family over the parameters and the perturbations.** On
the directions of the parameters it is the extended operator of the family perturbed by the fixed
Hamiltonian `b`, and in the direction of a perturbation `k` it is `χ(q)` times the Hamiltonian
variation of `k` along `u`. -/
private theorem IsCompactlyVaryingFloerFamily.floerConformalExtendedOperator_perturbed_apply
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ContDiffOn ℝ (n + 2) χ O) (hq : q ∈ O)
    (hu : ContDiffOn ℝ 1 u U) (b k : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C)
    (η : ConformalSobolev.W1p V U ρ p) (μ : P) :
    ω.floerConformalExtendedOperator U ρ p
        (fun r : P × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C ↦ J r.1)
        (fun r z y ↦ Ks r.1 z y + χ r.1 * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C r.2 (z, y))
        (fun r ↦ Kt r.1) u (q, b) (η, (μ, k)) =
      ω.floerConformalExtendedOperator U ρ p J
          (fun q z y ↦ Ks q z y + χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) Kt u q
          (η, μ) +
        χ q • ω.conformalHamiltonianVariationL p hρ hCU hu.continuousOn
          (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k) := by
  have hm := (h.perturbed hCU hχ).memLp_inv_sqrt_smul_floerParameterDeriv (q := (q, b)) hρ
    ⟨hq, mem_univ _⟩ hu p
  have hUm := ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet
  have hinl (z : ℝ × ℝ) (hz : z ∈ U) := h.floerParameterDeriv_perturbed_inl (u := u) (q := q)
    hρ.isOpen hCU hχ hq hz b
  have hm' : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerParameterDeriv J
      (fun q z y ↦ Ks q z y + χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) Kt u q z) p
      (areaMeasure U ρ) := by
    refine (((ContinuousLinearMap.compL ℝ P (P × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) V).flip
      (ContinuousLinearMap.inl ℝ P _)).comp_memLp' hm).ae_eq (hUm.mono fun z hz ↦ ?_)
    simp [hinl z hz]
  rw [floerConformalExtendedOperator_apply, floerConformalExtendedOperator_apply, add_assoc]
  refine congrArg (_ + ·) (Lp.ext ?_)
  filter_upwards [ω.coeFn_floerConformalParameterOperator hm (μ, k),
    Lp.coeFn_add (ω.floerConformalParameterOperator U ρ p J (fun q z y ↦ Ks q z y +
      χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) Kt u q μ)
      (χ q • ω.conformalHamiltonianVariationL p hρ hCU hu.continuousOn
        (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k)),
    ω.coeFn_floerConformalParameterOperator hm' μ,
    Lp.coeFn_smul (χ q) (ω.conformalHamiltonianVariationL p hρ hCU hu.continuousOn
      (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k)),
    ω.coeFn_conformalHamiltonianVariationL (p := p) hρ hCU hu.continuousOn
      (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k), hUm] with z h₁ h₂ h₃ h₄ h₅ hz
  have hs : (μ, k) = (μ, 0) + ((0 : P), k) := by simp
  rw [h₁, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, h₅, hs, map_add,
    h.floerParameterDeriv_perturbed_inr hρ.isOpen hCU hχ hq hz, hinl z hz]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_add, smul_neg,
    smul_comm (χ q)]

/-- **The universal extended operator is onto.** Let `V` be uniformly convex, let `U` be connected,
and let `u` be a `C²` map on `U` with `ρ^(-1/2) ∂t u` bounded, whose graph meets the interior of
`C`. Let the family be of order `n ≥ 1`. At a parameter `q ∈ O` with `χ(q) ≠ 0` and `J_q² = -1`, if
the linearized operator `D_{q,u}` of the data perturbed by `b` is Fredholm, the extended operator of
the perturbed family over the parameters and the perturbations is onto at `(q, b)`. -/
private theorem IsCompactlyVaryingFloerFamily.surjective_floerConformalExtendedOperator_perturbed
    [UniformConvexSpace V] (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a n J Ks Kt) (hn₁ : 1 ≤ n)
    (hρ : IsWeight U ρ) (hUc : IsPreconnected U) (hp : 1 < p) (hpt : p ≠ ∞)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ContDiffOn ℝ (n + 2) χ O) (hq : q ∈ O)
    (hχq : χ q ≠ 0) (hJJ : ∀ z ∈ U, ∀ y, J q z y ∘L J q z y = -ContinuousLinearMap.id ℝ V)
    (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z) {B : ℝ}
    (huB : ∀ z ∈ U, ‖(√(ρ z))⁻¹ • fderiv ℝ u z (0, 1)‖ ≤ B)
    (hC : ∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V)))
    {b : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C}
    (hD : (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y +
      χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) (Kt q) u).IsFredholm) :
    Surjective (ω.floerConformalExtendedOperator U ρ p
      (fun r : P × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C ↦ J r.1)
      (fun r z y ↦ Ks r.1 z y + χ r.1 * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C r.2 (z, y))
      (fun r ↦ Kt r.1) u (q, b)) := by
  have hu₁ : ContDiffOn ℝ 1 u U := fun z hz ↦ ((hu z hz).of_le one_le_two).contDiffWithinAt
  have hP := h.perturbed hCU hχ
  have hqb : (q, b) ∈ O ×ˢ (univ : Set (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C)) :=
    ⟨hq, mem_univ _⟩
  obtain ⟨hJc, hsc, htc⟩ := (hP.of_le hn₁).contDiffOn_apply hqb
  rw [Nat.cast_one] at hJc hsc htc
  norm_num only at hJc hsc htc
  have hn {z : ℝ × ℝ} (hz : z ∈ U) : U ×ˢ (univ : Set V) ∈ 𝓝 (z, u z) :=
    (hρ.isOpen.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  have hspan := range_floerConformalW1pOperator_sup_range_conformalHamiltonianVariationL_eq_top
    hρ hUc hp hpt hCU (fun z hz ↦ hJc.contDiffAt (hn hz)) (fun z hz ↦ hJJ z hz _)
    (fun z hz ↦ hsc.contDiffAt (hn hz)) (fun z hz ↦ htc.contDiffAt (hn hz)) hu
    (hP.memLp_top_floerConformalJetCoeff hρ hqb hu₁ huB) hD.isClosed_range hD.finite_coker hC
  intro g
  obtain ⟨_, ⟨η, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hspan ▸ Submodule.mem_top (x := g))
  refine ⟨(η, (0, (χ q)⁻¹ • k)), ?_⟩
  rw [h.floerConformalExtendedOperator_perturbed_apply hρ hCU hχ hq hu₁,
    floerConformalExtendedOperator_apply, map_zero, add_zero, map_smul, map_smul, smul_smul,
    mul_inv_cancel₀ hχq, one_smul]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]

/-- **The universal section of a perturbed family.** Under the hypotheses of
`mem_residual_setOf_forall_surjective_floerConformalExtendedOperator`, regard the section of the
perturbed family as a function `Φ` of the pair of a jet and a parameter in `P`, and of the
perturbation. It is `C^(n+1)` over `O`. At the jet `x` of a solution `u - w` for the data at `q`
perturbed by `b` it vanishes, its derivative is onto when `χ(q) ≠ 0` and `D_{q,u}` is Fredholm, and
its derivative in the pair is the extended operator of the family perturbed by `b`. -/
private theorem IsCompactlyVaryingFloerFamily.exists_universalSection
    [UniformConvexSpace V] (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a m J Ks Kt) (hm : 1 ≤ m)
    (hnm : n ≤ m) (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p) (hpt : p ≠ ∞)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ContDiffOn ℝ (m + 2) χ O)
    (hJJ : ∀ q ∈ O, ∀ z ∈ U, ∀ y, J q z y ∘L J q z y = -ContinuousLinearMap.id ℝ V)
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ))
    (hS : ContDiff ℝ (n + 1)
      (ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) w)) :
    ∃ Φ : (ConformalSobolev.W1p V U ρ p × P) × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C →
        Lp V p (areaMeasure U ρ),
      (∀ r, r.1.2 ∈ O → ContDiffAt ℝ (n + 1 : ℕ) Φ r) ∧
      ∀ (b : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C), ∀ q ∈ O, ∀ u : ℝ × ℝ → V,
        ω.IsConformalFloerSolution U ρ p (J q) (fun z y ↦ Ks q z y +
          χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) (Kt q) w u →
        ∃ x : ConformalSobolev.W1p V U ρ p, Φ ((x, q), b) = 0 ∧
          (fderiv ℝ Φ ((x, q), b)).comp (ContinuousLinearMap.inl ℝ _ _) =
            ω.floerConformalExtendedOperator U ρ p J (fun q z y ↦ Ks q z y +
              χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) Kt u q ∧
          (χ q ≠ 0 → (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
            (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y +
              χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) (Kt q) u).IsFredholm →
            Surjective (fderiv ℝ Φ ((x, q), b))) := by
  have hwc : ContinuousOn w U := fun z hz ↦ (hw z hz).continuousAt.continuousWithinAt
  have hP := h.perturbed hCU hχ
  -- The hypotheses on the base data, for the perturbed family at the base parameter `(a, 0)`.
  rw [← add_mul_supportedInCarrierMap_zero (Ks := Ks) (χ := χ) (C := C) a] at hwF hS
  let e := ContinuousLinearEquiv.prodAssoc ℝ (ConformalSobolev.W1p V U ρ p) P
    (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C)
  have hle : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ m + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  refine ⟨ω.floerConformalFamilySection (p := p) hρ
    (fun r : P × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C ↦ J r.1)
    (fun r z y ↦ Ks r.1 z y + χ r.1 * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C r.2 (z, y))
    (fun r ↦ Kt r.1) w ∘ e, fun r hr ↦ ContDiffAt.comp r
      (hP.contDiffAt_floerConformalFamilySection hρ hp hpt hwc hwB hwF hle
        (r := e r) (by exact_mod_cast hS.contDiffAt) ⟨hr, mem_univ _⟩) e.contDiff.contDiffAt,
    fun b q hq u ⟨hu, ⟨x, hx⟩, ⟨B', hB'⟩, huF⟩ ↦ ⟨x, ?_, ?_⟩⟩
  · exact hP.floerConformalFamilySection_eq_zero hρ hp hpt hw hwB hwF (q := (q, b))
      ⟨hq, mem_univ _⟩ (fun z hz ↦ (hu z hz).differentiableAt two_ne_zero) huF hx
  have hu₁ : ContDiffOn ℝ 1 u U := fun z hz ↦ ((hu z hz).of_le one_le_two).contDiffWithinAt
  have hd := hP.fderiv_floerConformalFamilySection hρ hp hpt hw hwB hwF
    (hS.of_le (by exact_mod_cast Nat.le_add_left 1 n)).contDiffAt (q := (q, b))
    ⟨hq, mem_univ _⟩ hu₁ hB' hx
  rw [e.comp_right_fderiv, ContinuousLinearEquiv.prodAssoc_apply, hd]
  refine ⟨ContinuousLinearMap.ext fun ⟨η, μ⟩ ↦ ?_, fun hχq hC hD ↦ ?_⟩
  · refine (h.floerConformalExtendedOperator_perturbed_apply hρ.isWeight hCU hχ hq hu₁ b 0 η
      μ).trans ?_
    rw [map_zero, map_zero, smul_zero, add_zero]
  · exact (h.surjective_floerConformalExtendedOperator_perturbed hm hρ.isWeight hUc
      (ENNReal.one_lt_two.trans hp) hpt hCU hχ hq hχq (hJJ q hq) hu hB' hC hD).comp e.surjective

/-! ### Generic regularity -/

/-- **Generic perturbations of a family are regular.** Let `V` be uniformly convex, let `U` be
connected with a weight `ρ` of bounded geometry, and let `2 < p < ∞`. Let `(J_q, K_{s,q}, K_{t,q})`,
`q ∈ O`, be a family of Floer data that varies over a compact subset of `U`
(`TauCeti.SymplecticForm.IsCompactlyVaryingFloerFamily`), with a finite-dimensional space `P` of
parameters, with `J_q² = -1`, of class `C^(m+1)` for `J` and `C^(m+2)` for the Hamiltonians, where
`m ≥ 1` and `m ≥ n`. Let `C ⊆ U × V` be compact, and let `χ : P → ℝ` be `C^(m+2)` on `O`. Let `w` be
a reference map, differentiable on `U` with `ρ^(-1/2) ∂t w` bounded, whose Floer operator
`ρ^(-1/2) F_a(w)` for the base data lies in `Lᵖ`, and let the conformal Floer section of the base
data around `w` be of class `C^(n+1)`.

Then for all perturbations `h` in a residual subset of the separable Banach carrier of smooth
Hamiltonians supported in `C`, the family `(J_q, K_{s,q} + χ(q) h, K_{t,q})` is regular where
`χ ≠ 0`: for every `q ∈ O` with `χ(q) ≠ 0` and every solution `u` of the Floer equation of the data
at `q` that is `C²` on `U`, with `ρ^(-1/2) ∂t u` bounded on `U` and `u - w` in `W^{1,p}_0(U, V)`
(`TauCeti.SymplecticForm.IsConformalFloerSolution`), whose graph meets the interior of `C` and whose
linearized operator `D_{q,u}` is Fredholm with `ind D_{q,u} + dim P ≤ n`, the extended operator
`(η, μ) ↦ D_{q,u} η + S μ` is onto. -/
theorem mem_residual_setOf_forall_surjective_floerConformalExtendedOperator
    [FiniteDimensional ℝ P] [UniformConvexSpace V]
    (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a m J Ks Kt) (hm : 1 ≤ m) (hnm : n ≤ m)
    (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p) (hpt : p ≠ ∞)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ContDiffOn ℝ (m + 2) χ O)
    (hJJ : ∀ q ∈ O, ∀ z ∈ U, ∀ y, J q z y ∘L J q z y = -ContinuousLinearMap.id ℝ V)
    (hw : ∀ z ∈ U, DifferentiableAt ℝ w z) {B : ℝ}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hwF : MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) w z) p
      (areaMeasure U ρ))
    (hS : ContDiff ℝ (n + 1)
      (ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) w)) :
    {b : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C | ∀ q ∈ O, χ q ≠ 0 → ∀ u : ℝ × ℝ → V,
      ω.IsConformalFloerSolution U ρ p (J q) (fun z y ↦ Ks q z y +
        χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) (Kt q) w u →
      (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y +
        χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) (Kt q) u).IsFredholm →
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y +
        χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) (Kt q) u).index +
          Module.finrank ℝ P ≤ n →
      Surjective (ω.floerConformalExtendedOperator U ρ p J (fun q z y ↦ Ks q z y +
        χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y)) Kt u q)} ∈
      residual (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) := by
  -- `W^{1,p}_0(U, V)` for `p < ∞`, the parameter space and the carrier are second countable.
  have : Fact (p ≠ ∞) := ⟨hpt⟩
  have : ProperSpace P := FiniteDimensional.proper_real P
  have : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  have : SecondCountableTopology (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :=
    UniformSpace.secondCountable_of_separable _
  obtain ⟨Φ, hΦ, hsol⟩ := h.exists_universalSection hm hnm hρ hUc hp hpt hCU hχ hJJ hw hwB hwF hS
  -- Apply Sard–Smale on the pairs over `O` where the universal operator is onto and its restriction
  -- to the jets and the parameters is Fredholm of index at most `n`.
  let D (r : (ConformalSobolev.W1p V U ρ p × P) × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :=
    (fderiv ℝ Φ r).comp (ContinuousLinearMap.inl ℝ _ _)
  refine Filter.mem_of_superset (mem_residual_setOf_isRegularParameterOn (f := Φ) (c := 0)
    (U := {r | r.1.2 ∈ O ∧ Surjective (fderiv ℝ Φ r) ∧ (D r).IsFredholm ∧ (D r).index ≤ n})
    (n := (n + 1 : ℕ)) (fun r hr _ ↦ hΦ r hr.1) (fun _ hr _ ↦ hr.2.2.1) (fun _ hr _ ↦ hr.2.1)
    fun r hr _ ↦ ?_) fun b hb q hq hχq u hu hC hD hind ↦ ?_
  · have := hr.2.2.2
    exact_mod_cast (show (D r).index.toNat + 1 ≤ n + 1 by omega)
  obtain ⟨x, hx₀, hx₁, hx₂⟩ := hsol b q hq u hu
  obtain ⟨hF, hi⟩ := ω.isFredholm_and_index_floerConformalExtendedOperator (J := J)
    (Ks := fun q z y ↦ Ks q z y + χ q * supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C b (z, y))
    (Kt := Kt) hD
  have hDx : D ((x, q), b) = _ := hx₁
  have hreg := isRegularParameterOn_iff.1 hb (x, q)
    ⟨hq, hx₂ hχq hC hD, hDx ▸ hF, by rw [hDx, hi]; exact hind⟩ hx₀
  rwa [hx₁] at hreg

/-- **One small perturbation makes a family regular where it is perturbed.** Let the family
`(J_q, K_{s,q}, K_{t,q})`, `q ∈ O`, the compact set `C ⊆ U × V` and the function `χ` satisfy the
hypotheses of `mem_residual_setOf_forall_surjective_floerConformalExtendedOperator`, in the
namespace `TauCeti.SymplecticForm`, for each of countably many triples of a reference map `wᵢ`, a
bound `nᵢ` and an order `mᵢ ≥ max nᵢ 1` of the data. Then every neighbourhood of `0` in the space of
smooth Hamiltonians supported in `C`, for the `C^∞` topology, contains a `k` such that, for the
family `(J_q, K_{s,q} + χ(q) k, K_{t,q})`, the extended operator `(η, μ) ↦ D_{q,u} η + S μ` is onto
at the pairs `(q, u)` of all the classes with `χ(q) ≠ 0`. The pairs of the `i`-th class are those of
a solution `u` of the Floer equation at `q ∈ O` at finite `W^{1,p}` distance from `wᵢ`
(`TauCeti.SymplecticForm.IsConformalFloerSolution`), whose graph meets the interior of `C` and whose
linearized operator is Fredholm with `ind D_{q,u} + dim P ≤ nᵢ`. Nothing is claimed, and nothing is
assumed, about the regularity of the data where `χ` vanishes. -/
theorem frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_ne_zero
    [FiniteDimensional ℝ P] [UniformConvexSpace V] {ι : Type*} [Countable ι] {w : ι → ℝ × ℝ → V}
    {B : ι → ℝ} {m n : ι → ℕ}
    (h : ∀ i, IsCompactlyVaryingFloerFamily ω U ρ Z O a (m i) J Ks Kt) (hm : ∀ i, 1 ≤ m i)
    (hnm : ∀ i, n i ≤ m i)
    (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p) (hpt : p ≠ ∞)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ∀ i, ContDiffOn ℝ (m i + 2) χ O)
    (hJJ : ∀ q ∈ O, ∀ z ∈ U, ∀ y, J q z y ∘L J q z y = -ContinuousLinearMap.id ℝ V)
    (hw : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (w i) z)
    (hwB : ∀ i z, ‖(√(ρ z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖ ≤ B i)
    (hwF : ∀ i, MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) (w i) z) p
      (areaMeasure U ρ))
    (hS : ∀ i, ContDiff ℝ (n i + 1)
      (ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) (w i))) :
    ∃ᶠ k in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × V, ℝ)), ∀ i, ∀ q ∈ O, χ q ≠ 0 → ∀ u : ℝ × ℝ → V,
      ω.IsConformalFloerSolution U ρ p (J q) (fun z y ↦ Ks q z y + χ q * k (z, y)) (Kt q)
        (w i) u →
      (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * k (z, y))
        (Kt q) u).IsFredholm →
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * k (z, y))
        (Kt q) u).index + Module.finrank ℝ P ≤ n i →
      Surjective (ω.floerConformalExtendedOperator U ρ p J
        (fun q z y ↦ Ks q z y + χ q * k (z, y)) Kt u q) :=
  frequently_nhds_of_mem_residual_supportedInCarrier <|
    (eventually_countable_forall (l := residual _)).2 fun i ↦
      mem_residual_setOf_forall_surjective_floerConformalExtendedOperator (h i) (hm i) (hnm i) hρ
        hUc hp hpt hCU (hχ i) hJJ (hw i) (hwB i) (hwF i) (hS i)

/-- **One small perturbation makes a family regular for countably many classes of solutions.** Let
the family `(J_q, K_{s,q}, K_{t,q})`, `q ∈ O`, the compact set `C ⊆ U × V` and the function `χ`
satisfy the hypotheses of `mem_residual_setOf_forall_surjective_floerConformalExtendedOperator`, in
the namespace `TauCeti.SymplecticForm`, for each of countably many triples of a reference map `wᵢ`,
a bound `nᵢ` and an order `mᵢ ≥ max nᵢ 1` of the data. The pairs of the `i`-th class are the pairs
`(q, u)` of `q ∈ O` and a solution `u` of the Floer equation at `q` that is `C²` on `U`, with
`ρ^(-1/2) ∂t u` bounded on `U` and `u - wᵢ` in `W^{1,p}_0(U, V)`
(`TauCeti.SymplecticForm.IsConformalFloerSolution`), whose graph meets the interior of `C` and whose
linearized operator is Fredholm with `ind D_{q,u} + dim P ≤ nᵢ`. Suppose that the data prescribed
where `χ` vanishes are regular: `D_{q,u}` is onto for the pairs of each class with `χ(q) = 0`.

Then every neighbourhood of `0` in the space of smooth Hamiltonians supported in `C`, for the `C^∞`
topology, contains a `k` such that all the pairs `(q, u)` of all the classes, for the family
`(J_q, K_{s,q} + χ(q) k, K_{t,q})`, are regular: the extended operator `(η, μ) ↦ D_{q,u} η + S μ` is
onto. The perturbed family has the prescribed data where `χ` vanishes. There the assumption is on
`D_{q,u}` and not on the extended operator, because `S` depends on `k` through the derivative of
`χ`. -/
theorem frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator
    [FiniteDimensional ℝ P] [UniformConvexSpace V] {ι : Type*} [Countable ι] {w : ι → ℝ × ℝ → V}
    {B : ι → ℝ} {m n : ι → ℕ}
    (h : ∀ i, IsCompactlyVaryingFloerFamily ω U ρ Z O a (m i) J Ks Kt) (hm : ∀ i, 1 ≤ m i)
    (hnm : ∀ i, n i ≤ m i)
    (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p) (hpt : p ≠ ∞)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ∀ i, ContDiffOn ℝ (m i + 2) χ O)
    (hJJ : ∀ q ∈ O, ∀ z ∈ U, ∀ y, J q z y ∘L J q z y = -ContinuousLinearMap.id ℝ V)
    (hw : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (w i) z)
    (hwB : ∀ i z, ‖(√(ρ z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖ ≤ B i)
    (hwF : ∀ i, MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) (w i) z) p
      (areaMeasure U ρ))
    (hS : ∀ i, ContDiff ℝ (n i + 1)
      (ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) (w i)))
    (hreg : ∀ i, ∀ q ∈ O, χ q = 0 → ∀ u : ℝ × ℝ → V,
      ω.IsConformalFloerSolution U ρ p (J q) (Ks q) (Kt q) (w i) u →
      (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
      (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).IsFredholm →
      (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).index +
        Module.finrank ℝ P ≤ n i →
      Surjective (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u)) :
    ∃ᶠ k in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × V, ℝ)), ∀ i, ∀ q ∈ O, ∀ u : ℝ × ℝ → V,
      ω.IsConformalFloerSolution U ρ p (J q) (fun z y ↦ Ks q z y + χ q * k (z, y)) (Kt q)
        (w i) u →
      (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * k (z, y))
        (Kt q) u).IsFredholm →
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * k (z, y))
        (Kt q) u).index + Module.finrank ℝ P ≤ n i →
      Surjective (ω.floerConformalExtendedOperator U ρ p J
        (fun q z y ↦ Ks q z y + χ q * k (z, y)) Kt u q) := by
  refine (frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator_of_ne_zero h hm hnm
    hρ hUc hp hpt hCU hχ hJJ hw hwB hwF hS).mono fun k hk i q hq u hu hC hD hi ↦ ?_
  by_cases hχq : χ q = 0
  · -- Where `χ` vanishes the data are the prescribed ones.
    refine ω.surjective_floerConformalExtendedOperator_of_surjective ?_
    simp only [hχq, zero_mul, add_zero] at hu hD hi ⊢
    exact hreg i q hq hχq u hu hC hD hi
  · exact hk i q hq hχq u hu hC hD hi

/-- **One small perturbation makes the rigid pairs of a family nondegenerate.** Under the hypotheses
of `frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator`, in the namespace
`TauCeti.SymplecticForm`, with all the bounds `nᵢ` equal to `0` and all the orders `mᵢ` equal to
`1`, and for the same classes of solutions (`TauCeti.SymplecticForm.IsConformalFloerSolution`),
every neighbourhood of `0` in the space of smooth Hamiltonians supported in `C` contains a `k` such
that the extended operator of the family `(J_q, K_{s,q} + χ(q) k, K_{t,q})` is bijective at every
pair `(q, u)`, `q ∈ O`, of each class with `ind D_{q,u} + dim P ≤ 0`. For a homotopy, with `P = ℝ`,
these are solutions with `ind D_{q,u} = -1`. -/
theorem frequently_nhds_zero_forall_bijective_floerConformalExtendedOperator
    [FiniteDimensional ℝ P] [UniformConvexSpace V] {ι : Type*} [Countable ι] {w : ι → ℝ × ℝ → V}
    {B : ι → ℝ} (h : IsCompactlyVaryingFloerFamily ω U ρ Z O a 1 J Ks Kt)
    (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p) (hpt : p ≠ ∞)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hχ : ContDiffOn ℝ 3 χ O)
    (hJJ : ∀ q ∈ O, ∀ z ∈ U, ∀ y, J q z y ∘L J q z y = -ContinuousLinearMap.id ℝ V)
    (hw : ∀ i, ∀ z ∈ U, DifferentiableAt ℝ (w i) z)
    (hwB : ∀ i z, ‖(√(ρ z))⁻¹ • fderiv ℝ (w i) z (0, 1)‖ ≤ B i)
    (hwF : ∀ i, MemLp (fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator (J a) (Ks a) (Kt a) (w i) z) p
      (areaMeasure U ρ))
    (hS : ∀ i, ContDiff ℝ 1
      (ω.floerConformalSection ρ (continuousValue p hρ) (J a) (Ks a) (Kt a) (w i)))
    (hreg : ∀ i, ∀ q ∈ O, χ q = 0 → ∀ u : ℝ × ℝ → V,
      ω.IsConformalFloerSolution U ρ p (J q) (Ks q) (Kt q) (w i) u →
      (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
      (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).IsFredholm →
      (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u).index +
        Module.finrank ℝ P ≤ 0 →
      Surjective (ω.floerConformalW1pOperator U ρ p (J q) (Ks q) (Kt q) u)) :
    ∃ᶠ k in 𝓝 (0 : 𝓓_{C}((ℝ × ℝ) × V, ℝ)), ∀ i, ∀ q ∈ O, ∀ u : ℝ × ℝ → V,
      ω.IsConformalFloerSolution U ρ p (J q) (fun z y ↦ Ks q z y + χ q * k (z, y)) (Kt q)
        (w i) u →
      (∃ z ∈ U, (z, u z) ∈ interior (C : Set ((ℝ × ℝ) × V))) →
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * k (z, y))
        (Kt q) u).IsFredholm →
      (ω.floerConformalW1pOperator U ρ p (J q) (fun z y ↦ Ks q z y + χ q * k (z, y))
        (Kt q) u).index + Module.finrank ℝ P ≤ 0 →
      Bijective (ω.floerConformalExtendedOperator U ρ p J
        (fun q z y ↦ Ks q z y + χ q * k (z, y)) Kt u q) := by
  refine (frequently_nhds_zero_forall_surjective_floerConformalExtendedOperator (m := fun _ ↦ 1)
    (n := fun _ ↦ 0) (fun _ ↦ h) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) hρ hUc hp hpt hCU
    (fun _ ↦ hχ.of_le (by norm_num)) hJJ hw hwB hwF
    (fun i ↦ by simpa using hS i) (by simpa using hreg)).mono
      fun k hk i q hq u hu hC hD hi ↦ ?_
  exact ω.bijective_floerConformalExtendedOperator hD (hk i q hq u hu hC hD (by simpa using hi)) hi

end TauCeti.SymplecticForm
