/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Frame.Label
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TorusLabel
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.OrbitTorus.NormalFrame
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Vertical.Family
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The label of an orbit torus is the label of its return map

Let `φ` be a diffeomorphism of a surface `M` preserving a two-form `σ`, let `x` be a periodic point
of least period `d` with linearized return map `R = dφ^d_x`, and let `X_φ = (ℝ / ℤ)_s × Y_φ` carry a
block almost complex structure `J` with vertical family `K`. The orbit torus `(ℝ / ℤ) × γ_x` is an
embedded pseudoholomorphic square-zero torus. Taubes's count weights it by its label `(ε, i)`, read
off from the determinant signs of its normal operator twisted by the four real line bundles of the
torus (`TauCeti.embeddedTorusLabel`). This file computes that label: if `K` does not depend on `s`
along the orbit and `σ_x` tames `K`, then

`ε = sgn det (1 - R)`, and `i = 1` if `det (1 + R) < 0`, `i = 0` otherwise

(`TauCeti.SmoothMappingTorus.embeddedTorusLabel_range_orbitTorus`). No nondegeneracy of `R` is
needed.

* **The frame.** A smooth path `Φ(t) : ℂ → T_x M` of complex linear isomorphisms from `i` to
  `K_((s, t), x)`, with `R Φ(t + d) = Φ(t)`, frames the complex normal line of the orbit torus by
  the section descended from `Φ(t) 1` (`TauCeti.SmoothMappingTorus.framedOrbitTorus`).
* **The operator.** In this frame the normal operator of the orbit torus is, on constants, half the
  connection `S(t) = i Φ(t)⁻¹ Φ'(t)` of the frame
  (`TauCeti.SmoothMappingTorus.normalOperator_framedOrbitTorus_const_apply_one`). So it is the model
  operator `∂bar + ν + μ conj` with `S (Im z) w = 2 (ν z w + μ z conj w)`
  (`TauCeti.SmoothMappingTorus.torusLinearCoeff_normalOperator_framedOrbitTorus`,
  `TauCeti.SmoothMappingTorus.torusConjCoeff_normalOperator_framedOrbitTorus`).
* **The signs.** The twisted determinant signs of the framed orbit torus are those of this model
  operator (`TauCeti.SmoothMappingTorus.twistSign_framedOrbitTorus`), and for a unitary frame these
  are the signs that `R` prescribes
  (`TauCeti.exists_unitary_frame_forall_torusTwistSign_eq_orbitTorusTwistSign`).

The label and the weights are also stated for an almost complex structure `J` on `X_φ` with
`J ∂_s = T` that preserves the vertical subbundle, through its vertical family
(`TauCeti.SmoothMappingTorus.embeddedTorusLabel_range_orbitTorus_of_block`,
`TauCeti.SmoothMappingTorus.embeddedTorusWeight_range_orbitTorus_of_block`).

A frame `Φ(t)` complex linear for `K_((s, t), x)` at every `s` exists only when `K` does not depend
on `s` along the orbit; the label of an orbit torus for other block structures is not computed here.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2 (the operators of the orbit tori and the signs of `det (1 ∓ R)`).
-/

public noncomputable section

open Bundle Set Module Filter Function ComplexConjugate
open scoped Manifold ContDiff Topology ENNReal

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {d : ℕ} {x : M}
  {K : ∀ p : (ℝ × ℝ) × M, AlmostComplexStructure (TangentSpace I p.2)}

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩

private theorem smoothness_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

section Frame

variable (hx : IsPeriodicPt φ d x) [Fact (0 < (d : ℝ))]
  (hmin : minimalPeriod φ x = d)
  (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 (K p).toLinearMap.toContinuousLinearMap))
  (hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p)
  (ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
    mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))
  {R : E →L[ℝ] E} (hR : HasMFDerivAt I I (⇑φ)^[d] x R) {Φ : ℝ → ℂ →L[ℝ] E}
  (hΦ : ∀ t, (Φ t).IsInvertible) (hΦs : ContDiff ℝ ∞ Φ) (hseam : ∀ t, R ∘L Φ (t + d) = Φ t)
  (hKΦ : ∀ (z : ℝ × ℝ) w, K (z, x) (Φ z.2 w) = Φ z.2 (Complex.I * w))

/-- The descended block structure on `(ℝ / ℤ) × Y_φ`. -/
local notation "JX" => suspensionAlmostComplexStructure φ hK hs ht

/-- The uniformized orbit torus. -/
local notation "fU" => orbitTorusUniformization hx hmin

/-- The covering map `(s, t) ↦ [s + t i]` of the uniformized orbit torus. -/
local notation "πU" => ((↑) : ℂ → ℂ ⧸ rectangularLattice 1 d) ∘ Complex.equivRealProdCLM.symm

section Scaling

variable (hn : (∞ : ℕ∞ω) ≠ 0) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] (hdim : finrank ℝ P = finrank ℝ (ℝ × (ℝ × E)) - finrank ℝ ℂ)

/-- The complex structure of the normal bundle of the uniformized orbit torus. -/
local notation "JN" => SmoothEmbedding.normalComplexStructure fU hn JX hdim
  (mapsTo_tangentRange_orbitTorusUniformization hx hmin hn K hK hs ht)

include hR hseam hKΦ in
/-- **Descended sections in a complex linear frame.** If the frame `Φ(t) : ℂ → T_x M` intertwines
multiplication by `i` with the vertical structures along the orbit, the normal section descended
from `Φ(t) c` is the complex multiple by `c` of the one descended from `Φ(t) 1`. -/
theorem smul_fiberEquiv_symm_orbitTorusNormalSection (c : ℂ) (p : ℂ ⧸ rectangularLattice 1 d) :
    letI := (fU).normalSpaceFiberBundle hn hdim
    letI := (fU).normalSpaceVectorBundle hn hdim
    c • ((JN).fiberEquiv p).symm (orbitTorusNormalSection hx hmin hn (fun t ↦ Φ t 1) p) =
      ((JN).fiberEquiv p).symm (orbitTorusNormalSection hx hmin hn (fun t ↦ Φ t c) p) := by
  let := (fU).normalSpaceFiberBundle hn hdim
  let := (fU).normalSpaceVectorBundle hn hdim
  obtain ⟨z, rfl⟩ : ∃ z, πU z = p :=
    (QuotientAddGroup.mk_surjective.comp Complex.equivRealProdCLM.symm.surjective) p
  have hu (c : ℂ) (t : ℝ) : R (Φ (t + d) c) = Φ t c := congrArg (· c) (hseam t)
  refine (((JN).fiberEquiv _).symm_apply_eq.2 ?_).symm
  rw [Bundle.ContinuousComplexStructure.fiberEquiv_smul, ContinuousLinearEquiv.apply_symm_apply,
    orbitTorusNormalSection_mk hx hmin hn hR (u := fun t ↦ Φ t 1) (hu 1),
    orbitTorusNormalSection_mk hx hmin hn hR (u := fun t ↦ Φ t c) (hu c),
    normalComplexStructure_orbitTorusNormalMap hx hmin hn hdim K hK hs ht, hKΦ, mul_one,
    ← map_smul, ← map_smul, ← map_add]
  have h := LinearMap.apply_eq_re_smul_one_add_im_smul_I
    ((SmoothEmbedding.prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).isImmersion.normalClass z hn ∘ₗ
      LinearMap.inr ℝ (ℝ × ℝ) E ∘ₗ (Φ z.2 : ℂ →ₗ[ℝ] E)) c
  exact congrArg (orbitTorusNormalMap hx hmin hn z) h

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [FiniteDimensional ℝ E] in
include hΦ hKΦ in
/-- In a complex linear frame `Φ` with connection `S`, `K (Φ' c) = Φ (S c)`. -/
private theorem apply_deriv_eq_apply_frameConnection (z : ℝ × ℝ)
    (hΦd : DifferentiableAt ℝ Φ z.2) (c : ℂ) :
    (K (z, x) (deriv (fun t ↦ Φ t c) z.2) : E) =
      Φ z.2 (frameConnection (Complex.I • ContinuousLinearMap.id ℝ ℂ) Φ z.2 c) := by
  have hd : deriv (fun t ↦ Φ t c) z.2 = deriv Φ z.2 c :=
    (hΦd.hasDerivAt.clm_apply (hasDerivAt_const _ c)).deriv.trans (by simp)
  have hΦi : Φ z.2 ((Φ z.2).inverse (deriv Φ z.2 c)) = deriv Φ z.2 c :=
    congrArg (· (deriv Φ z.2 c)) (hΦ z.2).self_comp_inverse
  refine (congrArg (K _) (hd.trans hΦi.symm)).trans ((hKΦ z _).trans ?_)
  exact congrArg (Φ z.2) (by simp [frameConnection_apply])

variable [SigmaCompactSpace M]
  [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus φ ↦
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 1 (ℝ × (ℝ × E))
    (fun y : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]

include hR hΦ hΦs hseam hKΦ in
/-- **The normal operator of the orbit torus on constant multiples of a frame.** Let `Φ(t)` be a
smooth path of complex linear frames along the orbit, compatible with the seam, let `S` be its
connection, and let `e` be the section of the complex normal line of the uniformized orbit torus
descended from `Φ(t) 1`. The normal Cauchy–Riemann operator sends `c • e` to `(S(t) c / 2) • e` on
the tangent vector `1` at `[s + t i]`. -/
theorem normalCauchyRiemannOperator_smul_orbitTorusNormalSection_apply_one (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ P = 2 * finrank ℂ G)] (c : ℂ) (z : ℝ × ℝ) :
    letI := (fU).normalSpaceFiberBundle hn hdim
    letI := (fU).normalSpaceVectorBundle hn hdim
    (fU).normalCauchyRiemannOperator P hn
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (ℂ ⧸ rectangularLattice 1 d)) JX hdim
        (mapsTo_tangentRange_orbitTorusUniformization hx hmin hn K hK hs ht)
        (fun p ↦ c • ((JN).fiberEquiv p).symm
          (orbitTorusNormalSection hx hmin hn (fun t ↦ Φ t 1) p)) (πU z) (1 : ℂ) =
      ((2⁻¹ : ℝ) • frameConnection (Complex.I • ContinuousLinearMap.id ℝ ℂ) Φ z.2 c) •
        ((JN).fiberEquiv (πU z)).symm
          (orbitTorusNormalSection hx hmin hn (fun t ↦ Φ t 1) (πU z)) := by
  let := (fU).normalSpaceFiberBundle hn hdim
  let := (fU).normalSpaceVectorBundle hn hdim
  have hu (c : ℂ) (t : ℝ) : R (Φ (t + d) c) = Φ t c := congrArg (· c) (hseam t)
  have hmul := smul_fiberEquiv_symm_orbitTorusNormalSection hx hmin hK hs ht hR hseam hKΦ hn hdim
  rw [hmul, funext (hmul c)]
  refine ((JN).fiberEquiv (πU z)).injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply,
    fiberEquiv_normalCauchyRiemannOperator_orbitTorusNormalSection_apply_one hx hmin hn hdim
      K hK hs ht G hR (u := fun t ↦ Φ t c) (hu c) (hΦs.clm_apply contDiff_const) z,
    orbitTorusNormalSection_mk hx hmin hn hR (u := fun t ↦ Φ t _) (hu _) z,
    apply_deriv_eq_apply_frameConnection hΦ hKΦ z (hΦs.differentiable (by simp) z.2)]
  exact (map_smul ((orbitTorusNormalMap hx hmin hn z).toLinearMap ∘ₗ
    (SmoothEmbedding.prodMkLeft 𝓘(ℝ, ℝ × ℝ) I (B := ℝ × ℝ) x).isImmersion.normalClass z hn ∘ₗ
      LinearMap.inr ℝ (ℝ × ℝ) E ∘ₗ (Φ z.2 : ℂ →ₗ[ℝ] E)) _ _).symm

end Scaling

variable (hW : finrank ℝ (ℝ × (ℝ × E)) = 4)

omit [FiniteDimensional ℝ E] in
include hW in
private theorem finrank_normal : finrank ℝ ℂ = finrank ℝ (ℝ × (ℝ × E)) - finrank ℝ ℂ := by
  simp [hW]

/-- **The orbit torus, framed by a frame along the orbit.** A smooth path of isomorphisms
`Φ(t) : ℂ → T_x M` compatible with the seam, `R Φ(t + d) = Φ(t)`, frames the normal line of the
uniformized orbit torus by the normal section descended from `Φ(t) 1`. The frame `Φ` need not be
complex linear for the vertical structures here; the normal operator is computed when it is. -/
@[expose] def framedOrbitTorus : NormallyFramedTorus JX hW where
  lattice := rectangularLattice 1 d
  toSmoothEmbedding := fU
  isPseudoholomorphic := isPseudoholomorphic_orbitTorusUniformization hx hmin K hK hs ht
  frame p :=
    letI := (fU).normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := (fU).normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    ((SmoothEmbedding.normalComplexStructure (P := ℂ) fU (by simp) JX (by simp [hW])
      (mapsTo_tangentRange_orbitTorusUniformization hx hmin _ K hK hs ht)).fiberEquiv p).symm
        (orbitTorusNormalSection hx hmin (by simp) (fun t ↦ Φ t 1) p)
  frame_ne_zero p := by
    let := (fU).normalSpaceFiberBundle (P := ℂ) smoothness_ne_zero (finrank_normal hW)
    let := (fU).normalSpaceVectorBundle (P := ℂ) smoothness_ne_zero (finrank_normal hW)
    obtain ⟨z, rfl⟩ : ∃ z, πU z = p :=
      (QuotientAddGroup.mk_surjective.comp Complex.equivRealProdCLM.symm.surjective) p
    refine (map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)).not.2 fun h ↦ ?_
    rw [orbitTorusNormalSection_mk_eq_zero_iff hx hmin _ hR (u := fun t ↦ Φ t 1)
      (fun t ↦ congrArg (· 1) (hseam t))] at h
    exact one_ne_zero ((hΦ z.2).injective (h.trans (map_zero _).symm))
  contMDiff_frame := by
    let := (fU).normalSpaceFiberBundle (P := ℂ) smoothness_ne_zero (finrank_normal hW)
    let := (fU).normalSpaceVectorBundle (P := ℂ) smoothness_ne_zero (finrank_normal hW)
    exact Bundle.ContinuousComplexStructure.contMDiff_section_fiberEquiv_symm ℂ _
      ((fU).contMDiff_normalComplexStructure (m := ∞) _ JX (by simp) _ _)
      (contMDiff_orbitTorusNormalSection hx hmin _ _ hR (fun t ↦ congrArg (· 1) (hseam t))
        (hΦs.clm_apply contDiff_const))

/-- The framed orbit torus of `Φ`. -/
local notation "TΦ" => framedOrbitTorus hx hmin hK hs ht hR hΦ hΦs hseam hW

/-- The framed orbit torus is parametrized by `ℂ ⧸ (ℤ + d i ℤ)`. -/
@[simp]
theorem lattice_framedOrbitTorus : (TΦ).lattice = rectangularLattice 1 d :=
  (rfl)

/-- The embedding of the framed orbit torus is the uniformized orbit torus. -/
@[simp]
theorem toSmoothEmbedding_framedOrbitTorus : (TΦ).toSmoothEmbedding = fU :=
  (rfl)

/-- The frame of the framed orbit torus at `p` is the value at `p` of the normal section descended
from `Φ(t) 1`, read in the complex normal line. -/
@[simp]
theorem frame_framedOrbitTorus (p : ℂ ⧸ rectangularLattice 1 d) :
    letI := (fU).normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    letI := (fU).normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    (TΦ).frame p =
      ((SmoothEmbedding.normalComplexStructure (P := ℂ) fU (by simp) JX (by simp [hW])
        (mapsTo_tangentRange_orbitTorusUniformization hx hmin _ K hK hs ht)).fiberEquiv p).symm
          (orbitTorusNormalSection hx hmin (by simp) (fun t ↦ Φ t 1) p) :=
  (rfl)

/-- The framed orbit torus has the image of the orbit torus. -/
theorem range_toSmoothEmbedding_framedOrbitTorus :
    range (TΦ).toSmoothEmbedding = range (orbitTorus φ hx) :=
  range_orbitTorusUniformization hx hmin

variable [SigmaCompactSpace M]
  [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus φ ↦
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 1 (ℝ × (ℝ × E))
    (fun y : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]

include hKΦ in
/-- **The normal operator of a framed orbit torus is the operator of its connection.** Let `S` be
the connection of the frame `Φ`, complex linear for the vertical structures along the orbit. On the
constant function `c`, the normal operator of the framed orbit torus sends the tangent vector `1` at
`[z]` to `S (Im z) c / 2`. -/
theorem normalOperator_framedOrbitTorus_const_apply_one (c z : ℂ) :
    (TΦ).normalOperator (fun _ ↦ c) (z : ℂ ⧸ (TΦ).lattice) (1 : ℂ) =
      (2⁻¹ : ℝ) • frameConnection (Complex.I • ContinuousLinearMap.id ℝ ℂ) Φ z.im c := by
  refine smul_left_injective ℂ ((TΦ).frame_ne_zero z) ?_
  rw [NormallyFramedTorus.normalOperator_def]
  refine (apply_smul_eq_lineFrameOperator_smul (TΦ).frame _ _ (fun _ ↦ c) _ (1 : ℂ)).symm.trans ?_
  exact normalCauchyRiemannOperator_smul_orbitTorusNormalSection_apply_one hx hmin hK hs ht hR hΦ
    hΦs hseam hKΦ smoothness_ne_zero (finrank_normal hW) ℂ c (z.re, z.im)

variable {ν μ : ℂ ⧸ rectangularLattice 1 d → ℂ}
  (hνμ : ∀ (z : ℂ) w, frameConnection (Complex.I • ContinuousLinearMap.id ℝ ℂ) Φ z.im w =
    2 * (ν z * w + μ z * conj w))

include hKΦ hνμ in
private theorem normalOperator_framedOrbitTorus_const_apply_one_eq (c z : ℂ) :
    (TΦ).normalOperator (fun _ ↦ c) (z : ℂ ⧸ (TΦ).lattice) (1 : ℂ) =
      ν (z : ℂ ⧸ rectangularLattice 1 d) * c + μ (z : ℂ ⧸ rectangularLattice 1 d) * conj c := by
  rw [normalOperator_framedOrbitTorus_const_apply_one hx hmin hK hs ht hR hΦ hΦs hseam hKΦ hW c z,
    hνμ, Complex.real_smul]
  push_cast
  ring

include hKΦ hνμ in
/-- If the connection `S` of the frame is `S (Im z) w = 2 (ν z w + μ z conj w)`, the complex-linear
coefficient of the normal operator of the framed orbit torus is `ν`. -/
theorem torusLinearCoeff_normalOperator_framedOrbitTorus (z : ℂ) :
    torusLinearCoeff (TΦ).normalOperator (z : ℂ ⧸ (TΦ).lattice) =
      ν (z : ℂ ⧸ rectangularLattice 1 d) := by
  have hop := normalOperator_framedOrbitTorus_const_apply_one_eq hx hmin hK hs ht hR hΦ hΦs hseam
    hKΦ hW hνμ
  rw [torusLinearCoeff_apply, hop, hop, map_one, Complex.conj_I]
  linear_combination (μ z - ν z) / 2 * Complex.I_mul_I

include hKΦ hνμ in
/-- If the connection `S` of the frame is `S (Im z) w = 2 (ν z w + μ z conj w)`, the antilinear
coefficient of the normal operator of the framed orbit torus is `μ`. -/
theorem torusConjCoeff_normalOperator_framedOrbitTorus (z : ℂ) :
    torusConjCoeff (TΦ).normalOperator (z : ℂ ⧸ (TΦ).lattice) =
      μ (z : ℂ ⧸ rectangularLattice 1 d) := by
  have hop := normalOperator_framedOrbitTorus_const_apply_one_eq hx hmin hK hs ht hR hΦ hΦs hseam
    hKΦ hW hνμ
  rw [torusConjCoeff_apply, hop, hop, map_one, Complex.conj_I]
  linear_combination (ν z - μ z) / 2 * Complex.I_mul_I

include hKΦ hνμ in
/-- **The twisted signs of a framed orbit torus are those of its model operator.** If the frame `Φ`
is complex linear for the vertical structures along the orbit and its connection `S` is
`S (Im z) w = 2 (ν z w + μ z conj w)` with smooth `ν`, `μ`, the determinant signs of the normal
operator of the framed orbit torus twisted by the four real line bundles are those of the model
operator `∂bar + ν + μ conj`. -/
theorem twistSign_framedOrbitTorus
    [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
      (fun y : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ rectangularLattice 1 d) ℂ (Trivial _ ℂ)) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (TΦ).twistSign = torusTwistSign A hν hμ hp hp_top := by
  rw [← (TΦ).torusTwistSign_normalOperator A hp hp_top]
  exact torusTwistSign_congr A _ _ hν hμ
    (funext <| QuotientAddGroup.mk_surjective.forall.2 <|
      torusLinearCoeff_normalOperator_framedOrbitTorus hx hmin hK hs ht hR hΦ hΦs hseam hKΦ hW hνμ)
    (funext <| QuotientAddGroup.mk_surjective.forall.2 <|
      torusConjCoeff_normalOperator_framedOrbitTorus hx hmin hK hs ht hR hΦ hΦs hseam hKΦ hW hνμ)
    hp hp_top

end Frame

/-! ### The label -/

variable [SigmaCompactSpace M]
  [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus φ ↦
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
    (fun y : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]

/-- **The label of an orbit torus is the label of its return map.** Let `φ` be a diffeomorphism of a
surface preserving a two-form `σ`, and let `X_φ = (ℝ / ℤ) × Y_φ` carry the block almost complex
structure descended from a vertical family `K`. Let `x` be a point of least period `d > 0`, with
linearized return map `D = d(φ^[d])_x`, and suppose that `K_((s, t), x)` does not depend on `s` and
that `σ_x` tames `K_((0, 0), x)`. Then the label that the determinant signs of the twisted normal
operators attach to the orbit torus of `x` is `(sgn det (1 - D), i)`, with `i = 1` if
`det (1 + D) < 0` and `i = 0` otherwise. -/
theorem embeddedTorusLabel_range_orbitTorus (hW : finrank ℝ (ℝ × (ℝ × E)) = 4)
    (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 (K p).toLinearMap.toContinuousLinearMap))
    (hs : ∀ p : (ℝ × ℝ) × M, K (p.1 + (1, 0), p.2) = K p)
    (ht : ∀ (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (K p v) = K (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v))
    {σ : SmoothTwoForm I M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hx : IsPeriodicPt φ d x) (hd : 0 < d) (hmin : minimalPeriod φ x = d)
    (hKs : ∀ s t, K ((s, t), x) = K ((0, t), x))
    (htame : ∀ v : TangentSpace I x, v ≠ 0 → 0 < σ.eval₂ x v (K ((0, 0), x) v)) :
    embeddedTorusLabel (suspensionAlmostComplexStructure φ hK hs ht) hW
        (range (orbitTorus φ hx)) =
      (SignType.sign (LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d] ⟨x, hx.eq⟩)),
        if LinearMap.det (LinearMap.id + fixedPointDerivative I (⇑φ)^[d] ⟨x, hx.eq⟩) < 0
          then 1 else 0) := by
  have : Fact (0 < (d : ℝ)) := ⟨Nat.cast_pos.2 hd⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hE : finrank ℝ E = 2 := by rw [finrank_prod, finrank_prod, finrank_self] at hW; omega
  obtain ⟨R, hR⟩ : ∃ R : E →L[ℝ] E, HasMFDerivAt I I (⇑φ)^[d] x R :=
    ⟨_, ((φ.contMDiff.iterate d).mdifferentiable (by simp) x).hasMFDerivAt⟩
  obtain ⟨σx, hanti, hσK, hσt, hRσ, hRK⟩ := exists_bilin_verticalFamilyAt hE.le hσ ht 0 htame hx hR
  set b := finBasisOfFinrankEq ℝ E hE
  set A : FiniteBundleAtlas ℂ (ℂ ⧸ rectangularLattice 1 d) ℂ (Trivial _ ℂ) :=
    Classical.choice FiniteBundleAtlas.nonempty
  obtain ⟨Φ, hΦs, hΦ, hKΦ, -, hseam, ν, μ, hν, hμ, hνμ, hsign⟩ :=
    exists_unitary_frame_forall_torusTwistSign_eq_orbitTorusTwistSign A (p := 2) (ℓ := 1)
      (e := (rectangularLatticeEquivProd 1 d).symm) b (contDiff_verticalFamilyAt hK 0 x)
      (fun t v ↦ by
        rw [verticalFamilyAt_apply, verticalFamilyAt_apply]
        exact (K ((0, t), x)).apply_apply v)
      hanti hσK hσt hRσ hRK (by simp) (by simp) one_pos (Nat.cast_pos.2 hd) (by simp) (by simp)
  have hKΦ' (z : ℝ × ℝ) (w : ℂ) : K (z, x) (Φ z.2 w) = Φ z.2 (Complex.I * w) := by
    rw [show z = (z.1, z.2) from rfl, hKs]
    exact (verticalFamilyAt_apply K 0 x z.2 _).symm.trans
      ((congrArg (· w) (hKΦ z.2)).trans (by simp))
  have : IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) 1 (ℝ × (ℝ × E))
      (fun y : UnitAddCircle × SmoothMappingTorus φ ↦
        TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y) := .of_le (n := ∞) (by simp)
  set T := framedOrbitTorus hx hmin hK hs ht hR hΦ hΦs hseam hW
  obtain ⟨h₀, hl⟩ := apply_zero_eq_and_twistLabel_eq_of_eq_orbitTorusTwistSign_toMatrix
    (ZLattice.finrank_addSubgroup_eq_two T.lattice) (s := T.twistSign)
    (e := (rectangularLatticeEquivProd 1 d).symm) b fun χ ↦
      (congrFun (twistSign_framedOrbitTorus hx hmin hK hs ht hR hΦ hΦs hseam hKΦ' hW hνμ A hν hμ
        (by simp) (by simp)) χ).trans (hsign χ)
  rw [← range_toSmoothEmbedding_framedOrbitTorus hx hmin hK hs ht hR hΦ hΦs hseam hW,
    embeddedTorusLabel_range, hR.fixedPointDerivative_eq]
  exact Prod.ext (T.label_fst.trans h₀) (T.label_snd.trans hl)

section Block

variable {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
  (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
  (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
      (fiberForm φ σ hσ)) q v (J q v))

variable (hW : finrank ℝ (ℝ × (ℝ × E)) = 4) (hx : IsPeriodicPt φ d x) (hd : 0 < d)
  (hmin : minimalPeriod φ x = d)
  (hJx : ∀ s t, verticalFamily J hJV ((s, t), x) = verticalFamily J hJV ((0, t), x))

include hJs hJtame hd hmin hJx in
/-- **The label of an orbit torus for a block almost complex structure.** Let `J` be an almost
complex structure on `X_φ = (ℝ / ℤ) × Y_φ` with `J ∂_s = T`, preserving the vertical subbundle, with
vertical restriction tamed by `ω_v`, and let `x` be a point of least period `d > 0` along whose
orbit torus the vertical restriction of `J` does not depend on `s`. Then the label of the orbit
torus of `x` is `(sgn det (1 - D), i)` for the return map `D = d(φ^[d])_x`, with `i = 1` if
`det (1 + D) < 0` and `i = 0` otherwise. -/
theorem embeddedTorusLabel_range_orbitTorus_of_block :
    embeddedTorusLabel J hW (range (orbitTorus φ hx)) =
      (SignType.sign (LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d] ⟨x, hx.eq⟩)),
        if LinearMap.det (LinearMap.id + fixedPointDerivative I (⇑φ)^[d] ⟨x, hx.eq⟩) < 0
          then 1 else 0) := by
  have h := embeddedTorusLabel_range_orbitTorus hW (contMDiff_verticalFamily hJV)
    (verticalFamily_add_fst hJV) (mfderiv_symm_verticalFamily hJV) hσ hx hd hmin hJx
    fun v hv ↦ eval₂_verticalFamily_pos hJV hJtame ((0, 0), x) hv
  rwa [suspensionAlmostComplexStructure_verticalFamily hJV hJs] at h

include hJs hJtame hd hmin hJx in
/-- **The weights of an orbit torus are those of its return map.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.embeddedTorusLabel_range_orbitTorus_of_block`, the local weights of the
orbit torus of `x`, defined by the determinant signs of its twisted normal operators, are the
weights of the label that the return map `D = d(φ^[d])_x` prescribes. For an orbit with
`det (1 - D) = 0` the sign of the label is `0`, which the weights do not distinguish from `-`. -/
theorem embeddedTorusWeight_range_orbitTorus_of_block :
    embeddedTorusWeight J hW (range (orbitTorus φ hx)) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d] ⟨x, hx.eq⟩)))
        (if LinearMap.det (LinearMap.id + fixedPointDerivative I (⇑φ)^[d] ⟨x, hx.eq⟩) < 0
          then 1 else 0) := by
  funext m
  rw [embeddedTorusWeight_def,
    embeddedTorusLabel_range_orbitTorus_of_block hJs hJV hJtame hW hx hd hmin hJx]
  simp only [sign_eq_one_iff]

end Block

end TauCeti.SmoothMappingTorus
