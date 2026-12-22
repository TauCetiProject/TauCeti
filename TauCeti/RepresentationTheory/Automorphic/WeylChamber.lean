/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.Finite
public import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis
public import TauCeti.RepresentationTheory.Automorphic.SplittingSection

/-!
# Arthur families on Weyl chambers

Index the chambers by the bases of a real root pairing. The simple coroots span the
relative space, while the members of the family are defined on the full imaginary
dual of the coweight space. No choice of a complement to the coroot span is needed.

* `RootPairing.isCorootFamily_iff` reduces the family condition to smoothness and
  agreement with the simply reflected base on each wall.
* `TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_eq_coroot_covolume_smul_sum`
  factors the covolume of the full coroot lattice out of the regular sum.
* `RootPairing.exists_coroot_splitting` gives one section and determinant formula
  valid for all families and all Haar normalizations. By
  `RootPairing.mem_dualFaceNormals_corootSpanBasis_iff`, each normal space in the
  formula is the span of the coroots annihilated by a functional.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemmas 17.1 and 17.6, pp. 93–94 and 100–101.
-/

public section

open MeasureTheory Module Submodule TauCeti.ArthurFamily
open scoped ContDiff

variable {ι M E F : Type*} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (P : RootPairing ι ℝ M E)

local notation "B" => RootPairing.Base.corootSpanBasis (P := P)

/-- The simple-reflection wall test for an Arthur family. Agreement is imposed on the
whole hyperplane in the ambient dual, including the central directions. -/
theorem RootPairing.isCorootFamily_iff [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : P.Base → StrongDual ℝ E → F) :
    IsCorootFamily B P.corootWallPerm c ↔
      (∀ b, ContDiff ℝ ∞ (c b)) ∧
        ∀ (b : P.Base) (i : b.support) (x : StrongDual ℝ E), x (P.coroot i) = 0 →
          c (b.map (RootPairing.Equiv.reflection P i)) x = c b x := by
  classical
  constructor
  · intro h
    refine ⟨h.smooth, fun b i x hx ↦ ?_⟩
    simpa only [corootWallPerm_apply] using h.wall ⟨b, i⟩ x (by simpa using hx)
  · rintro ⟨hs, hw⟩
    refine ⟨P.dualFacet_corootWallPerm, fun u ↦ ?_, hs, ?_⟩
    · simp
    · rintro ⟨b, i⟩ x hx
      rw [corootWallPerm_apply]
      exact hw b i x (by simpa using hx)

variable [Fintype P.Base]

variable {P} in
/-- Off the simple walls the regularized sum has a single lattice factor common
to all chambers. The product evaluates the simple coroots at the imaginary parameter. -/
theorem TauCeti.ArthurFamily.IsCorootFamily.regularizedSum_eq_coroot_covolume_smul_sum
    [NormedAddCommGroup F] [NormedSpace ℂ F] {τ : Equiv.Perm (Σ b : P.Base, b.support)}
    {c : P.Base → StrongDual ℝ E → F} (hc : IsCorootFamily B τ c)
    [MeasurableSpace (P.corootSpan ℝ)] [BorelSpace (P.corootSpan ℝ)]
    (μ : Measure (P.corootSpan ℝ)) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (x : StrongDual ℝ E) (hx : ∀ (b : P.Base) (i : b.support), x (P.coroot i) ≠ 0) :
    hc.regularizedSum μ x =
      (ZLattice.covolume (span ℤ (Set.range (P.corootSpanMem ℝ))) μ : ℂ) •
        ∑ b : P.Base, (∏ i : b.support, Complex.I * x (P.coroot i))⁻¹ • c b x := by
  rw [hc.regularizedSum_eq μ x (fun b i ↦ by simpa using hx b i), Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Basis.arthurTheta_eq_prod_div_covolume, b.span_int_range_corootSpanBasis,
    inv_div, div_eq_mul_inv, mul_smul]
  simp

local notation "N" D:max => Submodule.dualCoannihilator (span ℝ D)

open scoped Classical in
/-- **Determinant splitting for the chambers of a root pairing.** A single translation
puts pairs of faces that meet after translation and have complementary normal spaces
in bijection with all complementary pairs of face normals. The inverse is projection
along the two annihilators. The formula holds for noncommuting families at every
parameter, in particular at zero. -/
theorem RootPairing.exists_coroot_splitting [MeasurableSpace E] [BorelSpace E] :
    have : FiniteDimensional ℝ E := P.isPerfPair_toLinearMap.finiteDimensional_right
    ∃ (δ : Dual ℝ (P.corootSpan ℝ)) (e : ↥(Basis.splittingFaces B δ) ≃ ↥(Basis.splittingNormals B)),
      (∀ z, e z = Basis.splittingNormalsOfFaces B δ z) ∧
      (∀ w, (e.symm w).val = Basis.splittingSection B δ w) ∧
      ∀ {F : Type*} [NormedRing F] [NormedAlgebra ℂ F]
        {τ : Equiv.Perm (Σ b : P.Base, b.support)} {c d : P.Base → StrongDual ℝ E → F}
        (hc : IsCorootFamily B τ c) (hd : IsCorootFamily B τ d)
        (μ : Measure (P.corootSpan ℝ)) [μ.IsAddHaarMeasure]
        (ν : ∀ W : Submodule ℝ (P.corootSpan ℝ), Measure W) [∀ W, (ν W).IsAddHaarMeasure],
        (hc.mul hd).regularizedSum μ = fun x ↦
          ∑ w : ↥(Basis.splittingNormals B),
            let z := Basis.splittingSection B δ w
            ((w.val.1.addHaarSplittingCoeff w.val.2 μ (ν w.val.1) (ν w.val.2) : ℝ) : ℂ) •
              (hc.faceSum z.1 (ν (N z.1)) x * hd.faceSum z.2 (ν (N z.2)) x) := by
  classical
  intro hE
  obtain ⟨δ, hδ⟩ := TauCeti.exists_dual_forall_linearIndepOn_activeSet
    (fun b : P.Base ↦ b.corootSpanBasis.linearIndependent)
  have hs (b c : P.Base) (j : c.support) :
      (∀ i, 0 ≤ b.corootSpanBasis.repr (c.corootSpanBasis j) i) ∨
        ∀ i, b.corootSpanBasis.repr (c.corootSpanBasis j) i ≤ 0 := by
    rw [c.corootSpanBasis_apply]
    exact b.repr_corootSpanMem_sign j
  have hbij : Function.Bijective (Basis.splittingNormalsOfFaces B δ) := by
    refine ⟨Basis.injective_splittingNormalsOfFaces B δ hs (fun b c y ↦ hδ b c y), fun w ↦ ?_⟩
    obtain ⟨b, -⟩ := (Basis.mem_dualFaceNormals B).mp ((Basis.mem_splittingNormals B).mp
      w.property).1
    have : Nonempty P.Base := ⟨b⟩
    exact (Basis.bijective_splittingNormalsOfFaces B δ hs (fun p q y ↦ hδ p q y)
      P.exists_forall_nonneg_corootSpanBasis).2 w
  let e := Equiv.ofBijective _ hbij
  have he (w) : (e.symm w).val = Basis.splittingSection B δ w := by
    rw [← Basis.splittingSection_splittingNormalsOfFaces B δ hs (fun p q y ↦ hδ p q y)]
    exact congrArg (Basis.splittingSection B δ) (e.apply_symm_apply w)
  refine ⟨δ, e, fun _ ↦ rfl, he, ?_⟩
  intro F _ _ τ c d hc hd μ _ ν _
  exact hc.regularizedSum_mul_eq_sum_splittingNormals hd μ ν
    P.pairwise_disjoint_open_corootSpanBasis hs δ (fun p q y ↦ hδ p q y)
