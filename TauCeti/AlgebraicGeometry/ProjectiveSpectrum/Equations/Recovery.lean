/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Restriction
import TauCeti.Algebra.Module.Submodule.Saturation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BasicOpen
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Recovering homogeneous equations from projective quotients

Suppose the standard opens of homogeneous elements of positive degree cover the ambient projective
scheme. A form restricts to zero on a projective quotient exactly when some power of each
element sends it into the defining ideal. This tests the scheme structure on each chart,
so the criterion also works over rings with nilpotents.
Vanishing of the first quotient's equations on the second gives a unique factorization
of the second quotient through the first. For a degree-one cover and a finitely generated ideal,
it is enough to check a single sufficiently large degree. It suffices for the maps on the affine
base to factor in that degree. No saturation is required for the factorization.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules TauCeti.AlgebraicGeometry

universe u

open HomogeneousIdeal in
/-- For a basic-open cover by elements of the irrelevant ideal, a form maps to the zero section
of the twist exactly when a power of each chart element sends the form into the kernel. -/
theorem AlgebraicGeometry.Proj.twistingSheafMap_app_top_eq_zero_iff {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f)
    {ι : Type*} (a : ι → A) (ha : ∀ i, a i ∈ irrelevant 𝒜)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) {d : ℕ} (r : 𝒜 d) :
    (Proj.twistingSheafMap f hf (d : ℤ)).app ⊤
        (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ r) = 0 ↔
      ∀ i, ∃ N : ℕ, f (a i ^ N * r.val) = 0 := by
  rw [Proj.twistingSheafMap_app_toTwistingSheaf]
  let q : ℬ d := ⟨f r, Graded.map_mem _ r.property⟩
  -- The inverse image of the top open is definitionally top on the source of the Proj map.
  change Proj.toTwistingSheaf ℬ (rfl : (d : ℤ) = d) ⊤ q = 0 ↔ _
  rw [Proj.twistingSheaf.toTwistingSheaf_top_eq_zero_iff (fun i ↦ f (a i))
    (fun i ↦ toIdeal_irrelevant_le_comap (𝒜 := 𝒜) (ℬ := ℬ) f (fun h ↦ Graded.map_mem _ h) (ha i))
    (Proj.iSup_basicOpen_map_eq_top f hf a hcover)]
  simp only [q, map_mul, map_pow]

namespace HomogeneousIdeal

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜)
  {ι : Type*} (a : ι → A)

open HomogeneousLocalization

section Vanishing

variable (ha : ∀ i, a i ∈ HomogeneousIdeal.irrelevant 𝒜)
  (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤)

include ha hcover

/-- For a cover by standard opens of elements of the irrelevant ideal, a form vanishes on the
quotient iff some power of each chart element sends the form into the ideal. -/
theorem twistingSheafMap_app_top_eq_zero_iff {d : ℕ} (r : 𝒜 d) :
    (Proj.twistingSheafMap I.quotientGradingMk
      (irrelevant_le_map_of_surjective _ I.quotientGradingMk_surjective) (d : ℤ)).app ⊤
        (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ r) = 0 ↔
      ∀ i, ∃ N : ℕ, a i ^ N * r.val ∈ I.toIdeal := by
  rw [Proj.twistingSheafMap_app_top_eq_zero_iff _ _ a ha hcover r]
  simp only [quotientGradingMk_apply, Ideal.Quotient.eq_zero_iff_mem]

end Vanishing

section Recovery

variable {m : ι → ℕ} (ha : ∀ i, a i ∈ 𝒜 (m i)) (hm : ∀ i, 0 < m i)
  (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤)

include ha hm hcover

/-- If some power of each chart element sends each homogeneous element of `I` into `J`,
the ideal sheaf of the projective quotient by `I` is contained in that for `J`. -/
theorem ker_projι_le_ker_projι_of_exists_pow_mul_mem
    (J : HomogeneousIdeal 𝒜)
    (h : ∀ (i : ι) (d : ℕ) (r : 𝒜 d), r.val ∈ I.toIdeal →
      ∃ k : ℕ, a i ^ k * r.val ∈ J.toIdeal) : I.projι.ker ≤ J.projι.ker := by
  let U (i : ι) : (Proj 𝒜).affineOpens :=
    ⟨Proj.basicOpen 𝒜 (a i), Proj.isAffineOpen_basicOpen 𝒜 (a i) (ha i) (hm i)⟩
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U hcover
  intro i s hs
  obtain ⟨z, rfl⟩ := (Proj.awayToSection_bijective 𝒜 (a i) (ha i) (hm i)).2 s
  have hz : z ∈ RingHom.ker (Away.map I.quotientGradingMk (a i)) :=
    (I.awayToSection_mem_ker_projι_iff (ha i) (hm i) z).mp hs
  apply (J.awayToSection_mem_ker_projι_iff (ha i) (hm i) z).mpr
  obtain ⟨d, _, r, hr, hI, rfl⟩ :=
    (Away.mem_ker_map_iff I.quotientGradingMk (ha i)).mp hz
  rw [Away.map_mk, Away.mk_eq_zero_iff]
  simp only [← map_pow, ← map_mul, quotientGradingMk_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact h i (d • m i) ⟨r, hr⟩
    (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [quotientGradingMk_apply] using hI))

/-- If some power of each chart element sends each homogeneous element of `I` into `J`,
the projective quotient by `J` factors uniquely through the quotient by `I`. -/
theorem existsUnique_comp_projι_eq_of_exists_pow_mul_mem
    (J : HomogeneousIdeal 𝒜)
    (h : ∀ (i : ι) (d : ℕ) (r : 𝒜 d), r.val ∈ I.toIdeal →
      ∃ k : ℕ, a i ^ k * r.val ∈ J.toIdeal) :
    ∃! f : Proj J.quotientGrading ⟶ Proj I.quotientGrading, f ≫ I.projι = J.projι := by
  have hh := I.ker_projι_le_ker_projι_of_exists_pow_mul_mem a ha hm hcover J h
  exact ⟨IsClosedImmersion.lift I.projι J.projι hh, IsClosedImmersion.lift_fac _ _ _,
    fun g hg ↦ (cancel_mono I.projι).mp (hg.trans (IsClosedImmersion.lift_fac _ _ _).symm)⟩

/-- The second projective quotient factors through the first one over projective space
if all homogeneous equations of the first quotient vanish on the second. -/
theorem existsUnique_comp_projι_eq_of_twistingSheafMap_app_top_eq_zero
    (J : HomogeneousIdeal 𝒜)
    (h : ∀ (d : ℕ) (r : 𝒜 d),
      r.val ∈ I.toIdeal →
        (Proj.twistingSheafMap J.quotientGradingMk
          (irrelevant_le_map_of_surjective _ J.quotientGradingMk_surjective) (d : ℤ)).app ⊤
            (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ r) = 0) :
    ∃! f : Proj J.quotientGrading ⟶ Proj I.quotientGrading, f ≫ I.projι = J.projι :=
  I.existsUnique_comp_projι_eq_of_exists_pow_mul_mem a ha hm hcover J fun i d r hr ↦
    (J.twistingSheafMap_app_top_eq_zero_iff a
      (fun j ↦ mem_irrelevant_of_mem _ (hm j) (ha j)) hcover r).mp (h d r hr) i

end Recovery

variable (ha : ∀ i, a i ∈ 𝒜 1)
  (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤)

include ha hcover

/-- Suppose standard opens of degree-one elements cover `Proj 𝒜` and `I` is finitely generated.
One sufficiently large degree of its equations suffices for the factorization criterion.
The same bound works for every target ideal. -/
theorem exists_forall_existsUnique_comp_projι_eq_of_twistingSheafMap_app_top_eq_zero
    (hI : I.toIdeal.FG) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∀ (J : HomogeneousIdeal 𝒜),
      (∀ (r : 𝒜 d), r.val ∈ I.toIdeal →
        (Proj.twistingSheafMap J.quotientGradingMk
          (irrelevant_le_map_of_surjective _ J.quotientGradingMk_surjective) (d : ℤ)).app ⊤
            (Proj.toTwistingSheaf 𝒜 (rfl : (d : ℤ) = d) ⊤ r) = 0) →
      ∃! f : Proj J.quotientGrading ⟶ Proj I.quotientGrading, f ≫ I.projι = J.projι := by
  obtain ⟨D, hD⟩ := I.toIdeal.exists_forall_le_iff_homogeneous_mem_of_mem_of_pow_mul_mem
    I.isHomogeneous hI
  refine ⟨D, fun d hd J h ↦ I.existsUnique_comp_projι_eq_of_exists_pow_mul_mem
    a ha (fun _ ↦ one_pos) hcover J ?_⟩
  intro i e r hr
  let K : Ideal A := Submodule.saturation (.powers (a i)) J.toIdeal
  have hcancel (k : ℕ) (f : A) (hf : a i ^ k * f ∈ K) : f ∈ K :=
    Submodule.mem_saturation_of_smul_mem dvd_rfl ⟨k, rfl⟩ hf
  have hmem : r.val ∈ K := ((hD d hd (a i) (ha i) K hcancel).mpr
    (fun f hf hfd ↦ by
      obtain ⟨k, hk⟩ :=
        (J.twistingSheafMap_app_top_eq_zero_iff a
          (fun j ↦ mem_irrelevant_of_mem _ one_pos (ha j)) hcover ⟨f, hfd⟩).mp (h ⟨f, hfd⟩ hf) i
      exact Submodule.mem_saturation_iff.mpr ⟨a i ^ k, ⟨k, rfl⟩, hk⟩)) hr
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Submodule.mem_saturation_iff.mp hmem
  exact ⟨k, hk⟩

local notation "p" => Proj.toSpecCoeff 𝒜

/-- Suppose standard opens of degree-one elements cover `Proj 𝒜` and `I` is finitely generated.
In sufficiently large degree, a factorization of the restriction maps on the affine base induces
a unique factorization of `Proj J` through `Proj I` over the ambient projective scheme.
The degree bound is independent of `J`. -/
theorem exists_forall_existsUnique_comp_projι_eq_of_projRestriction_factors
    (hI : I.toIdeal.FG) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∀ (J : HomogeneousIdeal 𝒜) (g : (pushforward p).obj ((pushforward I.projι).obj
        (Proj.twistingSheaf I.quotientGrading (d : ℤ))) ⟶
        (pushforward p).obj ((pushforward J.projι).obj
          (Proj.twistingSheaf J.quotientGrading (d : ℤ)))),
      I.projRestriction d ≫ g = J.projRestriction d →
      ∃! f : Proj J.quotientGrading ⟶ Proj I.quotientGrading, f ≫ I.projι = J.projι := by
  obtain ⟨D, hD⟩ :=
    I.exists_forall_existsUnique_comp_projι_eq_of_twistingSheafMap_app_top_eq_zero a ha hcover hI
  exact ⟨D, fun d hd J g hg ↦
    hD d hd J fun r hr ↦ I.twistingSheafMap_app_top_eq_zero_of_projRestriction_factors J r g hg hr⟩

end HomogeneousIdeal
