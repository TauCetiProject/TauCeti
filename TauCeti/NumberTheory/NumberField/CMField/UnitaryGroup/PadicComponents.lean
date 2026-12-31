/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DiagonalModification
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gauge
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
import TauCeti.Data.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding

/-!
# The `p`-adic components and the Weyl gauge of a finite adelic unitary point

Let `σ τ : E → F` be a family of embeddings of a CM field into a normed field over `ℚ_[p]`. Each
of them extends to the finite adeles of `E` through the completion at the prime above `p` that it
induces, so a finite adelic unitary point `g` has a matrix over `F` for each `τ`. This file defines
this homomorphism and evaluates the Weyl gauge `TauCeti.DualWeylModule.weylGauge` along it.

A rational point of the standard space is read through the embeddings themselves, and a point is
read at `τ` in the invertible matrices over the closed unit ball of `F` exactly when it is integral
at the prime that `σ τ` induces. Hence the gauge does not change when a rational point moves both
the point and the vector, or when the point is multiplied on the right by a point integral above
`p`; and at a point integral above `p` the gauge is at most `1` exactly when all coordinates have
norm at most `1`. For embeddings that factor through `j : ℂ → F`, two Weyl vectors of gauge at most
`1` at the same point, the first for `j ∘ conj` and the second for `j`, have a Hermitian inner
product `z` with `‖j z‖ ≤ 1`.

## Main definitions

* `TauCeti.finiteAdelicUnitaryGroup.padicComponents`: a finite adelic unitary point read at each
  embedding of a family.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_finiteRationalEmbedding_standard`: the
  components of a rational point of the standard space.
* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_comp_finiteRationalEmbedding_standard`: the
  same for embeddings that factor through a coefficient ring.
* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_inv_comp_complexConj`: the components of `g⁻¹`
  at the conjugate embeddings `σ τ ∘ conj` are the transposes of the components of `g`.
* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_inv_comp_conj`: the same for embeddings
  `j ∘ φ τ` that factor through `ℂ`, with the conjugation of `ℂ`.
* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_diagonalModification`: the components of a
  diagonal modification at each embedding.
* `TauCeti.finiteAdelicUnitaryGroup.padicComponents_mem_range_iff`: the points with integral
  components.
* `TauCeti.finiteAdelicUnitaryGroup.weylGauge_padicComponents_finiteRationalEmbedding_mul`,
  `TauCeti.finiteAdelicUnitaryGroup.weylGauge_padicComponents_mul`: invariance of the gauge under
  rational points and under points integral above `p`.
* `TauCeti.finiteAdelicUnitaryGroup.weylGauge_padicComponents_le_one_iff`: gauge at most `1` at a
  point integral above `p`.
* `TauCeti.finiteAdelicUnitaryGroup.norm_map_inner_le_one_of_weylGauge`: `‖j ⟪u, v⟫_ℂ‖ ≤ 1` for
  Weyl vectors `u`, `v` of gauge at most `1` at `g` for `j ∘ conj` and `j`.

## Provenance

This follows the adelic homomorphism in `New.weylGauge`, and `New.integralAbove`, of
`src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean`, and `New.adeleExtension_mem_intGL`,
`New.weylGauge_embFin`, `New.weylGauge_mul_of_mem_integralAbove`, `New.weylGauge_le_one_iff`,
`New.map_inv_weightEmbedding_comp_conj` and `New.gramForm_mem_embValRing` of
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open IsDedekindDomain Matrix NumberField TauCeti.DualWeylModule
open scoped InnerProductSpace

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {T : Type*} (σ : T → E →+* F)

/-- A finite adelic unitary point read at each embedding `σ τ` of a family. -/
noncomputable def padicComponents : finiteAdelicUnitaryGroup E ι →* T → GL ι F :=
  MonoidHom.pi fun τ ↦ (GeneralLinearGroup.map ((σ τ).finiteAdeleRingExtension p)).comp
    (finiteAdelicUnitaryGroup E ι).subtype

/-- The component at `τ` is the entrywise image under the adelic extension of `σ τ`. -/
theorem padicComponents_apply (g : finiteAdelicUnitaryGroup E ι) (τ : T) :
    padicComponents p σ g τ =
      GeneralLinearGroup.map ((σ τ).finiteAdeleRingExtension p) g.val :=
  (rfl)

/-- Rational points of the standard space are read through the embeddings themselves. -/
@[simp]
theorem padicComponents_finiteRationalEmbedding_standard
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E ι).gram) (τ : T) :
    padicComponents p σ ((FramedHermitianSpace.standard E ι).finiteRationalEmbedding γ) τ =
      GeneralLinearGroup.map (σ τ) (γ : GL ι E) := by
  rw [padicComponents_apply, FramedHermitianSpace.coe_finiteRationalEmbedding]
  ext i j
  simp

/-- If the embeddings factor as `j ∘ φ τ`, the components of a rational point of the standard space
are the images under `j` of its images under the maps `φ τ`. -/
theorem padicComponents_comp_finiteRationalEmbedding_standard {S : Type*} [CommRing S]
    (j : S →+* F) (φ : T → E →+* S)
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E ι).gram) :
    padicComponents p (fun τ ↦ j.comp (φ τ))
        ((FramedHermitianSpace.standard E ι).finiteRationalEmbedding γ) =
      fun τ ↦ GeneralLinearGroup.map j (GeneralLinearGroup.map (φ τ) (γ : GL ι E)) := by
  funext τ
  rw [padicComponents_finiteRationalEmbedding_standard, GeneralLinearGroup.map_comp,
    MonoidHom.comp_apply]

/-- The components of `g⁻¹` at the conjugate embeddings `σ τ ∘ conj` are the transposes of the
components of `g` at the embeddings `σ τ`. -/
theorem padicComponents_inv_comp_complexConj (g : finiteAdelicUnitaryGroup E ι) (τ : T) :
    (padicComponents p (fun τ ↦ (σ τ).comp (IsCMField.complexConj E : E →+* E)) g⁻¹ τ).val =
      (padicComponents p σ g τ).valᵀ := by
  have hinv : (g⁻¹.val : Matrix ι ι (FiniteAdeleRing (𝓞 E) E)) =
      (g.val : Matrix ι ι (FiniteAdeleRing (𝓞 E) E))ᴴ := by
    simpa only [Subgroup.coe_inv, star_eq_conjTranspose] using
      coe_inv_eq_star_of_mem_unitarySubgroup g.property
  ext a b
  simp only [padicComponents_apply, GeneralLinearGroup.map_apply, transpose_apply, hinv,
    conjTranspose_apply, RingHom.finiteAdeleRingExtension_comp_complexConj_apply, star_star]

/-- Let the embeddings factor as `j ∘ φ τ` through `ℂ`. The components of `g⁻¹` at the embeddings
`j ∘ conj ∘ φ τ` are the transposes of the components of `g` at the embeddings `j ∘ φ τ`. -/
theorem padicComponents_inv_comp_conj (j : ℂ →+* F) (φ : T → E →+* ℂ)
    (g : finiteAdelicUnitaryGroup E ι) (τ : T) :
    (padicComponents p (fun τ ↦ (j.comp (starRingEnd ℂ)).comp (φ τ)) g⁻¹ τ).val =
      (padicComponents p (fun τ ↦ j.comp (φ τ)) g τ).valᵀ := by
  have hcomp (τ : T) : (j.comp (starRingEnd ℂ)).comp (φ τ) =
      (j.comp (φ τ)).comp (IsCMField.complexConj E : E →+* E) := by
    ext x
    simp only [RingHom.comp_apply, RingHom.coe_coe, IsCMField.complexEmbedding_complexConj]
  simp only [hcomp, padicComponents_inv_comp_complexConj]

open Classical in
/-- The `p`-adic component of a diagonal modification at `τ` is the diagonal matrix scaling
coordinate `l` by `a` if the prime induced by `σ τ` lies in `S`, and by `a⁻¹` if its conjugate
lies in `S`. -/
theorem padicComponents_diagonalModification
    (S : Finset (HeightOneSpectrum (𝓞 E))) (a : ℚˣ) (l : ι) (τ : T) :
    (padicComponents p σ (diagonalModification S a l) τ).val =
      Matrix.diagonal fun i ↦ if i = l then
        (if (σ τ).padicPrime p ∈ S then ((a : ℚ) : F) else 1) /
          (if ((σ τ).padicPrime p).conjPlace ∈ S then ((a : ℚ) : F) else 1)
      else 1 := by
  ext i k
  rw [padicComponents_apply, GeneralLinearGroup.map_apply, RingHom.finiteAdeleRingExtension_apply]
  have hproj := congrFun (congrFun (coe_proj_diagonalModification S a l ((σ τ).padicPrime p)) i) k
  simp only [proj_apply, Matrix.diagonal_apply] at hproj
  rw [hproj, Matrix.diagonal_apply]
  simp only [apply_ite ((σ τ).adicCompletionExtension p), map_div₀, map_ratCast, map_one, map_zero]

/-- The component at `τ` is an invertible matrix over the closed unit ball exactly when the point is
integral at the prime that `σ τ` induces. -/
theorem padicComponents_mem_range_iff [IsUltrametricDist F] (g : finiteAdelicUnitaryGroup E ι)
    (τ : T) :
    padicComponents p σ g τ ∈
        (GeneralLinearGroup.map (n := ι) (Subring.unitClosedBall F).subtype).range ↔
      proj E ι ((σ τ).padicPrime p) g ∈ (GeneralLinearGroup.map (n := ι)
        (((σ τ).padicPrime p).adicCompletionIntegers E).subtype).range := by
  rw [padicComponents_apply, RingHom.map_finiteAdeleRingExtension_mem_range_iff, proj_eq_map]

/-- A point integral at all primes above `p` is integral at the primes that the embeddings
induce. -/
theorem integralOn_above_le_integralOn_range_padicPrime {F : Type*} [NormedDivisionRing F]
    [NormedAlgebra ℚ_[p] F] (σ : T → E →+* F) :
    integralOn E ι {w | (p : 𝓞 E) ∈ w.asIdeal} ≤
      integralOn E ι (Set.range fun τ ↦ (σ τ).padicPrime p) :=
  integralOn_antitone (Set.range_subset_iff.2 fun τ ↦ (σ τ).natCast_p_mem_padicPrime p)

variable {S : Type*} [CommRing S] {j : S →+* F} [Fintype T] [DecidableEq T] {n : ℕ}
  {μ : T → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] {e : T → ℤ}

/-- The gauge is unchanged by right multiplication by a point integral at the primes that the
embeddings induce, in particular by a point integral above `p`. -/
theorem weylGauge_padicComponents_mul (g : finiteAdelicUnitaryGroup E (Fin n))
    {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralOn E (Fin n) (Set.range fun τ ↦ (σ τ).padicPrime p)) :
    weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) (g * k) =
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) g := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  choose u hu using fun τ ↦
    (padicComponents_mem_range_iff p σ k τ).2 (mem_integralOn_iff.1 hk _ ⟨τ, rfl⟩)
  exact weylGauge_mul_of_integral (N := fun _ ↦ n) g u hu

/-- At a point integral at the primes that the embeddings induce, in particular at a point integral
above `p`, gauge at most `1` means integral coordinates. -/
theorem weylGauge_padicComponents_le_one_iff {k : finiteAdelicUnitaryGroup E (Fin n)}
    (hk : k ∈ integralOn E (Fin n) (Set.range fun τ ↦ (σ τ).padicPrime p))
    (ξ : (∀ τ, BoundedSSYT n (μ τ)) → S) :
    weylGauge (N := fun _ ↦ n) j μ e (padicComponents p σ) k ξ ≤ 1 ↔ ∀ A, ‖j (ξ A)‖ ≤ 1 := by
  rw [← one_mul k, weylGauge_padicComponents_mul p σ 1 hk, weylGauge_one_apply,
    pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Function.comp_apply]

/-- Let the embeddings factor as `j ∘ φ τ` through the coefficient ring. Then the gauge is unchanged
when a rational point of the standard space moves both the point and the vector, the vector through
the maps `φ τ`. For another frame `x` the point would act through `x⁻¹ * γ * x`. -/
theorem weylGauge_padicComponents_finiteRationalEmbedding_mul (φ : T → E →+* S)
    (g : finiteAdelicUnitaryGroup E (Fin n))
    (γ : unitaryGroupOf (FramedHermitianSpace.standard E (Fin n)).gram)
    (ξ : (∀ τ, BoundedSSYT n (μ τ)) → S) :
    weylGauge (N := fun _ ↦ n) j μ e (padicComponents p fun τ ↦ j.comp (φ τ))
        ((FramedHermitianSpace.standard E (Fin n)).finiteRationalEmbedding γ * g)
        ((prodSchurRep (N := fun _ ↦ n) μ e
          fun τ ↦ GeneralLinearGroup.map (φ τ) (γ : GL (Fin n) E)).val *ᵥ ξ) =
      weylGauge (N := fun _ ↦ n) j μ e (padicComponents p fun τ ↦ j.comp (φ τ)) g ξ := by
  refine weylGauge_mul_apply_of_comp_eq (N := fun _ ↦ n) _ g ?_
  rw [padicComponents_comp_finiteRationalEmbedding_standard, prodSchurRep_map (N := fun _ ↦ n),
    GeneralLinearGroup.val_map_apply]
  exact funext fun A ↦ RingHom.map_mulVec j _ ξ A

omit [Fintype T] [DecidableEq T] in
/-- The `p`-adic components are continuous. -/
theorem continuous_padicComponents : Continuous (padicComponents (ι := ι) p σ) := by
  refine continuous_pi fun τ ↦ ?_
  simpa only [padicComponents_apply, Function.comp_def] using
    ((σ τ).continuous_finiteAdeleRingExtension p).generalLinearGroup_map.comp continuous_subtypeVal

omit [Fintype T] [DecidableEq T] in
/-- The entries of the `p`-adic components lie in the compositum of the fields generated over
`ℚ_[p]` by the images of the embeddings. -/
theorem padicComponents_apply_val_mem_iSup (g : finiteAdelicUnitaryGroup E ι) (τ : T) (a b : ι) :
    (padicComponents p σ g τ).val a b ∈
      ⨆ τ, IntermediateField.adjoin ℚ_[p] (Set.range (σ τ)) := by
  rw [padicComponents_apply]
  refine le_iSup (fun τ ↦ IntermediateField.adjoin ℚ_[p] (Set.range (σ τ))) τ
    (IntermediateField.algebra_adjoin_le_adjoin ℚ_[p] _ ?_)
  simpa using (σ τ).adicCompletionExtension_mem_adjoin p _


/-- **Pointwise pairing integrality.** Let `φ τ : E → ℂ` be a finite family of embeddings, along
which finite adelic unitary points are read. If `u` has Weyl gauge at most `1` at `g` for
`j ∘ conj` and `v` has Weyl gauge at most `1` at `g` for `j`, then `‖j ⟪u, v⟫_ℂ‖ ≤ 1`. -/
theorem norm_map_inner_le_one_of_weylGauge (j : ℂ →+* F) (φ : T → E →+* ℂ)
    {g : finiteAdelicUnitaryGroup E (Fin n)} {u v : WeylCoord (fun _ : T ↦ n) μ}
    (hu : weylGauge (N := fun _ ↦ n) (j.comp (starRingEnd ℂ)) μ e
      (padicComponents p fun τ ↦ (j.comp (starRingEnd ℂ)).comp (φ τ)) g u.coords ≤ 1)
    (hv : weylGauge (N := fun _ ↦ n) j μ e
      (padicComponents p fun τ ↦ j.comp (φ τ)) g v.coords ≤ 1) :
    ‖j ⟪u, v⟫_ℂ‖ ≤ 1 := by
  have : IsUltrametricDist F := .of_normedAlgebra ℚ_[p]
  have hstar : j ∘ star u.coords = j.comp (starRingEnd ℂ) ∘ u.coords := by
    ext T
    simp only [Function.comp_apply, Pi.star_apply, RingHom.comp_apply, starRingEnd_apply]
  rw [WeylCoord.inner_eq, RingHom.map_dotProduct_mulVec, prodGramMatrix_map,
    WeylCoord.toCoords_apply, WeylCoord.toCoords_apply, hstar]
  exact norm_dotProduct_prodGramMatrix_mulVec_le_one
    (fun τ ↦ padicComponents_inv_comp_conj p j φ g τ) hu hv

end TauCeti.finiteAdelicUnitaryGroup
