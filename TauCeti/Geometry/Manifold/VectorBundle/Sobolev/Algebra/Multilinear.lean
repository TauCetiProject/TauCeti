/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteSpan
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Duality
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp

/-!
# Multilinear maps on Bessel-potential spaces of sections

Let `M` be a compact manifold without boundary modelled on a finite-dimensional real inner product
space `E` of dimension `n`, let `1 < p < ∞` and let `s` be a real order with `s p > n`. This file
extends the algebra property of the Bessel-potential spaces `H^{s,p}` of distributional sections
from bilinear to multilinear maps, with coefficients that are themselves only `H^{s,p}`.

Let `W` and `W₂` be smooth vector bundles over `M` and `ι` a finite type. The continuous
multilinear maps `W × ⋯ × W → W₂`, with factors indexed by `ι`, form a smooth vector bundle.
Applying a section `φ` of it to sections `u l` of `W` pointwise defines a continuous linear map

`H^{s,p}(Mult(W, …, W; W₂)) → L(H^{s,p}(W), …, H^{s,p}(W); H^{s,p}(W₂))`

(`TauCeti.SquareChartPartition.besselPotentialMultilinearApplyOfFinrankLtL`) into the Banach space
of continuous multilinear maps, so that
`‖φ(u₁, …, uₖ)‖_{H^{s,p}} ≤ C ‖φ‖_{H^{s,p}} ‖u₁‖_{H^{s,p}} ⋯ ‖uₖ‖_{H^{s,p}}`. It is characterized by
its values on elements given by locally integrable sections
(`besselPotentialToDistribution_besselPotentialMultilinearApplyOfFinrankLtL`), and this determines
it, since every element of `H^{s,p}`, `s ≥ 0`, is given by a locally integrable section
(`TauCeti.SquareChartPartition.exists_ofSection_eq_besselPotentialToDistribution`). A smooth
fibrewise multilinear map `Q` is a section of class `H^{s,p}` of every order, and gives a continuous
multilinear map `H^{s,p}(W) × ⋯ × H^{s,p}(W) → H^{s,p}(W₂)`
(`TauCeti.SquareChartPartition.besselPotentialMultilinearOfFinrankLtL`). The factors are sections of
one bundle `W`; the bundle may be a direct sum.

The proof reduces to products with scalar functions. By compactness there are finitely many smooth
sections `t j` of `W` and smooth sections `c j` of its dual with `v = ∑ j, c j v • t j`
(`TauCeti.exists_fin_spanning_contMDiffSection`, `TauCeti.exists_contMDiff_coeff_of_span`), and so

`φ(u₁, …, uₖ) = ∑_J c_{J 1}(u₁) ⋯ c_{J k}(uₖ) • φ(t_{J 1}, …, t_{J k})`,

summed over the functions `J` from the factors to the indices `j`. The maps `u ↦ c j u` and
`φ ↦ φ(t_{J 1}, …, t_{J k})` are smooth bundle maps, which act continuously on `H^{s,p}`
(`TauCeti.SquareChartPartition.besselPotentialMapCLM`), and multiplication of sections of `W₂` by
scalar functions is the bilinear case
(`TauCeti.SquareChartPartition.besselPotentialBilinOfFinrankLtL`).

## Main declarations

* `TauCeti.SquareChartPartition.besselPotentialMultilinearApplyOfFinrankLtL`: applying `H^{s,p}`
  multilinear coefficients to `H^{s,p}` sections, with
  `besselPotentialToDistribution_besselPotentialMultilinearApplyOfFinrankLtL`.
* `TauCeti.SquareChartPartition.memBesselPotential_ofSection_multilinear_of_finrank_lt_mul` and
  `TauCeti.SquareChartPartition.locallyIntegrableSection_multilinear_of_finrank_lt_mul`: the
  pointwise application is `H^{s,p}` and locally integrable.
* `TauCeti.SquareChartPartition.besselPotentialMultilinearOfFinrankLtL`: the continuous multilinear
  map of `H^{s,p}` sections induced by a smooth fibrewise multilinear map, with
  `besselPotentialToDistribution_besselPotentialMultilinearOfFinrankLtL`.

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, Proposition 3.7 (the algebra `H^s(ℝⁿ)`,
  `s > n / 2`).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39 (products).
-/

public section

noncomputable section

open Bundle Module
open scoped ENNReal NNReal Manifold ContDiff

namespace TauCeti.SquareChartPartition

open BundleDistribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)]
  [∀ x, TopologicalSpace (W₂ x)] [TopologicalSpace (TotalSpace G₂ W₂)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂] [ContMDiffVectorBundle ∞ G₂ W₂ 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W₂ x)] [∀ x, ContinuousSMul ℝ (W₂ x)]
  {κ κ₂ κr ν : Type*} [Fintype κ] [Fintype κ₂] [Fintype κr] [Fintype ν]
  {s : ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-! ### Expansions of multilinear maps in products -/

section Expansion

variable {X Y Z N : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup N]
  [NormedSpace ℝ N] {ι ι' : Type*} [Fintype ι] [Fintype ι'] (B : X →L[ℝ] Y →L[ℝ] Y)

/-- For an action `B` of `X` on `Y` and continuous linear maps `C j l : Z → X` and `D j : N → Y`,
the map sending `a : N` to the continuous multilinear map
`z ↦ ∑ j, B (C j l₁ (z l₁)) (B (C j l₂ (z l₂)) (⋯ (D j a)))`, for a fixed enumeration `l₁, l₂, …` of
the index type. -/
private def expansionL (C : ι' → ι → Z →L[ℝ] X) (D : ι' → N →L[ℝ] Y) :
    N →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : ι ↦ Z) Y :=
  ∑ j, (((ContinuousMultilinearMap.mkPiAlgebraFin ℝ (Fintype.card ι)
    (Y →L[ℝ] Y)).compContinuousLinearMap fun k ↦
      B ∘L C j ((Fintype.equivFin ι).symm k)).domDomCongr
        (Fintype.equivFin ι).symm).flipLinear ∘L D j

/-- The defining formula of `expansionL`. -/
private theorem expansionL_apply (C : ι' → ι → Z →L[ℝ] X) (D : ι' → N →L[ℝ] Y) (a : N) (z : ι → Z) :
    expansionL B C D a z = ∑ j, (List.ofFn fun k ↦
      B (C j ((Fintype.equivFin ι).symm k) (z ((Fintype.equivFin ι).symm k)))).prod (D j a) := by
  simp [expansionL]

end Expansion

/-! ### Products with scalar functions -/

section Scalar

variable
  (R : SquareChartPartition κr 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (A₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (G₂ →L[ℝ] ℝ)
    fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)

variable (E G₂ W₂) in
/-- Multiplication of vectors of `W₂` by scalars, as a smooth fibrewise bilinear map
`ℝ × W₂ → W₂`. -/
private def smulSection : Cₛ^∞⟮𝓘(ℝ, E); ℝ →L[ℝ] G₂ →L[ℝ] G₂,
    fun x ↦ Trivial M ℝ x →L[ℝ] W₂ x →L[ℝ] W₂ x⟯ where
  toFun x := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ (W₂ x))
  contMDiff_toFun x :=
    (contMDiff_const_trivialHom (ContinuousLinearMap.id ℝ ℝ) x).clm_bundle_smulRight <| by
      simpa using (ContMDiffSection.clmId 𝓘(ℝ, E) G₂ ∞ W₂).contMDiff x

/-- Successive multiplication by scalar elements of `H^{s,p}` given by locally integrable functions
`a i` is multiplication by the function `∏ i, a i`, and the product is locally integrable. -/
private theorem scalarProd_fin (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p)
    {β : A₂.besselPotentialSpace s p} {v : ∀ x, W₂ x} (hv : LocallyIntegrableSection 𝓘(ℝ, E) G₂ v)
    (hβ : A₂.besselPotentialToDistribution s p β = ofSection 𝓘(ℝ, E) G₂ v) :
    ∀ (n : ℕ) {f : Fin n → R.besselPotentialSpace s p} {a : Fin n → ∀ x : M, Trivial M ℝ x},
      (∀ i, LocallyIntegrableSection 𝓘(ℝ, E) ℝ (a i)) →
      (∀ i, R.besselPotentialToDistribution s p (f i) = ofSection 𝓘(ℝ, E) ℝ (a i)) →
      LocallyIntegrableSection 𝓘(ℝ, E) G₂ (fun x ↦ (∏ i, (a i x : ℝ)) • v x) ∧
        A₂.besselPotentialToDistribution s p
          ((List.ofFn fun i ↦ R.besselPotentialBilinOfFinrankLtL A₂ A₂ (smulSection E G₂ W₂) hp hsp
            (f i)).prod β) = ofSection 𝓘(ℝ, E) G₂ fun x ↦ (∏ i, (a i x : ℝ)) • v x
  | 0, f, a, _, _ => by simpa using ⟨hv, hβ⟩
  | n + 1, f, a, ha, hf => by
    obtain ⟨hl, hd⟩ := scalarProd_fin hp hsp hv hβ n (fun i ↦ ha i.succ) fun i ↦ hf i.succ
    have h := R.besselPotentialToDistribution_besselPotentialBilinOfFinrankLtL A₂ A₂
      (smulSection E G₂ W₂) hp hsp (ha 0) hl (hf 0) hd
    have hl' := locallyIntegrableSection_bilin_of_finrank_lt_mul (A := R) (A' := A₂)
      (smulSection E G₂ W₂) hp hsp (ha 0) hl
      (hf 0 ▸ R.memBesselPotential_besselPotentialToDistribution _)
      (hd ▸ A₂.memBesselPotential_besselPotentialToDistribution _)
    have hsmul (x : M) (r : ℝ) (w : W₂ x) : smulSection E G₂ W₂ x r w = r • w := rfl
    simp only [hsmul, smul_smul, ← Fin.prod_univ_succ fun i ↦ (a i _ : ℝ)] at h hl'
    exact ⟨hl', by simpa only [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp] using h⟩

/-- The version of `scalarProd_fin` for families indexed by a finite type, multiplied in the order
of an enumeration `e`. -/
private theorem scalarProd_fintype {ι : Type*} [Fintype ι] {n : ℕ} (e : Fin n ≃ ι) (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p)
    {f : ι → R.besselPotentialSpace s p} {a : ι → ∀ x : M, Trivial M ℝ x}
    {β : A₂.besselPotentialSpace s p} {v : ∀ x, W₂ x}
    (ha : ∀ i, LocallyIntegrableSection 𝓘(ℝ, E) ℝ (a i))
    (hf : ∀ i, R.besselPotentialToDistribution s p (f i) = ofSection 𝓘(ℝ, E) ℝ (a i))
    (hv : LocallyIntegrableSection 𝓘(ℝ, E) G₂ v)
    (hβ : A₂.besselPotentialToDistribution s p β = ofSection 𝓘(ℝ, E) G₂ v) :
    LocallyIntegrableSection 𝓘(ℝ, E) G₂ (fun x ↦ (∏ i, (a i x : ℝ)) • v x) ∧
      A₂.besselPotentialToDistribution s p
        ((List.ofFn fun k ↦ R.besselPotentialBilinOfFinrankLtL A₂ A₂ (smulSection E G₂ W₂) hp hsp
          (f (e k))).prod β) = ofSection 𝓘(ℝ, E) G₂ fun x ↦ (∏ i, (a i x : ℝ)) • v x := by
  have h := scalarProd_fin R A₂ hp hsp hv hβ _ (fun i ↦ ha (e i)) fun i ↦ hf (e i)
  simpa only [fun x ↦ e.prod_comp fun i ↦ (a i x : ℝ)] using h

end Scalar

/-! ### Evaluation of multilinear bundle maps on smooth sections -/

variable {ι : Type*} [Fintype ι]

/-- Evaluation of multilinear maps `W × ⋯ × W → W₂` at a family of smooth sections of `W`, as a
smooth bundle map. -/
private def evalSection (t : ι → Cₛ^∞⟮𝓘(ℝ, E); G, W⟯) :
    Cₛ^∞⟮𝓘(ℝ, E); ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂ →L[ℝ] G₂,
      fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ W x) (W₂ x) →L[ℝ] W₂ x⟯ where
  toFun x :=
    have := VectorBundle.continuousSMul ℝ G W x
    ContinuousMultilinearMap.apply ℝ (fun _ : ι ↦ W x) (W₂ x) fun l ↦ t l x
  contMDiff_toFun := (contMDiff_hom_bundle_iff _).2 <|
    ContMDiff.continuousMultilinearMap_bundle_apply contMDiff_id fun l ↦
      (t l).contMDiff.comp (contMDiff_proj _)

omit [MeasurableSpace E] [BorelSpace E] in
variable (E G W) in
/-- Finitely many smooth sections `t j` of `W` and smooth coordinate functionals `c j` with
`∑ j, c j v • t j = v`. -/
private theorem exists_coframe : ∃ (m : ℕ) (t : Fin m → Cₛ^∞⟮𝓘(ℝ, E); G, W⟯)
    (c : Fin m → Cₛ^∞⟮𝓘(ℝ, E); G →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] Trivial M ℝ x⟯),
      ∀ x v, ∑ j, (c j x v : ℝ) • t j x = v := by
  have := VectorBundle.isTopologicalAddGroup ℝ G W
  have := VectorBundle.continuousSMul ℝ G W
  obtain ⟨m, t, ht⟩ := exists_fin_spanning_contMDiffSection (I := 𝓘(ℝ, E)) (n := ∞) (F := G)
    (V := W)
  obtain ⟨d, hd, hdt⟩ := exists_contMDiff_coeff_of_span (k := ⊤) (fun j ↦ (t j).contMDiff)
    fun x v ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).1 (ht x ▸ Submodule.mem_top)
  exact ⟨m, t, fun j ↦ ⟨fun x ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
      (d x), fun x ↦ (contMDiff_const_trivialHom
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x).clm_bundle_comp (hd x)⟩,
    hdt⟩

variable
  (P : SquareChartPartition ν 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂ →L[ℝ] ℝ)
    fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ W x) (W₂ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)
  (A : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  (A₂ : SquareChartPartition κ₂ 𝓘(ℝ, E) (G₂ →L[ℝ] ℝ)
    fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)

section Coframe

variable (R : SquareChartPartition κr 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  {m : ℕ} (t : Fin m → Cₛ^∞⟮𝓘(ℝ, E); G, W⟯)
  (c : Fin m → Cₛ^∞⟮𝓘(ℝ, E); G →L[ℝ] ℝ, fun x ↦ W x →L[ℝ] Trivial M ℝ x⟯)

/-- Application of multilinear coefficients, written in smooth sections `t j` and coordinate
functionals `c j`: the sum over `J : ι → Fin m` of the products of the scalar functions
`c (J l) (u l)` with the coefficient evaluated at the sections `t (J l)`. -/
private def multilinearApplyOfCoframe (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) :
    P.besselPotentialSpace s p →L[ℝ] ContinuousMultilinearMap ℝ
      (fun _ : ι ↦ A.besselPotentialSpace s p) (A₂.besselPotentialSpace s p) :=
  let _ := Classical.decEq ι
  expansionL (R.besselPotentialBilinOfFinrankLtL A₂ A₂ (smulSection E G₂ W₂) hp hsp)
    (fun (J : ι → Fin m) l ↦ A.besselPotentialMapCLM R (c (J l)).contMDiff s
      (by exact_mod_cast hp) ENNReal.coe_ne_top)
    fun J ↦ P.besselPotentialMapCLM A₂
      (evalSection (G₂ := G₂) (W₂ := W₂) fun l ↦ t (J l)).contMDiff s
      (by exact_mod_cast hp) ENNReal.coe_ne_top

/-- For a coframe, the operator built from it is represented by the pointwise application, which is
locally integrable. -/
private theorem multilinearApplyOfCoframe_apply (htc : ∀ x v, ∑ j, (c j x v : ℝ) • t j x = v)
    (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) {α : P.besselPotentialSpace s p}
    {β : ι → A.besselPotentialSpace s p}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ W x) (W₂ x)} {u : ι → ∀ x, W x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂) φ)
    (hu : ∀ l, LocallyIntegrableSection 𝓘(ℝ, E) G (u l))
    (hα : P.besselPotentialToDistribution s p α =
      ofSection 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂) φ)
    (hβ : ∀ l, A.besselPotentialToDistribution s p (β l) = ofSection 𝓘(ℝ, E) G (u l)) :
    LocallyIntegrableSection 𝓘(ℝ, E) G₂ (fun y ↦ φ y fun l ↦ u l y) ∧
      A₂.besselPotentialToDistribution s p
        (multilinearApplyOfCoframe P A A₂ R t c hp hsp α β) =
          ofSection 𝓘(ℝ, E) G₂ fun y ↦ φ y fun l ↦ u l y := by
  classical
  have hp' : 1 < (p : ℝ≥0∞) := by exact_mod_cast hp
  -- The pointwise expansion of `φ` in the sections `t j`.
  have hsum (y : M) : (φ y fun l ↦ u l y) =
      ∑ J : ι → Fin m, (∏ l, (c (J l) y (u l y) : ℝ)) • φ y fun l ↦ t (J l) y := by
    conv_lhs => rw [← funext fun l ↦ htc y (u l y), (φ y).map_sum]
    exact Finset.sum_congr rfl fun J _ ↦ (φ y).map_smul_univ _ _
  -- Each term is a product of scalar functions with an evaluation.
  have hterm (J : ι → Fin m) := scalarProd_fintype R A₂ (Fintype.equivFin ι).symm hp hsp
    (fun l ↦ (hu l).clm_bundle_apply (c (J l)).contMDiff.continuous)
    (fun l ↦ (A.besselPotentialToDistribution_besselPotentialMapCLM R (c (J l)).contMDiff hp'
      ENNReal.coe_ne_top (β l)).trans (by rw [hβ l, mapCLM_ofSection _ (hu l)]))
    (hφ.clm_bundle_apply
      (evalSection (G₂ := G₂) (W₂ := W₂) fun l ↦ t (J l)).contMDiff.continuous)
    ((P.besselPotentialToDistribution_besselPotentialMapCLM A₂
      (evalSection (G₂ := G₂) (W₂ := W₂) fun l ↦ t (J l)).contMDiff hp' ENNReal.coe_ne_top
      α).trans (by rw [hα, mapCLM_ofSection _ hφ]))
  have heval (J : ι → Fin m) (y : M) :
      evalSection (G₂ := G₂) (W₂ := W₂) (fun l ↦ t (J l)) y (φ y) = φ y fun l ↦ t (J l) y := rfl
  simp only [heval] at hterm
  simp only [hsum]
  refine ⟨.sum _ fun J _ ↦ (hterm J).1, ?_⟩
  rw [ofSection_sum _ fun J _ ↦ (hterm J).1, ← Finset.sum_congr rfl fun J _ ↦ (hterm J).2,
    ← map_sum, multilinearApplyOfCoframe, expansionL_apply]

end Coframe

/-! ### Multilinear coefficients of class `H^{s,p}` -/

/-- **Applying `H^{s,p}` multilinear coefficients to `H^{s,p}` sections.** On a compact manifold of
dimension `n`, let `1 < p < ∞` and let `s` be a real order with `s p > n`. Applying sections of the
bundle of continuous multilinear maps `W × ⋯ × W → W₂`, with factors indexed by a finite type `ι`,
to families of sections of `W` pointwise is a continuous linear map from `H^{s,p}` of that bundle to
the continuous multilinear maps `H^{s,p}(W) × ⋯ × H^{s,p}(W) → H^{s,p}(W₂)`. So
`‖α(u₁, …, uₖ)‖_{H^{s,p}} ≤ C ‖α‖_{H^{s,p}} ‖u₁‖_{H^{s,p}} ⋯ ‖uₖ‖_{H^{s,p}}`. It is characterized by
its distributional sections
(`besselPotentialToDistribution_besselPotentialMultilinearApplyOfFinrankLtL`): for elements given
by locally integrable sections `φ` and `u l`, the result is given by `y ↦ φ y fun l ↦ u l y`. -/
def besselPotentialMultilinearApplyOfFinrankLtL (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) :
    P.besselPotentialSpace s p →L[ℝ] ContinuousMultilinearMap ℝ
      (fun _ : ι ↦ A.besselPotentialSpace s p) (A₂.besselPotentialSpace s p) :=
  -- An auxiliary partition for scalar functions, and an auxiliary coframe of `W`.
  let R := (exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := ℝ →L[ℝ] ℝ)
    (V := fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)).choose_spec.some
  multilinearApplyOfCoframe P A A₂ R (exists_coframe E G W).choose_spec.choose
    (exists_coframe E G W).choose_spec.choose_spec.choose hp hsp

/-- `TauCeti.SquareChartPartition.besselPotentialMultilinearApplyOfFinrankLtL` sends elements whose
distributional sections are those of a locally integrable section `φ` of the bundle of multilinear
maps and of locally integrable sections `u l` of `W` to the element with the distributional section
of `y ↦ φ y fun l ↦ u l y`. -/
theorem besselPotentialToDistribution_besselPotentialMultilinearApplyOfFinrankLtL (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) {α : P.besselPotentialSpace s p}
    {β : ι → A.besselPotentialSpace s p}
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ W x) (W₂ x)} {u : ι → ∀ x, W x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂) φ)
    (hu : ∀ l, LocallyIntegrableSection 𝓘(ℝ, E) G (u l))
    (hα : P.besselPotentialToDistribution s p α =
      ofSection 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂) φ)
    (hβ : ∀ l, A.besselPotentialToDistribution s p (β l) = ofSection 𝓘(ℝ, E) G (u l)) :
    A₂.besselPotentialToDistribution s p
        (P.besselPotentialMultilinearApplyOfFinrankLtL A A₂ hp hsp α β) =
      ofSection 𝓘(ℝ, E) G₂ fun y ↦ φ y fun l ↦ u l y :=
  (multilinearApplyOfCoframe_apply P A A₂ _ _ _
    (exists_coframe E G W).choose_spec.choose_spec.choose_spec hp hsp hφ hu hα hβ).2

variable {P A}

/-- The pointwise application of a locally integrable section `φ` of the bundle of multilinear maps
to locally integrable sections `u l`, whose distributional sections are `H^{s,p}` with `1 < p` and
`s p > n`, is locally integrable. -/
theorem locallyIntegrableSection_multilinear_of_finrank_lt_mul (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p)
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ W x) (W₂ x)} {u : ι → ∀ x, W x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂) φ)
    (hu : ∀ l, LocallyIntegrableSection 𝓘(ℝ, E) G (u l))
    (hφP : P.MemBesselPotential s p
      (ofSection 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂) φ))
    (huA : ∀ l, A.MemBesselPotential s p (ofSection 𝓘(ℝ, E) G (u l))) :
    LocallyIntegrableSection 𝓘(ℝ, E) G₂ fun y ↦ φ y fun l ↦ u l y := by
  obtain ⟨_, ⟨R⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := ℝ →L[ℝ] ℝ)
    (V := fun x ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  obtain ⟨_, ⟨A₂⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := G₂ →L[ℝ] ℝ)
    (V := fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x)
  obtain ⟨m, t, c, htc⟩ := exists_coframe E G W
  exact (multilinearApplyOfCoframe_apply P A A₂ R t c htc hp hsp hφ hu
    (P.besselPotentialToDistribution_ofMemBesselPotential hφP)
    fun l ↦ A.besselPotentialToDistribution_ofMemBesselPotential (huA l)).1

/-- **Multilinear products of `H^{s,p}` sections above the critical exponent.** On a compact
manifold of dimension `n`, let `1 < p < ∞` and `s p > n`. If the distributional sections of a
locally integrable section `φ` of the bundle of multilinear maps `W × ⋯ × W → W₂` and of locally
integrable sections `u l` of `W` are `H^{s,p}`, then so is that of `y ↦ φ y fun l ↦ u l y`. -/
theorem memBesselPotential_ofSection_multilinear_of_finrank_lt_mul (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p)
    {φ : ∀ x, ContinuousMultilinearMap ℝ (fun _ : ι ↦ W x) (W₂ x)} {u : ι → ∀ x, W x}
    (hφ : LocallyIntegrableSection 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂) φ)
    (hu : ∀ l, LocallyIntegrableSection 𝓘(ℝ, E) G (u l))
    (hφP : P.MemBesselPotential s p
      (ofSection 𝓘(ℝ, E) (ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂) φ))
    (huA : ∀ l, A.MemBesselPotential s p (ofSection 𝓘(ℝ, E) G (u l))) :
    A₂.MemBesselPotential s p (ofSection 𝓘(ℝ, E) G₂ fun y ↦ φ y fun l ↦ u l y) := by
  rw [← P.besselPotentialToDistribution_besselPotentialMultilinearApplyOfFinrankLtL A A₂ hp hsp
    hφ hu (P.besselPotentialToDistribution_ofMemBesselPotential hφP)
    fun l ↦ A.besselPotentialToDistribution_ofMemBesselPotential (huA l)]
  exact A₂.memBesselPotential_besselPotentialToDistribution _

/-! ### Smooth multilinear coefficients -/

variable (A)
  (Q : Cₛ^∞⟮𝓘(ℝ, E); ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂,
    fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ W x) (W₂ x)⟯)

/-- **Smooth fibrewise multilinear maps on `H^{s,p}` sections above the critical exponent.** On a
compact manifold of dimension `n`, let `1 < p < ∞` and let `s` be a real order with `s p > n`. A
smooth fibrewise multilinear map `Q : W × ⋯ × W → W₂`, with factors indexed by a finite type `ι`,
induces a continuous multilinear map `H^{s,p}(W) × ⋯ × H^{s,p}(W) → H^{s,p}(W₂)`. It is
characterized by its distributional sections
(`besselPotentialToDistribution_besselPotentialMultilinearOfFinrankLtL`): elements given by locally
integrable sections `u l` go to the element given by `y ↦ Q y fun l ↦ u l y`. -/
def besselPotentialMultilinearOfFinrankLtL (hp : 1 < p) (hsp : (finrank ℝ E : ℝ) < s * p) :
    ContinuousMultilinearMap ℝ (fun _ : ι ↦ A.besselPotentialSpace s p)
      (A₂.besselPotentialSpace s p) :=
  -- An auxiliary partition of the dual-density bundle of the bundle of multilinear maps.
  let P := (exists_squareChartPartition (I := 𝓘(ℝ, E))
    (F := ContinuousMultilinearMap ℝ (fun _ : ι ↦ G) G₂ →L[ℝ] ℝ)
    (V := fun x ↦ ContinuousMultilinearMap ℝ (fun _ : ι ↦ W x) (W₂ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, E) M x)).choose_spec.some
  P.besselPotentialMultilinearApplyOfFinrankLtL A A₂ hp hsp <| P.ofMemBesselPotential <|
    P.memBesselPotential_ofSection s (by exact_mod_cast hp) ENNReal.coe_ne_top Q

/-- The multilinear map `TauCeti.SquareChartPartition.besselPotentialMultilinearOfFinrankLtL`
induced by `Q` sends elements of `H^{s,p}(W)` whose distributional sections are those of locally
integrable sections `u l` to the element with the distributional section of
`y ↦ Q y fun l ↦ u l y`. -/
theorem besselPotentialToDistribution_besselPotentialMultilinearOfFinrankLtL (hp : 1 < p)
    (hsp : (finrank ℝ E : ℝ) < s * p) {β : ι → A.besselPotentialSpace s p} {u : ι → ∀ x, W x}
    (hu : ∀ l, LocallyIntegrableSection 𝓘(ℝ, E) G (u l))
    (hβ : ∀ l, A.besselPotentialToDistribution s p (β l) = ofSection 𝓘(ℝ, E) G (u l)) :
    A₂.besselPotentialToDistribution s p
        (A.besselPotentialMultilinearOfFinrankLtL A₂ Q hp hsp β) =
      ofSection 𝓘(ℝ, E) G₂ fun y ↦ Q y fun l ↦ u l y :=
  besselPotentialToDistribution_besselPotentialMultilinearApplyOfFinrankLtL _ A A₂ hp hsp
    (Q.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E)) hu
    (besselPotentialToDistribution_ofMemBesselPotential _ _) hβ

end TauCeti.SquareChartPartition
