/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ConstantRank
public import TauCeti.Geometry.Manifold.VectorBundle.ContinuousMultilinearMap.Symmetric
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Sequence
public import TauCeti.Geometry.Manifold.VectorBundle.Jet.Symbol

/-!
# Top-order jets are symmetric cotangent tensors

Let `V` be a vector bundle over a manifold `M`, over `ℝ` or `ℂ`, and `J_{k+1}V` its bundle of
`(k+1)`-jets. The kernel of the truncation `J_{k+1}V → J_kV` consists of the jets whose
derivatives of order at most `k` vanish, the jets of top order. This file identifies it with the
bundle `Sym^(k+1) T*M ⊗ V` of symmetric continuous multilinear maps
`TₓM × ⋯ × TₓM → Vₓ` (`ContinuousMultilinearMap.symmetric`), as smooth vector bundles. This is
the exact sequence

`0 → Sym^(k+1) T*M ⊗ V → J_{k+1}V → J_kV → 0`

with its first term an actual bundle of symmetric tensors, rather than the multilinear maps
modulo those of vanishing symmetrization through which `TauCeti.JetBundle.ofTop` describes it.
It is the bundle form of the identification of the top jet quotient `I_x ^ m / I_x ^ (m + 1)` of
functions with `Sym^m T*ₓM` (`TauCeti.smoothTopJetEquiv`), and the principal symbol of a
differential operator of order `k + 1` is its jet factor restricted to these jets
(`TauCeti.sectionPrincipalSymbol_apply_eq_jetFactorOfMemDifferentialOperators`).

* **In each fibre.** The inclusion `ofTop` of multilinear maps into jets only sees the
  symmetrization (`TauCeti.JetBundle.ofTop_symmetrize`) and is injective on symmetric maps
  (`TauCeti.JetBundle.ofTop_eq_zero_iff_of_mem_symmetric`); its range is the kernel of the
  truncation (`TauCeti.JetBundle.range_ofTop`). So it restricts to a linear equivalence between
  the symmetric maps and the top-order jets, whose inverse `TauCeti.JetBundle.topJetEquiv` takes
  the derivative of order `k + 1` in the chart and trivialization at the base point, read back in
  the fibre (`TauCeti.JetBundle.coe_topJetEquiv_apply`). On the jet of a product
  `f₁ ⋯ f_{k+1} t` of functions vanishing at `x` with a section, it gives the symmetrized tensor
  product of the differentials with `t(x)` (`TauCeti.JetBundle.coe_topJetEquiv_jet_prod_smul`).
* **As bundles.** For a smooth bundle with finite-dimensional fibres over a smooth manifold with
  finite-dimensional model, the top-order jets form a smooth subbundle of `J_{k+1}V`
  (`TauCeti.JetBundle.hasLocalContMDiffSubbundleFrames_ker_truncate`), and the symmetric maps a
  smooth subbundle of the bundle of multilinear maps
  (`TauCeti.hasLocalContMDiffSubbundleFrames_symmetric`). In the jet chart at `x₀` the top
  component of a top-order jet is the top component of its coordinates
  (`TauCeti.JetBundle.inCoordinates_topJetEquiv`), so `topJetEquiv` and its inverse are smooth
  maps of total spaces (`TauCeti.JetBundle.contMDiff_totalSpace_topJetEquiv`,
  `TauCeti.JetBundle.contMDiff_totalSpace_topJetEquiv_symm`): an isomorphism of smooth vector
  bundles.

## Main definitions

* `TauCeti.JetBundle.topJetEquiv`: the linear equivalence between the top-order `(k+1)`-jets at
  `x` and the symmetric multilinear maps `TₓM × ⋯ × TₓM → Vₓ`.

## Main results

* `TauCeti.JetBundle.coe_topJetEquiv_symm_apply`, `TauCeti.JetBundle.coe_topJetEquiv_ofTop`,
  `TauCeti.JetBundle.coe_topJetEquiv_apply`: the equivalence and its inverse.
* `TauCeti.JetBundle.hasLocalContMDiffSubbundleFrames_ker_truncate`: the top-order jets form a
  smooth subbundle.
* `TauCeti.JetBundle.contMDiff_totalSpace_topJetEquiv`,
  `TauCeti.JetBundle.contMDiff_totalSpace_topJetEquiv_symm`: the equivalence is smooth in both
  directions.
* `TauCeti.JetBundle.coe_topJetEquiv_jet_prod_smul`: the top component of the jet of a product of
  functions vanishing at a point with a section.

## References

* I. Kolář, P. W. Michor and J. Slovák, *Natural Operations in Differential Geometry*,
  §§12.2–12.5 and 12.16–12.17 (the exact sequence of jet bundles of a vector bundle).
-/

public section

noncomputable section

open Bundle Set Module
open scoped ContDiff Manifold

namespace TauCeti

namespace JetBundle

section Fibre

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V] {r k : ℕ}

omit [I.Boundaryless] in
/-- Symmetrizing a multilinear map on `TₓM` with values in `Vₓ` and reading it in the
trivialization of `V` at `x` is symmetrizing its reading, a multilinear map on the model space
`E` (which is `TₓM` by definition). -/
private theorem symmetrize_continuousLinearMapAt_comp (x : M)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin r ↦ TangentSpace I x) (V x)) :
    ContinuousMultilinearMap.symmetrize 𝕜 (Fin r) E F
        (((trivializationAt F V x).continuousLinearMapAt 𝕜 x).compContinuousMultilinearMap A) =
      ((trivializationAt F V x).continuousLinearMapAt 𝕜 x).compContinuousMultilinearMap
        (ContinuousMultilinearMap.symmetrize 𝕜 (Fin r) (TangentSpace I x) (V x) A) :=
  ContinuousMultilinearMap.symmetrize_compContinuousMultilinearMap _ A

/-- `ofTop A` only depends on the symmetrization of `A`. -/
@[simp]
theorem ofTop_symmetrize [IsManifold I r M] [ContMDiffVectorBundle r F V I] (x : M)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin r ↦ TangentSpace I x) (V x)) :
    ofTop I F V r x (ContinuousMultilinearMap.symmetrize 𝕜 (Fin r) _ _ A) = ofTop I F V r x A := by
  rw [ofTop_apply, ofTop_apply]
  -- After unfolding, `symmetrize A` is read as a multilinear map on `E`; `rw` cannot see through
  -- this, so the two steps are chained by `exact`.
  exact (congrArg (SymmetricJet.ofTop 𝕜 E F r)
    (symmetrize_continuousLinearMapAt_comp x A).symm).trans (SymmetricJet.ofTop_symmetrize _)

/-- On symmetric maps, `ofTop` is injective. -/
theorem ofTop_eq_zero_iff_of_mem_symmetric [IsManifold I r M] [ContMDiffVectorBundle r F V I]
    {x : M} {A : ContinuousMultilinearMap 𝕜 (fun _ : Fin r ↦ TangentSpace I x) (V x)}
    (hA : A ∈ ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin r)) :
    ofTop I F V r x A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  rw [ofTop_eq_zero_iff, symmetrize_continuousLinearMapAt_comp,
    ContinuousMultilinearMap.symmetrize_eq_self_iff.2 hA] at h
  -- `A` vanishes since its reading in the trivialization at `x` does.
  ext v
  have hv : (trivializationAt F V x).continuousLinearEquivAt 𝕜 x
      (mem_baseSet_trivializationAt F V x) (A v) = 0 := by
    rw [Trivialization.coe_continuousLinearEquivAt_eq]
    exact congrArg (fun B : ContinuousMultilinearMap 𝕜 (fun _ : Fin r ↦ E) F ↦ B v) h
  exact (map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)).1 hv

variable [IsManifold I (k + 1 : ℕ) M] [ContMDiffVectorBundle (k + 1 : ℕ) F V I]
  [IsManifold I k M] [ContMDiffVectorBundle k F V I]

variable (I F V k) in
/-- The inclusion of the symmetric multilinear maps into the kernel of the truncation, through
`ofTop`. -/
private def symmetricToKerTruncate (x : M) :
    ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1)) →ₗ[𝕜]
      (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker :=
  LinearMap.codRestrict _ ((ofTop I F V (k + 1) x).comp
    (ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1))).subtype)
    fun A ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
        ContinuousLinearMap.coe_coe]
      exact truncate_ofTop (Nat.lt_add_one k) x A.val

private theorem coe_symmetricToKerTruncate_apply (x : M)
    (A : ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1))) :
    (symmetricToKerTruncate I F V k x A : JetBundle I F V (k + 1) x) = ofTop I F V (k + 1) x A := by
  rw [symmetricToKerTruncate, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    Submodule.subtype_apply]

private theorem symmetricToKerTruncate_bijective (x : M) :
    Function.Bijective (symmetricToKerTruncate I F V k x) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun A hA ↦ ?_, fun j ↦ ?_⟩
  · have hA' : ofTop I F V (k + 1) x A = 0 := by
      rw [← coe_symmetricToKerTruncate_apply, hA, Submodule.coe_zero]
    exact Subtype.ext ((ofTop_eq_zero_iff_of_mem_symmetric A.property).1 hA')
  · obtain ⟨B, hB⟩ := (range_ofTop (I := I) (F := F) (V := V) x).ge j.property
    refine ⟨⟨_, ContinuousMultilinearMap.symmetrize_mem_symmetric B⟩, Subtype.ext ?_⟩
    rw [coe_symmetricToKerTruncate_apply]
    exact (ofTop_symmetrize x B).trans hB

variable (I F V k) in
/-- **Top-order jets are symmetric cotangent tensors.** The kernel of the truncation
`(J_{k+1}V)ₓ → (J_kV)ₓ`, the `(k+1)`-jets at `x` whose components of order at most `k` vanish, is
linearly equivalent to the space `Sym^(k+1) T*ₓM ⊗ Vₓ` of symmetric continuous multilinear maps
`TₓM × ⋯ × TₓM → Vₓ` in `k + 1` variables. The inverse is the inclusion `ofTop`
(`TauCeti.JetBundle.coe_topJetEquiv_symm_apply`), and a jet goes to its top-order derivative,
read back in the fibre (`TauCeti.JetBundle.coe_topJetEquiv_apply`). -/
def topJetEquiv (x : M) :
    (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker ≃ₗ[𝕜]
      ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1)) :=
  (LinearEquiv.ofBijective _ (symmetricToKerTruncate_bijective x)).symm

/-- The inverse of `TauCeti.JetBundle.topJetEquiv` is the inclusion `ofTop`. -/
@[simp]
theorem coe_topJetEquiv_symm_apply (x : M)
    (A : ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1))) :
    ((topJetEquiv I F V k x).symm A : JetBundle I F V (k + 1) x) = ofTop I F V (k + 1) x A := by
  rw [topJetEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    coe_symmetricToKerTruncate_apply]

/-- `ofTop` sends the top component of a top-order jet back to the jet. -/
@[simp]
theorem ofTop_topJetEquiv (x : M)
    (j : (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker) :
    ofTop I F V (k + 1) x (topJetEquiv I F V k x j) = j := by
  rw [← coe_topJetEquiv_symm_apply, LinearEquiv.symm_apply_apply]

/-- The top component of `ofTop A` is the symmetrization of `A`. -/
@[simp]
theorem coe_topJetEquiv_ofTop (x : M)
    (A : ContinuousMultilinearMap 𝕜 (fun _ : Fin (k + 1) ↦ TangentSpace I x) (V x)) :
    (topJetEquiv I F V k x ⟨ofTop I F V (k + 1) x A, truncate_ofTop (Nat.lt_succ_self k) x A⟩ :
        ContinuousMultilinearMap 𝕜 (fun _ : Fin (k + 1) ↦ TangentSpace I x) (V x)) =
      ContinuousMultilinearMap.symmetrize 𝕜 (Fin (k + 1)) _ _ A := by
  have h : (⟨ofTop I F V (k + 1) x A, truncate_ofTop (Nat.lt_succ_self k) x A⟩ :
      (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker) =
      (topJetEquiv I F V k x).symm
        ⟨_, ContinuousMultilinearMap.symmetrize_mem_symmetric A⟩ :=
    Subtype.ext ((coe_topJetEquiv_symm_apply x _).trans (ofTop_symmetrize x A)).symm
  rw [h, LinearEquiv.apply_symm_apply]

/-- The top component of a top-order jet `j` at `x` is its derivative of order `k + 1` in the chart
and trivialization at `x`, read back in the fibre `Vₓ`. -/
theorem coe_topJetEquiv_apply (x : M)
    (j : (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker) :
    (topJetEquiv I F V k x j : ContinuousMultilinearMap 𝕜 (fun _ : Fin (k + 1) ↦ TangentSpace I x)
        (V x)) =
      ((trivializationAt F V x).symmL 𝕜 x).compContinuousMultilinearMap
        (SymmetricJet.toJets 𝕜 E F (k + 1) (j : JetBundle I F V (k + 1) x) (Fin.last (k + 1))) := by
  set A := topJetEquiv I F V k x j
  conv_rhs => rw [← ofTop_topJetEquiv x j]
  rw [toJets_ofTop_last, symmetrize_continuousLinearMapAt_comp,
    ContinuousMultilinearMap.symmetrize_eq_self_iff.2 A.property]
  ext v
  exact ((trivializationAt F V x).symmL_continuousLinearMapAt
    (mem_baseSet_trivializationAt F V x) _).symm

/-- In the jet chart at `x₀`, the top component of a top-order jet over a point `y` of the jet
chart domain, read in the trivializations of `TM` and `V` at `x₀`, is the top component of the
jet. -/
theorem inCoordinates_topJetEquiv [IsManifold I 1 M] {x₀ y : M}
    (hy : y ∈ FirstJetBundle.baseSet (H := H) F V x₀)
    (j : (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) y).ker) :
    ContinuousMultilinearMap.inCoordinates E F x₀ y x₀ y
        (topJetEquiv I F V k y j :
          ContinuousMultilinearMap 𝕜 (fun _ : Fin (k + 1) ↦ TangentSpace I y) (V y)) =
      SymmetricJet.toJets 𝕜 E F (k + 1)
        (trivializationAt (SymmetricJet 𝕜 E F (k + 1)) (JetBundle I F V (k + 1)) x₀
          ⟨y, j⟩).2 (Fin.last (k + 1)) := by
  conv_rhs => rw [← ofTop_topJetEquiv y j]
  rw [trivializationAt_ofTop hy, SymmetricJet.toJets_ofTop_last,
    ← ContinuousMultilinearMap.inCoordinates_symmetrize,
    ContinuousMultilinearMap.symmetrize_eq_self_iff.2 (topJetEquiv I F V k y j).property]

end Fibre

section Smooth

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [ContMDiffVectorBundle ∞ F V I] {k : ℕ}

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] in
variable (I F V k) in
/-- **The top-order jets form a smooth subbundle.** The kernels of the truncation
`J_{k+1}V → J_kV` have smooth local frames, so they form a smooth subbundle of `J_{k+1}V`
(`TauCeti.HasLocalContMDiffSubbundleFrames.contMDiffVectorBundle`). -/
theorem hasLocalContMDiffSubbundleFrames_ker_truncate :
    HasLocalContMDiffSubbundleFrames I ∞ (SymmetricJet 𝕜 E F (k + 1))
      (Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)))
      fun x ↦ (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker :=
  hasLocalContMDiffSubbundleFrames_ker_of_surjective (contMDiff_truncate _)
    (truncate_surjective _)

/-- **The top component of top-order jets is smooth**: with the smooth subbundle structure of the
top-order jets (`TauCeti.JetBundle.hasLocalContMDiffSubbundleFrames_ker_truncate`) and of the
symmetric multilinear maps on `TM` with values in `V`
(`TauCeti.hasLocalContMDiffSubbundleFrames_symmetric`), the identification
`TauCeti.JetBundle.topJetEquiv` is a smooth map of total spaces. -/
theorem contMDiff_totalSpace_topJetEquiv :
    letI := subbundleTopology (SymmetricJet 𝕜 E F (k + 1))
      (F' := Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜)
      fun x ↦ (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker
    letI := (hasLocalContMDiffSubbundleFrames_ker_truncate I F V k).fiberBundle
    letI := subbundleTopology (E [×(k + 1)]→L[𝕜] F)
      (F' := Fin (finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 E F (Fin (k + 1)))) → 𝕜)
      fun x ↦ ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1))
    letI := (hasLocalContMDiffSubbundleFrames_symmetric (IB := I) (n := ∞) (F₁ := E)
      (E₁ := TangentSpace I) (F₂ := F) (E₂ := V) (ι := Fin (k + 1))).fiberBundle
    ContMDiff
      (I.prod 𝓘(𝕜,
        Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜))
      (I.prod 𝓘(𝕜, Fin (finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 E F (Fin (k + 1)))) → 𝕜))
      ∞ (fun p : TotalSpace
          (Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜)
          (fun x ↦ (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker) ↦
        (⟨p.proj, topJetEquiv I F V k p.proj p.snd⟩ : TotalSpace
          (Fin (finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 E F (Fin (k + 1)))) → 𝕜)
          fun x ↦
            ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1)))) := by
  have hK := hasLocalContMDiffSubbundleFrames_ker_truncate I F V k
  have hS := hasLocalContMDiffSubbundleFrames_symmetric (IB := I) (n := ∞) (F₁ := E)
    (E₁ := TangentSpace I) (F₂ := F) (E₂ := V) (ι := Fin (k + 1))
  let := subbundleTopology (SymmetricJet 𝕜 E F (k + 1))
    (F' := Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜)
    fun x ↦ (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker
  let := hK.fiberBundle
  -- Read in the ambient bundle of multilinear maps, the top component is, in the chart at the
  -- base point, the top component of the jet coordinates, which depend smoothly on the jet.
  have hamb : ContMDiff
      (I.prod 𝓘(𝕜,
        Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜))
      (I.prod 𝓘(𝕜, E [×(k + 1)]→L[𝕜] F)) ∞
      (fun p : TotalSpace
          (Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜)
          (fun x ↦ (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker) ↦
        TotalSpace.mk' (E [×(k + 1)]→L[𝕜] F)
          (E := fun x ↦ ContinuousMultilinearMap 𝕜 (fun _ : Fin (k + 1) ↦ TangentSpace I x) (V x))
          p.proj (topJetEquiv I F V k p.proj p.snd)) := by
    intro p₀
    obtain ⟨hproj, hcoord⟩ := contMDiffAt_totalSpace_iff.1 (hK.contMDiff_totalSpace_inclusion p₀)
    refine contMDiffAt_totalSpace_iff.2 ⟨hproj, ?_⟩
    let L : SymmetricJet 𝕜 E F (k + 1) →L[𝕜] E [×(k + 1)]→L[𝕜] F :=
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun i : Fin (k + 2) ↦ E [×i.val]→L[𝕜] F)
        (Fin.last (k + 1))).comp (SymmetricJet.toJets 𝕜 E F (k + 1))
    refine (L.contMDiff.contMDiffAt.comp p₀ hcoord).congr_of_eventuallyEq ?_
    filter_upwards [FirstJetBundle.eventually_proj_mem_baseSet (H := H) F V p₀] with p hp
    exact inCoordinates_topJetEquiv hp p.snd
  exact hS.contMDiff_totalSpace_mk le_rfl hamb fun p ↦ (topJetEquiv I F V k p.proj p.snd).property

/-- **The inclusion of the symmetric tensors as top-order jets is smooth**: with the smooth
subbundle structures of `TauCeti.JetBundle.contMDiff_totalSpace_topJetEquiv`, the inverse of
`TauCeti.JetBundle.topJetEquiv`, given by `ofTop`, is a smooth map of total spaces. Together these
make `TauCeti.JetBundle.topJetEquiv` an isomorphism of smooth vector bundles between the top-order
jets and `Sym^(k+1) T*M ⊗ V`. -/
theorem contMDiff_totalSpace_topJetEquiv_symm :
    letI := subbundleTopology (SymmetricJet 𝕜 E F (k + 1))
      (F' := Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜)
      fun x ↦ (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker
    letI := (hasLocalContMDiffSubbundleFrames_ker_truncate I F V k).fiberBundle
    letI := subbundleTopology (E [×(k + 1)]→L[𝕜] F)
      (F' := Fin (finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 E F (Fin (k + 1)))) → 𝕜)
      fun x ↦ ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1))
    letI := (hasLocalContMDiffSubbundleFrames_symmetric (IB := I) (n := ∞) (F₁ := E)
      (E₁ := TangentSpace I) (F₂ := F) (E₂ := V) (ι := Fin (k + 1))).fiberBundle
    ContMDiff
      (I.prod 𝓘(𝕜, Fin (finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 E F (Fin (k + 1)))) → 𝕜))
      (I.prod 𝓘(𝕜,
        Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜))
      ∞ (fun p : TotalSpace
          (Fin (finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 E F (Fin (k + 1)))) → 𝕜)
          (fun x ↦ ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1))) ↦
        (⟨p.proj, (topJetEquiv I F V k p.proj).symm p.snd⟩ : TotalSpace
          (Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜)
          fun x ↦ (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker)) := by
  have hK := hasLocalContMDiffSubbundleFrames_ker_truncate I F V k
  have hS := hasLocalContMDiffSubbundleFrames_symmetric (IB := I) (n := ∞) (F₁ := E)
    (E₁ := TangentSpace I) (F₂ := F) (E₂ := V) (ι := Fin (k + 1))
  let := subbundleTopology (E [×(k + 1)]→L[𝕜] F)
    (F' := Fin (finrank 𝕜 (ContinuousMultilinearMap.symmetric 𝕜 E F (Fin (k + 1)))) → 𝕜)
    fun x ↦ ContinuousMultilinearMap.symmetric 𝕜 (TangentSpace I x) (V x) (Fin (k + 1))
  let := hS.fiberBundle
  let := subbundleTopology (SymmetricJet 𝕜 E F (k + 1))
    (F' := Fin (finrank 𝕜 (SymmetricJet 𝕜 E F (k + 1)) - finrank 𝕜 (SymmetricJet 𝕜 E F k)) → 𝕜)
    fun x ↦ (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker
  let := hK.fiberBundle
  -- Read in the ambient jet bundle, the map is `ofTop` on the inclusion of the symmetric maps.
  have hamb := (contMDiff_totalSpace_ofTop (I := I) (F := F) (V := V) (r := k + 1)
    (n := ∞)).comp hS.contMDiff_totalSpace_inclusion
  refine (hK.contMDiff_totalSpace_mk le_rfl hamb fun p ↦
    truncate_ofTop (Nat.lt_succ_self k) p.proj p.snd.val).congr fun p ↦ ?_
  exact congrArg (TotalSpace.mk _) (Subtype.ext (coe_topJetEquiv_symm_apply p.proj p.snd).symm)

end Smooth

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] {k : ℕ}

/-- **The top component of the jet of a product of functions vanishing at a point.** If
`f₁, …, f_{k+1}` are smooth functions vanishing at `x` and `t` is a smooth section, the
`(k+1)`-jet of `f₁ ⋯ f_{k+1} t` at `x` is a top-order jet, and its top component is the symmetric
tensor `(k+1)! • Sym(dₓf₁ ⊗ ⋯ ⊗ dₓf_{k+1}) ⊗ t(x)`, the sum over all permutations `σ` of the
multilinear maps `(v₁, …, v_{k+1}) ↦ dₓf_{σ 1}(v₁) ⋯ dₓf_{σ (k+1)}(v_{k+1}) t(x)`. -/
theorem coe_topJetEquiv_jet_prod_smul {x : M} (f : Fin (k + 1) → C^∞⟮I, M; ℝ⟯)
    (hf : ∀ i, f i x = 0) (t : Cₛ^∞⟮I; F, V⟯)
    (h : jet I F (k + 1) (fun y ↦ (∏ i, f i y) • t y) x ∈
      (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker) :
    (topJetEquiv I F V k x ⟨_, h⟩ :
        ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ TangentSpace I x) (V x)) =
      (k + 1).factorial • ContinuousMultilinearMap.symmetrize ℝ (Fin (k + 1)) _ _
        ((ContinuousMultilinearMap.mkPiRing ℝ (Fin (k + 1)) (t x)).compContinuousLinearMap
          fun i ↦ mvfderiv I (f i) x) := by
  have hj : (⟨_, h⟩ : (truncate (I := I) (F := F) (V := V) (Nat.le_add_right k 1) x).ker) =
      ⟨_, truncate_ofTop (Nat.lt_succ_self k) x ((k + 1).factorial •
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin (k + 1)) (t x)).compContinuousLinearMap
          fun i ↦ mvfderiv I (f i) x)⟩ :=
    Subtype.ext (jet_prod_smul f hf t)
  rw [hj, coe_topJetEquiv_ofTop, map_nsmul]

end Real

end JetBundle

end TauCeti
