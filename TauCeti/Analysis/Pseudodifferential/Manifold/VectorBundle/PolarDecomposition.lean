/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rpow
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
import TauCeti.Analysis.InnerProductSpace.Positive.Similarity
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Gram

/-!
# The polar decomposition of elliptic principal symbols between Hermitian bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres. The principal symbol of a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` is a smooth positively homogeneous `Hom(E, F)`-valued symbol `s` of
degree `m` on the cotangent bundle (`TauCeti.sectionHomogeneousCotangentSymbols`). This file
develops the operations on such symbols needed to normalize an elliptic operator, in the bundle
setting of `TauCeti.HomogeneousSymbol.polarFactor` on `ℝⁿ`.

**Adjoints.** When the fibres of `E` and `F` carry Hermitian inner products depending smoothly on
the base point, the fibrewise adjoints `s(x, ξ)† : F_x → E_x` (`TauCeti.sectionSymbolAdjoint`)
reverse fibrewise composites and conjugate scalar factors
(`TauCeti.sectionSymbolAdjoint_comp`, `TauCeti.sectionSymbolAdjoint_smul`), and form a smooth
homogeneous `Hom(F, E)`-valued symbol of degree `m`
(`TauCeti.sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols`). Here the frames are not
orthonormal, so the matrix of `s(x, ξ)†` is not the adjoint of the matrix `B` of `s(x, ξ)`: it is
`K_E⁻¹ B† K_F` for the Gram operators `K_E`, `K_F` of the frames, which depend smoothly on `x`.

**The polar factor.** If `s` is injective at every nonzero covector, the Gram symbol `s† s` is
positive and injective there (`TauCeti.isPositive_and_injective_sectionSymbolAdjoint_comp`), so
its real powers (`TauCeti.sectionSymbolRpow`) are smooth homogeneous symbols
(`TauCeti.sectionSymbolRpow_adjoint_comp_self_mem_sectionHomogeneousCotangentSymbols`), the
composite `s' s` of smooth homogeneous symbols being one
(`TauCeti.comp_mem_sectionHomogeneousCotangentSymbols`). Then

`U(x, ξ) = s(x, ξ) (s(x, ξ)† s(x, ξ)) ^ (-1/2)`

(`TauCeti.sectionSymbolPolarFactor`) is a smooth homogeneous symbol of degree `0`
(`TauCeti.sectionSymbolPolarFactor_mem_sectionHomogeneousCotangentSymbols`). At nonzero covectors
it is the canonical polar factor `LinearMap.polarFactor` of `s(x, ξ)`
(`TauCeti.sectionSymbolPolarFactor_eq_polarFactor`), so that `s = U (s† s) ^ (1/2)`
(`TauCeti.sectionSymbolPolarFactor_comp_sectionSymbolRpow`), `U† U = 1`
(`TauCeti.sectionSymbolAdjoint_comp_sectionSymbolPolarFactor`), and `U U† = 1` when `s` is
bijective there (`TauCeti.sectionSymbolPolarFactor_comp_sectionSymbolAdjoint`).

**Normalization.** For a smooth positively homogeneous scalar symbol `a` of degree `m'`, such as
`|ξ|_g ^ m'` for a Riemannian metric `g`, the normalized symbol `n = a U` is a smooth homogeneous
symbol of degree `m'` with `n† n = |a| ^ 2` and, for bijective `s`, `n n† = |a| ^ 2` at nonzero
covectors (`TauCeti.sectionSymbolAdjoint_smul_sectionSymbolPolarFactor_comp`,
`TauCeti.smul_sectionSymbolPolarFactor_comp_sectionSymbolAdjoint`). For `a = |ξ|_g` this is the
symbol `σ_P (σ_P† σ_P) ^ (-1/2) |ξ|` of an elliptic operator `P` normalized to order `1`, with
`n† n = n n† = |ξ|²`, the form in which Atiyah and Singer take the two factors of an external
product. When `a` is positive at nonzero covectors and has the degree `m` of `s`, the straight line
`(1 - r) s + r a U = U ((1 - r) (s† s) ^ (1/2) + r a)`, `0 ≤ r ≤ 1`, consists of symbols which are
bijective at every nonzero covector when `s` is
(`TauCeti.bijective_lineMap_smul_sectionSymbolPolarFactor`), since the second factor is a
positive scalar plus a positive operator (`LinearMap.bijective_lineMap_smul_polarFactor`).

## Main definitions

* `TauCeti.sectionSymbolAdjoint V W s`: the fibrewise adjoint `s(x, ξ)†`.
* `TauCeti.sectionSymbolPolarFactor V W s`: the polar factor `s (s† s) ^ (-1/2)`.

## Main results

* `TauCeti.sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols`: adjoints of smooth
  homogeneous symbols.
* `TauCeti.sectionSymbolRpow_adjoint_comp_self_mem_sectionHomogeneousCotangentSymbols`: the real
  powers of the Gram symbol `s† s` are smooth homogeneous symbols.
* `TauCeti.sectionSymbolPolarFactor_mem_sectionHomogeneousCotangentSymbols`: the polar factor is a
  smooth homogeneous symbol of degree `0`.
* `TauCeti.sectionSymbolPolarFactor_eq_polarFactor`: it is the canonical polar factor.
* `TauCeti.bijective_lineMap_smul_sectionSymbolPolarFactor`: the straight line from `s` to its
  normalization `a U` consists of elliptic symbols.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the normalization of the factors of an external product).
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Theorem 7.3.1 (the polar decomposition).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ComplexOrder ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m m' : ℝ}

/-! ### Adjoints of smooth homogeneous symbols -/

section Adjoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E x →ₗ[ℂ] F x}

variable (V W s) in
/-- The **fibrewise adjoint** of a `Hom(E, F)`-valued symbol `s` between bundles with Hermitian
fibres: at a covector `ξ ∈ T*ₓM`, the adjoint `s(x, ξ)† : F_x → E_x` of `s(x, ξ)` for the inner
products of the finite-dimensional fibres. -/
def sectionSymbolAdjoint (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    F x →ₗ[ℂ] E x :=
  haveI := VectorBundle.finiteDimensional ℂ V E x
  haveI := VectorBundle.finiteDimensional ℂ W F x
  LinearMap.adjoint (s x ξ)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The fibrewise adjoint is the adjoint of the fibres. -/
theorem sectionSymbolAdjoint_eq (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)] :
    sectionSymbolAdjoint V W s x ξ = LinearMap.adjoint (s x ξ) :=
  (rfl)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Taking fibrewise adjoints is involutive. -/
@[simp]
theorem sectionSymbolAdjoint_sectionSymbolAdjoint :
    sectionSymbolAdjoint W V (sectionSymbolAdjoint V W s) = s := by
  ext1 x; ext1 ξ
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq, LinearMap.adjoint_adjoint]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The fibrewise adjoint of a fibrewise composite is the reversed composite of the adjoints:
`(s' s)† = s† s'†`. It is not a `simp` lemma, since the model fibre `W` of the intermediate bundle
does not appear on the left. -/
theorem sectionSymbolAdjoint_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] {G : M → Type*} [TopologicalSpace (TotalSpace U G)]
    [∀ x, NormedAddCommGroup (G x)] [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle U G]
    [VectorBundle ℂ U G]
    (s' : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → F x →ₗ[ℂ] G x) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionSymbolAdjoint V U (fun x ξ ↦ s' x ξ ∘ₗ s x ξ) x ξ =
      sectionSymbolAdjoint V W s x ξ ∘ₗ sectionSymbolAdjoint W U s' x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  have := VectorBundle.finiteDimensional ℂ U G x
  rw [sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq,
    LinearMap.adjoint_comp]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The fibrewise adjoint of a scalar multiple `a s` of a symbol by a scalar function `a` is
`conj a s†`. -/
@[simp]
theorem sectionSymbolAdjoint_smul
    (a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionSymbolAdjoint V W (fun x ξ ↦ a x ξ • s x ξ) x ξ =
      starRingEnd ℂ (a x ξ) • sectionSymbolAdjoint V W s x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq, map_smulₛₗ]

section Smooth

variable [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **The matrix of the adjoint in a pair of frames.** At a point `x` of the base sets of
trivializations `t'` of `E` and `t` of `F`, let `K_E`, `K_F` be the Gram operators of the frames
`L_E ∘ t'ₓ` and `L_F ∘ tₓ`, with `K_E` invertible, and `A` the matrix `tₓ ∘ s(x, ξ) ∘ t'ₓ⁻¹` of
`s(x, ξ)`. Then `s(x, ξ)†` reads `L_E⁻¹ K_E⁻¹ (L_F A L_E⁻¹)† K_F L_F` in these frames. -/
private theorem continuousLinearMapAt_sectionSymbolAdjoint_apply {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} [FiniteDimensional ℂ (E x)]
    [FiniteDimensional ℂ (F x)] {t : Trivialization W (π W F)} [MemTrivializationAtlas t]
    {t' : Trivialization V (π V E)} [MemTrivializationAtlas t'] (hx' : x ∈ t'.baseSet)
    (hx : x ∈ t.baseSet) {r r' : ℕ} (LE : V ≃L[ℂ] EuclideanSpace ℂ (Fin r))
    (LF : W ≃L[ℂ] EuclideanSpace ℂ (Fin r'))
    {KE : EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)}
    {KF : EuclideanSpace ℂ (Fin r') →L[ℂ] EuclideanSpace ℂ (Fin r')}
    (hKE : ∀ a b, inner ℂ a (KE b) = inner ℂ (t'.symm x (LE.symm a)) (t'.symm x (LE.symm b)))
    (hKF : ∀ a b, inner ℂ a (KF b) = inner ℂ (t.symm x (LF.symm a)) (t.symm x (LF.symm b)))
    (hKEinv : KE.IsInvertible) {A : V →L[ℂ] W}
    (hA : ∀ v, A v = t.continuousLinearMapAt ℂ x (s x ξ (t'.symm x v))) (w : W) :
    t'.continuousLinearMapAt ℂ x (sectionSymbolAdjoint V W s x ξ (t.symm x w)) =
      LE.symm (KE.inverse (ContinuousLinearMap.adjoint ((LE.arrowCongr LF) A) (KF (LF w)))) := by
  have hstE : ∀ y : E x, t'.symm x (t'.continuousLinearMapAt ℂ x y) = y := fun y ↦ by
    simp [hx']
  have hstF : ∀ y : F x, t.symm x (t.continuousLinearMapAt ℂ x y) = y := fun y ↦ by
    simp [hx]
  -- `K_E (L_E (t'ₓ (s† (tₓ⁻¹ w)))) = B† (K_F (L_F w))`, tested against every `a`.
  rw [ContinuousLinearEquiv.eq_symm_apply, eq_comm, hKEinv.inverse_apply_eq]
  refine ext_inner_left ℂ fun a ↦ ?_
  rw [hKE, ContinuousLinearEquiv.symm_apply_apply, hstE, sectionSymbolAdjoint_eq,
    LinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, hKF,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.arrowCongr_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply, hA, hstF]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The adjoint read in a pair of frames.** In a chart `e` of the maximal atlas, let `φ` be a
smooth function supported in the common base set of trivializations `t'` of `E` and `t` of `F`,
equal to `1` on a set `U`. Over the points of `e.target × {η ≠ 0}` lying over `U`, the reading
`tₓ' (s(x, ξ)† (tₓ⁻¹ w))` of the adjoint is a smooth function of `(y, η)`, with `x = e⁻¹ y` and
`ξ = ⟪η, ·⟫ ∘ de_x`.

In the frames `L_E ∘ t'ₓ` and `L_F ∘ tₓ` the matrix of `s(x, ξ)†` is `K_E⁻¹ B† K_F`, for the matrix
`B` of `s(x, ξ)` and the Gram operators `K_E`, `K_F` of the frames, all smooth: the frames are not
orthonormal, so `B†` alone is not the matrix of the adjoint. -/
private theorem exists_contDiffOn_sectionSymbolAdjoint_reading
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
    (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
    {φ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hφ : tsupport φ ⊆ t'.baseSet ∩ t.baseSet)
    {U : Set M} (hU : ∀ x ∈ U, φ x = 1) (w : W) :
    ∃ f : CoordinateSpace n × CoordinateSpace n → V,
      ContDiffOn ℝ ∞ f ((e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}) ∧
      ∀ q ∈ (e.target ∩ e.symm ⁻¹' U) ×ˢ {η | η ≠ 0}, f q =
        t'.continuousLinearMapAt ℂ (e.symm q.1) (sectionSymbolAdjoint V W s (e.symm q.1)
          ((innerSL ℝ q.2).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1)))
          (t.symm (e.symm q.1) w)) := by
  set O := (e.target ∩ e.symm ⁻¹' U) ×ˢ {η : CoordinateSpace n | η ≠ 0}
  have hfin : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦ VectorBundle.finiteDimensional ℂ V E x
  have hfin' : ∀ x, FiniteDimensional ℂ (F x) := fun x ↦ VectorBundle.finiteDimensional ℂ W F x
  have hUb : U ⊆ t'.baseSet ∩ t.baseSet := fun x hx ↦ hφ (subset_tsupport _ (by simp [hU x hx]))
  obtain ⟨A, hA, hAs⟩ := exists_contDiffOn_frameMatrix hs he hφ
  set LE : V ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    (finBasis ℂ V).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (finrank ℂ V)) ℂ).symm
  set LF : W ≃L[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ W)) :=
    (finBasis ℂ W).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (finrank ℂ W)) ℂ).symm
  obtain ⟨KE, hKE, hKEs⟩ := t'.exists_contMDiffOn_gram hE LE
  obtain ⟨KF, hKF, hKFs⟩ := t.exists_contMDiffOn_gram hF LF
  -- The Gram operators are smooth on `O`, and `K_E` is the Gram operator `(T⁻¹)† T⁻¹` of the frame
  -- `T = L_E ∘ t'ₓ`, hence invertible.
  have hK : ∀ {r : ℕ} {B : Set M} {K : M → EuclideanSpace ℂ (Fin r) →L[ℂ]
      EuclideanSpace ℂ (Fin r)}, ContMDiffOn 𝓘(ℝ, CoordinateSpace n)
        𝓘(ℝ, EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r)) ∞ K B →
      U ⊆ B → ContDiffOn ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
        K (e.symm q.1)) O := fun hK hU ↦
    (contMDiffOn_iff_contDiffOn.1 (hK.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono
      inter_subset_left) fun y hy ↦ hU hy.2)).comp contDiffOn_fst fun q hq ↦ hq.1
  have hKEinv : ∀ q ∈ O, (KE (e.symm q.1)).IsInvertible := fun q hq ↦ by
    set T := (t'.continuousLinearEquivAt ℂ _ (hUb hq.1.2).1).trans LE
    have hK' : KE (e.symm q.1) = T.symm.gram := by
      ext1 b
      refine ext_inner_left ℂ fun a ↦ ?_
      rw [hKEs _ (hUb hq.1.2).1, T.symm.inner_gram_apply]
      simp [T]
    rw [hK', ContinuousLinearMap.isInvertible_iff_isUnit]
    exact T.symm.isStrictlyPositive_gram.isUnit
  have hB : ContDiffOn ℝ ∞ (fun q ↦ ContinuousLinearMap.adjoint ((LE.arrowCongr LF) (A q))) O :=
    (ContinuousLinearMap.adjointRealCLM.contDiff.comp_contDiffOn
      (((LE.arrowCongr LF).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn
        (hA.mono (prod_mono inter_subset_left subset_rfl)))).congr fun q _ ↦ by simp
  refine ⟨fun q ↦ LE.symm ((KE (e.symm q.1)).inverse
      (ContinuousLinearMap.adjoint ((LE.arrowCongr LF) (A q)) (KF (e.symm q.1) (LF w)))),
    (((LE.symm : _ →L[ℂ] V).restrictScalars ℝ).contDiff.comp_contDiffOn
      (((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).contDiff.comp_contDiffOn
        ((hK hKE fun x hx ↦ (hUb hx).1).clm_inverse hKEinv)).clm_apply
        (((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).contDiff.comp_contDiffOn hB).clm_apply
          (((ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).contDiff.comp_contDiffOn
            (hK hKF fun x hx ↦ (hUb hx).2)).clm_apply (contDiffOn_const (c := LF w)))))).congr
      fun q _ ↦ by simp, fun q hq ↦ ?_⟩
  exact (continuousLinearMapAt_sectionSymbolAdjoint_apply (hUb hq.1.2).1 (hUb hq.1.2).2 LE LF
    (hKEs _ (hUb hq.1.2).1) (hKFs _ (hUb hq.1.2).2) (hKEinv q hq) (hAs q (hU _ hq.1.2)) w).symm

/-- **Smoothness of the readings of the adjoint at a point of the support.** In a chart `e` of
the maximal atlas, let `g` be a smooth function supported in the common base set of
trivializations `t'` of `E` and `t` of `F`. The reading
`(y, η) ↦ g(x) ℓ(t'ₓ (s(x, ξ)† (tₓ⁻¹ w)))` is smooth near every point of `e.target × {η ≠ 0}` over
the support of `g`, by `exists_contDiffOn_sectionSymbolAdjoint_reading` for a cutoff equal to `1`
near that point. -/
private theorem contDiffWithinAt_sectionSymbolAdjoint_reading
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : Trivialization W (π W F)} [MemTrivializationAtlas t]
    {t' : Trivialization V (π V E)} [MemTrivializationAtlas t']
    {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ g)
    (hgt : tsupport g ⊆ t'.baseSet ∩ t.baseSet) (w : W) (ℓ : V →L[ℂ] ℂ)
    {p : CoordinateSpace n × CoordinateSpace n} (hp : p ∈ e.target ×ˢ {η | η ≠ 0})
    (hpg : e.symm p.1 ∈ tsupport g) :
    ContDiffWithinAt ℝ ∞ (fun q : CoordinateSpace n × CoordinateSpace n ↦
      (g (e.symm q.1) : ℂ) * ℓ (t'.continuousLinearMapAt ℂ (e.symm q.1)
        (sectionSymbolAdjoint V W s (e.symm q.1) ((innerSL ℝ q.2).comp
          (mvfderiv 𝓘(ℝ, CoordinateSpace n) e (e.symm q.1))) (t.symm (e.symm q.1) w))))
      (e.target ×ˢ {η | η ≠ 0}) p := by
  -- A cutoff `φ` equal to `1` on an open neighbourhood `U` of `e⁻¹ p.1`, supported in the base
  -- sets of `t'` and `t`.
  obtain ⟨φ, hφU, hφ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    ((t'.open_baseSet.inter t.open_baseSet).mem_nhds (hgt hpg))
  obtain ⟨U, hU1, hUo, hpU⟩ := eventually_nhds_iff.1 hφ1
  obtain ⟨f, hf, hfs⟩ := exists_contDiffOn_sectionSymbolAdjoint_reading hs hE hF he t t' hφU hU1 w
  set O := (e.target ∩ e.symm ⁻¹' U) ×ˢ {η : CoordinateSpace n | η ≠ 0}
  have hge : ContDiffOn ℝ ∞ (g ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  refine (ContDiffOn.contDiffAt ?_ (((e.isOpen_inter_preimage_symm hUo).prod isOpen_ne).mem_nhds
    (⟨⟨hp.1, hpU⟩, hp.2⟩ : p ∈ O))).contDiffWithinAt
  refine ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (hge.comp contDiffOn_fst fun q (hq : q ∈ O) ↦ hq.1.1)).mul
    ((ℓ.restrictScalars ℝ).contDiff.comp_contDiffOn hf)).congr fun q hq ↦ ?_
  simp only [Function.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', hfs q hq]

/-- **The adjoint of a smooth homogeneous symbol is a smooth homogeneous symbol.** Let `E` and `F`
be smooth complex vector bundles whose fibres carry Hermitian inner products depending smoothly on
the base point, that is, whose underlying real inner products make them smooth Riemannian
bundles. If `s` is a smooth positively homogeneous `Hom(E, F)`-valued symbol of degree `m`, its
fibrewise adjoints `s(x, ξ)†` form a smooth positively homogeneous `Hom(F, E)`-valued symbol of
degree `m`. -/
theorem sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F) :
    sectionSymbolAdjoint V W s ∈ sectionHomogeneousCotangentSymbols n W F V E m :=
  mem_sectionHomogeneousCotangentSymbols_of_contDiffWithinAt
    (fun x ↦ by
      have := VectorBundle.finiteDimensional ℂ V E x
      have := VectorBundle.finiteDimensional ℂ W F x
      simp [sectionSymbolAdjoint_eq, apply_zero_of_mem_sectionHomogeneousCotangentSymbols hs x])
    (fun x ξ c hc ↦ by
      have := VectorBundle.finiteDimensional ℂ V E x
      have := VectorBundle.finiteDimensional ℂ W F x
      rw [sectionSymbolAdjoint_eq, sectionSymbolAdjoint_eq,
        apply_smul_covector_of_mem_sectionHomogeneousCotangentSymbols hs x ξ hc,
        map_smulₛₗ, Complex.conj_ofReal])
    fun _ _ _ _ _ hg hgt w ℓ _ he _ hp hpg ↦
      contDiffWithinAt_sectionSymbolAdjoint_reading hs hE hF he hg hgt w ℓ hp hpg

end Smooth

/-! ### The polar factor -/

section PolarFactor

variable (V W s) in
/-- The **polar factor** of a `Hom(E, F)`-valued symbol `s` between bundles with Hermitian fibres:
`U(x, ξ) = s(x, ξ) (s(x, ξ)† s(x, ξ)) ^ (-1/2)`, the real power being that of the positive Gram
symbol `s† s` (`TauCeti.sectionSymbolRpow`). It vanishes at the zero covector. At nonzero
covectors where `s(x, ξ)` is injective it is the canonical polar factor of `s(x, ξ)`
(`TauCeti.sectionSymbolPolarFactor_eq_polarFactor`). -/
def sectionSymbolPolarFactor (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    E x →ₗ[ℂ] F x :=
  s x ξ ∘ₗ sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (-(1 / 2)) x ξ

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The polar factor is `s (s† s) ^ (-1/2)`. -/
theorem sectionSymbolPolarFactor_def (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionSymbolPolarFactor V W s x ξ = s x ξ ∘ₗ
      sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (-(1 / 2)) x ξ :=
  (rfl)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The polar factor vanishes at the zero covector. -/
@[simp]
theorem sectionSymbolPolarFactor_zero_covector (x : M) :
    sectionSymbolPolarFactor V W s x 0 = 0 := by
  simp [sectionSymbolPolarFactor_def]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- Where `s(x, ξ)` is injective, the Gram symbol `s(x, ξ)† s(x, ξ)` is positive and injective. -/
theorem isPositive_and_injective_sectionSymbolAdjoint_comp {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hinj : Function.Injective (s x ξ)) :
    (sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ).IsPositive ∧
      Function.Injective (sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_eq, LinearMap.coe_comp, LinearMap.adjoint_comp_self_injective_iff]
  exact ⟨LinearMap.isPositive_adjoint_comp_self _, hinj⟩

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The modulus.** At a nonzero covector, the square root `(s† s) ^ (1/2)` of the Gram symbol is
the modulus `|s(x, ξ)| = √(s(x, ξ)† s(x, ξ))` (`LinearMap.operatorAbs`). -/
theorem sectionSymbolRpow_adjoint_comp_self_half {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)] :
    sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (1 / 2) x ξ =
      (s x ξ).operatorAbs := by
  have := FiniteDimensional.completeSpace ℂ (E x)
  rw [sectionSymbolRpow_of_ne_zero _ hξ, ← CFC.sqrt_eq_rpow, sectionSymbolAdjoint_eq,
    LinearMap.toContinuousLinearMap_comp, ← LinearMap.toContinuousLinearMap_operatorAbs,
    LinearMap.coe_toContinuousLinearMap]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- At a nonzero covector where `s(x, ξ)` is injective, the powers `-1/2` and `1/2` of the Gram
symbol are inverse: `(s† s) ^ (-1/2) (s† s) ^ (1/2) = (s† s) ^ 0 = 1`. -/
private theorem sectionSymbolRpow_neg_half_comp_half {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hinj : Function.Injective (s x ξ)) [FiniteDimensional ℂ (E x)] :
    sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (-(1 / 2)) x ξ ∘ₗ
        sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (1 / 2) x ξ =
      LinearMap.id := by
  have hT := LinearMap.isStrictlyPositive_toContinuousLinearMap_iff.2
    (isPositive_and_injective_sectionSymbolAdjoint_comp (V := V) (W := W) hinj)
  rw [sectionSymbolRpow_of_ne_zero _ hξ, sectionSymbolRpow_of_ne_zero _ hξ,
    ← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.mul_def,
    ← CFC.rpow_add hT.isUnit, neg_add_cancel, CFC.rpow_zero _ hT.nonneg,
    ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The polar factor is the canonical polar factor.** At a nonzero covector where `s(x, ξ)` is
injective, `s(x, ξ) (s(x, ξ)† s(x, ξ)) ^ (-1/2)` is the canonical polar factor
`LinearMap.polarFactor` of `s(x, ξ)`: it factors `s(x, ξ)` through its modulus. -/
theorem sectionSymbolPolarFactor_eq_polarFactor {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hinj : Function.Injective (s x ξ)) [FiniteDimensional ℂ (E x)] [FiniteDimensional ℂ (F x)] :
    sectionSymbolPolarFactor V W s x ξ = (s x ξ).polarFactor := by
  refine (s x ξ).eq_polarFactor ?_ fun v hv ↦ by
    rw [hinj (by simpa using hv : s x ξ v = s x ξ 0), map_zero]
  -- `U |s| = s (s† s) ^ (-1/2) (s† s) ^ (1/2) = s`.
  rw [sectionSymbolPolarFactor_def, ← sectionSymbolRpow_adjoint_comp_self_half (V := V) (W := W) hξ,
    LinearMap.comp_assoc, sectionSymbolRpow_neg_half_comp_half hξ hinj, LinearMap.comp_id]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **Polar decomposition** of a symbol: at a nonzero covector where `s(x, ξ)` is injective,
`s = U (s† s) ^ (1/2)`. -/
theorem sectionSymbolPolarFactor_comp_sectionSymbolRpow {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hinj : Function.Injective (s x ξ)) :
    sectionSymbolPolarFactor V W s x ξ ∘ₗ
        sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) (1 / 2) x ξ =
      s x ξ := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolPolarFactor_eq_polarFactor hξ hinj, sectionSymbolRpow_adjoint_comp_self_half hξ,
    LinearMap.polarFactor_comp_operatorAbs]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The polar factor is an isometry**: at a nonzero covector where `s(x, ξ)` is injective,
`U† U = 1`. -/
theorem sectionSymbolAdjoint_comp_sectionSymbolPolarFactor {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hinj : Function.Injective (s x ξ)) :
    sectionSymbolAdjoint V W (sectionSymbolPolarFactor V W s) x ξ ∘ₗ
      sectionSymbolPolarFactor V W s x ξ = LinearMap.id := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_eq, sectionSymbolPolarFactor_eq_polarFactor hξ hinj,
    ← LinearMap.polarIsometry_toLinearMap _ hinj]
  exact LinearIsometry.adjoint_comp_self' _

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The polar factor of an elliptic symbol is unitary**: at a nonzero covector where `s(x, ξ)`
is bijective, also `U U† = 1`. -/
theorem sectionSymbolPolarFactor_comp_sectionSymbolAdjoint {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hbij : Function.Bijective (s x ξ)) :
    sectionSymbolPolarFactor V W s x ξ ∘ₗ
      sectionSymbolAdjoint V W (sectionSymbolPolarFactor V W s) x ξ = LinearMap.id := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  obtain ⟨u, hu⟩ := LinearMap.exists_linearIsometryEquiv_eq_polarFactor_iff.2 hbij
  rw [sectionSymbolAdjoint_eq, sectionSymbolPolarFactor_eq_polarFactor hξ hbij.1, ← hu]
  ext v
  simp

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- At a nonzero covector where `s(x, ξ)` is injective, the normalized symbol `n = a U` satisfies
`n† n = |a| ^ 2`. -/
theorem sectionSymbolAdjoint_smul_sectionSymbolPolarFactor_comp
    (a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hinj : Function.Injective (s x ξ)) :
    sectionSymbolAdjoint V W (fun x ξ ↦ a x ξ • sectionSymbolPolarFactor V W s x ξ) x ξ ∘ₗ
        (a x ξ • sectionSymbolPolarFactor V W s x ξ) =
      ((‖a x ξ‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_smul, LinearMap.smul_comp, LinearMap.comp_smul,
    sectionSymbolAdjoint_comp_sectionSymbolPolarFactor hξ hinj, smul_smul, Complex.conj_mul',
    Complex.ofReal_pow]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- At a nonzero covector where `s(x, ξ)` is bijective, the normalized symbol `n = a U` satisfies
`n n† = |a| ^ 2`. -/
theorem smul_sectionSymbolPolarFactor_comp_sectionSymbolAdjoint
    (a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hbij : Function.Bijective (s x ξ)) :
    (a x ξ • sectionSymbolPolarFactor V W s x ξ) ∘ₗ
        sectionSymbolAdjoint V W (fun x ξ ↦ a x ξ • sectionSymbolPolarFactor V W s x ξ) x ξ =
      ((‖a x ξ‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  rw [sectionSymbolAdjoint_smul, LinearMap.smul_comp, LinearMap.comp_smul,
    sectionSymbolPolarFactor_comp_sectionSymbolAdjoint hξ hbij, smul_smul, Complex.mul_conj',
    Complex.ofReal_pow]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- **The straight line to the normalization is elliptic.** Let `a` be positive at a nonzero
covector `ξ ∈ T*ₓM` where `s(x, ξ)` is bijective. For `0 ≤ r ≤ 1`, the point
`(1 - r) s + r a U` of the straight line from `s` to its normalization `a U` is bijective at
`(x, ξ)`: it is `U ((1 - r) |s| + r a)`, with `U` unitary and `(1 - r) |s| + r a` strictly
positive (`LinearMap.bijective_lineMap_smul_polarFactor`). -/
theorem bijective_lineMap_smul_sectionSymbolPolarFactor
    (a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (hbij : Function.Bijective (s x ξ)) (ha : 0 < a x ξ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Function.Bijective
      (AffineMap.lineMap (s x ξ) (a x ξ • sectionSymbolPolarFactor V W s x ξ) (r : ℂ)) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  have hac : a x ξ = ((a x ξ).re : ℂ) := Complex.ext rfl (by simp [← (Complex.pos_iff.1 ha).2])
  rw [sectionSymbolPolarFactor_eq_polarFactor hξ hbij.1, hac]
  exact (s x ξ).bijective_lineMap_smul_polarFactor hbij (Complex.pos_iff.1 ha).1 hr

section Smooth

variable [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- **The powers of the Gram symbol are smooth homogeneous symbols.** Let `E` and `F` be smooth
complex vector bundles with Hermitian fibres depending smoothly on the base point. If a smooth
positively homogeneous `Hom(E, F)`-valued symbol `s` of degree `m` is injective at every nonzero
covector, the real powers `(s† s) ^ z` of its Gram symbol form a smooth positively homogeneous
`Hom(E, E)`-valued symbol of degree `2 m z`. For `z = 1/2` this is the modulus `|s|`
(`TauCeti.sectionSymbolRpow_adjoint_comp_self_half`). -/
theorem sectionSymbolRpow_adjoint_comp_self_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hinj : ∀ x ξ, ξ ≠ 0 → Function.Injective (s x ξ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F) (z : ℝ) :
    sectionSymbolRpow V (fun x ξ ↦ sectionSymbolAdjoint V W s x ξ ∘ₗ s x ξ) z ∈
      sectionHomogeneousCotangentSymbols n V E V E (2 * m * z) := by
  rw [show 2 * m * z = (m + m) * z by ring]
  exact sectionSymbolRpow_mem_sectionHomogeneousCotangentSymbols
    (comp_mem_sectionHomogeneousCotangentSymbols
      (sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols hs hE hF) hs)
    (fun x ξ hξ ↦ isPositive_and_injective_sectionSymbolAdjoint_comp (hinj x ξ hξ)) hE z

/-- **The polar factor is a smooth homogeneous symbol of degree `0`.** Let `E` and `F` be smooth
complex vector bundles with Hermitian fibres depending smoothly on the base point. If a smooth
positively homogeneous `Hom(E, F)`-valued symbol `s` of degree `m` is injective at every nonzero
covector, its polar factor `s (s† s) ^ (-1/2)` is a smooth positively homogeneous
`Hom(E, F)`-valued symbol of degree `0`. -/
theorem sectionSymbolPolarFactor_mem_sectionHomogeneousCotangentSymbols
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hinj : ∀ x ξ, ξ ≠ 0 → Function.Injective (s x ξ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F) :
    sectionSymbolPolarFactor V W s ∈ sectionHomogeneousCotangentSymbols n V E W F 0 := by
  have h := comp_mem_sectionHomogeneousCotangentSymbols hs
    (sectionSymbolRpow_adjoint_comp_self_mem_sectionHomogeneousCotangentSymbols hs hinj hE hF
      (-(1 / 2)))
  rwa [show m + 2 * m * -(1 / 2) = 0 by ring] at h

/-- **The normalized symbol is a smooth homogeneous symbol.** For a smooth positively homogeneous
function `a` of degree `m'` on the cotangent bundle, such as `|ξ|_g ^ m'` for a Riemannian metric
`g`, and a smooth homogeneous symbol `s` injective at nonzero covectors, the normalized symbol
`a U = a s (s† s) ^ (-1/2)` is a smooth positively homogeneous symbol of degree `m'`. -/
theorem smul_sectionSymbolPolarFactor_mem_sectionHomogeneousCotangentSymbols
    {a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (ha : a ∈ homogeneousCotangentSymbols n M m')
    (hs : s ∈ sectionHomogeneousCotangentSymbols n V E W F m)
    (hinj : ∀ x ξ, ξ ≠ 0 → Function.Injective (s x ξ))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F) :
    (fun x ξ ↦ a x ξ • sectionSymbolPolarFactor V W s x ξ) ∈
      sectionHomogeneousCotangentSymbols n V E W F m' := by
  simpa using smul_mem_sectionHomogeneousCotangentSymbols ha
    (sectionSymbolPolarFactor_mem_sectionHomogeneousCotangentSymbols hs hinj hE hF)

end Smooth

end PolarFactor

end Adjoint

end TauCeti
