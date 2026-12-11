/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rpow
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
import TauCeti.Analysis.InnerProductSpace.Positive.Similarity
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.Section.Gram

/-!
# Adjoints and moduli of symbols between Hermitian bundles

Let `M` be a manifold modelled on `ℝⁿ` and `E`, `F` smooth complex vector bundles over `M` with
finite-dimensional model fibres. The principal symbol of a classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` is a smooth positively homogeneous `Hom(E, F)`-valued symbol `s` of
degree `m` on the cotangent bundle (`TauCeti.sectionHomogeneousCotangentSymbols`). This file
develops the adjoint of such a symbol, which together with the fibrewise composites
(`TauCeti.comp_mem_sectionHomogeneousCotangentSymbols`) builds the block symbols of external
products of elliptic symbols, and the modulus `|s| = (s† s) ^ (1/2)` of the polar decomposition
`s = U |s|` (`TauCeti.sectionSymbolPolarFactor_comp_operatorAbs`).

**Adjoints.** When the fibres of `E` and `F` carry Hermitian inner products depending smoothly on
the base point, the fibrewise adjoints `s(x, ξ)† : F_x → E_x` (`TauCeti.sectionSymbolAdjoint`)
reverse fibrewise composites and conjugate scalar factors
(`TauCeti.sectionSymbolAdjoint_comp`, `TauCeti.sectionSymbolAdjoint_smul`), and form a smooth
homogeneous `Hom(F, E)`-valued symbol of degree `m`
(`TauCeti.sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols`). Here the frames are not
orthonormal, so the matrix of `s(x, ξ)†` is not the adjoint of the matrix `B` of `s(x, ξ)`: it is
`K_E⁻¹ B† K_F` for the Gram operators `K_E`, `K_F` of the frames, which depend smoothly on `x`.

**The modulus.** If `s` is injective at every nonzero covector, the Gram symbol `s† s` is
positive and injective there (`TauCeti.isPositive_and_injective_sectionSymbolAdjoint_comp`), so
its real powers (`TauCeti.sectionSymbolRpow`) are smooth homogeneous symbols, `(s† s) ^ z` of
degree `2 m z`
(`TauCeti.sectionSymbolRpow_adjoint_comp_self_mem_sectionHomogeneousCotangentSymbols`). The
square root is the fibrewise modulus `|s(x, ξ)|` (`LinearMap.operatorAbs`) at nonzero covectors
(`TauCeti.sectionSymbolRpow_adjoint_comp_self_half`), so the modulus of `s` is a smooth
homogeneous symbol of degree `m`.

## Main definitions

* `TauCeti.sectionSymbolAdjoint V W s`: the fibrewise adjoint `s(x, ξ)†`.

## Main results

* `TauCeti.sectionSymbolAdjoint_mem_sectionHomogeneousCotangentSymbols`: adjoints of smooth
  homogeneous symbols.
* `TauCeti.sectionSymbolRpow_adjoint_comp_self_mem_sectionHomogeneousCotangentSymbols`: the real
  powers of the Gram symbol `s† s` are smooth homogeneous symbols.
* `TauCeti.sectionSymbolRpow_adjoint_comp_self_half`: the square root of the Gram symbol is the
  modulus.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the block symbol of an external product).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ComplexOrder ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}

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

/-! ### The Gram symbol and the modulus -/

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

end Smooth

end Adjoint

end TauCeti
